"""Shared Isabelle session and HOL literal helpers for Spong replays."""

from contextlib import nullcontext
from fractions import Fraction
import json
import os
from pathlib import Path
import re
import shutil
import socket
import subprocess
from tempfile import TemporaryDirectory, TemporaryFile
from time import perf_counter, sleep
from uuid import uuid4

REPO = Path(__file__).resolve().parents[1]
SESSION = "Spong_Residual_Replay"
MARKER = "SPONG_RESIDUAL_REPLAY_CHECKED"


def isabelle_executable(explicit: str | None = None) -> str | None:
    chosen = explicit or os.environ.get("SPONG_ISABELLE")
    if not chosen:
        installed = Path.home() / "Isabelle2026" / "bin" / "isabelle"
        chosen = shutil.which("isabelle") or (str(installed) if installed.is_file() else None)
    return os.path.expanduser(chosen) if chosen else None


def replay_environment() -> tuple[str, list[str]]:
    executable = isabelle_executable()
    if not executable:
        raise RuntimeError("Set SPONG_ISABELLE to the Isabelle executable.")
    afp = _afp_directory(executable, os.environ.get("SPONG_AFP_THYS"))
    if afp is None:
        raise RuntimeError("Set SPONG_AFP_THYS or register the AFP with Isabelle.")
    return executable, [str(afp), *(str(REPO / path) for path in (
        "isabelle", "isabelle/ode", "isabelle/witness", "isabelle/residual",
        "isabelle/residual/replay",
    ))]


def _afp_directory(executable: str, configured: str | None) -> Path | None:
    """Resolve an explicit AFP path or Isabelle's registered AFP component."""
    if configured:
        candidate = configured
    else:
        result = subprocess.run([executable, "getenv", "-b", "AFP"], cwd=REPO,
                                capture_output=True, text=True, timeout=10)
        candidate = result.stdout.strip() if result.returncode == 0 else ""
    if not candidate:
        return None
    root = Path(candidate).expanduser().resolve()
    return next((path for path in (root, root / "thys")
                 if (path / "ROOTS").is_file()
                 and (path / "Ordinary_Differential_Equations" / "ROOT").is_file()), None)


def _rat(value) -> str:
    q = Fraction(value)
    if q.denominator == 1 and q.numerator >= 0:
        return str(q.numerator)
    return f"({q.numerator}/{q.denominator})" if q.denominator != 1 else f"({q.numerator})"


def _poly(values) -> str:
    return "[" + ", ".join(map(_rat, values)) + "]"


def _point(values) -> str:
    a, b = values
    return f"({_rat(a)}, {_rat(b)})"


class ProofRejected(RuntimeError):
    pass


class IsabelleSession:
    """A private local Isabelle server and one reusable replay session."""

    def __init__(self, executable: str, roots: list[str]):
        self.address = None
        self.password = None
        self.session_id = None
        name = "spong-residual-" + uuid4().hex
        with TemporaryFile() as startup:
            self.process = subprocess.Popen(
                [executable, "server", "-n", name], cwd=REPO,
                stdout=startup, stderr=subprocess.STDOUT)
            try:
                deadline = perf_counter() + 60
                while perf_counter() < deadline:
                    # pread leaves the child process's output offset alone
                    data = os.pread(startup.fileno(), 8192, 0)
                    match = re.search(rb'127\.0\.0\.1:(\d+) \(password "([^"]+)"\)', data)
                    if match:
                        self.address = ("127.0.0.1", int(match[1]))
                        self.password = match[2]
                        break
                    if self.process.poll() is not None:
                        raise RuntimeError("Isabelle server exited during startup")
                    sleep(.05)
                if self.address is None:
                    raise TimeoutError("Isabelle server did not announce its local socket")
                started = self._command("session_start", {
                    "session": SESSION, "dirs": roots, "options": ["quick_and_dirty=false"],
                }, timeout=1800, task=True)
                self.session_id = started["session_id"]
            except BaseException:
                self.close()
                raise

    @staticmethod
    def _receive(stream):
        while True:
            line = stream.readline()
            if not line:
                raise RuntimeError("Isabelle server closed the connection")
            line = line.strip()
            if line:
                break
        message = stream.read(int(line)).strip() if line.isdigit() else line
        kind, _, payload = message.partition(b" ")
        return kind, json.loads(payload) if payload else {}

    def _command(self, command, payload=None, *, timeout=180, task=False):
        with socket.create_connection(self.address, timeout=timeout) as connection:
            with connection.makefile("rwb") as stream:
                stream.write(self.password + b"\n")
                stream.flush()
                kind, _ = self._receive(stream)
                if kind != b"OK":
                    raise RuntimeError("Isabelle refused the local session")
                args = b" " + json.dumps(payload).encode() if payload is not None else b""
                stream.write(command.encode() + args + b"\n")
                stream.flush()
                kind, body = self._receive(stream)
                if kind != b"OK":
                    raise RuntimeError(body.get("message", f"Isabelle could not run {command}"))
                if not task:
                    return body
                task_id = body["task"]
                while True:
                    kind, body = self._receive(stream)
                    if body.get("task") != task_id:
                        continue
                    if kind == b"FINISHED":
                        return body
                    if kind == b"FAILED":
                        raise RuntimeError(body.get("message", f"Isabelle could not finish {command}"))

    def check(self, directory: str, name: str, marker: str = MARKER,
              *, timeout: int = 180) -> None:
        args = {"session_id": self.session_id, "master_dir": directory, "theories": [name]}
        result = self._command("use_theories", dict(args, check_delay=.1, watchdog_timeout=timeout - 30),
                               timeout=timeout, task=True)
        try:
            if not result["ok"]:
                detail = "\n".join(m["message"] for m in result["errors"])
                raise ProofRejected(detail or "Isabelle refused the submitted certificate")
            if not any(message.get("message", "").strip() == marker
                       for node in result["nodes"] for message in node["messages"]):
                raise RuntimeError("Isabelle finished without the requested theorems")
        finally:
            self._command("purge_theories", args)

    def close(self) -> None:
        if self.process.poll() is not None:
            return
        if self.address is not None:
            try:
                self._command("shutdown", timeout=5)
                self.process.wait(timeout=5)
                return
            except (OSError, RuntimeError, subprocess.TimeoutExpired):
                pass
        self.process.terminate()
        try:
            self.process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()


def replay_payload(payload, theory, marker, *, output=None, prepare_only=False, timeout=900):
    """Write exact theory and data files, then check them in one Isabelle session."""
    if prepare_only and output is None:
        raise ValueError("preparing a replay requires an output directory")
    env = None if prepare_only else replay_environment()
    destination = (nullcontext(output) if output is not None
                   else TemporaryDirectory(prefix="spong-replay-"))
    with destination as directory:
        directory = Path(directory).resolve()
        for name, source in payload.items():
            path = directory / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source, encoding="utf-8")
        if env is None:
            return None, None
        started = perf_counter()
        session = IsabelleSession(*env)
        try:
            ready = perf_counter()
            session.check(str(directory), theory, marker, timeout=timeout)
            checked = perf_counter()
        finally:
            session.close()
        return ready - started, checked - ready
