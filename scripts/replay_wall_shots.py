"""Propose and replay exact saddle-to-section fences at the two wall endpoints."""

import argparse
import json
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter

from scripts.isabelle_replay import IsabelleSession, _point, _poly, _rat, replay_environment
from scripts import certify_wall_bracket as wall


THEORY = "Nonnearest_Wall_Shots"
MARKER = "SPONG_WALL_SHOTS_CHECKED"


def _exact(value):
    return Fraction(value, wall.UNIT)


def propose(parameters):
    model, roots, refined = wall._wall_inputs(parameters)
    return model, propose_packets(model, roots, wall.ORIGINAL, refined)


def propose_packets(model, roots, original, refined):
    from spong import _native

    packets = _native.wall_shot_packets(model.alpha, model.beta, model.C,
                                       roots, original, refined)
    for i, packet in enumerate(packets):
        packet["parameter"] = refined[i // 2]
        for field in ("saddle_a", "saddle_b", "slopes", "launch_box", "section_box"):
            packet[field] = list(map(Fraction, packet[field]))
        packet["reach"] = Fraction(packet["reach"])
        packet["launch_b"] = Fraction(packet["launch_b"])
    return packets


def _rung(b, limits):
    lo, hi = limits
    return f"({_rat(b)}, {_rat(lo)}, {_rat(hi)})"


def _boolean(value):
    return "True" if value else "False"


def theory_text(model, packets, *, theory=THEORY, import_theory="Spong_Residual_Replay.Wall_Launch"):
    source = [
        f"theory {theory}",
        f'  imports {import_theory} Spong_Residual_Replay.Wall_Bracket "HOL-Library.Code_Target_Numeral"',
        "begin",
        f'definition base_A :: "real list" where "base_A = {_poly(model.alpha)}"',
        f'definition base_B :: "real list" where "base_B = {_poly(model.beta)}"',
    ]
    payload = {}
    for i, packet in enumerate(packets):
        d = packet["direction"]
        parameter = packet["parameter"]
        coefficients_a = f"smul {_rat(d * parameter)} (pcomp base_A [0,{d}])"
        coefficients_b = f"smul {_rat(d)} (pcomp base_B [0,{d}])"
        field = f"A{i} B{i}"
        launch = (f'Wall_Launch {_boolean(d == 1)} {_boolean(packet["root_up"])} '
                  f'{_point(packet["saddle_a"])} {_point(packet["saddle_b"])} {_rat(packet["reach"])} '
                  f'{_point(packet["slopes"])} {_rung(packet["launch_b"], packet["launch_box"])}')
        source.extend([
            f'definition A{i} :: "real list" where "A{i} = {coefficients_a}"',
            f'definition B{i} :: "real list" where "B{i} = {coefficients_b}"',
            f'definition launch{i} :: wall_launch where "launch{i} = {launch}"',
            f'definition section{i} :: ascent_rung where "section{i} = {_rung(0, packet["section_box"])}"',
            f'lemma launch_ok{i}: "wall_launch_ok {field} launch{i}" by eval',
        ])
        chunks = []
        chunk_size = 32
        start = f"wl_rung launch{i}"
        for j, offset in enumerate(range(0, len(packet["cells"]), chunk_size)):
            chunk = packet["cells"][offset:offset + chunk_size]
            name = f"cells_{i}_{j}"
            # Chart coordinates and Taylor data have a common dyadic scale.
            # Physical a is x/Lambda.
            scale_x = wall.UNIT * parameter.numerator
            multiplier_x = parameter.denominator
            filename = name + ".data"
            rows = [" ".join(map(str, (wall.UNIT, scale_x, multiplier_x)))]
            rows.extend(" ".join(map(str, cell)) for cell in chunk)
            payload[filename] = "\n".join(rows) + "\n"
            if offset + len(chunk) == len(packet["cells"]):
                end = f"section{i}"
            else:
                b, h, radius, extra, _, _, *center = chunk[-1]
                mid = sum(center)
                radius += extra
                end = _rung(_exact(b + h), (_exact(mid - radius) / parameter,
                                           _exact(mid + radius) / parameter))
            source.extend([
                f'external_file "{filename}"',
                rf'local_setup \<open>Wall_Cell_Data.load "{name}" "{filename}"\<close>',
                f'lemma checked_{name}: "wall_cells_ok {field} ({start}) {name} ({end})" by eval',
                f'lemmas reaches_{name} = model.wall_taylor_chain_sound[OF checked_{name}]',
            ])
            start = end
            chunks.append(name)
        names = [f"reaches_{chunk}" for chunk in chunks]
        source.append(f"lemmas reached{i}_0 = {names[0]}")
        for j, name in enumerate(names[1:], start=1):
            source.append(f"lemmas reached{i}_{j} = model.wall_reaches_trans[OF reached{i}_{j-1} {name}]")
        source.append(f"lemmas shot{i} = model.checked_wall_shot[OF launch_ok{i} reached{i}_{len(names)-1}]")
    source.extend([
        'lemma endpoint_signs: "wall_endpoint_signs (snd section0) (snd section1) (snd section2) (snd section3)"',
        '  by (simp add: wall_endpoint_signs_def section0_def section1_def section2_def section3_def frac_less_eq)',
        'lemma section_orders:',
        '  "snd (snd section0) < fst (snd section1)"',
        '  "snd (snd section3) < fst (snd section2)"',
        '  using endpoint_signs unfolding wall_endpoint_signs_def by simp_all',
        'lemmas lower_shots_separated = wall_shot_order_at_section[OF shot0 shot1 section_orders(1)]',
        'lemmas upper_shots_separated = wall_shot_order_at_section[OF shot3 shot2 section_orders(2)]',
        r'ML \<open>',
        '  val _ = Thm.consolidate @{thms lower_shots_separated upper_shots_separated};',
        f'  val _ = writeln "{MARKER}";',
        r'\<close>',
        "end",
    ])
    return "\n".join(source) + "\n", payload


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lower", default=wall.REFINED[0], help="exact lower Lambda")
    parser.add_argument("--upper", default=wall.REFINED[1], help="exact upper Lambda")
    args = parser.parse_args()
    try:
        executable, roots = replay_environment()
    except RuntimeError as error:
        parser.error(str(error))
    start = perf_counter()
    model, packets = propose((args.lower, args.upper))
    source, payload = theory_text(model, packets)
    proposed = perf_counter()
    session = IsabelleSession(executable, roots)
    try:
        ready = perf_counter()
        with TemporaryDirectory(prefix="spong-wall-shots-") as directory:
            Path(directory, THEORY + ".thy").write_text(source)
            for name, data in payload.items():
                Path(directory, name).write_text(data)
            session.check(directory, THEORY, MARKER, timeout=900)
        checked = perf_counter()
    finally:
        session.close()
    print(json.dumps({
        "isabelle": "accepted", "refined_bracket": [args.lower, args.upper],
        "scope": "saddle launch, Taylor transport and crossing order at the two endpoint parameters",
        "proposal_backend": "native C/GMP",
        "arithmetic_replay": "Isabelle code evaluation",
        "shots": [{"parameter": str(p["parameter"]), "direction": p["direction"],
                   "cells": len(p["cells"]), "section_box": list(map(str, p["section_box"]))}
                  for p in packets],
        "proposal_seconds": proposed - start,
        "isabelle_session_seconds": ready - proposed,
        "isabelle_replay_seconds": checked - ready,
    }, indent=2))


if __name__ == "__main__":
    main()
