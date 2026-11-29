"""Generate and replay a complete transverse rheostat wall proof."""

import argparse
import json
from pathlib import Path
from time import perf_counter

from scripts import replay_degree10_wall, replay_wall_uniform
from scripts.isabelle_replay import replay_payload


def main(argv=None, *, default_connection=None):
    parser = argparse.ArgumentParser(description=__doc__)
    default_case = "nonnearest wall" if default_connection is None else f"wall {default_connection}"
    parser.add_argument("--connection", type=int, choices=sorted(replay_degree10_wall.CASES),
                        default=default_connection,
                        help=f"select a degree-10 wall (default {default_case})")
    parser.add_argument("--write-theories", type=Path,
                        help="write the proof packets to this directory")
    parser.add_argument("--prepare-only", action="store_true",
                        help="generate the packets without invoking Isabelle")
    args = parser.parse_args(argv)
    if args.prepare_only and args.write_theories is None:
        parser.error("--prepare-only requires --write-theories")

    started = perf_counter()
    if args.connection is None:
        payload, theory, marker, certificate = replay_wall_uniform.prepare_replay()
    else:
        payload, theory, marker, certificate = replay_degree10_wall.prepare_replay(args.connection)
    proposed = perf_counter()
    try:
        startup, checked = replay_payload(
            payload, theory, marker, output=args.write_theories,
            prepare_only=args.prepare_only, timeout=1800 if args.connection is not None else 900,
        )
    except RuntimeError as error:
        parser.exit(1, f"{error}\n")

    print(json.dumps({
        **certificate,
        "isabelle": "not requested" if args.prepare_only else "accepted",
        "scope": "complete saddle-to-saddle orbit and strictly positive gap derivative at the unique wall parameter",
        "proposal_seconds": proposed - started,
        "replay_seconds_with_session_start": perf_counter() - proposed,
        "isabelle_session_seconds": startup,
        "isabelle_replay_seconds": checked,
    }, indent=2))


if __name__ == "__main__":
    main()
