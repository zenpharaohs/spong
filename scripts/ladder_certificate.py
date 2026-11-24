#!/usr/bin/env python3
"""Write the fan pieces of a ladder as certificate files for the checker in
``isabelle/Certificate.thy``.

This is serialization and nothing else: every number in a file is one the
backend handed back (``Ladder.pieces()``), written as integers.  A binary64
number is the pair mantissa, exponent; a coefficient of the model is the pair
numerator, denominator.  The boxes, the charts and the ties between pieces
were chosen and tested in the backend (``spong/spong_ladder.h``); the checker
decides what a file proves.

A stretch is a list of runs, each in one chart, tied to one another by changes
of chart.  A fan piece without a box, or with a box tied to nothing, ends the
stretch before it.  File layout: ``isabelle/Certificate.thy``.
"""
from __future__ import annotations

from fractions import Fraction


def binary64(x) -> str:
    x = float(x)
    if x == 0.0:
        return "0 0"
    n, d = x.as_integer_ratio()
    return f"{n} {-(d.bit_length() - 1)}"


def rational(x) -> str:
    x = Fraction(x)
    return f"{x.numerator} {x.denominator}"


def stretches(pieces, lead=True) -> list:
    """The stretches of a ladder's pieces, in order: lists of runs, a run being
    ``{"lateral_a", "positive", "pieces", "cells"}`` with ``pieces`` a list of
    (a low, a high, b low, b high, right arcs, left arcs).

    ``lead``: a run after a change of chart begins, on one wall, with the last
    arc of the piece before (the reading with level rungs needs it).  Without
    it every run holds the arcs of its own pieces only, which is what the
    reading with straight rungs takes."""
    out, cur, prev = [], None, None
    for q in pieces:
        box = q.get("box") if q["kind"] == "fan" else None
        if box is None:
            cur, prev = None, None
            continue
        right, left = list(q["right"]), list(q["left"])
        if box["tie"] == "same" and cur is not None:
            run = cur[-1]
        else:
            run = {"lateral_a": box["lateral"] == "a", "positive": box["sign"] == 1,
                   "pieces": [], "cells": []}
            if box["tie"] == "flip" and cur is not None:
                # the run in the new chart begins, on the wall whose start is
                # the lower, with the last arc of the piece before
                if lead and box["lead"] == "right":
                    right = [prev["right"][-1]] + right
                if lead and box["lead"] == "left":
                    left = [prev["left"][-1]] + left
                cur.append(run)
            else:
                cur = [run]
                out.append(cur)
        run["pieces"].append((box["lo"][0], box["hi"][0], box["lo"][1], box["hi"][1],
                              right, left))
        run["cells"].append(q["cell"])
        prev = q
    return out


def straight_parts(pieces) -> list:
    """The ladder cut into parts for the reading with straight rungs
    (``isabelle/Straight.thy``).  A fan piece the backend proved in that
    reading (``piece["straight"]``) is a run by itself, in the chart it was
    proved in; pieces in a row share the straight segment between their wall
    vertices.  A part is

      ("fan", stretch)             fan pieces in a row,
      ("branch", stretch, chain)   the same, handed through a window to the
                                   chain of graph pieces that follows,
      ("graph", chain)             a chain of graph pieces on its own.

    The boxes of the pieces are not written: the checker makes its own."""
    out, runs, i = [], [], 0
    def close():
        nonlocal runs
        if runs:
            out.append(("fan", runs))
        runs = []
    while i < len(pieces):
        q = pieces[i]
        if q["kind"] == "fan":
            st = q.get("straight")
            if st is None:
                close()
            else:
                runs.append({"lateral_a": st["lateral"] == "a", "positive": st["sign"] == 1,
                             "pieces": [(0.0, 0.0, 0.0, 0.0, list(q["right"]), list(q["left"]))],
                             "cells": [q["cell"]]})
            i += 1
            continue
        chain = []
        if q["free"] is not None:
            chain = [q]
            while (i + len(chain) < len(pieces)
                   and pieces[i + len(chain)]["kind"] == "graph"
                   and pieces[i + len(chain)]["entry"] == "continue"
                   and pieces[i + len(chain)]["free"] is not None):
                chain.append(pieces[i + len(chain)])
        prev = pieces[i - 1] if i > 0 else None
        ends = None
        if runs and prev is not None and prev["kind"] == "fan":
            ends = sorted([tuple(prev["right"][-1][4:6]), tuple(prev["left"][-1][4:6])])
        if (chain and ends is not None and q["entry"] == "window"
                and sorted(tuple(pt) for pt in q["points"]) == ends):
            out.append(("branch", runs, chain))
            runs = []
        else:
            close()
            if chain:
                out.append(("graph", chain))
        i += max(len(chain), 1)
    close()
    return out


def text(A, B, stretch, C=0) -> str:
    """The certificate of one stretch for the model with coefficient lists A, B."""
    lines = [f"{len(P)} " + " ".join(rational(c) for c in P) for P in (A, B)]
    lines.append(rational(C))
    lines.append(str(len(stretch)))
    for run in stretch:
        lines.append(f"{int(run['lateral_a'])} {int(run['positive'])} {len(run['pieces'])}")
        for a0, a1, b0, b1, right, left in run["pieces"]:
            lines.append(" ".join(binary64(v) for v in (a0, a1, b0, b1)))
            for arcs in (right, left):
                lines.append(str(len(arcs)))
                lines.extend(" ".join(binary64(v) for v in arc) for arc in arcs)
    return "\n".join(lines) + "\n"


def graph_chains(pieces) -> list:
    """The chains of graph pieces of a ladder: each piece after the first of a
    chain continues the one before in its chart, an exact join.  A piece
    the backend did not show free of critical points ends the chain."""
    out, cur = [], None
    for q in pieces:
        if q["kind"] != "graph" or q["free"] is None:
            cur = None
        elif q["entry"] == "continue" and cur is not None:
            cur.append(q)
        else:
            cur = [q]
            out.append(cur)
    return out


def graph_text(A, B, chain) -> str:
    """The certificate of one chain of graph pieces."""
    lines = [f"{len(P)} " + " ".join(rational(c) for c in P) for P in (A, B)]
    lines.append(str(len(chain)))
    for q in chain:
        lines.append(" ".join(
            [str(int(q["chart"] == "b"))]
            + [binary64(v) for v in (*q["v0"], *q["v1"], *q["slope"])]
            + [rational(Fraction(*q[k])) for k in ("t_in", "e_in", "e_out")]
            + [binary64(v) for v in q["free"]]))
    first = chain[0]
    if first["entry"] == "edge":            # the edge the chain is entered through
        lines.append("1 " + " ".join(binary64(v) for pt in first["points"] for v in pt))
    else:
        lines.append("0")
    return "\n".join(lines) + "\n"


def branch_text(A, B, stretch, chain) -> str:
    """Fan runs and the chain of graph pieces they are handed to
    (``spong_branch_certificate``)."""
    lines = graph_text(A, B, chain).rstrip("\n").split("\n")[2:-1]
    return text(A, B, stretch) + "\n".join(lines) + "\n"


def write_parts(directory, stem, A, B, pieces) -> list:
    """Write the parts of a ladder as files ``stem-k.<kind>.cert``; returns
    (path, kind, fan pieces, arcs, graph pieces) for each."""
    from pathlib import Path
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    rows = []
    for k, part in enumerate(straight_parts(pieces)):
        kind = part[0]
        if kind == "fan":
            body = text(A, B, part[1])
        elif kind == "branch":
            body = branch_text(A, B, part[1], part[2])
        else:
            body = graph_text(A, B, part[1])
        stretch = part[1] if kind != "graph" else []
        arcs = sum(len(r) + len(l) for run in stretch for *_, r, l in run["pieces"])
        path = directory / f"{stem}-{k}.{kind}.cert"
        path.write_text(body)
        rows.append((path, kind, len(stretch), arcs, len(part[-1]) if kind != "fan" else 0))
    return rows


def main(argv=None) -> int:
    import argparse
    from pathlib import Path

    import numpy as np

    import fan_ladder as FL

    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("name", help="zoo case")
    ap.add_argument("branch", type=int, help="index among the unstable branches")
    ap.add_argument("--out", type=Path, help="directory for the files")
    ap.add_argument("--max-cells", type=int, default=200)
    ap.add_argument("--tail", type=int, default=40)
    ap.add_argument("--order", type=int, default=6)
    args = ap.parse_args(argv)
    m, p = FL.portrait_of(args.name)
    fld = FL.Field(m)
    unstable = [i for i, br in enumerate(p.branches) if br.kind == "unstable"]
    Y = np.ascontiguousarray(np.asarray(p.branches[unstable[args.branch]].Y, float))
    lad = fld.plan.ladder(fld.kernel, fld.C, Y, 600, args.tail, args.max_cells, 0.3,
                          args.order, None)
    while not lad.advance(50):
        pass
    A, B = [Fraction(c) for c in fld.A], [Fraction(c) for c in fld.B]
    for k, stretch in enumerate(stretches(lad.pieces())):
        cells = [c for run in stretch for c in run["cells"]]
        charts = "".join("a" if run["lateral_a"] else "b" for run in stretch)
        line = (f"{args.name} branch {unstable[args.branch]} stretch {k}: cells "
                f"{cells[0]}..{cells[-1]}, {len(cells)} pieces, charts {charts}")
        if args.out is not None:
            args.out.mkdir(parents=True, exist_ok=True)
            path = args.out / f"{args.name}-b{unstable[args.branch]}-s{k}.cert"
            path.write_text(text(A, B, stretch))
            line += f", {path}"
        print(line)
    return 0


if __name__ == "__main__":
    import sys
    sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
    raise SystemExit(main())
