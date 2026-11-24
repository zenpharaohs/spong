"""Launch blocks: where the unstable branches of a saddle leave it, exactly.

    python scripts/launch_block.py near-slide-d2
    python scripts/launch_block.py minimal-quartet --kappa 0.25 --out out/launch.jsonl

THE STATEMENT

Let F = -grad L and let M be a symmetric matrix.  Put

    Q(z) = F(z)^T M F(z),        U(z) = w . F(z).

Q and U vanish at every critical point, whatever its coordinates are: the
saddle never has to be written down.  Along an orbit F' = -H F with H the
Hessian of L, so

    dQ/dt = -F^T S F,            S(z) = M H(z) + H(z) M.

A LAUNCH BLOCK is a convex quadrilateral K with binary64 corners, its edges
named in order  exit+, side, exit-, side,  such that

  (C1) the saddle lies strictly inside K;
  (C2) S(z) - c I is positive definite at every z in K, for a rational c > 0;
  (C3) Q > 0 along both side edges, U > 0 along exit+, U < 0 along exit-;
  (C4) the field crosses each exit edge strictly outward.

Here M = e_s e_s^T - kappa^2 e_u e_u^T with e_u the quarter turn of e_s, and
w = e_u, so that Q < 0 forces U != 0.  (C4) is (C3) again with the edge's
own normal in place of e_u: the two differ by the rounding of the corners,
and it is (C4) that stops an orbit coming back in.

CONSEQUENCE.  Take any orbit that is not a critical point and tends to the
saddle as t -> -infinity.  Q tends to 0 backward in time and decreases
strictly, so Q < 0 along the orbit for as long as it stays in K: the orbit
lies in the cone {Q < 0}.  There U keeps one sign.  dQ/dt <= -c |F|^2 and
|F|^2 >= -Q/|M| bound the time the orbit can stay, so it leaves K; it cannot
leave through a side edge, where Q > 0, nor through the exit edge of the
other sign.  So the branch with U > 0 leaves K through exit+, and the branch
with U < 0 through exit-.  This is theorem launch_block of
isabelle/Launch.thy, whose hypotheses are (C2), (C3) and a bound for |F|^2
on K; (C1) is what puts the saddle's own branches under it.

(C2) also makes F injective on the convex K, so the saddle is the only
critical point there; that remark is not in the Isabelle theory.

That every saddle has exactly one branch of each sign is the classical
unstable-manifold theorem and is not re-proved here: the statement is about
every orbit that leaves the saddle.

WHAT IS PROPOSED AND WHAT IS DECIDED

Floats propose: the eigenvectors of the Hessian at the binary64 saddle, the
opening kappa (0.5, cut where the saddle repels much faster than it attracts
so that the block is no wider than long), and the size of the block (the
largest of a halving sequence that passes).  The backend decides, in exact
rational arithmetic (spong/spong_fence.h, spong_fence_plan_launch_block):

  (C1) the saddle's b is enclosed by Sturm refinement of its root interval,
       its a by the exact range of B/A over that interval, and the four
       corners of that enclosure are tested against the four edges;
  (C2) interval arithmetic with exact Bernstein ranges, over pieces of
       K, halved where the bound is not yet decisive;
  (C3), (C4) the sign on [0, 1] of one univariate polynomial per edge
       and condition.

Nothing is decided in this script.

The exit edge is then handed to scripts/fan_ladder.py.  Where the fan can
start, the two corners are the first vertices of its walls, and the exit
edge is the top of its first cell.  At a stiff saddle the cone is thinner
than the fan can resolve (and the loss is flat to rounding, so the stepper
cannot leave the corners); there the first cell is a cell of the graph
chart, and the whole exit edge is tested, exactly, to lie between its
fences.  Either way the first run of the ladder is tied to the saddle's
branch, which a ladder seeded around a trace vertex is not.

A straight block with binary64 corners does not always exist.  At the far
saddle of dead-neuron-far-saddle-d3 the cone is 6e-18 of the block's length
wide, and the branch curves out of any straight block before its window is
a binary64 interval.  That saddle needs a block that follows the branch (a
block in the graph chart), which the theorem allows and this script does
not build.

Reporting only; nothing here certifies a portrait.
"""
from __future__ import annotations

import argparse
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fan_ladder as FL  # noqa: E402
from spong import sturm  # noqa: E402

RIGHT, LEFT = FL.RIGHT, FL.LEFT
THETA_MAX = 0.5     # the exit window is at most 4*THETA_MAX block half-lengths wide


# ----------------------------------------------------------------- block --- #

def eigen(h11: float, h12: float, h22: float):
    """Eigenvalues and unit eigenvectors of a symmetric 2x2 matrix, lower
    eigenvalue first.  The eigenvalue of larger modulus is formed without
    cancellation and the other is the determinant over it, the determinant
    being taken exactly: at a stiff saddle the two differ by many orders."""
    mean, diff = 0.5*(h11 + h22), 0.5*(h11 - h22)
    big = mean + math.copysign(math.hypot(diff, h12), mean)
    if big == 0.0:
        return 0.0, 0.0, (1.0, 0.0), (0.0, 1.0)
    det = float(Fraction(h11)*Fraction(h22) - Fraction(h12)**2)
    small = det/big
    v = (h12, big - h11) if abs(big - h11) > abs(big - h22) else (big - h22, h12)
    n = math.hypot(*v)
    v = (v[0]/n, v[1]/n) if n > 0.0 else (1.0, 0.0)       # eigenvector of big
    w = (-v[1], v[0])
    return (small, big, w, v) if small <= big else (big, small, v, w)


class Block:
    """A proposed launch block.  Everything here is binary64 and decides
    nothing; ``verdict`` asks the backend, which takes the same binary64
    values exactly."""

    def __init__(self, fld: FL.Field, center, e_s, kappa: float, rho_u: float, ratio: float):
        self.fld = fld
        c = np.asarray(center, float)
        es = np.asarray(e_s, float)
        eu = np.array([-es[1], es[0]])
        rho_s = ratio*rho_u
        # binary64 corners, in order: exit+ = 0->1, side = 1->2, exit- = 2->3, side = 3->0
        self.corners = [c + rho_u*eu - rho_s*es, c + rho_u*eu + rho_s*es,
                        c - rho_u*eu + rho_s*es, c - rho_u*eu - rho_s*es]
        self.es = (float(es[0]), float(es[1]))
        self.eu = (-self.es[1], self.es[0])              # the quarter turn
        self.kappa = float(kappa)
        self.rho_u, self.rho_s = rho_u, rho_s

    def verdict(self, b_lo: Fraction, b_hi: Fraction, c: float, max_pieces: int = 6000) -> dict:
        """(C1)-(C4) and convexity, decided exactly by the backend
        (spong_fence_plan_launch_block) in the order convex, saddle inside,
        edges, cone; it stops at the first condition that is not shown."""
        return self.fld.plan.launch_block(
            [float(x) for q in self.corners for x in q],
            self.es[0], self.es[1], self.kappa, float(c), b_lo, b_hi, max_pieces)

    def cone_plausible(self, c: float, n: int = 6) -> bool:
        """A binary64 look at (C2) on a grid, so that the exact test is
        spent only on blocks that have a chance.  Decides nothing.  The
        Hessian is put into the basis (e_s, e_u) with exact arithmetic on
        its binary64 entries: at a stiff saddle g_uu is smaller than they
        are by many orders."""
        k2 = self.kappa*self.kappa
        (s0, s1), (u0, u1) = ((Fraction(x), Fraction(y)) for x, y in (self.es, self.eu))
        c0, c1, c3 = self.corners[0], self.corners[1], self.corners[3]
        for i in range(n + 1):
            for j in range(n + 1):
                z = c0 + (i/n)*(c1 - c0) + (j/n)*(c3 - c0)
                h11, h12, h22 = (Fraction(float(x)) for x in
                                 self.fld.kernel.hessian(float(z[0]), float(z[1])))
                gss = float(h11*(s0*s0) + h12*(2*s0*s1) + h22*(s1*s1))
                gsu = float(h11*(s0*u0) + h12*(s0*u1 + s1*u0) + h22*(s1*u1))
                guu = float(h11*(u0*u0) + h12*(2*u0*u1) + h22*(u1*u1))
                t11, t22, t12 = 2.0*gss - c, -2.0*k2*guu - c, (1.0 - k2)*gsu
                if not (t11 > 0.0 and t22 > 0.0 and t11*t22 - t12*t12 > 0.0):
                    return False
        return True


def saddle_interval(m, q):
    """The saddle's b, enclosed by Sturm refinement (in the backend) of the
    enumeration's own isolating interval."""
    poly = {"B": m.beta, "N": m.N, "H": m.critical_reduced}[q.source]
    iv = sturm.refine(poly, q.interval, Fraction(1, 2**90))
    return Fraction(iv.lo), Fraction(iv.hi)


def find_block(m, fld: FL.Field, q, others, kappa: float, halvings: int = 48):
    """The largest block of a halving sequence that passes (C1)-(C4)."""
    # a saddle at a root of B has a = 0 exactly
    center = (0.0 if q.source == "B" else float(q.a), float(q.b))
    h11, h12, h22 = (float(x) for x in fld.kernel.hessian(*center))
    lam_u, lam_s, e_u, e_s = eigen(h11, h12, h22)
    if not (lam_u < 0.0 < lam_s):
        return {"ok": False, "why": "not a saddle in binary64"}
    b_lo, b_hi = saddle_interval(m, q)
    # half-opening of the cone in position; where the saddle repels much
    # faster than it attracts, kappa is cut so that the block is no wider
    # than it is long
    theta = kappa*abs(lam_u)/lam_s
    if theta > THETA_MAX:
        kappa *= THETA_MAX/theta
        theta = THETA_MAX
    c = min(lam_s, kappa*kappa*abs(lam_u))      # half the smaller eigenvalue of S at the saddle
    reach = min((math.hypot(float(o.a) - center[0], float(o.b) - center[1]) for o in others),
                default=1.0)
    rho = 0.25*reach
    tried = 0
    for _ in range(halvings):
        tried += 1
        blk = Block(fld, center, e_s, kappa, rho, 2.0*theta)
        rho *= 0.5
        if not blk.cone_plausible(c):
            continue
        v = blk.verdict(b_lo, b_hi, c)
        if not (v["orientation"] and v["saddle_inside"] and all(v["side"])
                and all(v["exit"]) and v["cone"]):
            continue
        return {"ok": True, "block": blk, "rho_u": blk.rho_u, "rho_s": blk.rho_s,
                "kappa": kappa, "c": c, "boxes": v["pieces"], "tried": tried,
                "lambda_u": lam_u, "lambda_s": lam_s, "speed2_max": v["speed2_bound"],
                "window": 2.0*blk.rho_s, "reach": reach}
    return {"ok": False, "why": "no block in the halving sequence", "tried": tried}


# ---------------------------------------------------------------- driver --- #

def launch_branch(fld: FL.Field, blk: Block, Y, args):
    """Hand the exit edge of the block to the ladder for one branch."""
    c = 0.5*(blk.corners[0] + blk.corners[2])
    eu = np.array([float(blk.eu[0]), float(blk.eu[1])])
    xi = (Y - c) @ eu
    beyond = np.flatnonzero(np.abs(xi) > blk.rho_u*float(eu @ eu)**0.5)
    if len(beyond) == 0:
        return None, "the trace never leaves the block"
    i0 = int(beyond[0])
    sigma = 1 if xi[i0] > 0 else -1
    pair = (blk.corners[0], blk.corners[1]) if sigma > 0 else (blk.corners[2], blk.corners[3])
    F = fld.descent(0.5*(pair[0] + pair[1]))
    d = pair[1] - pair[0]
    walls = ({RIGHT: pair[1], LEFT: pair[0]} if F[0]*d[1] - F[1]*d[0] < 0.0
             else {RIGHT: pair[0], LEFT: pair[1]})
    top = min(fld.loss(pair[0]), fld.loss(pair[1]))
    start = next((i for i in range(i0, len(Y)) if fld.loss(Y[i]) < top), None)
    if start is None or start >= len(Y) - args.tail - 8:
        return None, "no trace vertex below the exit edge"
    pieces = [] if getattr(args, "certificates", None) else None
    rec = FL.ladder(fld, Y, skip=start, tail=args.tail, max_cells=args.max_cells,
                    gap=0.3, order=args.order, seconds=args.seconds, walls=walls,
                    pieces=pieces)
    rec["_pieces"] = pieces
    rec["exit_edge"] = "exit+" if sigma > 0 else "exit-"
    rec["tied"] = bool(rec.get("first_cell"))
    rec["start_vertex"] = start
    return rec, ""


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("names", nargs="+", help="zoo cases")
    ap.add_argument("--kappa", type=float, default=0.5,
                    help="opening of the cone, in the coordinates F.e_s, F.e_u")
    ap.add_argument("--max-cells", type=int, default=200)
    ap.add_argument("--tail", type=int, default=40)
    ap.add_argument("--order", type=int, default=6)
    ap.add_argument("--seconds", type=float, default=140.0, help="budget per branch")
    ap.add_argument("--blocks-only", action="store_true", help="do not run the ladders")
    ap.add_argument("--saddle", type=int, help="only this saddle (index among the saddles)")
    ap.add_argument("--out", type=Path, help="append one JSON record per branch")
    ap.add_argument("--certificates", type=Path,
                    help="directory for the certificate files of every launched branch "
                         "(scripts/ladder_certificate.py, the reading with straight rungs)")
    args = ap.parse_args(argv)
    for name in args.names:
        m, p = FL.portrait_of(name)
        fld = FL.Field(m)
        pts = list(p.enumeration.points)
        saddles = [q for q in pts if q.kind == "saddle"]
        print(f"{name}: degree of A {len(fld.A) - 1}, saddles {len(saddles)}", flush=True)
        for qi, q in enumerate(saddles):
            if args.saddle is not None and qi != args.saddle:
                continue
            t0 = time.time()
            res = find_block(m, fld, q, [o for o in pts if o is not q], args.kappa)
            if not res["ok"]:
                print(f"  saddle b = {float(q.b):+.6g} ({q.source}): NO BLOCK ({res['why']})", flush=True)
                if args.out:
                    args.out.parent.mkdir(parents=True, exist_ok=True)
                    with args.out.open("a", encoding="utf-8") as fh:
                        fh.write(json.dumps({"case": name, "saddle_b": float(q.b), "block": False,
                                             "why": res["why"], "degree_A": len(fld.A) - 1}) + "\n")
                continue
            blk = res.pop("block")
            print(f"  saddle b = {float(q.b):+.6g} ({q.source}): block half-length {res['rho_u']:.3g}"
                  f" ({res['rho_u']/res['reach']:.2g} of the distance to the nearest critical point),"
                  f" exit window {res['window']:.3g}, eigenvalues {res['lambda_u']:.3g}, {res['lambda_s']:.3g},"
                  f" {res['boxes']} boxes, {time.time() - t0:.1f} s", flush=True)
            if args.blocks_only:
                continue
            for i, br in enumerate(p.branches):
                diag = getattr(br, "diag", None) or {}
                if br.kind != "unstable" or abs(float(diag.get("saddle_b", math.inf)) - float(q.b)) > 1e-9:
                    continue
                Y = np.asarray(br.Y, float)
                rec, why = launch_branch(fld, blk, Y, args)
                if rec is None:
                    print(f"    branch {i}: {why}", flush=True)
                    continue
                pieces = rec.pop("_pieces", None)
                rec.update(case=name, branch=i, term=str(getattr(br, "term", "")),
                           saddle_b=float(q.b), vertices=int(len(Y)), degree_A=len(fld.A) - 1,
                           launch={k: v for k, v in res.items() if k != "ok"})
                if rec["term"] == "capture" and rec.get("cells"):
                    cap = FL.capture_level(m, p, fld, Y[-1])
                    rec["capture"] = cap
                    first = rec["runs"][0] if rec["runs"] and rec["runs"][0]["first"] == 0 else None
                    rec["first_run_reaches_capture_level"] = bool(
                        cap and first and first["bottom_level"] < cap["capture_level"])
                    rec["walls_end_in_basin"] = bool(
                        rec["first_run_reaches_capture_level"] and all(
                            cap["between_saddles"][0] < w[1] < cap["between_saddles"][1]
                            and fld.loss(w) < cap["capture_level"] for w in first["exit"].values()))
                print("  " + FL.describe(rec) + f"  [{rec['exit_edge']}, from vertex {rec['start_vertex']}]",
                      flush=True)
                if args.certificates and pieces:
                    import ladder_certificate as LC
                    A = [Fraction(c) for c in fld.A]
                    B = [Fraction(c) for c in fld.B]
                    for path, kind, fans, arcs, graphs in LC.write_parts(
                            args.certificates, f"{name}-b{i}", A, B, pieces):
                        print(f"      {path.name}: {kind}, {fans} fan pieces ({arcs} arcs), "
                              f"{graphs} graph pieces", flush=True)
                if args.out:
                    args.out.parent.mkdir(parents=True, exist_ok=True)
                    with args.out.open("a", encoding="utf-8") as fh:
                        fh.write(json.dumps(rec) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
