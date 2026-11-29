# Pocket3 degree-10 rheostat walls

The archived Isabelle theories and exact launch and Taylor transport packets
prove a complete saddle connection in the original coordinates for each of
the three wall pairs. Each connection occurs at exactly one positive
rheostat parameter, and the derivative of the signed shooting gap is positive
there.

| Connection | Saddle coordinates in b, approximately | Exact refined bracket for the chart parameter |
| --- | --- | --- |
| 1 | 0.00000391144 → 0.00005901986 | `3.4843985958118658 < Λ / 2^96 < 3.4843985958118659` |
| 2 | 0.00025018129 → 0.00388379056 | `10.67933869284676996 < Λ / 2^65 < 10.67933869284676999` |
| 3 | 0.016001176 → 0.224672003 | `9.73371364306547726 < Λ / 2^19 < 9.73371364306547728` |

## Excluded saddle pairs

The three remaining decreasing-b pairs are excluded for every exact
rheostat parameter Λ > 0. Isabelle isolates each zero-amplitude source saddle
and proves that its decreasing-b unstable branch lies strictly inside the
corresponding rectangle at all sufficiently early finite times. Loss
dissipation puts the branch below the saddle's loss, and exact polynomial
checks establish the sign of its amplitude and the trapping inequalities.

| Source saddle b, approximately | Candidate target b, approximately | Exact lower bound on branch b |
| --- | --- | --- |
| 0.00025018129 | 0.00005901986 | 7/100000 |
| 0.016001176 | 0.00388379056 | 19/2000 |
| 1.023464304 | 0.224672003 | 3/4 |

Each candidate target lies below its branch's lower bound. The
`pocket1_no_connection`, `pocket2_no_connection`, and
`pocket3_no_connection` theorems use the target bounds from the three
original-coordinate wall certificates above.

## Six-pair classification

`degree10_global_six_pair_classification` states all six results for the same
original-coordinate loss and definition of saddle connection. For each
wall pair it proves an exact parameter in the refined bracket, a positive
derivative of the shooting gap there, and exclusion at every other positive
parameter. It excludes the other three saddle pairs for every positive
parameter.

The endpoint isolators identify the same saddles for all positive rheostat
parameters in normalized amplitude coordinates. The exact-strip theorems
confine every complete connection to the open interval between the two
saddle b-coordinates. The archived reference connection has strictly
increasing b throughout that interval.

At each saddle the limiting slope of any competing orbit is the positive
slope for the appropriately oriented saddle linearization. Those slopes
increase strictly with Λ². For distinct parameters the inequalities put
the competing orbit on opposite sides of the reference near the two
saddles. The one-way crossing rule rules out that change of sides.
The comparison allows a competing orbit to reverse its b-direction
inside the strip.

## Isabelle replay

From the repository root, replay the archived packets with Isabelle2026 and
the Archive of Formal Proofs. Set `SPONG_AFP_THYS` to the AFP `thys`
directory, or omit that option if AFP is already registered with Isabelle.

```sh
isabelle build -d "$SPONG_AFP_THYS" \
  -d isabelle -d isabelle/ode -d isabelle/witness \
  -d isabelle/residual -d isabelle/residual/replay \
  -d isabelle/residual/certificates/degree10 \
  Spong_Pocket3_D10_Classification
```

With Spong's native extension built, run
`python -m scripts.replay_degree10_wall --connection 3` to regenerate
and replay the third certificate. Use `--connection 1` or
`--connection 2` for the earlier certificates. The
`--prepare-only --write-theories DIR` options write the generated theories
and packets to a directory for inspection.
