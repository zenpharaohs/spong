# Pocket3 degree-10 rheostat walls

These are the Isabelle theories and exact launch and Taylor transport packets
accepted for all three connections. The final theories prove a complete saddle
connection in the original coordinates, uniqueness in the wider checked
bracket, and a positive derivative of the signed shooting gap at the wall.

| Connection | Saddle coordinates in b, approximately | Exact refined bracket for the chart parameter |
| --- | --- | --- |
| 1 | 0.00000391144 → 0.00005901986 | `3.4843985958118658 < Λ / 2^96 < 3.4843985958118659` |
| 2 | 0.00025018129 → 0.00388379056 | `10.67933869284676996 < Λ / 2^65 < 10.67933869284676999` |
| 3 | 0.016001176 → 0.224672003 | `9.73371364306547726 < Λ / 2^19 < 9.73371364306547728` |

From the repository root, replay the archived packets with Isabelle2026 and
the Archive of Formal Proofs. Set `SPONG_AFP_THYS` to the AFP `thys`
directory, or omit that option if AFP is already registered with Isabelle.

```sh
isabelle build -d "$SPONG_AFP_THYS" \
  -d isabelle -d isabelle/ode -d isabelle/witness \
  -d isabelle/residual -d isabelle/residual/replay \
  -d isabelle/residual/certificates/degree10 \
  Spong_Pocket3_D10_Original Spong_Pocket3_D10_Second_Original \
  Spong_Pocket3_D10_Third_Original
```

With Spong's native extension built, run
`python -m scripts.replay_degree10_wall --connection 3` to regenerate
and replay the third certificate. Use `--connection 1` or
`--connection 2` for the earlier certificates. The
`--prepare-only --write-theories DIR` options write the generated theories
and packets to a directory for inspection.
