# Part D prototype: how many boxes does the triangle check need? (2026-12-26, floating point)

`export.py` writes the tables (`./py box/export.py T33.pt cert/sur5.pt box/s5.bin`, 941 MB, not in git) and compares the assembled Phi_T with `sur2.py`: they agree up to the sampling noise of
the ORIGINAL (16k rotations: median .13, up to 1.1 per triangle; with 256k samples the difference is about .1). So margins quoted from `stress.py` are uncertain by some tenths.
`bb15.cpp`: boxes in the three sides, may span several cells of T; first-order expansion in the sides and cos(angle), slopes absorbed in the one-side tables (the form of the 14-point Lean leaf).
`thin.cpp`: triangles with shortest side c <= CT, in coordinates (a, c, phi); the angles at the two ends of c are maximized together. Covers c down to 0 (T and the kernels are constant below .001; the
one-side function is taken constant there, not justified yet). `test.py`, `testthin.py`: bound >= value inside random boxes, no violation.

Result with `CT=.1 RT=1`: target = proved upper bound for Phi_T.

| target | leaves, sides (`bb15`) | leaves, thin (`thin`) | unresolved |
|---|---|---|---|
| 1 | 222k | 2.13M | 0 |
| 0 | 604k | 2.33M | thin: 8 roots, bounds up to +.53 near (2.005, 2.0, .06), (3.4697, ., .095), and (.0015, ., .0008) |
| -.3 | does not finish | 2.65M | many |

So D costs about 3M leaves (14 points: 1.27M), affordable. But the maximum of Phi_T for `sur5` is about 0, not below -.05: the certificate must be retrained, using the unresolved boxes as training triangles.
Without the thin coordinates the count was 57M, nearly all of it at c < .01.
