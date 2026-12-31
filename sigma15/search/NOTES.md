# Fifteen points: the averaged inequality with all partners credited (numerical, started 2026-12-25)

**Question.** The inequality behind sigma >= 14 fails for some 15-point sets (best mixture of prices: +1762 on the wrong side). Does a stronger one work?

**The inequality.** Notation of `../paper/thirteen.tex`. Fix a point p_k, a rotation and a direction u. Let M = number of partners j whose region W(x_jk) reaches the
unit circle in direction u, and N_s = number whose region reaches |y|^2 = s. If no copy of the packing covers the set, then M >= 1 always, and
(n-1) 2 sqrt3 = sum_k |U_k| = n pi + 1/2 sum_k (mean over rotations) int du int_1^{hex} ds [N_s >= 1].
Replace [N_s >= 1] by any quadratic q_s(M, N_s) that is <= [N_s >= 1] for all integers 0 <= N <= M, M >= 1. This gives G(X) <= 0 for sets that are not covered, so G(X) > 0 for
all X excludes them. Quadratics give sums over pairs of partners, so G is a sum over triangles. (Old inequality: q = 1 - M + N up to the cap, one partner's N beyond it.)

**Files.** `q.cpp` (counts, annealing), `lp.py` (LP for q against a pool of sets + annealing for new sets), `q1.cpp`, `lp1.py` (pair averages bounded by one-distance
averages), `tp3.py` (triangle certificate: adds sums of squares, as `../fourteen/tp.py`), `sanity.py` (area identity), `valid.py` (sets that no copy covers give G < 0).

**Results** (units 1e-4, floating point, sampled rotations; nothing here is a proof)
- n = 15: G >= about +2490 with one q for all distinct 15-sets found. Clusters of any size are included.
- With one-distance averages only (`lp1.py`): fails, about -2350. The rotation averages of pairs of partners are needed, functions of a whole triangle.
- n = 15, quadratics that also depend on the direction (3 bins): +2581. n = 16: about -340, so quadratics in (M, N_s) are not enough for 16.
- **Triangle certificate for n = 15 exists numerically**: `tp15.log` ends at -470 (bound on -G, negative is good). Stress test `check3.py`, 1.2M fresh triangles with
  sides up to 56, climbing, 131072 rotations: -244. Refinement with finer sampling: `tp15r.log`.
- **Cost of a rigorous proof.** Pair averages are functions of a triangle. `modes.py`: angular modes converge like 1/m, 32 modes miss 10-40 % at r = 2..5, so no cheap
  reduction to one distance. `hybrid.py`: exact averages only for partners both within R0 and one-distance bounds beyond: best possible G is -943 at R0 = 4.1, +312 at 6.1,
  +1458 at 8, +2481 without a limit; the certificate itself needs about 2000 of this. So certified three-variable tables out to distance 10 or so are needed,
  or a better bound for far pairs (their averages are nearly products of one-distance averages; not tried).

- **Semidefinite quadratics fail** (`proj.py`): if the quadratic part of q is positive semidefinite, the averages could be bounded below by projection to angular
  frequencies, one-distance tables only. Best G on the pool: -2312 (32 modes), -1906 (512 modes). The term -N^2 is needed.
- **Pair averages on cells** (`cell.py`, `cellloss` in `cnt.cpp`): in terms of D = M - N and N the quadratic is .071 DD + .078 DN - (small, growing with s) NN. Bounds on cells of radius .002
  around every partner cost about 170 + 20 + 1 for partners at .5-3, 3-6, beyond 6 (median, G about 2480); below .5 the cells must shrink with the distance.
  Plan: distance cells (about 1500), every partner a bit string in the rotation angle for each direction bin; one big-integer product gives the averages of a pair of cells for all angles.
  Estimate: about a million products of 130 x 6 factors of 40 kbit, some hours. Then the triangle check needs a smooth upper bound of the pair term with few modes.
- **The pair term is gentle** (`rough.py`): beyond r = .5 its rms about the mean over the angle is .2-.5 (margin of the certificate: about 1.65 per triangle). It jumps at r = 2 and is sharp in the angle below r = .1.
  `sur2.py build`: 147 distance nodes (double node at 2), 128 modes, a raise per pair of cells: median .2-.6, largest 4.6. `sur2.py train` (`sur.log`): certificate against this fixed bound.
  Training bound and certificate together (`sur.py`) destroyed a good start: Adam moves rarely visited coefficients at full step size.
- **Refined certificate** `tp3_15r.pt`: -857 in training, -405 in the stress test (`check15r.log`), exact pair averages.

- **Directions (corrected 2026-12-25 15:30 CET).** Until then u ran over [0, 30] degrees only; the true average needs [-30, 30]. The old value of a set is that of one chirality, the true one is the mean over the set and
  its mirror image, so old lower bounds over all sets remain valid. Hard sets are nearly mirror symmetric: 15 points +2483, unchanged. n = 16 with the correction and new search: -373 (`w16s.log`), still fails.
- The raise of the smooth bound now depends on the angle (32 bins); with finer cells the loss on the hard sets fell from 540 to 180.

- **Smooth bound, state 2026-12-25 19:30 CET** (`sur2.py`, `T33.pt`: 352 distances, 128 modes, raise in 32 angle bins). The pair term has kinks at distances |lattice length +- 2| (1.464, 2, 3.29, 4, 5.46, ...: a copy of
  the partner starts to touch the unit circle); the grid is geometric around them. Certificate `sur4.pt`: Phi about -0.8, but `stress.py` finds up to +3.3 at (4, 4, .06) and +.7 near other kinks.
  `decomp.py`: the certificate itself is too large there (exact Phi +3.1, the bound costs .2), so it is a training gap. `sur5`: retraining with the counterexamples and samples near the kinks.

**Lessons.** Stress-test with samples at the kinks before believing a certificate. The first LP value (+3150) was wrong: the pool had no clusters of diameter < 0.05, where G was -10900. The kernels need angular modes at the node r = 0,
because the pair averages depend on the angle even there. Exactly coincident points must be left out (they bind the LP without need).
