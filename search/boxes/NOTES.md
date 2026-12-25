# Branch and bound: every n points lie in a translate of S (2026-12-21)

Only `bnb2.py` and `bnb4.py` are included here; the other versions mentioned below are not.

Torus T = R^2/L, L = Z(2,0) + Z(1,sqrt3). X lies in a translate of S iff some u has d_T(u, x) < 1 for all x in X.

## Versions
- `bnb.py` (v1): lattice-coordinate dyadic squares (60-degree rhombi), x_1 = 0, Morton order on the rest.
  Bugs fixed: u rounded to the 1/2^14 grid lost more than the margin (now 1/2^(LMAX+8)); lift iteration stuck in poor
  basins (now grid-seeded restarts).
- `bnb2.py` (v2): fundamental domain [0,2) x [0,sqrt3) in coordinates (x, t), Cartesian (x, sqrt3 t);
  exact test 4 dX^2 + 3 dT^2 < SU^2.  Closest pair at 0 and x_2 in the 30-degree sector (D6), prune boxes with a pair
  surely closer than |x_2| (valid for n >= 5: needs closest-pair distance <= 1).  Split rule 0 = largest cell,
  support cell among ties.  Rule 1 (support cell) and rule 2 (largest non-fitting cell) both pathological.
- `bnb3.py`: Helly-triple certificate. Certifies nothing: the corner-union MEC is fixed by <= 3 corners, so the
  failing triple is the single-u failure.  Dropped.
- `bnb4.py` (v4): v2 with binary splits (halve x, then t).  `par.py` / `run_frontier`: BFS frontier + numba prange.

## Leaves (certified boxes), no failures anywhere
| n | v1 | v2 | v4 |
|---|---|---|---|
| 5 | 10,562 | 2,265 | 1,543 |
| 6 | 159,439 | 26,843 | 17,611 |
| 7 | 3,032,269 | 429,435 | 299,286 |
| 8 | - | 9,086,966 | 5,970,825 (93.6 s, 24 threads) |
| 9 | - | - | 142,568,287 (2201 s, 28 threads; 334M nodes) |

Growth per added point 11.4, 17.0, 20.0, 23.9 (v4), rising by ~3.5-4 per point.
Extrapolated leaves: n=10 ~4e9, n=11 ~1.3e11, n=12 ~5e12, n=13 ~2e14 (nodes ~2.3x leaves).
At the n=9 rate (1.5e5 nodes/s on 28 threads) n=12 is ~2 CPU-years; a GPU port (30-100x) plus cheaper restarts
(~10x) would make n=12 days and n=13 months to a year.

## Why so far above the Monte Carlo "ideal"
A leaf needs each whole cell inside the unit disk about u, with the point anywhere in its cell: a point of slack r
needs cell diameter <= r (alignment, ~4x area vs a centered disk of radius r), plus size steps (~1.4x binary) and
rectangle vs disk (~1.6x): ~9x per point, matching the observed 6-10x.  The MC ideal is also heavy-tailed
(E[1/r^2] near the boundary) and so optimistic.

## Side fact
T \ D(x) has area 2 sqrt3 - pi = 0.3225; ten of them (3.225) cannot cover T (3.464): every 10 points lie in a
translate of S by area alone.

## Deep (grid-seeded) search
n = 7: rescues 29% of the nodes it runs on, nearly all with hint radius in [1, 1.01).
Cost ~155 us/node/thread at n = 8, dominated by the 512-point grid search.
