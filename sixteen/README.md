# Sixteen points: what would it take?

This folder is the working directory of the study as it ended, published so that the ideas are not lost. Paths starting with `../fifteen` refer to [`../sigma15/search`](../sigma15/search); some inputs used there are not in this repository, so not every program runs as it is. `RESUME.md` lists the files, the traps, and where a continuation would start. A summary for readers is at <https://dbenbenn.github.io/dots-and-coins/sixteen.html>.

Numerical study, 31 December 2026. Everything is floating point; nothing here is a proof. Units are 1e-4 of area, as in `../fifteen/README.md`.
G > 0 for every set of 16 distinct points would exclude a counterexample. Every value is the least one found by a search, so the true minimum can only be lower.

## Answer
1. **The averaging method is not the obstacle.** On the worst 16-point set found, about 9.6 % of all turned and shifted honeycombs cover everything (exact covering measure +3,330 of 34,641).
2. **Candidate inequality: a cubic in (M, N) instead of a quadratic.** Same rays, same 12 rings, one table for all sets: least value **+4,690** at 16 points, +2,340 at 17, -340 at 18 (fails; 24 rings gave about 0 in a short run). The quadratic gives -373 at 16.
3. **Its direct proof is out of reach.** Cubic terms are averages over four points (five variables). Rough estimate: 1e5 to 1e7 thread hours with the methods of the 15 proof.
4. **A cheaper form exists, with less margin.** The three-partner part of the cubic can be bounded below, after averaging, by functions of triangles. That gives a pure triangle inequality with least value about +1,000 on a coarse grid (no pair closer than .03). This margin is probably too small for the certificate step, which used about 1,630 units at 15 points.
5. So no idea tested gives a proof at a cost like that of 15. The best next step is to combine the triangle form of item 4 with rotation weights (section 2) and finer grids, and to train a real triangle certificate early.

## Summary
| Inequality | Functions of | Least value at 16 | Judgment |
|---|---|---|---|
| Quadratic in (M, N), 12 rings (known) | triangles | -373 | fails |
| Same, 24 rings | triangles | about -50 | fails |
| Same, 24 rings, no pair closer than .03 | triangles | about +330 | holds, margin too small |
| General kernel in both depths, 6 rings (quadratic there: -1,323) | triangles | -790 | gains about 530; not converged at 12 rings |
| Quadratic chosen per set / point / point and ring | triangles, choice open | at most +1,300 / 1,720 / 1,540 | upper bounds only, still falling |
| Weight 1 + cos 6(alpha - best phase) | triangles, choice open | about +1,210 (short run) | holds, but the phase is an optimum |
| Best 5-degree window of rotations | triangles, choice open | +1,490; no pair < .1: +4,760 | holds; no provable way to choose the window |
| Phase from a pair sum | triangles, rule explicit | +630; no pair < .1: about +1,280 (8 harmonics, also local phases) | holds, margin too small |
| **Cubic in (M, N)** | four points | **+4,690** | holds; proof too expensive |
| Quartic in (M, N) | five points | about +8,300 | holds; hopeless cost |
| **Cubic, three-partner part bounded by triangles** | triangles | about +1,000 on a coarse grid (no pair closer than .03) | holds on what was searched; margin too small as it stands |

![Worst sets](worst.png)

Coordinates are in `worst/`. The cubic is equally bad on several kinds of sets: tight blobs of diameter .12, sets of diameter about 3.2, and pieces of a triangular lattice with spacing about 1.47 (the 17-point panel shows one). The exact measure is worst on 16 points spread over about one unit disk (diameter 1.97).

## 1. Estimates that use more than the counts
- **General pair kernel** (`xq.py`): sum of A(d_j) minus a sum of B(d_j, d_l), with d the depth a partner reaches on the ray. On the same 6-ring grid it gives -790 against -1,323. It costs the same tables as 15. At 12 rings the LP did not converge, so I have no number there.
- **More rings help the quadratic**: -340 at 12 rings (this study's search), about -50 at 24.
- **A tree of partners per point** (`tree.py`): +1,750 to +3,900 on the hard sets, not searched adversarially. One point can choose a tree by itself, but a certificate over triangles cannot see that choice.

## 2. Weights over rotations, other packings
- For a set that no copy covers, G <= 0 holds at **every single rotation**. Any nonnegative weight is allowed, and it may depend on the set.
- G varies strongly with the rotation for spread-out sets: one had mean +1,260 and range -5,100 to +7,600. For tight clusters it does not vary, so clusters limit every value over all sets.
- **Explicit rule** (`rule.py`): Z = sum over pairs of g(r) e^{6 i phi}, weight 1 + cos centered at the phase of Z. Tables needed: three times those of 15 (mean, cosine, sine), so roughly 3,000 thread hours with the old method.
- **Shape of a proof.** If |Z| >= z, turn the set so that Z is real; the check stays one per triangle, with the minimum over its orientation in closed form. If |Z| < z, the uniform average must do it: on sets with Z near 0 and no pair < .1 it gives about +2,060 (`zzero.py`).
- **Gap in that proof.** "|Z| is small" cannot enter a triangle certificate linearly, because averaging over rotations removes it. A substitute such as the sum of |Z_k|^2 over the points is a triangle function, but I have not tested it.
- **Stretched lattice** (`stretch.py`): the covered share fell for each of the 15 sets tested, from 10.2 % to 9.2 % at 0.2 % stretch on the worst one. Rejected. I did not test mixtures with other packings, or weights over shifts.

## 3. Higher order
- **Exact limit** (`run.py any`, CAP=0): the average of the exact indicator equals the measure of the covering positions. Least value found +3,330.
- **Cubic** (`run.py c`): only M^3 and M^2 N are needed; with these alone +4,260. Cubic terms in the 3 innermost rings only: at most +3,070; in 6 rings: at most +4,170.
- **Near partners only** (`near.py`): cubic terms restricted to partners within 4.1 give at most +3,360, within 3 at most +1,460 (upper bounds on 88 sets).
- **Checks.** The table is below [N >= 1] for all 1 <= N <= M <= 15 to 2e-14. On the known 37 points that no copy covers, the best valid cubic gives -8,415, negative as it must be (`validc.py`). A separate stress search from symmetric sets, lattice pieces, clumps and hard 15-point sets plus a point (`stress16.py`) found one lower set, which was then trained on. Clusters shrunk to 1e-9 stay far above the minimum (`shrink.py`).
- **Trap.** Exactly coincident points give values down to -13,000. They are not 16 distinct points and not a limit of distinct ones. Keep a least distance (2e-4 here).
- **Cost of a direct proof.** The 15 proof has 1.3 million pairs of distance cells at 1,024 angles, about 1,000 thread hours. The same resolution for triples of distances and two angles is about 1e4 times more values or beyond. Measured: one triple of distances with all angles at 256 modes takes 2.3 s (one thread, float).

### Cubic turned into a triangle inequality (new)
- Away from the base point the three-partner average is tiny: -.1 +- .15 per triple beyond distance .5, against -1.2 +- 1.8 closer in (`quad.py`).
- So ask for T3(x1,x2,x3) >= u(x1,x2) + u(x1,x3) + u(x2,x3) **after averaging**, not ray by ray. A joint LP chooses the cubic and u (`sur2.py`, adversary in `sur3.py`).
- u = ring-wise pair averages plus a function on a coarse grid of distances and angles. Without the grid part: at most +500.
- Results:

| Grid for u | Sets | LP value | Worst new set in the last round | Worst violation of the triple bound (fresh climb) |
|---|---|---|---|---|
| coarse (12 distances, 6 angles) | no pair < .03 | **+1,010** | +1,034 (settled) | -.045 |
| finer (17 distances, 7 angles) | no pair < .03 | +1,420 | +1,060 (not settled) | -.27 |
| coarse | all | +760 | -9,630 (not settled) | not measured |
| finer | all | +1,300 | -7,990 (not settled) | not measured |

- The first two rows were repeated with fresh rotation samples (`final.py`): +1,002 and +1,410. No triple inside their 12 worst sets violates the bound. Triples elsewhere still do, slightly, so u needs a little more slack.
- For all sets, clusters below .03 included, this inequality is **not** established even numerically: the adversary still found bad sets when the runs ended.
- A finer grid gives more, so the limit of this route is above +1,000. I do not know how far.
- **Cost.** Pair tables as for 15, plus one new check in five variables, T3 >= u + u + u. Its slack is .3 in the median. Rough count (`boxes.py`, distances up to 12): 6e10 boxes for the easiest 90 % of the volume, far more near the kinks. That is too many today; a larger slack (.1 per triple costs about 730 units) or a smoother split is needed.

## 4. Cheaper pair bounds
- For fixed direction and ring a partner is a set of arcs in the rotation angle, so its Fourier modes are explicit. By Parseval the tail of one partner is (mean) - (sum of the squared modes kept), and by Cauchy-Schwarz the error of a pair is at most the square root of the product of two such tails. **Only one-distance numbers are needed** (`four.py`).

| Distances | Rigorous tail, 1,024 modes | True error | Tail, 4,096 modes |
|---|---|---|---|
| .8, .8 | .085 | .053 | .017 |
| 2.3, 2.3 | .31 | .12 | .06 |
| 3.9, 3.9 | .50 | .18 | .10 |
| 11, 11 | 1.38 | .43 | .28 |
| 50, 50 | 5.0 | .82 | 1.15 |

- Against the existing table `../fifteen/T40.pt` (28 pairs of nodes, 128 modes): median of the largest error .13, worst .35. I did not decode the packed `.row` files of the final proof.
- **Cost:** .11 ms per pair of distances at 1,024 modes (one thread, float, 24 directions), against about 2.8 s per pair of cells in the 15 proof. The two are not the same task: the proof also covers whole cells and uses exact arithmetic.
- **Missing:** the bound over a cell of distances. The strips used at 15 are products of the same kind, so the same transform should apply; not tested. This is also the best lead for a kernel-only proof of 15.

## 5. Splitting the configuration space
- The quadratic is limited by near-coincident points. Excluding pairs closer than .03 lifts 24 rings from about -10 to +340 in equal short runs; excluding more (.1, .3) gains nothing further.
- Two points at distance d can be treated as one point with a disk of radius 1 - d. By the length of the disk's edge that costs the 15-point bound about 630 units per .01 of d (calculated, not run), against a margin of 2,490 of which the certificate used about 1,630. So d up to about .01 looks possible with a retrained 15 certificate, not .03.
- Splitting therefore helps only together with another idea.

## What the obstruction looks like
Quadratics fail on two kinds of sets at once: clusters, where M is large, and medium-size sets with many distances equal to 2, where M is 2 or 3 and the parabola wastes most. The true three-partner information is needed there, and it is five-dimensional. Averaged surrogates recover only part of it.
