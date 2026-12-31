# Part C: a certified bound for the pair term (design, 2026-12-26)

Notation: `README.md`. For a partner at distance r let f_r(alpha, u, sigma) in {0,1} be D (reaches the unit circle, not level sigma) or N (reaches level sigma), alpha = rotation, u = direction, sigma = level
inside one of the 12 bands. The pair term is a sum over bands of K-weighted integrals of f_r(alpha) h_s(alpha + theta), with 2 q3 on DD, 2 q3 + q4 on DN and ND, 2 (q3 + q4 + q5) on NN.

**Tiles.** Tile = rotation cell x direction bin x (sub-)band. Digit a_r(tau) = mean of f_r on the tile. For theta a multiple of the rotation cell, tiles go to tiles, and on each tile
|mean(f h) - a b| = |covariance| <= sqrt(a(1-a)) sqrt(b(1-b)). This is Cauchy-Schwarz, valid for either sign of K. Zero if one partner is constant on the tile.

**Between grid distances.** For r in [r0, r1] write a_r = (linear interpolation of a_r0, a_r1) + e_r. Then sum a_r b_s = (bilinear interpolation) + sum e_r (interpolated b) + sum a_r e_s. Cut the circle into runs where e_r
is not zero; inside a run sum by parts: |sum e_r b| <= sum |E_r| |b(tau+1) - b(tau)| + |rest| b(end), E_r = partial sums inside the run, rest = total of the run. Everything is again a sum of products of
nonnegative strings, one from each partner, so it holds for all theta at once and comes out of the same big-integer product. The loss needs both boundaries in the same place: second order for boundaries that cross.

**Angles between multiples of the cell**: the same with the shift as the parameter; measured .003-.012 per pair, not included in the tables yet.

**T.** T is bilinear on its nodes, the C grid refines them, so T >= U at pairs of C grid nodes, for all angles, is enough.

**Adaptive refinement (26 December, 14:50 CET; replaces the uniform grid of `buildR.py`).** Every pair of distance cells gets its own step, rotation cells and bins, from the budget of its triangles: see the top of `PLAN.md`.

**How to make the distance error exact (design, not tried).** Fix u and sigma. f_r(alpha) = 1 iff the point x = r e^(i alpha) is outside all disks of radius sqrt(sigma) about l + sqrt(sigma) u, l in the lattice. So the set {f_r = 1} is a union of arcs with ends
beta(r) = arg c +- arccos((r^2 + |c|^2 - sigma) / (2 r |c|)), c = l + sqrt(sigma) u. The partial sum of the digits up to cell i is F_r(i) = integral of f_r over [0, alpha_i] = a sum of clamped arc ends, averaged over the tile. Hence
E_r(i) = error of linear interpolation of F_r(i) in r: at most (Lipschitz constant of beta) * step / 2 if an arc end passes alpha_i while r runs through the cell, else only the curvature term step^2 max|beta''| / 8.
The measured maxima are about half of that first constant; doubling them costs a factor of about 2 (`SLACK=2`). Trouble spots: beta'' is unbounded where the circle |x| = r touches a disk, i.e. at the kinks |l +- 2|, where cells end anyway, and at the
tangencies for other u.

## Measured
- Loss per pair at 16 bins (of the half sector), 1024 cells, 1 band, step min(.0054 r, .016): median .31; crossing boundaries only.
- Nearly coincident partners (equal distances, small angle): the boundaries are parallel, the loss is of FIRST order, 5-8. Needs much finer tiles, but only for pairs with |r - s| < .2.
- Distances < .3: a partner covers a level band partially for all rotations, so sub-bands are needed (4: loss at .01 from 4.3 to 2.4; twice the bins: about half again).
- Beyond 14: step .05 and 2048 cells: .5 with a near partner, 1.4 with a far one.

## Gaps between the tables (`box/buildR.py`) and a proof
1. (Measured since: `box/feats5.py` takes maxima over the cell; about a third of the pairs need one level more.) e_r is evaluated at the middle of the cell only, and sqrt(a(1-a)), |b(tau+1)-b(tau)| at the ends only; a proof needs the maximum over the cell (enclosures of the digits).
2. The digits themselves have to be proved. Most are 0 or 1; per distance, bin and level about 20 boundary points, so of the order of 10^7 boundary points in all. Counted (`box/digcount.py`): 3.4e7 digits that are neither 0 nor 1, in 1.7e7 pieces, two thirds of them beyond distance 9. If one costs tens of microseconds in the kernel (assumed, not measured): of the order of an hour.
3. Digits are sampled (4 x 4 points per tile) and in floating point; rounding to 8-10 bits is another small loss.
4. The one-side function is taken constant below r = .001; two points closer than that need a separate word (or a clamped T and a limit argument).
