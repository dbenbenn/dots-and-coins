> **Read `RULE.md` first**: `units.cpp` (LIBR=units) replaces `ends.cpp`, which has gaps.

# Exact strings for part C, and the hybrid inequality (26 December 2026, afternoon)

Notation: `../README.md`, `../PARTC.md`. Double precision, all known error terms explicit; not yet integer arithmetic, not yet Lean.

## 1. Far pairs: only the N N' products (this is what we use)
In terms of D and N the pair coefficients are: D D' about .14 and D N' about .08 in bands 1-3, both >= 0; N N' about 0 in bands 1-3 and -.14 to -.04 in bands 4-12.
For a pair with a distance beyond RF, D D' >= 0 and D N' >= 0 are simply dropped; only an upper bound of the means of N N' in 10 bands is needed. The inequality, the one-distance terms, T and the certificate stay as they are.
The dropped means are small (D is about .05 on average) and the D strings, thin and with two boundaries each, caused most of the loss. Far pairs now fit at settings like (2, 1024, 8) or (4, 64, 4) instead of (.5, 2048, 8).

### Tried and rejected: no products at all for far partners
With near partners A (distance <= R0) and far ones B, **[N >= 1] >= q(M_A, N_A) - beta D_B** if q(0, 0) <= 1 and beta >= max(q(0, 0), 0). (If M_A >= 1: q <= [N_A >= 1]. If M_A = 0 and N_B >= 1: q(0, 0) <= 1. If M_A = N_B = 0: some D_j = 1, so <= 0.)
It is true, and for connected sets (steps <= 4) it costs little: G >= 2428 at R0 = 8 (`far.py`). But the triangle check knows nothing about connectivity: for sets of mutually far groups G falls to about 1700 (`far2.py`), a new LP for q and beta
gives at most 1389 (`lpfar.py`), and training stalls at +1.6. The loss comes from the linear credit of far N in bands 4-12. It could still serve beyond 56, or if connectivity is ever built into the certificate.

## 2. Strings from arc ends (`ends.cpp`, `pair.py`)
On the circle |x| = r the set {f = 1} is the complement of disks, indicator = 1 - disks + lenses (no triple overlap for sigma < 4/3). Every term is an arc with explicit ends beta(r, u, sigma).
- Tiles: rotation cell x D, D = part of (direction bin x band) inside the hexagon (exact, no staircase). Digits = means over the tile; an end that is linear in (u, sigma) has a closed form (`tri`), its mean is corrected to second order, the rest is an error term.
- Error terms: quadrature (`qa`, `re`), between distance nodes (`ra`), change of a digit (`dq`, `dr`: at most the weight of the unit). Boxes with a tangency, a vertex or too much curvature (`settol`) are split, at most DM times.
- The distance error is a decomposition e = dE + rho: partial sums E inside a run (times |b(i+1) - b(i)|) and mean errors rho, released where they arise (times b). Carrying rho along the run is much worse.
- **Angles between the grid multiples**: the covariance of the turned partner needs the supremum over all shifts of its tile (`strings2`, from quarter tiles). The old prototype did not take it (a gap). Then sum a_i (b^g_i - interpolation) <= sum |a_(i+1) - a_i| b_i (1 - b_i).
- `sound.py`: 259,000 comparisons with converged values, none below.
- **The old distance losses were mostly noise** of 4 x 4 sampling. The true ones are second order: .01-.3 at step h0, about 4 times more per doubling.

## 3. Cost (`budgets.py`, `fitx.py`, `costx.py`, `costr.py`)
- Kernel, measured with distinct factors: about 60 + .1 * cells microseconds per string product (32-bit slots). Grouping strings into longer products does not help. Large literals must be written in pieces (parsing is quadratic).
- All pairs up to 56: 970 +- 290 CPU hours (more than the 270-410 of the morning: honest covariance, measured kernel times); 90 % of it beyond 14.
- With N N' only beyond RF: see `costx.py` (RF in the environment); numbers in `../PLAN.md`.
