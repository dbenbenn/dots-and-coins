# The one rule for strings (`units.cpp`, 26 December 2026, evening) - specification for the integer program and for Lean part C

Replaces the special rules of `ends.cpp`, which has real gaps (`../lean/RESUME.md`, findings; `strtest.py` shows them: 45 % of its strings violate a claim, nearly all in bands cut by the hexagon). Unit of angle: one tile.

**Object.** D = bin x band inside the hexagon, with its area measure: direction u in the bin with density wd(u) = clamp(tan^2 u / ds - l, 0, 1), level sigma = lower end + ds wd(u) v, v uniform in [0, 1].
F_r(t) = mean over D of the length of {f_r = 1} in [0, t]. {f_r = 1} = circle - arcs + lenses, so F_r(t) = t - sum of +-mean_D max(t - end, 0). Digits = differences of F at integers.

**Box.** D is cut into boxes: x in [-1, 1] (direction), y in [-1, 1] (level), z in [-1, 1] (distance, always the whole cell); box weights are exact integrals of wd. In a box an end is
beta = b + p x + q y + v z + quadratic terms + remainder, |remainder| <= del. The density is 1 + k x + remainder, |remainder| <= et.

**Regular box** (the arc exists for all x, y, z). Cross terms with the distance: xz, yz; c = |xz| + |yz|; from here on v means v + k xz/3 in the travel. With m(z) = mean end = b + v z + zz z^2 + (xx + yy)/3 + k (p + xz z)/3, T(m; p, q) = mean of max(m + p x + q y, 0) (closed form `tri`), Phi = its derivative in m (mass that has passed):
1. nodes z_0 < ... < z_P: digits from T(z_j - i).
2. between nodes: for fixed (x, y) the end is linear in z up to zz/P^2, and max(t - end, 0) is convex in the end, so the chord error is one-sided. V = (|v| + c)/P = half the largest travel per sub-interval.
   If |v| <= c (the travel changes sign in the box): at most V/2. If |v| > c: a <= b the two values of Phi, secant s = |T_1 - T_0|, X = s - max(2(|v|-c) a, 2|v| - 2(|v|+c)(1-a))/P, Y = min(2(|v|+c) b, 2|v| - 2(|v|-c)(1-b))/P - s,
   chord error at most min(V/2, X Y/(X + Y)).
3. shape: replacing the quadratic terms by their mean changes T by at most `dq` = 2 (|xx| + |yy|)/3 + |xy| + |k| p'/3 + et (p' + q'), p' = |p| + |xz|, q' = |q| + |yz|, only at grid angles the end can reach.
4. `del` + et (p' + |xx|) + zz/P^2 changes T at reached grid angles and leaves a mean error of that size behind: released at the last reached tile (`rs`).
5. digit range in the cell: a digit is monotone in the end, so per box it lies between the least and the greatest node value (+- dq + del + zz/P^2; if |v| <= c also +- V). Also valid: total node values +- errors of both edges. Take the better one.
**Box with a tangency or a vertex** (after at most DM halvings): nodes from the center; per sub-interval the error is the largest deviation of the (clamped) ends and of their difference, the length, from the chord of the center's ends + travel/4 (an angle past both ends sees the length); the deviation of the length is released.

**Between tiles**: dl(i) = sup over nodes |partial sum of (node digits - interpolation)| + largest chord error at i; partial sums restart where a run ends, the total is released there (dl there = the chord error).

**Pair bound** (`pair.py`, repaired): covariance C[k] with suprema over all shifts holds on the whole angle cell [k, k+1] (node value max(C[k-1], C[k])); quarter tiles deviate by (e(1-e) + l(1-l))/4;
the rounding of the cumulative sums (half a unit) is added to dl everywhere. The other losses may be interpolated in the angle.

**What a proof of `del` needs**: with y = x - l, the end is where S(beta, u, r) = |y|^4 / (4 (u . y)^2) = sigma, equivalently g = r^2 + |l|^2 - 2 r |l| cos(beta - arg l) + 2 sqrt(sigma) (l . u - r cos(beta - u)) = 0. Insert the model:
|g(model)| <= gamma del on the box with |dg/dbeta| >= gamma. The bands of a bin can share one model per (l, bin), polynomial in sqrt(sigma). In `units.cpp` `del` is still measured (27 + 14 points, x 1.3).

**A remainder that can be proved** (`deltest.py`, 24,000 random boxes, none violated; not yet in `units.cpp`): take the Taylor polynomial of degree 2 as the model. Along a ray t in [0, 1] from the center, h(t) = g(model(t)) satisfies
|h(1)| <= |h(0)| + |h'(0)| + |h''(0)|/2 + sup |h'''|/6 (Lean: `Glue.ray_bound`; the first three are rounding of the hints), sup |h'''| by the product rule from |r'|, |q'|, |q''|, |q'''| (q = sqrt sigma), |beta'|, |beta''|, |sin| and |cos|.
Then guess del and check |g(model)| <= gamma del with gamma a lower bound of |dg/dbeta| on **model +- del** (on the model alone it fails; Lean: `Glue.model_near`). Median bound 4e-6 (far) to 2.5e-5 rad (near), 7 times the true remainder;
1.3 % of the boxes need one more split. Not covered: bands cut by the hexagon, where sigma depends on the direction too, so that its derivatives in x enter those of q.

**Tests**: `strtest.py` (range, jumps, all partial sums of single strings against converged digits; 768 strings after the repairs 7-11 of `../lean/RESUME.md`, no violation, and it does find the gaps of `ends.cpp`), `sound.py` (whole pairs).
**Kernel cost**: strings must be computed in the kernel (11 million distinct strings, 5e9 digits: too many to store). `ladder.py`: 12 settings, blocks of 60 s: products + strings about 25 CPU hours at 50 us per end, 50 at 300 us.
