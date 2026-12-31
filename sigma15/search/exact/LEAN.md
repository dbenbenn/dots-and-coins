# Lean theory for sigma >= 15 that is independent of number formats (26 December 2026)

Everything here is ordinary analysis; no table and no certificate enters. Reuse the geometry of `../../fourteen/lean` (PartS14 and what it imports) wherever it fits.

## A. The inequality
Fixed: X a set of 15 points that no family of disjoint unit disks covers. For a point k, a rotation alpha, a direction u and a level sigma in [1, 4/3): M_j = 1 if the region of partner j reaches the unit circle in direction u, N_j = 1 if it reaches |y|^2 = sigma.
- A1. sum_j M_j >= 1 always (else a copy of the packing covers X). In the 14 proof.
- A2. Area identity: 14 * 2 sqrt 3 >= 15 pi + 1/2 sum_k mean over alpha of int du int_1^{sec^2 u} [sum_j N_j >= 1] d sigma (in the 14 proof with its own integrand; check whether equality or >= is there and what is needed).
- A3. q_l(M, N) <= [N >= 1] for all integers 0 <= N <= M <= 14, M >= 1, for 12 rational quadratics (finite check). q constant on the bands [1 + l/36, 1 + (l+1)/36).
- A4. Expand sum_k q(sum M_j, sum N_j): constant + one-distance terms + sum over ordered pairs of partners. Write it as a sum over triangles: c + S(r12) + S(r23) + S(r13) + V at each corner.
- A5. Certificate step: Phi = that + (positive semidefinite kernel terms) < 0 on all triangles gives a contradiction. As in 14, with angular modes 0..32.
- A6. Diameter: the reduction to sets of bounded diameter from the 14 proof (steps <= 4, so distances <= 56).

## B. Tile lemmas (abstract: a probability space Omega, functions on Omega x R/Z, no geometry)
f, h : Omega -> R/Z -> {0,1} measurable; n cells; a(i) = mean of f over Omega x [i/n, (i+1)/n), b(i) likewise for h.
- B1 covariance. |mean over a tile of f * h - a b| <= sqrt(a (1-a)) sqrt(b (1-b)); one-sided: mean f h >= a b - (a b)^(3/4) ((1-a)(1-b))^(1/4).
- B2 grid angles. For a shift m/n: mean of f(t) h(t + m/n) = (1/n) sum_i a(i) b(i+m) + error, |error| <= (1/n) sum_i w(i) w'(i+m).
- B3 angles in between. For a shift (m+g)/n, 0 <= g <= 1: B2 with the digits b^g of the shifted tiles, and |sum_i a(i) (b^g(i) - (1-g) b(i) - g b(i+1))| <= sum_i |a(i+1) - a(i)| b(i) (1 - b(i)). (Reason: the cumulative mean has slope in [0, 1].)
- B4 distances in between. If a_r = A + e, e(i) = E(i) - E(i-1) + rho(i), |E| <= dl, |rho| <= rs, then |sum_i e(i) b(i+m)| <= sum_i dl(i) |b(i+m+1) - b(i+m)| + sum_i rs(i) b(i+m) (cyclic summation by parts).
- B5 all together: a bound of mean f_r h_s(. + theta) for r, s in intervals and all theta, by the four corner products (bilinear in r, s, linear in theta between grid angles) plus six nonnegative string products.
- B6 far pairs: products with a nonnegative coefficient may be dropped.

## C. Arcs (geometry of one partner) - REVISED 26 December, evening: follow `RULE.md`, not `ends.cpp`
- C1. For sigma < 4/3 no three of the open disks of radius sqrt sigma about l + sqrt(sigma) u meet; so the indicator of the complement is 1 - sum of disks + sum of pairwise lenses.
- C2. The circle |x| = r meets a disk in an arc; an angle is before / after an end by the sign of g = r^2 + |l|^2 - 2 r |l| cos(beta - arg l) + 2 sqrt(sigma) (l . u - r cos(beta - u)) (no arccos needed).
- C3. F_r(t) = t - sum of +- mean of max(t - end, 0); closed form of the mean over a box for an end linear in (x, y), and its derivative.
- C4. The rule for a regular box: `RULE.md` 1-5 (convexity in the distance, tangent gap, shape error, remainder, monotone digits).
- C5. The rule for a box with a tangency or vertex.
- C6. From box errors to dl, rs, up, lo, gr of a string.
- C7. Reduction from all directions to half a sector of 30 degrees, and that the pair mean is even in the angle (found missing by the Lean agent).
Everything should be stated for real-number inputs with inequalities as hypotheses, so that an integer checker can feed it later.
