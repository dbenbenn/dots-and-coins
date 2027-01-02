# sigma_rotlat >= 15: plan and findings (started 31 December 2026)

Units: `Phi_tr` of `box/train2.py` = 2 Phi of Lean. "far" = distance > 56.

## The chain of statements
1. `averaged` (Sigma15/Avg.lean) has no diameter bound: if no copy covers the set, sum_k (C + sum_j S(r_kj) + 1/2 sum_{j,l} V(r_kj, r_kl, th)) <= 2 (n - 1).
2. Only `Facts.one`, `.pair`, `.tri` stop at 56. With them for all distances, `small_cover` goes through word for word and gives one copy (alpha, u) for every injective p : Fin 15 -> PQ.
3. `Sigma14R.RZ.mot` and the end of `copy_of_negAll` turn (alpha, u) into the isometry of `densestPacking`; sets of fewer points are filled up. Statement parallel to `fourteen_rotlat` (Sigma14R/RY.lean).
So everything is in the far bounds and in the triangles with a side > 56.

## Far field, measured
- S(r) -> 3.37 (sup beyond 56: 4.5). T(far, far) -> -.40, T(far, z) and T(x, x + w) in `phi1.py`.
- **cert-o31, continued by its constant, has room with the TRUE far values**: Phi <= -8 (worst third side z = 1.464), three far sides -21.7. So margin is not missing in truth; the question is only what can be proved about far pairs.
- What costs: N N' in the bands >= 3. Trivial bound min(E N, E N') is 4.4 to 5.4 per corner, true about .16; allowed at most about 2. At exact relations between the partners (x' = turned x by 60 degrees) the true value is a good part of the trivial one, so there is no cheap factor.

## The scheme
**Weak far terms.** For a partner at r > 56 count N only in the bands 0-2 (the functional with L = 3). Pointwise valid, since the rule is only made weaker for larger N in the bands >= 3. In Lean the far terms are `Sterm 3 b q`, `Vterm 3 b q`; `averaged` must be proved again with a near/far division of the pairs.
Limits: S' -> 5.55, sup beyond 56 about 6.6 (at 57-59); NN remainder at most .6-.73 per corner; the DD and DN terms are >= 0 and can be dropped.
- Dropping them everywhere: infeasible by about +2.2 after training (two far, third side near 1.46 or 2.0).
- With pair credits for z <= 4.2 (third side of a two-far triangle) training succeeds. Bounding S' and the pair terms one by one with loss .5 on each is too weak (about 0), with .75 it fails (+.36): they are correlated.
- Joint sup J(z) of S'(x) + S'(x') + the three corners, over r >= 56 (sampled): 1.2 to 1.45 above its limit. Training with limit + 1.9 or 2.1 in the windows succeeds, so the proof of J may lose about .5-.8.

Steps (each to be tested by itself):
- P1 S'(r) + NN remainder: fine table on the torus, scan of circles r in [56, R1], majorant with Bessel bounds beyond. Loss allowed .2-.3. Variation: loss about 160 x half width of a cell, so cells of about .002.
- P2 table of G(v, v') of the pair terms on T^2 x T^2.
- P3 scan of J for r in [56, ~250], all angles, z in the windows.
- P4 larger r in the windows: low-degree minorant (waves |q| <= 2) with bounds of |J_m|.
- P5 Lean theory: `averaged` with near and far partners, the far facts as a structure, one copy, filling up to 15 points.
- P6 retrained certificate through the complete triangle check, and the triangles with far sides.
Status: floating point only; nothing here is proved.

**Update, 17:55.** P1-P6 are now the parts A-D of `SPEC.md`. Everything far goes through band-limited majorants on the torus and Bessel series (no tables of pairs beyond 56). With majorants instead of the truncated series the joint bound is 2.3 to 2.6 above its limit (z = .6, 1.464, 2.001), allowed 3.0.
