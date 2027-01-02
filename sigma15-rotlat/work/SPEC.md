# Specification of the four parts (31 December 2026)

Read first: `BRIEF.md` (goal and RULES, binding), `PLAN.md`, `RESUME.md`, `lean/{Avg,Copy,Far}.lean`. The interfaces are in `Far.lean` (`FarBounds`, `ser1`, `ser2`, `s3`, `v3`, `nb`). Do not change `Far.lean`, `Avg.lean`, `Copy.lean`; ask the coordinator.

## Common facts
- Lattice L in true coordinates: (2,0), (1,s), s = sqrt 3; in Lean PQ coordinates (x1, x2/s), `latPt i j`. kappa * (PQ area) = 1e4 * (true area).
- For a partner at X (relative position) and a unit direction u: g(X,u) = min over c in X+L, c.u > 0, of |c|^2 / (2 c.u). The region W(X) is {rho u : rho < g}. fM = [g >= 1], fN(rho u) = [rho < g] (for rho >= 1), D = M - N. Weak functional: bands l = 0, 1, 2: rho^2 in [1 + l/36, 1 + (l+1)/36), inside the hexagon (rho cos(angle to the nearest multiple of 60 degrees) <= 1). Coefficients: `OneRule.lean`.
- `tor.cpp`/`tor_.py`: these functions on the torus with exact radial integrals. `maj3.py` (`lift`): majorants with bounded spectrum. `jmaj.py`: the whole far bound in floating point.
- Symmetry: turning by 60 degrees, reflection, X -> -X, lattice shifts.

## Budget (train units, the units of `s3`, `v3`)
|quantity| limit | with majorant (|q| <= 40) | allowed |
|---|---|---|---|
| t1: s3 | 5.54 | 6.68 | 6.91 |
| t2: s3 + nb/2 | 5.84 | 7.03 | 7.22 |
| t3: s3 + nb | 6.13 | 7.37 | 7.53 |
| B: nb | .585 | .745 | .77 |
| J(z) - limit | 0 | 2.3 to 2.6 (|q| <= 24, |m| <= 60) | 3.0 |
| E(z) - limit, E = s3 + v3(r,z,phi) JOINTLY (changed 18:05) | 0 | 1.39 to 1.66 (|q| <= 24, 60 modes, resp. 16, 48) | 1.97 |
Windows of z: (.2,.7), (1.42,1.6), (1.98,2.06), (3.25,3.45), (3.65,3.9).

## Part A: triangles (`Tri*.lean`)
From `Facts`/`Dat.OK` for the near data (n = 15, L = 12, b15, q15; see TriF, TriS, TriK*, StoF, StoI in Sigma15) and `FarBounds`, prove `FactsR 15 12 3 56 b15 q15 c kappa C0`, given a decidable check `farOK` of the certificate and the constants. Then `copy_of_facts` gives the theorem for card <= 15.
- Largest side <= 56: `Facts.tri` and monotonicity of `Phi` in S, T.
- The certificate is constant beyond the last node 56 (check `Cer.cert`), and modes >= 1 vanish there, so P(x, y, u) = P0(56, y) for x > 56.
- One far side: x in (56, 112], y, z <= 56. P(y,z,cos) + T(y,z)/2 from `Dat.OK.corner`, sides from `Dat.OK.side`, constants t1 + 2 B, or E(z) + B when z is in a cell of E (E contains s3; the smaller side z only, that is what the training assumes). At fixed angle the bound is bilinear in the cell, so vertices suffice; only angles that allow x > 56 count. Margin in floating point .19 to .46 in train units.
- Two far sides: a check in z only, with J(z) in its cells and 2 t2 + 2 B elsewhere. Three far sides: 3 t3, one number.
- Needed lemma: v3 r s th <= nb r, <= nb s, <= (nb r + nb s)/2 (K00, K01 >= 0 >= K11, D >= 0, N >= 0).
- A stand-alone Python version of the far check (certificate .pt + near table state) is wanted early, so that the coordinator can test certificates.

## Part B: one partner (`One*.lean`)
Find and prove `forall r > 0, s3 r <= ser1 c0S lS r` and the same for `nb` with (c0B, lB). Shells |q| <= 40 or a little more.
Way: s3, nb are means over the angle of functions F(X) on the torus with all symmetries; check P >= F on cells of the fundamental triangle (area .289; side about .001; loss about 160 x half width, wanted total loss of cells <= .12), then the mean of each orbit of waves is a J_0 (Sigma14R/RH: `Sym`, `fold`, `mean_A`, `Kbar_le_poly`).

## Part C: pairs (`Pr*.lean`)
For nodes z_0 < z_1 < ... in every window and series (c0_i, l_i): for z in [z_i, z_{i+1}], t the place in the cell, r > z, phi in [0, pi], r' = opp r z phi:
`v3 r z phi + v3 r' z (ang r' z r) + v3 r r' (ang r r' z) <= (1-t) ser2 c0_i l_i r phi + t ser2 c0_{i+1} l_{i+1} r phi`,
and the same with only the first term, for E.
Way: the left side is the mean over alpha of H(R_a x, R_a w), x at angle phi, w = (z, 0), H = pair(X,w) + pair(X-w,-w) + pair(X, X-w) on torus x angle x z. Check P >= H on cells, P by separable summation at fixed angle, H by sparse lists over directions (only about 9 % of the directions are active for a given X). Mean of a wave cos(2 pi q.X + m psi + phase) is J_m(2 pi |q| r) cos(m phi). FIRST a prototype in C++: loss of cells against cost, choice of |q|, |m|, spacing of z, total thread hours. Total loss over the limit wanted at most .55 for the sum (majorant + cells + interpolation in z) at z = 2, less elsewhere.

## Part D: Bessel functions and scans (`Bes*.lean`)
Given integer series: prove `one1`, `one2`, `one3`, `rem` from lS, lB, and `two`, `pair` from lS and the series of part C.
- J_0 beyond 188 is in Sigma14R/RF, RG (energy method, amplitude, phase); J_1 the same; J_m by the recurrence J_{m+1} = (2m/x) J_m - J_{m-1} (stable for m < x; x >= 203 here, m <= 60).
- Scan of r in [56, R1] with bounds between the nodes, beyond R1 the envelope sum |c| sqrt(2/(pi k r)). For S' alone R1 is about 450. For J: joint scan in (r, phi, z) with r' = opp r z phi while it is needed, for large r separate maxima, then envelopes. FIRST a prototype in C++ with the real budget: steps, R1, cost.
- Native code (`native_decide` on compiled definitions) with integers; look at how Sigma15 does it (`lean/native`, `One*`, `Sx*`).

## Working rules
- Lean files: `~/claude/prove2me_workspace/Solutions/Sigma15R/`, prefix as above, copied to `lean/`; prototypes in `rotlat/<part>/`. One notes file per part: `rotlat/NOTES-<A|B|C|D>.md` (state, proved, measured, next), kept current. Only the coordinator edits RESUME.md, PLAN.md, SPEC.md. Commit only your own paths (`git commit -- paths`), push; on a conflict `git pull --rebase`.
- Compile with `LEAN_PRIORITY=8 lake env lean -o .lake/build/lib/lean/Solutions/Sigma15R/X.olean -i ... Solutions/Sigma15R/X.lean` in the workspace. No `lake build` of everything, no edit of the lakefile, nothing in Sigma15 or fifteen-run is changed.
- At most 2 threads per part for non-Lean work on this machine without asking; no Lean process above 8 GB without asking. Anything over 15 minutes through `section.py run` (see BRIEF.md). No bulk run before the coordinator has the thread-hour estimate.
- Test every claim by itself against `tor_.py`/`far.py`, worst cases searched, before proving it. No `sorry` in what is reported as proved. Publish nothing.
