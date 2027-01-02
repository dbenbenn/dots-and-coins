# Part C: pairs (state: 1 January 2027, 2 January, 02:35 CET)

Prototypes in `C/` (floating point); Lean files `Pr*.lean`. Units of `v3` (train units). H = the three corners, E = one corner.

## Proved in Lean (axioms propext, Classical.choice, Quot.sound)
- `PrA`: `Fp x y` (pair term in one position), `Hs x w = Fp x w + Fp (x-w) (-w) + Fp x (x-w)`, `hasAvg_Hs`, `hasAvg_Fs`: the left sides of the bounds are the means over the common angle.
- `PrB`: waves with the direction of the frequency in the phase, `hasAvg_cos`, `hasAvg_sin` (mean = BJ m (wn N r) cos (m phi)), `two_of_le`, `one_of_le`:
  from `Hs x (circ z psi) <= TP p0 l x psi` for all x, psi off the lattice points to `<= ser2 p0 (tser l) r phi`. The sine terms cancel (phi and -phi), the coefficients of `ser2` are the cosine coefficients.
- `PrC`: `Fp_eq` (pair term = kappa times a sum over twelve half sectors), `int_chart` (integral over a half band in the chart y = (s, s t)).
- `PrD`: `Jd` (integrand of one direction), `Jd_bad`, `Jd_good` (bound by `Vd` with the squares `S` of the reach of the nearest discs), `Jd_le_V2`, `Gh_eq` (half sector = integral of `Jd` over `u` in [0,1], over 3).
- `PrE`: one-dimensional rules (`rule_zero`, `rule_const`, `rule_gap`), `rho`, `FF` (disc cuts iff `FF < 0`), convexity of `FF`, `FF_right/left`, chords of `SQ`, `Phi`, `ell_line`, `ell_full`.
- `PrH`: `rule_trap` (the single rule of the checker: trapezoid of a chord between moving ends), `rule_pos`, `inv_ww_chd`, `TB_line`, `Jd_or`, `lines_chd`, `good_right/left/all` (a disc never cuts on one side of an affine end).
- `PrG`: soundness of the integer affine forms of `PrF` (`TM.Mem`: add, sub, mul, sqr, div, ...).
- `PrJ`, `PrJa`, `PrJb`, `PrJc`, `PrM`: soundness of every rule of the planner. `rules_gen A : Rules A (Pgen A)`, and `chartG_spec`: if the planner (run with this invariant) returns R for a chart, then 2∫₀¹ Jd X Y ≤ R.up t / 2^8 at every point t of the cube, for all partners X, Y whose discs the acts hold (`AOK`). Axioms: propext, Classical.choice, Quot.sound.
- `PrL`: 13 discs per partner (lattice vectors with nsq ≤ 12); for nsq x ≤ 2 the others never matter (`far16`), `pd13`. The program uses 13 discs (7 did not suffice near the corners of the Voronoi cell, where nsq x > 4/3 cannot be avoided on a cell) and checks nsq ≤ 2.
- `PrNs.cell_sound`: a cell bound of the program bounds Hs x w (or Fp x w) at every point of the cell (statement below in "Interfaces").
- `PrTp/PrT` (forms of psi, cos, sin, z, w, x; `mem_*`), `PrOp/PrO` (`geq_le`, `boxOK_sound`, `chk_sound`: one Cartesian box, interpolation in z by `sTM`), `PrQp/PrQ` (`cellQ_sound`: near discs scaled by 1/rho around a singular corner), `PrUp/PrU` (sqrt, arctan forms), `PrVp` (program: boxes `cart`, `xp`, `yp`, `wp` = polar around x, x - w, w; covers; `chkV`), `PrVa/PrVb/PrV`:
  **`chkV_sound`**: if `chkV Pgen rules_gen p0_gen bp0 bp1 z0 z1 single tol sp tr n d b = true`, `PSpec bp0 F0`, `PSpec bp1 F1`, `0 <= z0 < z1`, `InBv b x psi z`, z in [z0/2^28, z1/2^28], 0 <= psi <= pi/6, x, circ z psi (and x - circ z psi unless single) off the lattice, then `Gs single x (circ z psi) <= Bes.lin (z0/2^28) (z1/2^28) F0 F1 z` (F0, F1 the TP of the nodes). Proved 31 December 23:50 (axioms propext, Classical.choice, Quot.sound).
- `PrWp/PrW` (namespace `SigmaFifteen.FarR.Sy`): **`reduceJ`, `reduceE`**: if `symOK l0 = true`, `symOK l1 = true`, the inequality on x in [0,2] x [0,1] (PQ), psi in [0, pi/6] (z in [a, b]) gives it for all x, psi (exactly the H of `BesO.hypJ_of/hypE_of`). `symOK`: drops C = D = 0, then a + b even, frequency (0,0) only m = 0 mod 6 with D = 0, closed under (a,b,m,C,D) -> ((a-b)/2, (3a+b)/2, m, C, D) and -> (-a, b, m, C, -D). **The present wave files are symmetric only up to rounding (TP changes up to 4e-6): symmetrize at export with `C/symwd.py IN OUT` BEFORE the shell sums of part D are computed** (change of TP at most 7e-4).
- `PrZp/PrZ` (namespace `SigmaFifteen.FarR.Pair.Z`): the run of one z cell. Roots = base cells of hs = 7: slice k < 44 (J = 256 k), row i2 < 256, column i1 < 256; `rootOK`, `blockOK`; heuristic `spZ` (Float, steers only). **`zcell_sound`**, `zcellJ/E`, **`zcell_allJ/E`** (composed with `Sy.reduceJ/E`: exactly the H of `BesO.hypJ_of/hypE_of` for one cell, given `prep 7 P0 l0 = some nd0`, `symOK`, and all roots true). Axioms: the three plus `Pp.cs_all._native.native_decide.ax_1_1` (P side's cosine table, via tpTM_mem). Part D splits cells into parts (BesQ) and runs them.
NOT proved: nothing open in part C's chain; the bulk run itself (part D's driver) is the rest.

## Cost of the checker, final allow.json (1 January, 00:00 to 01:20)
Real Lean checker (compiled PrZp heuristic), 600 random roots per z cell, OLD test fits (eps = allowed(final) - sup(test fit) - .1). One z cell = 44 x 256 x 256 = 2.9M roots. h/cell = passing roots (boxes x us/box).
|z cell|kind|eps|boxes mean|h/cell|roots not finishing|
|---|---|---|---|---|---|
|.420-.425|J|1.68|6.6|1.1|0|
|.480-.485|J|2.33|1.4|.44|0|
|1.4625-1.465|J|.99|14|1.5|1 (Y point)|
|1.9990-1.9992|J|2.05|24|7.6|1 (Y point)|
|2.0000-2.0005|J|.67|228|96|5 (test fit violated near the W point)|
|2.0025-2.0030|J|1.40|26|4.2|0|
|2.0070-2.0080|J|2.53|8.7|1.1|1 (Y point)|
|1.4625-1.465|E|.97|1.4|.12|0|
|1.9950-1.9955|E|1.17|12|.44|0|
|2.0000-2.0005|E|.68|8.5|2.0|5 (fit violated at the W point)|
|2.0050-2.0060|E|.92|10|.46|1 (fit violated)|
Estimate of the total with violation-free final fits: about 270 to 300 thread hours (J .32-.53 ~45, J 1.447-1.529 ~50, J 1.9976-2.014 ~135 plus 10-30 for 2.0000-2.0005, E ~40). Accepted by the coordinator.
Drivers found and fixed: (1) the z split (E roots 226k -> 21 boxes): probe of the z split near z = 2 and where the interpolation in z spreads by more than .05 (E slice 43 roots 2087 -> 5 boxes); (2) cover triggers by the widths of the variable concerned only (x: x widths; w: psi, z widths; all 7 failing x-lattice roots pass); (3) roots at the Y point (x - w on the lattice): polar boxes around x - w move with psi and z and leave the base cell -> `yp` boxes now carry the x region of their Cartesian box and are skipped when their x lies outside it (PrVp `outX`, proved in PrV), psi/z are split before the Y cover, and the slack of tpTM goes from 1/64 to 1/2 (P side, helper at work; with the patched constant the hard Y roots pass with 1.2k to 18k boxes, against failure before).
Open: violations of the test fits (aa7e refits for the final allow.json, including the W point).

## Singular places, final fits (1 January, 01:50 to 03:20)
- **E next to x lattice points** (part D's 16 failures at E 1.4625, test fit e146): the FIT, not the checker: true Fp (brute force, direction by direction) lies up to ~2 above P + eps in the two high directions at (1,1) and (2,0) (high directions persist to rho .007). aa7e confirms; the final fits take min(hcell, hp + .003) within 1e-3 of the lattice and are checked direction by direction by `maj/singular.py` (E2 max H - P .056, E5 .052, against eps .83 to .93).
- **J at the Y point** (28 roots of c146 failing at cap 100k): the fit is fine (true P + eps - H .6 to .9 in all directions); the CHECKER lost a constant ~1.0 there in yp boxes at alpha ~ 120 deg, where the cut of the near half plane (alpha - 90 deg = 30 deg) meets a lattice symmetry direction (loss per corner a, b, c: .12, .35, .55; ordinary tiny boxes lose ~.2 in all: .07, .08, .04). It does not shrink with rho; it shrinks with the angle width and the relative rho width. Two heuristic defects: the angle of polar boxes was never split (weight h1 pi rho too small), and polar boxes sticking out of the base cell (tpTM none) were split by the floored weights instead of their true extent. Fix in `PrZp.awZ` (commit 9f2b7c8, heuristic only): angle weight 3x its length at radius max(rho, .01) where tpTM is defined, true length (no floor) where not. On the 28 roots (cap 300k, depth 40): weight 1 -> single root (8448,85,171) 158k boxes; 3 -> 28 of 28 pass, mean 55k boxes, 6.4 s; 10 -> 1 fails (depth 40), 49k; 30 -> 1 fails, 58k; 100 -> 5 fail; 300 -> 8 fail.
- **Hard-root samples with the final fits** (`C/hr.sh`, harness `C/lean/PrOT.lean` = real checker, P0 per node from the files; `C/hardroots.py`: 1000 uniform + 1000 next to the singular places per z cell; cap 300k boxes, depth 40): see the table below (filled in as the runs finish).

|z cell|kind|roots|failing|uniform ms/root|singular ms/root|h/cell (uniform part)|
|---|---|---|---|---|---|---|
|.480-.485|J|2000|0|.107|615|.09 + ~.1 singular|
|.32125-.325|J|2000|0|.085|404|.07|
|.420-.425|J|2000|0|.75|642|.6|
|.525-.528125|J|2000|0|-|-|(3158 boxes/root mean)|
|.28-.285|E|2000|0|.012|3|.01|
|.528-.53|E|2000|0|.003|3|.002|
|1.44-1.4425|E|2000|0|.033|8|.03|
|1.4625-1.465|E|2000|0|.168|10|.14|
|1.4825-1.485|E|2000|0|.009|9|.01|
|1.5294-1.53|E|2000|1 (fit: Fp = 0, P dips to -.008 in z, root 25 12 58)|-|-|-|

Final files, second seed (seed 2 unless noted; 0 failures everywhere): E1 (05:40) 9 cells, E2 (03:49) 3 cells, E3 (04:03) 3 cells, E4 (05:22) 9 cells, E7 (04:11, seed 3, spY) 4 cells (.15-.42 h/cell uniform part, singular roots 16-19 ms mean). Snapshots with SHA256SUMS in /home/claude/.cache/rotlatC/hr/snap-*.
The rows above used the files of before 03:30 (not final; aa7e repairs all stretches with a dense search). Singular roots per cell in all: roughly 2000 to 3000, so about .2 to .5 h per J cell on top of the uniform part. Program frozen at commit 9f2b7c8 (1 January ~04:00, coordinator and part D): no module below BesR changes any more; experiments only in copies. Runners: `C/hr.sh K z0 z1 single 3 OUT [DIR]` (harness binary /home/claude/.cache/rotlatC/hr/protV2), `C/many.sh LIST DIR`; file sets are copied into snapshot dirs with SHA256SUMS before a run.

## Near z = 2: the double point (1 January, 04:15 to 05:30)
- Failure: repaired E7 cell 1.997..1.99763, root (0, 255, 127): x at the corner (1,1) AND w within .003 of (2,0). Fit fine (P - Fp >= 1.9 by brute force); heuristic: the w cover came first, x stayed Cartesian at the lattice point (bound stuck at 5.44, radius 0).
- Fix: `PrYp.spY` (new module, frozen modules untouched; commit 0db8d7b): x cover before w cover. Harness `C/lean/PrOTx.lean` (binary hr/protX). E7 with it: 1.997..1.99763 and 1.994..1.995 pass 2000/2000 hard roots (seed 3).
- Double points x in {(0,0), (2,0), (1,1)}, w -> (2,0) (brute force `C/hbrute.py`, over directions and rate ratios): limsup E 5.545, J 11.09 (J continuous in the direction of x - w -> lattice; 16.6 only AT the excluded triple point). Largest value at rho_x = rho_w = 1e-3: E 4.9, J 10.1; 3e-3: 3.75-4.3, 8.3; 1e-2: 1.0-2.0, 3.1-5.7; 2e-2: .7, -2.3. Old test fits: P + eps 1.74 (J c200), 2.08 (E e200q24) there: violated by ~9 / 3.5 -> aa7e seeds the doubly singular region in the refits near 2.
- Boxes containing BOTH singular points (only cells whose closure contains z = 2) cannot resolve directions: the checker proves per corner its worst direction: E 5.06-5.44, J 22.5 (5.6 + 11.2 + 5.7). Decision (coordinator, aa7e, 05:20): no new box kind; P + eps >= 24 (J), >= 6.5 (E) at node 2, corners, psi = 0 (bump costs ~1e-4 of mean per +10).

## Program 3 near z = 2 (1 January, 09:30 to 13:30; commit e16da9a)
- **Defect of the frozen checker at z = 2**: `PrK.mkPar` (and its mirror `PrNs.dscOf`) takes the cut hint `th = acos(sqrt(N.c)/2)` of a partner disc from the CENTER of N = |partner|^2. For the w partner, N = Z^2 = 4 at z = 2 (tangent discs): on boxes touching z = 2 the hint says "no cut" while part of the box cuts -> loss up to 3.8 per w corner, at any box size. Example root (7168,76,246) of [2,2.0005]: true H -10.35, P + eps -8.84, checker -2.67. The same tangency (|d| = 2, N.c slightly above 4) can occur for other partners anywhere. The J18/J17 refusal (22,102,130) was NOT this: that box passes at 1/4 of its size (gap +3.57). It was depth 34 < 35 needed (part D now uses depth 44).
- **Program 3** (`C/chain3.py` generates PrK3, PrNs3, PrQp3, PrQ3, PrOp3, PrO3, PrVp3, PrVa3, PrVb3, PrV3 in namespace `SigmaFifteen.FarR.Pair.P3` from the frozen files. It copies only the declarations that depend on mkPar/dscOf, imports everything else from the old modules, and changes only the hint: `th` from `sqrt(max(N.lo, 0))`. The program side (PrK3, PrQp3, PrOp3, PrVp3) imports no proof module. `P3.chkV_sound` has the same statement as chkV_sound.)
- `PrYq` (program side; transitive imports: 23 modules, no Mathlib, no PrQ/PrO/PrV/PrQ3/PrO3/PrVa/PrVb): `Z.spY3`, `Z.boxY3`, `Z.chkY3`. Heuristic spY3 = spY plus two changes: (1) in a Cartesian box, among the covers that apply (x: dx < 2 ex; w: dw < 2 ew and the box reaches psi = 0; Y: dy < 2 e), the cover with the smallest d/width is taken; (2) a wp box that sticks partly out of the z cell is split in rho while rho's half width exceeds a quarter of the cell. `PrYr`: **`Z.chkY3_sound`** (the statement of chkV_sound with chkY3 = true; axioms propext, Classical.choice, Quot.sound).
- Harness of program 3: /tmp/pro3/PrOTy3.lean (binary hr/proty3, built from PrYq itself; on E34 it gives the same box counts as harness 4). Variants: proty3m (dumps all refused boxes below depth DD), proty3box (env BOX = one explicit box, old boxV vs P3.boxV).
- Part D's failing roots near 2 with program 3 (cap 300k, depth 40): E33, E34, E35, E37 (including the doubly-near (0,0,254) and (0,0,1)) and J84 all pass. The Y-type roots of J85 and J86 pass, and so do (1,2,0) and (1,3,0) in J85, J86 and J90.
- **Triple corners (x at (0,0) or (2,0), w near (2,0), psi ~ 0), roots (0,0,0) and (0,0,255) of the J3 cells**: checker loss of about 4, not P. True H (hbrute) at the worst refused boxes is 2.5 to 5.8 below P + eps: J90 margin 3.58, Hc 15.55; J86 margin 2.47, Hc 17.78; J79 margin 5.7, Hc 13.76. Cause: every box containing one of the two singular places keeps two terms that depend on the same direction, and the checker takes each term's worst direction separately. With a Y cover, Fp(x,w) + Fp(x,x-w) in yp boxes containing x = 0 trade off (4.04 + .13, 1.70 + 2.67, .06 + 4.21): sup of the sum ~4.3, sum of the sups ~8.5. With an x cover, the same happens for Fp(x-w,-w) + Fp(x,x-w). The gap does not shrink with depth (J90: -4.28, -4.02, -4.24 at depths 14, 20, 30). A split-before-cover rule (do not cover while both covers apply and the box exceeds |z-2|/4) failed (more refused leaves). Decision (coordinator): raise P at the corners (J3h by aa7e), program 3 as committed.
- Needed corner heights (harness proty3m, max over refused boxes of Pc - gap, 40k boxes per root; node = max of its two cells): 1.9976 12.8, 1.998 14.5, 1.999 15.3, 1.9995 15.3, 1.9998 15.6, 1.9999 16.0, 1.99995 18.2, 1.99998 25.3, 2 25.3, 2.0005 25.3, 2.001 19.3, 2.0015 17.9, 2.002 17.6, 2.0025 16.8, 2.003 16.4, 2.0035 15.6, 2.004 15.1, 2.0045 14.5, 2.005 14.2, 2.006 13.7, 2.007 13.1, 2.008 12.1, 2.009 11.2, 2.01 10.7, 2.011 10.1, 2.012 9.6, 2.013 9.1, 2.014 none. Region |x - corner| <= .012, |psi| <= .008. aa7e builds these values + 1.5 (out-J3h).
- **J3h (aa7e, corners raised to need + 1.5)** with program 3: part D's 81 failing roots in 12 J cells pass (cap 1M, depth 44; largest root 712k boxes in J77); 2000 hard roots J79 (mean 3502 boxes) and J86 (3549) 0 failures.
- **z = 2 inside a cell.** J84 [1.99998, 2]: slice-0 roots far from the lattice are refused at depth 40 (gap -.013 to -.043; true margin 1.27 at x = (.76385, 1.56292), psi 0, z 2.000003). Refused boxes: wp boxes around W = (2,0) with rho in [0, 6e-6] pointing outward. They lie at z > z1 = 2 except at the excluded point W, the checker cannot call them out (Z.lo = z1), and it extrapolates P. Finer rho splitting made it worse. Fix (d), decided: merged J cell [1.99998, 2.0005] without node 2 (J3h nodes; aa7e margin .485). All its tested roots pass, and it costs about 36 h (slice 0 13 h + rest 23 h), against 374 + 64 h for J84 + J83.
- **E near W: P, not the checker.** The directional W limit of Fp, w = (2,0) + rho e^{i theta}, rho -> 0, at x = (.764877, 1.562918): -.25 up to theta .75, then .08, .25, .42 (theta .9), .38, then -.61. A merged E cell interpolates P + eps = .155 there: TRUE violation, 7 of 40 slice-0 roots fail. Node 2 moved to z* = 2 + 2^-16 or 2^-18 (f): the upper cell passes, the lower cell fails in 6 to 8 of 40 slice-0 roots; gap -.004 at W boxes inside the cell, so P sits at the directional bound. E needs a W bump of P (psi ~ 0, all x, z ~ 2) checked against the directional limits; asked for.
- Cost near z = 2 (program 3, 40 + 40 roots; h/cell with slice 0 in brackets): E [1.9995,1.9998] .7, [1.9998,1.9999] 1.3, [1.9999,1.99995] 1.6, [1.99995,1.99998] 2.9, [1.99998,2] 127 (126), [2,2.0005] 3.3. J: 47 (16), 53, 34, 63 (27), 374 (346), 64 (17). Same box counts and time per box for programs 1, 2, 3 on the same roots, so program 3 costs nothing extra. Large boxes cost 1 to 2 ms (planner), deep boxes about 100 us. Forcing splits of the first levels gains nothing. Eps + .3 halves the time of ordinary J79 roots (+.6: factor 2.8). Expensive roots: low psi slices (w within .05 to .12 of (2,0)) and Y points.
- Depth: J18 (22,102,130) needs depth 35 (program 3: 38); part D's depth 34 refused it. Part D now uses 44.

## Program 4 and the J3/E layout near z = 2 (1 January, 15:00 to 18:00)
- **J3 cost table** (program 3, J3h, 80 slice-0 + 400 other roots per cell; script `C/costtab.py`, data hr/costall): total about 481 h. The band 1.9995..2.001 takes 310 h (45, 53, 52, 67, 49 (merged [1.99998,2.0005]), 44 h); cells below 1.9995 cost 2.5 to 8.7 h, above 2.0015 3 to 17.5 h (Y roots 60 to 97 % there).
- The cost is a heavy tail of single roots. Large boxes cost 1 to 2 ms (planner), deep boxes about 100 us. Forcing splits of the first levels gains nothing. Eps + .3 halves the time of ordinary roots.
- **Program 4 = spY4** (`PrYs`, `PrYt`, commit 36e633e): program 3's checker with the x cover triggered at dx < 16 ex (was 2 ex). The tail root (6,0,10) of J80 (x .08 from (0,0)) drops from 12.8k boxes / 21 s to 3.4k / 0.7 to 1.1 s: the Cartesian bound loses about 1 per box there at x half width 5e-4 (true margin .72), and the polar boxes (scaled near discs) are cheap. Noise-free estimates (time of unchanged roots from program 3): J79 rest x .65, J80 rest x .40, J85 and J86 about 1. cf 24 is equal, 32 slightly worse, 48 much worse; a fixed radius of .15 is equal. On J2 (J57, 1.4825) spY4 is 1.5 to 1.9 times SLOWER (18.6 boxes per root instead of 2.9), on J1 (J20) equal: use it only in J3. The w-cover trigger never fires in slices 1-5 (no change). Harness with parameterized triggers: hr/proth (source /tmp/proh/PrOTh.lean, env CFX, CFW, CFY, RX, RY, RW).
- **Ridge** (aa7e, x-independent bump at small psi, nodes 1.9995, 1.9998, 2.0005, 2.001), with spY4, h/cell J3h / B (.3 on slices 0-5) / B5 (.5): J79 36.7 / 29.0 / 22.2, J85 43.2 / 26.7 / 26.8, J86 27.4 / 16.8 / 18.5. B5 chosen (out-J3final).
- **Merges**: J [1.99998, 2.0005] (margin .485, W slices ok) is taken: 33 failing roots and 2000 hard roots pass, cost about 51 h. J [1.9998, 2.0005]: about 300 h (uniform roots explode: (26,253,115) 114k boxes). J [1.99995, 2.0005]: the same root 91k boxes, rejected. E merged: first version violated at W by P (directional W limit .42 against P + eps .155); ME3 (ridge at W, node 2.0005 = out's) passes its sample (about 3 h), 51 failing roots and 2000 hard roots. But E35 [1.99995, 1.99998] with ME3's node 1.99998 explodes (slice 0 mean 164k boxes against 1.4k with out's node; P remainder large in wp boxes at W, P varies steeply between the nodes): open.
- **Program 5** (`PrYu`, `PrYv`; 1-2 January): box test = program 3's `P3.boxV` (hint from N.lo) || program 2's `Pair.boxV` with planner tolerance .002 (`k0p002`), the second from the root on, for slice-0 roots from depth 10 (`t5Of`). `Z.chkY5` (spY3), `Z.chkY5x` (spY4); `Z.chkY5_sound`, `Z.chkY5x_sound`: chkV_sound's statement; axioms propext, Classical.choice, Quot.sound. Tolerance .002 is needed: (34,13,248) of the merged J cell is refused by both hints at .01. Cost against programs 3/4 on the cost samples: rest slices -15 to -28 % (the second test proves boxes before they split), slice 0 from the root +25 to +67 %, from depth 10 equal. Harness hr/proty5 (source /tmp/pro5/PrOTy5.lean, env T5, TL2, TL3, M3, H3).
- Double-tangency roots (`C/tangroots.py`: |w| = 2 and x on |x - p| = 2, x near w, or x - w on |. - p| = 2; all slices): merged E, J79, J82 0 refused of 2000; merged J 1 refused, (16,71,248): width-0 boxes that straddle z = 2 (the disc of w at N = Z^2 = 4; dyadic halving never splits at 2); true margin 1.07 (hbrute H = -10.475). Split of the z range at exactly 2: it passes in both halves, but (34,13,248) fails below 2 (corner (x-w, -w) gives -.27 where the term is -12.8). Fallback per root (whole range, else the two halves) under test.
- Fallback of part D for the merged J cell (BesX): whole root, else the two z halves at 2 (nodes unchanged), else halvings of x1, x2, psi. On my 2004 roots: 1 root refused whole (passes both halves), 3 refused in the lower half (pass whole). J79, J80, J81, J82, J85 and merged E with program 5: 0 refused of 2000 double-tangency roots each.
- **Program 6** (`PrYw`, `PrYw`'s soundness `PrYx`: `Z.chkY6`, `Z.chkY6x`, `chkY6_sound`, `chkY6x_sound`, axioms as above): program 5 plus a split in z of polar boxes of x - w while 4 h3 > h0 (`yzSplit`; programs 3/4 never split z there). The expensive x ~ w roots of part D: rows 30/105 and 40/137 of the merged J cell 383 s -> 66 s; the 5 worst roots 313 s -> 19 s (262k -> 7.5k boxes). Milder rows (20/73, 10/34) +16 %, cost samples +0 to +10 %, cap roots of the tangency sample +20 %. So it is for the slices with heavy x ~ w roots, not for whole cells.
- J18/J21: refusals by depth only (34 / 44); part D uses depth 64.
- **J3final** (out-J3final = B5 ridge at 1.9995, 1.9998, 2.0005, 2.001, MJ's 1.99998, J3h else; 18:00 to 18:30, `hr/jf.sh`, `hr/jf2.sh`, results hr/jf): 80 + 400 sample, 77 failing roots, 2000 hard roots, 0 failures. h/cell (program 4): J78 6.7, J79 17.3, J80 34.4, J85 22.8, J86 18.2. The merged cell [1.99998, 2.0005] costs 199 h with program 4 but 52.6 h with program 3: program 4's x cover explodes on root (26,253,115) (dX .099; 269k boxes / 84 s against 45 boxes / 53 ms), independent of the ridge at 2.0005. So the merged cell runs with program 3.
- **E ridge** (coordinator's explanation confirmed): a ridged node next to an unridged one 3e-5 to 5e-5 away makes P steep in z; wp boxes at W that stick out of the z cell then see the gap. E35 with E35b's ridged 1.99995 + ridged 1.99998: 20 slice-0 roots mean 1.4k boxes; but E34 = [plain 1.9999, ridged 1.99995]: 48.7k. Full ridge (i) (aa7e, 1.9998, 1.9999, 1.99995, same ridge array as ME3's 1.99998) against graded (ii) (1/4, 1/2, 3/4): 34 roots per cell, mean boxes (i)/(ii) E32 643/547, E33 771/855, E34 1097/1156, E35 6813/7546 (two failing roots 99k and 61k), 0 failures; (i) chosen.
- **Released to part D (18:10 to 18:50)**, each after 80 + 400 sample, failing roots and 2000 hard roots with 0 failures, margins from aa7e: J (out-J3final) J78 6.7 h (1.41), J79 17.3 h (.341), J80 34.4 h (.39), J85 22.8 h (.477), J86 18.2 h (.609) with program 4; merged J [1.99998, 2.0005] 52.6 h (.443) with program 3. E (out-Efinal = out + full ridge at 1.9998, 1.9999, 1.99995 + ME3's 1.99998 and 2.0005; check.py P - H >= .570) with program 4: E32 .8 h (.71), E33 .8 h (.58), E34 .9 h (.53), E35 1.7 h (.45), merged E about 3 h (.44). E32, E33 redone (node 1.9998 changed). Results in hr/jf, hr/ef, hr/et.

## The W point (w = (2,0), psi -> 0, z -> 2): H by brute force
`C/hbrute.py x y psi z single [nt]`: the formulas of tor.cpp (gg, rad, pr) summed over 1M..4M directions at one point. At x = (.67206, .40713) (Cartesian), psi = 3e-5, z = 2.00005, one corner: Fp(x,w) = +.2468 (converged to 2e-4); the bound program Hpt gives .297, the sampling program hp .2472. At psi = .01 (same x, z): -1.211. So H jumps by about 1.45 within |psi| < .01 around the W point. The test fit e200q24 has P = -.75 there: the violation (P - H about -1.0) is the fit, not the limit (the limit is the mean over torus x angle and contains the jump). A majorant bump 1.45 high and about pi/60 wide in psi costs roughly .1 to .2 of mean, inside the .87 margin; the final fit (aa7e) decides.

## Interfaces (agreed 31 December, 22:30)
**To part D** (agent of part D does the bridge): per z cell [z0, z1]/2^28 of data/allow.json (J and E lists): for x, psi with not isLat x, not isLat (circ z psi), not isLat (x - circ z psi) (E: the first two), z in the cell:
`Hs x (circ z psi) <= lin (z0/2^28) (z1/2^28) (TP p0 l0 x psi) (TP p1 l1 x psi) z` (E: `Fp x (circ z psi)`), BesE.lin, TP/Wave of PrB.
Data `structure WD where a b : Int, m : Nat, C D : Int`, c = C/2^30, d = D/2^30, p0 = P0/2^30; `wavesR l := l.map fun w => ⟨w.a, w.b, w.m, C/2^30, D/2^30⟩`; one entry per wave (a, b, m), orbit expanded, a + b even; node data shared by neighboring cells; one (a, b, m) list per group; |q| <= 24, m <= 60. Rounding of the shell sums to D's 2^-24: by D with an error term (or exact, if D prefers).
**Polynomial side** (agent of part B, files Pp*.lean): `prep P0 l : Option NodeData`, `base nd i : Option BP` (base cells of its choice covering x1 in [-1/32, 2+1/32], x2 in [-1/32, 1+1/32] PQ, psi in [-pi/64, pi/6+pi/64]), `tpTM bp X1 X2 Psi : Option TM` with
`Mem X1 t x.1 -> Mem X2 t x.2 -> Mem Psi t psi -> Cube t -> Mem T t (TP (P0/2^30) (wavesR l) x psi / 32)`; target error about .005 at z = 2, about 20 us per call, base cells of one node within 15 min on one thread.
**Cell bound** (mine, proved): `cell_sound (h : cellG X1 X2 W1 W2 Z single tol = some c) (ht : Cube t) (Mem X1 t x.1) (Mem X2 t x.2) (Mem W1 t w.1) (Mem W2 t w.2) (Mem Z t z) (hzw : nsq w = z^2) (hR : c.R.ok) : (if single then Fp x w else Hs x w) <= kappa/6 * (c.R.up t / 2^8)`.

## P side (final, proved; replaces the sketch above)

Files `PpC` (stages), `PpT` (cell; both programs, no Mathlib), `PpSa` .. `PpSl` (soundness), `PpF` (main theorems). Namespace `SigmaFifteen.FarR.Pair.Pp`; waves are `Bes.WD`, `Bes.wavesR`.

- `prep (hs : Nat) (P0 : Int) (l : List WD) : Option ND`, once per node in z. Tests: 7 <= hs <= 12, abs P0 <= 2^39, abs a <= 48, abs b <= 83, a + b even, m = 0, 1, .. (at most 61, dense) per frequency, abs C, D <= 2^40, error number at most 2^20.
- `slice nd J`: center psi0 = pi J / 2^16, half width 2^-hs, J <= 131072. `row sl i2`: center (2 i2 + 1)/512, half width 1/512 in x.2. `base rw i1`: center (2 i1 + 1)/256, half width 1/256 in x.1; abs i1, i2 <= 1024. Loop order psi, x.2, x.1.
- `tpTM bp X1 X2 Psi : Option TM`: the forms may use all of t0 .. t3 and may leave the base cell by 1/2 of its half width in each variable (was 1/64 until commit 96af8df; error scaled per box by sigma^8, sigma = max(1, e/532480)); beyond that `none`.
- `tpTM_mem`: the result contains `TP (P0 / 2^30) (Bes.wavesR l) x psi / 32` (two-sided). `prep_even`: a + b is even for all waves.
- Part C owns the interpolation in z and the symmetry reductions.
- Method: Taylor polynomial of degree 7 with proved bounds of the remainder and of all rounding (also of the phases -m ch(a,b)); second order Horner in the distance to the center of the cell.
- Error of `prep` in units of TP (all 380,335 waves, hs = 7): .0028 at z = 2, .0024 (c042), .0021 (c146); hs = 8 at z = 2: .0016. Total r on cells of half width .001: median .002 to .004, largest .019; .002: median .007, largest .07; whole base cell: median .06, largest .47 (hs = 7).
- One thread, machine under load 20 to 35: prep .8 to 1.1 s, slice 23 to 45 ms, row 5.6 to 11 ms, base 28 to 54 us, tpTM 1.7 to 3.3 us; before the slack, less load: .65 s, 20 ms, 4.8 ms, 24 us, 1.45 us.

## Singular corners (measured 31 December, 22:15)
CORRECTED 1 January 03:00: the one-corner term Fp(x, w) is NOT continuous at x = lattice point: its limit depends on the direction of x - point (at (1,1), psi .166 pi, z 1.4625: -11.9, -12.7, -1.41, -.68 in the four axis directions; brute force `C/hbrute.py`). The three-corner sum H of J is continuous at the Y point x = w + lattice point (measured: all 8 directions equal to .01 at rho 1e-5). Either way the disc of the coinciding lattice point turns into a half plane whose direction is that of x - point: on a Cartesian cell containing the point the bound loses 6.6 to 15 at every cell size (z .42, 1.46, 2.001); cells at distance 3h lose 1.5 to 2, at 10h .3 to .5. Plan: polar cells (rho, alpha) around the point, and the near disc given scaled by 1/rho (Pd is invariant under a positive factor per disc).

## Polynomial side (design, now with the agent of part B)
The majorant at z = 2 has 27,572 (N, m) terms, sum |c| = 608, |m| ≤ 60, N ≤ 6912. So it can't be evaluated per H-cell; the plan is local Taylor polynomials on base cells. Measured remainder of degree d on base cells of half width h (sum over terms of |c| (|ω| h √2 + m h/2)^(d+1)/(d+1)!):
|h|d = 5|d = 7|d = 9|
|---|---|---|---|
|.008|1.47|.062|.0018|
|.004|.023|.00024|0|
|.002|.00036|0|0|
So degree 7 on half width .004 (120 coefficients in x1, x2, ψ; z linear between nodes). The coefficients come from separable sums (ψ, then x2, then x1) with the cosine table of part B (angles π j/2^16). The phase −m·ch(a, b) of the waves is irrational, so the coefficients of cos/sin(π(a x1 + b x2) + m ψ) are integers with a proven error bound (cos(m ch) = T_m(a √(3/N))).


## Lean program (compiled, no proof yet): `PrF` (affine forms on the cube [-1,1]^4 in Int64, unit 2^-26), `PrI` (planner, proof-carrying: a state holds an erased proof of `P pos R`, moved only by the rules of `Rules`), `PrK` (discs, charts, three corners)
Native test (`/tmp/prc`, an executable from the C of the modules) against `C/cell8.h` on 1000 random cells each:
|z|h|mean bound cell8|mean bound Lean|Lean - cell8: mean, min, max|failures|bound - H at random points|
|---|---|---|---|---|---|---|
|.42|.001|-1.908|-1.907|.001, -.46, .28|0|>= 0|
|1.464|.001|-1.798|-1.797|.001, -.30, .30|0|>= 0|
|1.998|.004|-1.799|-1.864|-.065, -20.7, 3.5|0|>= 0|
|2.003|.001|-3.425|-3.424|.001, -1.17, .75|0|>= 0|
|2.003|.004|-2.100|-2.129|-.029, -25.1, 1.9|0|>= 0|
|2.01|.001|-3.293|-3.281|.012, -.27, 6.9|0|>= 0|
(where Lean is far lower, cell8 had used its crude fallback; the Lean bound was checked at 60 points of such cells.)
**Speed**: Lean native 150 to 230 us per cell of three corners, cell8 (double) 16 to 25 us: **factor about 8**. Profile: 25 % building the disc lists (36 charts x 14 discs), 30 % planner, the rest allocation of the affine forms.


## Allowances of `data/allow.json` (31 December, 20:15): margins and cost
Limits: `data/pair-limits.txt/.npz` (`C/limtab.py`), adopted by the coordinator. Square root singularity just below z = 2, so nodes in z are graded there.
left = allowed - sup over r, phi (part B's S series; majorants |q| <= 24, |m| <= 60, not final), shared by cells (eps), violations of the majorant, interpolation in z, part D's scan:
|z|sup|allowed|left|eps used for the estimate|
|---|---|---|---|---|
|J .42|11.101|12.118|1.02|.80|
|J 1.4625-1.465|11.70|12.475|.77|.60|
|J 1.999|10.482|12.227|1.7|.55|
|J 2.0000-2.0005|10.294|10.902|.61|.45|
|J 2.01|10.396|13.09|2.7|.80|
|E 2.000|5.865|6.546|.68|.55|
At the other nodes computed there is more; the graded cells between 1.9995 and 2 were not computed.
The bounds of the cells now follow the rules planned for Lean (`C/cell7.h`, `C/cost7.py`): losses as before, about half the time per evaluation, simple rule for the split. Soundness test: min(bound - H) is -.04 to -.14 at single points in `C/loss7.py`; the cause is not found yet (cell7 does not verify every condition that Lean will check, and the reference value has its own error).
|z interval|eps|evaluations|thread hours, C++ double|
|---|---|---|---|
|J [.42, .43]|.80|7e7|.8 to 1.1|
|J [.48, .49]|1.3|1.1e7|.1|
|J [1.46, 1.47]|.60|7e7|.5 to .7|
|J [1.53, 1.54]|2.5|8e6|.05|
|J [1.999, 1.9992]|.55|1.6e8|3.3 (older version)|
|J [2.000, 2.002]|.45|1.4e8 to 3e8|2 to 6|
|J [2.002, 2.005]|.60|2.1e8 to 5.9e8|3 to 11|
|J [2.005, 2.010]|.80|1.9e8 to 3.4e8|2 to 7|
|E [2.000, 2.005], [2.005, 2.010]|.55|2.4e8 (older version), 6e6|1.9, .02|
200 or 300 random base cells each; the ranges are different samples: a few base cells (Y or w near a lattice point) carry most of the work, some of 300 did not finish at depth 18. Sum over all cells of allow.json, partly by interpolation: 25 to 40 thread hours in C++. Lean: not measured, guess 3 to 5 times that.

## Older: margins against the first table (floating point; S = part B's series `data/one-series.txt`; `C/margin.py`)
**`data/t02.npz` is too coarse** (2^17 points): true limit minus table up to +.291 (J, z = 1.53), +.253 (J, 1.996), +.091 (E, 1.996). `far.py` with 2^22 points confirms the values of `data/pair-limits.txt` (columns z, E, J; also as npz, which git ignores; `C/limtab.py`), which should replace it.
Below z = 2 the limits have a square root singularity (|w| < 2: the disc of the point 0 begins to cut): nodes in z must be graded toward 2.
"left" = allowed - sup, still to be shared by cells, interpolation in z and part D's scan:
|kind, z|q, m|sup|at r, phi|allowed (present table)|left|
|---|---|---|---|---|---|
|J .42|24, 60|11.101|67.40, 3.14|11.869|.77|
|J 1.46|24, 60|11.702|76.48, 1.56|12.314|.61|
|J 1.99|24, 60|10.905|59.16, 1.56|11.319|.41|
|J 1.995|24, 60|10.689|59.16, 1.32|11.051|.36|
|J 1.999|24, 60|10.482|67.32, 1.81|10.807|.32|
|J 2.00|24, 90|10.183|67.32, 1.81|10.695|.51|
|J 2.01|24, 90|10.286|67.32, 1.81|10.787|.50|
|E 1.46|16, 48|6.291|59.16, 2.24|6.895|.60|
|E 1.47|16, 48|6.323|59.16, 2.24|6.890|.57|
|E 2.00|16, 48|5.926|59.16, 1.26|6.294|.37|
|E 2.00|24, 60|5.865|59.16, 1.26|6.294|.43|
|E 2.01|24, 60|5.943|59.16, 1.26|6.373|.43|
Cost of E (sampled, C++ double): 7.0e9 nodes per unit z at 2.00 with eps .4 (16, 48), 9.7e8 at 1.46 with eps .5: under 3 thread hours for both windows.

## Step 1: what was measured
**The grids of `jmaj.py`, `maj3q.py` (120 x 120 x 180) are too coarse for M = 60**: the majorant is violated between the grid points (mean of the violation .03, single points by more than 1). With 144 x 144 x 480 the violation is .004 to .005 in the mean, 2 % of the points by more than .05. All numbers below are from the fine grid; the last violations must be removed by refitting on failing cells.

**Better majorants**: minimizing the mean (LP, `shift` 3 in `C/chainf.py`) instead of the distance gives less than the lifting of `maj3.py`. Interpolation in z with spacing .01 (values checked at the ends and the middle) is included.
|z|q, m|loss of the mean|sup J - limit (S' |q| <= 40, no cell losses)|
|---|---|---|---|
|.28|24, 60|.18|1.86|
|.42|24, 60|.17|2.14|
|1.46|24, 60|.28 to .30|2.39|
|2.00|24, 60, distance instead of mean|.58|2.66|
|2.00|24, 60|.47|2.55|
|2.00|24, 90|.33|2.41|

**Cells.** A bound of H that is constant on a cell loses in first order: at half width .0005 already .2 to .35 (all z), so it is out of the question (10^12 cells and more, thousands of thread hours).
`C/cell5.h` gives an upper bound that is an affine function of the four coordinates (x, y, psi, z) of the cell; loss of second order: mean .04 at half width .0005, .25 at .002, .7 at .004. No unsoundness found in 1.4 million (cell, point) tests with the points at vertices and inside, near lattice points and near tangency (`/tmp/sound.py`, to be moved to C/).
Adaptive splitting, base cell of half width .004 x .004 x .004/z x .005 (`C/cost.py`; the majorant is first raised by its violation on the sampled cell):
|z|allowance eps for the cells|nodes per base cell|nodes per unit length of z|thread hours per unit z (C++, double, about 45 us per node)|
|---|---|---|---|---|
|.42|.5|21|3.1e9|40|
|.42|.35|38|5.9e9|73|
|1.46|.35|32|1.7e10|210|
|1.46|.2|67|3.5e10|440|
|2.00|.35|54|3.9e10|490|
(Samples of 150 base cells, so 30 % uncertain; the split is the best of four trials, which itself costs evaluations: a rule must replace it. At z = 2 one sampled base cell, w within .011 of a lattice point, had not finished at depth 16.)

**Total for the windows** J (.25,.57), (1.43,1.56), (1.99,2.03) with eps .35: 1.9e9 + 2.2e9 + 1.6e9 = 5.7e9 nodes, about 70 thread hours in C++ in double. Lean with integers will be slower by an unknown factor (guess 3 to 5: 200 to 350 thread hours); not measured.
**Budget**: with eps .35 the sup of J - limit becomes about 2.5 (.42), 2.75 (1.46), 2.75 to 2.9 (2.00) against 3.0 allowed. The wish "total loss at most .55 at z = 2" cannot be had at a sensible cost: .33 (|m| <= 90) + .35 = .68; but J itself stays below 3.0.

## Symmetries
Only the group of order 12 (turns by 60 degrees, reflection) acts on the polynomials. The exchange of the points 0 and w is a symmetry of H but not of polynomials in (x, psi), so it does not halve the work.

## Data for part D: `data/pair-J-<z>.txt`
Provisional majorants in the format of `bes/gen.py`: first line `0 0 c0`, then `N m c`, integers in units 2^-24; the bound is c0 + sum c J_m(wn N r) cos(m phi). c0 contains eps = .3 (z = 1.46, 1.47, 2.00, 2.01) or .4 (z = .42, .43). Neighboring nodes are .01 apart and are meant for interpolation.
