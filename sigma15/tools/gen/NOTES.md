# Pairs side of the native checker: notes (28 December, 23:30)

**The program (Si1, `proto/mk3.py`; now proved, see below) comes close to the tables in every class of the sample s1 (section 0). No Lean source of the workspace was changed.** Sections 1 to 6 are the state before this one and partly out of date.

## 0. Best prototype and its bound
Program Si1 = `SxPStr` plus three things:
1. **Parts of the cell of distances** (`mergeF`): the cell is cut into k parts, strings of each part, then one string for the whole cell; the partial sums restart where all nodes agree and nothing is uncertain (this was the missing piece: without it dl rose).
2. **Halving of the pieces inside the program** (`regA`): x or y -> (s + x')/2, only while it helps (`estB`: estimated error above `tol`/1000 tiles, movement of the ends by the piece not below half the movement by the distance). Up to 10 times, weights times 2^10.
3. **Finer angles for the geometry of the bins** (FINE=16, EY=3e-6; files `B..f16e55.txt`): with the present angles and EY=3e-6 (`..e55`) no change in the F pairs tried (3, 5), +.03 to +.05 in CB, BA, +2 to +37 in AA, A0 (`out/k15.txt`). Not tried for CA.
Not needed in the pairs tried: the tighter error `2 |l + r e|` (16, 18, 19) and the cap of the tangent error (3, 5, 8, 16).
Speed only: a range (kind 3) is guessed from floating point numbers (`crudeH`), then checked as before; no search inside the halving.

Lean's bound minus the tables' bound, mean over the angle (max), the 20 pairs of s1. New: `out/a1.txt`, `EX=f16e55 go.sh Si1 a1 all auto`. "room" = stored T minus the tables' bound (mean). Setting = level (f of X, of Y, angle cells, directions x bands), parts of X, Y; tol 300, depth 10, K = 4. Time = strings of X, Y in thread seconds on a loaded machine + strings of the bound of both cells.
| class | old program | new | room | setting | parts | seconds |
|---|---|---|---|---|---|---|
| DE 0 | .04 (.19) | -.14 (-.03) | .03 | .5, .5, 4096, 16x1 F | 4, 4 (2, 2 with K = 2, tol 1000: -.09, 5 + 7 s) | 42, 59 + 3 |
| DE 1 | .58 (1.94) | -.55 (-.26) | .63 | 2, 2, 2048, 8x1 F | 8, 8 (4, 4 with K = 2, tol 1000: -.31, 4 + 6 s) | 37, 41 + 1 |
| DD 2 | .10 (.50) | -.12 (.06) | .06 | .5, .5, 1024, 16x1 F | 4, 4 | 9, 9 + 1 |
| DD 3 | .34 (1.90) | -.17 (-.02) | .09 | 1, 1, 1024, 16x1 F | 4, 4 | 7, 6 + 1 |
| DC 4 | .50 (1.13) | -.07 (.08) | .26 | 2, .5, 1024, 16x1 F | 8, 4 | 20, 3 + 1 |
| DC 5 | 1.31 (3.09) | .07 (.30) | .13 | 2, .25, 1024, 16x1 F | 8, 2 | 9, 2 + 1 |
| CA 6 | 4.62 (5.73) | -.19 (-.03) | .83 | 2, .5, 1024, 16x1 F | 8, 1 | 13, 10 + 1 |
| CA 7 | 3.81 (4.12) | .23 (.28) | .29 | 2, .5, 1024, 16x1 F | 8, 1 | 29, 10 + 1 |
| CB 8 | 2.14 (3.42) | .20 (.56) | .02 | 1, .5, 1024, 32x2 A | 8, 4 | 8, 5 + 7 |
| CB 9 | .68 (2.05) | .12 (.20) | .08 | 1, .5, 1024, 32x2 A | 8, 4 | 9, 3 + 7 |
| CC 10 | .32 (2.10) | .00 (.31) | .08 | 1, 1, 1024, 16x1 F | 4, 4 | 5, 2 + 1 |
| CC 11 | .18 (1.11) | -.02 (.10) | .05 | 1, 1, 1024, 16x1 F | 4, 4 | 4, 2 + 1 |
| BB 12 | .32 (1.33) | .11 (.30) | .02 | .125, .125, 2048, 32x4 A | 2, 2 | 7, 7 + 27 |
| BB 13 | .18 (.42) | .07 (.12) | .00 | .125, .125, 2048, 32x4 A | 2, 2 | 6, 4 + 27 |
| BA 14 | .43 (1.14) | .06 (.13) | .01 | .125, .125, 2048, 32x4 A | 2, 1 | 9, 6 + 35 |
| BA 15 | .77 (3.02) | .08 (.26) | .01 | .125, .125, 2048, 32x4 A | 2, 1 | 7, 2 + 33 |
| AA 16 | 38.5 (67.6) | .10 (.32) on 31 | 1.09 | .25, .25, 512, 64x6 A | 1, 1 | 9, 18 + 24 |
| AA 17 | refused | .15 (.30) on 18 | .01 | .25, .25, 512, 64x6 A | 1, 1 | 3, 9 + 24 |
| A0 18 | 33.9 (58.9) | .29 (1.53) on 34 | .06 | .25, .25, 256, 64x12 A | 1, 1 | 11, 12 + 24 |
| A0 19 | 35.6 (68.0) | 1.89 (4.09) on 39 | 1.56 | .25, .25, 256, 64x12 A | 1, 1 | 17, 35 + 24 |
(The order of the two old values within a class is that of section 1.) Accepted and `rangeOK` in all 20.
**Not measured**: any other level of the ladder (all CA pairs above are level 0, F; the levels in A of CA, all other levels of CB, CC, BB, BA, AA, A0), the worst cell of a class (two pairs each), the raise on whole T cells (`Sto.excess`, `needs`), any setting outside the ladder.
Cheaper settings (half the parts, tol 1000, K = 2): `out/a2.txt`.

**Cost**: `native/pairs/cost2.py box/tab/g3` prints the settings by class and level and thread hours with the present `lev.npy` (interpolated in the distance, * = not measured at that level).

**CA at its present level 2** (setting 1, .5, 1024, 32x2 A; `g3/lev.npy` was changed at 19:51, the model above was counted BEFORE that and must be recounted). Sample s2 (`out/s2.pkl`): 12 random pairs of CA, weighted by cells; 8 of them run
(`out/c1.txt, c2.txt, c3.txt`), K = 4, depth 10, tol 1000. Lean minus tables' bound, mean over the angle (max):
| r, s | parts 8, 4 | excess over the stored T, mean | dl = 0 | rs = 0 | seconds X, Y + bound |
|---|---|---|---|---|---|
| 29.7, .023 | .44 (.54) | .00 | -.28 | .07 | 32, 22 + 9 |
| 53.4, .018 | .58 (.68) | .06 | -.28 | .13 | 51, 22 + 10 |
| 53.0, .203 | .78 (.91) | .57 | .09 | .43 | 56, 7 + 8 |
| 19.0, .0044 | .33 (.44) | .20 | -.74 | -.02 | 27, 46 + 8 |
| 46.7, .084 | .61 (.73) | .34 | -.03 | .26 | 46, 16 + 11 |
| 31.5, .056 | .45 (.59) | .16 | -.10 | .07 | 31, 15 + 8 |
| 5.2, .280 | .26 (.40) | .25 | -.04 | .18 | 11, 5 + 8 |
| 31.1, .0043 | .48 (.60) | .20 | -.77 | .11 | 32, 43 + 8 |
K = 2 with parts 8, 8: .34 to 1.15. One part of Y instead of 4: 1.4 to 3.1 at s = .08 to .28. Eight random pairs, NOT the worst case of the class. Tol 300 with parts 8, 8: not measured.

**Proved** (28 December, evening; `lean/Sigma15/SxPHalf, SxPMrg, SxH1` to `SxH7, SxF3`, only the three standard axioms): halving inside the program (`regA_ok`), the strings of a bin and of a cell (`strCA_ok`), a cell cut into parts with one merged string (`strCK_ok`),
`ClOK.good` for bins with `BinC.Good`. Options: `Env.oX, oY : Opt := {}` (`k` parts, `dm` halvings, `tol`); `k = 1, dm = 0` is the old program. rho must be divisible by `k`.

## 0b. A0: both distances below .012 (28 December, 23:30)
Measured with `go2.sh` (samples `smp.py`, bins of `genbins.py` through `b2t.py`), 256 angle cells, K 4, FINE 64; loss = Lean minus tables, mean over the angle; seconds = user time of X, Y + strings of the bound for both.
| bins | cell | pair | loss | seconds |
|---|---|---|---|---|
| 64x12, mkbins, EY 3e-6 | 5e-5 | (.0017, .0009) | 1.25 (FINE 16: 1.89) | 18, 32 + 23 |
| 64x12, same, 1024 angle cells | 5e-5 | same | 2.80 | 49, 71 + 115 |
| 128x12, mkbins, EY 3e-6 | 5e-5 | (.0017, .0009); (.001, .00095); (1e-4, 1e-4) | 1.22; 1.52; 7.9 | 26, 40; 40, 36; 63, 53 (+ 55) |
| 128x12, genbins, EY 3e-6, dm 14, tol 100 | 5e-5 | the first two | .87; 1.15 | 46, 61; 71, 58 |
| same, 4 parts merged | 5e-5 | the first two | .80; 1.24 | 173, 233; 213, 232 |
| same, dm 16 | 1.25e-5 | (.0017, .0009); (.001, .001); (2e-4, 2e-4); (3e-5, 3e-5) | .54; .73; 2.37; 7.4 | 46, 79; 62, 78; 139, 131; 486, 447 |
| **genbins, EY 3e-7**, dm 16 | 1.25e-5 | the same four | .44; .63; 1.08; 5.7 | 56, 70; 70, 64; 143, 141; 422, 414 |
| same as the bold line | 5e-5 | (.0017, .0009); (.001, .00095); (1e-4, 1e-4) | .73; 1.01; 4.4 | 41, 74; 65, 80; 85, 100 |
| same, ku = 1474405423 / 16 | 1.25e-5 | (.001, .001) | .48 | 58, 67 |
- `mkbins.py` had bad weights at finer angles (`ew` up to .67, `et` up to 435; repaired in `genbins.py`).
- `dl` that counts comes from the pieces within r of the edge of the hexagon (`tw.sh`, `leaf.py`): their arcs depend on r through d / r, so the loss grows like (width of the cell)^2 / r; cells near 0 must be graded.
- `ku`: the coefficients `z V / ku` are rounded down; with many small bins a small `ku` helps (A0), until `rangeOK` refuses (32x2 at ku / 16). For the F grid `ku` times 64 costs .001.
- `tdv.sh`: only the sums of dl, rs of every 9th direction bin, weighted by area (`wt.py`), about 50 s.

## Interface for T (from the triangle side, files TriK*)
Y = T-nodes (Array Nat, unit 2^-28); every merged cell lies inside one T-cell; `tv k l t : Nat` for l <= k, t <= 1024, unit 2^-16 plus the constant 2*oT;
`raise I.i I.l I.j J.i J.l J.j t0 t1 : Nat` (parts of MERGED cells, angle cells t0 <= t < t1), unit 2^-16 of T/2. Needed from the pairs side: for J.i <= I.i, points 0 < q <= p in the parts,
p' = max p x1, q' = max q x1, places a, b of p', q' in their T-cells c, c', t0 <= t < t1 <= 1024, g in [0, 1]:

    2^16 * T p q ((t+g) pi/1024) + 2*oT <= (1-g) * Bil c c' a b t + g * Bil c c' a b (t+1) + 2 * raise(..)

Bil = bilinear interpolation of tv at the four corners. Storage alone limits the fineness of T. The rule q may change: keep q and the bands a parameter everywhere.

## 1. Lean's bound minus the tables' (cmpb.py, sample s1: 2 pairs of C cells per class, 19 evaluated; program as it is)
Mean over the angle (max): DE .04 (.19), .58 (1.94) | DD .10 (.50), .34 (1.90) | DC .50 (1.13), 1.31 (3.09) | CC .32 (2.10), .18 (1.11) | CB 2.14 (3.42), .68 (2.05) | BB .32 (1.33), .18 (.42) |
BA .43 (1.14), .77 (3.02) | CA 4.62 (5.73), 3.81 (4.12) | AA 38.5 (67.6), the second refused | A0 33.9 (58.9), 35.6 (68.0) (only the cap). Rectangles would be refused now.
With dl = rs = 0 Lean is equal to or below the tables (-.45 to 0): the whole gap is dl and rs.
strs2.cpp only samples (27 points a box, factor 1.3), no proof. chk_strs.py: against thin cells with depth +4, 12 cells from .0002 to 22, first/middle/last bin: inside dl + rs every time.

## 2. Where dl comes from (proto/, `es.py`: sum of dl over the tiles, mean over the strings, against strs2)
- Not the factor 7 eY of the ends: the tight factor 2 |l + r e| makes that part 2.4 to 2.8 times smaller, dl hardly changes (Sy0 against Sy1).
- Tangent arcs: the center is known only up to the size of the piece, and every tile under the arc pays.
- Remedy A, halving inside the program (mk2.py, `regA`): x = (s + x')/2 is exact, as the coordinates are uniform on the square; the child's box has the substituted polynomials.
- Remedy B, finer angles for the geometry only (mkbins.py with FINE=16, EY=3e-5): the pieces with constant box (4 % of the weight, cannot be halved) shrink to .01 to .13 % of the weight, with fewer pieces
  (620 instead of 1942 for 16_1, 740 instead of 1979 for 32_2; UH, SR differ). Emulated with ck.NA * 16 and python -O; in Lean the geometry files (Num*Col, Bin, Edge, Unit) would need a second table of angles. OPEN: how much of the proofs depends on 3072.
- A + B + tangent error capped by hm + 1 - d (program Sc: TOL .03, depth 8), N, tables | now | Sc; time of one cell on a loaded machine:
  r .2: .36 | 27.5 | 3.5 (1.4 s); .1: .47 | 69.7 | 2.3 (3.3 s); .0245: 1.1 | 564 | 3.1 (16 s); .0029: 1.2 | 1205 | 22.8 (82 s); .0016: not finished in 100 s;
  .411: 1.0 | 29.9 | 6.5 (.6 s); 1.4: 4.8 | 43.3 | 25.2 (1.6 s); 3.0: 18.3 | 117 | 82.5 (2.5 s); 6.24: 3.8 | 8.9 | 8.8 (.4 s); 10.57: 18.7 | 71.6 | 66.4 (3.8 s); 17.8: 8.9 | 18.6 | 17.1 (2.1 s).
  D: .411: 2.7 | 59.5 | 15.3; 1.4: 7.8 | 45.7 | 43.9; 3.0: 20.9 | 174 | 159.
  So A + B settle small r (except the smallest), not r from 1.4 on.
- What is left from 1.4 on (At3.t): tangents with P = v/2, that is pieces over which the end moves less than within the cell of distances. Chord error of two distance nodes and the term P - P0 inside e, about equal.
  Halving cannot help there. The tables add the errors with signs at 8 nodes.
- Remedy C, cut the cell of distances into k parts and merge the strings (`mergeF`, `fineM`, SUB=k): FIRST VERSION FAILS. k = 2: rs falls (17.8: 6.7 -> 3.7, 3.0: 3.7 -> 2.3), dl rises at every r >= 1.4 (17.8: 17 -> 144,
  3.0: 82 -> 393, 1.4: 25 -> 40); only .411 improves (6.5 -> 3.0). Probable reason, not tested: partial sums run once around the circle without a restart, so the per-tile errors (rs, rounding) pile up; strs2 restarts at tiles where all deviations are 0.
- The gap of the BOUND (cmpb.py) has not been measured with any prototype; only dl and rs of strings.

## 3. Costs (loaded machine)
Program as it is, bound at K = 4: mode A strings about 25 s a cell (772 strings, n = 2048), 5 s (399 strings, n = 1024); mode F 5 ms a string at 1024. Products .26 to .4 s a pair (BB/BA 2048), .075 to .13 s (CB 1024),
12 to 20 ms (F 1024), 43 ms (F 4096). lean/native/pairs/cost2.py is too low for mode A by about 2 to 4 times: NOT corrected yet; the halving comes on top.
Finer far steps (far.py): about 120 h more in all, sent to the tables agent.

## 4. Storage of T: not started beyond statistics (raise.py)
150,426 pairs of T cells, about 1.27 M rows of raises with the parts (114,688 unsplit, 23,552 with 4 x 4, 12,186 with 8 x 8) x 1025 x 2 bytes = 2.6 GB. Cost of coarser STEP raises on [0, pi], mean: 512 bins +.0072, 256 +.025, 128 +.057, 64 +.107
(nodal instead of step at 1024: .0099). At one byte a value and 256 bins about .33 GB, 512 bins .65 GB, without the rounding to the unit of the byte. Planned test: elaborator that reads a binary file into Nat literals of about 1 MB, 100 MB in all: times of olean writing, loading, native_decide.
Angle cells: Lean's n counts the full circle; a finer T must dominate Lean's chord on the common refinement.

## 5. Next steps (old; 1 and 3 done)
1. mergeF: restart the partial sums where the deviations of all nodes are 0 (as `finish` in strs2.cpp), put the rest into rs there; measure k = 2, 4 with es.py. If dl does not fall: more distance nodes inside the deposits instead.
2. Cap of e for P = v/2 (use P0 with a separate bound); stop rule of the halving also for linear ends with P <= v.
3. Put the best program into Ev.lean and run cmpb.py on s1 (all 20 pairs): only this decides whether proofs start. Smallest r: time.
4. Then proofs: halving (mean over a square = mean over its halves), merge lemma, second table of angles.
5. Storage test of T and proposal of the format; cost2.py; generator, driver, lemma to Facts.pair; tests per class.

## 5b. State of 29 December
- Settings, plan, hours, losses: `cost-table.md`. `native/pairs/cost2.py` reads names that rule.py no longer has; use `drive.py plan`.
- The unit of the table in lanes (ku) must fit on both sides: (4 - min T) and max T, see the comment at KU in rule.py. A wrong ku refuses every rectangle of a file.
- `meas/`: go6.py + run2.sh + ev6.py (single cells), few.py (files, user time, memory), bf.py + refit.py (times of the parts), cover.py (every part in exactly one file), bys.py (need by s). go6.py reads the rule.py that is first in sys.path: keep no other copy next to it.

## 6. How to regenerate (scratch /tmp/sigma15-native/gen, from fifteen/, python = .pyenv/bin/python3)
- /tmp/sigma15-native/e/libsx2.so (used by run.sh, Dk.lean): bash lean/native/pairs/libsx.sh /tmp/sigma15-native/e/libsx2.so inside the workspace (needs its C files from lake build).
- Bins: python lean/native/gen/mkbins.py "16 1 2 2" "16 1 4 1" "8 1 4 2" "32 2 2 1" "32 2 2 2" "32 4 2 1" "64 6 1 1" "64 12 1 1" (minutes); fine angles: FINE=16 EY=3e-5 python -O lean/native/gen/mkbins.py "16 1 2 2" "32 2 1 2" "64 6 1 1" "64 12 1 1" (35 s).
- Prototypes: copy gen/proto/* and keep/gen/proto/* to /tmp/sigma15-native/gen/proto. lib2.sh links proto/obj/*.o: make them first with `leanc -c -fPIC -O3 -DNDEBUG -DLEAN_EXPORTING` from the C files listed in lib.sh and natstub.c.
  ./lib2.sh Sc 1 0.03 8 8 ; es.py prep farF ; ./es.sh farF Sc (SUB=2 for parts, needs a program with mergeF: mk2.py as it is now) ; es.py show farF Sc. Programs Sa, Sb, Sc were made with earlier states of mk2.py; Sd = its present state.
- Sample s1.pkl, jobs and outputs: keep/gen (not in git). The cache of strings is rebuilt by cmpb.py prep.
- New tools: `proto/lib3.sh NAME TIGHT [nocap]` builds the program of `mk3.py` (Si1 = `lib3.sh Si1 0 nocap`); `EX=f16e55 go.sh Si1 TAG INDICES CONF...` runs pairs of s1 (or `SM=name`) and prints the table; CONF = parts:depth:tol[:parts of Y], or `auto[M[,tol]]`, `Kk` at the end sets K, `Vv` in front switches errors off (3v: dl = rs = 0). `At7.t`, `At8.t`: which pieces cause dl. All in /tmp/sigma15-native/gen.
- `proto/obj` must contain PrLane.o since 28 December, 20:00, and be rebuilt when SxP* or Pr* change.
