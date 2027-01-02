# Part B: one far partner (state: 31 December 2026, 20:45; part B done)

## Data for part D: `data/one-series.txt`
Lines `S c0 n`, then n lines `N c`; then `B c0 n`, then n lines `N c`. All numbers are integers; values are c / 2^32. `N` is the wave number of `Far.wn` (multiple of 4):
`s3 r <= c0/2^32 + sum (c/2^32) BJ 0 (wn N r)`, the same for `nb` with the part `B`. Both parts have the same N, |q| <= 48 (1,628 shells).
**Status: final** (fit f48c; the Lean check `OneSum*` passed on all nodes, and the theorems below are proved for exactly these numbers). In Lean the data are `SigmaFifteen.FarR.OneB.Sm.c0S`, `lS`, `c0B`, `lB` (`OneSumDat.lean`, the list as `(N, c)` with c in units 2^-32: `Bes.toR 8`). Part D with its own copies of the list proves `D.lS = OneB.Sm.lS := by native_decide`; `Sm.shells_eq : lS.map Prod.fst = lB.map Prod.fst`.
`data/one-series-orbits.npz`: the same per orbit of waves (keys mn, S, B (int64, units 2^-20), num, Q, U), read by the Lean data generator `one/onesum_gen.py`.

## Measured (series above, r in [56, 150] step .004)
| quantity | sup | allowed | limit with |q| <= 48 and no cells |
|---|---|---|---|
| s3 | 6.791 at 59.16 | 6.91 | 6.67 |
| s3 + nb/2 | 7.144 | 7.22 | 7.01 |
| s3 + nb | 7.497 | 7.53 | 7.35 |
| nb | .7556 at 64.16 | .77 | .732 |
Means over r: s3 5.825, nb .6055. Sums of |wave coefficients|: S 206.8, B 9.9.

## Method (Lean, `Solutions/Sigma15R/One*.lean`, copies in `lean/`)
- F_S = FF pS qS / (13 2^20), F_B = FF 0 kB / 2^20 (`OneDir`, `OneDens`): s3 and nb are circle means of these functions on the torus (PQ coordinates).
- Checker (compiled integer code, `OneCore` for S, `OneCoreB` for B): for a box of X it gives 4 corner values (I64, units kappa/D, D_S = 156 2^54, D_B = 12 2^58) with F(X) <= kappa bil(corners)/D on the box (`OneIf.BoxOK`), and for thin cones at the lattice point 0 (`OneIf.ConeOK`). Per frame (12 half sectors) and dyadic interval of directions (depth <= 10): lower bound of sigma by `OneGeo.sig_lower` (multilinear), edge of M by an affine bound, trapezoid in t; nb via `quot_seg`.
- Cell layout (units 2^-16, box (x0,x1,y0,y1), b <= 2(a+1)/3):
  - S: rings i < 4 (128i, 128(i+1), 0, ceil(128(i+1)/3)) with 256 cones of slopes [k,k+1]/768; a in [256,2048): (2a, 2a+2, b, b+1); a in [256,4096): (16a, 16a+16, 8b, 8b+8).
  - B: same rings/cones; a in [128,1024): (4a, 4a+4, 2b, 2b+2); a in [64,1024): (64a, 64a+64, 32b, 32b+32).
- Fit: `one/refit2.py 48 4 OUT` (exchange; 80 s with 2 threads) from the dumps of `T6` (/tmp/oneb: S near 169 s, S far 512 s, B near 49 s, B far 29 s, cones 1 min; 2 threads).
- Loss of the checker against brute force (units of F): S boxes x1 > 1/16 mean .031; S near 0 .05-1.1 (larger at x1 ~ 1/128); S cones up to 1.9; B mean .02, cones .07.

## For part C: `OneGeo.lean`
Namespace `SigmaFifteen.FarR.OneB`: `ip_sq_le`, `nsq_nonneg'`, `ip_ray`, `nsq_ray`, `far_lat`, `off`, `off_lat`, `lat7`, `sig_lower` (sigma_c(X,t) >= 4 c.y - 2 a W - s^2, the bilinear lower bound in X and direction), `quot_seg`, `w_pos`, `inv_chord`, `inv_tan`, `sqrt_chord`. No sorry; imports Mathlib and Far only.

## Theorems (file `OneFin.lean`, namespace `SigmaFifteen.FarR.OneB`)
```
theorem s3_le : ∀ r, 0 < r → s3 r ≤ ser1 (Sm.c0S / 2 ^ (24 + 8)) (Bes.toR 8 Sm.lS) r
theorem nb_le : ∀ r, 0 < r → nb r ≤ ser1 (Sm.c0B / 2 ^ (24 + 8)) (Bes.toR 8 Sm.lB) r
```
(`s3`, `nb`, `ser1` of `Far.lean`.) Axioms: propext, Classical.choice, Quot.sound and the `native_decide` equations of `mkNd_some`, `Sm.cos_all`, `Sm.okS/okB`, `Sm.cS_eq/cB_eq`, `Sm.lS_eq/lB_eq`, `Sm.rgS0-3/rgB0-3`, `Sm.slS0-6/slB0-1` (the node runs). No sorry in any One*.lean.
Pieces: `OneAvg` (sym_FS, sym_FB, avg_FS, avg_FB: HasAvg of the circle means), `OneBvP` (boxOK_FB, coneOK_FB), `OneSemD-O` (soundness of the S program; `ivS_box`, `ivS_cone` in OneSemO), `OneAsm` (boxOK_S, coneOK_S from those), `OneSum*` (P >= F at all nodes, `Sm.s3_le_ser`, `Sm.nb_le_ser`).

## Building
Module order (each with `one/lean_c.sh NAME`, never `lake build`): OneBd OneCore OneCoreB OneGeo OneDir OneDens OneIf OneAvg OneNdDef OneSemA OneItf OneNd OneSemB OneSemC OneAsm OneAsmC OneBv OneBvP OneSemD-OneSemO, then the OneSum part by `one/onesum_all.sh ORBITS.npz [SERIES.txt]` (data, machine code `/tmp/onesum/libonesum.so`, OneSumC/M/I/P/Dat, OneSumR0-8, OneSum, OneFin). The OneSumR* runs need `--load-dynlib=/tmp/onesum/libonesum.so` (in `one/onesum_build.sh`) and the objects `/tmp/oneb/One{Bd,Core,CoreB}.o` (`one/lean_c.sh NAME x`). Python: /tmp/py3 (numpy, scipy).
Compile times: OneSemG ~55 s, the other theory files a few s to ~30 s each, all under 7 GB.

## Runs (thread hours actually used)
- Corner dumps (T6) 13 min with 2 threads (0.45 h); fit refit2.py 80 s.
- OneSum node check on f48c: 987 s wall with 2 threads (0.55 h); no node failed. Smallest margins (units of F): S cones 2.32, B cones .0018, S boxes (b) .0099, (c) .0085, B boxes (b) .0025, (c) .0013.
- Total of part B well under 3 thread hours.

## Proof state
- Everything is proved: the two theorems above, with the checker's soundness for S and B, the averages and the node check.
- Not done: nothing of the task is open. Notes for a later refit: in refit2.py `cone()` should use `Y > (X+4)/3+2` and no clipping of v (the S cone margins are loose, 2.32).
