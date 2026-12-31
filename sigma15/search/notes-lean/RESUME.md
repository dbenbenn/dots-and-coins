# DONE (31 December 2026, 13:54 CET): `SigmaFifteen.fifteen : 15 ≤ BundoNakai.sigma` is compiled
**All three jobs are complete.** Directory `~/claude/disk42-search/fifteen-run/final` (oleans, 3.6 GB), sources, log and list of axioms in `lean/native/final/`. Axioms: propext, Classical.choice, Quot.sound and 1,711 equations of `native_decide`; no `sorry`, `extern` or `implemented_by` in the theory (`@[csimp]` only with proved equalities).
- Triangles: certificate `box/tab/cert-o31.pt`; 33,258,938 empty, 9,928,259 quick, 77,810 with a tree, 275,696 thin pieces, 0 failures.
- S: `fifteen-run/srun` (71 runs). Pairs: 245 files, `lean/native/final/plan.json.gz`; oleans and rows in `fifteen-run/{lib,row}`.
- The last failure, the thin triple (1, 0, 0), was cured by the corner with s1 = 2e-4 and 55 strips (`corner6`): z near angle pi 3.20 -> 2.67, near 0 3.86 -> 3.66. s1 = 1e-4 was worse (4.67).
**Checked afterwards.** Lake's content hashes of the theory (`lake build --no-build`), `NumConst`, `Ex.K0`, `Ex.NS` compiled again: same content; theory and sets of beelink identical to those here; the modules that changed after the runs of S are not below `SAll`; the index of the table (`StoreIx0`) of the pair files and of the final store have equal values (`patchtools/CmpIx.lean`).
**What `native_decide` trusts**: Lean's compiler, `libsto.so` and the libraries of the sets, made from the same sources.
**To repeat the last step**: `store/patchtools/last.sh corner6 finP29` (33 min, 8 threads) with `/tmp/sigma15-native/fin` (restore `lib`, `row` from `fifteen-run/`).

**Audit, 31 December afternoon** (`native/audit/README.md`): kernel replay of all 1,045 modules of the final environment passes; `libsto.so` rebuilt is byte-identical; 3 runs of S and 5 pair files computed again agree byte for byte. Listed on the dots-and-coins status page (15, "compiled computations"). A kernel-only version for prove2.me needs new checkers: first look in the same file.
(below: the log of the work, older states)
# Job 3 (`BRIEF-5.md`): triangle check, generator, rehearsal. State 31 December 2026, 11:35 CET
**15 <= sigma IS COMPILED WITH ONE HYPOTHESIS** (11:26, 31 Dec; `fifteen-run/rehearse`, `Fifteen0`): all runs of S, all pairs on the real rows, and all triangles with the certificate `box/tab/cert-o31.pt`, but the cells with largest side in [.001, .002] (`m = [(1, 2)]`), where the thin triple (1, 0, 0) fails by .105.
**What is left.** That failure cannot be trained away: the kernels are 0 there, the loss is Lean's window of angles (boxes 2.4e-7 wide, sides .001, .0005, .0005, nearly flat: angle steps 0 to 14 are mixed). It needs a lower corner row: file `corner4` (`STRIP['c']`, 68 pieces, s1 = 1e-4 instead of 1.5e-4; the cost of s1 is .23 in T per distance at 1.5e-4) runs on beelink, job `sigma15-pairs-b15`, plan `/tmp/sigma15-native/finP27`. Then: put `corner4` in place of `corner3` in `/tmp/sigma15-native/fin/plan.json`, fetch it, new `fifteen-run/final` with `pairs1.sh` (rows.ok and the oleans of the store, Par, Use removed), then `final.sh box/tab/cert-o31.pt box/tab/g41/T.pt.side.npz fifteen-run/final 8`.
**Corner, 12:45.** corner4 (s1 = 1e-4) is proved but WORSE: z near angle pi 4.67 instead of 3.20 (small distances have too little resolution there), .06 better near 0. So s1 goes UP: `corner6` (2e-4, bosgame `finP29`) and `corner7` (2.5e-4, beelink job b17, `finP30`); then `store/patchtools/last.sh corner6 finP29` does everything that is left. beelink kills pair files when other Lean jobs share its 26 GB.
Patches P26 (`finP26`, done on beelink) are NOT in the plan and not needed.
**S COMPLETE (15:41, 30 Dec): `SAll.one : ∀ r ∈ runs1, r.run.OK 12 b15 q15` proved** (71 runs, 34 corrected), axioms: the three and `native_decide`; oleans, sources and `runs1.bin` in `~/claude/disk42-search/fifteen-run/srun/` and beelink `~/jobs/sigma15-srun`. The triangle check must use the S of `runs1.bin`.
**Patch path rehearsed at full table size**: rows 33 s, `mkdata.sh` 3.5 min (8 jobs), StoreEq 39 s, Skip 6 s, Par0 (DC2_49, DE3_60 with holes, both patches) 132 s, Use 8 to 14 s each; only covC/covS were not run (few files).
**PAIRS (01:30, 31 Dec).** All 62 original files proved, and patches P1 to P9. Lesson: at a peak the step of the SECOND cell (hy) counts, not a finer set (DC2 .25/.0625 is better than DC5 .25/.125, and three times cheaper). The scan of the whole table with real rows finds no new cells beyond the 244 of `box/tab/g33/list.json`; last rounds running: bosgame `finP11` (B), `finP12` (DC, CA), done `finP14`; beelink job `sigma15-pairs-b7` = `finP13` (DE, DD). Then `now.sh`, table of all rows in a new `box/tab/g34`, `next3.sh` from the result of `box/tab/g33`, `store/final.sh`. beelink: `/tmp/lean-cap-1001/reserve` = 9, REMOVE when the pairs are done.
**PATCHES.** The level of the certificate is held up by a few cells: rows of DE2, DC2, DE3 with peaks .5 to 4 above the table g16 at far resonant distances (flat triangles (2, r, r'), (r, r, r), r spaced by about sqrt 3). Such cells are run again with finer steps (`patch: true` in plan.json, `store/addpatch.py`); the peak falls by 70 to 80 %. The original file still proves its other rectangles (`StoXs.runF_part_skip`, `store/libxs.sh` compiles it). `/tmp/sigma15-native/peaks.py` lists the peaks, `box/tab/dual.py` the cells that hold the level.
**CERTIFICATE.** With the cells to come masked, `next3.sh` reaches about -.24 almost everywhere (`box/tab/g30/yb3.pt`); Lean's own complete check (no proof, `diag.py` on that table, certificate ya2): 1351 of 43 million triples and 11 thin pieces fail. Then: `now.sh`, table of all rows, `next3.sh` from yb3, `store/final.sh`.
**TABLES AND LEAN'S PAIR BOUND MATCH** (29 December, 10:00). Certificate `box/tab/cert-s2.pt` with table `box/tab/g12/KEEP-T.pt` contains Lean's own raises of all 48 sets (samples 1 and 2, 12,955 rows) and their pattern elsewhere; the tables agent closes it at -.2 over all triangles without caps; q15 and the bands are final. Lean's complete triangle check: 3 far triples fail ((26, 26, .15), (26, 26, .17), (28, 14, 14)), being looked at; c5 had none.
**RUNNING (started 10:00 to 10:25).** S: beelink `~/jobs/sigma15-srun` (105 files, about 40 thread hours; run 18 fails, two cells next to 2 sqrt 3 are .2 % too low, see below). Pairs: plan `/tmp/sigma15-native/fin/plan.json`, 62 files, 436 h: part A on bosgame `/tmp/sigma15-native/finA` (26 files, job `sigma15-pairs-a`), part B on beelink `~/jobs/sigma15-pairs-b` (36 files, starts by itself after S). Both resume: start the same command again. NEVER plan again or change `Sto*`, `Sx*`, `Pr*` until they are done.
**s3 PASSES.** `box/tab/cert-s3.pt` with `box/tab/g16/KEEP-T.pt`: Lean's complete triangle check has 0 failures (14:00). Final training still needed with the real rows of all pair files and the final S.
**First bulk file** A03_0 done: 11,705 s, need minus table -.17 in the mean, worst rectangle +.22 (`store/cols/final.npz`).
**S, single cells too low.** About a fifth of the runs fail, each with one or two cells of width 2.4e-4 whose claimed value (interpolated) is .3 to .8 % too low. beelink `rfall.sh` lists what each needs (`rf/N.txt`); `store/getfix.sh` puts it into `one/fix.txt`. When `rfall.log` says ALLRF: `mks.py` (writes `SFix<i>.lean` for these runs), prove them, build `SAll`; the oleans of the other runs stay valid.
**Memory on beelink.** `lean.slice` allows 26 GB and 8 GB of swap for ALL Lean processes; a pair file takes up to 18 GB there (34 on bosgame). Two at once were killed once (CA2_31, 20:23, after 4.2 h). From now on ONE pair file at a time with 16 threads (`onepass.py run . 1 16`), S in between with 8.
**First batch of real rows** (45,123 rows of A03_0, CB2_35, BB4_25; need minus table -.04 to -.17 in the mean): four loops of `box/tab/auto.sh` give `box/tab/g19/g19_4t1.pt`: -.2 everywhere but one thin triangle (.001, .001, .0005) at -.105. Use it as START for the next batch.
**S: corrections complete** (03:00, 30 December): 90 cells in 34 runs, `one/fix.txt` is final. `SFix<i>` run on beelink (job `sigma15-sfix`, `~/jobs/sigma15-srun/sfix.log`), then `SAll` there.
**Certificate on real rows** (`box/tab/next.sh DIR START.pt cols/final.npz NAME LOOPS`: table + rounds with larger steps `big2.sh`; `auto.sh` stands still at +.47 when many rows are new). With 45 % of the rows: largest Phi found -.039 (`cert-r1.pt`). `who.py`: at the critical spots Lean's rows are only .02 worse than g16, so it is a matter of training. `store/fetchb.sh`: fetches finished files of beelink into `fin/` and writes `cols/final.npz` (not in git).
**Cost.** DC2_49 took 62 thread hours on beelink instead of 24 (fixed cost per product underestimated; hyperthreads): part B needs up to twice its plan. When part A is through, bosgame takes over files of part B from the end of the list.
**Backup** of finished oleans and rows out of /tmp: `store/rowsync.sh` -> `fifteen-run/`.
**Repairs of the morning.** (1) Strips at touching distances: 24 cells instead of 5 (need at (69, -1) 8.2 -> 3.6). (2) T cells 1e-7 wide (next to 2 and other touching distances): `StoG.Side.u` had rounded their width up to 4096 units and the table was extrapolated 170-fold (2.2 in T, and one refused rectangle); step 1 now. (3) r in 1.985 to 2.006, s < .06: one level finer.

**State of the numbers.** Second sample (48 files, one of every set but A03): beelink `~/jobs/sigma15-smpb` (45), bosgame `/tmp/sigma15-native/smpc` (DE2, DE3, DD4, DD5 with the corrected unit).
**Cost.** Plan with 12 GB: 732 thread hours in the times of the night, before the speedups below (now about half of the strings; new fit by the subagent). Cheaper settings: `native/gen/cost-table.md` and NOTES. S: 110 to 131 h in addition; its cost is real arithmetic above 64 bits, no cheap waste found (profile of SRun40: `recL` 68 %).
**Speed of the checker, 29 December** (rows byte for byte the same, except where a hint for the halving changed: raises then lower by .005 to .02): fine strings 773 -> 372 G instructions; file CB2_109 2093 -> below 930 s, DC2_153 1146 -> 696 s of CPU; memory 15.6 -> 8.4 GB. What helped: no numbers above 2^32 or floating-point literals inside functions (they are read from digits at every call: use `@[noinline]` constants); tests in 64 bits (`PrFast`); reductions shared by the products of all jobs (`PrDef.Sp.sums`); the kept side packed (`StoW`, version 4); tangent arcs from plain coefficients instead of lanes of 3360 bits (`SxPTanQ`, `SxTanQ.tanC_eq`: 2 % of the records had taken two thirds of their time); halving decided by an estimate before records are computed (`SxPHalf.pre`).
**Guard against stale libraries**: `libsto.so`, `Set*`, `Grid*` and the oleans must come from the same sources before the bulk run; build all of them anew then.
**Unit `ku`** of `rule.py`, range R = 60000 ku 2^46 / 2^(76+k) of T: 4 - min TT < R/4 (before the raises are known the table is TT - 4, and the offset 2^60 lifts by R/4) and max T < 3R/4, else every rectangle is refused. This was the failure of DE2, A03, DD3 to DD5, DE3, DC4, DC5, BB4. For F sets ku = 356137868 2^(k-10); no visible loss.

**Done and proved (axioms: the three standard ones, plus those of `native_decide` in files with data)**
| Part | Lean | Program, tools |
|---|---|---|
| `Facts.tri` from a compiled check | `Tri*` | `store/diag.py CERT STATE DIR` (whole check without proof, 6 min), `store/mktri.py DIR NFILES [K0]` |
| Tables in a store (T, raises, 1024 angle bins since 28 December: with 256 up to 3.3 was lost near angle 0) | `StoP` .. `StoR`, `Sto1` .. `Sto4` | `store/mkstore.py T.pt DIR`, `mkdata.sh DIR` |
| `Facts.pair` from files of pairs (`file_ok`, `file_set`) | `StoG`, `StoH`, `StoK` | `store/mkpair.py` (`setup`, `pairs`), `patch.py`, `drive.py` (all pairs, resumable) |
| **Files of pairs in one pass**: strings and products once, then the raise Lean needs, then the check against exactly this raise; valid for every table with at least these raises | `StoU.runU`, `StoV.runU_ok` (first version, products twice: `StoN`, `StoO`); now `StoW.runF`, `StoX.runF_ok`: one kept side, the other in chunks, cells in parts | `store/onepass.py` (sets, run, rows, export, all), `one.sh`, `mkso.sh` |
| Strips below the first node and the corner, down to distance 0 | `StoZ2`, `StoY2`, `StoH` | the same (cells `(c, -1)` and `(-1, -1)`) |
| Sharper strings: halved pieces, cut cells, merged parts | `SxH*`, `SxF3.ClOK.good` | options `Opt` = parts, halvings, tolerance |
| Bins with 64 times finer directions (`BinC.Good`) | `Fi*`, `FiAr`, `FiDec`, `SxG0` | `gen/mkfi.py` (writes `Fi*`), `gen/genbins.py` (data), `store/mkgrid.py` (module) |
| Every cell and strip is in some file | `StoJ` | `drive.py DIR all` |
| `Facts.one` from runs of S | `StoS`, `One*` | `store/mks.py`, `one/runs.py`, `one/refine.py` |
| Final theorem `15 <= sigma` from all of these | `StoF.fifteen_of_store`, `StoI.certOf` | `store/mkcert.py`, `store/rehearsal/Final.lean` |

**Measured and rehearsed**
- Grids 128x12 (5,817 bins), 64x12, 32x2, 8x1: all bins accepted by Lean, 3 to 8 s each.
- `drive.py` on three files (128 T cells, class F far out): `need`, `patch`, `mkdata.sh`, `check`: all proved with the raises that Lean itself asked for. Rounding of the raises to bins and bytes cost .11 there in the mean.
- Assembly `drive.py all` at full size, 276 files with 150,975 cells and strips, **with `sorry` in place of the pair files**: 35 s after the files exist.
- Triangle check without proof, certificate v9, tables of 21:14, final S: 61 + 7 failures among 43.5 million triples and 435,424 thin pieces.
- Earlier: `Final.lean` on the data of 19:15 with hypotheses for what was not done; runs 0, 10 to 13, 21 to 24 of S.
- Certificate w2 (all data of one age): `Fine` and Tri files 0 to 5 proved in Lean (all largest sides but 1, 103, 107 to 109; K0 = 13). An earlier failure of `Tri3` came from data of mixed ages.
- Certificate x3, K0 = 10 (triangles with smallest cell below 10 go to the thin program): only the two smallest cells failed. Cause: `mkV` lifted S over [0, .001] by 2.6 (.2 of Phi per side below .001) at the step between the first two runs. `runs.py` now raises the claims below .001 to S(.001); both cells pass. Look at `V` first if small triangles fail again.
- The first T cell and the corner run now (no refusal in class A0 at .001), about 1.5 thread minutes per cell of distances on beelink; not yet proved on data.

**S.** `one/S.csv` has no guessed cell any more (178,827 cells, four refinement rounds). The old allowance of .05 for guesses was not safe: values rose by up to .8 near 1.46, 1.99 and 3.29. Full run about 131 thread hours.

**Machine code.** `store/libsto.sh DIR/libsto.so` compiles only changed modules (objects in `/tmp/sigma15-native/obj`). Theory modules are not linked: their initializers would need Mathlib. Functions of theirs abort with their name; never replace this by a dummy value, `native_decide` would believe it. The script prints these names; today they are five `Finset`/`Multiset` functions that the checker does not call.

**One pass per file of pairs** (29 December; replaces `need`, `patch`, `check` of `drive.py`). Everything that costs time is a constant of a small module `Str<name>` that is compiled and loaded (`mkso.sh`): strings of the sides `A`, `B`, then for each rectangle the products, the raise they need, its row in bytes and the check against this very row (`U`, `StoU.runU`). Lean computes these constants once, when the file `One<name>` starts. The nodal values are a slice of `tv.bin` in the same module. `One<name>` writes the rows (`row/<name>.row`), reads them back as a literal and proves by `native_decide` that the check passed and that the literal is at least the rows of `U`. No axiom beyond those of `native_decide`. `One<name>.use` carries the result over to every table with the same nodes and parts, at least these nodal values and at least these raises. So: bulk run, then training on exactly these raises, then the triangle check. Tested with four files (two settings, a strip, a part in two files).
If all rectangles of a file are refused: one side has no string (`A` or `B` is `none`), look for a cell wider than `h` first (`mkpair.ends` now also bounds the rounded cells).
**Nodes are multiples of 2^-25** (`mkstore.py`, `mkcert.py`): the ends of the 4 or 8 parts of a T cell must be whole numbers in units of 2^-28 (`StoQ.sideOK`); before, 20,000 of 150,426 cells would have been refused.
**Frozen**: TT, NS, SM, SX of `box/tab/g5/T.pt` (`box/tab/FREEZE.json`). A change there makes the pairs void.

**Method for strips.** The tables are constant for distances up to the first node Y0 = .001 (keep it there). Changing a distance below eps <= 1/2000 changes the pair term by at most 1505 eps in the unit of T (`StoZ2.V_snd2`, `V_fst2`; until 28 December, 23:31: 20956 eps, `StoZ`, `StoY`). So a rectangle is computed from s1 on, with a raised offset, and holds down to 0 (`StoY2.strip_snd2`, `strip_fst2`; field `b` of `StoG.Side`). Cost .23 in T per distance at s1 = 1.5e-4 (`mkpair.S1`, argument `s1` of `pairs` and `zends`; the cells of a strip divide [s1, Y0]). Cells are graded: `mkpair.zends`.
The constant is sum_l kap_l wid_l: kap_l = largest change of one term of a band (entries of K and differences of neighbors, `Kb`), wid_l = area of the points of the band that notice the change (`Wid`, numbers `StoG.wid` for the bands 1 + l/36, proved in `StoK.wid_ok`; other bands need other numbers). Other versions: `check/strip_const.py`. Strip (472, -1) with F8_1, halvings 10, proved at s1 = 1.5e-4. Mean raise of T/2 (part of it for the offset) at s1 = 3.9e-6: 4.165 (.003), 1e-4: 4.237 (.075), 1.5e-4: 4.275 (.113), 2e-4: 4.313 (.151), 4e-4: 3.809 (.301): with this coarse grid the worst cells lie between 2e-4 and 4e-4, so only the last start pays; try others with the grids for small distances.

`batch.py DIR JOBS THREADS [i/n] MODULE.. | NAME:a-b` runs many files and resumes: a file with an olean is skipped.

**How to run** (python = `.pyenv/bin/python3` in `fifteen/`)
1. `lake build Solutions.Sigma15.StoK Solutions.Sigma15.StoF Solutions.Sigma15.StoI Solutions.Sigma15.StoJ` in the workspace, then `store/libsto.sh DIR/libsto.so`. After a change of `StoG` or below: remove `DIR/lib/{Set,Grid}*.olean`.
2. `diag.py` makes store, certificate and runs; then `mktri.py`; `store/run.sh DIR MODULE [olean]` runs one file (environment TH: threads).
3. Grids: `genbins.py`, `mkgrid.py`. Pairs: `drive.py plan`, then `onepass.py sets / run / rows`, `mkdata.sh NEW`, `onepass.py all`, `batch.py NEW 1 8 StoreEq`, `batch.py NEW .. Use:0-n PairAll`; the docstrings have the arguments.
4. beelink: `store/tobee.sh DIR NAME` (Wi-Fi: 9 min for 2 GB the first time), then `bash tools/run.sh . MODULE` in `~/jobs/NAME`.
Working directories `/tmp/sigma15-native/{store*,loop*}` are lost at a reboot and can be made again.

**Missing, in this order**
1. Settings for all classes, below the losses that are in `g4`; open: both distances below 1e-4, and strips of the larger distances. Then `rule.py` and the count of hours. (Subagent, `native/gen/NOTES.md`.)
2. The certificate: `box/tab/g5/KEEP-z1.pt` passes Lean's complete triangle check without proof, 0 failures, 6 minutes (store on rounded nodes: `/tmp/sigma15-native/z2s`), and closes at -.3 in the floating-point branch and bound (T in `g5/T.pt`, with the raise for the corner; expected losses, not yet measured ones). To be trained again on the real T after the need pass.
3. Before the pairs: CB with s touching 2 or 2 sqrt 3 in T cells without parts must come below about +.5 over the table ((5.94-5.95, 1.9985-2.0) had +2.25); then a random sample of 1 % of all pairs for the tables agent (`onepass.py export`).
4. The bulk runs: pairs (`onepass.py run`), S (staged on beelink: `cd ~/jobs/sigma15-srun; python3 tools/batch.py . J T SRun:0-104`, `SRun0` done), triangles (`mktri.py`); then `Final`.

**Rules from the coordinator**: no full run of S before Phi is negative on the floating-point branch and bound with tables that match Lean's pair bound and the tables agent confirms q15; then mostly on beelink, at most 8 threads on bosgame, resumable, with a monitoring section. Keep the rule q and the bands a parameter.

# One-partner bound S (job 1, 28 December 2026): **proved in Lean, checked end to end; loss at most .5 up to r = 30 (except just above 2 and 4), up to .84 beyond**
For the tables agent: losses in the unit of `S1`. Measured against quadrature (`native/proto/ref.cpp`, itself good to about .02 to .05) at sample cells of the schedule `native/one/sched.py` (`sched.py`, `kinks.py`); samples, not a supremum:
| r | loss | half width of the cells (2^-25) |
|---|---|---|
| 2e-5, 4e-5, 6e-5, 1e-4, 2.4e-4, .001 | 13.9, 7.3, 5.0, 3.6, 1.1, .41 | 1 to 16 |
| .0018 to .1 | .08 to .17 | 64 to 1024 |
| .1 to 2 | .12 to .23 | 4096, 8192 |
| just above 2 (to 2.07) | .68 falling to .46 | 1024, 2048 |
| just above 2 sqrt 3 | .11 | 1024, 2048 |
| just above 4 (to 4.06) | .66 falling to .53 | 1024, 2048 |
| 4.2 to 30, also just above lattice distances | .13 to .47 (once .56, at 12.0002, coarser reference) | 4096 |
| **30 to 46** | **.46 to .69** | 8192 |
| **46 to 56** | **.52 to .84** | 8192 |

Safe for all samples: `sloss` of `box/train2.py` + .4 clip((r - 28)/20, 0, 1).
**Beyond r = 30 the target .5 is missed.** Halving cells and tolerances gives about .6 at 45 and .7 at 50 to 56; finer boxes do not help. Reason: the allowance `Q` of the cosine is about 12 units of 2^-30 per arc however small the box, and the effect grows like r^2 (9 more units cost .21 at r = 52, .10 at 37, .02 at 20). Remedy if the certificate needs it: cosines in units 2^-34 (constants in `OneLine`, `OneMod`, `OneLns` and their proofs); expected loss then about .3 to .4, not tried.

**What is proved** (`Sigma15/One*.lean`; no `sorry`, only the three standard axioms): `OneRun.cell_sound`: every answer of the compiled `Env.cell` bounds -Sterm on its cell, for the bands 1 + l/36 and every rule with the sums `Rule`. `OneRule.lean`: the exact rational quadratics `q15` belonging to the integers of the tables (`q15_valid`: valid for 15 points, `q15_K`: the integers 2^20 K, `q15_rule`). `OneRun.one_of_runs`: runs that join from 0 to 56 give the statement of `Facts.one`.
The constant terms c0 of `q15` are up to 27/2^20 below those of `cert/q15.npz` (rounded so that `Valid` holds exactly); `Cterm` must be taken with `q15`.
**`Facts.const`** (no file bounded it until now): `NumConst.const_ge` from the areas of a grid; `Ex/K0.lean`: for `q15` and the unit 10^4 sqrt 3, **C0 = -692.187** is allowed (value -692.18734; standard axioms only). So of `Facts`, `start`, `mono`, `valid`, `const` are done, `one` needs the runs, `pair` and `tri` the tables and the certificate.
**End to end**: `Ex/S1.lean`, four runs (from 0, .0015, 2.05, 37; 37 cells) with `native_decide`, 23 s with 8 threads; axioms: the three and that of `native_decide`.
**How to run**: `native/one/build.sh` (objects, plugin, programs), `olean.sh MODULES` (oleans), `build/gen` (least accepted values of a run), then Lean with `--plugin=native/one/build/libSolutions_Sigma15_OneCell.so`. Without the plugin the same file would take hours.
**Cost of all of S**: about 180,000 cells, about 110 thread hours (rough; from cells of 1 to 6 s beyond r = 12 on the loaded machine). Beyond r = 30 the tolerances are now 1000:8000:1000, which adds about .02 to the losses above and saves a third; 4000:20000:3000 would add .1 and take a quarter of the time. Not run: the certificate is not ready.
**Method**: -Sterm = 12 (-C + int u P_N - int v P_M) over the half sector at fixed y; P_N <= sum of arcs arccos(x_l)/pi less the overlaps of adjacent ones, P_M >= sum of arcs. arccos lies below its tangents and above its chords, and x is linear in (r, y) up to second order; so only second-order errors remain on a box. Boxes are refined by quadtrees. Small r: only a strip near |y| = 1 can have an arc of l != 0; the first cell uses the constant 1/2.
Tried and rejected (`native/proto`): first-order majorant of the torus function (`one.cpp`: loss 10 to 17 at mesh 1/512, .5 would need about 1/12000), semi-convex tables (`two.cpp`, `ad.cpp`, `tor.cpp`).

# Compiled checker for pairs (job 2, 28 December 2026): **done, proved from the program to `PairBP` and `BlockB`**; see `PAIRBOUND.md`, `native/pairs/README.md`
No `sorry`; soundness with the three standard axioms, in the examples also those of `native_decide`. No bulk data were made.
- **Program**: strings computed from the pieces of the bins (no stored data, up to 16384 tiles), strings of the bound, number-theoretic transform, products, per angle cell the products or the cap. `Sx.runPairC`, `runBlockC`, `runManyC` (many rectangles, every cell computed once: use this one).
- **Final theorems**: `Sx.runPairC_ok`, `runBlockC_ok`, `runManyC_ok` (`SxF2`), with `ClOK.comp` (`SxF3`) for computed strings.
- **Examples end to end**: `Ex/CF` (far), `Ex/CN` (near, diagonal form), `Ex/CB` (rectangle, and two rectangles through `runManyC`); the older `Ex/QF`, `QN`, `QB` use stored strings.
- **Cost for `box/tab/g3`**: about 150 thread hours (70 products, 84 cells in groups of 8 x 8); a model, see the README. One run per rectangle would cost about 900.
- **For the tables**: (1) 2048 or 4096 angle cells only pay with narrow cells of distances, otherwise the bound gets worse: table in the README. (2) `U = 1024` for 2048 and 4096 angle cells, else `rangeOK` refuses. (3) Rare refusals below r = .14 at 4096 tiles.
**What is missing for the final theorem**: the certificate and its tables (box/), a generator that turns a state into files with `runManyC`, `Facts.tri`, and the runs of S (about 110 thread hours).

# Lean theory for sigma >= 15: state (26 December 2026)

## Third assignment (integer checker, `BRIEF-3.md`)
**Open problem of the numbers, found 26 December, late: the loss of the one-partner bound S does not appear in the budgets (as far as I found), and with the present checker it is too large.** In `Phi` (`Defs.lean`) S has the weight 1/13 per side and T 1/2 per corner, so in the unit of the T losses a loss of S counts 2/13. Measured (`exact/int/loss1.py`, D and N together): r = 37.1: 35.8 at step f = 1 with 199 pieces, 10.3 at f = .5 and 4.6 at f = .25 with 1942 pieces; r = 9.3: 42, 12.3, 4.7; r = 4.14: 19.6 (f = .5); r = .12: 7.2 to 11.7. Three sides at 4.6 cost 2.1, nearly one corner budget, and would need thousands of CPU hours. The table S1 in `box/train2.py` has no loss at all.
The theorem (`one_file`) is right; the method is wrong for S: it bounds each arc absolutely, although only the mean over all angles counts. See "A better way for S" below.

**State: the checker for pairs is complete and proved, and a far pair, a near pair (both inside their budgets) and a pair with a very small distance are checked from the hints to the bound of the pair term. The one-partner bound is proved too, but too lossy to use (next paragraph but one).** No `sorry`; axioms only propext, Classical.choice, Quot.sound. Design: `CHECKER.md` (section 6 is what was built, section 7 the blocks); sources `Sigma15/Num*.lean`; generators and tests `exact/int/`.
No gap in the theory was found. Nothing is published, and no data were produced in bulk.

| What | Lean | Says |
|---|---|---|
| bins | `NumCol.colGeo_ok`, `NumColG.volC_ok` | a bin is the exact disjoint union of its pieces; areas from both sides |
| strings of a piece | `NumReg2.region2_sound` | hints of the arcs accepted -> node strings and errors of N or M |
| strings of a cell | `NumColG.cellCN_ok`, `cellCD_ok` | stored numbers are strings of N (and D) in a bin, for all distances of the cell |
| one pair | `NumGrid.pair_file` : `PairB` | `-(kappa Vterm) <= table`, bilinear in the distances, linear between grid angles: the form of `Facts.pair` |
| **a rectangle of distances** | `NumBlk.block_file` : `BlockB` | the same for all distances in a cell of T, from four corner tables; the tables of the pairs of cells are interpolated by the kernel |
| one partner | `NumGrid.one_file` : `OneB` | `-(kappa Sterm) <=` a linear function on the cell: the form of `Facts.one` |
| distances from 0 | `NumZ*`, `NumZCC` | the same at the positive distances of the first cell |

### Losses (Lean's table minus the main part, mean over the angle; the emulation `loss2.py` agrees within 3 %)
Setting = tiles, directions x sub-bands, step f, pieces (UH half width, SR levels).
| Pair | Setting | Loss | Budget |
|---|---|---|---|
| (37.13, 26.93), checked by Lean | 512, 8 x 1, f = 1, UH 4 SR 1 | **2.28** | 2.56 |
| (9.32, 4.14), checked by Lean | 512, 16 x 1, f = .25, UH 1 SR 3 (1478 pieces) | **3.06** | 3.24 |
| the same, checked by Lean | 512, 8 x 1, f = .25, UH 2 SR 2 (548 pieces) | 4.48 | 3.24: over |
| the same | 1024, 8 x 1, f = .25, UH 1 SR 4 | 2.84 | 3.24 |
| (.12, 9.32), without D, checked by Lean, two sets of pieces | 512, 16 x 2, f = 1, small one UH 1 SR 4, large one UH 4 SR 1 | **3.08** | not known |
| (20.14, 23.8) | 512, 8 x 1, f = 1 / 2, UH 4 SR 1 | 1.42 / 2.58 | 2.31 |
| (4, 3.4641), lattice lengths | 1024, 8 x 1 / 16 x 2, f = .06, UH 1 SR 4 | 2.76 / 2.06 | not known |
| (9.165, 10.583), lattice lengths | 1024, 8 x 1 / 16 x 1, f = .06, UH 1 SR 4 | 2.46 / 2.03 | not known |
| (.12, 9.32), (.12, 25.1), without D | 512, 16 x 2, f = 1, small one UH 1 SR 4, large one UH 4 SR 1 | 2.73, 3.96 | not known |
| (.12, .9), (.12, 2.5), (.12, 3.7), (.18, 4.07) | 512, 16 x 2, f = 1 (last .25), as above (last UH 1 SR 4 for both) | 1.9, 4.0, 5.7, 3.6 | not known |

The rows without "checked by Lean" are emulated. The rule for the first cell of distances is proved (`cellCN0_ok`, `cellCD0_ok`), and `cell0.py` runs it on single bins; a complete pair with it has not been made.

### Times in the kernel (bosgame with 28 busy threads)
- **Products: .1 ms per large multiplication of 512 tiles, nine per product of the rule.** A far pair (40 products) costs 36 ms, a near one (182 products) about 165 ms by the same rate (1.05 s in a file of its own, with the preparation). The packing of 40 products into one huge multiplication is slower.
- Per file and cell: .2 s for each first and .11 s for each second partner (derived strings, reversal). Cut the files into blocks of about 30 x 30 cells or more; at 4 x 4 (1.9 s) this preparation is half of the time.
- **Strings**: once per cell. 60 to 90 s for a far cell (199 pieces, 100 to 144 arcs each), 5 minutes for the near cell r = 9.32 with 1478 pieces, N and D; about 3 ms per arc under load. GMP is 16 % of it, the rest is the kernel's own handling of terms (whnf cache), so fewer reductions per arc is what would help; packing the residuals or sharing a model between bands would not. The check of the model of a cell: 2 s.
- A theorem per pair costs 130 ms outside the kernel, most of it for the four tables as literals (32 kB). `block_file` needs 160 ms and 35 kB for a whole rectangle.
- Cell files 2 to 3 MB, grid files 1.3 to 3.7 MB (about a minute), pair and block files 35 kB.

In these files the far pair costs .24 to .41 s, the pair (.12, 9.32) has 138 products.

**Total for the state `g1` of the tables of the evening of 26 December (`exact/int/cost.py`): 6.5 million pairs of cells, products 120 h, strings 206 h of CPU time**, on bosgame and beelink together less than a day. The estimate at the start (26 h and 107 h) had fewer pairs; the strings are computed once per cell, not once per file.
It assumes the settings above, which are not everywhere known to meet the budget.

### A better way for S (tested in floating point only, `exact/int/torus.py`)
For X = r e(alpha) and p = l + X the closed disk of radius |y| about y contains p iff 2 y.p >= |p|^2: a condition that is linear in y and knows nothing of r. So **-Sterm(r) is the mean over the circle of radius r of one fixed function F with the period of the lattice**:
F(t) = sum over bands of the integral of a_l M(t, y) - b_l N(t, y) over y, a = -(cM + cMM), b = a + (cN + cMN + cNN).
- Along a ray (direction u) N = 0 from |y|^2 = min over p of |p|^2 / (4 (u.p/|u|)^2) on, so F(t) is an integral over the direction only, without lenses.
- Checked against the strings (thin cells, 1942 pieces; their error in brackets): r = 37.13: 21.80 / 21.64 (1.8), 9.32: 18.50 / 18.32 (1.5), 4.14: 10.31 / 10.23 (1.6), 1.2: -.33 / -.16 (.7), .12: -41.0 / -41.4 (7.7).
- F on 96 x 96 nodes with bilinear interpolation changes S by about .4 at r > 4, .6 at 1.2 and 1.8 at .12 against 48 x 48 nodes: **one table for all distances instead of 10^4 cells.**
- Missing: a proof plan. Wanted is a piecewise linear majorant of F on the torus with an error of second order in the mesh (a bound of first order would need a mesh of about 1/8000), then the mean of the majorant over a circle, for all r of a cell. This is a job of its own, theory and checker. The existing `one_file` can serve as the independent check.

### What the tables should use
- 8 directions, one sub-band, but many fine pieces: pieces cost only in the strings, bins cost in every pair. n at most 1024 (n must divide 3072 STEP, STEP odd).
- **The bound is not symmetric in the two cells: take the smaller distance as the first one** ((4.07, .18): 3.6 instead of 4.8).
- **The two cells of a pair may have different pieces** (`BASE=` in `files.py bins`): fine ones only for distances below .3. This is the difference between 60 h and 1200 h for the pairs (large, small).
- 16 directions at 512 tiles beat 8 at 1024 for the near pair: the same loss with half the lanes.
- Hints: Lean accepted all 22,144 sampled boxes at 16 distances from 3 to 42 (`test_reg.py`), after one refusal at (9.32, band 6, column 12) had led to a margin for the ranges of tangent arcs.
- Cells of a rectangle must begin and end at multiples of 1/256 of its side, in units of 2^-28 (arguments `u<integer>`).
- `loss2.py` gives the loss of any pair and setting in 10 to 60 s; use it, not `units.cpp`, for what Lean will accept.

### Things that were wrong on the way (so that nobody repeats them)
- The end of an arc has an error after *and before* a grid angle; the first prototype forgot the second (.8 in a digit).
- `utan` and `ugap` were false as first defined; corrected before they were proved. Tangent arcs paid for an error of their length on the right side too (1.36 times too much `dl`).
- A rounding unit in an empty lane costs through a square root: exact lanes must stay exact (`mixC`; covariance 1.17 instead of 1.85).
- Lean refused hints of regions for distances below 2 (tests "at most half a turn"); the tests now allow a full turn, and the origin and its six neighbors have smaller constants.

### Earlier estimates, replaced
`ladder.py` assumed 8 r ends per string. Its losses came from `units.cpp` with splitting depth 6, which uses about 25 times as many units.

**State: both assignments are done. A, B, C are proved and assembled (first), and so are the criteria for the inputs that `units.cpp` only samples (second, next section).**
No `sorry`; axioms only propext, Classical.choice, Quot.sound (checked over the 897 theorems of the namespace). Nothing is published on prove2.me.
Sources: `Sigma15/` (copy of `~/claude/prove2me_workspace/Solutions/Sigma15/`, which imports `Solutions/Sigma14`).
Build: `cd ~/claude/prove2me_workspace && LEAN_PRIORITY=8 lake build Solutions.Sigma15.Main Solutions.Sigma15.Inputs Solutions.Sigma15.Example`.

**Gaps of `exact/RULE.md`: none new in this round.** Its remainder section ("A remainder that can be proved") is replaced by the criterion below, which also covers the bands cut by the hexagon.

## Second assignment: proved inputs for the box lemmas
**Design.** The ends of an arc are `phi - h` and `phi + h`; `c = y - l` is the center of the disk, `R = |c|`, `phi` its direction, `q = sqrt(sigma)`, `cos h = (r^2 + R^2 - q^2)/(2 r R)`.
`q`, `R`, `phi` do not depend on the distance `r`: they are tables per (disk, box of directions and levels), computed once for all distances. Only the model of `h` belongs to a cell of distances, and it serves both ends.
A band cut by the hexagon only changes the tables. All box coordinates x, y, z are in [-1, 1].

| Item | File: name | What has to be checked |
|---|---|---|
| 1 `del` | `Model`: `hw_model` (from `HH_bound`, `Glue.ray_bound`, `Area.end_near`) | 10 rounded coefficients of h and the hint delta: one inequality `res <= gamma delta`, `gamma <= (r0-rho) R- (s - tau - A1 - A2 - delta)`, and the sums of absolute values |
| | `Inputs`: `resid_split`, `Q3.sum_le_ten` | the ten residuals as sums of vectors (for packed integers) |
| | `Tables`: `Near.add, smul, mul, quot, sqrt, cos, sin`; `Inputs`: `near_dir, near_sec, near_wid, near_level, near_coord, center_pt, near_nsq, near_lift` | tables of q, R, phi: quadratic models in (x, y) with a remainder; roots, quotients, angles are guessed and checked by multiplying back |
| | `Tables`: `lift, measurable_lift, lift_spec, lift_range` | the measurable polar angle that `Arcs.dig_fN`, `dig_fM` ask for, one per region and disk |
| | `Inputs`: `arc_ends`, `model_dev`, `regular_model` | both ends in tiles; then `regular_box` with explicit `kappa`, `kappa1` |
| 2 `et`, `wt` | `Density`: `dens_model`, `dens_full`, `mean_wid_tan` | linear model of `1/cos^2` with remainder `om`: `et = ((2+|k|) om + |w1 - k w0|)/(w0 - om)`; mean width = difference of tangents. A cut direction may lie in a box (`om`, `kappa` pay for the kink) |
| | `Density`: `area_sum`, `weight_near`, `dec_reweight` | rational weights; the change is released in `rs` |
| 3 no arc | `Inputs`: `box_empty`; `Range`: `hw_zero`, `arcStr_empty` | one comparison: `sup(q+R) <= r-` or `r+ <= inf(R-q)` |
| 3 whole circle | `Range`: `hw_quarter` | never happens: sigma <= R^2 in the hexagon, so h <= pi/2 |
| 4 `es, ee, el` | `Range`: `hw_le`, `le_hw`, `range_dev`, `sing_box` | tangency: h in [H-, H+] with `A+ B+ <= r- R- H+^2 (1 - H+^2/12)`, `r+ R+ H-^2 <= A- B-`, A = q+R-r, B = q+r-R; nodes within d of the far ends of the range |
| | `Range`: `max_dev, min_dev, lens_length`; `Inputs`: `lens_regular`, `le_of_models` | vertex: models of the ends and of the four differences e_i - s_j; without a vertex the lens is an ordinary interval |
| 5 trigonometry | `Trig`: `UV.small, add, round, table, neg, angle, sum_abs, tan` | errors of products of unit vectors add up; entries are rounded inwards (c^2 + s^2 <= 1) |
| 6 constant | `Area`: `volume_Disk` | pi/sqrt 3 |
| 6 first cell | `Tile.Str.Holds` has a set `J` of positions, `Cell.CellStr` uses `pos r0 r1` | nothing is asked at distance 0; `m0` is just the end of a chord |
| | `Range`: `hw_origin` | disk about the origin: `h = pi/2 - r/(2q)` up to `2 (r/2q)^3` (2e-12 for r <= 2e-4). Other disks there: `box_empty`, or a tangency box with h <= pi/2 |

`Example.lean`: `hw_model` on one far box with rational data; every hypothesis except the enclosure of cos and sin is checked by `norm_num`.

### How loose (random boxes of real strings, n = 512; no criterion was ever below the sampled value)
| Criterion | Script | Against the sampled value | Forced splits |
|---|---|---|---|
| `del`, whole chain with proved tables and rounded coefficients | `check/crit6.py` | dq + del is 1.03 to 1.29 times dq + 1.3 sampled del (what `units.cpp` counts now); del below dq in the median everywhere | 0 to 1 % |
| tables: remainder of R, phi, q | `check/crit3.py` | 1.7 to 3.2, 1.6 to 3.7, 1 to 1.3 times | none |
| `et` | `check/crit3.py` | 1.6 to 1.9 times the sampled one | none in 1600 |
| no arc | `check/crit4.py` | exact: 0 of about 15,000 boxes missed | none |
| tangency, d + travel/4 | `check/crit4.py` | 1.02 to 1.15, at depth 3 and 4 up to 1.8 (without the factor 1.3 of `units.cpp`) | none |
| vertex, d + travel/4 | `check/crit5.py` | 1.05 to 1.8; only 2 to 21 boxes per depth. Ranges alone, without models: 2 to 8 | none |

The factor SF = 1.3 of `units.cpp` can go once these replace the sampled values. The trigonometric table and `hw_origin` were not tested by a script: their errors are explicit (step 1/1024: 6e-14 per entry, plus the rounding).
`check/crit.py` is a rejected variant (six dot products per end, no shared h): 13 to 19 times the sampled remainder.

### Operations (`check/ops.py`)
**166 per arc, 83 per end**, not counting absolute values: 86 for the ten residuals, 57 for the inequality, 23 for the two ends in tiles. At 4 us that is about 330 us per end, five times the cost of reading the hints; 10^8 ends would be about 9 CPU hours.
- The residuals are the place to save: with the coefficients packed into one integer, `resid_split` needs two products number times vector, two for the second linear form and one product of packed linear forms, and
  one mask can test that all ten are at most t in absolute value (`sum_le_ten`). The hints take 0 to 28 % of the budget of `del`, so 10 t instead of the exact sum is affordable. Not measured in the kernel.
- One model for all bands of a (disk, bin): the tables of R and phi would allow it, but the remainder grows with the cube of the box; four bands together cost a factor 2.3 to 2.9 in the total error with the first criterion (`crit.py`). Not pursued.

## Interface
`Defs.lean`: `structure Facts n L b q c kappa C0 S T` is everything that tables and certificate have to supply. L bands with levels b, quadratics q (rational), certificate c, unit of area kappa, constant C0, one-partner bound S r, pair bound T r s theta.
`Main.fifteen_points_of_facts : Facts 15 L b q c kappa C0 S T -> (every 15 points can be covered) and 15 <= sigma`. `points_of_facts` is the same for n >= 3 points.

How the integer checker gets to the fields of `Facts`:
1. `valid`: decidable. `const`: `Bins.volume` gives the areas of the bands from the bins; `Area.volume_Disk` that of the disk (pi/sqrt 3 in these coordinates).
2. `one`, `pair`: choose bins (`Cell.Bins`; `Sector.bins_cover` shows that they cover), cells of distances with strings (`Cell.CellStr`), then `one_cell` and `pair_cell`. `pair_cell` allows for every product one of three bounds
   (`Adm`: any sign, one-sided with w3, dropped if the coefficient is >= 0). `angle_cell`: every angle in [0, pi] is in a cell k <= n/2.
3. `CellStr`: fill `Tile.Str.Holds`. The digits of M and N are 1 - arcs + lenses (`Arcs.dig_fM`, `dig_fN`), those of D their difference (`Cell.dig_fam`).
4. An arc: cut the region into boxes (`Glue.region_dec`), in a box use its coordinates (`Glue.dgt_Box`), bound each end (`Regular.regular_box`) or both (`Rule.sing_dec`), then `local_sub`, `local_dec`, `Dec.nodes`, `Dec.runs`, `partner_dec`, `Dec.add`/`smul`.
5. `tri`: the certificate on all triangles (box tree); nothing of it is here.

## What is proved
| Item | File: name |
|---|---|
| A1, A2, A4 (averaged inequality) | `Avg`: `averaged` |
| A3 (quadratics) | `Defs`: `Quad.Valid` (decidable) |
| A5 (certificate step), assembly | `Main`: `center_compare`, `small_cover`, `points_of_facts`, `fifteen_points_of_facts` |
| A6 (diameter) | `Diam`: `points_of_small_diameter` |
| pair mean even in the angle, symmetric | `Avg`: `Vterm_neg`, `Vterm_swap`, `Vterm_arccos` |
| B1 | `Tile`: `prod_le`, `le_prod`, `cw_le`, `cw3_le` |
| B2, B3, B5 | `Tile`: `cor_abs`, `cor_ge`, `dig_turn`, `dig_part` (quarter tiles) |
| B4 | `Tile`: `sum_dec`, `Dec.*`, `mean_abs` |
| B6 | `Cell`: `term_drop`, inside `pair_cell` |
| C1 | `Disks`: `three_disks`, `fM_eq`, `fN_eq` |
| C2 | `Disks`: `mem_arc_iff`, `end_sign`, `mem_lens_iff`; `Glue`: `gR_eq`, `end_of_root`, `model_near` |
| C3 | `Boxes`: `U_tri`, `U_Phi`; `Ends`: `box_mean`, `box_mean_one` |
| C4 = RULE 1, 2 | `Rule`: `gap_rule`, `gap_quarter`; `Regular`: `regular_box` |
| C4 = RULE 3, 4 | `Boxes`: `law_lip`; `Regular`: `quad_box`, `near_lip`, `regular_box` |
| C4 = RULE 5 | `Rule`: `digit_between`, `digit_near`; `Regular`: `regular_digit` |
| C5 (tangency or vertex) | `Rule`: `sing_dec` |
| C6 (box errors to strings) | `Rule`: `Dec.nodes`, `Dec.runs`, `Dec.sum`; `Glue`: `local_dec`, `region_dec`, `partner_dec` |
| C7 (half sector), exact area measure | `Sector`: `mean1_eq_half`, `mean2_eq_half`, `integral_Bin`; `Area`: `box_law`, `nu_split` |
| inputs of the box lemmas | see the second assignment above |
| strings to `Facts.one`, `Facts.pair` | `Cell`: `one_cell`, `pair_cell`, `Vterm_eq`, `Sterm_eq` |

## Open, all of it on the side of numbers
- The integer checker, its strings, the tables S and T and the certificate, with a proof that they satisfy the hypotheses above.
- The lemmas are about real numbers. The checker needs its own integer (packed) versions of the tests and a proof that they imply the hypotheses after casting; no such casting layer is here.
- Far mode: `Adm` covers dropping products. Anything else a far table uses (a bound for all r beyond some distance, not on cells) would need its own lemma.


## Findings, third round (12, 13; since applied in `RULE.md` / `units.cpp`)
12. **Box with a tangency: the deviation of the length belongs in `dl` too.** RULE.md and `units.cpp` (`er = ... max(es, ee)`) take the larger deviation of the two ends and release the length only at the last tile.
    But an angle that has passed both ends of an arc already sees the change of its length, up to es + ee.
    Counterexample (grid angle just below d; center's arc empty at 0, at both nodes): 3/4 of the box has the arc [-d, d], 1/4 the empty arc at d. Both ends deviate by at most d, travel 0, but the partial sum is off by 1.5 d.
    Repair: `er = SF w max(es, ee, el) + w gp`. Proved in this form (`Rule.sing_dec`).
13. **Point 2: V and the bracket need the travel of the shifted end**, v + k xz/3 instead of v (since finding 9 put k xz z/3 into m(z)): `va = fabs(q.v + kp*q.xz/3)` in V, in X, Y and in the test |v| <= c. `Rule.gap_rule` takes the bounds of the actual travel between the nodes.
Also needed for a proof of `del` (`deltest.py`): with rounded model coefficients h(0), h'(0), h''(0) do not vanish; `Glue.ray_bound` keeps them: |h(1)| <= |h(0)| + |h'(0)| + |h''(0)|/2 + sup|h'''|/6.

## Findings, second round (7 to 11, repaired in `units.cpp` / `RULE.md`; on paper, numbers from `check/rule.py`)
Notation of RULE.md: end = b + p x + q y + v z + quadratic terms; xz, yz = cross terms with the distance.

7. **Point 2, tangent gap with cross terms: wrong.** The slope of the mean in z is E[(v + xz x + yz y) 1{passed}], not v Phi.
   - If |v| <= |xz| + |yz| the travel changes its sign inside the box. Counterexample: end = xz x z, nodes z = -1, 1: T and Phi agree at both nodes, so the rule gives 0; the true chord error at z = 0 is |xz|/4. Repair: use the general bound V/2 there (V as in `units.cpp`, with |xz| + |yz|).
   - If |v| > |xz| + |yz| the slopes are only known in a range; `.02` added to g(1 - g) is not enough. In 4000 random boxes 665 violate the rule, 250 of them with |v| > |xz| + |yz|.
     Repair (no violation in the same 4000): with c = |xz| + |yz|, travel per sub-interval between 2(|v|-c)/P and 2(|v|+c)/P, secant s = |T1 - T0|, a <= b the two values of Phi:
     X = s - max(2(|v|-c) a, 2|v| - 2(|v|+c)(1-a))/P, Y = min(2(|v|+c) b, 2|v| - 2(|v|-c)(1-b))/P - s, gap = min(V/2, X Y/(X + Y)). For c = 0 this is the old formula.
8. **Point 5, "a digit is monotone in the end, so it lies between the node values"**: needs the same sign condition. With end = xz x z the digit is |xz|/4 at z = -1 and 1 and 0 at z = 0. Repair: if |v| <= |xz| + |yz|, widen the range by V. (The intersection of the two ranges is right: both bound the same digit.)
9. **Point 3, density with cross terms.** The mean of (1 + k x)(xz x z) is k xz z/3; it is not in m(z). Repair: m(z) with k (p + xz z)/3 (the same place where `ax[p]` is formed). In the bounds use the largest |p + xz z|, |q + yz z| over the nodes.
   The mean error of the density remainder is et (|p| + |xz| + |xx|), and has to be released in `rs` (RULE.md point 4 names only `del` + zz/P^2; the code has et |p| but not the other two). The code's |k| (|xx|/4 + |xy|/4) is not needed: these means vanish.
   Better constant: replacing the density 1 + k x by the shift k p/3 costs at most |k p|/3, not |k| (2|p|/3 + |q|/2).
10. **Point 4, zz/P^2 is missing in `ra`** (`units.cpp`: `w*(gap+dq_+q.del)`; it is in `pad` and in `RE` only). RULE.md has it right.
11. **Last tile of a string without a free tile** (`end = ... || j==n-1`): `dl[i] = 0` drops the chord errors `ad[i]` of that grid angle. 8 of 24 strings tried (r = 6 ... 25, n = 32 ... 128) have such a tile. Repair: `dl[i] = ad[i]` at every end of a run (it is 0 at the free ones).

For a proof of `del` (last section of RULE.md): |dg/dbeta| >= gamma is needed on the whole range of angles model +- del, not only at the model, and its sign has to tell start from end.
The sampled `cn == 0` test (box without an arc) also needs a proof, for instance that |c| is monotone in the direction on every bin.
Checked and right: points 1 and 6 (partial sums, release), 3 for the quadratic terms, the angle cell `max(C[k-1], C[k])`, the quarter tiles, the rounding.

## Findings, first round (repaired in `units.cpp` / `pair.py`): places where `exact/pair.py` / `exact/ends.cpp` do not bound what they claim
Found on paper while preparing the lemmas; none of them breaks the plan, all have a repair. The integer version of the strings must use the repaired forms: the Lean lemmas prove only those.
`check/gaps.py` measures the cost of repairing 1, 2 and 4 on eight pairs: median over the angles +.01 to +.24 per pair, maxima +.11 to +.73, at (2.004, 2.004) +2.7. `sound.py` did not see them because the other terms have slack.

1. **Covariance between grid angles** (`bound` + `at(T)` in `sound.py`). The loss C[k] with suprema over shifts by 0..1 cell covers the angles (k+g)/n, 0 <= g <= 1. Interpolating (1-g) C[k] + g C[k+1] is wrong: C[k+1] says nothing about angles below k+1.
   Counterexample to the whole bound: f = 1 on [0, 1/2], h = 1 on [0, 1] (unit = one cell, both 0 elsewhere), angle 1/2: mean of f h over the cell 1/2, main part 1/4, C[0] = 1/4, C[1] = 0, other losses 0; so the interpolated bound is 3/8.
   Repair: use C[k] on the whole cell of angles [k, k+1] (after symmetrization (C[k] + C[-k-1])/2). The terms dist, rest and angle may be interpolated: each of their bounds holds at both ends of the cell.
2. **Quarter tiles** (`strings2`, `d_`). Between two quarter shifts the digit differs from the chord by at most (e(1-e) + l(1-l))/4, e and l = digits of the entering and the leaving quarter tile, not by |e - l|/16.
   Counterexample: e = l = 1/2, entering quarter 1 then 0, leaving quarter 0 then 1: the true deviation is 1/8, the formula says 0.
3. **Rounding of the cumulative sums** (`bound`, `q`). The half unit is added to `dl` only where the string or its distance error varies (`nz`). But the rounding error of the cumulative sum also stays along a stretch of digits equal to 1 (or 0) and multiplies the jumps of the partner there.
   Repair: add the half unit to `dl` everywhere (costs nothing where the partner is constant), or release it at the end of the run in `rs`.
4. **Distance error at a kink** (`kink`, called for `ra` with 2w). For an end that sweeps [z-s, z+s] linearly, the chord error at a grid angle at distance m from z is (s^2 - m^2)/(2s), not (s-m)^2/(2s): too small by the factor (s-m)/(s+m). (For the quadrature term `qa` (s-m)^2/(4s) is right.)
5. **Weights at the hexagon** (`ends`, `W`). In a band cut by the hexagon the width of the band depends on u; `ends` freezes it at the middle of each of the Ku parts of the bin. Digits and `wt` are then means for a slightly different measure than area. Not in the error terms.
   Repair: an error term, or bins whose measure is exact.
6. `LEAN.md` B3: the coefficient is |a(i) - a(i-1)| (backward difference) next to b(i)(1 - b(i)). `pair.py` takes the maximum of both differences, which is fine.

Checked and right: B1 both forms, the use of the one-sided form `w3` only for nonnegative coefficients, the matrix `KM`, the weights `W`, the far mode, the summation by parts with `gr0`/`gr`, A1-A6.
Missing from `LEAN.md`: the reduction from all directions to half a sector of 30 degrees (`fl`: mean over the angle and its negative), and that the pair mean is even in the angle; added to the work list as C4.
