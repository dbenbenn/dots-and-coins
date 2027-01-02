# Part D: Bessel functions and scans (state: 1 January 2027, 03:45 CET)

Prototype: `bes/gen.py` (test series, floating point), `bes/proto.cpp` (scans in double), `bes/scanreal.py` (E and J with the series of parts B and C).

## Lean: proved (`Solutions/Sigma15R/Bes*.lean`, axioms propext, Classical.choice, Quot.sound)
- `BesA`, `BesB`, `BesD`, `BesE`: J_m by recurrence with error, amplitude and phase, second-order bounds between nodes, envelopes from 1000 on.
- `BesC`: the program (no imports, no proofs). `BesF` one partner, `BesG`, `BesH` the pair series at a node, `BesI` the data made from coefficients, `BesJ` blocks and tails, `BesK` table and boxes, `BesL` the joint scan (`blkJ_sound`).
- `BesM`: `one_field`, `pair_field`, `two_field`, `far_bounds` : `FarBounds` from part B (`s3 <= ser1`, `nb <= ser1`), part C (`OneHyp`, `TwoHyp`: the interpolated bound between two nodes) and checks.
Compile and test: `bes/all.sh`, `bes/besc.sh`, `bes/lc.sh`, `bes/sm.sh`; data for Lean: `bes/gendat.py` (strings, `decS`, `decP`); samples in `bes/sample/`.
Series of part B are used as they are (unit 2^-32, `toR 8`); the theorem rounds them to 2^-24. Tails need `j / 2^e >= 1000`.

Samples checked by Lean on the real provisional series (hypotheses of B and C assumed): `one1` in full (`ThmE`), `pair` in full for the cell [2, 2.01] (`FullE`, 4 min 45 s), `two` in full for the cell [.42, .43] (`FullJ`, 13 min 32 s with 111,000 distances: joint to 66, then separate, tail 2300), one block of the joint scan at the maximum r = 67.31 for z in [2, 2.01] (`ThmJ`). Files with long `native_decide` calls need `set_option maxHeartbeats 0`.

## Bridge to part C (`BesW` program, `BesWR`, `BesN`, `BesO`)
- `WD` (a, b, m, C, D; unit 2^-30), `wavesR l : List Wave`. `wdOK NM Ns P0 l p A = true` (native_decide) gives `P0/2^30 + mean of the waves <= p/2^24 + serA NM Ns A` (`wd_le`): grouped by shell and mode, rounded to 2^-24, 83/1000 of the rounding in the constant. A wave (0, 0, m = 0) must have C = 0. 137,861 waves: 3.2 s for the whole test file.
- `two_cell`, `one_cell`: from part C's inequality for a cell to `TwoHyp`, `OneHyp`. `hypJ_of`, `hypE_of` (BesO): the same for all cells of a group, with one check `wdsOK NM Ns p A w`.
Axioms: propext, Classical.choice, Quot.sound.

## One partner (`FarOne`)
`far_of_pairs`: `FarBounds 452854 473170 493487 50463 E J` from the fields `pair`, `two` alone; the four scans run in full, 2 min. Compile with `--load-dynlib=/tmp/libbes.so` (`bes/lc.sh` does). After a change of part B's modules recompile FarOne and BesO: the axiom lists are stored in the oleans.

## Bulk run (`bes/bulk.py`, help in its head)
`init RUN --allow data/allow.json --series DIR` (needs the workspace), `run RUN -j N` (needs only `lean` and RUN; works on beelink after `rsync`), `join RUN` (workspace). Sources, oleans and logs are in RUN.
- Groups of about 20 neighboring cells, data `BkDat_G`; `BkDiag_G` samples the values (48 radii per unit length below 120, 24 per piece beyond) and gives the steps, the end of the joint scan and the tail; the plan is in `plan.json`; reserve: a quarter of the loss and .06 sqrt(60/r).
- `BkB_G_k`: parts of about 4 min, one theorem each. If a part is refused, its refused blocks get half the step (up to 9 rounds); finished parts are skipped on a restart.
- The farther partner in the separate scans: table `T` of bounds of S' beyond R (`BkSb`, scans `BkB_Sb_*`, theorem `sbT`). It does not depend on part C: `init --sb OLDRUN` takes it from a finished run (saves 20 min).
- `BkF_G.fld : HypJ G.NM G.Ns G.p G.A G.cl -> FldJ (cells)`, `BkJoin.bounds : (all HypE, HypJ) -> FarBounds 452854 473170 493487 50463 cE cJ`; `cE`, `cJ` are written with the formulas of `mkfar.py`, so `farE`, `farJ` should agree by `rfl` (not tested against a FarData module).
- Series files: `pair-K-z.txt` (2^-24) or waves `wd-K-z.txt` (first line P0, then `a b m C D`, 2^-30).
Test on the provisional series (31 December; nodes between the files interpolated linearly, only the scans are meaningful): the 21 J cells in [.42, .43], [1.46, 1.47], [2, 2.01] and the 15 E cells in [2, 2.01]; no part refused, 44 min with 4 threads, then the join in 20 s. Axioms of `bounds`: the three and 135 native_decide equations. Repair and restart tested with a block made too coarse on purpose; three blocks were also run on beelink.
|group|cells|distances|ms per distance|min on one thread|joint to|tail|
|---|---|---|---|---|---|---|
|one partner (`Sb`)||1,872,128|.44|14||13000|
|E [2, 2.01]|15|99,008|9.7|16||2220|
|J [.42, .43]|2|114,784|8.8|17|77|2420|
|J [1.46, 1.47]|4|124,704|8.2|17|60|2860|
|J [2, 2.01]|15|271,744|14.5|66|106|6420|
Measuring the plan took 6 min (one partner) and 2 to 6 min for each group.
**Estimate for the whole of allow.json** (1 group of E, 8 of J, about 8 + .43 ms per node and distance): about 7 thread hours, plans included. This replaces the 3 to 4 hours below.
Pitfall: S' sampled with step 2^-6 near r = 59.5 is .04 below its maximum; the table needs step 2^-9 there.

## Pair run (`bes/pbulk.py`, help in its head; `BesQp`, `BesQ`, `BesR`)
The inequalities of part C for every z cell of `allow.json`, then `HypE`, `HypJ`, `FarBounds` and module `FarB`.
- `BesQp` (program, imports PrZp, PrWp, BesC): data of a node, loop over slices, rows and base cells in parallel tasks, probe and reports. `BesQ` (+ PrM): a run with 0 failures gives `rootOK` for all roots (`tasks_sound`, `TaskOK.app`, `roots_of`). `BesR` (+ PrZ, OneSumR0, BesO): `nodeJ`, `nodeE`, the theorem of a z cell; `hypJ`, `hypE` for a group.
- **Waves**: 380,000 entries per node, exactly symmetric (`C/symwd.py`). The module of a node holds one frequency per orbit of 12 as a string (about .5 MB) and expands it at run time; symmetry and shell sums are checked there once. 4 to 9 s per node, shared by all parts.
- **Parts**: a cell is cut into 4 parts of 11 slices, in base cells 44 x 256 x 256. About 10 s fixed per module.
- `bes/pso.sh` builds `~/.cache/rotlatD/libpair.so` from all modules of the program. **An old library would vouch for new definitions under native_decide**: `init` rebuilds it and throws away compiled parts if the program changed. Do not copy a library by hand.
- Order: `pbulk.py init RUN --allow data/allow.json --series DIR`; `probe RUN` (cost and failing base cells on every 8th row, 1/8 of the cost; not a proof); `run RUN -j N` (resumes; failures in `failed.txt`); `fails RUN` (position, box and gap of the failed base cells); `bulk.py` init, run and join with the same allow.json and series; `mkfar.py CERT ALLOW BULKRUN FarData`; `pbulk.py join RUN BULKRUN`.
- On beelink: `rsync -a RUN/ beelink:jobs/NAME/`, there `python3 pbulk.py run . -j N`; needs the Mathlib oleans, not the repo. Then bring back `lib/` and `log/` (`rsync -a`, keep the times).
- Lean ignores `LEAN_NUM_THREADS`; always give `-j`.
- After a new fit run `init` again: only changed node modules are rewritten, and `run` recompiles the parts that use them.
- `cE = farE` and `cJ = farJ` by `rfl` for the final allow.json (66 E, 104 J cells).
- Scans with little room (`bulk.py`): a reserve of .04 above the sup works, .05 costs about the same as more. Where a separate scan has no room the joint one is extended; `run --replan G` makes the plan of a group anew.

Tested (1 January 2027):
- J [.480, .485] with a symmetrized test fit (P0 raised by 1.5), E empty: pair run 16.1 min with 4 threads (beelink 12.2 min), scans 3.6 min (bounds of one partner taken from an older run), join to `FarB.bounds : FarBounds farC.*` without `sorry`; axioms: the three and 98 native_decide equations. Made with the program of 96af8df; 9f2b7c8 (heuristic only) was probed on this cell, not run in full.
- Probes of 18 exported E cells (files of 02:25, since withdrawn): .40 to .63 thread hours per cell; 16 without failures on 1/8 of the rows. In [1.529375, 1.53] and [1.53, 1.5325] base cell (25, 117, 159) fails, and the majorant is violated there by .054 (brute force). A narrow peak; random points had missed it. So probe every final file set.
- No E cell has been run in full. E near 1.4625 fails with the old test fit because that fit is violated next to lattice points.
- A cap that is too small looks like a failure: the hardest base cells of the J cell need 45,000 boxes (default now 200,000).
- Scans with a reserve of .05 near z = 2.0 and 2.01: all parts proved, joint scan to 105 and 152.
- **Estimate for the whole pair run**: 66 E cells at about .5 and 104 J cells at about 1 thread hour, together about 140 thread hours; J rests on one cell, and cells near z = 2 are not measured. The scans add about 7.

## Bulk pair run (started 1 January 2027, 04:02)
- Program **frozen**: modules as of commit 9f2b7c8 (parts C and P), BesQp/BesQ/BesR as of 3b568ce. `libpair.so` built from scratch, SHA-256 `a6671208f2f1775073eeabe7f9cfdf688f9482bb658df452e9ab04eec8388a35`; SHA-256 of oleans and library together (`pairs/lib.id`) `b52c7350d2eaca85400fc751924149d85ae8d3cfb5cecc861cacae14cb50d82f`. Nobody changes Lean modules below BesQ/BesR: `init` and `join` refuse if the workspace differs from the copy in `pairs/lib`.
- Directories (not in git): `rotlat/pairs`, `rotlat/scans`; wave files used in `rotlat/pairs/series`, checksums in `data/series.sha256`; state in `data/pairs-status.md` (`bes/table.py`).
- Names of cells, nodes and groups come from the position in `data/allow.json`, so `init --only K:lo:hi` adds a stretch. Parts: 2 of 22 slices per cell.
- A stretch: final files from part P, `pbulk.py init`, `bes/check.sh` (probe and hard roots), a line `pair K:lo:hi` in `pairs/queue-bosgame.txt` (`bes/queue.sh`), `bulk.py init` and a line `scan` when a whole group is there. The bounds of one partner are from the finished test run.
- **Second program** (`init --prog 2`, for cells with z near 2): heuristic `spY` of `PrYp` (part C) instead of `spZ`; library `pairs/libpair2.so`, SHA-256 `f4e91ff63a46c168bb3faf950a11230e0fec2253eeeef5f96cf7d1b70c01c0cb`. `BesSp` is the program with the heuristic as an argument, `BesS` its soundness for every heuristic (`nodeSJ`, `nodeSE`), so a further heuristic needs only its definition and a line in `PROGS`. The first program and what was proved with it stay. Cells whose closure contains z = 2 wait for part C.
- **Third program** (`PROG=3`, for the cells that touch z = 2: E36, E37, J83, J84; they are in the file `pairs/hold` and no command runs them): `BesTp` has the whole checker as an argument, `BesT` proves the z cell for every checker with the statement of `chkV_sound` (`ChkSound`, `nodeCJ`, `nodeCE`). Part C supplies `chkY3`, `boxY3`, `spY3` and `chkY3_sound` (modules `PrYq`, `PrYr`; names in `PROGS` of pbulk.py). Driver tested with the frozen checker in its place.
- Gate since 08:50: away from z = 2 the hard roots of the two tightest cells release a stretch (`pbulk.py release`); within .005 of z = 2 every cell needs its own hard roots. The table `data/pairs-status.md` is rewritten after every cell on bosgame and includes beelink.
- A part counts only with `lib/PkB_*.id` (checksum of its source, its two nodes and its program), whatever the file times say; `run` leaves out cells that did not pass probe and hard roots with exactly these files.
- `bes/add.sh K:lo:hi bosgame|beelink` does all steps of a stretch. On beelink memory is the limit (each pair process holds 7 GB).
- On beelink a copy of `pairs`; only `lib/PkB_*` and `log/PkB_*` come back, never the nodes (a newer node would make its parts stale).

## Open
- The hypotheses `HypE`, `HypJ` (part C, with the final series); then the bulk run.

### Cells around z = 2 (11:45)
- J3 and E6 are final and taken in completely (all 28 J cells, 24 E cells; program 2). `pairs/hold`: E34-E37, J76-J103 wait for program 3 of part C.
- Hard roots (seed 1, cap 200,000): J85, J86, J87 (2.0005 to 2.002) refuse (0,0,0), (0,0,255), (1,2,0), (1,3,0), near x = 0 and w = 0, with 80 to 1400 boxes, gap -.06 to -2.2: not the cap. The other refusals there, r near 2 in (x-w)-polar, are at the cap only.
- 12:05, decision of the coordinator: all of J3 (J76-J103) goes to program 3. Tested with program 2: J76-J80, J85-J91, all with refusals; the lists are in `pairs/failroots.txt` (`bes/failroots.py`). Sampling by aa7e: real margin 2.5 at (0,0,0) of J85, so checker loss.
- With a cap of 4,000,000: E33 (0,254,177) passes (1.83 M boxes), E34 (0,253,143) passes (2.32 M); E34 (0,254,177) and (0,2,17) are still undecided. `pairs/caps` (lines NAME CAP) gives single cells a larger cap for the hard roots.

### First refused proof parts: J17, J18 (12:55)
- One base cell each, (22,102,130), in part 2; brute force by aa7e at the J18 point: real margin 2.38, so checker loss.
- Measured at x (1.02343, .40039), psi .0861 pi, z .41103: corner term c = cornerP PX PY is -4.07 on both sides and -.27 in the layer where a disc of x and a disc of w begin to touch (corner a changes from 0). Gap -.25 there, +3.5 at a distance of 7e-5. tol from 0 to .5 does not change it. In boxes 4 times smaller the jump is gone (part C): the root needs recursion depth 35, and the limit was 34. With depth 44 it passes in both cells (program 1).
- Since then `pairs/depth.json` gives depth 44 to every cell without a proof (since 15:45 depth 64, written by `bes/depth.py`: J21, root (27,24,49), was refused with 44 and passes with 54); cells not named there have 34 (the depth is a free parameter of the cell theorem, one value for all parts of a cell). J85 and J91 are refused with 44 as well.

### Program 3 (13:10)
- `PrYq` and `PrYr` of part C (commit e16da9a) are in; libpair3.so SHA-256 `ad3045806b3f3afa053a015570db3a43b8574c4931ef31e8d109000a9f4d1924`, used for E34-E37. J3 waits for the raised corners (J3h, aa7e).
- Second queue on bosgame (`pairs/queue-bosgame2.txt`, threads in `pairs/threads2`), so that the last expensive rows of one cell leave no threads idle.
- `pairs/depth.json` may hold [depth, rows per task]: unproved cells within .005 of z = 2 have one row per task. In E33 (8 rows per task) the last two tasks ran for more than 20 minutes alone, probably rows 0-7 and 248-255 of slice 0, where its expensive hard roots lie.
- A part now counts only if its source did not change while Lean ran.

### Cells in use other than those of allow.json (14:20)
- `data/allow.json` (farC) stays. `bes/zcells.py merge:J:1.99998:2.0005 move:E:2:2+2**-18` writes `data/zcells.json`, the cells in use; the value of each is the smallest one of the allow cells it meets. Then `pbulk.py init ... --cells data/zcells.json` and the same for `bulk.py`. Unchanged cells, nodes and scan groups keep their names and proofs; new ones are named by z (unit 2^-28), e.g. `Jz536865543_139587`. After a change `init` without `--cells` is refused.
- `BesU.lean`: `FarBounds.cover`, from the cells in use to those of the certificate; the join checks the covering with `decide +kernel` (no further axiom). No other Lean statement needs one cell per allow cell: groups, `hypJ`, `hypE` and the scans take any list of cells with common nodes.
- Tested: covering of the real lists (also merged and shifted; a missing piece and a too large value are refused), `init` of both drivers on copies, and the last step end to end: the proved test cell J [.48, .485] gives `bounds` for a farC with the two cells [.48, .4825], [.4825, .485].

### Fourth program and the order from 15:35 on
- Entry '4' in `PROGS` (modules `PrYs`, `PrYt` with `chkY4`, `boxY4`, `spY4`, `chkY4_sound`: expected names, part C decides). `init --only ... --prog 4` changes only cells that are not proved yet.
- Until it comes these J3 cells are held (more than 5 h each in part C's table): J78-J89, J91, J92, J94-J96, J98, J100. J2 goes from its upper end down, the expensive cells around 1.47 last.

### Program 4 (17:25)
- Part C, commit 36e633e: `PrYs` (spY4), `PrYt`; libpair4.so SHA-256 `c67c27fb5d26986c30ca206af69d75842204b783a46ee9c9dd97e025cbc8b71f`, depth 64. Used for J77, J81, J82, J87-J89, J91, J92, J94-J103 (series J3h; node 1.99998 from out-M/MJ-1.99998-2.0005). J76, J90, J93 run or ran with program 3; J1 and J2 stay with program 1 (spY4 does not help there).
- Waiting for aa7e's out-J3final (ridge at 1.9995, 1.9998, 2.0005, 2.001): J78, J79, J80, the merged J cell [1.99998, 2.0005], J85, J86. E34-E37 wait for the coordinator.
- `PrYq.lean` in the workspace was written again at 15:23 with the same content; a fresh compile is equal byte by byte to the frozen olean.

### Parts of the long cells (17:45)
- J81 and J82 have 7 parts, first slices 0, 1, 2, 4, 8, 16, 30 (third entry in `pairs/depth.json`, function `cuts`). The queue line `pair K:lo:hi@0,1,2` proves only those parts, so two machines can share a cell.
- `data/hours.json`: expected thread hours per cell (part C's measurements for J3, neighboring cells for the rest); `data/pairs-status.md` shows what is still to do from it.

### Final layout at z = 2 (18:20)
- Cells in use: `zcells.py merge:J:1.99998:2.0005 merge:E:1.99998:2.0005` (168 cells: 65 E, 103 J). Every `init` needs `--cells data/zcells.json` now.
- J3: all nodes as in out-J3final (aa7e), same checksums as in its SHA256SUMS. J79, J80, J85, J86 with program 4, the merged cell with program 3 (program 4 explodes there on root (26,253,115)). Released by part C: J78, J79, merged cell. J80, J85, J86 and E32-E35 (out-Efinal) are still to be released.
- The scan groups of E changed with the merge: E6 = [1.999, 2.013] (23 cells, waits for out-Efinal), E7 = [2.014, 2.025].
- `bes/depth.py` counts only Lean processes as running, not command lines that name a part.

## Older estimate for allow.json (measured with the real provisional series, one thread, load of the machine 17 to 22)
Largest steps that passed, and time per distance:
|scan|steps|time per distance|
|---|---|---|
|t1, t2, t3|2^-8 at 56, 2^-7 at 70, 2^-6 at 100 to 300, 2^-5 at 600|.35 ms|
|B|2^-7 at 56, 2^-6 at 70, 2^-5 at 100, 2^-4 at 300|.42 ms|
|E, 23 nodes, (16, 48)|2^-7 at 56 to 80, 2^-6 at 100 to 300, 2^-5 from 600, tail 2200|9.4 ms|
|J, 20 nodes, separate|z = 2: 2^-8 at 86, 2^-7 at 95 to 150, 2^-6 at 200 to 500, 2^-5 from 1000, tail 6100; z = .42: 2^-7 at 56, 2^-6 at 120, 2^-5 at 1000, tail 2300|12.2 ms (about 4.4 + .4 per node)|
|J, 19 cells, joint|2^-7 to 2^-8 on [56, 86] at z = 2|18 to 20 ms|
The steps were tested at selected radii. For the cell [.42, .43] all of [60, 2300] was then tested in pieces: with 2^-7 on [60, 200] 3 of 140 pieces fail: r = 76, 78 pass with 2^-8; at r = 64 separate maxima do not suffice at all (S' + pair reaches 5.513, 5.500 is allowed), so the joint scan is needed up to 65, with 2^-6 on [200, 1000] and 2^-5 on [1000, 2300] none. The loss of a block is that of its FIRST distance: long blocks fail where short ones pass (a list of four long blocks on [66, 2300] failed, which of them was not examined; cut into 464 blocks of length 1 to 10 all pass), so blocks of length 1 to 10. A plan for the bulk run must be tested per cell in the same way (`bes/sample/Diag.lean`).
Sum: one partner about 2 min; E about 15 min, 20 with (24, 60); J near z = 2 (15 cells below 11.6) about 45 min; the other 128 J cells about 1.7 h. Together **about 3 thread hours**, 4 with the losses to joint scans and finer steps seen in `FullJ`, less than 1 GB per process. Splits into blocks at will.

## Series of parts B and C against `data/allow.json` (`bes/scanreal.py`, r in [56, 260], step .01, refined at the peaks; sampled, not a proof)
The pair files are still those of 18:43 / 18:53 (E with (16, 48); eps = .3, at .42 and .43 .4, contained). NOT contained: interpolation in z, loss of the scan.
"separate from": from this r on S'(r) + pair + sup S' beyond r suffices with .1 to spare. "tail": from here on the sum of the amplitudes suffices.
|cell at z|sup, at r, phi|allowed|margin|separate from r|tail from r|
|---|---|---|---|---|---|
|E 2.00|6.335, 59.162, 1.252|6.546|.211|(one partner only)|1981|
|E 2.01|6.421, 59.162, 1.255|6.643|.223|(one partner only)|1776|
|J .42|11.537, 67.40, 3.142|12.118|.581|65|2113|
|J .43|11.604, 67.39, 3.142|12.203|.599|65|2092|
|J 1.46|12.013, 76.48, 1.562|12.772|.760|56|1968|
|J 1.47|12.027, 73.02, 1.561|12.610|.584|56|2369|
|J 2.00|10.628, 67.31, 1.811|10.902|.274|90|5723|
|J 2.01|10.728, 67.31, 1.810|12.662|1.935|56|1519|
So the joint scan (r, phi, z) is needed only for the cells near z = 2 up to r about 90, and near .42 up to about 65.
(With the old, wrong limits E at 2.00 was .053 over the allowed value; superseded.)

## Older: first estimate with the test series and the old windows (superseded)
J cells: z in (.25,.57), (1.43,1.56), (1.99,2.03), total width .49. E cells: (1.45,1.48), (1.99,2.01), total width .05.
At spacing .005: about 98 J cells and 10 E cells. The windows are data, no theorem depends on them.
`FarBounds.pair` is joint: s3 r + v3 r z th.

## Measured (floating point, test majorants S' |q| <= 40, 1159 shells; pairs |q| <= 24, |m| <= 60, 452 shells)
- S': sup 6.733 at r = 59.164; S'+nb: 7.416 at 59.164; nb: .745 at 64.156 (step .002, r to 800).
  Phase-free |S''| <= 16825 at r = 56 (falls like r^(-1/2)), true about 2300. Error of linear interpolation: 16825 h^2/8 (.0084 at h = .002).
- J, phi in the half with r' >= r, step .01 in r (not a proof, sampled):
|z|limit|allowed (+3.0)|sup, at r|2 sup S + sup P is below the allowed value from r|R1 with sum over the modes|
|---|---|---|---|---|---|
|.4|8.81|11.81|10.89, 67.4|85|1900|
|1.464|9.22|12.22|11.69, 76.5|98|2950|
|2.0|7.75|10.75|10.37, 67.3|197|5760|
|3.8 (no longer a window)|9.34|12.34|11.93, 66.2|113|3830|
- None of these margins contains the cell losses of part C.
- E: not scanned with this prototype yet.

## Program (Lean, `BesC.lean`, imports nothing; compiled with `bes/besc.sh`, tests `bes/BT*.lean`)
Integer code, native. One pass over r serves all nodes of z at once (coefficients packed over the nodes, 72 bits), values at the angles pi a/512 packed (96 bits).
Measured on bosgame under load, one thread, |q| <= 24, |m| <= 60, 452 shells:
- value of a one-partner series: .42 ms (1159 shells). A pass over [56, 800] with step 2^-9: 380,000 nodes, about 3 min per series.
- pairs: at a distance r about 7 ms (Bessel values) + .3 to .5 ms per node of z; 100 nodes: about 70 ms.
- joint scan, real cell z in [2, 2.005], test majorants, r step 2^-10: accepted with J = 10.45 on [67,68] (at 10.40 it fails at 2 of 1024 distances); sampled supremum 10.372. Step 2^-9: accepted with 10.55 on [58,59] and [66,68]. Step 2^-8: 10.8 on [56,57].
  So the whole loss of the scan is about .03 to .08 (step 2^-10), .1 to .2 (2^-9).
Estimate (98 J cells, 10 E cells; joint for r < 200, separate maxima up to R1 = 1900 / 2950 / 5760 for the three windows, step 2^-6 there): about 1.5 h joint + 2.5 h separate, say **5 thread hours** in all, less than 1 GB each.

**Scans: the joint scan takes over where the separate maxima have no room.** The plan samples the separate scan at only 24 places per piece, so it can miss a narrow spike: group J1 (z in .425 to .528) was refused at r = 142.25 at the smallest step, although its joint scan had ended at 132. `do_part` in `bes/bulk.py` now repairs this itself: if a block of the first separate part is refused at the smallest step, the joint scan goes on to the next whole distance at least 8 beyond it (a new joint part after the others; the separate blocks below it are dropped; R2 in the plan moves). For J1 the 20 joint blocks on [132, 152] were tested and all pass at step 2^-8. The next `scan` line takes this up.

**Room in the joint scans (Jan 1, 19:30).** BkB_J4_J0 was refused only for its step: block r in [65, 67] at 2^-8 (loss .098). With half the step the part is proved, r = 67.31 included. `bes/room` measures the room left (allowance minus value, no step loss; J: 128 radii per unit on [56, 152], refined near places with little room; E: E6 on [56, 120], E7 on [56, 88]). Least room found, by sampling, not proved: J0 .0256 (r 76.48, z .385), J1 .0374 (67.39), J2 .0229 (73.07, z 1.4725), J3 .0328 (59.17), J4 .0299 (67.31, z 1.99998), J5 .0396 (67.31), E6 .0373 (59.16), E7 .0374 (59.16). On [88, 152] no J cell is below .06. The loss is .025, .006, .0015 at steps 2^-9, 2^-10, 2^-11 near r = 67, so the step is enough everywhere and no P0 has to be lowered.
J4 had the same gap at r = 159 (joint scan to 152); the joint blocks on [152, 176] pass at 2^-8 for J4, J5, J0. The second scan pass extends by itself.

**J103 merged with J102 (Jan 1, 19:54).** J103 = [2.014, 2.0140003] was a sliver 3e-7 wide; stopped after 1 h 45 min with 6 threads. In its place `Jz540360573_268515` = [2.013, 2.0140003], program 4, nodes 2.013 and 2.0140003 of out-J3final, allowance 14.0265 (the smaller one). `zcells.py merge:J:1.99998:2.0005 merge:E:1.99998:2.0005 merge:J:2.013:2.0140003`: 65 cells of E, 102 of J, 167 in all. Scan group J5 has 13 cells now and a new plan; its parts are run again.

`bes/over.py` is the alarm for long parts: it lists every running Lean job above 3 times its estimate (`pairs/over-ok.txt`: NAME FACTOR for parts that were looked at). `bes/watch.sh` calls it every 5 minutes.

**Third queue on bosgame (Jan 1, 20:14).** `rotlat-pairs-bosgame-3`, 6 threads (`threads3`), file `pairs/queue-bosgame3.txt`: merged J cell parts 0,1,2,4; J81 parts 0,1,2,4; J80 parts 0,1; beelink has the other parts. The first two queues are fixed at 4 threads, 14 in all. `bes/third.sh` pauses the Lean process of this queue while the 5-minute load is above 32 or less than 20 GB are available (8 threads are left then). J79 went from beelink to the second bosgame queue. beelink: 12 of 16 threads are ours, load 15, no room for more.

**The merged cell [2.013, 2.0140003] needs a lower P0 at its right end (Jan 1, 21:30).** The file of node 2.0140003 in out-J3final was made for the allowance 14.276 of the sliver (P0 1.1543); the merged cell has 14.0265, and the joint scan of J5 was refused at most r. The pair part was proved with that file (2.4 thread h), so the pairs alone did not show it: before a merge, compare P0 of the end nodes with the smaller allowance. Now the node 2.0140003 has the wave file of node 2.014 (P0 .9077, 3e-7 away): `~/.cache/rotlatD/wd-J-2.0140003.txt`, copied to pairs/series. Room .041 at r = 67.31 (sampled, r 56 to 82). Hard roots and pair parts are run again.

J1: a second tight place at r = 182, near the end of the first separate part; the joint scan goes on to 183 there (`do_part`: if no block starts 8 further on, just beyond the refused one).

**Single rows with another program (Jan 1, 22:40).** PkB_Ez536865543_139587_22 (program 4) was refused in one root, (41,163,212): gap -6.5 in a box of width 0 near x = (1.6582, .6382), psi/pi .1600, z = 2.0000, the same at depth 100 and with program 3; program 2 proves the root with 567 boxes. So it is a weakness of programs 3 and 4. The merged J cell passes this root and its ten neighbors with program 3.
`BesV.lean`: `ckAny` accepts what some sound checker accepts; `TaskC.any`, `TaskS.any`, `nodeAJ`, `nodeAE` put parts of any programs and depths into one cell. `pairs/rows.json` {cell: [[slice, row, program, depth]]}: the row is a part of its own (number 1000 (slice + 1) + row) and is left out of the part of its slice; the other parts stay. After a change of rows.json write the sources of the cell again (`put` with `part`, as in `depth.py`) and `bl.sh push`.

**Refusals of programs 2 to 5 in the merged cells (Jan 2, 00:10).** List for part C: `C/refused-d.txt`. In 112 sampled rows of the merged J cell program 3 refuses 1 root, program 2 refuses 2; (34,13,248) is refused by 1, 2, 3 and also by 5 (gap -.0207; margin P - H there .72, computed with C/ptmin.py). J80, J81, J86 with program 4: none in the same sample (cap 6000; 14 to 17 roots each over the cap). On hold until this root passes: J79 to J82, J85, rest of the merged J cell (its parts 0 to 3 proved, 4 to 7 running).
Programs 5 and 6 = `chkY5` (heuristic spY3), `chkY5x` (spY4) of `PrYu`/`PrYv`, library SHA-256 e880cc82...; `pairs/progs.json` {cell: {first slice: program}} gives single parts another program.
The theorem of a cell with program 3 or later needed `sndt` (the soundness theorems of part C have the argument CosOK): fixed, J76 compiled. The merged E cell has its theorem (`PkC_Ez536865543_139587`: parts of program 4, row 163 of slice 41 with program 2; standard axioms and native_decide).
Cost by slice of the merged J cell (8 rows each, rough): slices 1 to 4 2 to 3.5 h, 6 to 12 about 1 h, 16 and 22 .3 h, 30 and 40 about 5 h (single roots up to 262,000 boxes). Slice 0 took 11.8 h, so the split of the estimate in `over.py` is too low for the later parts.

**Program 5, second version (Jan 2, 00:45).** Library SHA-256 112ef54d...; second box test with planner tolerance .002, from the root on (slice 0: from depth 10). Real checker: rows (34,13), (43,122), (16,73) of the merged J cell and row (41,163) of the merged E cell without refusal; the 112 sampled rows of the merged J cell: none refused, 6.6e5 boxes against 9.7e5 with program 3. With the same heuristic it accepts all that programs 3 and 4 accept. `bes/progs.py` gives the parts not started program 5 (merged J cell) or 6 (J79 to J82, J85, J86, J89, J92, J94) in `pairs/progs.json`. Never change the program of a part whose cell has a running `pbulk.py run`: that process read the assignment at its start.

**Program 7 (Jan 2, 01:45).** `chkY5z` of `BesX` (proof `BesY`): `chkY5`; on refusal the box is cut at z = 2 (nodes and z0, z1 stay those of the cell); on refusal it is halved in x1, x2, psi in turn, up to 15 times, each half choosing again. Real checker on the merged J cell, rows (16,70), (16,71), (15,65), (15,68), (15,70), (15,73), (34,13), (43,122): 0 refused. Sample of 96 of the 3072 rows in slices 8, 11, ..., 41: 0 refused, 13 roots over the cap of 6000 boxes. The open parts of the merged J cell now start at slices 8, 11, 14, 17, 21, 26, 30, 33, 36, 39, 42, all with program 7. J80 and J85 released with program 6 (part C: 2000 double-tangency roots each, 0 refused). J81 waits for part C's test.

**Programs 8 and 9 (Jan 2, 03:00).** `chkY6z`, `chkY6xz` of `BesX6` (proof `BesY6`): program 6 of part C (`PrYw`, `PrYx`: polar boxes of x - w split in z while 4 h3 > h0) with the cut and the halvings of `BesX`; 8 has the heuristic of 3, 9 that of 4. Ten hard rows of the merged J cell, (30,105) and (40,137) among them: 0 refused, 113 s with 2 threads. On 12 ordinary rows each of slices 9 to 20 and 31 to 40 the time differs from 7 (merged cell) and 6 (J85) by -10 to +13 %. Used for every part near z = 2 not yet started: 8 for the merged J cell, 9 for J79, J80, J81, J85. J82, J86, J87 and J89 were running and keep their programs. Nothing is on hold.

**Rehearsal of the end (Jan 2, 07:30).** `bulk.py join scans`: BkJoin compiled, axioms propext, Classical.choice, Quot.sound and 340 native_decide equations. `pbulk.py join pairs scans --partial` makes the theorems of the proved cells (PkC) and the hypotheses of the complete groups (PkH). `bes/rebuild.sh` builds every library again from the sources in a new folder: all ten SHA-256 agree with the libraries used. (Libraries 2, 5, 6, 7 and libbes had been linked over an existing file; the linker then adds the output folder to the run path. The script does the same.) The table of programs and cells comes with the last cell.

**Slice 0 near z = 2 (Jan 2, 08:20).** PkB_J82_0 passed 3 times its estimate. Cause: the same 20 roots of slice 0 need 29,000 boxes in J79, 44,000 in the merged J cell, 62,000 in J81, and 211,000 in J82, (0,5,250) alone 123,325; all pass. Programs 3, 8 and 9 differ by about 10 % there. Expected from this sample: about 50 thread hours for J82_0 and 15 for J81_0. Partial join: 13 of 14 groups have their hypothesis (E0 to E7, J0 to J3, J5); J4 waits for the open cells.

**All 167 pair cells proved, join complete (Jan 2, 11:53).** `SigmaFifteen.FarR.Data.bounds : FarBounds farC.t1 farC.t2 farC.t3 farC.B farC.E farC.J` is compiled in `pairs/lib/FarB.olean` (FarData: 66 cells of E, 104 of J, equal to data/allow.json rounded as in mkfar.py). Axioms: propext, Classical.choice, Quot.sound and 1262 native_decide equations; no sorryAx, no bv_decide. 491.6 thread hours for the pairs. Libraries used, all built again from the sources with the same SHA-256 (`bes/rebuild.sh`, 11:55); programs 5 and 7 were prepared and tested, no part uses them. Table by `bes/libs.py`:

|program|module|SHA-256 of the library|parts|cells (first slices, where only some parts of the cell use it)|
|--|--|--|--|--|
|1|BesQ|`a6671208f2f1775073eeabe7f9cfdf688f9482bb658df452e9ab04eec8388a35`|206|E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17, E18, E19, E20, E21, E22, E23, E24, E25, E26, J0, J1, J2, J3, J4, J5, J6, J7, J8, J9, J10, J11, J12, J13, J14, J15, J16, J17, J18, J19, J20, J21, J22, J23, J24, J25, J26, J27, J28, J29, J30, J31, J32, J33, J34, J35, J36, J37, J38, J39, J40, J41, J42, J43, J44, J45, J46, J47, J48, J49, J50, J51, J52, J53, J54, J55, J56, J57, J58, J59, J60, J61, J62, J63, J64, J65, J66, J67, J68, J69, J70, J71, J72, J73, J74, J75|
|2|PrYp|`f4e91ff63a46c168bb3faf950a11230e0fec2253eeeef5f96cf7d1b70c01c0cb`|67|E27, E28, E29, E30, E31, Ez536865543_139587 (row 41.163), E38, E39, E40, E41, E42, E43, E44, E45, E46, E47, E48, E49, E50, E51, E52, E53, E54, E55, E56, E57, E58, E59, E60, E61, E62, E63, E64, E65|
|3|PrYq|`ad3045806b3f3afa053a015570db3a43b8574c4931ef31e8d109000a9f4d1924`|10|J76, Jz536865543_139587 (0, 1, 2, 4), J90, J93|
|4|PrYs|`c67c27fb5d26986c30ca206af69d75842204b783a46ee9c9dd97e025cbc8b71f`|36|E32, E33, E34, E35, Ez536865543_139587 (0, 22), J77, J78, J87, J88, J91, J95, J96, J97, J98, J99, J100, J101, Jz540360573_268515|
|6|PrYu|`112ef54dfcf3ccfe97155406a69ca0549cc91e62ba779a1d6c4b5832e0a2fa07`|18|J82, J86, J89, J92, J94|
|8|BesX6|`6fc3bf7ade2d54ff13a5fb8f59f9210fb63d3dd3d020db6e7b37db0a56ea8ebd`|11|Jz536865543_139587 (8, 11, 14, 17, 21, 26, 30, 33, 36, 39, 42)|
|9|BesX6|`6fc3bf7ade2d54ff13a5fb8f59f9210fb63d3dd3d020db6e7b37db0a56ea8ebd`|22|J79, J80, J81, J85|
|scans|BesC, BesW|`017d3ffdc8a68797b33b70a72e2750b7ca15fc52833dd5544cc9dafcfef08d5d`||all|

parts not proved yet: 0
