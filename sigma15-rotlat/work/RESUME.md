# sigma_rotlat >= 15: DONE (2 January 2027)

**Proved in Lean**: `exists_copy_of_densestPacking_of_card_le_fifteen` (module `RotFifteen`, compiled 2 January 2027, 11:54, again at 12:23 with a corrected docstring, no hypothesis left):
```lean
theorem exists_copy_of_densestPacking_of_card_le_fifteen (X : Finset BundoNakai.Plane) (hX : X.card ≤ 15) :
    ∃ f : BundoNakai.Plane ≃ᵢ BundoNakai.Plane, (X : Set BundoNakai.Plane) ⊆ f '' BundoNakai.densestPacking
```
Axioms: propext, Classical.choice, Quot.sound, 2,975 equations of `native_decide`. Audit: `audit/README.md` (kernel replay of 1,209 modules, libraries rebuilt, sample computed again). Nothing published. Nothing is running.

## Structure
- `copy_if` (module CopyIf): the theorem from `FarBounds farC...`, by the near triangles (`Tri0-7`) and far triangles (`FarT`) of certificate `data/z1.pt` with allowances `data/allow.json`.
- `FarB.bounds`: that `FarBounds`. One partner (`OneFin.s3_le`, `nb_le`), pairs: 167 z cells (`PkB_*`, 491.6 thread hours), scans of the Bessel series (`BkB_*`), joined by `pbulk.py join`.
- Theory and checkers `Solutions/Sigma15R` = `lean/` (153 files). Programs 1 to 9 of the pair checker and their SHA-256: end of `NOTES-D.md`.

## Building it again
1. `lake build` of `Solutions/Sigma15R` in the workspace (sources: `lean/`); libraries: `bes/rebuild.sh`.
2. Compiled files still on bosgame: `rotlat/run` (10 GB, everything below the theorem), `rotlat/pairs`, `rotlat/scans` (none in git; wave files in `~/.cache/rotlatM/out`, `out-J3final`, `out-Efinal`). The 954 generated modules below FarB with all wave data are in git: `final/farb-src.tar.xz`; SHA-256 of all compiled files: `final/olean.sha256`.
3. `pbulk.py join pairs scans`, `./finish.sh` (copies FarB into rotlat/run, compiles RotFifteen), `audit/replay.sh RotFifteen 2`, `audit/recheck.sh LIBDIR`.

## Possible next steps (not asked for)
- A public guide, or an upload of the statement: only if dbenbenn wants it.
- Disk: rotlat/run, pairs, scans and ~/.cache/rotlat* hold about 21 GB.

# History (newest state above)

Lean sources: `~/claude/prove2me_workspace/Solutions/Sigma15R/`, copied to `lean/`. Plan and reasons: `PLAN.md`.

## Proved in Lean (axioms propext, Classical.choice, Quot.sound)
- `Avg.averaged_far`: the averaged inequality in which a partner beyond R0 counts in the bands l < L0 only.
- `Copy.copy_of_facts`: from `FactsR` every set of at most n points lies in f '' densestPacking. `FactsR.tri` is the only numerical hypothesis: `Phi < 0` for ALL triangles, with S, T the averages themselves (`Sf`, `Tf`; 12 bands up to R0 = 56, 3 bands beyond).

## Measured (floating point, not proved)
- Retrained certificates, `data/`: m1, m2 (J allowance 1.9, 2.1), **n3** (J allowance 3.0 in the windows of z, S' allowance .3, T' allowance .6): near -.32 (3.6 million of 11.5 million triangles), two far -.23, three far -.20, one far -.46. n4 (3.8): -.14, -.07, -.04, -.71.
- Windows of z (third side of a two-far triangle) that need pair terms: (.2,.7), (1.42,1.6), (1.98,2.06), (3.25,3.45), (3.65,3.9).
- `jscan.py`: sup of J - limit over r in [56,200], all angles: 1.18 (.4), 1.55 (1.0), 1.30 (1.464), 1.38 (2.001), 1.17 (3.3), 1.18 (3.8). Truncated Fourier series, no majorant.
- Losses of band-limited majorants (`maj3.py`, `maj3q.py`): S' .58 / .38 / .27 at |q| <= 24 / 32 / 40; pair sum at 2.001 .81 (|q| <= 16, 48 angle modes), .50 (24, 60); at 1.464 .53, .36.
  Sum: 1.4 + 2 x .3 + .5 to .8 + losses of the checks = about 3.0.

## Training after 17:35
- Only three ranges of z need the pair credit for two far sides (.27-.54, 1.44-1.55, 1.995-2.02), for one far side only 1.46 and 2.00 (`need.py`). Windows now J (.25,.57), (1.43,1.56), (1.99,2.03); E (1.45,1.48), (1.99,2.01).
- **Correction**: the one-far margins given above for m1 to n4 are wrong (too good). The pool missed y = 55.78, z = 2, x = 57.6 (found by `triangles/farcheck.py`, part A), and near sides used the mean of N at near distances, which `FarBounds` does not supply. `one_far3.py` makes the pool again for each certificate.
- The far row `t` of the certificate is not the row of node 56; it is a separate datum.
- `dia.sh CERT.pt`: Lean's complete near check, without proof, on a copy of the final store.

## Since 18:00
- Part A done: `TriI.copy_of_store` (theorem from store, certificate and `FarBounds`). `assemble.sh CERT CONSTS [DIR]` makes the final directory (`rotlat/run`, not in git) from fifteen-run/final (read only) and ends in `RotFifteen`. Rehearsed with axioms in place of the checks not yet run: `CopyIf` type-checks.
- `loop.sh`: rounds of training, far check, Lean near check with margin .1. Failing near triples: x1 1087, x2 54, x3 70 (new places).
- **Correction**: `data/t02.npz` (limits of the pair terms) was off by up to .29 (2^17 points, found by part C, confirmed with 2^21). Rebuilt from `data/pair-limits.npz`; old one: `t02-old.npz`.
- **Allowances** J(z), E(z) are now `data/allow.json` (`allow.py`, from `slack.py`): only narrow places need a small J (z = .42, 1.464, 2.0: limit + 3.15), elsewhere several units more. E only on (1.9995, 2.012), limit + .85. `ft.py`, `one_far3.py`, `farcheck.py` use this file.
- A pool of one-far triangles kept a random point per key instead of the worst (torch index assignment with repeated places); repaired.

- **Certificate final: `data/z1.pt`** (23:54). Lean's near check (margin .1 below the threshold) has 0 failures, 20 triples between threshold and margin; far check -.16 / -.18 / -.14 with the training allowances (`data/allow-train.json`). What made the rounds converge: the pool gets the loss of Lean's cells over the point value (`leafloss.py`, for far sides `one_far3.py`).
- **Allowances final: `data/allow.json`** (`allow2.py`, from the slack of z1): J on (.321,.528), (1.447,1.529), (1.998,2.014), E elsewhere near these; all three far checks still below -.047.
- **`CopyIf.copy_if` proved** (00:13, directory rotlat/run, sources copied to `final/`): the theorem for every X with card <= 15 from the single hypothesis `FarBounds farC.t1 farC.t2 farC.t3 farC.B farC.E farC.J`. `Fine`, `Tri0-7` (about 70 s each), `FarT` (far23, far1 on the full data, 40 s) by native_decide. Missing for the end: module `FarB` (parts C, D).
- Division since 00:05: agent D cover theorem, driver, FarB; agent C polar boxes, cost table; agent B fits of the final majorants.
- **Part B done**: `OneFin.s3_le`, `nb_le` (series, 1628 shells, proved by cell checks; 1 thread hour). Sup 6.791 / 7.144 / 7.497 / .756 against 6.91 / 7.22 / 7.53 / .77.
- **Part D done**: `BesM.far_bounds`, `pair_field`, `two_field` from the inequalities of B and C. Axioms of A, B, D checked by the coordinator (standard; B also native_decide).
- Now: C cell soundness; P side proved (`PpF.tpTM_mem`), bridge and one-partner scans proved (`FarOne.far_of_pairs`).

- State 02:50: P side slack 1/2 proved; cell run `PrZ.zcell_sound`, parts and driver (`BesR`, `bes/pbulk.py`) proved/written. Final majorant fits running (`maj/`, bosgame and beelink, output ~/.cache/rotlatM/out, symmetrized). Hard roots: E next to lattice points was the fit (final fits cover the true envelope), J at the Y point is a split rule being ported to PrZp. Kernel replay of everything below `copy_if`: 111 new or changed modules OK (`audit/`).
- **Cost table (real Lean checker, final allow.json): about 270 to 300 thread hours** for all z cells of C (J .32-.53 about 45, J 1.45-1.53 about 50, J 2.00 about 135 to 165, E about 40). Rule before the bulk run: 2,000 roots per z cell, half near the singular places, pass without exception.

- **04:00: whole path proved and tested** with one real z cell (J .480-.485, test fit): pair run `bes/pbulk.py`, scans `bes/bulk.py`, join to module `FarB` (theorem `SigmaFifteen.FarR.Data.bounds`), no sorry. New estimate for everything: **about 140 thread hours pairs + 7 scans**. Bulk run confirmed by the coordinator at 04:00, stretch by stretch as final majorants arrive (fits `maj/`, run by agent B; E near z = 2 and J 1.9976-2.0141 still being fitted; earlier exports missed narrow peaks and were withdrawn).
- To finish by hand: `pbulk.py status/run/join` in rotlat/pairs, `bulk.py` in rotlat/scans, copy FarB and what it imports to rotlat/run/{src,lib}, `assemble.sh` again (compiles `RotFifteen`), `audit/replay.sh RotFifteen`, axioms, source scan.

- 06:20: 13 of 170 z cells proved (E2, E3, E5, E7; table `data/pairs-status.md`), .3 to .6 thread hours each, no part refused. Cells near z = 2 use a second program (`BesSp`, `PrYp`: x covered before w). Fits still running: J1, J2, J3, E6, E8 (expected 07:00 to 10:00).

- 09:30: 31 z cells proved (all E except E6, E8). J2 final and running on both machines from opposite ends (tight J cells 3 thread hours, easy ones .7); J1a exported; J1b, J3, E6, E8 still being fitted. Checks before a proof only on the two tightest cells of a stretch (near z = 2: every cell).

- 10:50: 44 of 170 z cells proved (31.2 thread hours), no part refused. Expected for J2 (34 cells) 50 to 100 thread hours: the sampled cells in the middle 2.3 to 3.6 each, the proved ones near the upper end 1.1 to 1.3. J1a is in the queue. Fits still open: J1b (restarted with all waves, about 11:30), E8 (about 11:00), J3 with E6 in final checks; only the J3 cells 1.999-1.9999 wait for a local repair (margin there was .09; first repair round: largest violation .29, room .695).

- 13:50: all final series exist. J1 complete; E6, E8 final; J3 = `J3h` (directory ~/.cache/rotlatM/out-J3h, 29 nodes): J3c/J3w plus nonnegative bumps at x = (0,0), (2,0), psi = 0 (P + eps at least 20, at least 26.8 next to z = 2; price at most .007). Reason: two nearly touching pairs with one common direction are bounded separately by the checker, which loses about 4 there although the true margin is 2.5 to 5.8.
- **Program 3** (`PrK3` to `PrV3`, generated by `C/chain3.py`; `PrYq`, `PrYr.chkY3_sound`; standard axioms): the half angle of the cut, a float hint, is taken from the lower end of N; needed for boxes containing z = 2. Used for E34-E37 and all of J3 (32 cells). Every other cell: programs 1 and 2, depth limit now 44 (34 was too small for one root of J17/J18).
- Open risk: cost of the cells within .0005 of z = 2 (E33: first half 82 minutes). Being measured by part C.

- 17:45: 109 cells proved, 132 thread hours; about 390 still to do (J3 about 290), some 20 hours of running time (`data/pairs-status.md`).
- Cells in use near z = 2 are no longer those of allow.json (`bes/zcells.py`, `data/zcells.json`; theorem `FarBounds.cover` in BesU compares them with farC, which stays fixed): J [1.99998, 2.0005] and E [1.99998, 2.0005] are single cells with z = 2 in the interior (cells ending at 2 cost 130 to 370 h: boxes around w = (2,0) stick out past the end). Wider merges fail or explode.
- **Program 4** = checker of program 3 with heuristic spY4 (x cover from dx < 16 ex; `PrYs`, `PrYt`): only for J3, up to 2.5 times faster; no gain for J1, J2.
- J3 files: `out-J3final` (J3h, ridge B5 (+.5 at small psi) at 1.9995, 1.9998, 2.0005, 2.001: 37 % less time). E near 2: ridge at w = (2,0) in ALL nodes 1.9998 to 1.99998; a ridged node next to a plain one makes a cell 100 times as expensive (P too steep in z). E32, E33 are redone with it.
- Recursion depth of the cell run 34, then 44, was too small for single roots (J17, J18, J21); now 64.
- Last step prepared: `pbulk.py join pairs scans`, then `finish.sh` (copies FarB, runs assemble.sh), then `audit/replay.sh RotFifteen`.

- 23:05: 131 of 167 cells proved, 216 thread hours; about 296 to do, 26 threads running (bosgame 14, beelink 12). Agents for the fits (B) and the checker (C) have finished; only D (runs) is active. Scans proved for all groups except J1 (joint scan to r = 183) and J5 (again, since its last cell changed). Smallest room of the joint scans .023 to .04: no P0 had to change.
- J102 + J103 merged to [2.013, 2.0140003] (J103 was a sliver 3e-7 wide and ran for hours); its right node uses the waves of 2.014.
- Merged E cell: root (41,163,212) is refused by programs 3 and 4 at any depth, proved by program 2: cells may now consist of parts with different programs (`BesV.lean`), single rows apart.

## Older estimates, before the bulk run (superseded by the entries above)
- C: Lean cell bound measured, 150 to 230 us per cell of three corners: **200 to 320 thread hours** (beelink 16 threads, bosgame 8 at most: about 10 to 15 h).
- D: about 7 thread hours for the old allow.json (`bes/bulk.py init/run/join`, tested end to end on provisional series).
- C: a later measurement near z = 2.002 gave 30 to 100 thread hours for ONE z cell; total being measured again with the final allowances. This is the open risk.

## Work in parts (SPEC.md), notes in NOTES-A..D.md
A triangles, B one partner, C pair majorants, D Bessel scans: subagents at work. Coordinator: certificate.
