# RESUME (31 December 2026, 18:50 CET): study finished, nothing is running
`README.md` is the report. Units 1e-4; numbers are least values found by search.

## State
- Cubic in (M, N): +4,690 at 16, +2,340 at 17, -340 at 18. Table: `out/G16.npz` (`tab`, 12 rings x 1024, index 32 M + N). Four-point functions, so no affordable direct proof.
- Triangle inequality from the cubic (`sur3.py`): coarse grid +1,010 without pairs closer than .03 (`out/t3d.npz`), finer grid +1,420, not settled (`out/t3m.npz`). Not established for all sets.
- Rotation weights steered by a pair sum: +630 all sets (`out/R16.npz`), +1,280 without pairs < .1 (`out/R16d.npz`). Best 5-degree window: +1,490 / +4,760 (`out/W16.npz`, `out/W16d.npz`).
- Exact covering measure: at least +3,330 on everything found.

## A continuation would start with
1. `sur3.py` with a finer u (nodes at the kinks |lattice length +- 2|), 24 rings, and features weighted by cos 6 alpha (the steered weight). Does the value pass about +2,500?
2. At the same time a real triangle certificate (as `../fifteen/tp3.py`) for `t3d`: how much does that step cost here? At 15 it was about 1,630 of 2,490.
3. Close pairs: retrain the 15 certificate with one disk of radius 1 - d. Which d is possible? (.03 is wanted, .01 looks possible.)
4. `four.py`: extend the Parseval tail from grid distances to cells. Useful for 15 by itself.

## Files
`h.cpp` + `base.py` (tables phi(M,N), annealer, rotation channels, grid part), `run.py` (LP + adversary; classes q, c, k4, any), `x.cpp` + `xq.py` (general pair kernel), `menu.py`, `tree.py`, `rotlp.py`, `rule.py`, `ckrule.py`, `ckwin.py`, `zzero.py`,
`near.py`, `quad.py`, `t3.cpp` + `sur.py`, `sur2.py`, `sur3.py`, `final.py`, `boxes.py`, `four.py`, `fourck.py`, `stretch.py`, `stress16.py`, `shrink.py`, `validc.py`, `fig.py`. Run with `./py X.py`; build lines are in the first lines of the .cpp files. Worst sets: `worst/`.

## Traps
- Exactly coincident points give false values (-13,000). Keep a least distance (2e-4).
- Lattice-like and symmetric starts are needed (`gens.py`); the first search missed sets that were 400 lower.
- A weight steered by a phase must use the conjugate; test by turning the set (`ckrule.py`).
- Hunter's tree bound is an UPPER bound of a union.
- Do not overwrite a .so that a running job has loaded: build a new file and move it.
- Libraries differ by machine (-march=native): rebuild after copying.
