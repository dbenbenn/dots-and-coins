# From tables and certificate to `15 <= sigma` in Lean

Python: `fifteen/.pyenv/bin/python3`. A working directory (`DIR`, `NEW`) holds `src/`, `lib/` (oleans), `so/`, `row/`, `log/`; everything resumes, a module with an olean is skipped. The docstring of each script has its arguments.

1. **Table and grids.** `mkstore.py T.pt DIR`; `genbins.py`, `mkgrid.py` for the grids of the cut-off. `libsto.sh DIR/libsto.so` compiles the checker (after `lake build Solutions.Sigma15.{StoX,StoF,StoI,StoJ,StoS}`).
2. **Plan of the pairs.** `rule.py` (settings by class), `drive.py plan DIR` -> `DIR/plan.json`.
   A file keeps the strings of one side (`keep`, packed, about 6 MB for a CB2 cell) and streams the other in chunks (`ch`); a large cell can be split over files (`parts`; modules `Par*` join them).
3. **Pairs.** `onepass.py sets DIR`, `onepass.py run DIR JOBS THREADS [i/n]`: every file computes the raises it needs, writes them, and is proved against exactly these. On beelink: `tobee.sh DIR NAME`, then the same in `~/jobs/NAME` with `tools/onepass.py`; copy `row/*.key`, `row/*.row`, `lib/One*.olean`, `lib/Str*.olean`, `lib/Set*.olean`, `lib/Grid*.olean` back.
4. **New table.** `onepass.py rows DIR NEW`, `mkdata.sh NEW`; `onepass.py export DIR OUT.npz` for the training of the certificate, which may use any table that lies above these raises.
5. **One partner.** `mks.py NEW`, `batch.py NEW J T SRun:0-104 SAll`.
6. **Triangles.** `diag.py CERT STATE NEW` (complete check without proof, 5 minutes; must show 0 failures), `mktri.py NEW 6`, `batch.py NEW 2 4 Fine Tri:0-5`.
7. **End.** `onepass.py all DIR NEW`, `batch.py NEW 1 8 StoreEq`, `batch.py NEW 2 4 Use:0-n PairAll`, then `Final`, `Fifteen`. `Fifteen.lean` prints the axioms: only propext, Classical.choice, Quot.sound and those of `native_decide` may appear.

Rehearsed: 3 with four files here and on beelink; 7 for `Use` and `StoreEq` with these files, and `Final`, `Fifteen` at full size with stubs (`sorry`) for the triangle files, S and the pairs.

`need`, `patch`, `check` of `drive.py`, `StoN.fileS` and `rehearsal/` belong to earlier versions.

**Results from beelink**: fetch `row/*.key`, `row/*.row`, `lib/One*.olean` **and `lib/Str*.olean`** (the `Use*`/`Par*` modules import both). `sample.py DIR OUT.npz T.pt`: raises of finished files with block numbers for the tables agent, and by set the difference to the raises of `T.pt`.
**Rehearsal of the assembly, 29 December**, with 12 files of the second sample (kept side, parts, chunks): `rows .. part`, `mkdata.sh` 2.4 min with 8 jobs, `StoreEq` 26 s, `Par0` 5 s, `Use0` 9 s, `Use1` (20 cells put together from parts) 4 s: all proved. Not rehearsed again: `PairAll` (needs all cells).
