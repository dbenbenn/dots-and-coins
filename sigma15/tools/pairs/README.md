# The compiled checker for pairs (28 December 2026)
Specification: `lean/PAIRBOUND.md`. Sources: `lean/Sigma15/Pr*.lean`, copies of `Solutions/Sigma15/` in the workspace.
- Without Mathlib: `PrDef` (transform, tables, bins), `PrDefS` (tests of the strings), `PrFast` (faster code for `digOK`, proved equal, used by the compiler through `@[csimp]`), `PrHint` (computes the strings, unproved), `PrRun` (cells, pairs, rectangles).
- Proofs: `PrNtt`, `PrSum`, `PrPair`, `PrBin` (tables), `PrTile`, `PrCell` (the bound), `PrStr1` to `PrStr3`, `PrRunP` (strings, final theorems `pairT_run`, `pair_run`, `block_run`).
- Examples: `Ex/QF` (far pair), `Ex/QN` (near pair, diagonal form), `Ex/QB` (4 x 4 pairs). They need the examples `Fa Fb Nc Nd GB` of the workspace.

Running an example: `lib.sh /path/libpr.so`, then in the workspace `lake env lean --load-dynlib=/path/libpr.so Solutions/Sigma15/Ex/QF.lean`. Without the library `native_decide` interprets: 20 to 40 s instead of .5 to .8 s.

## Times (one thread, bosgame, load 11 to 17)
Main check in Lean's profiler, 512 tiles, `K = 1`, strings of the bound included: QF .50 s, QN .84 s, QB (8 cells, 16 pairs) 1.02 s.
Program `T2.lean`, 40 synthetic strings, `K = 4`:

| tiles | hints + check of a string | transforms of a string, both roles | pair: per job | pair: fixed |
|---|---|---|---|---|
| 512 | 2.8 ms (before `PrFast`: 10.8) | 1.27 ms | 30 us | .8 ms |
| 1024 | 5.4 ms | 2.6 ms | 60 us | 1.6 ms |
| 2048 | 10.7 ms | 5.5 ms | 135 us | 3.1 ms |
| 4096 | 22 ms | 13.5 ms | 297 us | 10.6 ms |

Real pairs at 512 tiles (`T1.lean`): FP 2.5 ms, NP 3.4 ms, NP with the diagonal form 5.3 ms. The old checker compiled: 101 and 256 ms, which includes deriving its strings for every product.

## Computed strings (`SxP*.lean`, `SxPStr`, `SxPRun`; proofs `Sx*`)
`libsx.sh OUT.so` builds the machine code (after `lake build Solutions.Sigma15.SxF3`), then `lake env lean --load-dynlib=OUT.so FILE`. Examples, no hypothesis but `0 < kappa`: `Ex/CF` (far, 512 angle cells), `Ex/CN` (near, 1024), `Ex/CB` (`block15`: 4 x 4 cells against the tables of the old kernel check; `many15`: two rectangles sharing cells); `K = 4`; 3 to 6 s each with all checks.
Times of a cell with 40 strings (`strings/T4.lean`, load 14): computed strings 20 to 260 ms, strings of the bound 1.45 ms per string at 512 angle cells (N), 2 to 3 ms (D with the diagonal form), proportional to the number. Memory about 3 MB per cell for 40 strings at 512, proportional to strings and angle cells (`strings/Mem.lean`).
**Small distances**: a piece whose arcs go around the circle was refused; about a quarter of 180 sampled cells below .14 had one. Such a piece now gets the digits 1/2 up to 1/2 (`halfs`, proved): refused 0 of 180 at 1024 tiles, 3 of 60 x 6 at 4096 (a D string in the last step, r = .02, .12, .14; take slightly other cells or fewer tiles).

## Which settings the program accepts, and its bound (`strings/L3.lean`, `L4.lean`)
Mean over the angle of the table, unit of T, `K = 4`; `CF` = (37.13, 26.93), `CN` = (9.32, 4.14), pieces as in the examples:
| pair, width of the cells | 1024 | 2048 | 4096 angle cells |
|---|---|---|---|
| far, as `CF` / a quarter / a sixteenth | 1.73 / 1.15 / 1.05 | 1.61 / .92 / .81 | 1.78 / .88 / .74 |
| near, as `CN` / a quarter / a sixteenth | 2.29 / 1.60 / 1.45 | 2.54 / 1.59 / 1.39 | 3.50 / 2.02 / 1.72 |

**More angle cells make the bound worse unless the cells of distances (and the pieces) are narrow enough**: the uncertainty of the position of an end is a fixed angle, and its effect is of second order in units of a tile.
**Unit `U` of the bound's strings**: the test `rangeOK` (sums below half the product of the two primes) fails with `U = 2048` at 4096 angle cells and partly at 2048. Take `U = 1024` there: accepted in all cases tried, the bound grows by at most .02.

## Cost of the state `box/tab/g3` (`cost2.py`), hours of one thread
10.2 million pairs of cells, 150,000 rectangles: **products 70 h; cells 54 h if every cell were computed once per setting, 84 h in groups of 8 x 8 parts of the distances (36 runs per setting), 148 h in 32 x 32, but 906 h if every rectangle is a run of its own** (`runBlockC`). So use `runManyC`. Together about **150 h** (8 x 8). The computed strings themselves are 8 to 14 h of it, the strings of the bound most of the rest.
A model: counts and arcs from `box/tab`, times from above. Not included: comparing with the tables, reading files, starting Lean, the checks of the bins; the memory of a group (cells times 3 to 60 MB) limits its size. The first model (`cost.py`: 59 + 9 + 22 + 200 h) assumed stored strings. Kernel (`kcost.py`): products 1762, strings 2732.
