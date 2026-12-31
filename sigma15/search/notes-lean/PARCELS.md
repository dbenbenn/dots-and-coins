# Soundness proof of the integer checker: parcels (26 December 2026)

Design: `CHECKER.md` (formulas), definitions `Num.lean`, `NumS.lean`, `NumP.lean` (evaluated by the kernel), meaning `NumSpec.lean`, lane lemmas `NumLane.lean`.
All in `~/claude/prove2me_workspace/Solutions/Sigma15/` (built as `Solutions.Sigma15.X`). Theorem statements with `sorry` stand in the parcel files:

| parcel | file | content |
|---|---|---|
| S | `NumGood.lean` | accumulators: define `Good`, deposits of ends and crude intervals, `finish` |
| D | `NumDer.lean` | derived strings, products |
| G | `NumGeo.lean` | packed polynomials, tests on a box |
| T | `NumTab.lean`, new `NumTabV.lean` | law of a full region, table of cosines, check of a box |
| R | `NumReg.lean` | the loops over disks and pairs, `region_sound`; imports S, G, T as they stand |

Rules for every parcel
- Work in a file of your own (`NumGood_wip.lean`, …) that you compile with `cd ~/claude/prove2me_workspace && LEAN_PRIORITY=8 lake env lean Solutions/Sigma15/X_wip.lean`; put the result
  into the parcel file only when it compiles without `sorry` and with the statements unchanged (others import that file), then `LEAN_PRIORITY=8 lake build Solutions.Sigma15.X`, delete the wip file.
  You may add lemmas and split off further files `NumXxx1.lean`. At most two Lean processes at a time. Calls may wait in a queue; that is normal. Each compile should take about a minute at most: split files, avoid slow `nlinarith`.
- The statements were checked on paper only. **If one is false or needs another hypothesis, or a definition has a bug, do not work around it silently**: find the smallest correction, and report it at once
  with SendMessage to the lead (`main`), go on with the corrected statement meanwhile. Do not edit `Num.lean`, `NumS.lean`, `NumP.lean`, `NumSpec.lean`, `NumLane.lean` yourself.
- Axioms: `propext`, `Classical.choice`, `Quot.sound` only; no `native_decide`, no `sorry` at the end (check with `#print axioms` in a scratch file). `decide +kernel` is fine. Do not `import Mathlib` whole.
- The definitions use `Nat.add` etc. through the notations `+'`, …; `NumLane.lean` has simp lemmas (`add'`, `sub'`, …, `shl'`, `shr'`, `land'`) that turn them into ordinary operations. `TU`, `STEP`, `PM`, `c0` are large numbers: keep them folded
  (`generalize`, or `norm_num [TU, NA, STEP]` for a closed inequality); never let `simp` or `decide` unfold `2 ^ 3360`. In this toolchain declare structure fields one per line in new structures of the proof.
- Print the statements of an existing file with `python3 /tmp/sig.py FILE`. Search with `rg` inside `Solutions/Sigma15` only, never `grep -r`, never the whole workspace.
- Style as in the neighboring files (`Rule.lean`, `Arcs.lean`): compact, short docstrings that say what a statement means, American spelling.
- Do not commit; the lead does. Do not publish anything. At the end report: what is proved, any changed statement, what is left.

## Second round (statements in `NumSpec2.lean` and the files below; new kernel definitions in `NumU.lean`, `NumX.lean`)

| parcel | file | content |
|---|---|---|
| U | `NumUnit.lean` | deposits: tangent arc, gap or small lens, strings with runs in any order |
| P | `NumPair.lean` | derived strings of stored strings, all products of a pair of cells against a table, sums |
| E | `NumEdge.lean` | pieces cut by the hexagon, directions alone (`M`), areas; the checks are designed by the parcel |
| A | `NumTan.lean` | the model of a tangent arc (after G) |
| M | `NumMix.lean` | mixtures, differences, stored strings |
| R2 | `NumReg2.lean` | `region2_sound`: loops with the new records (after R, U, A) |

`exact/int/ck2.py` is the prototype of the new units, `gen2.py` writes the hints, `/tmp/t7.py` compares the strings computed by Lean with brute force
(`GM=48 ./py /tmp/t7.py 9.32 1 512 8 7 5`, from the folder `fifteen`; it must say `true` and `max excess 0`). The files named `/tmp/...` are scratch files.

**All parcels of both rounds are done** (26 December, late). Later additions by the lead: `NumSharp`, `NumColC`, `NumColG` (bins from exact pieces), `NumBlk` (rectangles of distances), `NumGeoT` and `NumZCC` (small distances, first cell).
