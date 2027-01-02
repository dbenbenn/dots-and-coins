# Part A: triangles with far sides (notes, kept current)

State, 31 December: theory, checker and soundness proved; tested on the real near table. Open: a certificate that passes, and the run on the full `dat`.

## Lean (`Solutions/Sigma15R`, copies in `lean/`), axioms propext, Classical.choice, Quot.sound, no native_decide
- `TriV`: `v3_le`, `v3_le'`, `v3_le_half` (v3 <= nb r, <= nb s, <= their mean).
- `TriW`: `cut c t`: the certificate up to 56, beyond it the row `t` in mode 0, nothing in the others. `phi_one`, `phi_two`, `phi_three`, `far_one`, `far_two`, `far_three`.
- `TriFP`: the program (no Mathlib): `FarC` (t, t1 t2 t3 B, E, J), `far23` (two and three far sides), `far1 D I C i0 i1` (one far side, larger near side in the cells i0 .. i1 - 1).
- `TriG`, `TriH`: soundness, `far_neg`. `TriI`: `factsR_of`, `factsR_of_store`, `copy_of_store`, `coverF`.
- What is used of FarBounds: one far min(t1 + 2B, t3 + B, E(y) + B, E(z) + B); two far min(2 t3 + B, 2 t2 + 2B, 2 E(z) + B, J(z)); three far 3 t3. A part of a merged cell uses E, J only if consecutive cells of the list, in the order of the list, cover it.

## Python (`triangles/`)
- `farcheck.py CERT.pt [ft | CONSTS.json] [--hard OUT.npz] [--last]`: margins (env WIN, WIN2, EC, JL, W). `mkfar.py CERT.pt CONSTS.json DIR NAME`: the Lean constant `farC`. `farso.sh DIR`: machine code of `TriFP`.
- Agrees with `ft.py` on n3 for three far and for two far at z = 2.0, and at the pool points of one far to .001. ft's old pool missed y 55.78, z 2.0, x 57.61, and ft used nb at near distances (now changed by the coordinator).
- W = .0005, windows J (.25,.57) (1.43,1.56) (1.99,2.03), E (1.45,1.48) (1.99,2.01): n3 one +.16, two +.75 (z 3.29), three -.20; w1 one +.09, two -.17, three -.20.

## Tests of the Lean program on real data (`triangles/test`, store of fifteen-run/final read-only, certificate n3)
- `farDat` (test only) is `mkDat` with the rows of the pair table from the cell of 28 on; peak 5.6 GB. The full `dat` went over 14 GB, and that run was stopped before it gave a result.
- Constants of SPEC: 10 failing pairs of cells, all at y 54 to 56, z 2.0; two far fails near 3.29, 3.8, 6.717: the places that farcheck.py names.
- Lower constants (`c_low.json`; Python: one -.286, two -.202, three -.502): all pass. t1, t3, E raised by .25: one far passes; by .32: fails. So the two programs agree on the margin to better than .04.
- `FarN.lean`: `far23` and `far1` by native_decide on `farDat`, 72 s for three theorems, 6.0 GB; the check itself 1.3 to 7 s with -j2.

## Next
1. A certificate with all margins below 0 in farcheck.py (coordinator).
2. `far23`, `far1` on the full `dat raw.tab cert` in the final directory (one process like the `Tri*` files there), then `copy_of_store`.
