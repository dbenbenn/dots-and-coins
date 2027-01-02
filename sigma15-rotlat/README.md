# σ_rotlat ≥ 15: one turned copy covers any 15 points

```lean
theorem exists_copy_of_densestPacking_of_card_le_fifteen (X : Finset BundoNakai.Plane) (hX : X.card ≤ 15) :
    ∃ f : BundoNakai.Plane ≃ᵢ BundoNakai.Plane, (X : Set BundoNakai.Plane) ⊆ f '' BundoNakai.densestPacking
```

Every set of at most 15 points in the plane lies in one shifted and turned copy of the densest lattice packing of open unit disks. Compiled by Lean 4.33.1 on 2 January 2027. The statement is the one for 14 points, [proved on prove2.me](https://prove2.me/theorems/09ae408a-5753-5392-9cd6-81614c23b1ad), with 15 in place of 14. It implies σ ≥ 15, whose proof in [`sigma15`](../sigma15/README.md) may use a different copy for each group of points that are far apart.

**What kind of proof this is.** The same as for σ ≥ 15: the reasoning is checked by Lean's kernel, the numbers are not. The axioms are `propext`, `Classical.choice`, `Quot.sound` and 2,975 equations of `native_decide` (`audit/axioms.txt.gz`), each saying that a compiled check returned `true`. So the proof also trusts Lean's compiler and runtime, the C compiler, and that the machines computed correctly. [prove2.me](https://prove2.me) does not accept such proofs. No mathematician outside this project has reviewed it.

## The argument in brief

An informal account: [One honeycomb for all 15 points](https://dbenbenn.github.io/dots-and-coins/fifteen.html#one).

The inequality over triangles of points is that of `sigma15`, and so are the tables for distances up to 56. New is everything beyond 56:

- **Weaker counting of far partners** (`Avg.lean`). A partner at distance more than 56 counts only in the first 3 of the 12 bands. This is allowed because in the other bands the quadratic in the counts stays below the indicator for every subset of the partners (`Quad.Low`).
- **One copy** (`Copy.lean`). If the triangle inequality holds for triangles of all sizes, one copy covers all points.
- **One far partner** (`One*.lean`). The contribution is bounded by a finite sum of waves on the hexagonal torus. The mean of a wave over all rotations is a Bessel function J₀.
- **Two far partners** (`Pr*.lean`, `Pp*.lean`). Their joint contribution depends on the distance z between them, even in the limit. For z in about [.28, .54], [1.44, 1.535] and [1.994, 2.025] it is bounded by sums of waves in position and angle, with means J_m, on 167 cells of z. For other z, a product of two indicators is bounded by one of them.
- **All distances** (`Bes*.lean`). The sums of Bessel functions are checked between 56 and a finite distance (at most 13,000), and by their envelopes beyond.
- **Triangles** (`Tri*.lean`). A new certificate (positive semidefinite kernels) leaves room for these cruder bounds. The check of the triangles with sides up to 56 was run again for it, and triangles with one, two or three sides beyond 56 were checked as well.

## Contents

| Folder | What |
|---|---|
| `Solutions/Sigma15R/` | the new theory and the checkers with their soundness proofs (153 modules) |
| `Solutions/Sigma14/`, `Solutions/Sigma14R/` | modules of the two proofs for 14 points that are used and are not in `../sigma15` |
| `generated/` | last steps: near triangles (`Tri0` to `Tri7`), far triangles (`FarT`), far bounds (`FarB` and what joins them), `CopyIf`, and `RotFifteen.lean` with the theorem; checksums of all compiled files |
| `audit/` | account of the audit, axioms, log of the kernel replay, log of the sample computed again |
| `work/` | how it was done: plan, working notes, floating-point searches, fits of the waves, scripts of the runs (not part of the proof) |

The release [`sigma15-rotlat-proof`](https://github.com/dbenbenn/dots-and-coins/releases/tag/sigma15-rotlat-proof) has `farb-src.tar.xz`, the 954 generated modules below `FarB` with all wave data (109 MB unpacked), and `cert.bin.zst`, the certificate that `StoreCert.lean` reads (checksums: `SHA256SUMS`). All other modules and data are those of [`../sigma15`](../sigma15/README.md). As there, modules are named as in a workspace with `Solutions/` and `Definitions/` at its root, and generated files and scripts contain absolute paths of the machines they ran on. Steps to build it again: `work/RESUME.md`.

`StoreCert` and `Tri0` to `Tri7` exist in both folders, with different certificates; this proof uses the ones here.

## What was checked afterwards

Details: [`audit/README.md`](audit/README.md).

- **Kernel replay.** The 1,209 modules that are new or differ from the proof of σ ≥ 15 were sent to Lean's kernel again: no failure. The others are byte for byte those replayed for σ ≥ 15.
- **Machine code.** The ten libraries of new checkers, built again from the sources, are byte for byte the ones that were used.
- **Samples.** Ten parts of the pair computation and three blocks of the scans were computed again: identical results. A case that a checker must refuse was refused.
- The other checks were computed once. The pairs took 492 thread hours.
- Unlike in `sigma15`, some checkers call functions that are `partial` in Lean. The kernel knows nothing about such a function except its type, and the type of the result contains the proof of what is needed.

By David Benbennick, using Claude, an AI model by Anthropic. License: Apache 2.0, as the repository.
