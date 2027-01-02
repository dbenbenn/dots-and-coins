# σ ≥ 15: the Lean proof with compiled computations

`SigmaFifteen.fifteen : 15 ≤ BundoNakai.sigma`: every 15 points in the plane can be covered by pairwise disjoint open unit disks. Compiled by Lean 4.33.1 on 31 December 2026.

**What kind of proof this is.** The reasoning is ordinary Lean, checked by Lean's kernel. The numbers are not: 1,711 numerical checks were run as compiled programs through Lean's `native_decide`, and each enters the proof as an axiom saying that the check returned `true`. The axioms of the final theorem are `propext`, `Classical.choice`, `Quot.sound` and these 1,711 (`audit/axioms.txt.gz`). So besides Lean's kernel, the proof trusts Lean's compiler and runtime, the C compiler, and that the machines computed correctly. The checks took about 1,200 thread hours on two machines. [prove2.me](https://prove2.me) does not accept `native_decide`, so this proof is not there; the statement is, open: [`DisjointUnitDisks.fifteen_points`](https://prove2.me/theorems/a73b6454-91e7-5759-9cbc-95131211967c). A version that the kernel checks alone does not exist yet. The bound σ ≥ 14 has one: [`DisjointUnitDisks.fourteen_points`](https://prove2.me/theorems/28b8887c-8127-5f91-8bbe-7e8f0262cd86).

No mathematician outside this project has reviewed the proof.

## The argument in brief

An informal account of what is new against 14 points: [Fifteen points: credit for every neighbor](https://dbenbenn.github.io/dots-and-coins/fifteen.html).

As for 13 and 14 points, suppose that no shifted and turned copy of the hexagonal packing of unit disks covers the points, and average over all rotations (the method of P. Perrault's proof for 12 points, [arXiv:2612.16399](https://arxiv.org/abs/2612.16399)). The inequality for 14 points fails for some sets of 15 points. The new one counts, for a point and a direction, how many of the other points ("partners") have a region reaching the unit circle (M) and reaching a given level beyond it (N), and replaces the indicator of N ≥ 1 by a quadratic in M and N that lies below it for all counts that can occur. A quadratic in counts is a sum over pairs of partners, so the inequality becomes a sum over triangles of points. Three families of numbers are then needed (`Solutions/Sigma15/Defs.lean`, structure `Facts`):

- `one`: an upper bound S(r) for the mean contribution of one partner at distance r;
- `pair`: an upper bound T(r, s, θ) for the mean contribution of a pair of partners at distances r, s seen under the angle θ;
- `tri`: with positive semidefinite kernels added (as for 14 points), the resulting function of a triangle is negative for all triangles with sides up to 56.

`Solutions/Sigma15/Main.lean` proves that these facts give the theorem (`fifteen_points_of_facts`). Points farther apart than 56 fall into groups that are covered separately. A later proof covers them by one copy of the packing: [`sigma15-rotlat`](../sigma15-rotlat/README.md).

## Contents

| Folder | What |
|---|---|
| `Solutions/Sigma15/` | the theory and the checkers with their soundness proofs (314 modules; no `sorry`, no axioms beyond the three standard ones) |
| `Solutions/Sigma14/`, `Definitions/` | the 12 modules of the proof for 14 points that are used, and the published definitions |
| `generated/single/` | 71 runs for `one` (`SRun*`), 34 of them in corrected form (`SFix*`), and `SAll` |
| `generated/pairs/` | 245 files of pairs for `pair` (`Str*`, `One*`), their sets and grids. 72 of them (144 modules) were missing here until 2 January 2027; the compiled files made from them were always part of the proof |
| `generated/final/` | tables, triangle check (`Tri*`, `Fine`), assembly (`Par*`, `Use*`, `PairAll`, `Final`), and `Fifteen.lean` with the theorem |
| `tools/` | the programs that wrote the generated files and ran them (`store/final.sh` is the last step) |
| `search/` | how the proof was found: floating-point searches, training of the certificate, notes (not part of the proof) |
| `audit/` | list of axioms; kernel replay of the finished environment (`Replay.lean`, `replay.log.gz`) |

The generated files read data by absolute paths of the machine they ran on (`/tmp/sigma15-native/...`); the paths must be changed to run them elsewhere. The data are in the release [`sigma15-proof`](https://github.com/dbenbenn/dots-and-coins/releases/tag/sigma15-proof) (checksums: `SHA256SUMS`): `sigma15-tables.tar.zst` (nodal values, index, certificate, runs, plan) and `sigma15-rows.tar.zst` (the rows that the pair files produced and the final table is made of). The certificate was found by floating-point training, which is not part of the proof; those programs, their logs and the working notes are in `search/`.

Mathlib and the other dependencies are at the revisions of `lake-manifest.json`; the modules are named as in a workspace with `Solutions/` and `Definitions/` at its root.

## What was checked afterwards

- **Kernel replay.** Each of the 1,045 modules outside Mathlib was sent to Lean's kernel again on top of the compiled files of its imports, as `lean4checker` does: no failure, 13,078 theorems, 1,711 axioms. This excludes a compiled file made against other versions of its imports.
- **Machine code.** The library of compiled checkers, built again from the sources, is byte for byte the one that was used.
- **Samples.** Three runs for `one` and five files of pairs were computed again from scratch: identical results. A run with a claim that is slightly too low is refused.
- The other checks were computed once.

By David Benbennick, using Claude, an AI model by Anthropic. License: Apache 2.0, as the repository.
