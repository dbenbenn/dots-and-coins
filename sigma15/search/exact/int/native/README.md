# The checker as compiled code (28 December 2026)
dbenbenn, 28 December: **any Lean proof of sigma >= 15 is worth having, also one that cannot go on prove2.me.** `native_decide` and metaprogramming are allowed for the numbers; a version for the kernel alone can come later.

`python3 exact/int/native/mkcore.py DIR` writes the definitions of the checker without Mathlib (`Core.lean`), the data of the example files, and a timing program. In DIR (with the workspace's `lean-toolchain`, `LEAN_PATH=DIR`): `lean -o X.olean -c X.c X.lean` for Core, DataF, DataN, DataP, Main; `leanc -O3 -DNDEBUG -c X.c -o X.o`; link; `./bench 0`.

Same checks, same data, bosgame under load 20, one thread, one run each:
| Check | `decide +kernel` | `native_decide`, imported code interpreted | compiled |
|---|---|---|---|
| strings of the far cell Fa (whole file's checks) | 99.7 s | 14.8 s | 7.4 s |
| strings of the near cell Nc, N and D | 91.4 s | 12.9 s | 7.1 s |
| far pair FP (40 products) | .036 s in a block (earlier measurement), .24-.41 s in a file of its own | not separated | .11 s alone |
| near pair NP (182 products) | .165 s by the same rate, 1.05 s alone | not measured | .28 s alone |

All compiled checks accepted. The compiled pair times include deriving and reversing the strings for every product, which a block does once.

**Consequences.**
- Strings: about 13 times faster. 2,700 h -> about 200 h with the present algorithm.
- **Products: no real gain.** They are already multiplications of big integers in GMP, in the kernel too. 1,740 h stay about 1,740 h unless the algorithm changes.
- The present code is shaped for the kernel (everything packed in big integers). For compiled code: transform every string once (number-theoretic transform modulo primes below 2^31, entries as small `Nat` or `UInt32`), add the products of a pair pointwise, one inverse transform per quantity and pair.
  `box/tab/eng.cpp` gained a factor 25 in floating point with this idea. The factor in Lean is not measured.
- `native_decide` interprets imported definitions unless their module is precompiled: keep the checker's definitions in modules without Mathlib, in a library with `precompileModules := true`.
- Hints need not be stored in source files: they can be read or computed at elaboration.
