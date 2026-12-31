# The bound of the pair term: specification (28 December 2026)
This file replaces `box/RESUME.md`, section 6. The tables (`gram2.py`, `eng.cpp`, `strs2.cpp`) and the compiled checker both follow it.
Status words: **proved** = compiles in Lean, only the axioms propext, Classical.choice, Quot.sound. **paper** = proof known, not in Lean. **open** = neither.

## 1. Quantities per string
A string belongs to a bin, a kind (`D` or `N`) and a cell of distances. There are `n` tiles; indices are mod `n`. `d_i` is the true digit of tile `i` (mean of the indicator over tile and bin), at any distance of the cell. For a tile turned by `g` in [0,1], `d_{i+g}` is its digit.
| Name | Meaning |
|---|---|
| `m0, m1` | nodes at the two ends of the cell of distances. Any numbers: negative or above 1 is allowed (centering). At position `p` the node is `m = (1-p) m0 + p m1` |
| `dl, rs` | `d_i = m_i + E_i - E_{i-1} + rho_i` with `abs E_i <= dl_i`, `abs rho_i <= rs_i` |
| `up` | `d_i <= up_i` |
| `st` | `abs(d_{i+1} - d_i) <= st_i`, step to the next tile only |
| `ec, eh` | `e_i(g)` = integral over the part [0, g] of tile `i`, minus `g d_i`. For all `g` in [0,1] and all distances: `abs(e_i(g) - ec_i) <= eh_i` |
| `w` | `sqrt(d_i (1 - d_i)) <= w_i` |
| `wt` | `sqrt(d_{i+g} (1 - d_{i+g})) <= wt_i` for all `g` in [0,1] |

Derived, only for the second partner. `s_i = ec_{i+1} - ec_i`, `q_i = ec_{i+2} - 2 ec_{i+1} + ec_i`:
- `u_i = max(abs m0_i, abs m1_i) + max(abs s_i, abs s_{i-1})`
- `g_i = max(abs(m0_{i+1} - m0_i), abs(m1_{i+1} - m1_i)) + max(abs q_i, abs q_{i-1})`

Diagonal form, with `E = D + t N`: `var(d, e) = d + t^2 e - (d + t e)^2` for the digits `d` of `D` and `e` of `N`.
- `sE_i >= sqrt var` on tile `i`, `sEt_i >= sqrt var` on tile `i+g` for all `g`. Both for all distances of the cell.
- `var` is concave. Between two nodes (of distance, or between quarter shifts) add `(change of d + t e between them)^2 / 4` to the larger node value, besides the errors of the digits.

## 2. One product, one sense of rotation
First partner X, second partner Y (with a dash), angle `2 pi (k+g)/n`, `cor` = mean of the product. `[x, y](k) = (1/n) sum_i x_i y_{i+k}`.
- node quantities, linear in `g` between `k` and `k+1`: main `M(k) = [m, m'](k)`, bilinear in the two distances; loss `L(k) = [dl, g'] + [st, dl'] + [rs, u'] + [up, rs']`
- cell quantities, constant on the angle cell [k, k+1]: `S(k) = [m, s'](k)`; `H(k) = [st, eh'](k+1)`, that is `(1/n) sum_i st_{i-1} eh'_{i+k}`; `C(k) = [w, wt'](k)`

`abs(cor - ((1-g) M(k) + g M(k+1) + S(k))) <= (1-g) L(k) + g L(k+1) + H(k) + C(k)`

The other sense of rotation: `-(k+g) = (-k-1) + (1-g)`. So node quantities are added at `k` and `-k`, cell quantities at `k` and `-k-1`.

## 3. All products of a bin
Rule: minus the pair term = - sum of `K (cor(theta) + cor(-theta))` over bins and the four products, `K` = weight of the bin times the entry of the rule.
- **Any numbers `c` in place of `K`.** Since `0 <= cor <= 1` this costs `2 max(0, c - K)` per product. `c = 0` drops a product with `K >= 0` for free. This covers every set of dropped positive products, by type, band or bin, and the rounding of coefficients.
- **Covariance**, plain: `abs c C(k)` per product.
- **Covariance, diagonal form**, per bin, any `A >= 0` and real `t`: `A [sE, sEt'](k)` plus `abs(c_DD - A)`, `abs(c_DN - A t)`, `abs(c_ND - A t)`, `abs(c_NN - A t^2)` times the `[w, wt']` of these products. Usual choice: `A = c_DD`, `t` near `K_DN/K_DD`. The error formula used in `strs2.cpp` for `var` also needs `0 <= t <= 1`.
- **Cap**, instead of all products: minus the pair term <= 2 times the sum over products with `K < 0` of `abs K` times the mean of one of the two factors, of either cell. (`gram2.cap` leaves out the factor 2 if its weights already count both senses of rotation; to be compared.)

## 4. Units, rounding, size of the sums
- Strings are integers in units of `2^-Q`, `Q = 11`. Nodes and `ec` are rounded to nearest and the difference goes into `dl`, `rs`, `eh`. `dl, rs, up, st, eh, w, wt, sE, sEt` are rounded up. `u, g, s, q` are computed from the rounded integers, exactly.
- Coefficients are integers `c` in one common unit per pair of T cells.
- Primes: 3221225473 and 3489660929, product `P = 2^63.28`. Transform lengths up to `2^28`, so 4096 is allowed. The sums have signs, so each must be below `P/2 = 2^62.28` in absolute value.
- **Bound on the sums for 4096 tiles.** If every string entry is at most `2^13` in absolute value (4 tiles in units of `2^-11`), a correlation is at most `4096 * 2^26 = 2^38`. The largest sum, the loss with four products, is then at most `2^40 sum abs c`. So `sum abs c <= 2^22` is enough: `2^62 < P/2`. For 512 tiles the same rule allows `2^25`.
- The checker has to test both conditions on the data (largest entry, sum of the coefficients). Rounding `c` then costs at most `2 / 2^22` of the full scale per product.
- The timed prototype used the present checker's units (`2^-12`, coefficients of sum `2^16`, losses times 64) at 512 tiles only. For it, equality modulo `P` with the present sums was tested, not this bound.

## 5. Claims
| Claim | Status |
|---|---|
| Section 2 without the covariance: `M, S, L, H` | **proved**, `Tile.turned2` (`PrTile.lean`) |
| `cor` = digit part + covariance per tile | **proved**, `Tile.cor_tm` |
| covariance per tile at most `w wt'`, all `g` | **proved**, `Tile.cv_abs` |
| diagonal form: covariance of `D + tN` at most `sE sEt'`, true variances | **proved**, `Tile.cvE_abs` |
| Section 3: any `c`, both senses, all bins | **proved**, `pair_cell2` (`PrCell.lean`) |
| cap, with the factor 2 and the means of the first partner | **proved**, `pair_cap` (`PrCell.lean`) |
| the strings of a cell have the properties of section 1, from the present stored strings on `K n` tiles, any `K >= 1`, by an integer test | **proved**, `Pr.digOK_ok`, `Pr.formOK_ok`, `Pr.cellS_ok` (`PrStr1.lean` to `PrStr3.lean`, `PrRunP.lean`) |
| `var` between nodes: add `(change)^2/4`, `change` = largest minus smallest of `d + t e` over the four nodes (two distances, two shifts) | **proved**, `Pr.q4_ok` (`PrStr1.lean`) |
| transform = cyclic correlation; all sums of a pair of cells, exact, under the size test of section 4 | **proved**, `Pr.pairT_ok` (`PrNtt.lean`, `PrSum.lean`) |
| integer tables + integer test of the coefficients bound the pair term | **proved**, `Pr.pair_pr` (`PrPair.lean`, `PrBin.lean`) |
| from the program to `PairBP`, `BlockB`, or tables of integers for more than 1536 angles | **proved**, `Pr.pair_run`, `Pr.block_run`, `Pr.pairT_run` (`PrRunP.lean`) |
| strings on up to 16384 tiles, **computed** from the pieces of the bins, N and D | **proved**, `Sx.strC_ok` (`Sx*.lean`; statements of the parts in `SxSpec.lean`) |
| pair, rectangle, many rectangles with shared cells; per angle cell the products or the cap; any number of angle cells | **proved**, `Sx.runPairC_ok`, `Sx.runBlockC_ok`, `Sx.runManyC_ok` (`SxF1`, `SxF2`), `ClOK.comp`, `ClOK.stored` (`SxF3`) |

The largest entry and the coefficients are tested on the data (`rangeOK`), so the sizes in section 4 are what the tables should aim at, not an assumption of the proof.

## 6. What was wrong in the old text
Tested with `lean/native/pairs/claims.py` on 14 cells (7 distances, f = 1 and .25, 512 tiles, 16 x 2 bins).
1. `rs up'` assumed `abs m' <= up'`. False for centered nodes in all 14 cells, by up to 1.19.
2. `rs up'` left out `rs_i abs s'`. Steps `s` reach about .25.
3. `dl abs q'` was interpolated in the angle, but belongs to the whole angle cell; up to .32 per tile too small near `k+1`.
4. `sEt` was taken from quarter shifts without the concavity term. Exceeded in **12** of 14 cells, by up to .015 (my message of this morning said 13).

Cost of the repairs, mean over the angle for 7 pairs (`repair.py`): 1 to 3 together at most .007; 4 at most .015, estimated by always adding 1/64 to the variance. No violation of a total bound was found; none was searched for.
