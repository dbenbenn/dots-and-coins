# σ ≥ 15: the route to a proof (updated 2026-12-26, 15:45 CET)

**28 December 2026, dbenbenn: any Lean proof is worth having, also one that cannot go on prove2.me; `native_decide` and metaprogramming are allowed for the numbers.** Measured (`exact/int/native/README.md`): compiled code makes the strings about 13 times faster (2,700 h -> about 200 h) and the products not at all (1,740 h);
they need a transform instead of big-integer products. Next Lean jobs: `lean/BRIEF-4.md` (one-partner bound first, then the compiled checker).

**Status: numerical only. Nothing below is rigorous yet.** Notation: `README.md`. Prototypes of parts C and D: `box/`, `box/README.md`, `PARTC.md`.

## Where it stands (26 December, 15:45 CET): part C costs about 16 CPU hours, not hundreds
Strings are now computed from arc ends with every known error term explicit (`exact/`, `exact/README.md`; double precision, not yet integers). Three changes against the notes below:
1. **Honest losses.** The old distance losses were mostly noise of 4 x 4 sampling; the true ones are second order and small. On the other hand the covariance of the turned partner needs a supremum over shifted tiles (a gap in the old
   bound), and Lean's kernel needs 60 + .1 x cells microseconds per string product (measured with distinct factors). With the old design this gives 970 +- 290 CPU hours, 90 % of it beyond distance 14.
2. **Far pairs: only N N'.** For a pair with a distance beyond 4, D D' >= 0 and D N' >= 0 are dropped where the budget allows; an upper bound of N N' in 10 bands at coarse settings suffices. The certificate `cert/wB2.pt` stays.
   A few far pairs need the full products (seen: (18.8, 2), (4, 2), where the dropped credit exceeds the budget).
3. **Sub-bands** (4-24 per band) for pairs of small distances and next to (2, 2).

**Total: 16 +- 3 CPU hours of kernel products**, 1.9 million pairs of cells, 4e8 products (`RF=4 ./py exact/costx.py exact/samples_rf4.txt`; 106 random pairs, 1-7 per region, pairs that ran into the time limit left out, so rather 20-50).
Not included: digits, comparisons with T, and the zone next to (2, 2), which fits when whole triangles are judged (`exact/zone2-4.py`): cells shrink geometrically toward 2, settings (2048 cells, 64 bins, 12 sub-bands); the least
margin over third sides .001-.5 is +.36, at c = .012 (budget 3.05 = 1.40 + 2 x .64 + .36); the corners (2, .012) go down from .64 to about .3 with 2048 cells. A few dozen cells.
Soundness: 936,000 comparisons with converged values, none below (`exact/sound.py`).

Rejected on the way: no products at all for far partners (`exact/README.md`, section 1): true, but sets of mutually far groups have too little room.

### Evening of 26 December
- The Lean agent (`sigma15-theory`, state in `lean/RESUME.md`) found 11 gaps in the pair bound, all repaired. `ends.cpp` is superseded by `units.cpp` (`LIBR=units`), whose single rule is specified in `exact/RULE.md`; `exact/strtest.py` tests single
  strings without slack. **The 16 CPU hours above were measured with the old bound**; with the repaired one (`exact/samples_u3.txt` + `samples_u4.txt`, 174 random pairs, every region sampled, 6 not fitted, 4 of them in the regions (0,0) and (7,7)):
  **products 31 +- 4 h, strings about 150 h** at .7 ms per arc end (stand-in benchmark) = 181 h with free settings, 254 h with 12 shared settings; 3.2 million pairs of cells. The largest items are the strings of (7,6), (0,0) and (7,7).
  Two pairs at distances about .005 and one at (42, 50) do not fit with the settings tried.
- Strings cannot be stored (11 million, 5e9 digits); they are computed in the kernel, once per file of about 60 s (`exact/ladder.py`: with 12 settings products + strings 25-50 hours, assuming 50-300 us per arc end, not measured).

### Next
1. Integer version of `units.cpp`: model coefficients as hints, `del` proved from g(model) (end of `RULE.md`), digits by the closed form in integers. Then a kernel benchmark: microseconds per arc end.
2. One pair of cells checked end to end in Lean, from hints to "bound <= T".
3. T from the repaired bounds on the final grid of cells, retraining of the certificate, all pairs.
4. Triangle check and rounding (parts D, E).

## Morning notes (superseded where they disagree)
### State at 15:05 CET: parts C and D fit together, in floating point
**With refinement only where it is needed, a certificate exists that leaves room for all known losses of part C.** Still sampled, not rigorous (see "not covered").
- **Do not ask one uniform grid to be fine enough.** Losses are first order at a few special triangles (2/2/3.46, 14/14/28, 2/24/26) and small elsewhere. A corner (r, s, theta) belongs to exactly one triangle, so its budget is -Phi of that triangle
  without losses. Refine a pair of distance cells until its loss fits the budget.
- Certificate `cert/wB2.pt` (107 nodes, 33 kernels), trained against a what-if bound (`box/scaleT.py`: near losses x .5, far x .25). Box check (`box/check.sh`) without losses: **Phi <= -.7 on all triangles, 613,695 leaves, none unresolved**; -1.5 fails, at sides of about .001 (-1.44).
- Budgets against losses (`box/adapt.py`; margin .3 kept, a third of the budget per corner): random pairs in 36 regions all fit, mostly at levels 0-3 (level j: distance step 4 h0/2^j with h0 = .016 beyond 3, 512*2^j cells);
  pairs from the hardest triangles and at lattice distances fit at level <= 7. Only the pair (2, 2) failed, by the one-third rule; the nine triangles (2, 2, c) tried fit as a whole at level 6 (`box/tri3.py`).
- **Cost of C: about 270-410 CPU hours of big-integer products; 520-780 with crude constants** (distance errors doubled). `box/cost.sh`, `box/recount.py`, samples in `box/samples/`. About 9.3 million pairs of distance cells and 5-7e9 products, with the
  supremum of the losses over each cell (5 inner distances) and the cheapest step, rotation cells and bins for each pair; 8-bit digits in 28-bit slots; the lower number if neighboring cells share the main part, the higher if not. More than 700 random
  pairs, no failure. (`box/costsum.py` says 82: it assumes 3 products per level and 20-bit slots, both too few.) Two thirds of the cost: distances beyond 14. Assumes 100 microseconds per 40,000-bit product in Lean's kernel, linear in the length.
  Not included: digits, sums, comparisons, and the neighborhoods of special triangles, which random samples hardly hit (37 pairs from there, with suprema: 36 fit at level <= 6, the other is (2, 2), see above).
- **The bound was tested end to end** (`box/sound.py`): 96 pairs of cells, 793,200 comparisons with converged values of -v at random distances inside the cells and random angles: never below the true value. Rounding all strings outward to 8 bits adds .05-.11 per pair
  on average (6 bits: .2-.5, 4 bits: about 1-2). The strings themselves were still floating point, sampled with 4 x 4 points per tile.
- Uniform losses (T72) do not work: training stalls at +3.3.

Not covered by these numbers: exact enclosures of the digits, sides below .001, the budget at all pairs instead of samples. Included since today: angles between grid multiples (adds 30-70% to the loss).

Corrections to the notes below:
- The "room of -1.0 to -1.3 for tight clusters" was an error of the side term S(r), which was not converged below .05 (off by up to 2.6 at .001; `box/fixS.py` repairs it, `T72.pt.side.npz`). Exact values on clusters: -7.5 and lower. q needs no change:
  an LP with the bands resolved (`box/lpfine.py`) gains only .06 per triangle.
- Half of T70/T71's far loss came from taking maxima over only 512 angles; the products give all angles for free.
- Distance cells must have boundaries at the kinks |lattice length +- 2|.

## Results of 26 December
- **D (triangle check) is affordable**: branch and bound over all triangles with sides .001-56 (thin ones in coordinates (a, c, phi)): about 300,000 leaves for Phi_T <= -.5 or -.7, nothing unresolved (14 points: 1.27 million). `box/check.sh`.
- **The pair term for all pairs of distances and all angles comes from Gram products of Fourier modes** (`box/fastv.py`, about a minute, checked against 1M-sample sums: .005). `T40.pt` (`box/buildT.py`) replaces `T33.pt`; its raise is smaller by about .07.
- **Training on tables** (`box/train2.py`, no sampling noise): 40 seconds from `sur5` give a certificate `box/t0.pt` with Phi_T <= -.7 PROVED by the (floating point) branch and bound; `sur5` itself only reached about +.5.
- **C with digits** (mean of the indicator on a tile): every loss is a product of nonnegative digit strings, `PARTC.md`. About .3 per pair with 16 bins x 1024 cells and step .016, except for nearly coincident partners, distances < .3 and far ones,
  which need finer parameters.
- **Open (the decisive question): does a certificate exist against a T that includes these losses?** `box/buildR.py` -> `U.pt`, `box/fitT.py` -> `T60.pt`, then `box/train2.py T60.pt box/t0.pt ...` and `box/check.sh`.

### The losses against real sets (12:55 CET)
- `box/sets.py T.pt T40.pt`: value of the inequality with a given T on the worst known 15-point sets = the least max Phi that ANY certificate can reach with that T. T40 (no losses): -5.9 per triangle. T61 (losses, uniform grid step .016): -.1, so impossible.
- The worst sets are pieces of the hexagonal lattice (distances 2, 3.46, 4, 5.29, ...). Many boundaries coincide there, so losses are of first order (`box/latt2.py`): distance step 4.1, tiles 1.7 per triangle.
  Local step .004 and 32 x 2048 tiles: 1.8 in all. Hence `buildR.py` now refines the grid within .08 of lattice distances (2,696 distances, 3.6 million pairs) and gives T nodes there -> `U3.pt`.
- Far distances: T needs nodes every .25 beyond 14 (ridge at equal distances); the kernels get nodes beyond 10.
- Kernels with nodes at the lattice distances (`NODES=latt`) reach lower values: `box/t5.log`. The certificate must satisfy: (value on the sets) + (losses) + (what the kernels cannot do) < 0.
- Always run `sets.py` on a new T BEFORE training.

### T70, from the refined grid (13:40 CET)
- `box/families.py T70.pt`: room left without kernels, per triangle, on families of real sets: lattice pieces -4.3, chains -4.8 and lower, all others better, except tight clusters (diameter < .1): -1.0.
- Triangles with three long sides, equal, 60 degrees: up to +12.6, although no connected set consists of such triangles. Cause: a spike of U at equal distances and multiples of 60 degrees (width 1 degree, .2 in r - s), which T smears.
- Hence: `box/win.py` (finer tiles for |r - s| < .4 beyond 9, and below .12; writes minima into `U3.raw`), angle bins graded around 0, 60, 120, 180 degrees (`fitT.py`) -> `T71.pt`, training `box/t7.log`.

(The text below is the plan of 25 December; C's grid and costs there are superseded.)

---

## What exists
1. The inequality: G(X) <= 0 for every set that no copy of the packing covers (all partners credited; quadratics q in the counts M, N; `cert/q15.npz`).
2. A smooth upper bound T(r, s, theta) of the pair term -v: `T33.pt` (not in git, 160 MB; rebuild: `REP=10 ./py sur2.py build T33.pt`, about 80 minutes). Bilinear in (r, s) on 352 distances with double nodes at the kinks
   |lattice length +- 2|, 128 cosine modes, a raise for each pair of cells and each of 32 angle bins. The raise is a maximum over samples, not a bound.
3. The certificate `cert/sur5.pt` (33 semidefinite kernels, 50 distances) with Phi_T < 0 on all triangles tried: 5.2 million, concentrated at the kinks, then climbing: worst -0.05, median of the worst 6000: -0.92 (`stress.py`).
   This gives G > 0 for all 15-point sets, so sigma >= 15, once 2 and 3 are certified.

## What a proof needs
- **A. Theory in Lean**: the inequality with quadratics (area identity as in the 13 and 14 proofs, q <= [N >= 1] on integers), sum over triangles, sets of large diameter (as for 14: distances up to 56).
- **B. One-distance means** of M and N_s: tables as for 14.
- **C. Pair term below T.** Every partner on a grid of distances = a bit string in the rotation angle for each bin of the direction and each level s; one big-integer product gives the averages of a pair for all angles.
  Between grid points: bilinear interpolation is right up to second order, since the value is wrong only where the boundaries of BOTH partners pass inside the cell (`strips` in `cnt.cpp`, `tight.py`).
  Remainder per tight triangle, crude constant: cell radius .002: .10, .004: .38, .008: 1.2 (median). First-order bounds are not enough (.004: .93). The same product applied to boundary strips certifies the remainder.
- **D. Triangle check** Phi_T < 0 on boxes, as for 14 but with a function of two sides and an angle; T has 128 modes and steps in the angle.
- **E.** Certificate and T rounded to integers.

## Cost of C (estimate)
Radius .004 gives about 1,200-1,450 distances between .3 and 9, one million pairs, about 800 products of 40,000 bits each. Measured in Lean's kernel: at most 100 microseconds per product, so 22 CPU hours for the products alone; strings, sums and
comparisons not measured, perhaps several times that. Not estimated: distances below .3 (cells must shrink with the distance) and beyond 9 (coarser cells).

## Risks, in order
1. The margin: worst triangles have -0.05 to -0.5, and C, E and the boxes of D all use some. Retraining after each step recovers part of it. Levers: finer cells of T, better constant in the remainder, a new LP for q with the loss included.
2. D may need far more boxes than the 2 million for 14.
3. Small distances: T is steep in the angle there.

## Next steps
1. Exact strings: enclosures of the digits and of the distance error from the arc ends (design in `PARTC.md`), then the integer products for some tight and some typical pairs; real cost per pair in Lean's kernel.
2. All pairs instead of samples: total number of cells and products.
3. Then Lean (parts A, B, E as below).

16 points: this inequality fails (-373), so 16 needs another idea.
