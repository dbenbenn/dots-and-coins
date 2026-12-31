# The integer checker: design (26 December 2026)

Prototype with the same arithmetic: `exact/int/ck.py` (formulas), `ckpair.py` (one region), `truth.py` (its strings against brute force). Lean: `Sigma15/Num*.lean`.

## 1. One equation for everything
For a point y of the hexagon, a lattice point l and X = r e(alpha), X + l lies in the closed disk of radius |y| about y iff

    G = |X + l - y|^2 - |y|^2 = r^2 + |l|^2 - 2 y.l + 2 r e(alpha).(l - y)  <= 0.

`R`, `phi`, `hw` never appear in the numbers. With V = cross(e(alpha), l - y), dG/dalpha = 2 r V; V > 0 at the end of an arc, V < 0 at the start. Tests on a box (directions x, level y, distance z, all in [-1, 1]):
- **regular end**: alpha = alpha_0 + theta(x, y, z), alpha_0 a table angle, theta linear with 4 coefficients (hint). |G| <= tot and |2 r V| >= gamma nearby give |end - alpha| <= tot / gamma.
- **outside** at alpha: G > 0 with the sign of V; **inside** at alpha: G <= 0. Together they enclose both ends of an arc near a tangency, and lenses.
- **no arc**: | |l|^2 - 2 y.l - r^2 | >= 2 r q.

The error of the table of y enters with the factor 2 |X + l| <= 7, not with 2 (r + |l|), since |X + l| <= 2 q + sqrt G.

## 2. Number formats
- Scale S = 28 bits for lengths, cosines and radians. G is evaluated exactly at scale 5 S = 140 bits as a polynomial of degree 2 in x, y, z.
- **Packed polynomials**: x, y, z sit at lanes 7, 8, 10 of W = 160 bits; all products of degree 2 have different lanes (14 to 20), all of degree 3 or more vanish modulo M = 2^(21 W). So one `Nat.mul` and one `Nat.mod` multiply two truncated polynomials. Negative numbers are residues modulo M. Terms of degree 3 and more are bounded by e1 t + e2 t^2 + e3 t^3, t = sum of |theta|.
- Positions: turn TU = NA * step, step = round(2 pi 2^40 / NA), NA = 3072 table angles; tile T = TU / n. theta counts 2^12 units. Positions are natural numbers (one turn is added).
- **Strings**: residues modulo B^n - 1, lane i = tile i; whole turns wrap by themselves, a product is a cyclic correlation. Signs are residues.
- **Lane operations** (sum of |coefficients|, max, min): all from one function, `monus` (lanewise a - b, cut at 0: six operations). One lemma.
- Rounding: every error is rounded up into the deviation of its unit; nodes are rounded freely, by one unit that the deviation pays.

## 3. Units
Node strings and errors are sums of units, each proved by `tails_dec` (the error of the part after *and before* a grid angle; the first prototype forgot the second and lost .8 in a digit):
- **end** b + p x + q y + v z +- kappa: tail L(u) = (u + P)^2 / (4 P), P = max(|p|, |q|); the other slope costs min^2 / (12 P), the chord in z costs min(v / 2, v^2 / (4 P)); both are one-sided and centered. dl = kappa + half of these at the grid angles inside, rs = kappa.
- **crude** interval, start in [s-, s+], end in [e-, e+]: tails halfway between the extremes.
- **canceled pair**: if the arcs of two neighbors meet, end of A and start of B drop out of disks minus lenses.
- later: gap at a vertex, tangent arc in closed form, crude units on pieces of the box.

## 4. Statement
`check = true` for a block of cells and a table T gives, for all distances in the cells and all angles, `-(kappa * Vterm) <= T`, T bilinear in the two distances and linear between grid angles. This is `Cell.pair_cell` with `Adm`; its right side is bilinear in (p, p') and linear in g on an angle cell (the covariance term does not depend on them), so T is compared at the 8 corners. The node k of T serves the angle cells k - 1 and k. That is the form of `Facts.pair`. Areas: a full bin has area (hi - lo)(u1 - u0) / (2 sqrt 3), a rational multiple of pi / sqrt 3 like the disk; cut bins need tangents and an additive error.

## 5. Order of work
1. One far pair, N N' only, f = 4, n = 128, 4 bins; bins cut by the hexagon and D get the trivial string (rs = 1). 2. Cut bands. 3. Better units (gap, tangent arc, pieces). 4. D strings, products with D. 5. First cell, one-partner bound.

## 6. What was built (sections 3 to 5 are the first plan; this is the state)
**A region** is a set S of triples (direction, level, position) with a law; a **bin** is an exact mixture of pieces, D = M - N is formed after mixing (`S4.diff`).
- **Pieces** (`NumColS`, `NumCol`, generator `gen_col.py`): the bin is an exact disjoint union of pieces in columns of directions, each column a stack of levels. Kind 0: full; 1: up to the edge of the hexagon; 2: "blob", only a small box and the area are known. Weights are areas / 2^16.
- **Mixture** (`NumSharp`, `mixC`, `sharp`): lanes that are exact (0 or 1, no error) stay exact, because a tiny error costs through a square root later. The error of the weights is charged lane by lane, min(e, eta min(hi, T - lo)).
- **Units** (`NumU`, `region2`): regular end; tangent arc in closed form (`tanIn`); gap or small lens at a vertex (`ugap`); crude interval; no arc. The generator (`gen2.py`, `ck2.py`) chooses the cheapest description that Lean's test accepts.
- **Stored strings.** One string is one number: 64 bits per tile, m0 and m1 (13 bits), dl and rs (19 bits), unit 1/4096 tile. It is computed once per cell and bin, in the cell file; pair files contain products only.
- **Pair** (`NumPair`, `NumGrid`): one direction of rotation, nine large products per product of the rule: 4 corners, dl gr0, rs up, up rs, gr (va + dl), w wt. The table T (4 corners, one value per node) is checked in the same evaluation.
- **The bound is not symmetric in the two cells.** Take the smaller distance as the first one when it is small: (4.07, .18) loses 3.6 instead of 4.8, (9.32, .12) 4.8 instead of 6.0 (n = 512, 16 bins, 2 sub-bands, step .25). `Avg.Vterm_swap` gives the other order.

**Files** (generated by `exact/int/files.py`, folder `Solutions/Sigma15/Ex`, not in git; call `./py exact/int/files.py` with the arguments below, the environment UH, SR must be the same throughout)
| Kind | Call | Theorem |
|---|---|---|
| grid | `bins nu ns` | `hBs` (the bins are what they say), `vol` |
| cell | `cell NAME r0 r1 n nu ns DB` | `ok : CellS ...`: strings N in all bins, D in the bands below DB |
| set | `set NAME n nu ns DBx DBy far\|all` | `hS`: rounded coefficients of the rule |
| pairs | `pair NAME SET X,.. Y,..` | `pair_X_Y : PairB ...`, one per pair |
| one partner | `set1 NAME n nu ns DB`, `one NAME SET1 X,..` | `one_X : OneB ...` |

n must divide 3072 STEP with STEP odd, so powers of two up to 1024. A build of a grid file must be finished before two cell files on it are started.

**Test programs**: `loss2.py` (loss by term, without Lean; agrees with Lean to 3 %), `cmptab.py` (Lean's table against the main part), `lossdec.py` (which bins lose), `test_reg.py` (does Lean accept the hints of every piece), brute force with `truth.py`.

## 7. Rectangles of distances (`NumBlkS`, `NumBlk`, `files.py block`)
T is given on a rectangle [R, R + 256 u] x [S, S + 256 v] (unit 2^-28) by four packed numbers, one lane of 64 bits per grid angle, unit 2^16 times that of a pair, below 2^46. The cells cover the sides and end at multiples of u and v; the kernel interpolates the four corner tables of every pair with integer weights (sum 2^16, exact).
`block_file` : `BlockB` has T bilinear in the distances and linear between the n grid angles. A table with fewer angle nodes is a term that fills the lanes by interpolation. Example `GB`: 4 x 4 far cells, one theorem, 1.9 s.
