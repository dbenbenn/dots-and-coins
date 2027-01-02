# Final majorants (P side, maj/)

Output: `~/.cache/rotlatM/out/wd-K-<z>.txt` (first line P0 = constant + eps in units 2^-30, then `a b m C D`) and `pair-K-<z>.txt`,
one file per node; tables `out/NAME.table` (per node: loss of the mean, allowed, sup of the scan at r, φ, left, eps, largest H − P found, margin).
Fits: `~/.cache/rotlatM/final/NAME.npz` (a, z, mean, left, allowed, p, g, Q, M); `NAME-v.npz` fresh verification.

## Pipeline

1. `polish.py K z0 z1 out rounds sweeps big`: dual ascent over the grids (108² x, 30 ψ + extra slices x, y, u, w), softmax tilt against the
   sup of the scan, pool of single violating points (Gram matrix, Gauss–Seidel in `libgs.so`). (16,48) waves where the room is above `big`.
2. `repair.py K in.npz z0 z1 out.npz rounds sweeps n keep [fix]`: warm start, no tilt; every round also `verify.py`'s dense search and,
   within .03 of z = 2, the doubly singular seeds (`singular.seeds2`). fix = L/R/1 freezes end nodes. At node z = 2 a fixed pool point
   (x on the lattice, ψ = 0): P ≥ 23.4 (J), 5.9 (E), part C's box level 24 / 6.5 minus eps.
3. `bump.py`: nonnegative group-invariant Gaussian bump (std .02 in x, .05 in ψ, m ≡ 0 mod 6) at the lattice points, ψ ≡ 0 mod 60°,
   height per node from a ring scan next to the double points; mean 8.8e-5 per unit height. Nonnegative, so safe at shared nodes.
4. `final.sh K NAME...`: `export.py` (reserve .05, .04 where left < .95), `symck.sh` (C/symwd.py changes nothing = symOK),
   `singular.py` (x, x − w → lattice, 72 directions, ρ 1e-6..2e-2, brute force), `verify.py` (fresh seed), `check.py` (integer files).
   `margins.py NAME`: margin per cell = min eps − largest H − P (fit search, verification; take the singular scan into account by hand).

## Lessons (1 January 2027)

- Random search misses narrow peaks of H (basin .005–.01; part D's E5 point, gap .82 > eps). `verify.py`: fine grid 216² × 52 ψ at
  t = 0, ½, 1 per cell, best 1500 refined by local moves; about 36 s per E cell with 4 threads, about 3× for J.
- Next to W (w → (2,0)) E has features |w − (2,0)|/25 wide in ψ out to |w − (2,0)| ≈ .05: slices 'w' (ψ = 0, .004, …, .024; each the
  largest H over ±2e-3 on a ψ grid with steps |w − (2,0)|/40), brute force within 1e-3 of W (hcell is good beyond: checked). W itself is
  excluded (PrB hypotheses: x, w, x − w off the lattice); at node 2 the slice ψ = 0 holds the limits from every direction of (ψ, z).
- hcell is far too large when w is within ~3e-4 of the lattice (16.1 instead of 8.25); use `Hs` (min with brute force) for every H next
  to the singular set, also in scans.
- Never freeze a node in both stretches that share it.
- A frozen node gives Gram diagonal 0 to the points only it can move (t = 0 or 1 next to it); Gauss–Seidel then breaks. `Pool.add`
  drops those points.
- J1b has a cliff of H at z .43–.445 (from −8 to 0 within .002 in x). The waves cannot follow it, so P ≥ H is out of reach there: the
  multipliers grow to ~3e4 and the pool empties. Env `SL=s` makes all targets H − s (pool and grids), which is enough when the room is
  large (J1b: room ≈ 1.65, SL = 1 → margin ≈ .6 minus the residual).
- Shared nodes: the file of a shared node must use the smaller allowance of its two cells; export the owner's file and keep it with
  `SKIP="z ..."` when the other stretch is exported (J1a owns .425).
- Checker loss at the triple corners (x → lattice, ψ → 0, z → 2): the checker bounds two terms of the same direction by their worst
  cases separately (≈ 4). `bumpto.py K heights.txt out.npz fits...` raises P + eps to target + SPARE (1.5) over boxes around the corners
  with bump.py's nonnegative kernel; `price.py` gives the cost first (≤ .007 of eps for heights up to 24). J3h2 → out-J3h.

## Final state (1 January 2027, 17:00)

Fits in `~/.cache/rotlatM/final/` (bosgame; E6f, E8-r, J1b3-r, J1w-r also on beelink). Exported files in `~/.cache/rotlatM/out/` unless noted.
Margin per cell = eps − largest violation (fit search, dense verification, singular scan).

| stretch | z range | fit → files | margins (min) |
|---|---|---|---|
| J1a | .3212498–.425 | J1a2-r → out (node .425: sha b8327024…, J1a's) | .94–3.33 |
| J1b | .425–.45 | J1w-r (nodes .43–.445; window repair, SL = 1) | .64 .67 .58 .60 1.47 |
| J1b | .45–.5281252 | J1b3-r | 1.53–2.87 |
| J2 | 1.4466375–1.5293752 | J2-r | ≥ .315 ([1.4775, 1.48]) |
| J3 | 1.9976248–2.0140003 | J3c-r + J3w-r (1.9995, 1.9998) → out; J3h2 (corner raise) → out-J3h | ≥ .39 (J3h) |
| E1–E5, E7 | see tables out/E*-r.table | E*-r | E5 .53, E2 .63, E3 .75, E4 .82, E1 .64, E7 .57 |
| E6 | 1.9989998–2.0130002 | E6f | ≥ .28 ([2, 2.0005]) |
| E8 | 2.0139998–2.0250002 | E8-r | ≥ .46 |

Near z = 2 (merges asked by the coordinator; `merge.py`, `out-M/`, `out-Er/`, `out-J3r/`):
- J merged cells (J3h nodes): [1.99998, 2.0005] .485, [1.99995, 2.0005] .481, [1.9999, 2.0005] .455 (all ≥ .45 on the W slices);
  [1.9998, 1.99995] .297 and [1.9998, 1.99998] .062 (interior peaks at z ≈ 1.9999), [1.9998, 2.0005] rejected by part C.
- E merged [1.99998, 2.0005]: needs the ridge (the W limits from z > 2 are up to 4 above P + eps at z = 2 otherwise).
  `deficit2.py` (need from the 'w' envelopes at several z) + `ridge.py` (nonnegative x-dependent ridge, group sum of r(x) k(psi)):
  E6r3 → out-Er/ME3-1.99998-2.0005, mean +.0195, eps .653 / .706, dense ≥ .454, W slices ≥ .52. Node 2.0005 = out's file.
  The neighbor cell [1.99995, 1.99998] with the ridged 1.99998: margin ≥ .653 − .214 = .439.
- J room ridge (x-independent, `ridge2.py`) at 1.9995, 1.9998, 2.0005, 2.001: A (h .3, psi ≤ .033, mean .040), B (h .3, psi ≤ .0675,
  mean .071), B5 (h .5, mean .119). Part C: J79 45.1 / 31.9 / 29.3 h (J3h / A / B).

## Lessons (continued)

- The W direction limits need many directions: 25 in [0, pi] missed a peak at theta = .07 (−.675 instead of .630). The 'w' slices at
  z = 2 ± 1e-6, 1e-5 (fine psi grid, all slopes) are the safe data; `wcheck.py` compares them with P + eps in any fit, `bruteW.py` checks
  a flagged grid point by brute force (the ±2e-3 window of a slice gives false alarms next to nodes where P moves fast in psi).
- A merged cell across z = 2 loses the node that carried the W limits; check it with wcheck at z on both sides, not only the dense grid.

## Final sets near z = 2 (18:30)

- `~/.cache/rotlatM/out-J3final/` (J3, node 2 dropped, merged cell [1.99998, 2.0005]; `finj3.sh`, `final3.py`): J3h2 nodes, B5 ridge
  (h .5, psi <= .0675, mean .119) at 1.9995, 1.9998, 2.0005, 2.001, MJ's 1.99998. Margins 2.43 1.80 1.41 .341 .39 .367 .39 .443 .477 .609 .84
  1.03 1.12 .85 1.20 1.19 1.53 1.30 1.68 2.02 2.25 2.39 2.58 2.79 2.93 3.06 3.07; check.py ≥ .535; SHA256SUMS there.
- `~/.cache/rotlatM/out-Efinal/` (E6, node 2 dropped; `efin.sh`): out's nodes, Ei (full W ridge of ME3 at 1.9998, 1.9999, 1.99995: no steep
  step in z next to W, part C's E35 exploded with a ridge at one end only), ME3's 1.99998. Margins .67 .71 .58 .53 .45 .44 then E6f's
  .54 … .91; check.py ≥ .570.
- Lesson: a node-local raise (ridge) must fade over several nodes; a jump between neighbors makes boxes that reach past the cell expensive.
