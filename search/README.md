# Search programs

Exploratory programs. The bounds and proofs are on the [status page](https://dbenbenn.github.io/dots-and-coins/). Λ = Z(2,0) + Z(1,√3) is the lattice of the densest packing of unit disks.

**`translates/`: how many points does a packing in a fixed orientation cover?** f(X) is the smallest, over all shifts, of the largest distance of a point of X from its nearest disk center; some shift covers X iff f(X) < 1. `hop.py` maximizes f by
basin hopping. `best.json` has the best sets found:

| n | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---|---|---|---|---|---|---|
| largest f found | 0.964943 | 0.984259 | 0.992594 | 0.993028 | 0.994664 | 0.998077 | 1.00116 |

So, numerically, every 17 points are covered by some shift, without rotating: an [open conjecture](https://prove2.me/theorems/235308b6-3047-51d2-b6e0-d7a9b9b26fd7).

**`boxes/`: a rigorous version of the same question** by branch and bound over boxes of configurations (`bnb4.py`). It works for small n and grows too fast to reach 13; `NOTES.md` has the measurements.

**`exact-covers/`: small sets with no exact cover** (every point in exactly one unit disk, disks may overlap). A set has no exact cover iff it meets, for every disk family, the points covered 0 or ≥ 2 times. `gpu.py` finds disk families by annealing on the GPU, `trim.py` deletes points as
long as none is found, `prove.py` (with `ec.cpp`) decides exactly. `set132.json`: 132 points of the triangular lattice of spacing 1/7 with no exact cover, so σ̂ ≤ 131 ([proved in Lean](https://prove2.me/theorems/0f4c549a-3606-5c13-b562-56bffe7d1035)).

**`disjoint-covers/`: small sets that disjoint unit disks cannot cover** (these programs look for sets of 42 points, starting from the 43 of Bundo and Nakai). `sig.py` is the GPU annealing for disjoint disks, `sihs.py` finds the smallest set with a given symmetry in a window by integer programming, `ssweep.py` runs over many lattices.
They found none; `free-points/` below did. `prove.py` needs Bundo and Nakai's verifier (doi:10.5281/zenodo.24749021; set `DISK_VERIFIER`), or [our modified version](https://github.com/dbenbenn/disjoint-disk-verifier), which finds covers faster. Both are under GPL-3, so they are not in this repository.

**`free-points/`: the search that found 41, 40 and 39 points that disjoint unit disks cannot cover.** Here the points move freely. For a point set Q, r(Q) is the smallest, over all families of disjoint unit disks, of the largest distance of a point to its nearest
disk center; Q cannot be covered iff r(Q) ≥ 1. `chain.cpp` moves the points by linear programs to make r large and uses annealing to look for covers it has missed. Bundo and Nakai's exact verifier has the last word: a cover it finds joins the search, and a set it proves uncoverable loses a point.
- `bb.cpp`: our own exact proof that a set cannot be covered, independent of that verifier. A few seconds for each set in `sets/`.
- `verify.py`: the verifier's verdict on a file, and how much larger the disks could be.
- `sets/39.txt`, `40.txt`, `41.txt`: the points, "x y" per line, in units of the disk radius. The 39 and 40 points are the sets proved in Lean.
- With 14 workers, 38 points leveled off at r ≈ 0.9995 after about 6 hours. That is no proof that 38 points can always be covered.

**`turned-packing/`: small sets that no shifted and turned copy of the densest packing covers.** The same idea, but simpler, since a copy has only three parameters. `free.cpp` found the 37 points (10 workers, 2 hours). `shapes.cpp` starts from many other shapes, with or without symmetry, and got no lower than 38 (14 workers, 3 hours).
- `check.cpp` decides by branch and bound over all copies, in floating point with a margin; `poses.py` is an independent numerical look. The 37 points also have an [exact proof in Lean](https://prove2.me/theorems/8469c9b1-764a-5f55-8fdf-a64989c35fbb).
- `sets/37.txt`: the points, rounded to 12 digits. `sets/37-grid.txt` has them exactly: "a b" stands for (a, √3 b)/2048.

To try them, with [HiGHS](https://highs.dev) installed in `$HIGHS`:

```sh
cd free-points
g++ -O3 -march=native -std=c++20 -o bb bb.cpp
./bb sets/39.txt
g++ -O3 -march=native -std=c++20 -o chain chain.cpp -I$HIGHS/include/highs -L$HIGHS/lib -lhighs
export DISK_VERIFIER=/path/to/disjoint_unit_disk_cover
export DUDC_BUDGET=100000   # used only by our modified verifier
for seed in 1 2 3 4; do ./chain $seed 38 1 log$seed.jsonl > out$seed.txt & done; wait   # one hour; proved sets appear in best/
```

In our test, one `chain` worker went from a fresh start to a proved 41-point set in two and a half minutes.

Requirements: Python 3 with numpy, scipy and numba (`translates`, `boxes`); numpy, wgpu and highspy, a GPU, and a C++ compiler for `ec.cpp` (`g++ -O3 -march=native -o ec ec.cpp`) (`exact-covers`, `disjoint-covers`). `free-points` and `turned-packing` need a C++20 compiler and HiGHS, and numpy and scipy for `poses.py`.
