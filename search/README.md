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
They found none. The 40 and 39 points on the status page came from a later search with freely moving points, whose programs are not here yet. `prove.py` needs Bundo and Nakai's verifier (doi:10.5281/zenodo.24749021; set `DISK_VERIFIER`).

Requirements: Python 3 with numpy, scipy and numba (`translates`, `boxes`); numpy, wgpu and highspy, a GPU, and a C++ compiler for `ec.cpp` (`g++ -O3 -march=native -o ec ec.cpp`) (`exact-covers`, `disjoint-covers`).
