# Dots and coins

Draw some dots on a table and cover them with equal coins that do not overlap. Naoki Inaba's puzzle of 2008 asks for a proof that any ten dots can be covered. What is the largest number for which this always works?

**[Status page: all current bounds, with links to the proofs](https://dbenbenn.github.io/dots-and-coins/)**

Each number below is the largest n such that every n points in the plane can be covered in the given way by open disks of radius 1.

| | the disks | at least | at most |
|---|---|---|---|
| σ<sub>lattice</sub> | the densest lattice packing, shifted | 12 | 17 |
| σ<sub>rotlat</sub> | the densest lattice packing, shifted and turned | 15 | 36 |
| σ | any disjoint disks (the coin puzzle) | 15 | 38 |
| σ̂ | any disks, every point in exactly one | 18 | 131 |

The status page says who proved each bound and which proofs are checked in Lean. The two bounds of 15 are proved in Lean with compiled computations (`native_decide`): sources in [sigma15](sigma15/) for σ and [sigma15-rotlat](sigma15-rotlat/) for σ<sub>rotlat</sub>. prove2.me does not accept such proofs, so the [statement for σ](https://prove2.me/theorems/a73b6454-91e7-5759-9cbc-95131211967c) is open there. Both bounds of 14 are fully checked there.

## Interactive pages

- [39 points that disjoint disks cannot cover](https://dbenbenn.github.io/dots-and-coins/disjoint.html), and an earlier set of [40 points](https://dbenbenn.github.io/dots-and-coins/forty.html)
- [37 points that no honeycomb of disks covers](https://dbenbenn.github.io/dots-and-coins/turned.html), although three disjoint disks do
- [132 points that cannot be covered exactly once](https://dbenbenn.github.io/dots-and-coins/exact.html)
- [The plane of shifts](https://dbenbenn.github.io/dots-and-coins/shifts.html): every way to shift the honeycomb, seen at once
- [Shortfall and excess](https://dbenbenn.github.io/dots-and-coins/shortfall.html): the idea behind the proof for 13 points
- [Fourteen points, 364 triangles](https://dbenbenn.github.io/dots-and-coins/triangles.html): the new idea in the proof for 14 points
- [Fifteen points: credit for every neighbor](https://dbenbenn.github.io/dots-and-coins/fifteen.html): what changed against the proof for 14 points, and why one honeycomb is enough
- [Sixteen points: what would it take?](https://dbenbenn.github.io/dots-and-coins/sixteen.html): notes from a numerical study of ways to reach 16; nothing proved (programs and report in `sixteen/`)

## Contents

- `docs/`: the pages above and their tests; `docs/publish.sh` runs the tests, pushes and waits until the pages are live
- `sigma15/`: the Lean proof of σ ≥ 15 with compiled computations, see [sigma15/README.md](sigma15/README.md)
- `sigma15-rotlat/`: the Lean proof that one shifted and turned honeycomb covers any 15 points, built on `sigma15/`, see [sigma15-rotlat/README.md](sigma15-rotlat/README.md)
- `search/`: the search programs that found these sets, and the sets as plain text files, see [search/README.md](search/README.md)

The paper on 13 points is in [thirteen-points](https://github.com/dbenbenn/thirteen-points).

By David Benbennick, using Claude, an AI model by Anthropic.

## License

[Apache License 2.0](LICENSE)
