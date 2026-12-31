import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.ENat.Lattice

/-!
# Covering finite point sets by unit disks (Bundo–Nakai)

Definitions from S. Bundo and T. Nakai, *Improved Bounds for Two Unit Disk Covering Problems*
(arXiv:2612.13642v1): coverings by pairwise disjoint open unit disks and exact covers (§2, p. 3),
the numbers `σ` and `σ̂` (§2, p. 3), the 43-point set `P` (§3.1, p. 3), the 138-point set `P̂`
(§3.2, p. 6), the triangular lattice `Λ` and the packing `S` (§4, p. 7; §4.1, p. 7), generalized
boundary points (§4.2, p. 11), the eighteen points of Appendix C (p. 20), splits of a lattice cell
among disks (§3.1, p. 3; Appendix A.2, p. 18), and lattice patterns (§3.2, p. 5; Appendix B, p. 19).
-/

noncomputable section

namespace BundoNakai

open Metric

/-- The plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The point `(x, y)` of the plane. -/
def pt (x y : ℝ) : Plane := !₂[x, y]

/-- §2, p. 3: a finite set `X` can be covered by pairwise disjoint unit disks if there are finitely
many pairwise disjoint open unit disks whose union contains `X` (the disks are given by their
centers). -/
def CoverableByDisjointUnitDisks (X : Finset Plane) : Prop :=
  ∃ C : Finset Plane, (C : Set Plane).PairwiseDisjoint (fun c => ball c 1) ∧
    ∀ x ∈ X, ∃ c ∈ C, x ∈ ball c 1

/-- §2, p. 3: an exact cover of `X` is a finite family of open unit disks such that every point of
`X` lies in exactly one of them (the disks are given by their centers). -/
def HasExactCover (X : Finset Plane) : Prop :=
  ∃ C : Finset Plane, ∀ x ∈ X, ∃! c, c ∈ C ∧ x ∈ ball c 1

/-- §2, p. 3: `σ`, the largest `n` such that every `n`-point set can be covered by pairwise disjoint
unit disks, taken as a supremum in `ℕ∞`. -/
def sigma : ℕ∞ :=
  sSup {k : ℕ∞ | ∃ n : ℕ, k = n ∧
    ∀ X : Finset Plane, X.card = n → CoverableByDisjointUnitDisks X}

/-- §2, p. 3: `σ̂`, the largest `n` such that every `n`-point set admits an exact cover, taken as
a supremum in `ℕ∞`. -/
def sigmaHat : ℕ∞ :=
  sSup {k : ℕ∞ | ∃ n : ℕ, k = n ∧ ∀ X : Finset Plane, X.card = n → HasExactCover X}

open Classical in
/-- §3.1, p. 3: the set `P`. The array of square-lattice points with three rows, nine columns and
spacing `a = 1/4` is placed as `{(j/4, i/4) : -4 ≤ j ≤ 4, -1 ≤ i ≤ 1}`; the point added at
perpendicular distance `a` outward from the midpoint of two adjacent points of the top or bottom
row is `((2j + 1)/8, ±1/2)` for `-4 ≤ j ≤ 3`. -/
def P43 : Finset Plane :=
  ((Finset.Icc (-4 : ℤ) 4 ×ˢ Finset.Icc (-1 : ℤ) 1).image
      fun ji => pt ((ji.1 : ℝ) / 4) ((ji.2 : ℝ) / 4)) ∪
    ((Finset.Ico (-4 : ℤ) 4 ×ˢ ({-1, 1} : Finset ℤ)).image
      fun js => pt ((2 * (js.1 : ℝ) + 1) / 8) ((js.2 : ℝ) / 2))

/-- §3.2, p. 5: the spacing `ŝ = √(2/85)`. -/
def sHat : ℝ := Real.sqrt (2 / 85)

open Classical in
/-- §3.2, p. 6: the set `P̂`. The `10 × 17` square-lattice array of spacing `ŝ` is placed as
`{(ŝ j, ŝ i) : 0 ≤ j ≤ 16, 0 ≤ i ≤ 9}` (rows `i`, columns `j`); from each of the top two and bottom
two rows (`i ∈ {0, 1, 8, 9}`) every second point is removed, keeping both endpoints (the points
with `j` odd are removed). -/
def P138 : Finset Plane :=
  ((Finset.range 17 ×ˢ Finset.range 10).filter
      fun ji => (2 ≤ ji.2 ∧ ji.2 ≤ 7) ∨ Even ji.1).image
    fun ji => pt (sHat * ji.1) (sHat * ji.2)

/-- §4, p. 7: the triangular lattice `Λ = ℤe₁ + ℤe₂` with `e₁ = (2, 0)` and `e₂ = (1, √3)`. -/
def hexLattice : Set Plane :=
  {p | ∃ i j : ℤ, p = pt (2 * i + j) (Real.sqrt 3 * j)}

/-- §4.1, p. 7: `S`, the union of the open unit disks centered at the points of `Λ` (the densest
lattice packing of unit disks). -/
def densestPacking : Set Plane :=
  ⋃ l ∈ hexLattice, ball l 1

/-- §4.2, p. 11: a point `p` of a finite set `X` is a generalized boundary point if some open unit
disk contains `p` and no other point of `X`. -/
def IsGeneralizedBoundaryPoint (X : Finset Plane) (p : Plane) : Prop :=
  p ∈ X ∧ ∃ c : Plane, ∀ x ∈ X, x ∈ ball c 1 ↔ x = p

open Classical in
/-- Appendix C, p. 20: the points `t = (x, √3 y)/1000`, where `(x, y)` runs over the pairs
obtained by choosing the signs independently in `(±709, 0)`, `(0, ±397)`, `(0, ±460)`,
`(±305, ±156)`, `(±936, ±292)`, `(±554, ±405)`. -/
def appendixCPoints : Finset Plane :=
  ((({(709, 0), (0, 397), (0, 460), (305, 156), (936, 292), (554, 405)} : Finset (ℤ × ℤ)) ×ˢ
      (({1, -1} : Finset ℤ) ×ˢ ({1, -1} : Finset ℤ))).image
    fun q => pt (((q.2.1 * q.1.1 : ℤ) : ℝ) / 1000) (Real.sqrt 3 * ((q.2.2 * q.1.2 : ℤ) : ℝ) / 1000))

/-- The rotation of the plane by a quarter turn counterclockwise, `(x, y) ↦ (-y, x)`. -/
def rot90 (u : Plane) : Plane := pt (-(u 1)) (u 0)

/-- The four vertices of the square with vertex `o`, side `t` and first side along the unit vector
`u`: `o`, `o + t u`, `o + t u + t u⊥`, `o + t u⊥`, with `u⊥` the quarter turn of `u`. -/
def squareVertices (o u : Plane) (t : ℝ) : Finset Plane :=
  {o, o + t • u, o + t • u + t • rot90 u, o + t • rot90 u}

/-- §3.1, p. 3 and Appendix A.2, p. 18: the four vertices `V` are split among three pairwise
disjoint unit disks: three pairwise disjoint open unit disks, each containing a point of `V`, whose
union contains `V`. -/
def SplitAmongThreeDisjointUnitDisks (V : Finset Plane) : Prop :=
  ∃ c : Fin 3 → Plane, (∀ i j, i ≠ j → Disjoint (ball (c i) 1) (ball (c j) 1)) ∧
    (∀ v ∈ V, ∃ i, v ∈ ball (c i) 1) ∧ ∀ i, ∃ v ∈ V, v ∈ ball (c i) 1

/-- §3.1, p. 3 and Appendix A.2, p. 18: the parallelogram `p₁p₂p₃p₄` formed by two adjacent added
points `p₁, p₂` of the 43-point configuration at spacing `a` and the two adjacent points `p₄, p₃` of
the next row, placed with vertex `p₁ = o` and side `p₁p₂` along the unit vector `u`:
`p₂ = p₁ + a u`, `p₄ = p₁ + (a/2) u - a u⊥`, `p₃ = p₂ + (a/2) u - a u⊥`. Index `0, 1, 2, 3` is
`p₁, p₂, p₃, p₄`. -/
def parallelogramVertices (o u : Plane) (a : ℝ) : Fin 4 → Plane :=
  ![o, o + a • u, o + (3 * a / 2) • u - a • rot90 u, o + (a / 2) • u - a • rot90 u]

/-- §3.2, p. 5: the square lattice `aℤ²` of spacing `a`. -/
def squareLattice (a : ℝ) : Set Plane :=
  {p | ∃ i j : ℤ, p = pt (a * i) (a * j)}

/-- §3.2, p. 5 and Appendix B, p. 19: the four vertices of the cell `[0, a]²` of the square lattice
of spacing `a`. -/
def cellVertices (a : ℝ) : Finset Plane :=
  {pt 0 0, pt a 0, pt a a, pt 0 a}

/-- §3.2, p. 5 and Appendix B, p. 19: the four vertices of the cell `[0, a]²` can be split among
three or more open unit disks with pairwise disjoint patterns, the pattern of a disk being the set
of points of `aℤ²` it contains: at least three disks, each containing a vertex of the cell, whose
union contains the four vertices, with pairwise disjoint patterns. -/
def CellSplitWithDisjointPatterns (a : ℝ) : Prop :=
  ∃ C : Finset Plane, 3 ≤ C.card ∧
    (∀ v ∈ cellVertices a, ∃ c ∈ C, v ∈ ball c 1) ∧
    (∀ c ∈ C, ∃ v ∈ cellVertices a, v ∈ ball c 1) ∧
    (C : Set Plane).Pairwise fun c d => Disjoint (ball c 1 ∩ squareLattice a) (ball d 1 ∩ squareLattice a)

end BundoNakai
