import Solutions.Sigma15.Defs
import Solutions.Sigma15.TriQ
/-!
# Triangles: what the tables have to satisfy

`Dat.OK`: the tables `D` bound the functions of `Facts.tri`. Part 1 (`TriA`..) shows `Facts.tri` from it and the runs of the program,
part 2 (`TriK`..) shows it for tables computed from a certificate and tables of `S` and `T`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Tri
open SigmaFourteen

/-- a node -/
def Dat.x (D : Dat) (i : ℕ) : ℝ := (D.X[i]! : ℝ) / 2 ^ 28
/-- a table entry -/
def Dat.f (D : Dat) (i j t : ℕ) : ℝ := ((D.F[pid i j]!)[t]! : ℝ)
/-- the bilinear interpolation of the table at the angle `t`; `a`, `b` in `[0, 1]` are the places in the cells `i`, `j` -/
def Dat.bil (D : Dat) (i j t : ℕ) (a b : ℝ) : ℝ :=
  (1 - a) * (1 - b) * D.f i j t + (1 - a) * b * D.f i (j + 1) t + a * (1 - b) * D.f (i + 1) j t + a * b * D.f (i + 1) (j + 1) t
/-- a cell: point at the place `a` -/
def Dat.at (D : Dat) (i : ℕ) (a : ℝ) : ℝ := (1 - a) * D.x i + a * D.x (i + 1)
/-- a part of a cell is meaningful -/
def Iv.good (I : Iv) (m : ℕ) : Prop := I.i + 1 < m ∧ I.l ≤ 12 ∧ I.j < 2 ^ I.l
/-- the place in the cell of the point at the place `s` of a part -/
def Iv.pl (I : Iv) (s : ℝ) : ℝ := (I.j + s) / 2 ^ I.l
/-- the function of a corner -/
def cornerF (c : PartB.Cert) (T : ℝ → ℝ → ℝ → ℝ) (p q θ : ℝ) : ℝ := c.P p q (Real.cos θ) + T p q θ / 2
/-- the function of a side -/
def sideF (n : ℕ) (c : PartB.Cert) (S : ℝ → ℝ) (r : ℝ) : ℝ := (S r + c.dg r) / (n - 2)

/-- **The tables are bounds.** -/
structure Dat.OK (D : Dat) (n : ℕ) (c : PartB.Cert) (C0 : ℝ) (S : ℝ → ℝ) (T : ℝ → ℝ → ℝ → ℝ) : Prop where
  size : 3 ≤ D.m
  zero : D.X[0]! = 0
  mono : ∀ i, i + 1 < D.m → D.X[i]! < D.X[i + 1]!
  /-- all nodes are at most `64` -/
  small : ∀ i, i < D.m → D.X[i]! ≤ 2 ^ 34
  top : (4 * (n - 1) : ℝ) ≤ D.x (D.m - 1)
  cosU : ∀ t : ℕ, t ≤ 1024 → 2 ^ 20 * (1 - Real.cos (t * Real.pi / 1024)) ≤ D.C[t]!
  cosL : ∀ t : ℕ, t ≤ 1024 → (D.C[t]! : ℝ) - 1 ≤ 2 ^ 20 * (1 - Real.cos (t * Real.pi / 1024))
  cosT : ∀ t : ℕ, t ≤ 1024 → D.C[t]! ≤ 2 ^ 21
  blocks : ∀ i j t, i < D.m → j < D.m → t < 1024 → (D.F[pid i j]!)[t]! ≤ (D.G[pid i j]!)[t / 16]!
  /-- a corner: at distances `p ≥ q` in two parts, between the angles `t` and `t + 1` -/
  corner : ∀ (I J : Iv), I.good D.m → J.good D.m → J.i ≤ I.i → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ t0 t t1 : ℕ, t0 ≤ t → t < t1 → t1 ≤ 1024 →
    ∀ g ∈ Set.Icc (0 : ℝ) 1, 0 < D.at J.i (J.pl s') → D.at J.i (J.pl s') ≤ D.at I.i (I.pl s) →
    2 ^ 16 * cornerF c T (D.at I.i (I.pl s)) (D.at J.i (J.pl s')) ((t + g) * Real.pi / 1024) + 2 ^ 26 ≤
      (1 - g) * D.bil I.i J.i t (I.pl s) (J.pl s') + g * D.bil I.i J.i (t + 1) (I.pl s) (J.pl s') + D.Z I.i I.l I.j J.i J.l J.j t0 t1
  /-- a side in a part of a cell -/
  side : ∀ I : Iv, I.good D.m → ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < D.at I.i (I.pl s) →
    2 ^ 16 * sideF n c S (D.at I.i (I.pl s)) + 2 ^ 26 ≤
      (1 - s) * ((D.M[I.i]!)[2 * (2 ^ I.l + I.j)]! : ℝ) + s * ((D.M[I.i]!)[2 * (2 ^ I.l + I.j) + 1]! : ℝ)
  /-- below the first positive node nothing changes -/
  clampP : ∀ m r p, 0 < p → c.φ m r p = c.φ m r (max p (D.x 1))
  clampS : ∀ p, 0 < p → S p = S (max p (D.x 1))
  clampT : ∀ p q θ, 0 < q → q ≤ p → T p q θ = T (max p (D.x 1)) (max q (D.x 1)) θ
  /-- a sum of at most `D.T` is good -/
  sum : (D.T : ℝ) < 3 * 2 ^ 56 + 2 ^ 40 * (6 * 1024 - 3 * (C0 + c.C) / ((n - 1) * (n - 2)))
end SigmaFifteen.Tri
