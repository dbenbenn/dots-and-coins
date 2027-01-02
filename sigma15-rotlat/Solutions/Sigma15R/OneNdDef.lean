import Solutions.Sigma15R.OneIf
/-! # One far partner: what the constants of an interval of directions mean

An interval of `t = j / 3072`: `t₀ = j₀ / 3072`, `t₁ = j₁ / 3072`, `t(u) = t₀ + u (t₁ - t₀)`, `w(t) = 1 + 3 t²`. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFifteen

/-- the place `u ∈ [0, 1]` of the interval -/
def tAt (n : Nd) (u : ℝ) : ℝ := ((n.j0.z : ℝ) + u * (n.j1.z - n.j0.z)) / 3072
/-- linear interpolation of two end values -/
def lin (a b u : ℝ) : ℝ := (1 - u) * a + u * b

/-- **the facts of the constants of an interval** -/
structure NdOK (n : Nd) : Prop where
  j0 : 0 ≤ n.j0.z
  j01 : n.j0.z < n.j1.z
  j1 : n.j1.z ≤ 1024
  pw : n.pw.z = n.j1.z - n.j0.z
  r0 : 0 ≤ n.r0.z ∧ 1 + 3 * ((n.j0.z : ℝ) / 3072) ^ 2 ≤ ((n.r0.z : ℝ) / 2 ^ 20) ^ 2
  r1 : 0 ≤ n.r1.z ∧ 1 + 3 * ((n.j1.z : ℝ) / 3072) ^ 2 ≤ ((n.r1.z : ℝ) / 2 ^ 20) ^ 2
  /-- lines above `min (b / w) 1`, `b = 1 + 2/36`, `1 + 3/36`, units `2^-45` -/
  e1 : ∀ u, 0 ≤ u → u ≤ 1 → min ((1 + 2 / 36) / (1 + 3 * tAt n u ^ 2)) 1 ≤ lin n.e10.z n.e11.z u / 2 ^ 45
  e2 : ∀ u, 0 ≤ u → u ≤ 1 → min ((1 + 3 / 36) / (1 + 3 * tAt n u ^ 2)) 1 ≤ lin n.e20.z n.e21.z u / 2 ^ 45
  /-- a line below `1 / w` -/
  q : ∀ u, 0 ≤ u → u ≤ 1 → lin n.q0.z n.q1.z u / 2 ^ 45 ≤ 1 / (1 + 3 * tAt n u ^ 2)
  /-- a line above `1 / w` -/
  t : ∀ u, 0 ≤ u → u ≤ 1 → 1 / (1 + 3 * tAt n u ^ 2) ≤ lin n.t0.z n.t1.z u / 2 ^ 45
  /-- a line above `- ∑ Λ_l h_l`, units `2^-24` (`Λ` in units `2^-20 / 13`) -/
  g : ∀ u, 0 ≤ u → u ≤ 1 → -(∑ l ∈ Finset.range 3, La l * hl (1 + 3 * tAt n u ^ 2) l) ≤ lin n.g0.z n.g1.z u / 2 ^ 24
  /-- below `b_l / w` at the ends, units `2^-40` -/
  bb0 : (n.b00.z : ℝ) / 2 ^ 40 ≤ b1 (1 + 3 * ((n.j0.z : ℝ) / 3072) ^ 2) 0 ∧ (n.b01.z : ℝ) / 2 ^ 40 ≤ b1 (1 + 3 * ((n.j1.z : ℝ) / 3072) ^ 2) 0
  bb1 : (n.b10.z : ℝ) / 2 ^ 40 ≤ b1 (1 + 3 * ((n.j0.z : ℝ) / 3072) ^ 2) 1 ∧ (n.b11.z : ℝ) / 2 ^ 40 ≤ b1 (1 + 3 * ((n.j1.z : ℝ) / 3072) ^ 2) 1
  bb2 : (n.b20.z : ℝ) / 2 ^ 40 ≤ b1 (1 + 3 * ((n.j0.z : ℝ) / 3072) ^ 2) 2 ∧ (n.b21.z : ℝ) / 2 ^ 40 ≤ b1 (1 + 3 * ((n.j1.z : ℝ) / 3072) ^ 2) 2
  /-- a line above `min (b / w) 1`, `b = 1 + 3/36`, units `2^-40` -/
  f : ∀ u, 0 ≤ u → u ≤ 1 → min ((1 + 3 / 36) / (1 + 3 * tAt n u ^ 2)) 1 ≤ lin n.f0.z n.f1.z u / 2 ^ 40

/-- the heap: the interval `id ∈ [2^lev, 2^(lev+1))` is `[i 2^f, (i+1) 2^f]`, `f = 10 - lev`, `i = id - 2^lev` -/
def heapOK (T : Array (Option Nd)) : Prop :=
  ∀ id, 1 ≤ id → id < 2048 → ∃ n, T.getD id none = some n ∧ NdOK n ∧
    n.j0.z = ((id - 2 ^ Nat.log2 id) * 2 ^ (10 - Nat.log2 id) : ℕ) ∧ n.j1.z = ((id - 2 ^ Nat.log2 id + 1) * 2 ^ (10 - Nat.log2 id) : ℕ)
end SigmaFifteen.FarR.OneB
