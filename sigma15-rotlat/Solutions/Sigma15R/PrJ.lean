import Solutions.Sigma15R.PrG
import Solutions.Sigma15R.PrH
import Solutions.Sigma15R.PrK
/-! # Pairs: soundness of the checker, common definitions

At a point `t` of the cube: `uR p` is the direction of a `Pos`, `TM.up T t` the largest value a form allows at `t`, `ActM d t N a b`: the act `d` holds the disc `(N, a, b)`,
`PI J t pos R`: the invariant of the planner (`R` bounds `2^8 · 2 ∫₀^pos J`). -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Pair
open MeasureTheory
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64

/-- the direction `u ∈ [0, 1]` of a `Pos` -/
def uR (p : Pos) : ℝ := (p.z : ℝ) / 2 ^ 26
theorem uR_le_one (p : Pos) : uR p ≤ 1 := by
  have h := p.h; unfold uR I64.z
  rw [div_le_one (by positivity)]
  have : p.v.toInt ≤ 67108864 := by unfold SS at h; omega
  have : (p.v.toInt : ℝ) ≤ 67108864 := by exact_mod_cast this
  norm_num; linarith
theorem uR_lt {p q : Pos} (h : p.v < q.v) : uR p < uR q := by
  unfold uR I64.z; have := Int64.lt_iff_toInt_lt.1 h
  have : (p.v.toInt : ℝ) < q.v.toInt := by exact_mod_cast this
  exact div_lt_div_of_pos_right this (by positivity)
namespace TM
/-- the largest value that the form allows at `t`, natural units -/
def up (T : TM) (t : Fin 4 → ℝ) : ℝ := (ev T t + T.r.z) / 2 ^ 26
theorem Mem.le_up {T : TM} {t : Fin 4 → ℝ} {f : ℝ} (h : Mem T t f) (ho : T.ok = true) : f ≤ T.up t := by
  have := (abs_le.1 (h ho)).2; unfold up; rw [le_div_iff₀ (by positivity)]; linarith
end TM
/-- the act `d` holds the disc `(N, a, b)` at `t` -/
structure ActM (d : Act) (t : Fin 4 → ℝ) (N a b : ℝ) : Prop where
  hN : TM.Mem d.N t N
  ha : TM.Mem d.a t a
  hb : TM.Mem d.b t b
  n0 : 0 ≤ N
/-- the invariant of the planner: `2 ∫₀^pos J ≤ 2^-8 · (largest value of R)` -/
def PI (J : ℝ → ℝ) (t : Fin 4 → ℝ) (pos : Pos) (R : TM) : Prop := 0 ≤ uR pos ∧ (R.ok = true → 2 * ∫ u in (0 : ℝ)..uR pos, J u ≤ R.up t / 2 ^ 8)
end SigmaFifteen.FarR.Pair
