import Solutions.Sigma15.SxRg6
/-!
# Up to 16384 tiles: one step of the second pass
Copy of `NumRg7.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF.Rg
open SigmaFifteen.Num hiding sq
open SigmaFifteen.Num.Rg SigmaFifteen.NF
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs
attribute [local irreducible] TU STEP ucrude uend endP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {Y : Set PQ} {C : Cell} {F : Fmt}







theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by rw [beq_dec, decide_eq_false_iff_not]
theorem tTU (t : ℕ) : Nat.beq (t * TU) 0 = Nat.beq t 0 := by
  have h : TU ≠ 0 := by have := TU_pos; intro h; rw [h] at this; simp at this
  rw [Bool.eq_iff_iff, beq_iff, beq_iff]; simp [h]
theorem good_turns (hF : F.OK) {t t' : ℕ} (ht : t ≤ 1) (ht' : t' ≤ 1) (h : t = 0 ∨ t' = 0) {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (hN : Good F N A a) :
    Good F (N + (F.n + 2)) (cond (Nat.beq (t' * TU) 0) (cond (Nat.beq (t * TU) 0) A (A.turn true)) (A.turn false)) fun p i => a p i + ((t : ℝ) - t') := by
  rw [tTU, tTU]
  have h1 := (hN.turn hF true).mono (N' := N + (F.n + 2)) (by omega)
  have h2 := (hN.turn hF false).mono (N' := N + (F.n + 2)) (by omega)
  have h3 := hN.mono (N' := N + (F.n + 2)) (by omega)
  generalize A.turn true = X at *
  generalize A.turn false = Y at *
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · obtain rfl | rfl : t' = 0 ∨ t' = 1 := by omega
    · show Good F _ A _; simpa using h3
    · show Good F _ Y _; simpa [sgn] using h2
  · obtain rfl : t' = 0 := by omega
    show Good F _ X _; simpa [sgn] using h1

theorem half_full {T m n : ℕ} (h : 0 < T) (h1 : 2 * m ≤ 2 * n + T) : m < n + T := by omega
theorem near_num {T a b a' b' u v : ℕ} (h1 : b' + v < a + u + T) (h2 : b + u < a' + v + T) : ((b' : ℝ) + v) - (a + u) < T ∧ ((b : ℝ) + u) - (a' + v) < T := by
  have h1 : ((b' : ℝ) + v) < a + u + T := by exact_mod_cast h1
  have h2 : ((b : ℝ) + u) < a' + v + T := by exact_mod_cast h2
  constructor <;> linarith

/-- the two arcs do not reach each other around the turn -/
theorem pair_near (hF : F.OK) {ea eb t t' : ℕ} (ga : GR F C Y ea) (gb : GR F C Y eb) (n1 : geh eb + t' * TU < gsl ea + t * TU + TU) (n2 : geh ea + t * TU < gsl eb + t' * TU + TU) :
    ∀ y ∈ Y, ∀ p ∈ Set.Icc (0 : ℝ) 1, |(cen (gi ea) (gsl ea) (geh ea) y + 2 * Real.pi * t) - (cen (gi eb) (gsl eb) (geh eb) y + 2 * Real.pi * t')| +
      Disks.hw (nsq y) (Rn (ptI (gi ea)) y) (C.rr p) + Disks.hw (nsq y) (Rn (ptI (gi eb)) y) (C.rr p) < 2 * Real.pi := by
  intro y hy p hp
  obtain ⟨a1, a2⟩ := ga.arc_mem hF hy hp
  obtain ⟨b1, b2⟩ := gb.arc_mem hF hy hp
  obtain ⟨m1, m2⟩ := near_num n1 n2
  have e : ∀ a k : ℕ, rad ((a : ℝ) + ((k * TU : ℕ) : ℝ)) = rad a + 2 * Real.pi * k := fun a k => by
    rw [rad_add, ← rad_TU]; congr 1; unfold rad; push_cast; ring
  have m1 := rad_lt.2 m1; have m2 := rad_lt.2 m2
  rw [rad_sub, e, e, rad_TU] at m1 m2
  rcases abs_cases ((cen (gi ea) (gsl ea) (geh ea) y + 2 * Real.pi * t) - (cen (gi eb) (gsl eb) (geh eb) y + 2 * Real.pi * t')) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith



/-- the turns chosen by `pairT` -/
def tr (ea eb : ℕ) : ℕ × ℕ := if gsl eb + geh eb + TU < gsl ea + geh ea then (0, 1) else if gsl ea + geh ea + TU < gsl eb + geh eb then (1, 0) else (0, 0)


theorem tr_le (ea eb : ℕ) : (tr ea eb).1 ≤ 1 ∧ (tr ea eb).2 ≤ 1 ∧ ((tr ea eb).1 = 0 ∨ (tr ea eb).2 = 0) := by
  unfold tr; split_ifs <;> simp








end SigmaFifteen.NF.Rg
