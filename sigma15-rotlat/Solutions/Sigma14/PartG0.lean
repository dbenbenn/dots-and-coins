import Solutions.Sigma14.PartD9
/-!
# Cells of directions: the constants of the tables
-/
set_option autoImplicit false
namespace SigmaFourteen.PartD
open MeasureTheory Set PartC1 PartC2 Check

noncomputable section
set_option maxRecDepth 20000

/-! ### Cells of directions -/

def sv (V : ℕ) : ℕ := fld SV 48 V
def rv (V : ℕ) : ℕ := fld RV 48 V

lemma vtab : (List.range 513).all (fun V => Nat.ble ((786432 + V * V) * 2 ^ 80) (786432 * (sv V * sv V)) && Nat.ble (786432 * (sv V * sv V)) ((786432 + V * V) * 2 ^ 80 + 2 ^ 80) &&
    Nat.ble (rv V * rv V * (786432 + V * V)) (786432 * 2 ^ 80) && Nat.ble (sv V) (2 ^ 41)) = true := by decide +kernel

structure VT (V : ℕ) : Prop where
  s1 : nsq (dV V) ≤ ((sv V : ℝ) / 2 ^ 40) ^ 2
  s2 : ((sv V : ℝ) / 2 ^ 40) ^ 2 ≤ nsq (dV V) + 1 / 786432
  r : ((rv V : ℝ) / 2 ^ 40) ^ 2 * nsq (dV V) ≤ 1
  b : (sv V : ℝ) / 2 ^ 40 ≤ 2

lemma nsq_dV' (V : ℕ) : nsq (dV V) = (786432 + (V : ℝ) * V) / 786432 := by rw [dV_eq, nsq_dir', vr]; ring

lemma vt_ok {V : ℕ} (h : V ≤ 512) : VT V := by
  have := List.all_eq_true.1 vtab V (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, Nat.ble_eq] at this
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := this
  have a' : (786432 + (V : ℝ) * V) * 2 ^ 80 ≤ 786432 * (sv V * sv V) := by exact_mod_cast a
  have b' : 786432 * ((sv V : ℝ) * sv V) ≤ (786432 + (V : ℝ) * V) * 2 ^ 80 + 2 ^ 80 := by exact_mod_cast b
  have c' : (rv V : ℝ) * rv V * (786432 + V * V) ≤ 786432 * 2 ^ 80 := by exact_mod_cast c
  have d' : (sv V : ℝ) ≤ 2 ^ 41 := by exact_mod_cast d
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nsq_dV', div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
    calc _ = (786432 + (V : ℝ) * V) * 2 ^ 80 := by ring
      _ ≤ _ := a'
      _ = _ := by ring
  · rw [nsq_dV', ← add_div, div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
    calc _ = 786432 * ((sv V : ℝ) * sv V) := by ring
      _ ≤ _ := b'
      _ = _ := by ring
  · rw [nsq_dV', div_pow, div_mul_div_comm, div_le_one (by positivity)]
    calc _ = (rv V : ℝ) * rv V * (786432 + V * V) := by ring
      _ ≤ _ := c'
      _ = _ := by ring
  · rw [div_le_iff₀ (by positivity)]; exact d'.trans (by norm_num)

lemma zv_eq (sm V Vm : ℕ) : zv sm V Vm = SC * sm * 786432 / (U * (786432 + V * Vm)) + 1 := rfl
lemma eSC : ((SC : ℕ) : ℝ) = 1132016505530 := by unfold SC; norm_num
lemma eU : ((U : ℕ) : ℝ) = 2 ^ 40 := by unfold U; norm_num

/-- the intercept of the tangent line -/
lemma zv_ok {V Vm : ℕ} (hm : Vm ≤ 512) (h : 2 * Vm ≤ V + 512) :
    0 < (zv (sv Vm) V Vm : ℝ) / 2 ^ 40 ∧ cap * (1 + 3 * vr Vm ^ 2) ≤ ((zv (sv Vm) V Vm : ℝ) / 2 ^ 40 * (1 + 3 * vr V * vr Vm)) ^ 2 ∧ (zv (sv Vm) V Vm : ℝ) / 2 ^ 40 ≤ 11 / 10 := by
  have t := vt_ok hm
  have s1 := t.s1
  have s2 := t.s2
  rw [dV_eq, nsq_dir'] at s1 s2
  set s := (sv Vm : ℝ) / 2 ^ 40 with hs
  have s0 : 0 ≤ s := by positivity
  set D := 1 + 3 * vr V * vr Vm with hD
  have hn := vr_nonneg Vm
  have hv := vr_nonneg V
  have D1 : 1 ≤ D := by rw [hD]; nlinarith [mul_nonneg hv hn]
  have hUp : 0 < U * (786432 + V * Vm) := by unfold U; positivity
  have eD : ((SC * sv Vm * 786432 : ℕ) : ℝ) / ((U * (786432 + V * Vm) : ℕ) : ℝ) / 2 ^ 40 = 1132016505530 / 2 ^ 40 * s / D := by
    have e1 : ((786432 + V * Vm : ℕ) : ℝ) = 786432 * D := by rw [hD, vr, vr]; push_cast; ring
    rw [Nat.cast_mul U, e1, eU, hs]; push_cast; rw [eSC]
    have : 0 < D := by linarith
    field_simp
  have lo : 1132016505530 / 2 ^ 40 * s / D ≤ (zv (sv Vm) V Vm : ℝ) / 2 ^ 40 := by
    rw [← eD, zv_eq]; gcongr; exact floor_ge _ _ hUp
  have hi : (zv (sv Vm) V Vm : ℝ) / 2 ^ 40 ≤ 1132016505530 / 2 ^ 40 * s / D + 1 / 2 ^ 40 := by
    rw [← eD, zv_eq, ← add_div]; gcongr; push_cast
    have : ((SC * sv Vm * 786432 / (U * (786432 + V * Vm)) : ℕ) : ℝ) ≤ _ := Nat.cast_div_le
    push_cast at this; linarith
  have s1' : 1 ≤ s := le_of_sq_le_sq (by nlinarith [sq_nonneg (vr Vm)]) s0
  have g1 : 1132016505530 / 2 ^ 40 * s ≤ (zv (sv Vm) V Vm : ℝ) / 2 ^ 40 * D := by rwa [div_le_iff₀ (by linarith)] at lo
  refine ⟨lt_of_lt_of_le (by have : 0 < D := by linarith
                             positivity) lo, ?_, hi.trans ?_⟩
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) g1 2)
    rw [mul_pow]
    have : cap ≤ (1132016505530 / 2 ^ 40) ^ 2 := by unfold cap; norm_num
    exact mul_le_mul this s1 (by positivity) (by positivity)
  · have g2 : s ≤ (1067 / 1000) * D := by
      refine le_of_sq_le_sq (s2.trans ?_) (by linarith)
      have hv2 : 2 * vr Vm ≤ vr V + 1 / 3 := by
        unfold vr; have : (2 : ℝ) * Vm ≤ V + 512 := by exact_mod_cast h
        linarith
      rw [mul_pow]
      have : 1 + 2 * (3 * vr V * vr Vm) ≤ D ^ 2 := by rw [hD]; nlinarith [mul_nonneg hv hn]
      have h13 : vr Vm ≤ 1 / 3 := vr_le hm
      rcases le_total (vr Vm) (1 / 6) with hh | hh
      · have a : 0 ≤ vr V * vr Vm := mul_nonneg hv hn
        nlinarith
      · have : (2 * vr Vm - 1 / 3) * vr Vm ≤ vr V * vr Vm := mul_le_mul_of_nonneg_right (by linarith) hn
        nlinarith [sq_nonneg (vr Vm - 23 / 100)]
    have g3 : 1132016505530 / 2 ^ 40 * s / D ≤ 1132016505530 / 2 ^ 40 * (1067 / 1000) := by
      rw [div_le_iff₀ (by linarith)]
      calc _ ≤ 1132016505530 / 2 ^ 40 * (1067 / 1000 * D) := by gcongr
        _ = _ := by ring
    refine (add_le_add g3 le_rfl).trans (by norm_num)

/-- the constants of a cell, from the table -/
def cellVc (V1 V2 : ℕ) : Vc := mkVc V1 V2 (sv V1) (sv V2) (rv V1) (rv V2)

lemma cellVc_ok {V1 V2 : ℕ} (h : V1 < V2) (h2 : V2 ≤ 512) :
    ∃ z1 z2, cellVc V1 V2 = ⟨V1, V2, sv V1, sv V2, rv V1, rv V2, z1, z2⟩ ∧ VOK V1 V2 (sv V1) (sv V2) (rv V1) (rv V2) z1 z2 := by
  have t1 := vt_ok (h.le.trans h2)
  have t2 := vt_ok h2
  have mono : sv V1 ≤ sv V2 := by
    have : ((sv V1 : ℝ) / 2 ^ 40) ≤ (sv V2 : ℝ) / 2 ^ 40 := by
      refine le_of_sq_le_sq (t1.s2.trans (le_trans ?_ t2.s1)) (by positivity)
      rw [nsq_dV', nsq_dV', ← add_div]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have : (V1 : ℝ) + 1 ≤ V2 := by exact_mod_cast h
      have : (0 : ℝ) ≤ V1 := by positivity
      nlinarith
    rw [div_le_div_iff_of_pos_right (by positivity)] at this
    exact_mod_cast this
  by_cases c : V2 ≤ 217
  · refine ⟨U, U, ?_, h, h2, t1.s1, t2.s1, t1.r, t2.r, ?_, ?_, ?_, mono, t2.b⟩
    · have : Nat.ble V2 217 = true := by rw [Nat.ble_eq]; exact c
      unfold cellVc mkVc; rw [this]
    · rw [eU, div_self (by positivity)]; exact ZOK_one _ _
    · rw [eU]; norm_num
    · rw [eU]; norm_num
  · have hm : (V1 + V2) / 2 ≤ 512 := by omega
    obtain ⟨a1, a2, a3⟩ := zv_ok (V := V1) hm (by omega)
    obtain ⟨b1, b2, b3⟩ := zv_ok (V := V2) hm (by omega)
    refine ⟨zv (sv ((V1 + V2) / 2)) V1 ((V1 + V2) / 2), zv (sv ((V1 + V2) / 2)) V2 ((V1 + V2) / 2), ?_, h, h2, t1.s1, t2.s1, t1.r, t2.r, ?_, a3, b3, mono, t2.b⟩
    · have : Nat.ble V2 217 = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; exact c
      unfold cellVc mkVc; rw [this]; rfl
    · exact ZOK_line (vr_nonneg _) (vr_nonneg _) (vr_nonneg _) a1 b1 a2 b2

end
end SigmaFourteen.PartD
