import Solutions.Sigma14.PartH10
/-!
# The bands and the final theorem
-/
set_option autoImplicit false
namespace SigmaFourteen.PartH
open MeasureTheory Set

lemma final_real (Tp Tn Sp Sn nn R E g κ q : ℝ) (hR : 0 < R) (hE : E ≤ R)
    (hq1 : (110265779084 : ℝ) / 10 ^ 11 ≤ q) (hq2 : q ≤ (110265779085 : ℝ) / 10 ^ 11)
    (hκ1 : (R - E) / R ≤ κ) (hκ2 : κ ≤ (R + E) / R) (hSp : 0 ≤ Sp) (hSn : 0 ≤ Sn)
    (hfin : Tp * (10 ^ 11 * R) + 2 ^ 24 * 110265779085 * (R + E) * Sp + 3 * 2 ^ 47 * nn * (10 ^ 11 * R) ≤
      3 * 2 ^ 64 * g * (10 ^ 11 * R) + 2 ^ 24 * 110265779084 * (R - E) * Sn + Tn * (10 ^ 11 * R)) :
    (Tp - Tn) / (3 * 2 ^ 88) + q * (1 / (3 * 2 ^ 64)) * κ * (Sp - Sn) + nn * (2 / 2 ^ 42) ≤ g / 2 ^ 24 := by
  have hA : 0 < (10 : ℝ) ^ 11 * R := by positivity
  have hq0 : 0 ≤ q := le_trans (by positivity) hq1
  have hκ0 : 0 ≤ κ := le_trans (div_nonneg (by linarith) hR.le) hκ1
  have h1 : q * κ * Sp ≤ 110265779085 * (R + E) * Sp / ((10 : ℝ) ^ 11 * R) := by
    have : q * κ ≤ (110265779085 : ℝ) / 10 ^ 11 * ((R + E) / R) := mul_le_mul hq2 hκ2 hκ0 (by positivity)
    calc q * κ * Sp ≤ ((110265779085 : ℝ) / 10 ^ 11 * ((R + E) / R)) * Sp := by gcongr
      _ = _ := by field_simp
  have h2 : 110265779084 * (R - E) * Sn / ((10 : ℝ) ^ 11 * R) ≤ q * κ * Sn := by
    have : (110265779084 : ℝ) / 10 ^ 11 * ((R - E) / R) ≤ q * κ :=
      mul_le_mul hq1 hκ1 (div_nonneg (by linarith) hR.le) hq0
    calc 110265779084 * (R - E) * Sn / ((10 : ℝ) ^ 11 * R) = ((110265779084 : ℝ) / 10 ^ 11 * ((R - E) / R)) * Sn := by field_simp
      _ ≤ _ := by gcongr
  have h3 : Tp + 2 ^ 24 * (110265779085 * (R + E) * Sp / ((10 : ℝ) ^ 11 * R)) + 3 * 2 ^ 47 * nn ≤
      3 * 2 ^ 64 * g + 2 ^ 24 * (110265779084 * (R - E) * Sn / ((10 : ℝ) ^ 11 * R)) + Tn := by
    refine le_of_mul_le_mul_right ?_ hA
    have e1 : (Tp + 2 ^ 24 * (110265779085 * (R + E) * Sp / ((10 : ℝ) ^ 11 * R)) + 3 * 2 ^ 47 * nn) * ((10 : ℝ) ^ 11 * R) =
        Tp * (10 ^ 11 * R) + 2 ^ 24 * 110265779085 * (R + E) * Sp + 3 * 2 ^ 47 * nn * (10 ^ 11 * R) := by
      field_simp
    have e2 : (3 * 2 ^ 64 * g + 2 ^ 24 * (110265779084 * (R - E) * Sn / ((10 : ℝ) ^ 11 * R)) + Tn) * ((10 : ℝ) ^ 11 * R) =
        3 * 2 ^ 64 * g * (10 ^ 11 * R) + 2 ^ 24 * 110265779084 * (R - E) * Sn + Tn * (10 ^ 11 * R) := by
      field_simp
    rw [e1, e2]; exact hfin
  have e : (Tp - Tn) / (3 * 2 ^ 88) + q * (1 / (3 * 2 ^ 64)) * κ * (Sp - Sn) + nn * (2 / 2 ^ 42) =
      ((Tp - Tn) + 2 ^ 24 * (q * κ * Sp) - 2 ^ 24 * (q * κ * Sn) + 3 * 2 ^ 47 * nn) / (3 * 2 ^ 88) := by
    field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  have : g / 2 ^ 24 * (3 * 2 ^ 88) = 3 * 2 ^ 64 * g := by ring
  rw [this]
  nlinarith [h1, h2, h3]


/-- the final test of a band: the circle sums are at most `g / 2^24` for all `r` with `|r - R0/2^40| <= ETA/2^40`, for a table
whose records are valid for `rho >= RHO/2^40` -/
noncomputable def bandOk (WT BT : Tr) (R0 ETA RHO g : ℕ) (L : List ℕ) : Bool :=
  (fun s : St => and2 s.ok (and2 (Nat.beq s.a 65536) (and2 (Nat.ble R0 (60 * 2 ^ 40)) (and2 (Nat.ble 1 R0)
    (and2 (Nat.ble ETA R0) (and2 (Nat.ble (10 ^ 8 * (ETA + 1) + 53 * R0) (10 ^ 8 * RHO))
      (Nat.ble (s.TP * (10 ^ 11 * R0) + 2 ^ 24 * 110265779085 * (R0 + ETA) * (s.SP - s.SN) + 3 * 2 ^ 47 * s.n * (10 ^ 11 * R0))
        (3 * 2 ^ 64 * g * (10 ^ 11 * R0) + 2 ^ 24 * 110265779084 * (R0 - ETA) * (s.SN - s.SP) + s.TN * (10 ^ 11 * R0)))))))))
    (runs forceB R0 GTc WT BT L ⟨0, 0, 0, 0, 0, 0, true⟩)

/-- several bands of one table: a list of `(R0, ETA, g, runs)`; each band is evaluated separately -/
noncomputable def bandsOk (WT BT : Tr) (RHO : ℕ) : List (ℕ × ℕ × ℕ × List ℕ) → Bool :=
  @List.rec _ (fun _ => Bool) true (fun b _ ih => and2 (bandOk WT BT b.1 b.2.1 RHO b.2.2.1 b.2.2.2) ih)

lemma bandsOk_mem {WT BT : Tr} {RHO : ℕ} {B : List (ℕ × ℕ × ℕ × List ℕ)} (h : bandsOk WT BT RHO B = true)
    {b : ℕ × ℕ × ℕ × List ℕ} (hb : b ∈ B) : bandOk WT BT b.1 b.2.1 RHO b.2.2.1 b.2.2.2 = true := by
  induction B with
  | nil => simp at hb
  | cons b' B ih =>
    have h' : and2 (bandOk WT BT b'.1 b'.2.1 RHO b'.2.2.1 b'.2.2.2) (bandsOk WT BT RHO B) = true := h
    rw [and2_eq] at h'
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h'.1
    · exact ih h'.2 hb


lemma q_bounds : (110265779084 : ℝ) / 10 ^ 11 ≤ 6 / Real.pi * (1 / √3) ∧ 6 / Real.pi * (1 / √3) ≤ (110265779085 : ℝ) / 10 ^ 11 := by
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have s1 : (1.7320508075688772 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : √3 < (1.7320508075688773 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : 0 < Real.pi * √3 := by positivity
  have e : 6 / Real.pi * (1 / √3) = 6 / (Real.pi * √3) := by field_simp
  rw [e]
  constructor
  · rw [le_div_iff₀ hpos]
    have : Real.pi * √3 ≤ 3.14159265358979323847 * 1.7320508075688773 :=
      mul_le_mul p2.le s2.le (by positivity) (by norm_num)
    nlinarith
  · rw [div_le_iff₀ hpos]
    have : (3.14159265358979323846 : ℝ) * 1.7320508075688772 ≤ Real.pi * √3 :=
      mul_le_mul p1.le s1.le (by norm_num) (by positivity)
    nlinarith

lemma grid_sq : (256 * dA) ^ 2 / 8 ≤ 53 / 10 ^ 8 := by
  have p2 := Real.pi_lt_d2
  have p0 := Real.pi_pos
  unfold dA
  have : (256 * (Real.pi / 6 / 2 ^ 16)) ^ 2 / 8 = Real.pi ^ 2 / 18874368 := by ring
  rw [this, div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith


lemma beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := by
  constructor
  · exact Nat.eq_of_beq_eq_true
  · intro h; subst h; exact Nat.beq_refl _

set_option maxHeartbeats 4000000 in
theorem band_sound {f : PQ → ℝ} (hf : Sym f) {ρ : ℝ} {WT BT : Tr} (hang : AngOK WT) (hblk : BlkOK f ρ BT)
    {R0 ETA RHO g : ℕ} {L : List ℕ} (h : bandOk WT BT R0 ETA RHO g L = true) (hρ : (RHO : ℝ) / 2 ^ 40 ≤ ρ)
    (hint : ∀ r : ℝ, IntervalIntegrable (fun α => f (circ r α)) volume 0 (Real.pi / 6))
    {r : ℝ} (hr : 0 < r) (hη : |r - (R0 : ℝ) / 2 ^ 40| ≤ (ETA : ℝ) / 2 ^ 40) :
    6 / Real.pi * ∫ α in (0 : ℝ)..(Real.pi / 6), f (circ r α) ≤ (g : ℝ) / 2 ^ 24 := by
  unfold bandOk at h
  beta_reduce at h
  simp only [and2_eq, Nat.ble_eq, beq_iff] at h
  set sF := runs forceB R0 GTc WT BT L ⟨0, 0, 0, 0, 0, 0, true⟩ with hsF
  obtain ⟨hok, ha, hR, hR1, hE, hρt, hfin⟩ := h
  have hRr : (1 : ℝ) ≤ R0 := by exact_mod_cast hR1
  have hEr : (ETA : ℝ) ≤ R0 := by exact_mod_cast hE
  have hr0 : (0 : ℝ) < (R0 : ℝ) / 2 ^ 40 := by positivity
  have hη' := abs_le.1 hη
  have hETA : (ETA : ℝ) / 2 ^ 40 ≤ (R0 : ℝ) / 2 ^ 40 := by gcongr
  have hr2 : r ≤ 2 * ((R0 : ℝ) / 2 ^ 40) := by linarith [hη'.2]
  have hρt' : (10 : ℝ) ^ 8 * ((ETA : ℝ) + 1) + 53 * R0 ≤ 10 ^ 8 * RHO := by exact_mod_cast hρt
  have hρ' : |r - (R0 : ℝ) / 2 ^ 40| + (R0 : ℝ) / 2 ^ 40 * (256 * dA) ^ 2 / 8 + 1 / 2 ^ 44 ≤ ρ := by
    have g1 := grid_sq
    have g2 : (R0 : ℝ) / 2 ^ 40 * (256 * dA) ^ 2 / 8 ≤ (R0 : ℝ) / 2 ^ 40 * (53 / 10 ^ 8) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left g1 hr0.le
    have g3 : ((ETA : ℝ) + 1) / 2 ^ 40 + (R0 : ℝ) / 2 ^ 40 * (53 / 10 ^ 8) ≤ (RHO : ℝ) / 2 ^ 40 := by
      have e : (RHO : ℝ) / 2 ^ 40 - (((ETA : ℝ) + 1) / 2 ^ 40 + (R0 : ℝ) / 2 ^ 40 * (53 / 10 ^ 8)) =
          (10 ^ 8 * (RHO : ℝ) - (10 ^ 8 * ((ETA : ℝ) + 1) + 53 * R0)) / (10 ^ 8 * 2 ^ 40) := by
        field_simp
      have : 0 ≤ (10 ^ 8 * (RHO : ℝ) - (10 ^ 8 * ((ETA : ℝ) + 1) + 53 * R0)) / (10 ^ 8 * 2 ^ 40) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have g4 : |r - (R0 : ℝ) / 2 ^ 40| ≤ (ETA : ℝ) / 2 ^ 40 := hη
    have g5 : (1 : ℝ) / 2 ^ 44 ≤ 1 / 2 ^ 40 := by gcongr <;> norm_num
    have g6 : ((ETA : ℝ) + 1) / 2 ^ 40 = (ETA : ℝ) / 2 ^ 40 + 1 / 2 ^ 40 := by ring
    linarith
  have hB0 : Bnd f r ((R0 : ℝ) / 2 ^ 40) ⟨0, 0, 0, 0, 0, 0, true⟩ := by
    unfold Bnd; simp
  have hB := runs_sound hf hang hblk forceB forceB_true hR hR1 hr hr2 hρ' (hint r) L _ (le_of_eq ha) (fun _ => hB0) hok
  unfold Bnd at hB
  rw [← hsF] at hB
  have hπ := pi_eq_grid
  rw [ha, ← hπ] at hB
  have hfinR : (sF.TP : ℝ) * (10 ^ 11 * R0) + 2 ^ 24 * 110265779085 * (R0 + ETA) * ((sF.SP - sF.SN : ℕ) : ℝ) +
      3 * 2 ^ 47 * (sF.n : ℝ) * (10 ^ 11 * R0) ≤
      3 * 2 ^ 64 * g * (10 ^ 11 * R0) + 2 ^ 24 * 110265779084 * (R0 - ETA) * ((sF.SN - sF.SP : ℕ) : ℝ) + sF.TN * (10 ^ 11 * R0) := by
    have := (Nat.cast_le (α := ℝ)).2 hfin
    push_cast [Nat.cast_sub hE] at this
    linarith [this]
  have hS : (sF.SP : ℝ) - sF.SN = ((sF.SP - sF.SN : ℕ) : ℝ) - ((sF.SN - sF.SP : ℕ) : ℝ) := by
    rcases le_total sF.SP sF.SN with hle | hle
    · rw [Nat.sub_eq_zero_of_le hle]; push_cast; rw [Nat.cast_sub hle]; ring
    · rw [Nat.sub_eq_zero_of_le hle]; push_cast; rw [Nat.cast_sub hle]; ring
  obtain ⟨hq1, hq2⟩ := q_bounds
  have hpi3 := Real.pi_gt_d2
  have hpos : 0 < Real.pi := Real.pi_pos
  have hκ : r / ((R0 : ℝ) / 2 ^ 40) = r * 2 ^ 40 / R0 := by field_simp
  have hRp : (0 : ℝ) < R0 := by linarith
  have hk1 : ((R0 : ℝ) - ETA) / R0 ≤ r / ((R0 : ℝ) / 2 ^ 40) := by
    rw [hκ]; apply div_le_div_of_nonneg_right _ hRp.le
    have := hη'.1
    have e : ((R0 : ℝ) - ETA) = (R0 / 2 ^ 40 - ETA / 2 ^ 40) * 2 ^ 40 := by ring
    rw [e]; nlinarith
  have hk2 : r / ((R0 : ℝ) / 2 ^ 40) ≤ ((R0 : ℝ) + ETA) / R0 := by
    rw [hκ]; apply div_le_div_of_nonneg_right _ hRp.le
    have := hη'.2
    nlinarith
  have hfr := final_real (sF.TP : ℝ) (sF.TN : ℝ) ((sF.SP - sF.SN : ℕ) : ℝ) ((sF.SN - sF.SP : ℕ) : ℝ) (sF.n : ℝ) (R0 : ℝ) (ETA : ℝ) (g : ℝ)
    (r / ((R0 : ℝ) / 2 ^ 40)) (6 / Real.pi * (1 / √3)) hRp hEr hq1 hq2 hk1 hk2 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hfinR
  have h6 : 6 / Real.pi ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
  have key : 6 / Real.pi * ((dA * ((sF.TP : ℝ) - sF.TN) / (2 ^ 46 * (3072 * 2 ^ 16)) +
      1 / √3 * (256 / (3072 * 2 ^ 16)) * (r / ((R0 : ℝ) / 2 ^ 40)) * ((sF.SP : ℝ) - sF.SN) / 2 ^ 46 + (sF.n : ℝ) / 2 ^ 42)) =
      ((sF.TP : ℝ) - sF.TN) / (3 * 2 ^ 88) + 6 / Real.pi * (1 / √3) * (1 / (3 * 2 ^ 64)) * (r / ((R0 : ℝ) / 2 ^ 40)) *
        ((sF.SP : ℝ) - sF.SN) + 6 / Real.pi * (sF.n : ℝ) / 2 ^ 42 := by
    unfold dA; field_simp; ring
  have hn : 6 / Real.pi * (sF.n : ℝ) / 2 ^ 42 ≤ (sF.n : ℝ) * (2 / 2 ^ 42) := by
    have hn0 : (0 : ℝ) ≤ (sF.n : ℝ) := Nat.cast_nonneg _
    have h7 : 6 / Real.pi * (sF.n : ℝ) ≤ 2 * (sF.n : ℝ) := mul_le_mul_of_nonneg_right h6 hn0
    have h8 : 6 / Real.pi * (sF.n : ℝ) / 2 ^ 42 ≤ 2 * (sF.n : ℝ) / 2 ^ 42 := by gcongr
    linarith [h8, show 2 * (sF.n : ℝ) / 2 ^ 42 = (sF.n : ℝ) * (2 / 2 ^ 42) by ring]
  calc 6 / Real.pi * ∫ α in (0 : ℝ)..(Real.pi / 6), f (circ r α) ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := key
    _ ≤ _ := by rw [hS]; linarith [hfr, hn]

end SigmaFourteen.PartH
