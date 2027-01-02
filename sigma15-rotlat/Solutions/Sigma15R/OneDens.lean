import Solutions.Sigma15R.OneDir
/-! # One far partner: bounds of the density in one direction -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open MeasureTheory SigmaFourteen SigmaFifteen SigmaFifteen.One Finset PartC1

/-! ### Radial integrals -/
def Ic (α β s : ℝ) : ℝ := {s : ℝ | α ≤ s ^ 2 ∧ s ^ 2 ≤ β}.indicator (fun _ => (1 : ℝ)) s
def Io (α β s : ℝ) : ℝ := {s : ℝ | α ≤ s ^ 2 ∧ s ^ 2 < β}.indicator (fun _ => (1 : ℝ)) s
theorem meas_Ic (α β : ℝ) : Measurable (Ic α β) := by
  have h : Measurable fun s : ℝ => s ^ 2 := by fun_prop
  exact measurable_const.indicator (MeasurableSet.inter (s₁ := {s : ℝ | α ≤ s ^ 2}) (s₂ := {s : ℝ | s ^ 2 ≤ β}) (measurableSet_le measurable_const h) (measurableSet_le h measurable_const))
theorem meas_Io (α β : ℝ) : Measurable (Io α β) := by
  have h : Measurable fun s : ℝ => s ^ 2 := by fun_prop
  exact measurable_const.indicator (MeasurableSet.inter (s₁ := {s : ℝ | α ≤ s ^ 2}) (s₂ := {s : ℝ | s ^ 2 < β}) (measurableSet_le measurable_const h) (measurableSet_lt h measurable_const))
theorem Ic_mem (α β s : ℝ) : 0 ≤ Ic α β s ∧ Ic α β s ≤ 1 := by unfold Ic Set.indicator; split_ifs <;> norm_num
theorem Io_mem (α β s : ℝ) : 0 ≤ Io α β s ∧ Io α β s ≤ 1 := by unfold Io Set.indicator; split_ifs <;> norm_num
theorem ii_bd {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ s, |f s| ≤ C) (a b : ℝ) : IntervalIntegrable (fun s => f s * s) volume a b := by
  refine IntervalIntegrable.mul_continuousOn (f := f) (g := fun s => s) ?_ continuousOn_id
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := C) (by simp [Set.uIoc]) hf.aestronglyMeasurable (.of_forall h)
theorem ii_Ic (α β a b : ℝ) : IntervalIntegrable (fun s => Ic α β s * s) volume a b := ii_bd (meas_Ic α β) (C := 1) (fun s => by rw [abs_of_nonneg (Ic_mem α β s).1]; exact (Ic_mem α β s).2) a b
theorem ii_Io (α β a b : ℝ) : IntervalIntegrable (fun s => Io α β s * s) volume a b := ii_bd (meas_Io α β) (C := 1) (fun s => by rw [abs_of_nonneg (Io_mem α β s).1]; exact (Io_mem α β s).2) a b

theorem int_Ic_le {α β : ℝ} (h : α ≤ β) (h0 : 0 ≤ β) : ∫ s in (55 / 64 : ℝ)..1, Ic α β s * s ≤ (β - α) / 2 := by
  set a := √(max α 0); set b := √β
  have ha : a ^ 2 = max α 0 := Real.sq_sqrt (le_max_right _ _)
  have hb : b ^ 2 = β := Real.sq_sqrt h0
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have ab : a ≤ b := Real.sqrt_le_sqrt (max_le h h0)
  have e : ∫ s in a..b, s = (b ^ 2 - a ^ 2) / 2 := by rw [integral_id]
  have e1 : ∫ s in a..b, s ≤ (β - α) / 2 := by rw [e, ha, hb]; linarith [le_max_left α 0]
  refine le_trans ?_ e1
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le ab, ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  have i1 : Integrable ((Set.Icc a b).indicator fun s : ℝ => s) := (integrable_indicator_iff measurableSet_Icc).2 continuousOn_id.integrableOn_Icc
  refine integral_mono_of_nonneg (.of_forall fun s => ?_) i1 (.of_forall fun s => ?_)
  · refine Set.indicator_nonneg (fun s hs => mul_nonneg (Ic_mem _ _ _).1 (by linarith [hs.1])) s
  · simp only [Set.indicator]
    split_ifs with k1 k2 k2
    · have : 0 ≤ s := by linarith [k1.1]
      exact mul_le_of_le_one_left this (Ic_mem _ _ _).2
    · have s0 : 0 ≤ s := by linarith [k1.1]
      unfold Ic; rw [Set.indicator_of_notMem, zero_mul]
      rintro ⟨m1, m2⟩
      exact k2 ⟨Real.sqrt_le_iff.2 ⟨s0, max_le m1 (sq_nonneg s)⟩, Real.le_sqrt_of_sq_le m2⟩
    · exact a0.trans k2.1
    · exact le_rfl
theorem int_Io_ge {α β : ℝ} (h : α ≤ β) (h0 : 3 / 4 ≤ α) (h1 : β ≤ 1) : (β - α) / 2 ≤ ∫ s in (55 / 64 : ℝ)..1, Io α β s * s := by
  set a := √α; set b := √β
  have ha : a ^ 2 = α := Real.sq_sqrt (by linarith)
  have hb : b ^ 2 = β := Real.sq_sqrt (by linarith)
  have a0 : 55 / 64 ≤ a := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have ab : a ≤ b := Real.sqrt_le_sqrt h
  have b1 : b ≤ 1 := Real.sqrt_le_one.2 h1
  have e : ∫ s in a..b, s = (β - α) / 2 := by rw [integral_id, ha, hb]
  rw [← e, intervalIntegral.integral_of_le ab, intervalIntegral.integral_of_le (by norm_num : (55 / 64 : ℝ) ≤ 1), ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  have i := (intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num)).1 (ii_Io α β (55 / 64) 1)
  calc ∫ s in Set.Ico a b, s = ∫ s in Set.Ico a b, Io α β s * s := by
        refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
        have s0 : 0 ≤ s := by linarith [hs.1]
        have : Io α β s = 1 := Set.indicator_of_mem (show s ∈ {s : ℝ | α ≤ s ^ 2 ∧ s ^ 2 < β} from ⟨by rw [← ha]; exact pow_le_pow_left₀ (by linarith) hs.1 2, by rw [← hb]; exact pow_lt_pow_left₀ hs.2 s0 (by norm_num)⟩) _
        simp only [this, one_mul]
    _ ≤ _ := setIntegral_mono_set i (by
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ico]
        exact .of_forall fun s hs => mul_nonneg (Io_mem _ _ _).1 (by linarith [hs.1])) (Set.Ico_subset_Ico a0 b1).eventuallyLE

/-! ### The pointwise inequality -/
def b1 (w : ℝ) (l : ℕ) : ℝ := (1 + (l : ℝ) / 36) / w
/-- length of the band `l` in the level `s²` -/
def hl (w : ℝ) (l : ℕ) : ℝ := max 0 (min (b1 w (l + 1)) 1 - b1 w l)
theorem wt_mem {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 3) : 1 ≤ 1 + 3 * t ^ 2 ∧ 1 + 3 * t ^ 2 ≤ 4 / 3 := by constructor <;> nlinarith

theorem mem_Band_ray {s t : ℝ} (s0 : 0 < s) (s1 : s < 1) (t0 : 0 ≤ t) (t1 : t ≤ 1 / 3) (l : ℕ) :
    ((s, s * t) : PQ) ∈ Band b15 l ↔ b1 (1 + 3 * t ^ 2) l ≤ s ^ 2 ∧ s ^ 2 < b1 (1 + 3 * t ^ 2) (l + 1) := by
  have w0 := w_pos t
  have hH : ((s, s * t) : PQ) ∈ Hex := SectorAux.mem_Hex_of (by simp only; positivity) (by simp only; nlinarith) s1.le
  unfold Band b1; simp only [Set.mem_ofPred_eq, nsq_ray, hH, true_and]
  rw [div_le_iff₀ w0, lt_div_iff₀ w0]; exact Iff.rfl

variable (p q : ℕ → ℝ)
/-- comparison of the density with a sum of radial indicators -/
theorem Gd_le {x : PQ} {t : ℝ} {R : ℝ → ℝ} (hR : IntervalIntegrable R volume (55 / 64) 1) (h : ∀ s, 55 / 64 < s → s < 1 → hh p q x (s, s * t) * s ≤ R s) :
    Gd p q x t ≤ ∫ s in (55 / 64 : ℝ)..1, R s := by
  unfold Gd
  have m : Measurable fun s : ℝ => hh p q x (s, s * t) := ((meas_hh p q).comp measurable_prodMk_left).comp (measurable_id.prodMk (measurable_id.mul_const t))
  refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (ii_bd m (fun s => hh_le p q x _) _ _) hR fun s hs => h s hs.1 hs.2

theorem hh_band {x y : PQ} {l : ℕ} (hl : l < 3) (h : y ∈ Band b15 l) : hh p q x y = p l * fM x y + q l * fN x y := by
  unfold hh
  rw [sum_eq_single l, Set.indicator_of_mem h]
  · intro m _ hm
    refine Set.indicator_of_notMem (fun k => ?_) _
    have mono := b15_mono
    rcases lt_or_gt_of_ne hm with e | e
    · exact absurd (k.2.2.trans_le (mono e)) (not_lt.2 h.2.1)
    · exact absurd (h.2.2.trans_le (mono e)) (not_lt.2 k.2.1)
  · intro k; exact absurd (mem_range.2 hl) k
theorem hh_out {x y : PQ} (h : ∀ l < 3, y ∉ Band b15 l) : hh p q x y = 0 := by
  unfold hh; exact sum_eq_zero fun l hl => Set.indicator_of_notMem (h l (mem_range.1 hl)) _
theorem fMN (x y : PQ) (hy : 1 ≤ nsq y) : (fM x y = 0 ∧ fN x y = 0) ∨ (fM x y = 1 ∧ fN x y = 0) ∨ (fM x y = 1 ∧ fN x y = 1) := by
  by_cases a : y ∈ W x
  · have : y ∈ WM x := W_subset_WM hy a
    simp [fM, fN, a, this]
  · by_cases b : y ∈ WM x <;> simp [fM, fN, a, b]

/-! ### The weights -/
/-- `13 2^20` times the weights: of `N` -/
def BB (l : ℕ) : ℝ := if l = 0 then 2097152 else if l = 1 then 2093684 else 1954230
/-- the difference of the weights of `N` and `M` -/
def La (l : ℕ) : ℝ := if l = 0 then 344 else if l = 1 then 6932 else 142922
def pS (l : ℕ) : ℝ := BB l - La l
def qS (l : ℕ) : ℝ := - BB l
/-- `2^20 |K_NN|` -/
def kB (l : ℕ) : ℝ := if l = 0 then 172 else if l = 1 then 1733 else 23820

/-- if the direction is not in `M` -/
theorem Gd_zero {x : PQ} {t : ℝ} (hM : ∀ s, 0 < s → s < 1 → 1 ≤ s ^ 2 * (1 + 3 * t ^ 2) → fM x (s, s * t) = 0 ∧ fN x (s, s * t) = 0) : Gd p q x t = 0 := by
  unfold Gd
  have : ∀ s ∈ Set.Ioo (55 / 64 : ℝ) 1, hh p q x (s, s * t) * s = 0 := fun s hs => by
    by_cases h : ∃ l < 3, ((s, s * t) : PQ) ∈ Band b15 l
    · obtain ⟨l, l3, h⟩ := h
      have h1 : 1 ≤ nsq (s, s * t) := (by unfold b15; have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith : (1 : ℝ) ≤ b15 l).trans h.2.1
      rw [nsq_ray] at h1
      obtain ⟨a, b⟩ := hM s (by linarith [hs.1]) hs.2 h1
      rw [hh_band p q l3 h, a, b]; ring
    · push Not at h; rw [hh_out p q h, zero_mul]
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo this]; simp

theorem b1_mono {w : ℝ} (hw : 0 < w) : Monotone (b1 w) := fun i j h => by
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  unfold b1; gcongr
theorem b1_ge {w : ℝ} (h0 : 0 < w) (h : w ≤ 4 / 3) (l : ℕ) : 3 / 4 ≤ b1 w l := by
  unfold b1; rw [le_div_iff₀ h0]; have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith

/-- **the function of one partner, one direction** -/
theorem Gd_S {x : PQ} {t E1 E2 : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 3) (e1 : 0 ≤ E1) (e2 : 0 ≤ E2)
    (h : ∀ s, 0 < s → s < 1 → 1 ≤ s ^ 2 * (1 + 3 * t ^ 2) → fM x (s, s * t) = 1 → fN x (s, s * t) = 0 → min (b1 (1 + 3 * t ^ 2) 2) 1 - s ^ 2 ≤ E1 ∧ min (b1 (1 + 3 * t ^ 2) 3) 1 - s ^ 2 ≤ E2) :
    Gd pS qS x t ≤ (142922 * E1 + 1954230 * E2) / 2 ∧
      ((∀ s, 0 < s → fM x (s, s * t) = 1) → Gd pS qS x t ≤ (142922 * E1 + 1954230 * E2) / 2 - (∑ l ∈ range 3, La l * hl (1 + 3 * t ^ 2) l) / 2) := by
  obtain ⟨w1, w2⟩ := wt_mem t0 t1
  set w := 1 + 3 * t ^ 2 with hw
  have w0 : 0 < w := by linarith
  have bm := b1_mono w0
  set m1 := min (b1 w 2) 1; set m2 := min (b1 w 3) 1
  have m1p : 0 ≤ m1 := le_min ((by norm_num : (0:ℝ) ≤ 3 / 4).trans (b1_ge w0 w2 2)) zero_le_one
  have m2p : 0 ≤ m2 := le_min ((by norm_num : (0:ℝ) ≤ 3 / 4).trans (b1_ge w0 w2 3)) zero_le_one
  have La0 : ∀ l, 0 ≤ La l := fun l => by unfold La; split_ifs <;> norm_num
  have I1 := int_Ic_le (α := m1 - E1) (β := m1) (by linarith) m1p
  have I2 := int_Ic_le (α := m2 - E2) (β := m2) (by linarith) m2p
  have base : ∀ s, 55 / 64 < s → s < 1 → ∀ l < 3, ((s, s * t) : PQ) ∈ Band b15 l →
      hh pS qS x (s, s * t) ≤ 142922 * Ic (m1 - E1) m1 s + 1954230 * Ic (m2 - E2) m2 s ∧ (fM x (s, s * t) = 1 → hh pS qS x (s, s * t) ≤ 142922 * Ic (m1 - E1) m1 s + 1954230 * Ic (m2 - E2) m2 s - La l) := by
    intro s s0 s1 l l3 hb
    have sp : 0 < s := by linarith
    have hr := (mem_Band_ray sp s1 t0 t1 l).1 hb
    have hy : 1 ≤ nsq (s, s * t) := (by unfold b15; have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith : (1 : ℝ) ≤ b15 l).trans hb.2.1
    have c1 := (Ic_mem (m1 - E1) m1 s).1; have c2 := (Ic_mem (m2 - E2) m2 s).1
    have ll := La0 l
    rw [hh_band pS qS l3 hb]
    rcases fMN x (s, s * t) hy with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]; exact ⟨by linarith, fun h => by norm_num at h⟩
    · have hs2 : s ^ 2 < 1 := by nlinarith
      obtain ⟨k1, k2⟩ := h s sp s1 (by rwa [nsq_ray] at hy) a b
      have d2 : s ^ 2 ≤ m2 := le_min (hr.2.le.trans (bm (by omega))) hs2.le
      have i2 : Ic (m2 - E2) m2 s = 1 := Set.indicator_of_mem (show s ∈ {s : ℝ | m2 - E2 ≤ s ^ 2 ∧ s ^ 2 ≤ m2} from ⟨by linarith, d2⟩) _
      have key : BB l ≤ 142922 * Ic (m1 - E1) m1 s + 1954230 * Ic (m2 - E2) m2 s := by
        rw [i2]
        by_cases l2 : l = 2
        · subst l2; unfold BB; norm_num; linarith
        · have d1 : s ^ 2 ≤ m1 := le_min (hr.2.le.trans (bm (by omega))) hs2.le
          have i1 : Ic (m1 - E1) m1 s = 1 := Set.indicator_of_mem (show s ∈ {s : ℝ | m1 - E1 ≤ s ^ 2 ∧ s ^ 2 ≤ m1} from ⟨by linarith, d1⟩) _
          rw [i1]; unfold BB; split_ifs <;> norm_num
      rw [a, b]; unfold pS
      exact ⟨by linarith, fun _ => by linarith⟩
    · rw [a, b]; unfold pS qS; exact ⟨by linarith, fun _ => by linarith⟩
  constructor
  · have := Gd_le pS qS (x := x) (t := t) (((ii_Ic (m1 - E1) m1 _ _).const_mul 142922).add ((ii_Ic (m2 - E2) m2 _ _).const_mul 1954230)) fun s s0 s1 => by
      have sp : 0 ≤ s := by linarith
      have c1 := (Ic_mem (m1 - E1) m1 s).1; have c2 := (Ic_mem (m2 - E2) m2 s).1
      rw [← mul_assoc, ← mul_assoc, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ sp
      by_cases k : ∃ l < 3, ((s, s * t) : PQ) ∈ Band b15 l
      · obtain ⟨l, l3, k⟩ := k; exact (base s s0 s1 l l3 k).1
      · push Not at k; rw [hh_out _ _ k]; positivity
    refine this.trans ?_
    rw [intervalIntegral.integral_add ((ii_Ic _ _ _ _).const_mul _) ((ii_Ic _ _ _ _).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  · intro hM
    have iL : ∀ l ∈ range 3, IntervalIntegrable (fun s => La l * (Io (b1 w l) (min (b1 w (l + 1)) 1) s * s)) volume (55 / 64) 1 := fun l _ => (ii_Io _ _ _ _).const_mul _
    have iS : IntervalIntegrable (fun s => ∑ l ∈ range 3, La l * (Io (b1 w l) (min (b1 w (l + 1)) 1) s * s)) volume (55 / 64) 1 := by
      have := IntervalIntegrable.sum (range 3) iL
      exact this.congr (fun s _ => by simp only [Finset.sum_apply])
    have := Gd_le pS qS (x := x) (t := t) ((((ii_Ic (m1 - E1) m1 _ _).const_mul 142922).add ((ii_Ic (m2 - E2) m2 _ _).const_mul 1954230)).sub iS) fun s s0 s1 => by
      have sp : 0 ≤ s := by linarith
      have c1 := (Ic_mem (m1 - E1) m1 s).1; have c2 := (Ic_mem (m2 - E2) m2 s).1
      have hs2 : s ^ 2 < 1 := by nlinarith
      have e : 142922 * (Ic (m1 - E1) m1 s * s) + 1954230 * (Ic (m2 - E2) m2 s * s) - ∑ l ∈ range 3, La l * (Io (b1 w l) (min (b1 w (l + 1)) 1) s * s) =
          (142922 * Ic (m1 - E1) m1 s + 1954230 * Ic (m2 - E2) m2 s - ∑ l ∈ range 3, La l * Io (b1 w l) (min (b1 w (l + 1)) 1) s) * s := by
        rw [sub_mul, sum_mul]; congr 1
        · ring
        · exact sum_congr rfl fun l _ => by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ sp
      have io : ∀ l, Io (b1 w l) (min (b1 w (l + 1)) 1) s ≠ 0 → ((s, s * t) : PQ) ∈ Band b15 l := fun l h0 => by
        have : s ∈ {s : ℝ | b1 w l ≤ s ^ 2 ∧ s ^ 2 < min (b1 w (l + 1)) 1} := by by_contra hh; exact h0 (Set.indicator_of_notMem hh _)
        exact (mem_Band_ray (by linarith) s1 t0 t1 l).2 ⟨this.1, this.2.trans_le (min_le_left _ _)⟩
      by_cases k : ∃ l < 3, ((s, s * t) : PQ) ∈ Band b15 l
      · obtain ⟨l, l3, k⟩ := k
        have h1 := (base s s0 s1 l l3 k).2 (hM s (by linarith))
        have h2 : ∑ l ∈ range 3, La l * Io (b1 w l) (min (b1 w (l + 1)) 1) s ≤ La l := by
          rw [sum_eq_single l]
          · exact mul_le_of_le_one_right (La0 l) (Io_mem _ _ _).2
          · intro m _ hm
            by_contra hh
            have km := io m (fun h0 => hh (by rw [h0, mul_zero]))
            rcases lt_or_gt_of_ne hm with e | e
            · exact absurd (km.2.2.trans_le (b15_mono e)) (not_lt.2 k.2.1)
            · exact absurd (k.2.2.trans_le (b15_mono e)) (not_lt.2 km.2.1)
          · intro k; exact absurd (mem_range.2 l3) k
        linarith
      · push Not at k; rw [hh_out _ _ k]
        have : ∑ l ∈ range 3, La l * Io (b1 w l) (min (b1 w (l + 1)) 1) s = 0 := sum_eq_zero fun l hl => by
          by_contra hh; exact k l (mem_range.1 hl) (io l (fun h0 => hh (by rw [h0, mul_zero])))
        rw [this]; linarith
    refine this.trans ?_
    rw [intervalIntegral.integral_sub (((ii_Ic _ _ _ _).const_mul _).add ((ii_Ic _ _ _ _).const_mul _)) iS, intervalIntegral.integral_add ((ii_Ic _ _ _ _).const_mul _) ((ii_Ic _ _ _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum iL]
    have hS : (∑ l ∈ range 3, La l * hl w l) / 2 ≤ ∑ l ∈ range 3, ∫ s in (55 / 64 : ℝ)..1, La l * (Io (b1 w l) (min (b1 w (l + 1)) 1) s * s) := by
      rw [sum_div]; refine sum_le_sum fun l _ => ?_
      rw [intervalIntegral.integral_const_mul, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (La0 l)
      unfold hl
      rcases le_total (min (b1 w (l + 1)) 1) (b1 w l) with k | k
      · rw [max_eq_left (by linarith), zero_div]
        refine intervalIntegral.integral_nonneg (by norm_num) fun s hs => mul_nonneg (Io_mem _ _ _).1 (by linarith [hs.1])
      · rw [max_eq_right (by linarith)]
        exact int_Io_ge k (b1_ge w0 w2 l) (min_le_right _ _)
    linarith

/-- **the products, one direction** -/
theorem Gd_B {x : PQ} {t E0 E1 E2 : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 3) (e0 : 0 ≤ E0) (e1 : 0 ≤ E1) (e2 : 0 ≤ E2)
    (h : ∀ s, 0 < s → s < 1 → s ^ 2 ≤ b1 (1 + 3 * t ^ 2) 3 → fN x (s, s * t) = 1 → s ^ 2 - b1 (1 + 3 * t ^ 2) 0 ≤ E0 ∧ s ^ 2 - b1 (1 + 3 * t ^ 2) 1 ≤ E1 ∧ s ^ 2 - b1 (1 + 3 * t ^ 2) 2 ≤ E2) :
    Gd 0 kB x t ≤ (172 * E0 + 1561 * E1 + 22087 * E2) / 2 := by
  obtain ⟨w1, w2⟩ := wt_mem t0 t1
  set w := 1 + 3 * t ^ 2 with hw
  have w0 : 0 < w := by linarith
  have bm := b1_mono w0
  have bp : ∀ l, 0 ≤ b1 w l := fun l => (by norm_num : (0:ℝ) ≤ 3 / 4).trans (b1_ge w0 w2 l)
  have I0 := int_Ic_le (α := b1 w 0) (β := b1 w 0 + E0) (by linarith) (by linarith [bp 0])
  have I1 := int_Ic_le (α := b1 w 1) (β := b1 w 1 + E1) (by linarith) (by linarith [bp 1])
  have I2 := int_Ic_le (α := b1 w 2) (β := b1 w 2 + E2) (by linarith) (by linarith [bp 2])
  have := Gd_le 0 kB (x := x) (t := t) ((((ii_Ic (b1 w 0) (b1 w 0 + E0) _ _).const_mul 172).add ((ii_Ic (b1 w 1) (b1 w 1 + E1) _ _).const_mul 1561)).add ((ii_Ic (b1 w 2) (b1 w 2 + E2) _ _).const_mul 22087)) fun s s0 s1 => by
    have sp : 0 < s := by linarith
    have c0 := (Ic_mem (b1 w 0) (b1 w 0 + E0) s).1; have c1 := (Ic_mem (b1 w 1) (b1 w 1 + E1) s).1; have c2 := (Ic_mem (b1 w 2) (b1 w 2 + E2) s).1
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ sp.le
    by_cases k : ∃ l < 3, ((s, s * t) : PQ) ∈ Band b15 l
    · obtain ⟨l, l3, k⟩ := k
      have hr := (mem_Band_ray sp s1 t0 t1 l).1 k
      rw [hh_band _ _ l3 k, Pi.zero_apply, zero_mul, zero_add]
      by_cases hN : fN x (s, s * t) = 1
      · obtain ⟨k0, k1, k2⟩ := h s sp s1 (hr.2.le.trans (bm (by omega))) hN
        have ic : ∀ m E, m ≤ l → s ^ 2 - b1 w m ≤ E → Ic (b1 w m) (b1 w m + E) s = 1 := fun m E hm hE =>
          Set.indicator_of_mem (show s ∈ {s : ℝ | b1 w m ≤ s ^ 2 ∧ s ^ 2 ≤ b1 w m + E} from ⟨(bm hm).trans hr.1, by linarith⟩) _
        rw [hN, mul_one, ic 0 E0 (by omega) k0]
        interval_cases l
        · unfold kB; norm_num; linarith
        · rw [ic 1 E1 le_rfl k1]; unfold kB; norm_num; linarith
        · rw [ic 1 E1 (by norm_num) k1, ic 2 E2 le_rfl k2]; unfold kB; norm_num
      · have : fN x (s, s * t) = 0 := by unfold fN at hN ⊢; split_ifs at hN ⊢ <;> simp_all
        rw [this]; linarith
    · push Not at k; rw [hh_out _ _ k]; positivity
  refine this.trans ?_
  rw [intervalIntegral.integral_add (((ii_Ic _ _ _ _).const_mul _).add ((ii_Ic _ _ _ _).const_mul _)) ((ii_Ic _ _ _ _).const_mul _), intervalIntegral.integral_add ((ii_Ic _ _ _ _).const_mul _) ((ii_Ic _ _ _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith
end SigmaFifteen.FarR.OneB
