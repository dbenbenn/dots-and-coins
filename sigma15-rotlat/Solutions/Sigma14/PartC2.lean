import Solutions.Sigma14.CertDefs
import Solutions.Sigma14.PartA1
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.IntervalCases

/-!
# One sector from sound rays

A cell of directions `[v1, v2]` is parametrized by `y = α (1, v1) + β (1, v2)`, `α, β ≥ 0`. A hint tree gives a triangle containing
the cell of `Core`; the ray data give a triangle without a point of `KD D`.
-/

set_option autoImplicit false

noncomputable section

namespace SigmaFourteen.PartC2

open MeasureTheory Set

/-! ### Areas of triangles -/

/-- closed and open standard triangles with legs `a`, `b` -/
def Sc (a b : ℝ) : Set PQ := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 * b + x.2 * a ≤ a * b}
def So (a b : ℝ) : Set PQ := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 * b + x.2 * a < a * b}

lemma measurableSet_Sc (a b : ℝ) : MeasurableSet (Sc a b) :=
  (measurableSet_le measurable_const measurable_fst).inter ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le (f := fun x : PQ => x.1 * b + x.2 * a) (by fun_prop) measurable_const))
lemma measurableSet_So (a b : ℝ) : MeasurableSet (So a b) :=
  (measurableSet_le measurable_const measurable_fst).inter ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt (f := fun x : PQ => x.1 * b + x.2 * a) (by fun_prop) measurable_const))

lemma volume_Sc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : volume (Sc a b) = ENNReal.ofReal (a * b / 2) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_Sc a b)]
  have h : ∀ p : ℝ, volume (Prod.mk p ⁻¹' Sc a b) = (Icc 0 a).indicator (fun p => ENNReal.ofReal (b - p * (b / a))) p := by
    intro p
    by_cases hp : p ∈ Icc 0 a
    · rw [indicator_of_mem hp]
      have : Prod.mk p ⁻¹' Sc a b = Icc 0 (b - p * (b / a)) := by
        ext q
        have e : b - p * (b / a) = (a * b - p * b) / a := by field_simp
        simp only [Sc, mem_preimage, mem_ofPred_eq, mem_Icc, e, le_div_iff₀ ha]
        exact ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hp.1, h.1, by linarith [h.2]⟩⟩
      rw [this, Real.volume_Icc, sub_zero]
    · rw [indicator_of_notMem hp]
      have : Prod.mk p ⁻¹' Sc a b = ∅ := by
        refine eq_empty_of_forall_notMem fun q hq => hp ?_
        obtain ⟨h1, h2, h3⟩ := hq
        simp only at h1 h2 h3
        exact ⟨h1, le_of_mul_le_mul_right (by nlinarith [mul_nonneg h2 ha.le]) hb⟩
      rw [this, measure_empty]
  simp only [h]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_sub (by simp)
      (by exact (continuous_id.mul continuous_const).intervalIntegrable _ _), intervalIntegral.integral_mul_const, integral_id]
    simp
    field_simp
    ring
  · exact (Continuous.integrableOn_Icc (by fun_prop))
  · refine (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun p hp => ?_)
    have : p * (b / a) ≤ a * (b / a) := mul_le_mul_of_nonneg_right hp.2 (by positivity)
    rw [mul_div_cancel₀ _ ha.ne'] at this
    simpa using this

lemma So_empty {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a = 0 ∨ b = 0) : So a b = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨h1, h2, h3⟩ => ?_
  have e : a * b = 0 := by rcases h with h | h <;> simp [h]
  nlinarith [mul_nonneg h1 hb, mul_nonneg h2 ha]

lemma volume_So {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : volume (So a b) = ENNReal.ofReal (a * b / 2) := by
  rcases ha.eq_or_lt with h | ha'
  · rw [So_empty ha hb (.inl h.symm), ← h]; simp
  rcases hb.eq_or_lt with h | hb'
  · rw [So_empty ha hb (.inr h.symm), ← h]; simp
  have hl : ((b, a / 3) : PQ) ≠ 0 := fun h => hb'.ne' (congrArg Prod.fst h)
  have : So a b = Sc a b \ {y : PQ | 2 * ip y (b, a / 3) = 2 * (a * b)} := by
    ext x
    simp only [So, Sc, mem_sdiff, mem_ofPred_eq, ip]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, h3.le⟩, fun h => by linarith⟩
    · rintro ⟨⟨h1, h2, h3⟩, h⟩
      exact ⟨h1, h2, lt_of_le_of_ne h3 fun h' => h (by linarith)⟩
  rw [this, measure_sdiff_null (PartA1.volume_line hl _), volume_Sc ha' hb']

lemma so_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) : x * b + y * a < a * b ↔ x / a + y / b < 1 := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_lt_one (by positivity), mul_comm a y]
lemma sc_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) : x * b + y * a ≤ a * b ↔ x / a + y / b ≤ 1 := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_one (by positivity), mul_comm a y]

lemma pos_of_mem_So {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x : PQ} (h : x ∈ So a b) : 0 < a ∧ 0 < b := by
  constructor
  · refine lt_of_le_of_ne ha fun e => ?_
    rw [So_empty ha hb (.inl e.symm)] at h; exact h
  · refine lt_of_le_of_ne hb fun e => ?_
    rw [So_empty ha hb (.inr e.symm)] at h; exact h

lemma So_subset_Sc {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ a') (h2 : b ≤ b') : So a b ⊆ Sc a' b' := by
  intro x hx
  obtain ⟨pa, pb⟩ := pos_of_mem_So ha hb hx
  obtain ⟨x1, x2, x3⟩ := hx
  refine ⟨x1, x2, (sc_iff (pa.trans_le h1) (pb.trans_le h2) _ _).2 (le_trans ?_ ((so_iff pa pb _ _).1 x3).le)⟩
  gcongr

lemma Sc_subset_Sc {a b a' b' : ℝ} (pa : 0 < a) (pb : 0 < b) (h1 : a ≤ a') (h2 : b ≤ b') : Sc a b ⊆ Sc a' b' := by
  rintro x ⟨x1, x2, x3⟩
  refine ⟨x1, x2, (sc_iff (pa.trans_le h1) (pb.trans_le h2) _ _).2 (le_trans ?_ ((sc_iff pa pb _ _).1 x3))⟩
  gcongr

/-- `(α, β) ↦ α (1, v1) + β (1, v2)` -/
def L (v1 v2 : ℝ) : PQ →ₗ[ℝ] PQ :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![1, 1; v1, v2]

lemma L_apply (v1 v2 : ℝ) (x : PQ) : L v1 v2 x = (x.1 + x.2, x.1 * v1 + x.2 * v2) := by
  rw [L, Matrix.toLin_finTwoProd_apply]; ext <;> simp; ring

lemma volume_L (v1 v2 : ℝ) (h : v1 ≤ v2) (s : Set PQ) : volume (L v1 v2 '' s) = ENNReal.ofReal (v2 - v1) * volume s := by
  have : (volume : Measure PQ).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [Measure.addHaar_image_linearMap, L, LinearMap.det_toLin, Matrix.det_fin_two_of, abs_of_nonneg (by linarith)]
  congr 2; ring

lemma area_Sc_So {v1 v2 z1 z2 k1 k2 : ℝ} (hv : v1 ≤ v2) (k1p : 0 ≤ k1) (k2p : 0 ≤ k2) (h1 : k1 ≤ z1) (h2 : k2 ≤ z2)
    (z1p : 0 < z1) (z2p : 0 < z2) :
    volume (L v1 v2 '' (Sc z1 z2 \ So k1 k2)) = ENNReal.ofReal ((v2 - v1) * ((z1 * z2 - k1 * k2) / 2)) := by
  rw [volume_L _ _ hv, measure_sdiff (So_subset_Sc k1p k2p h1 h2) (measurableSet_So _ _).nullMeasurableSet
    (by rw [volume_So k1p k2p]; simp), volume_Sc z1p z2p, volume_So k1p k2p, ← ENNReal.ofReal_sub _ (by positivity),
    ← ENNReal.ofReal_mul (by linarith)]
  congr 2; ring

lemma area_So_Sc {v1 v2 z1 z2 e1 e2 : ℝ} (hv : v1 ≤ v2) (h1 : z1 ≤ e1) (h2 : z2 ≤ e2)
    (z1p : 0 < z1) (z2p : 0 < z2) :
    ENNReal.ofReal ((v2 - v1) * ((e1 * e2 - z1 * z2) / 2)) ≤ volume (L v1 v2 '' (So e1 e2 \ Sc z1 z2)) := by
  have e1p := z1p.trans_le h1
  have e2p := z2p.trans_le h2
  rw [volume_L _ _ hv]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (le_measure_sdiff) _)
  rw [volume_Sc z1p z2p, volume_So e1p.le e2p.le, ← ENNReal.ofReal_sub _ (by positivity),
    ← ENNReal.ofReal_mul (by linarith)]
  congr 2; ring

/-! ### Cones -/

lemma mem_Cone_iff {v1 v2 : ℝ} (h : v1 < v2) (y : PQ) :
    y ∈ Cone v1 v2 ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧ y = L v1 v2 (a, b) := by
  have hd : 0 < v2 - v1 := by linarith
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨(v2 * y.1 - y.2) / (v2 - v1), (y.2 - v1 * y.1) / (v2 - v1), div_nonneg (by linarith) hd.le,
      div_nonneg (by linarith) hd.le, ?_, ?_⟩
    · rw [← add_div]; exact div_pos (by nlinarith) hd
    · rw [L_apply]; ext <;> simp <;> field_simp <;> ring
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    rw [L_apply]
    exact ⟨hab, by simp only; nlinarith [mul_nonneg hb hd.le], by simp only; nlinarith [mul_nonneg ha hd.le]⟩

lemma Cone_union {v1 v v2 : ℝ} : Cone v1 v2 ⊆ Cone v1 v ∪ Cone v v2 := by
  rintro y ⟨h0, h1, h2⟩
  rcases le_total y.2 (v * y.1) with h | h
  exacts [.inl ⟨h0, h1, h⟩, .inr ⟨h0, h, h2⟩]

lemma measurableSet_Cone (v1 v2 : ℝ) : MeasurableSet (Cone v1 v2) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le (by fun_prop) measurable_snd).inter (measurableSet_le measurable_snd (by fun_prop)))

lemma split_le (A : Set PQ) (hA : volume A ≠ ⊤) {v1 v v2 : ℝ} :
    volume.real (A ∩ Cone v1 v2) ≤ volume.real (A ∩ Cone v1 v) + volume.real (A ∩ Cone v v2) := by
  refine le_trans (measureReal_mono ?_ ?_) (measureReal_union_le _ _)
  · rw [← inter_union_distrib_left]; exact inter_subset_inter_right _ Cone_union
  · rw [← inter_union_distrib_left]; exact ne_top_of_le_ne_top hA (measure_mono inter_subset_left)

lemma le_split (A : Set PQ) (hA : volume A ≠ ⊤) {v1 v v2 : ℝ} (h1 : v1 ≤ v) (h2 : v ≤ v2) :
    volume.real (A ∩ Cone v1 v) + volume.real (A ∩ Cone v v2) ≤ volume.real (A ∩ Cone v1 v2) := by
  have hf : ∀ s, volume (A ∩ s) ≠ ⊤ := fun s => ne_top_of_le_ne_top hA (measure_mono inter_subset_left)
  have hl : ((-v, 1 / 3) : PQ) ≠ 0 := fun h => by simpa using congrArg Prod.snd h
  have key : volume (A ∩ Cone v1 v) + volume (A ∩ Cone v v2) ≤ volume (A ∩ Cone v1 v2) := by
    rw [← measure_inter_add_sdiff (A ∩ Cone v1 v2) (measurableSet_Cone v1 v)]
    refine add_le_add (measure_mono ?_) ?_
    · rintro y ⟨hy, h⟩
      exact ⟨⟨hy, h.1, h.2.1, h.2.2.trans (mul_le_mul_of_nonneg_right h2 h.1.le)⟩, h⟩
    · rw [← measure_sdiff_null (PartA1.volume_line hl 0)]
      refine measure_mono ?_
      rintro y ⟨⟨hy, h⟩, hn⟩
      refine ⟨⟨hy, h.1, (mul_le_mul_of_nonneg_right h1 h.1.le).trans h.2.1, h.2.2⟩, fun h' => hn ?_⟩
      have := h.2.1
      have := h'.2.2
      simp only [mem_ofPred_eq, ip]
      linarith
  simp only [Measure.real]
  rw [← ENNReal.toReal_add (hf _) (hf _)]
  exact ENNReal.toReal_mono (hf _) key

/-! ### The hexagon in the sector -/

lemma mem_Hex_of {y : PQ} (h2 : 0 ≤ y.2) (h3 : 3 * y.2 ≤ y.1) (h1 : y.1 ≤ 1) : y ∈ Hex := by
  intro i j
  have a1 : (2 : ℤ) * (2 * i + j) ≤ (2 * i + j) ^ 2 + 3 * j ^ 2 := by
    rcases lt_trichotomy j 0 with hj | rfl | hj
    · nlinarith [sq_nonneg (2 * i + j - 1)]
    · rcases le_or_gt i 0 with h | h <;> nlinarith
    · nlinarith [sq_nonneg (2 * i + j - 1)]
  have a2 : (2 : ℤ) * (2 * i + j + j) ≤ (2 * i + j) ^ 2 + 3 * j ^ 2 := by
    rcases lt_trichotomy j 0 with hj | rfl | hj
    · nlinarith [sq_nonneg (2 * i + j - 1)]
    · rcases le_or_gt i 0 with h | h <;> nlinarith
    · nlinarith [sq_nonneg (2 * i + j - 1)]
  have b1 : (2 : ℝ) * (2 * i + j) ≤ (2 * i + j) ^ 2 + 3 * j ^ 2 := by exact_mod_cast a1
  have b2 : (2 : ℝ) * (2 * i + j + j) ≤ (2 * i + j) ^ 2 + 3 * j ^ 2 := by exact_mod_cast a2
  have b0 : (0 : ℝ) ≤ (2 * i + j) ^ 2 + 3 * j ^ 2 := by positivity
  simp only [ip, nsq, latPt]
  nlinarith [mul_le_mul_of_nonneg_left b1 (sub_nonneg.2 h3), mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ 3 * y.2),
    mul_nonneg (sub_nonneg.2 h1) b0]

lemma fst_le_of_Hex {y : PQ} (h : y ∈ Hex) : y.1 ≤ 1 := by
  have := h 1 0
  simp only [ip, nsq, latPt] at this
  push_cast at this
  linarith

lemma volume_Hex_ne : volume Hex ≠ ⊤ := by rw [PartA1.volume_Hex]; simp
lemma volume_KD_ne (D : Set PQ) : volume (KD D) ≠ ⊤ :=
  ne_top_of_le_ne_top volume_Hex_ne (measure_mono fun _ h => h.1.1)
lemma volume_ED_ne (D : Set PQ) : volume (ED D) ≠ ⊤ :=
  ne_top_of_le_ne_top volume_Hex_ne (measure_mono fun _ h => h.1)

/-! ### One cell -/

/-- `Core` in the cone lies in the triangle with legs `z1`, `z2` -/
def ZOK (v1 v2 z1 z2 : ℝ) : Prop := 0 < z1 ∧ 0 < z2 ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → L v1 v2 (a, b) ∈ Core → (a, b) ∈ Sc z1 z2

lemma ZOK_one (v1 v2 : ℝ) : ZOK v1 v2 1 1 := by
  refine ⟨one_pos, one_pos, fun a b ha hb h => ⟨ha, hb, ?_⟩⟩
  have := fst_le_of_Hex h.1
  rw [L_apply] at this
  simpa using this

lemma ZOK_line {v1 v2 z1 z2 n : ℝ} (h1 : 0 ≤ v1) (h2 : 0 ≤ v2) (hn : 0 ≤ n) (z1p : 0 < z1) (z2p : 0 < z2)
    (c1 : cap * (1 + 3 * n ^ 2) ≤ (z1 * (1 + 3 * v1 * n)) ^ 2) (c2 : cap * (1 + 3 * n ^ 2) ≤ (z2 * (1 + 3 * v2 * n)) ^ 2) :
    ZOK v1 v2 z1 z2 := by
  refine ⟨z1p, z2p, fun a b ha hb h => ⟨ha, hb, ?_⟩⟩
  have hc := h.2
  rw [L_apply] at hc
  simp only [nsq] at hc
  have g1 : 0 < 1 + 3 * v1 * n := by positivity
  have g2 : 0 < 1 + 3 * v2 * n := by positivity
  generalize hg1 : 1 + 3 * v1 * n = g at *
  generalize hg2 : 1 + 3 * v2 * n = g' at *
  set P := a * g + b * g' with hP
  have P0 : 0 ≤ P := by positivity
  have hP2 : P ^ 2 ≤ cap * (1 + 3 * n ^ 2) := by
    have : P = (a + b) + 3 * (a * v1 + b * v2) * n := by rw [hP, ← hg1, ← hg2]; ring
    rw [this]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
    nlinarith [sq_nonneg ((a + b) * n - (a * v1 + b * v2))]
  have p1 : P ≤ z1 * g := abs_le_of_sq_le_sq' (hP2.trans c1) (by positivity) |>.2
  have p2 : P ≤ z2 * g' := abs_le_of_sq_le_sq' (hP2.trans c2) (by positivity) |>.2
  simp only
  rcases P0.eq_or_lt with h0 | h0
  · have a0 : a * g = 0 := by nlinarith [mul_nonneg ha g1.le, mul_nonneg hb g2.le]
    have b0 : b * g' = 0 := by nlinarith [mul_nonneg ha g1.le, mul_nonneg hb g2.le]
    rw [(mul_eq_zero.1 a0).resolve_right g1.ne', (mul_eq_zero.1 b0).resolve_right g2.ne']
    simp; positivity
  · rw [sc_iff z1p z2p]
    have e1 : a / z1 * P ≤ a * g := by
      calc a / z1 * P ≤ a / z1 * (z1 * g) := by gcongr
        _ = a * g := by field_simp
    have e2 : b / z2 * P ≤ b * g' := by
      calc b / z2 * P ≤ b / z2 * (z2 * g') := by gcongr
        _ = b * g' := by field_simp
    exact le_of_mul_le_mul_right (by linarith : (a / z1 + b / z2) * P ≤ 1 * P) h0

lemma ip_L (v1 v2 a b : ℝ) (z : PQ) : ip (L v1 v2 (a, b)) z = a * ip (dir v1) z + b * ip (dir v2) z := by
  rw [L_apply]; simp only [ip, dir]; ring

lemma nsq_L (v1 v2 a b : ℝ) : nsq (L v1 v2 (a, b)) =
    a ^ 2 * nsq (dir v1) + 2 * (a * b) * (1 + 3 * (v1 * v2)) + b ^ 2 * nsq (dir v2) := by
  rw [L_apply]; simp only [nsq, dir]; ring

lemma sqrt_nsq_L {v1 v2 a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(nsq (L v1 v2 (a, b))) ≤ a * √(nsq (dir v1)) + b * √(nsq (dir v2)) := by
  have n1 := PartA1.nsq_nonneg (dir v1)
  have n2 := PartA1.nsq_nonneg (dir v2)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : 1 + 3 * (v1 * v2) ≤ √(nsq (dir v1)) * √(nsq (dir v2)) := by
    rw [← Real.sqrt_mul n1]
    refine Real.le_sqrt_of_sq_le ?_
    simp only [nsq, dir]; nlinarith [sq_nonneg (v1 - v2)]
  rw [nsq_L]
  nlinarith [Real.sq_sqrt n1, Real.sq_sqrt n2, mul_le_mul_of_nonneg_left h (mul_nonneg ha hb)]

lemma nsq_pos {z : PQ} (h : z ≠ 0) : 0 < nsq z := by
  refine lt_of_le_of_ne (PartA1.nsq_nonneg z) fun e => h ?_
  simp only [nsq] at e
  have h1 : z.1 ^ 2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  have h2 : z.2 ^ 2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h1) (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-- `k` is a safe distance in the direction `v` -/
def Safe (D : Set PQ) (v k : ℝ) : Prop := (∀ z ∈ D, 2 * k * ip (dir v) z ≤ nsq z) ∧ (0 ∈ D → k = 0)

lemma Safe.mono {D : Set PQ} {v k k' : ℝ} (h : Safe D v k) (h0 : 0 ≤ k') (hk : k' ≤ k) : Safe D v k' := by
  refine ⟨fun z hz => ?_, fun h' => le_antisymm (hk.trans (h.2 h').le) h0⟩
  have := h.1 z hz
  rcases le_total 0 (ip (dir v) z) with hi | hi
  · nlinarith [mul_le_mul_of_nonneg_right hk hi]
  · nlinarith [PartA1.nsq_nonneg z, mul_nonneg h0 (neg_nonneg.2 hi)]

lemma safe_lt {D : Set PQ} {v1 v2 k1 k2 a b : ℝ} (h1 : Safe D v1 k1) (h2 : Safe D v2 k2) (k1p : 0 ≤ k1) (k2p : 0 ≤ k2)
    (h : (a, b) ∈ So k1 k2) {z : PQ} (hz : z ∈ D) : 2 * ip (L v1 v2 (a, b)) z < nsq z := by
  obtain ⟨p1, p2⟩ := pos_of_mem_So k1p k2p h
  have hz0 : z ≠ 0 := by rintro rfl; exact p1.ne' (h1.2 hz)
  have hn := nsq_pos hz0
  obtain ⟨ha, hb, hs⟩ := h
  have hs' := (so_iff p1 p2 _ _).1 hs
  simp only at ha hb hs'
  have e1 : 2 * (a * ip (dir v1) z) ≤ a / k1 * nsq z := by
    calc _ = a / k1 * (2 * k1 * ip (dir v1) z) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1.1 z hz) (by positivity)
  have e2 : 2 * (b * ip (dir v2) z) ≤ b / k2 * nsq z := by
    calc _ = b / k2 * (2 * k2 * ip (dir v2) z) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.1 z hz) (by positivity)
  rw [ip_L]
  nlinarith [mul_lt_mul_of_pos_right hs' hn]

lemma toReal_le {s : Set PQ} {x : ℝ} (hx : 0 ≤ x) (h : volume s ≤ ENNReal.ofReal x) : volume.real s ≤ x := by
  rw [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal hx h

lemma cellK_safe {D : Set PQ} {v1 v2 z1 z2 k1 k2 : ℝ} (hv : v1 < v2) (hz : ZOK v1 v2 z1 z2)
    (h1 : Safe D v1 k1) (h2 : Safe D v2 k2) (k1p : 0 ≤ k1) (k2p : 0 ≤ k2) (l1 : k1 ≤ z1) (l2 : k2 ≤ z2) :
    volume.real (KD D ∩ Cone v1 v2) ≤ (v2 - v1) * ((z1 * z2 - k1 * k2) / 2) := by
  have hm : k1 * k2 ≤ z1 * z2 := mul_le_mul l1 l2 k2p hz.1.le
  refine toReal_le (mul_nonneg (by linarith) (by linarith)) ?_
  rw [← area_Sc_So hv.le k1p k2p l1 l2 hz.1 hz.2.1]
  refine measure_mono ?_
  rintro y ⟨hy, hc⟩
  obtain ⟨a, b, ha, hb, -, rfl⟩ := (mem_Cone_iff hv y).1 hc
  refine ⟨(a, b), ⟨hz.2.2 a b ha hb hy.1, fun hs => ?_⟩, rfl⟩
  obtain ⟨z, hzD, hz'⟩ := hy.2.2.2
  exact absurd (safe_lt h1 h2 k1p k2p hs hzD) (not_lt.2 hz')

lemma cellK_unit {D : Set PQ} {v1 v2 z1 z2 k1 k2 : ℝ} (hv : v1 < v2) (hz : ZOK v1 v2 z1 z2)
    (h1 : k1 ^ 2 * nsq (dir v1) = 1) (h2 : k2 ^ 2 * nsq (dir v2) = 1) (k1p : 0 < k1) (k2p : 0 < k2) (l1 : k1 ≤ z1) (l2 : k2 ≤ z2) :
    volume.real (KD D ∩ Cone v1 v2) ≤ (v2 - v1) * ((z1 * z2 - k1 * k2) / 2) := by
  have hm : k1 * k2 ≤ z1 * z2 := mul_le_mul l1 l2 k2p.le hz.1.le
  refine toReal_le (mul_nonneg (by linarith) (by linarith)) ?_
  rw [← area_Sc_So hv.le k1p.le k2p.le l1 l2 hz.1 hz.2.1]
  refine measure_mono ?_
  rintro y ⟨hy, hc⟩
  obtain ⟨a, b, ha, hb, -, rfl⟩ := (mem_Cone_iff hv y).1 hc
  refine ⟨(a, b), ⟨hz.2.2 a b ha hb hy.1, fun hs => ?_⟩, rfl⟩
  have hs' := (so_iff k1p k2p _ _).1 hs.2.2
  simp only at hs'
  have s1 : √(nsq (dir v1)) = 1 / k1 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (PartA1.nsq_nonneg _) (by positivity)]; field_simp; linarith
  have s2 : √(nsq (dir v2)) = 1 / k2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (PartA1.nsq_nonneg _) (by positivity)]; field_simp; linarith
  have := sqrt_nsq_L (v1 := v1) (v2 := v2) ha hb
  rw [s1, s2, mul_one_div, mul_one_div] at this
  have h1' : (1 : ℝ) ≤ √(nsq (L v1 v2 (a, b))) := Real.one_le_sqrt.2 hy.2.1
  linarith

lemma cellK_zero {D : Set PQ} {v1 v2 : ℝ} (hv : v1 < v2) {z : PQ} (hz : z ∈ D)
    (h1 : √(nsq (dir v1)) * nsq z < 2 * ip (dir v1) z) (h2 : √(nsq (dir v2)) * nsq z < 2 * ip (dir v2) z) :
    volume.real (KD D ∩ Cone v1 v2) = 0 := by
  have : KD D ∩ Cone v1 v2 = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro y ⟨hy, hc⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := (mem_Cone_iff hv y).1 hc
    have h := hy.2.2.1 z hz
    rw [ip_L] at h
    have h3 := mul_le_mul_of_nonneg_right (sqrt_nsq_L (v1 := v1) (v2 := v2) ha hb) (PartA1.nsq_nonneg z)
    rcases ha.eq_or_lt with h0 | h0
    · have : 0 < b := by linarith
      nlinarith [mul_lt_mul_of_pos_left h2 this]
    · nlinarith [mul_lt_mul_of_pos_left h1 h0, mul_le_mul_of_nonneg_left h2.le hb]
  rw [this]; simp

lemma cellE {D : Set PQ} {v1 v2 z1 z2 e1 e2 : ℝ} (v1p : 0 ≤ v1) (hv : v1 < v2) (v2p : v2 ≤ 1 / 3) (hz : ZOK v1 v2 z1 z2)
    (h1 : Safe D v1 e1) (h2 : Safe D v2 e2) (e1p : e1 ≤ 1) (e2p : e2 ≤ 1) (l1 : z1 ≤ e1) (l2 : z2 ≤ e2) :
    (v2 - v1) * ((e1 * e2 - z1 * z2) / 2) ≤ volume.real (ED D ∩ Cone v1 v2) := by
  have p1 := hz.1.trans_le l1
  have p2 := hz.2.1.trans_le l2
  rw [Measure.real, ← ENNReal.ofReal_le_iff_le_toReal
    (ne_top_of_le_ne_top (volume_ED_ne D) (measure_mono inter_subset_left))]
  refine (area_So_Sc hv.le l1 l2 hz.1 hz.2.1).trans (measure_mono ?_)
  rintro _ ⟨⟨a, b⟩, ⟨hs, hn⟩, rfl⟩
  have ha : 0 ≤ a := hs.1
  have hb : 0 ≤ b := hs.2.1
  have hab : 0 < a + b := by
    refine lt_of_le_of_ne (by positivity) fun h => hn ⟨ha, hb, ?_⟩
    have a0 : a = 0 := by linarith
    have b0 : b = 0 := by linarith
    simp only [a0, b0]
    have := mul_pos hz.1 hz.2.1
    simpa using this.le
  have hs1 : a / e1 + b / e2 < 1 := (so_iff p1 p2 _ _).1 hs.2.2
  have hle : a + b ≤ 1 := by
    have : a ≤ a / e1 := le_div_self ha p1 e1p
    have : b ≤ b / e2 := le_div_self hb p2 e2p
    linarith
  have hH : L v1 v2 (a, b) ∈ Hex := by
    rw [L_apply]
    refine mem_Hex_of ?_ ?_ hle
    · simp only; have := v1p.trans hv.le; positivity
    · simp only; nlinarith [mul_le_mul_of_nonneg_left (hv.le.trans v2p) ha, mul_le_mul_of_nonneg_left v2p hb]
  refine ⟨⟨hH, ?_, fun z hzD => safe_lt h1 h2 p1.le p2.le hs hzD⟩, (mem_Cone_iff hv _).2 ⟨a, b, ha, hb, hab, rfl⟩⟩
  exact not_le.1 fun hc => hn (hz.2.2 a b ha hb ⟨hH, hc⟩)

end SigmaFourteen.PartC2
end
