import Solutions.Sigma15R.PrC
/-! # Pairs: the pair term in one direction

Direction `(1, u/3)`, `0 ≤ u ≤ 1`; `ww u = 1 + u²/3` its squared length. `ell l u S`: measure of the squares `σ = s²` of the lengths in the band `l` below `S`. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR
open MeasureTheory SigmaFourteen Finset SigmaFifteen SigmaFifteen.One SigmaFourteen.PartC1

def ww (u : ℝ) : ℝ := 1 + u ^ 2 / 3
theorem ww_pos (u : ℝ) : 0 < ww u := by unfold ww; positivity
theorem b15_pos (l : ℕ) : 0 < b15 l := by unfold b15; positivity
def ell (l : ℕ) (u S : ℝ) : ℝ := max 0 (min (min (b15 (l + 1) / ww u) 1) S - b15 l / ww u)

open Classical in
theorem int_sq {A B S : ℝ} (hA : 0 < A) (_ : 0 < B) : ∫ s in Set.Ioc (0 : ℝ) 1, (if A ≤ s ^ 2 ∧ s ^ 2 < B ∧ s ^ 2 ≤ S then s else 0) = max 0 (min (min B 1) S - A) / 2 := by
  set C := min (min B 1) S
  set m := max A C with hm
  have hAm : A ≤ m := le_max_left _ _
  have m0 : 0 < m := hA.trans_le hAm
  have ne : ∀ c : ℝ, ∀ᵐ s : ℝ, s ≠ c := fun c => measure_eq_zero_iff_ae_notMem.1 (by simp : volume ({c} : Set ℝ) = 0)
  rw [← integral_indicator measurableSet_Ioc]
  have e : ∀ᵐ s : ℝ, (Set.Ioc (0 : ℝ) 1).indicator (fun s => if A ≤ s ^ 2 ∧ s ^ 2 < B ∧ s ^ 2 ≤ S then s else 0) s = (Set.Ioc √A √m).indicator (fun s => s) s := by
    filter_upwards [ne √A, ne √B] with s h1 h2
    have key : (0 < s ∧ s ≤ 1) ∧ (A ≤ s ^ 2 ∧ s ^ 2 < B ∧ s ^ 2 ≤ S) ↔ √A < s ∧ s ≤ √m := by
      constructor
      · rintro ⟨⟨h0, h3⟩, a, b, c⟩
        refine ⟨lt_of_le_of_ne ((Real.sqrt_le_left h0.le).2 a) (Ne.symm h1), Real.le_sqrt_of_sq_le ((le_min (le_min b.le ?_) c).trans (le_max_right _ _))⟩
        nlinarith
      · rintro ⟨a, b⟩
        have h0 : 0 < s := (Real.sqrt_pos.2 hA).trans a
        have a' : A < s ^ 2 := (Real.sqrt_lt' h0).1 a
        have b' : s ^ 2 ≤ m := (Real.le_sqrt h0.le m0.le).1 b
        have mC : m = C := by
          rcases le_total A C with h | h
          · exact max_eq_right h
          · rw [hm, max_eq_left h] at b'; linarith
        rw [mC] at b'
        have c1 : s ^ 2 ≤ B := b'.trans ((min_le_left _ _).trans (min_le_left _ _))
        have c2 : s ^ 2 ≤ 1 := b'.trans ((min_le_left _ _).trans (min_le_right _ _))
        refine ⟨⟨h0, by nlinarith⟩, a'.le, lt_of_le_of_ne c1 fun h => h2 ?_, b'.trans (min_le_right _ _)⟩
        rw [← h, Real.sqrt_sq h0.le]
    simp only [Set.indicator_apply, Set.mem_Ioc]
    by_cases h : √A < s ∧ s ≤ √m
    · obtain ⟨x, y⟩ := key.2 h; rw [if_pos x, if_pos y, if_pos h]
    · rw [if_neg h]
      by_cases x : 0 < s ∧ s ≤ 1
      · rw [if_pos x, if_neg fun y => h (key.1 ⟨x, y⟩)]
      · rw [if_neg x]
  rw [integral_congr_ae e, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (Real.sqrt_le_sqrt hAm), integral_id, Real.sq_sqrt m0.le, Real.sq_sqrt hA.le, hm]
  congr 1
  rcases le_total A C with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
  · rw [max_eq_left h, max_eq_left (by linarith)]; ring

open Classical in
theorem int_ell (l : ℕ) (u S : ℝ) : ∫ s in Set.Ioc (0 : ℝ) 1, (if inB l s (u / 3) ∧ s ^ 2 ≤ S then s else 0) = ell l u S / 2 := by
  have w := ww_pos u
  unfold ell
  rw [← int_sq (div_pos (b15_pos l) w) (div_pos (b15_pos (l + 1)) w)]
  refine integral_congr_ae (.of_forall fun s => ?_)
  have e : s ^ 2 * (1 + 3 * (u / 3) ^ 2) = s ^ 2 * ww u := by unfold ww; ring
  dsimp only
  unfold inB
  simp only [e, div_le_iff₀ w, lt_div_iff₀ w, and_assoc]

open Classical in
theorem ii_ell (l : ℕ) (u S c : ℝ) : IntegrableOn (fun s => if inB l s (u / 3) ∧ s ^ 2 ≤ S then c * s else 0) (Set.Ioc (0 : ℝ) 1) := by
  have m : Measurable fun z : ℝ => z ^ 2 * (1 + 3 * (u / 3) ^ 2) := by fun_prop
  have mB : MeasurableSet {s : ℝ | inB l s (u / 3) ∧ s ^ 2 ≤ S} :=
    ((measurableSet_le measurable_const m).inter (measurableSet_lt m measurable_const)).inter (measurableSet_le (measurable_id.pow_const 2) measurable_const)
  refine Measure.integrableOn_of_bounded (M := |c|) (by simp) (Measurable.ite mB (by fun_prop) measurable_const).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine .of_forall fun s hs => ?_
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs.1]; exact mul_le_of_le_one_right (abs_nonneg _) hs.2
  · simp

open Classical in
/-- **the pair term in the direction `(1, u/3)`** -/
def Jd (x y : PQ) (u : ℝ) : ℝ := ∑ l ∈ range 3, ∫ s in Set.Ioc (0 : ℝ) 1, if inB l s (u / 3) then gK l x y (s, s * (u / 3)) * s else 0

/-- the coefficients of a band -/
def k0 (l : ℕ) : ℝ := (q15 l).K 0 0
def k1 (l : ℕ) : ℝ := (q15 l).K 0 1
def k2 (l : ℕ) : ℝ := (q15 l).K 1 1
theorem k_vals : k0 0 = 149772 / 1048576 ∧ k1 0 = 81521 / 1048576 ∧ k2 0 = -172 / 1048576 ∧ k0 1 = 149054 / 1048576 ∧ k1 1 = 83193 / 1048576 ∧ k2 1 = -1733 / 1048576 ∧
    k0 2 = 129379 / 1048576 ∧ k1 2 = 76848 / 1048576 ∧ k2 2 = -23820 / 1048576 := by
  unfold k0 k1 k2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [q15_K _ (by omega)] <;> norm_num [kI]
theorem k1' {l : ℕ} (hl : l < 3) : ((q15 l).K 1 0 : ℝ) = k1 l := by unfold k1; rw [q15_K _ (by omega), q15_K _ (by omega)]; norm_num

theorem fN_zero_or (x y : PQ) : fN x y = 0 ∨ fN x y = 1 := by unfold fN; split_ifs <;> simp
theorem fM_zero_or (x y : PQ) : fM x y = 0 ∨ fM x y = 1 := by unfold fM; split_ifs <;> simp

theorem gK_eq {l : ℕ} (hl : l < 3) (x y z : PQ) : gK l x y z = -(k0 l * ((fM x z - fN x z) * (fM y z - fN y z)) + k1 l * ((fM x z - fN x z) * fN y z + fN x z * (fM y z - fN y z)) + k2 l * (fN x z * fN y z)) := by
  unfold gK
  simp only [Fin.sum_univ_two, fDN, k1' hl, if_true, show ¬ ((1 : Fin 2) = 0) by decide, if_false]
  unfold k0 k2; rw [show (q15 l).K 0 1 = k1 l from rfl]; ring

theorem gC_nonneg (l : ℕ) : 0 ≤ ∑ i, ∑ j, |((q15 l).K i j : ℝ)| := (abs_nonneg _).trans (gK_bd l 0 0 0)

/-- outside the disk, `N ≤ M` -/
theorem fN_le_fM {y : PQ} (hy : 1 ≤ nsq y) (x : PQ) : fN x y ≤ fM x y := by
  have h := (fDN_mem (a := 0) (x := x) hy).1
  simp only [fDN, if_true] at h; linarith

theorem signs {l : ℕ} (hl : l < 3) : 0 ≤ k0 l ∧ 0 ≤ k1 l ∧ k2 l ≤ 0 ∧ 0 ≤ k0 l - k1 l ∧ k0 l - k1 l ≤ k1 l - k2 l := by
  obtain ⟨a, b, c, d, e, f, g, h, i⟩ := k_vals
  interval_cases l <;> simp only [a, b, c, d, e, f, g, h, i] <;> norm_num

/-- a partner that does not reach: no contribution -/
theorem gK_bad {l : ℕ} (hl : l < 3) {x y z : PQ} (hz : 1 ≤ nsq z) (h : fM x z = 0 ∨ fM y z = 0) : gK l x y z = 0 := by
  rw [gK_eq hl]
  have a := fN_le_fM hz x; have b := fN_le_fM hz y
  have a0 := (OneArc.fN_mem x z).1; have b0 := (OneArc.fN_mem y z).1
  rcases h with h | h
  · have : fN x z = 0 := by linarith
    rw [h, this]; ring
  · have : fN y z = 0 := by linarith
    rw [h, this]; ring

theorem gK_le_NN {l : ℕ} (hl : l < 3) {x y z : PQ} (hz : 1 ≤ nsq z) : gK l x y z ≤ -k2 l * (fN x z * fN y z) := by
  rw [gK_eq hl]
  obtain ⟨s0, s1, -, -, -⟩ := signs hl
  have a := sub_nonneg.2 (fN_le_fM hz x); have b := sub_nonneg.2 (fN_le_fM hz y)
  have a0 := (OneArc.fN_mem x z).1; have b0 := (OneArc.fN_mem y z).1
  nlinarith [mul_nonneg s0 (mul_nonneg a b), mul_nonneg s1 (mul_nonneg a b0), mul_nonneg s1 (mul_nonneg a0 b)]

/-- both partners reach: the weights may be given to the partners in any order -/
theorem gK_le {l : ℕ} (hl : l < 3) {x y z : PQ} (hx : fM x z = 1) (hy : fM y z = 1) :
    gK l x y z ≤ -k0 l + (k0 l - k1 l) * fN x z + (k1 l - k2 l) * fN y z ∧ gK l x y z ≤ -k0 l + (k1 l - k2 l) * fN x z + (k0 l - k1 l) * fN y z := by
  rw [gK_eq hl, hx, hy]
  obtain ⟨-, -, -, s3, s4⟩ := signs hl
  rcases fN_zero_or x z with a | a <;> rcases fN_zero_or y z with b | b <;> rw [a, b] <;> constructor <;> linarith

/-- `V` with the weights `p` for `x` and `q` for `y` -/
def Vd (p q : ℕ → ℝ) (u Sx Sy : ℝ) : ℝ := ∑ l ∈ range 3, (-(k0 l * ell l u 1) + p l * ell l u Sx + q l * ell l u Sy)
def wA (l : ℕ) : ℝ := k0 l - k1 l
def wB (l : ℕ) : ℝ := k1 l - k2 l

theorem inB_nsq {l : ℕ} {s u : ℝ} (h : inB l s (u / 3)) : 1 ≤ nsq ((s, s * (u / 3)) : PQ) := by
  have e : nsq ((s, s * (u / 3)) : PQ) = s ^ 2 * (1 + 3 * (u / 3) ^ 2) := by simp only [nsq]; ring
  rw [e]
  have : (1 : ℝ) ≤ b15 l := by unfold b15; linarith [show (0 : ℝ) ≤ l / 36 by positivity]
  exact this.trans h.1

open Classical in
theorem ii_J (l : ℕ) (x y : PQ) (u : ℝ) : IntegrableOn (fun s => if inB l s (u / 3) then gK l x y (s, s * (u / 3)) * s else 0) (Set.Ioc (0 : ℝ) 1) := by
  have m : Measurable fun z : ℝ => z ^ 2 * (1 + 3 * (u / 3) ^ 2) := by fun_prop
  have mB : MeasurableSet {s : ℝ | inB l s (u / 3)} := (measurableSet_le measurable_const m).inter (measurableSet_lt m measurable_const)
  have mg : Measurable fun s : ℝ => gK l x y (s, s * (u / 3)) := (measurable_gK l x y).comp (measurable_id.prodMk (measurable_id.mul_const _))
  refine Measure.integrableOn_of_bounded (M := ∑ i, ∑ j, |((q15 l).K i j : ℝ)|) (by simp) (Measurable.ite mB (mg.mul measurable_id) measurable_const).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine .of_forall fun s hs => ?_
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs.1]; exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans (gK_bd _ _ _ _)
  · rw [norm_zero]; exact gC_nonneg l

/-- **bad direction** -/
theorem Jd_bad {x y : PQ} {u : ℝ} (h : ∀ s : ℝ, 0 < s → fM x (s, s * (u / 3)) = 0 ∨ fM y (s, s * (u / 3)) = 0) : Jd x y u = 0 := by
  classical
  unfold Jd
  refine sum_eq_zero fun l hl => ?_
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  split_ifs with hb
  · rw [gK_bad (mem_range.1 hl) (inB_nsq hb) (h s hs.1), zero_mul]
  · rfl

/-- **good direction** -/
theorem Jd_good {x y : PQ} {u Sx Sy : ℝ} (hx : ∀ s : ℝ, 0 < s → fM x (s, s * (u / 3)) = 1) (hy : ∀ s : ℝ, 0 < s → fM y (s, s * (u / 3)) = 1)
    (nx : ∀ s : ℝ, 0 < s → s ≤ 1 → fN x (s, s * (u / 3)) = 1 → s ^ 2 ≤ Sx) (ny : ∀ s : ℝ, 0 < s → s ≤ 1 → fN y (s, s * (u / 3)) = 1 → s ^ 2 ≤ Sy) :
    Jd x y u ≤ Vd wA wB u Sx Sy / 2 ∧ Jd x y u ≤ Vd wB wA u Sx Sy / 2 := by
  classical
  have key : ∀ p q : ℕ → ℝ, (∀ l < 3, 0 ≤ p l ∧ 0 ≤ q l) → (∀ l < 3, ∀ s : ℝ, 0 < s → gK l x y (s, s * (u / 3)) ≤ -k0 l + p l * fN x (s, s * (u / 3)) + q l * fN y (s, s * (u / 3))) → Jd x y u ≤ Vd p q u Sx Sy / 2 := by
    intro p q hpq hg
    unfold Jd Vd
    rw [sum_div]
    refine sum_le_sum fun l hl => ?_
    have hl := mem_range.1 hl
    obtain ⟨p0, q0⟩ := hpq l hl
    have i0 := ii_ell l u 1 (-k0 l); have i1 := ii_ell l u Sx (p l); have i2 := ii_ell l u Sy (q l)
    have cst : ∀ S c : ℝ, ∫ s in Set.Ioc (0 : ℝ) 1, (if inB l s (u / 3) ∧ s ^ 2 ≤ S then c * s else 0) = c * (ell l u S / 2) := fun S c => by
      rw [← int_ell, ← integral_const_mul]; congr 1; funext s; split_ifs <;> simp
    have e : (-(k0 l * ell l u 1) + p l * ell l u Sx + q l * ell l u Sy) / 2 = ∫ s in Set.Ioc (0 : ℝ) 1, ((if inB l s (u / 3) ∧ s ^ 2 ≤ 1 then -k0 l * s else 0) + (if inB l s (u / 3) ∧ s ^ 2 ≤ Sx then p l * s else 0) + (if inB l s (u / 3) ∧ s ^ 2 ≤ Sy then q l * s else 0)) := by
      have e1 := integral_add (i0.add i1) i2
      have e2 := integral_add i0 i1
      simp only [Pi.add_apply] at e1
      rw [e1, e2, cst, cst, cst]; ring
    rw [e]
    refine setIntegral_mono_on (ii_J l x y u) ((i0.add i1).add i2) measurableSet_Ioc fun s hs => ?_
    have s0 := hs.1
    have s1 : s ^ 2 ≤ 1 := by nlinarith [hs.2]
    by_cases hb : inB l s (u / 3)
    · simp only [hb, true_and, if_true, s1]
      have g := mul_le_mul_of_nonneg_right (hg l hl s s0) s0.le
      have a : p l * fN x (s, s * (u / 3)) * s ≤ if s ^ 2 ≤ Sx then p l * s else 0 := by
        rcases fN_zero_or x (s, s * (u / 3)) with h | h
        · rw [h]; split_ifs
          · rw [mul_zero, zero_mul]; exact mul_nonneg p0 s0.le
          · simp
        · rw [if_pos (nx s s0 hs.2 h), h, mul_one]
      have b : q l * fN y (s, s * (u / 3)) * s ≤ if s ^ 2 ≤ Sy then q l * s else 0 := by
        rcases fN_zero_or y (s, s * (u / 3)) with h | h
        · rw [h]; split_ifs
          · rw [mul_zero, zero_mul]; exact mul_nonneg q0 s0.le
          · simp
        · rw [if_pos (ny s s0 hs.2 h), h, mul_one]
      nlinarith
    · simp [hb]
  have sg : ∀ l < 3, 0 ≤ wA l ∧ 0 ≤ wB l := fun l hl => by obtain ⟨-, -, -, a, b⟩ := signs hl; exact ⟨a, a.trans b⟩
  exact ⟨key wA wB sg fun l hl s hs => (gK_le hl (hx s hs) (hy s hs)).1, key wB wA (fun l hl => (sg l hl).symm) fun l hl s hs => (gK_le hl (hx s hs) (hy s hs)).2⟩

/-- the bound that needs nothing -/
def V2 (u : ℝ) : ℝ := ∑ l ∈ range 3, -k2 l * ell l u 1
theorem Jd_le_V2 (x y : PQ) (u : ℝ) : Jd x y u ≤ V2 u / 2 := by
  classical
  unfold Jd V2
  rw [sum_div]
  refine sum_le_sum fun l hl => ?_
  have hl := mem_range.1 hl
  have e : -k2 l * ell l u 1 / 2 = ∫ s in Set.Ioc (0 : ℝ) 1, (if inB l s (u / 3) ∧ s ^ 2 ≤ 1 then -k2 l * s else 0) := by
    rw [mul_div_assoc, ← int_ell, ← integral_const_mul]; congr 1; funext s; split_ifs <;> simp
  rw [e]
  refine setIntegral_mono_on (ii_J l x y u) (ii_ell l u 1 _) measurableSet_Ioc fun s hs => ?_
  have s1 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  by_cases hb : inB l s (u / 3)
  · simp only [hb, true_and, if_true, s1]
    refine mul_le_mul_of_nonneg_right ((gK_le_NN hl (inB_nsq hb)).trans (mul_le_of_le_one_right (neg_nonneg.2 (signs hl).2.2.1) ?_)) hs.1.le
    exact mul_le_one₀ (OneArc.fN_mem _ _).2 (OneArc.fN_mem _ _).1 (OneArc.fN_mem _ _).2
  · simp [hb]

open Classical in
/-- **the pair term over a half sector as an integral over the direction** -/
theorem Gh_eq (x y : PQ) : IntervalIntegrable (Jd x y) volume 0 1 ∧ Gh x y = (∫ u in (0 : ℝ)..1, Jd x y u) / 3 := by
  have h : ∀ l, Integrable (Function.uncurry fun (t s : ℝ) => if inB l s t then gK l x y (s, s * t) * s else 0) ((volume.restrict (Set.Icc (0 : ℝ) (1 / 3))).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := fun l => by
    have mB : MeasurableSet {z : ℝ × ℝ | inB l z.2 z.1} := by
      have m : Measurable fun z : ℝ × ℝ => z.2 ^ 2 * (1 + 3 * z.1 ^ 2) := by fun_prop
      exact (measurableSet_le measurable_const m).inter (measurableSet_lt m measurable_const)
    refine Integrable.of_bound (C := ∑ i, ∑ j, |((q15 l).K i j : ℝ)|) (Measurable.aestronglyMeasurable ?_) ?_
    · exact Measurable.ite mB (((measurable_gK l x y).comp (measurable_snd.prodMk (measurable_snd.mul measurable_fst))).mul measurable_snd) measurable_const
    · rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Ioc)]
      refine .of_forall fun z hz => ?_
      simp only [Function.uncurry]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hz.2.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) hz.2.2).trans (gK_bd _ _ _ _)
      · rw [norm_zero]; exact gC_nonneg l
  have hi : ∀ l, IntegrableOn (fun t => ∫ s in Set.Ioc (0 : ℝ) 1, if inB l s t then gK l x y (s, s * t) * s else 0) (Set.Icc (0 : ℝ) (1 / 3)) := fun l => (h l).integral_prod_left
  have hs : IntervalIntegrable (fun t => Jd x y (3 * t)) volume 0 (1 / 3) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    unfold Jd
    simp only [mul_div_cancel_left₀ _ (three_ne_zero' ℝ)]
    exact integrable_finsetSum _ fun l _ => hi l
  constructor
  · have := hs.comp_mul_right (c := 1 / 3) (by norm_num)
    simpa [← mul_assoc, mul_comm] using this
  · have e : ∫ u in (0 : ℝ)..1, Jd x y u = 3 * ∫ t in (0 : ℝ)..(1 / 3), Jd x y (3 * t) := by
      rw [intervalIntegral.integral_comp_mul_left (fun u => Jd x y u) (three_ne_zero' ℝ)]; norm_num; ring
    rw [e, mul_div_cancel_left₀ _ (three_ne_zero' ℝ), intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    unfold Gh Jd
    simp only [mul_div_cancel_left₀ _ (three_ne_zero' ℝ)]
    rw [integral_finsetSum _ fun l _ => hi l]
    exact sum_congr rfl fun l _ => int_chart l (measurable_gK l x y) (gK_bd l x y)
end SigmaFifteen.FarR
#print axioms SigmaFifteen.FarR.Gh_eq
#print axioms SigmaFifteen.FarR.Jd_good
