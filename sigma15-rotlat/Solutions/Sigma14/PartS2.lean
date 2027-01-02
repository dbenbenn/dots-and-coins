import Solutions.Sigma14.PartD1
/-!
# The mean shortfall is small for tiny radii
-/
set_option autoImplicit false
namespace SigmaFourteen.PartS2
open MeasureTheory Set PartC2 PartD

noncomputable section

lemma slab_p {γ u c w h : ℝ} (hγ : γ ≠ 0) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    volume {y : ℝ × ℝ | y.2 ∈ Icc 0 h ∧ c ≤ γ * y.1 + u * y.2 ∧ γ * y.1 + u * y.2 ≤ c + w} ≤
      ENNReal.ofReal (h * (w / |γ|)) := by
  have hm : MeasurableSet {y : ℝ × ℝ | y.2 ∈ Icc 0 h ∧ c ≤ γ * y.1 + u * y.2 ∧ γ * y.1 + u * y.2 ≤ c + w} :=
    (measurableSet_Icc.preimage measurable_snd).inter
      ((measurableSet_le (g := fun y : ℝ × ℝ => γ * y.1 + u * y.2) measurable_const (by fun_prop)).inter (measurableSet_le (f := fun y : ℝ × ℝ => γ * y.1 + u * y.2) (by fun_prop) measurable_const))
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm]
  have key : ∀ q : ℝ, volume ((fun x => (x, q)) ⁻¹' {y : ℝ × ℝ | y.2 ∈ Icc 0 h ∧ c ≤ γ * y.1 + u * y.2 ∧
      γ * y.1 + u * y.2 ≤ c + w}) ≤ (Icc 0 h).indicator (fun _ => ENNReal.ofReal (w / |γ|)) q := by
    intro q
    by_cases hq : q ∈ Icc 0 h
    · rw [indicator_of_mem hq]
      have hs : (fun x => (x, q)) ⁻¹' {y : ℝ × ℝ | y.2 ∈ Icc 0 h ∧ c ≤ γ * y.1 + u * y.2 ∧
          γ * y.1 + u * y.2 ≤ c + w} ⊆ (fun x => γ * x) ⁻¹' Icc (c - u * q) (c - u * q + w) := by
        intro x hx
        obtain ⟨_, h1, h2⟩ := hx
        simp only [mem_preimage, mem_Icc]
        constructor <;> linarith
      refine (measure_mono hs).trans ?_
      rw [Real.volume_preimage_mul_left hγ, Real.volume_Icc, add_sub_cancel_left, ← ENNReal.ofReal_mul (abs_nonneg _),
        inv_eq_one_div, abs_div, abs_one, one_div_mul_eq_div]
    · rw [indicator_of_notMem hq]
      have : (fun x => (x, q)) ⁻¹' {y : ℝ × ℝ | y.2 ∈ Icc 0 h ∧ c ≤ γ * y.1 + u * y.2 ∧
          γ * y.1 + u * y.2 ≤ c + w} = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => hq hx.1
      rw [this, measure_empty]
  refine (lintegral_mono key).trans ?_
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity), mul_comm]

lemma slab_q {γ u c w l h : ℝ} (hγ : γ ≠ 0) (hw : 0 ≤ w) (hh : l ≤ h) :
    volume {y : ℝ × ℝ | y.1 ∈ Icc l h ∧ c ≤ u * y.1 + γ * y.2 ∧ u * y.1 + γ * y.2 ≤ c + w} ≤
      ENNReal.ofReal ((h - l) * (w / |γ|)) := by
  have hm : MeasurableSet {y : ℝ × ℝ | y.1 ∈ Icc l h ∧ c ≤ u * y.1 + γ * y.2 ∧ u * y.1 + γ * y.2 ≤ c + w} :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_le (g := fun y : ℝ × ℝ => u * y.1 + γ * y.2) measurable_const (by fun_prop)).inter (measurableSet_le (f := fun y : ℝ × ℝ => u * y.1 + γ * y.2) (by fun_prop) measurable_const))
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have key : ∀ q : ℝ, volume (Prod.mk q ⁻¹' {y : ℝ × ℝ | y.1 ∈ Icc l h ∧ c ≤ u * y.1 + γ * y.2 ∧
      u * y.1 + γ * y.2 ≤ c + w}) ≤ (Icc l h).indicator (fun _ => ENNReal.ofReal (w / |γ|)) q := by
    intro q
    by_cases hq : q ∈ Icc l h
    · rw [indicator_of_mem hq]
      have hs : Prod.mk q ⁻¹' {y : ℝ × ℝ | y.1 ∈ Icc l h ∧ c ≤ u * y.1 + γ * y.2 ∧
          u * y.1 + γ * y.2 ≤ c + w} ⊆ (fun x => γ * x) ⁻¹' Icc (c - u * q) (c - u * q + w) := by
        intro x hx
        obtain ⟨_, h1, h2⟩ := hx
        simp only [mem_preimage, mem_Icc]
        constructor <;> linarith
      refine (measure_mono hs).trans ?_
      rw [Real.volume_preimage_mul_left hγ, Real.volume_Icc, add_sub_cancel_left, ← ENNReal.ofReal_mul (abs_nonneg _),
        inv_eq_one_div, abs_div, abs_one, one_div_mul_eq_div]
    · rw [indicator_of_notMem hq]
      have : Prod.mk q ⁻¹' {y : ℝ × ℝ | y.1 ∈ Icc l h ∧ c ≤ u * y.1 + γ * y.2 ∧
          u * y.1 + γ * y.2 ≤ c + w} = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => hq hx.1
      rw [this, measure_empty]
  refine (lintegral_mono key).trans ?_
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), mul_comm]

lemma lam_small {r a b p q : ℝ} (hr0 : 0 < r) (hab : a ^ 2 + 3 * b ^ 2 = r ^ 2) (hr : r ≤ 1 / 80)
    (hn2 : p ^ 2 + 3 * q ^ 2 ≤ 53 / 50) (i j : ℤ)
    (H2 : (a + (2 * i + j)) ^ 2 + 3 * (b + j) ^ 2 ≤ 2 * (p * (a + (2 * i + j)) + 3 * (q * (b + j)))) :
    ((2 * i + j) ^ 2 + 3 * j ^ 2 : ℤ) < 9 := by
  have hZ : (a + (2 * i + j)) ^ 2 + 3 * (b + j) ^ 2 ≤ 424 / 100 := by
    have hc : (p * (a + (2 * i + j)) + 3 * (q * (b + j))) ^ 2 ≤
        (p ^ 2 + 3 * q ^ 2) * ((a + (2 * i + j)) ^ 2 + 3 * (b + j) ^ 2) := by
      nlinarith [sq_nonneg (p * (b + j) - q * (a + (2 * i + j)))]
    have hz0 : 0 ≤ (a + (2 * i + j)) ^ 2 + 3 * (b + j) ^ 2 := by positivity
    generalize (a + (2 * i + j)) ^ 2 + 3 * (b + j) ^ 2 = Z at *
    generalize p * (a + (2 * i + j)) + 3 * (q * (b + j)) = I at *
    have : Z ^ 2 ≤ 4 * I ^ 2 := by nlinarith
    have h4 : Z ^ 2 ≤ 424 / 100 * Z := by linarith [mul_le_mul_of_nonneg_right hn2 hz0]
    by_contra hc'
    push Not at hc'
    nlinarith [mul_pos (by linarith : (0 : ℝ) < Z) (by linarith : 0 < Z - 424 / 100)]
  have : ((2 * (i : ℝ) + j) ^ 2 + 3 * (j : ℝ) ^ 2) < 9 := by
    have : r ^ 2 ≤ 1 / 80 ^ 2 := by
      nlinarith
    nlinarith [sq_nonneg (a + (2 * i + j) + a), sq_nonneg (b + j + b)]
  exact_mod_cast this

structure Pt (r a b p q : ℝ) : Prop where
  hr0 : 0 < r
  hr : r ≤ 1 / 80
  hab : a ^ 2 + 3 * b ^ 2 = r ^ 2
  hp : 0 < p
  hq : 0 ≤ q
  h3 : 3 * q ≤ p
  h1 : p ≤ 1
  hn1 : 1 ≤ p ^ 2 + 3 * q ^ 2
  hn2 : p ^ 2 + 3 * q ^ 2 ≤ 53 / 50
  hA : -r ≤ a ∧ a ≤ r
  hB : -r ≤ b ∧ b ≤ r
  hS : -(26 / 25 * r) ≤ p * a + 3 * (q * b) ∧ p * a + 3 * (q * b) ≤ 26 / 25 * r
  hup : p * a + 3 * (q * b) ≤ 103 / 200 * r ^ 2

lemma Pt.c00 {r a b p q : ℝ} (h : Pt r a b p q) (H2 : a ^ 2 + 3 * b ^ 2 ≤ 2 * (p * a + 3 * (q * b))) :
    r ^ 2 / 2 ≤ p * a + 3 * (q * b) := by
  have := h.hab; linarith

lemma Pt.c10 {r a b p q : ℝ} (h : Pt r a b p q) (H2 : (a + 2) ^ 2 + 3 * b ^ 2 ≤ 2 * (p * (a + 2) + 3 * (q * b))) :
    (1 - p) * (2 + a) ≤ 3 * (q * b) - a := by
  have := h.hab; nlinarith [sq_nonneg r]

lemma Pt.cm10 {r a b p q : ℝ} (h : Pt r a b p q) (H2 : (a - 2) ^ 2 + 3 * b ^ 2 ≤ 2 * (p * (a - 2) + 3 * (q * b))) :
    False := by
  have := h.hab; have := h.hS; have := h.hA; have := h.hr; nlinarith [sq_nonneg r, h.hr0, h.hp]

lemma Pt.cmm {r a b p q : ℝ} (h : Pt r a b p q) (H2 : (a - 1) ^ 2 + 3 * (b - 1) ^ 2 ≤ 2 * (p * (a - 1) + 3 * (q * (b - 1)))) :
    False := by
  have := h.hab; have := h.hS; have := h.hA; have := h.hB; have := h.hr; nlinarith [sq_nonneg r, h.hr0, h.hp, h.hq]

lemma Pt.c1m {r a b p q : ℝ} (h : Pt r a b p q) (H2 : (a + 1) ^ 2 + 3 * (b - 1) ^ 2 ≤ 2 * (p * (a + 1) + 3 * (q * (b - 1)))) :
    False := by
  have := h.hab; have := h.hS; have := h.hA; have := h.hB; have := h.hr; nlinarith [sq_nonneg r, h.hr0, h.h1, h.hq]

lemma Pt.cm1 {r a b p q : ℝ} (h : Pt r a b p q) (H2 : (a - 1) ^ 2 + 3 * (b + 1) ^ 2 ≤ 2 * (p * (a - 1) + 3 * (q * (b + 1)))) :
    False := by
  have := h.hab; have := h.hS; have := h.hA; have := h.hB; have := h.hr; nlinarith [sq_nonneg r, h.hr0, h.h3, h.hq]

lemma Pt.c01 {r a b p q : ℝ} (h : Pt r a b p q) (H2 : (a + 1) ^ 2 + 3 * (b + 1) ^ 2 ≤ 2 * (p * (a + 1) + 3 * (q * (b + 1)))) :
    False := by
  have := h.hab; have := h.hS; have := h.hA; have := h.hB; have := h.hr
  have e1 : 9 / 10 ≤ p := by nlinarith [sq_nonneg r, h.hr0, h.h1, h.h3]
  have e2 : 9 / 10 ≤ 3 * q := by nlinarith [sq_nonneg r, h.hr0, h.h1, h.h3]
  have := h.hn2
  nlinarith

lemma core_cases {r a b p q : ℝ} (h : Pt r a b p q) (i j : ℤ)
    (hlt : ((2 * i + j) ^ 2 + 3 * j ^ 2 : ℤ) < 9)
    (H2 : (a + (2 * i + j)) ^ 2 + 3 * (b + j) ^ 2 ≤ 2 * (p * (a + (2 * i + j)) + 3 * (q * (b + j)))) :
    (r ^ 2 / 2 ≤ p * a + 3 * (q * b) ∧ p * a + 3 * (q * b) ≤ 103 / 200 * r ^ 2) ∨ (1 - p) * (2 + a) ≤ 3 * (q * b) - a := by
  have hj : -1 ≤ j ∧ j ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * i + j)]
  obtain ⟨hj1, hj2⟩ := hj
  have hi : -1 ≤ i ∧ i ≤ 1 := by constructor <;> nlinarith
  obtain ⟨hi1, hi2⟩ := hi
  interval_cases i <;> interval_cases j
  · exact absurd hlt (by norm_num)
  · push_cast at H2; exact (h.cm10 (by linarith)).elim
  · push_cast at H2; exact (h.cm1 (by linarith)).elim
  · push_cast at H2; exact (h.cmm (by linarith)).elim
  · push_cast at H2; exact Or.inl ⟨h.c00 (by linarith), h.hup⟩
  · push_cast at H2; exact (h.c01 (by linarith)).elim
  · push_cast at H2; exact (h.c1m (by linarith)).elim
  · push_cast at H2; exact Or.inr (h.c10 (by linarith))
  · exact absurd hlt (by norm_num)

lemma core_alg {r a b p q : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 80) (hab : a ^ 2 + 3 * b ^ 2 = r ^ 2)
    (hp : 0 < p) (hq : 0 ≤ q) (h3 : 3 * q ≤ p) (h1 : p ≤ 1) (hn1 : 1 ≤ p ^ 2 + 3 * q ^ 2) (hn2 : p ^ 2 + 3 * q ^ 2 ≤ 53 / 50)
    (H1 : 2 * (p * a + 3 * (q * b)) ≤ √(p ^ 2 + 3 * q ^ 2) * r ^ 2) (i j : ℤ)
    (H2 : (a + (2 * i + j)) ^ 2 + 3 * (b + j) ^ 2 ≤ 2 * (p * (a + (2 * i + j)) + 3 * (q * (b + j)))) :
    (r ^ 2 / 2 ≤ p * a + 3 * (q * b) ∧ p * a + 3 * (q * b) ≤ 103 / 200 * r ^ 2) ∨ (1 - p) * (2 + a) ≤ 3 * (q * b) - a := by
  have hA : -r ≤ a ∧ a ≤ r := by constructor <;> nlinarith [sq_nonneg b]
  have hB : -r ≤ b ∧ b ≤ r := by constructor <;> nlinarith [sq_nonneg a]
  have hs2 : (p * a + 3 * (q * b)) ^ 2 ≤ 53 / 50 * r ^ 2 := by
    nlinarith [sq_nonneg (p * b - q * a), mul_le_mul_of_nonneg_right hn2 (sq_nonneg r)]
  have hS : -(26 / 25 * r) ≤ p * a + 3 * (q * b) ∧ p * a + 3 * (q * b) ≤ 26 / 25 * r := by
    constructor <;> nlinarith
  have hsq : √(p ^ 2 + 3 * q ^ 2) ≤ 103 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hup : p * a + 3 * (q * b) ≤ 103 / 200 * r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg r)]
  exact core_cases ⟨hr0, hr, hab, hp, hq, h3, h1, hn1, hn2, hA, hB, hS, hup⟩ i j (lam_small hr0 hab hr hn2 i j H2) H2


lemma nsq_circ (r α : ℝ) : (circ r α).1 ^ 2 + 3 * (circ r α).2 ^ 2 = r ^ 2 := by
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : √3 ≠ 0 := by positivity
  simp only [circ]
  have := Real.sin_sq_add_cos_sq α
  field_simp
  rw [h3]
  nlinarith

/-- the thin strip of the copy `0` -/
def S0 (r : ℝ) (x : PQ) : Set PQ :=
  {y | y.1 ∈ Icc (43 / 50 : ℝ) 1 ∧ y.2 ∈ Icc (0 : ℝ) (1 / 3) ∧ r ^ 2 / 2 ≤ y.1 * x.1 + 3 * (y.2 * x.2) ∧
    y.1 * x.1 + 3 * (y.2 * x.2) ≤ 103 / 200 * r ^ 2}

/-- the strip along the hexagon edge of `(2, 0)`, of width `A + B q` -/
def S1 (A B : ℝ) : Set PQ := {y | y.2 ∈ Icc (0 : ℝ) (79 / 500) ∧ y.1 ∈ Icc (1 - (A + B * y.2)) 1}

/-- a smooth bound of the negative part of `a` -/
def U (r a : ℝ) : ℝ := (5 / 7 * (a ^ 2 / r) + 7 / 20 * r - a) / 2
/-- a smooth bound of the positive part of `b` -/
def V (r b : ℝ) : ℝ := (5 / 7 * (3 * b ^ 2 / r) + 7 / 20 * r) * (289 / 1000) + b / 2

lemma U_spec {r : ℝ} (hr : 0 < r) (a : ℝ) : 0 ≤ U r a ∧ -a ≤ U r a := by
  have h : ∀ s : ℝ, 0 ≤ 5 / 7 * (s ^ 2 / r) + 7 / 20 * r - s := by
    intro s
    have : 5 / 7 * (s ^ 2 / r) + 7 / 20 * r - s = 5 / 7 * (s - 7 / 10 * r) ^ 2 / r := by field_simp; ring
    rw [this]; positivity
  have h1 := h a
  have h2 := h (-a)
  rw [neg_sq] at h2
  unfold U
  constructor <;> linarith

lemma V_spec {r : ℝ} (hr : 0 < r) (b : ℝ) : 0 ≤ V r b ∧ b ≤ V r b := by
  have h : ∀ s : ℝ, 0 ≤ (5 / 7 * (3 * s ^ 2 / r) + 7 / 20 * r) * (289 / 1000) + s / 2 := by
    intro s
    have : (5 / 7 * (3 * s ^ 2 / r) + 7 / 20 * r) * (289 / 1000) + s / 2 =
        (289 / 1000 * (15 / 7) * (s + 7 / (4 * 15 * (289 / 1000)) * r) ^ 2 +
          (289 / 1000 * (7 / 20) - 289 / 1000 * (15 / 7) * (7 / (4 * 15 * (289 / 1000))) ^ 2) * r ^ 2) / r := by
      field_simp; ring
    rw [this]
    refine div_nonneg (add_nonneg (by positivity) (mul_nonneg (by norm_num) (sq_nonneg r))) hr.le
  have h1 := h b
  have h2 := h (-b)
  rw [neg_sq] at h2
  unfold V
  constructor <;> linarith

lemma strip_alg {r a b p q : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 80) (hab : a ^ 2 + 3 * b ^ 2 = r ^ 2) (hp : 0 < p)
    (hq : 0 ≤ q) (h3 : 3 * q ≤ p) (h1 : p ≤ 1) (hn2 : p ^ 2 + 3 * q ^ 2 ≤ 53 / 50) (h : (1 - p) * (2 + a) ≤ 3 * (q * b) - a) :
    q ≤ 79 / 500 ∧ 1 - (80 / 159 * U r a + 240 / 159 * V r b * q) ≤ p := by
  have hA : -r ≤ a ∧ a ≤ r := by constructor <;> nlinarith [sq_nonneg b]
  have hB : -(3 / 5 * r) ≤ b ∧ b ≤ 3 / 5 * r := by constructor <;> nlinarith [sq_nonneg a]
  obtain ⟨u0, u1⟩ := U_spec hr0 a
  obtain ⟨v0, v1⟩ := V_spec hr0 b
  have hd : (1 - p) * (159 / 80) ≤ (1 - p) * (2 + a) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hqb : q * b ≤ q * V r b := mul_le_mul_of_nonneg_left v1 hq
  have hsq : (3 * (q * b) - a) ^ 2 ≤ 4 / 3 * r ^ 2 := by
    have e : 4 / 3 * r ^ 2 - (3 * (q * b) - a) ^ 2 = (1 / 3 - 3 * q ^ 2) * r ^ 2 + 3 * (q * a + b) ^ 2 := by rw [← hab]; ring
    have hq2 : 3 * q ^ 2 ≤ 1 / 3 := by nlinarith
    have := mul_nonneg (sub_nonneg.2 hq2) (sq_nonneg r)
    have := sq_nonneg (q * a + b)
    linarith
  have hS : 3 * (q * b) - a ≤ 1155 / 1000 * r := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg r]
  constructor
  · have hd1 : 1 - p ≤ 73 / 10000 := by linarith
    have hp2 : (9927 / 10000 : ℝ) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have : q ^ 2 ≤ (79 / 500) ^ 2 := by linarith
    exact (sq_le_sq₀ hq (by norm_num)).1 this
  · linarith

lemma sub_S {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 80) {x : PQ} (hx : x.1 ^ 2 + 3 * x.2 ^ 2 = r ^ 2) :
    KSet x ∩ Cone 0 (1 / 3) ⊆ S0 r x ∪ S1 (80 / 159 * U r x.1) (240 / 159 * V r x.2) := by
  rintro y ⟨⟨⟨hH, hcap⟩, hn1, H1, hnW⟩, hc1, hc2, hc3⟩
  simp only [W, Set.mem_ofPred_eq, not_forall, not_lt] at hnW
  obtain ⟨i, j, hij⟩ := hnW
  have hp1 : y.1 ≤ 1 := fst_le_of_Hex hH
  have H1' : 2 * (y.1 * x.1 + 3 * (y.2 * x.2)) ≤ √(y.1 ^ 2 + 3 * y.2 ^ 2) * r ^ 2 := by
    have h := H1 0 0
    have e : x + latPt 0 0 = x := by simp [latPt]
    rw [e] at h
    simp only [ip, nsq] at h
    rw [hx] at h
    exact h
  have H2 : (x.1 + (2 * i + j)) ^ 2 + 3 * (x.2 + j) ^ 2 ≤
      2 * (y.1 * (x.1 + (2 * i + j)) + 3 * (y.2 * (x.2 + j))) := by
    have := hij
    simp only [nsq, ip, latPt, Prod.fst_add, Prod.snd_add] at this
    exact this
  have hn1' : 1 ≤ y.1 ^ 2 + 3 * y.2 ^ 2 := hn1
  have hn2' : y.1 ^ 2 + 3 * y.2 ^ 2 ≤ 53 / 50 := hcap
  have hq0 : 0 ≤ y.2 := by simpa using hc2
  have hq3 : 3 * y.2 ≤ y.1 := by linarith
  rcases core_alg hr0 hr hx hc1 hq0 hq3 hp1 hn1' hn2' H1' i j H2 with ⟨ha, hb⟩ | hc
  · exact Or.inl ⟨⟨by nlinarith, hp1⟩, ⟨hq0, by linarith⟩, ha, hb⟩
  · obtain ⟨h1, h2⟩ := strip_alg hr0 hr hx hc1 hq0 hq3 hp1 hn2' hc
    exact Or.inr ⟨⟨hq0, h1⟩, h2, hp1⟩

lemma volume_S1 {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    volume (S1 A B) ≤ ENNReal.ofReal (79 / 500 * A + (79 / 500) ^ 2 / 2 * B) := by
  have hm : MeasurableSet (S1 A B) := by
    refine (measurableSet_Icc.preimage measurable_snd).inter ?_
    exact (measurableSet_le (f := fun y : ℝ × ℝ => 1 - (A + B * y.2)) (g := fun y : ℝ × ℝ => y.1) (by fun_prop) measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm]
  have key : ∀ q : ℝ, volume ((fun x => (x, q)) ⁻¹' S1 A B) ≤
      (Icc (0 : ℝ) (79 / 500)).indicator (fun q => ENNReal.ofReal (A + B * q)) q := by
    intro q
    by_cases hq : q ∈ Icc (0 : ℝ) (79 / 500)
    · rw [indicator_of_mem hq]
      have hs : (fun x => (x, q)) ⁻¹' S1 A B ⊆ Icc (1 - (A + B * q)) 1 := fun x hx => hx.2
      refine (measure_mono hs).trans ?_
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [indicator_of_notMem hq]
      have : (fun x => (x, q)) ⁻¹' S1 A B = ∅ := eq_empty_of_forall_notMem fun x hx => hq hx.1
      rw [this, measure_empty]
  refine (lintegral_mono key).trans ?_
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · apply ENNReal.ofReal_le_ofReal
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [show (∫ x in (0 : ℝ)..(79 / 500), B * x) = B * ∫ x in (0 : ℝ)..(79 / 500), x from intervalIntegral.integral_const_mul _ _, integral_id]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    apply le_of_eq; ring
  · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun q hq => ?_)
    have := mul_nonneg hB hq.1
    simp only [Pi.zero_apply]; linarith

lemma volume_S0 {r : ℝ} (hr0 : 0 < r) {x : PQ} (hx : x.1 ^ 2 + 3 * x.2 ^ 2 = r ^ 2) :
    volume (S0 r x) ≤ ENNReal.ofReal (r / 139) := by
  rcases le_or_gt (r ^ 2 / 2) (x.1 ^ 2) with hA | hA
  · have ha : 7 / 10 * r ≤ |x.1| := by
      by_contra hc
      push Not at hc
      nlinarith [abs_nonneg x.1, sq_abs x.1]
    have ha0 : x.1 ≠ 0 := by
      intro h; rw [h] at ha; simp at ha; linarith
    have hsub : S0 r x ⊆ {y : ℝ × ℝ | y.2 ∈ Icc (0 : ℝ) (1 / 3) ∧ r ^ 2 / 2 ≤ x.1 * y.1 + (3 * x.2) * y.2 ∧
        x.1 * y.1 + (3 * x.2) * y.2 ≤ r ^ 2 / 2 + 3 * r ^ 2 / 200} := by
      rintro y ⟨_, h2, h3, h4⟩
      exact ⟨h2, by linarith, by linarith⟩
    refine (measure_mono hsub).trans ((slab_p (u := 3 * x.2) ha0 (by positivity) (by norm_num)).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have : 3 * r ^ 2 / 200 / |x.1| ≤ 3 / 140 * r := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    nlinarith
  · have hB : r ^ 2 / 2 ≤ 3 * x.2 ^ 2 := by linarith
    have hb : 6 / 5 * r ≤ |3 * x.2| := by
      by_contra hc
      push Not at hc
      nlinarith [abs_nonneg (3 * x.2), sq_abs (3 * x.2)]
    have hb0 : 3 * x.2 ≠ 0 := by
      intro h; rw [h] at hb; simp at hb; linarith
    have hsub : S0 r x ⊆ {y : ℝ × ℝ | y.1 ∈ Icc (43 / 50 : ℝ) 1 ∧ r ^ 2 / 2 ≤ x.1 * y.1 + (3 * x.2) * y.2 ∧
        x.1 * y.1 + (3 * x.2) * y.2 ≤ r ^ 2 / 2 + 3 * r ^ 2 / 200} := by
      rintro y ⟨h1, _, h3, h4⟩
      exact ⟨h1, by linarith, by linarith⟩
    refine (measure_mono hsub).trans ((slab_q (u := x.1) hb0 (by positivity) (by norm_num)).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have : 3 * r ^ 2 / 200 / |3 * x.2| ≤ r / 60 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    nlinarith

/-- the bound of the shortfall in one sector -/
def G (r : ℝ) (x : PQ) : ℝ := r / 139 + (79 / 500 * (80 / 159 * U r x.1) + (79 / 500) ^ 2 / 2 * (240 / 159 * V r x.2))

lemma SK_le_G {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 80) (α : ℝ) : SK 0 (1 / 3) (circ r α) ≤ G r (circ r α) := by
  have hx := nsq_circ r α
  have hU := mul_nonneg (by norm_num : (0 : ℝ) ≤ 80 / 159) (U_spec hr0 (circ r α).1).1
  have hV := mul_nonneg (by norm_num : (0 : ℝ) ≤ 240 / 159) (V_spec hr0 (circ r α).2).1
  have hp : 0 ≤ 79 / 500 * (80 / 159 * U r (circ r α).1) + (79 / 500) ^ 2 / 2 * (240 / 159 * V r (circ r α).2) :=
    add_nonneg (mul_nonneg (by norm_num) hU) (mul_nonneg (by norm_num) hV)
  refine toReal_le (add_nonneg (by positivity) hp) ?_
  refine (measure_mono (sub_S hr0 hr hx)).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (volume_S0 hr0 hx) (volume_S1 hU hV)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) hp]
  exact le_rfl

lemma G_circ {r : ℝ} (hr0 : 0 < r) (α : ℝ) : G r (circ r α) =
    r * (1 / 139 + 79 / 500 * (80 / 159) * (7 / 40) + (79 / 500) ^ 2 / 2 * (240 / 159) * (7 / 20 * (289 / 1000))) +
    (r * (79 / 500 * (80 / 159) * (5 / 14)) * Real.cos α ^ 2 + (r * ((79 / 500) ^ 2 / 2 * (240 / 159) * (5 / 7 * (289 / 1000)))) * Real.sin α ^ 2 +
    ((-(r * (79 / 500 * (80 / 159) / 2))) * Real.cos α + (r * ((79 / 500) ^ 2 / 2 * (240 / 159) / 2 / √3)) * Real.sin α)) := by
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : √3 ≠ 0 := by positivity
  have e : 3 * (r * (Real.sin α / √3)) ^ 2 / r = r * Real.sin α ^ 2 := by
    field_simp; rw [h3]; ring
  have e2 : 3 * (circ r α).2 ^ 2 / r = r * Real.sin α ^ 2 := by
    rw [← e]; simp only [circ]; ring
  have e1 : (circ r α).1 ^ 2 / r = r * Real.cos α ^ 2 := by
    simp only [circ]; field_simp
  unfold G U V
  rw [e1, e2]
  simp only [circ]
  ring

/-- the mean shortfall is at most `r / 2` for radii up to `1 / 80` (the statement fails at `r = 0`) -/
theorem Kbar_small (r : ℝ) (h0 : 0 < r) (hr : r ≤ 1 / 80) : Kbar r ≤ r / 2 := by
  refine (Kbar_le_Q r).trans ?_
  have hpi := Real.pi_pos
  have hQ : Q r 0 (2 * Real.pi) 0 (1 / 3) ≤ 2 * Real.pi * (r / 24) := by
    unfold Q
    have hc : Continuous fun α => G r (circ r α) := by
      have : (fun α => G r (circ r α)) = _ := funext fun α => G_circ h0 α
      rw [this]; fun_prop
    refine (intervalIntegral.integral_mono_on (by positivity) (intble_SK _ _ _ _ _) (hc.intervalIntegrable _ _)
            (fun α _ => SK_le_G h0 hr α)).trans ?_
    simp only [G_circ h0]
    rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq,
      integral_cos, integral_sin, smul_eq_mul]
    simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
    nlinarith [mul_pos hpi h0]
  calc 6 / Real.pi * Q r 0 (2 * Real.pi) 0 (1 / 3) ≤ 6 / Real.pi * (2 * Real.pi * (r / 24)) := by gcongr
    _ = r / 2 := by field_simp; ring

end
end SigmaFourteen.PartS2
