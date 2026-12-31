import Solutions.Sigma15.NumEdge1
import Solutions.Sigma15.NumEdge2
/-!
# The tangent as a polynomial of the uniform coordinate
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num

/-- the mean value theorem with bounds of the derivative -/
theorem mvt {f f' : ℝ → ℝ} {a b lo hi : ℝ} (h : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hb : ∀ x ∈ Set.Icc a b, lo ≤ f' x ∧ f' x ≤ hi) {p q : ℝ}
    (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) (hpq : p ≤ q) : lo * (q - p) ≤ f q - f p ∧ f q - f p ≤ hi * (q - p) := by
  have hc : ContinuousOn f (Set.Icc a b) := fun x hx => (h x hx).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ f (interior (Set.Icc a b)) := fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt
  exact ⟨Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc a b) hc hd (fun x hx => by rw [(h x (interior_subset hx)).deriv]; exact (hb x (interior_subset hx)).1) p hp q hq hpq,
    Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc a b) hc hd (fun x hx => by rw [(h x (interior_subset hx)).deriv]; exact (hb x (interior_subset hx)).2) p hp q hq hpq⟩
theorem mvt_abs {f f' : ℝ → ℝ} {a b lo hi : ℝ} (h : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (h0 : 0 ≤ lo) (hb : ∀ x ∈ Set.Icc a b, lo ≤ f' x ∧ f' x ≤ hi) {p q : ℝ}
    (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) : lo * |p - q| ≤ |f p - f q| ∧ |f p - f q| ≤ hi * |p - q| := by
  rcases le_total p q with m | m
  · have := mvt h hb hp hq m
    rw [abs_sub_comm p, abs_sub_comm (f p), abs_of_nonneg (sub_nonneg.2 m), abs_of_nonneg (by nlinarith : 0 ≤ f q - f p)]; exact this
  · have := mvt h hb hq hp m
    rw [abs_of_nonneg (sub_nonneg.2 m), abs_of_nonneg (by nlinarith : 0 ≤ f p - f q)]; exact this
theorem arctan_lip (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have := (mvt_abs (f := Real.arctan) (f' := fun x => 1 / (1 + x ^ 2)) (a := min a b) (b := max a b) (lo := 0) (hi := 1) (fun x _ => Real.hasDerivAt_arctan x) le_rfl
    (fun x _ => ⟨by positivity, by rw [div_le_one (by positivity)]; nlinarith [sq_nonneg x]⟩) (p := a) (q := b) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩).2
  rwa [one_mul] at this
/-- the inverse tangent has slope at least `1 / (1 + m²)` below `m` -/
theorem arctan_gap {a b m : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ m) : b - a ≤ (1 + m ^ 2) * (Real.arctan b - Real.arctan a) := by
  have := (mvt (f := Real.arctan) (f' := fun x => 1 / (1 + x ^ 2)) (a := a) (b := b) (lo := 1 / (1 + m ^ 2)) (hi := 1) (fun x _ => Real.hasDerivAt_arctan x)
    (fun x hx => ⟨one_div_le_one_div_of_le (by positivity) (by nlinarith [hx.1, hx.2]), by rw [div_le_one (by positivity)]; nlinarith [sq_nonneg x]⟩) (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) hab).1
  rw [one_div, inv_mul_le_iff₀ (by positivity)] at this; exact this
/-- the inverse tangent of a small number -/
theorem arctan_five {k : ℝ} (hk : 0 ≤ k) : |Real.arctan k - (k - k ^ 3 / 3 + k ^ 5 / 5)| ≤ k ^ 7 / 7 := by
  have d : ∀ x : ℝ, HasDerivAt (fun x => Real.arctan x - (x - x ^ 3 / 3 + x ^ 5 / 5)) (1 / (1 + x ^ 2) - (1 - x ^ 2 + x ^ 4)) x := fun x =>
    ((Real.hasDerivAt_arctan x).sub (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).add ((hasDerivAt_pow 5 x).div_const 5))).congr_deriv (by simp)
  have e : ∀ x : ℝ, 1 / (1 + x ^ 2) - (1 - x ^ 2 + x ^ 4) = -(x ^ 6 / (1 + x ^ 2)) := fun x => by field_simp; ring
  have p : ∀ x : ℝ, 0 ≤ x ^ 6 / (1 + x ^ 2) ∧ x ^ 6 / (1 + x ^ 2) ≤ x ^ 6 := fun x =>
    ⟨by positivity, div_le_self (by positivity) (by nlinarith [sq_nonneg x])⟩
  have u : 0 ≤ k ^ 7 / 7 := by positivity
  have a := (mvt (lo := -(k ^ 6)) (hi := 0) (fun x (_ : x ∈ Set.Icc 0 k) => d x) (fun x hx => by
    rw [e]; have := p x; have := pow_le_pow_left₀ hx.1 hx.2 6; constructor <;> linarith) (Set.left_mem_Icc.2 hk) (Set.right_mem_Icc.2 hk) hk).2
  have b := (mvt (f := fun x => Real.arctan x - (x - x ^ 3 / 3 + x ^ 5 / 5) + x ^ 7 / 7) (lo := 0) (hi := k ^ 6) (fun x (_ : x ∈ Set.Icc 0 k) => (d x).add ((hasDerivAt_pow 7 x).div_const 7)) (fun x hx => by
    rw [e]; have := p x; have := pow_le_pow_left₀ hx.1 hx.2 6; push_cast; constructor <;> linarith) (Set.left_mem_Icc.2 hk) (Set.right_mem_Icc.2 hk) hk).1
  simp only [Real.arctan_zero] at a b
  rw [abs_le]; constructor <;> linarith

/-- **The differential equation**: a polynomial `V` with `V' (1 + V² - L) ≈ c (1 + V²)` and the right ends is close to the tangent as a function of the uniform coordinate. -/
theorem tan_near {V V' : ℝ → ℝ} {L c ρ m0 m1 E u0 u1 u x : ℝ} (hV : ∀ x, HasDerivAt V (V' x) x) (hr : ∀ x, |x| ≤ 1 → m0 ≤ V x ∧ V x ≤ m1) (h0 : 0 ≤ m0) (hw : L < 1 + m0 ^ 2)
    (hρ : ∀ x, |x| ≤ 1 → |V' x * (1 + V x ^ 2 - L) - c * (1 + V x ^ 2)| ≤ ρ) (e1 : |Real.arctan (V 1) - u1| ≤ E) (e0 : |Real.arctan (V (-1)) - u0| ≤ E)
    (t0 : Real.arctan m0 ≤ u0) (t1 : u1 ≤ Real.arctan m1) (hu : u0 ≤ u ∧ u ≤ u1) (hx : |x| ≤ 1)
    (hF : 2 * FF L u = FF L u0 + FF L u1 + (FF L u1 - FF L u0) * x) :
    |V x - Real.tan u| ≤ (1 + m1 ^ 2) * (ρ + (1 + m1 ^ 2 - L) * E) / (1 + m0 ^ 2 - L) := by
  have m01 : m0 ≤ m1 := (hr 0 (by simp)).1.trans (hr 0 (by simp)).2
  have mt : ∀ p ∈ Set.Icc (Real.arctan m0) (Real.arctan m1), 0 < Real.cos p ∧ m0 ≤ Real.tan p ∧ Real.tan p ≤ m1 := fun p hp => by
    have a := Real.neg_pi_div_two_lt_arctan m0; have b := Real.arctan_lt_pi_div_two m1
    have hp1 := hp.1; have hp2 := hp.2
    have t : Real.arctan (Real.tan p) = p := Real.arctan_tan (by linarith) (by linarith)
    refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> rw [← Real.arctan_strictMono.le_iff_le, t] <;> assumption
  have aV : ∀ x, |x| ≤ 1 → Real.arctan (V x) ∈ Set.Icc (Real.arctan m0) (Real.arctan m1) := fun x hx =>
    ⟨Real.arctan_strictMono.monotone (hr x hx).1, Real.arctan_strictMono.monotone (hr x hx).2⟩
  have dF : ∀ p ∈ Set.Icc (Real.arctan m0) (Real.arctan m1), HasDerivAt (FF L) ((Real.cos p ^ 2)⁻¹ - L) p := fun p hp => FF_deriv L (mt p hp).1
  have bF : ∀ p ∈ Set.Icc (Real.arctan m0) (Real.arctan m1), 1 + m0 ^ 2 - L ≤ (Real.cos p ^ 2)⁻¹ - L ∧ (Real.cos p ^ 2)⁻¹ - L ≤ 1 + m1 ^ 2 - L := fun p hp => by
    obtain ⟨a, b, c⟩ := mt p hp
    rw [inv_cos_sq a]
    have := pow_le_pow_left₀ h0 b 2; have := pow_le_pow_left₀ (h0.trans b) c 2
    constructor <;> linarith
  have F2 : ∀ {p q : ℝ}, p ∈ Set.Icc (Real.arctan m0) (Real.arctan m1) → q ∈ Set.Icc (Real.arctan m0) (Real.arctan m1) →
      (1 + m0 ^ 2 - L) * |p - q| ≤ |FF L p - FF L q| ∧ |FF L p - FF L q| ≤ (1 + m1 ^ 2 - L) * |p - q| := fun hp hq => mvt_abs dF (by linarith) bF hp hq
  have T2 : ∀ {p q : ℝ}, p ∈ Set.Icc (Real.arctan m0) (Real.arctan m1) → q ∈ Set.Icc (Real.arctan m0) (Real.arctan m1) → |Real.tan p - Real.tan q| ≤ (1 + m1 ^ 2) * |p - q| := fun hp hq =>
    (mvt_abs (f := Real.tan) (f' := fun p => 1 / Real.cos p ^ 2) (lo := 0) (fun p hp => Real.hasDerivAt_tan (mt p hp).1.ne') le_rfl (fun p hp => by
      obtain ⟨a, b, c⟩ := mt p hp
      rw [one_div]
      refine ⟨by positivity, ?_⟩
      rw [inv_cos_sq a]
      have := pow_le_pow_left₀ (h0.trans b) c 2; linarith) hp hq).2
  -- the coordinate of the polynomial
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun x => FF L (Real.arctan (V x)) := ⟨_, rfl⟩
  have G' : ∀ x, HasDerivAt (fun x => G x - c * x) (V' x * (1 + V x ^ 2 - L) / (1 + V x ^ 2) - c) x := fun x => by
    have e : G = fun x => V x - L * Real.arctan (V x) := by rw [hG]; funext x; rw [FF, Real.tan_arctan]
    rw [e]
    have a := ((Real.hasDerivAt_arctan (V x)).comp x (hV x)).const_mul L
    refine (((hV x).sub a).sub ((hasDerivAt_id x).const_mul c)).congr_deriv ?_
    field_simp
  have K : ∀ {p q : ℝ}, p ∈ Set.Icc (-1 : ℝ) 1 → q ∈ Set.Icc (-1 : ℝ) 1 → p ≤ q → -ρ * (q - p) ≤ (G q - c * q) - (G p - c * p) ∧ (G q - c * q) - (G p - c * p) ≤ ρ * (q - p) := fun hp hq =>
    mvt (fun x _ => G' x) (fun x hx => by
      have b := hρ x (abs_le.2 hx)
      have s : 0 ≤ V x ^ 2 := sq_nonneg _
      have r0 := (abs_nonneg _).trans b
      rw [show V' x * (1 + V x ^ 2 - L) / (1 + V x ^ 2) - c = (V' x * (1 + V x ^ 2 - L) - c * (1 + V x ^ 2)) / (1 + V x ^ 2) by field_simp, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
      have b := abs_le.1 b
      constructor <;> nlinarith) hp hq
  have hx' := abs_le.1 hx
  have k1 := K (Set.left_mem_Icc.2 (by norm_num)) hx' hx'.1
  have k2 := K hx' (Set.right_mem_Icc.2 (by norm_num)) hx'.2
  have r0 : 0 ≤ ρ := (abs_nonneg _).trans (hρ 0 (by simp))
  have g1 : |2 * G x - (G (-1) + G 1 + (G 1 - G (-1)) * x)| ≤ 2 * ρ := by
    have s1 : 0 ≤ 1 - x := by linarith
    have s2 : 0 ≤ 1 + x := by linarith
    have a1 := mul_le_mul_of_nonneg_left k1.1 s1; have a2 := mul_le_mul_of_nonneg_left k1.2 s1
    have b1 := mul_le_mul_of_nonneg_left k2.1 s2; have b2 := mul_le_mul_of_nonneg_left k2.2 s2
    have : 0 ≤ ρ * x ^ 2 := by positivity
    rw [abs_le]; constructor <;> nlinarith
  have j1 := (F2 (aV 1 (by simp)) ⟨t0.trans (hu.1.trans hu.2), t1⟩).2
  have j0 := (F2 (aV (-1) (by simp)) ⟨t0, hu.1.trans (hu.2.trans t1)⟩).2
  have wh : 0 ≤ 1 + m1 ^ 2 - L := by have := pow_le_pow_left₀ h0 m01 2; linarith
  have j1 := abs_le.1 (j1.trans (mul_le_mul_of_nonneg_left e1 wh))
  have j0 := abs_le.1 (j0.trans (mul_le_mul_of_nonneg_left e0 wh))
  have g2 : |G x - FF L u| ≤ ρ + (1 + m1 ^ 2 - L) * E := by
    have G1 : G 1 = FF L (Real.arctan (V 1)) := by rw [hG]
    have G0 : G (-1) = FF L (Real.arctan (V (-1))) := by rw [hG]
    rw [← G1] at j1; rw [← G0] at j0
    have g1 := abs_le.1 g1
    have s1 : 0 ≤ 1 - x := by linarith
    have s2 : 0 ≤ 1 + x := by linarith
    have a1 := mul_le_mul_of_nonneg_left j0.1 s1; have a2 := mul_le_mul_of_nonneg_left j0.2 s1
    have b1 := mul_le_mul_of_nonneg_left j1.1 s2; have b2 := mul_le_mul_of_nonneg_left j1.2 s2
    rw [abs_le]; constructor <;> linarith
  have uJ : u ∈ Set.Icc (Real.arctan m0) (Real.arctan m1) := ⟨t0.trans hu.1, hu.2.trans t1⟩
  have f1 := (F2 (aV x hx) uJ).1
  have f2 := T2 (aV x hx) uJ
  rw [Real.tan_arctan] at f2
  rw [hG] at g2
  have wl : 0 < 1 + m0 ^ 2 - L := by linarith
  rw [le_div_iff₀ wl]
  have f3 := f1.trans g2
  calc _ ≤ (1 + m1 ^ 2) * |Real.arctan (V x) - u| * (1 + m0 ^ 2 - L) := mul_le_mul_of_nonneg_right f2 wl.le
    _ = (1 + m1 ^ 2) * ((1 + m0 ^ 2 - L) * |Real.arctan (V x) - u|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f3 (by positivity)
end SigmaFifteen.Num
