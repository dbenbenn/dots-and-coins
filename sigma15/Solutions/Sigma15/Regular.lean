import Solutions.Sigma15.Boxes
/-!
# The rule of a regular box (`RULE.md`, points 1 to 5)
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Rule
open MeasureTheory Finset Tile Ends Arcs SigmaFourteen

variable {w : ℝ → ℝ} {k et : ℝ}

/-! ### Moments -/

theorem intL (h : Dens w k et) {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → |z.2| ≤ 1 → |F z| ≤ C) : Integrable F (lam w) :=
  have := h.isProb
  Integrable.of_bound hF.aestronglyMeasurable C ((ae_lam w).mono fun z hz => hC z hz.1 hz.2)

theorem absL (h : Dens w k et) {F : ℝ × ℝ → ℝ} {C : ℝ} (hC : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → |z.2| ≤ 1 → |F z| ≤ C) : |∫ z, F z ∂lam w| ≤ C := by
  have := h.isProb
  simpa using norm_integral_le_of_norm_le_const (μ := lam w) (f := F) (C := C) ((ae_lam w).mono fun z hz => hC z hz.1 hz.2)

theorem lam_mul (h : Dens w k et) (f g : ℝ → ℝ) : ∫ z, f z.1 * g z.2 ∂lam w = (∫ x, w x * f x ∂u1) * ∫ y, g y ∂u1 := by
  rw [h.integral, ← integral_prod_mul, ← U]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by beta_reduce; ring)

theorem lam_y (h : Dens w k et) : ∫ z, z.2 ∂lam w = 0 := by
  have := lam_mul h (fun _ => 1) (fun y => y)
  simp only [one_mul] at this
  rw [this, integral_u1 (fun y => y)]; simp

theorem lam_xy (h : Dens w k et) : ∫ z, z.1 * z.2 ∂lam w = 0 := by
  rw [lam_mul h (fun x => x) fun y => y, integral_u1 (fun y => y)]; simp

theorem lam_yy (h : Dens w k et) : ∫ z, (z.2 ^ 2 - 1 / 3) ∂lam w = 0 := by
  have := lam_mul h (fun _ => 1) (fun y => y ^ 2 - 1 / 3)
  simp only [one_mul] at this
  rw [this, integral_u1 (fun y => y ^ 2 - 1 / 3), intervalIntegral.integral_sub (by simp) (by simp)]
  simp [integral_pow]; norm_num

theorem U_xxx : ∫ z, z.1 ^ 3 ∂U = 0 := by
  have := U_flip (fun z => z.1 ^ 3) (by fun_prop)
  have e : ∀ x : ℝ, (-x) ^ 3 = -x ^ 3 := fun x => by ring
  simp only [e, integral_neg] at this; linarith

theorem pow_le_one' {x : ℝ} (h : |x| ≤ 1) (n : ℕ) : |x ^ n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h

/-- moments of the direction: `f` is integrated against `1 + k x` up to `et sup |f|` -/
theorem lam_near (h : Dens w k et) {f : ℝ → ℝ} (hf : Measurable f) (h1 : ∀ x, |x| ≤ 1 → |f x| ≤ 1) :
    |∫ z, f z.1 ∂lam w - (∫ z, f z.1 ∂U + k * ∫ z, z.1 * f z.1 ∂U)| ≤ et := by
  have het : 0 ≤ et := (abs_nonneg _).trans (h.near 0 (by simp))
  have i1 : Integrable (fun z : ℝ × ℝ => f z.1) U := intU (hf.comp measurable_fst) fun z a _ => h1 _ a
  have i2 : Integrable (fun z : ℝ × ℝ => z.1 * f z.1) U := intU (C := 1) (measurable_fst.mul (hf.comp measurable_fst)) fun z a _ => abs_mul_le_of (h1 _ a) a
  have i3 : Integrable (fun z : ℝ × ℝ => w z.1 * f z.1) U := intU ((h.meas.comp measurable_fst).mul (hf.comp measurable_fst)) fun z a _ => abs_mul_le_of (h1 _ a) (h.bd a)
  have e : ∫ z, f z.1 ∂lam w - (∫ z, f z.1 ∂U + k * ∫ z, z.1 * f z.1 ∂U) = ∫ z : ℝ × ℝ, (w z.1 - (1 + k * z.1)) * f z.1 ∂U := by
    rw [h.integral, ← integral_const_mul, ← integral_add i1 (i2.const_mul k), ← isub (fun z : ℝ × ℝ => w z.1 * f z.1) (fun z => f z.1 + k * (z.1 * f z.1)) i3 (i1.add (i2.const_mul k))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by beta_reduce; ring)
  rw [e]
  exact absU fun z a _ => abs_mul_le_of (h1 _ a) (h.near _ a)

theorem lam_x (h : Dens w k et) : |∫ z, z.1 ∂lam w - k / 3| ≤ et := by
  have := lam_near h (f := fun x => x) measurable_id fun x hx => hx
  have e : ∀ x : ℝ, x * x = x ^ 2 := fun x => by ring
  simp only [e, U_x, U_xx] at this
  convert this using 2; ring

theorem lam_xx (h : Dens w k et) : |∫ z, (z.1 ^ 2 - 1 / 3) ∂lam w| ≤ et := by
  have i2 : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) U := intU (C := 1) (by fun_prop) fun z a _ => pow_le_one' a 2
  have i3 : Integrable (fun z : ℝ × ℝ => z.1 ^ 3) U := intU (C := 1) (by fun_prop) fun z a _ => pow_le_one' a 3
  have i1 : Integrable (fun z : ℝ × ℝ => z.1) U := intU (C := 1) measurable_fst fun z a _ => a
  have := lam_near h (f := fun x => x ^ 2 - 1 / 3) (by fun_prop) fun x hx => by
    have h1 := pow_le_one' hx 2
    rw [abs_of_nonneg (sq_nonneg x)] at h1
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  have e : ∀ x : ℝ, x * (x ^ 2 - 1 / 3) = x ^ 3 - 1 / 3 * x := fun x => by ring
  simp only [e] at this
  rw [isub (fun z : ℝ × ℝ => z.1 ^ 2) (fun _ => (1 : ℝ) / 3) i2 (integrable_const _), isub (fun z : ℝ × ℝ => z.1 ^ 3) (fun z => 1 / 3 * z.1) i3 (i1.const_mul _),
    integral_const_mul, U_x, U_xx, U_xxx] at this
  simpa using this

/-- **Point 3, shape**: the quadratic terms against their mean. -/
theorem quad_box (h : Dens w k et) (xx yy xy : ℝ) :
    (∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |xx * x ^ 2 + yy * y ^ 2 + xy * (x * y) - (xx + yy) / 3| ≤ 2 * (|xx| + |yy|) / 3 + |xy|) ∧
      |∫ z, (xx * z.1 ^ 2 + yy * z.2 ^ 2 + xy * (z.1 * z.2) - (xx + yy) / 3) ∂lam w| ≤ et * |xx| := by
  constructor
  · intro x y hx hy
    have s : ∀ t : ℝ, |t| ≤ 1 → |t ^ 2 - 1 / 3| ≤ 2 / 3 := fun t ht => by
      have h1 := pow_le_one' ht 2
      rw [abs_of_nonneg (sq_nonneg t)] at h1
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
    have a1 : |xx * (x ^ 2 - 1 / 3)| ≤ |xx| * (2 / 3) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (s x hx) (abs_nonneg _)
    have a2 : |yy * (y ^ 2 - 1 / 3)| ≤ |yy| * (2 / 3) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (s y hy) (abs_nonneg _)
    have a3 : |xy * (x * y)| ≤ |xy| := abs_mul_le_of (abs_mul_le_of hy hx) le_rfl
    rw [show xx * x ^ 2 + yy * y ^ 2 + xy * (x * y) - (xx + yy) / 3 = xx * (x ^ 2 - 1 / 3) + yy * (y ^ 2 - 1 / 3) + xy * (x * y) by ring]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
  · have := h.isProb
    have sq : ∀ t : ℝ, |t| ≤ 1 → |t ^ 2 - 1 / 3| ≤ 2 := fun t a => by
      have h1 := abs_le.1 (pow_le_one' a 2); rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    have j1 : Integrable (fun z : ℝ × ℝ => xx * (z.1 ^ 2 - 1 / 3)) (lam w) := by
      have : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 - 1 / 3) (lam w) := intL h (C := 2) (by fun_prop) fun z a _ => sq _ a
      exact this.const_mul xx
    have j2 : Integrable (fun z : ℝ × ℝ => yy * (z.2 ^ 2 - 1 / 3)) (lam w) := by
      have : Integrable (fun z : ℝ × ℝ => z.2 ^ 2 - 1 / 3) (lam w) := intL h (C := 2) (by fun_prop) fun z _ a => sq _ a
      exact this.const_mul yy
    have j3 : Integrable (fun z : ℝ × ℝ => xy * (z.1 * z.2)) (lam w) := by
      have : Integrable (fun z : ℝ × ℝ => z.1 * z.2) (lam w) := intL h (C := 1) (by fun_prop) fun z a b => abs_mul_le_of b a
      exact this.const_mul xy
    have e : ∫ z, (xx * z.1 ^ 2 + yy * z.2 ^ 2 + xy * (z.1 * z.2) - (xx + yy) / 3) ∂lam w =
        ∫ z, ((xx * (z.1 ^ 2 - 1 / 3) + yy * (z.2 ^ 2 - 1 / 3)) + xy * (z.1 * z.2)) ∂lam w :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => by beta_reduce; ring)
    have a1 := integral_add j1 j2
    have a2 := integral_add (j1.add j2) j3
    simp only [Pi.add_apply] at a2
    have c1 : ∫ z : ℝ × ℝ, xx * (z.1 ^ 2 - 1 / 3) ∂lam w = xx * ∫ z, (z.1 ^ 2 - 1 / 3) ∂lam w := integral_const_mul _ _
    have c2 : ∫ z : ℝ × ℝ, yy * (z.2 ^ 2 - 1 / 3) ∂lam w = 0 := by rw [integral_const_mul, lam_yy h, mul_zero]
    have c3 : ∫ z : ℝ × ℝ, xy * (z.1 * z.2) ∂lam w = 0 := by rw [integral_const_mul, lam_xy h, mul_zero]
    rw [e, a2, a1, c1, c2, c3, add_zero, add_zero, abs_mul, mul_comm |xx|]
    exact mul_le_mul_of_nonneg_right (lam_xx h) (abs_nonneg xx)

/-! ### The rule -/

theorem lin_box {p q p' q' x y : ℝ} (hp : |p| ≤ p') (hq : |q| ≤ q') (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |p * x + q * y| ≤ p' + q' :=
  (abs_add_le _ _).trans (add_le_add (abs_mul_le_of hx hp) (abs_mul_le_of hy hq))

/-- An end `Z` near a linear end, seen through a monotone Lipschitz function: the density becomes a shift. -/
theorem near_lip (h : Dens w k et) {Z : ℝ × ℝ → ℝ} (hZ : Measurable Z) {m p q p' q' κ : ℝ} (hp : |p| ≤ p') (hq : |q| ≤ q')
    (hd : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |Z (x, y) - (m + p * x + q * y)| ≤ κ) {F : ℝ → ℝ} (hF : ML F) :
    Integrable (fun z => F (Z z)) (lam w) ∧
      |∫ z, F (Z z) ∂lam w - ∫ z, F (m + k * p / 3 + p * z.1 + q * z.2) ∂U| ≤ κ + (|k| * p' / 3 + et * (p' + q')) := by
  have het : 0 ≤ et := (abs_nonneg _).trans (h.near 0 (by simp))
  have b : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |F (m + p * x + q * y)| ≤ |F m| + (p' + q') := fun x y hx hy => by
    have e : F (m + p * x + q * y) = F m + (F (m + p * x + q * y) - F m) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((hF.2 _ _).trans ?_))
    rw [show m + p * x + q * y - m = p * x + q * y by ring]; exact lin_box hp hq hx hy
  have c : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |F (Z (x, y)) - F (m + p * x + q * y)| ≤ κ := fun x y hx hy => (hF.2 _ _).trans (hd x y hx hy)
  have i1 : Integrable (fun z => F (Z z)) (lam w) := intL h (C := κ + (|F m| + (p' + q'))) (hF.continuous.measurable.comp hZ) fun z hx hy => by
    have e : F (Z z) = (F (Z (z.1, z.2)) - F (m + p * z.1 + q * z.2)) + F (m + p * z.1 + q * z.2) := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add (c _ _ hx hy) (b _ _ hx hy))
  have i2 : Integrable (fun z : ℝ × ℝ => F (m + p * z.1 + q * z.2)) (lam w) := intL h (hF.continuous.measurable.comp (by fun_prop)) fun z hx hy => b _ _ hx hy
  refine ⟨i1, ?_⟩
  have a1 : |∫ z, F (Z z) ∂lam w - ∫ z, F (m + p * z.1 + q * z.2) ∂lam w| ≤ κ := by
    rw [← isub (fun z => F (Z z)) _ i1 i2]; exact absL h fun z hx hy => c _ _ hx hy
  have a2 := law_lip h hF m p q
  have a3 : |k * p| / 3 + et * (|p| + |q|) ≤ |k| * p' / 3 + et * (p' + q') := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hp (abs_nonneg k)
    have := mul_le_mul_of_nonneg_left (add_le_add hp hq) het
    linarith
  have := (abs_sub_le _ (∫ z, F (m + p * z.1 + q * z.2) ∂lam w) _).trans (add_le_add a1 (a2.trans a3))
  exact this

/-- **The rule of a regular box between two nodes** (points 1 to 4). `Z`: the true end at a distance between the nodes, `s` its place there; `m₀ + p₀ x + q₀ y` and
`m₁ + p₁ x + q₁ y`: the linear parts at the nodes, with the mean of the quadratic terms in `m`. `κ`: deviation from the interpolated linear end (quadratic terms, `del`, `zz / P²`),
`κ₁`: its mean, `χ`: the chord error (`gap_rule`, `gap_quarter`). The digits of the nodes are those of the uniform box with the end shifted by `k p / 3`. -/
theorem regular_box (h : Dens w k et) {Z : ℝ × ℝ → ℝ} (hZ : Measurable Z) {m₀ m₁ p₀ p₁ q₀ q₁ p' q' s κ κ₁ lo hi : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hp : |p₀| ≤ p' ∧ |p₁| ≤ p') (hq : |q₀| ≤ q' ∧ |q₁| ≤ q')
    (hd : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |Z (x, y) - ((1 - s) * (m₀ + p₀ * x + q₀ * y) + s * (m₁ + p₁ * x + q₁ * y))| ≤ κ)
    (hm : |∫ z, (Z z - ((1 - s) * (m₀ + p₀ * z.1 + q₀ * z.2) + s * (m₁ + p₁ * z.1 + q₁ * z.2))) ∂lam w| ≤ κ₁)
    {A B : ℝ × ℝ → ℝ} (hA : A = fun z => m₀ + k * p₀ / 3 + p₀ * z.1 + q₀ * z.2) (hB : B = fun z => m₁ + k * p₁ / 3 + p₁ * z.1 + q₁ * z.2)
    (hr : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → Z (x, y) ∈ Set.Icc lo hi ∧ A (x, y) ∈ Set.Icc lo hi ∧ B (x, y) ∈ Set.Icc lo hi)
    {χ : ℤ → ℝ} (hχ : ∀ x : ℤ, ∫ z, chord (A z - x) (B z - x) s ∂U ≤ χ x) {j : ℤ} (hj : lo < j + 1) (hj' : (j : ℝ) < hi) :
    ∃ E ρ : ℤ → ℝ, ∀ i : ℤ, dgt (lam w) Z i = ((1 - s) * dgt U A i + s * dgt U B i) + (E i - E (i - 1)) + ρ i ∧
      |E i| ≤ (if lo < i + 1 ∧ (i : ℝ) + 1 < hi then κ + (|k| * p' / 3 + et * (p' + q')) + χ (i + 1 : ℤ) else 0) ∧ |ρ i| ≤ ers j (κ₁ + et * p') i := by
  have := h.isProb
  have s0 := hs.1
  have s1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  have het : 0 ≤ et := (abs_nonneg _).trans (h.near 0 (by simp))
  obtain ⟨m, em⟩ : ∃ m, m = (1 - s) * m₀ + s * m₁ := ⟨_, rfl⟩
  obtain ⟨p, ep⟩ : ∃ p, p = (1 - s) * p₀ + s * p₁ := ⟨_, rfl⟩
  obtain ⟨q, eq⟩ : ∃ q, q = (1 - s) * q₀ + s * q₁ := ⟨_, rfl⟩
  have eL : ∀ x y : ℝ, (1 - s) * (m₀ + p₀ * x + q₀ * y) + s * (m₁ + p₁ * x + q₁ * y) = m + p * x + q * y := fun x y => by rw [em, ep, eq]; ring
  have eC : ∀ z : ℝ × ℝ, (1 - s) * A z + s * B z = m + k * p / 3 + p * z.1 + q * z.2 := fun z => by rw [hA, hB, em, ep, eq]; ring
  simp only [eL] at hd hm
  have hp1 : |p| ≤ p' := by rw [ep]; exact abs_comb_le hs hp.1 hp.2
  have hq1 : |q| ≤ q' := by rw [eq]; exact abs_comb_le hs hq.1 hq.2
  obtain ⟨M, hM⟩ : ∃ M, M = κ + (|k| * p' / 3 + et * (p' + q')) := ⟨_, rfl⟩
  have N := fun {F : ℝ → ℝ} (hF : ML F) => near_lip h hZ hp1 hq1 hd hF
  simp only [← eC, ← hM] at N
  have Am : Measurable A := by rw [hA]; fun_prop
  have Bm : Measurable B := by rw [hB]; fun_prop
  have bR : ∀ {t : ℝ}, t ∈ Set.Icc lo hi → |t| ≤ max |lo| |hi| := fun ht => abs_le_max_abs_abs ht.1 ht.2
  have iA : Integrable A U := intU Am fun z a b => bR (hr z.1 z.2 a b).2.1
  have iB : Integrable B U := intU Bm fun z a b => bR (hr z.1 z.2 a b).2.2
  have iC : Integrable (fun z => (1 - s) * A z + s * B z) U := (iA.const_mul _).add (iB.const_mul _)
  have iZ : Integrable Z (lam w) := intL h hZ fun z a b => bR (hr z.1 z.2 a b).1
  have jA := fun x => (integrable_pp U iA x).const_mul (1 - s)
  have jB := fun x => (integrable_pp U iB x).const_mul s
  have jC := fun x => integrable_pp U iC x
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℝ, T = fun x => ∫ z, pp (Z z - x) ∂lam w := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T' : ℝ → ℝ, T' = fun x => (1 - s) * ∫ z, pp (A z - x) ∂U + s * ∫ z, pp (B z - x) ∂U := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ∫ z, Z z ∂lam w - ∫ z, ((1 - s) * A z + s * B z) ∂U := ⟨_, rfl⟩
  have ch : ∀ x, ∫ z, chord (A z - x) (B z - x) s ∂U = T' x - ∫ z, pp ((1 - s) * A z + s * B z - x) ∂U := fun x => by
    rw [hT']; beta_reduce
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (jA x) (jB x),
      ← isub (fun z => (1 - s) * pp (A z - x) + s * pp (B z - x)) _ ((jA x).add (jB x)) (jC x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    beta_reduce; unfold chord
    rw [show (1 - s) * (A z - x) + s * (B z - x) = (1 - s) * A z + s * B z - x by ring]
  have ch0 : ∀ x, 0 ≤ ∫ z, chord (A z - x) (B z - x) s ∂U := fun x => integral_nonneg fun z => chord_nonneg hs
  have eD : ∀ x, T x - T' x = (∫ z, pp (Z z - x) ∂lam w - ∫ z, pp ((1 - s) * A z + s * B z - x) ∂U) - ∫ z, chord (A z - x) (B z - x) s ∂U := fun x => by
    rw [ch, hT]; ring
  have eD' : ∀ x, δ - (T x - T' x) = (∫ z, (Z z - pp (Z z - x)) ∂lam w - ∫ z, (((1 - s) * A z + s * B z) - pp ((1 - s) * A z + s * B z - x)) ∂U) +
      ∫ z, chord (A z - x) (B z - x) s ∂U := fun x => by
    rw [eD, isub (fun z => Z z) _ iZ (integrable_pp (lam w) iZ x), isub (fun z => (1 - s) * A z + s * B z) _ iC (jC x), hδ]; ring
  have dl : |δ| ≤ κ₁ + et * p' := by
    have i1 : Integrable (fun z : ℝ × ℝ => z.1) (lam w) := intL h (C := 1) measurable_fst fun z a _ => a
    have i2 : Integrable (fun z : ℝ × ℝ => z.2) (lam w) := intL h (C := 1) measurable_snd fun z _ a => a
    have j1 : Integrable (fun z : ℝ × ℝ => z.1) U := intU (C := 1) measurable_fst fun z a _ => a
    have j2 : Integrable (fun z : ℝ × ℝ => z.2) U := intU (C := 1) measurable_snd fun z _ a => a
    have y0 : ∫ z : ℝ × ℝ, z.2 ∂U = 0 := by rw [integral_U j2]; simp
    have e1 : ∫ z : ℝ × ℝ, (m + p * z.1 + q * z.2) ∂lam w = m + p * ∫ z, z.1 ∂lam w := by
      rw [integral_add (f := fun z : ℝ × ℝ => m + p * z.1) ((integrable_const _).add (i1.const_mul p)) (i2.const_mul q), integral_add (integrable_const _) (i1.const_mul p),
        integral_const_mul, integral_const_mul, lam_y h]; simp
    have e2 : ∫ z, ((1 - s) * A z + s * B z) ∂U = m + k * p / 3 := by
      simp only [eC]
      rw [integral_add (f := fun z : ℝ × ℝ => m + k * p / 3 + p * z.1) ((integrable_const _).add (j1.const_mul p)) (j2.const_mul q), integral_add (integrable_const _) (j1.const_mul p),
        integral_const_mul, integral_const_mul, y0, U_x]; simp
    have il : Integrable (fun z : ℝ × ℝ => m + p * z.1 + q * z.2) (lam w) := ((integrable_const _).add (i1.const_mul p)).add (i2.const_mul q)
    rw [isub (fun z => Z z) _ iZ il, e1] at hm
    have e3 : δ = (∫ z, Z z ∂lam w - (m + p * ∫ z, z.1 ∂lam w)) + p * (∫ z, z.1 ∂lam w - k / 3) := by rw [hδ, e2]; ring
    rw [e3]
    refine (abs_add_le _ _).trans (add_le_add hm ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul (lam_x h) hp1 (abs_nonneg _) het
  obtain ⟨E, ρ, H1⟩ := tails_dec (T := T) (T' := T') (δ := δ) (κ₁ := κ₁ + et * p') (lo := lo) (hi := hi) (κ := fun x => M + χ x)
    (fun x hx => by
      have a1 : T x = ∫ z, Z z ∂lam w - x := by
        rw [hT]; beta_reduce
        rw [integral_congr_ae (g := fun z => Z z - x) ((ae_lam w).mono fun z hz => pp_of_nonneg (by linarith [(hr z.1 z.2 hz.1 hz.2).1.1])),
          isub (fun z => Z z) (fun _ => (x : ℝ)) iZ (integrable_const _)]; simp
      have a2 : ∀ {g : ℝ × ℝ → ℝ}, Integrable g U → (∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → lo ≤ g (x, y)) → ∫ z, pp (g z - x) ∂U = ∫ z, g z ∂U - x := fun {g} ig hg => by
        rw [integral_congr_ae (g := fun z => g z - x) (ae_U.mono fun z hz => pp_of_nonneg (by linarith [hg z.1 z.2 hz.1 hz.2])),
          isub (fun z => g z) (fun _ => (x : ℝ)) ig (integrable_const _)]; simp
      rw [a1, hT', hδ, integral_add (iA.const_mul _) (iB.const_mul _), integral_const_mul, integral_const_mul]; beta_reduce
      rw [a2 iA fun x y a b => (hr x y a b).2.1.1, a2 iB fun x y a b => (hr x y a b).2.2.1]; ring)
    (fun x hx => by
      have a1 : T x = 0 := by
        rw [hT]; exact integral_eq_zero_of_ae ((ae_lam w).mono fun z hz => pp_of_nonpos (by linarith [(hr z.1 z.2 hz.1 hz.2).1.2]))
      have a2 : ∀ {g : ℝ × ℝ → ℝ}, (∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → g (x, y) ≤ hi) → ∫ z, pp (g z - x) ∂U = 0 := fun {g} hg =>
        integral_eq_zero_of_ae (ae_U.mono fun z hz => pp_of_nonpos (by linarith [hg z.1 z.2 hz.1 hz.2]))
      rw [a1, hT']; beta_reduce
      rw [a2 fun x y a b => (hr x y a b).2.1.2, a2 fun x y a b => (hr x y a b).2.2.2]; simp)
    (fun x _ _ => by
      have b1 := abs_le.1 (N (ml_pp x)).2
      have b2 := abs_le.1 (N (ml_pp' x)).2
      have b3 := hχ x
      have b4 := ch0 x
      constructor
      · rw [eD, abs_le]; constructor <;> linarith [b1.1, b1.2]
      · rw [eD', abs_le]; constructor <;> linarith [b2.1, b2.2])
    dl hj hj'
  refine ⟨E, ρ, fun i => ⟨?_, ?_, (H1 i).2.2⟩⟩
  · have e1 : ∀ {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] {g : ℝ × ℝ → ℝ}, Integrable g ν → dgt ν g i = ∫ z, pp (g z - i) ∂ν - ∫ z, pp (g z - (i + 1)) ∂ν :=
      fun {ν} _ {g} hg => integral_H ν hg i
    rw [e1 iZ, e1 iA, e1 iB]
    have := (H1 i).1
    rw [hT, hT'] at this
    beta_reduce at this
    rw [this]; ring
  · have := (H1 i).2.1
    rw [hM] at this
    refine this.trans (le_of_eq ?_)
    split_ifs <;> rfl

/-- **Point 5**: the digit of the true end against that of the interpolated linear end; `digit_between` puts the latter between the nodes when the travel has one
sign, `digit_near` within `V` of a node in any case. -/
theorem regular_digit (h : Dens w k et) {Z : ℝ × ℝ → ℝ} (hZ : Measurable Z) {m p q p' q' κ : ℝ} (hp : |p| ≤ p') (hq : |q| ≤ q')
    (hd : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |Z (x, y) - (m + p * x + q * y)| ≤ κ) (i : ℤ) :
    |dgt (lam w) Z i - dgt U (fun z => m + k * p / 3 + p * z.1 + q * z.2) i| ≤ κ + (|k| * p' / 3 + et * (p' + q')) :=
  (near_lip h hZ hp hq hd (ml_H i)).2

end SigmaFifteen.Rule
