import Solutions.Sigma15.Regular
import Solutions.Sigma15.Area
/-!
# From boxes to the strings of a region (`RULE.md`, point 6)

A box gives local errors of the two ends of an arc (`regular_box`, `sing_dec`); here they become `Dec` for the periodic string of the arc over a region.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Rule
open MeasureTheory Finset Tile Ends Arcs SigmaFourteen

/-- **Local errors become a periodic decomposition.** `x`: digits on the line (end minus start), `y`: the comparison, errors only inside `(lo, hi)`. -/
theorem local_dec {n M : ℕ} (hn : 0 < n) {x y dl rs : ℤ → ℝ} {lo hi : ℝ}
    (h : ∃ E ρ : ℤ → ℝ, ∀ i : ℤ, x i = y i + (E i - E (i - 1)) + ρ i ∧ |E i| ≤ (if lo < i + 1 ∧ (i : ℝ) + 1 < hi then dl i else 0) ∧ |ρ i| ≤ rs i)
    (h1 : -(((M : ℝ) - 1) * n) ≤ lo) (h2 : hi ≤ ((M : ℝ) - 1) * n) :
    Dec n (turns n M x) (turns n M y) (turns n M fun i => if lo < i + 1 ∧ (i : ℝ) + 1 < hi then dl i else 0) (turns n M rs) := by
  obtain ⟨E, ρ, H⟩ := h
  refine turns_dec hn (E := E) (ρ := ρ) (fun i => (H i).1) (fun i => (H i).2.1) (fun i => (H i).2.2) fun i hi' => ?_
  have h := (H i).2.1
  split_ifs at h with c
  · exfalso
    have c1 : (-((M - 1) * n) : ℤ) < i + 1 := by exact_mod_cast h1.trans_lt c.1
    have c2 : (i + 1 : ℤ) < (M - 1) * n := by exact_mod_cast c.2.trans_le h2
    have : |i| ≤ (M - 1) * n := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  · exact abs_nonpos_iff.1 h

/-- The two ends of an arc: the errors of the end and of the start add up. -/
theorem local_sub {x y x' y' dl rs dl' rs' : ℤ → ℝ} (h : ∃ E ρ : ℤ → ℝ, ∀ i : ℤ, x i = y i + (E i - E (i - 1)) + ρ i ∧ |E i| ≤ dl i ∧ |ρ i| ≤ rs i)
    (h' : ∃ E ρ : ℤ → ℝ, ∀ i : ℤ, x' i = y' i + (E i - E (i - 1)) + ρ i ∧ |E i| ≤ dl' i ∧ |ρ i| ≤ rs' i) :
    ∃ E ρ : ℤ → ℝ, ∀ i : ℤ, x i - x' i = (y i - y' i) + (E i - E (i - 1)) + ρ i ∧ |E i| ≤ dl i + dl' i ∧ |ρ i| ≤ rs i + rs' i := by
  obtain ⟨E, ρ, H⟩ := h
  obtain ⟨E', ρ', H'⟩ := h'
  refine ⟨fun i => E i - E' i, fun i => ρ i - ρ' i, fun i => ⟨?_, ?_, ?_⟩⟩
  · rw [(H i).1, (H' i).1]; ring
  · exact (abs_sub _ _).trans (add_le_add (H i).2.1 (H' i).2.1)
  · exact (abs_sub _ _).trans (add_le_add (H i).2.2 (H' i).2.2)

/-- The digit of an end over a region is the weighted sum of its digits over the pieces. -/
theorem dgt_split {ι : Type*} (B : Finset ι) {S : Set PQ} {Q : ι → Set PQ} (hS : MeasurableSet S) (hQ : ∀ b ∈ B, MeasurableSet (Q b)) (hfin : volume S ≠ ⊤)
    (hQf : ∀ b ∈ B, volume (Q b) ≠ ⊤) (hc : ∀ᵐ y : PQ, S.indicator (fun _ => (1 : ℝ)) y = ∑ b ∈ B, (Q b).indicator (fun _ => (1 : ℝ)) y)
    {z : PQ → ℝ} (hz : Measurable z) (i : ℤ) : dgt (nu S) z i = ∑ b ∈ B, volume.real (Q b) / volume.real S * dgt (nu (Q b)) z i :=
  nu_split B hS hQ hfin hQf hc (F := fun y => H (z y - i)) (continuous_H.measurable.comp (hz.sub_const _)) (C := 1) fun y => by
    rw [abs_of_nonneg (H_mem _).1]; exact (H_mem _).2

/-- **The string of an arc over a region cut into pieces**, from decompositions over the pieces (`local_dec`). -/
theorem region_dec {ι : Type*} (B : Finset ι) {S : Set PQ} {Q : ι → Set PQ} (hS : MeasurableSet S) (hQ : ∀ b ∈ B, MeasurableSet (Q b)) (hfin : volume S ≠ ⊤)
    (hQf : ∀ b ∈ B, volume (Q b) ≠ ⊤) (hc : ∀ᵐ y : PQ, S.indicator (fun _ => (1 : ℝ)) y = ∑ b ∈ B, (Q b).indicator (fun _ => (1 : ℝ)) y)
    {s e : PQ → ℝ} (hs : Measurable s) (he : Measurable e) {n M : ℕ} {A dl rs : ι → ℤ → ℝ}
    (h : ∀ b ∈ B, Dec n (arcStr (nu (Q b)) n M s e) (A b) (dl b) (rs b)) :
    Dec n (arcStr (nu S) n M s e) (fun i => ∑ b ∈ B, volume.real (Q b) / volume.real S * A b i)
      (fun i => ∑ b ∈ B, volume.real (Q b) / volume.real S * dl b i) (fun i => ∑ b ∈ B, volume.real (Q b) / volume.real S * rs b i) := by
  have e1 : arcStr (nu S) n M s e = fun i => ∑ b ∈ B, volume.real (Q b) / volume.real S * arcStr (nu (Q b)) n M s e i := by
    funext i
    simp only [arcStr, turns, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [dgt_split B hS hQ hfin hQf hc he, dgt_split B hS hQ hfin hQf hc hs, ← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by ring
  rw [e1]
  exact Dec.sum B _ (fun b _ => div_nonneg measureReal_nonneg measureReal_nonneg) h

/-- In a box the digits of an end are those of the end in the coordinates of the box, with the density. -/
theorem dgt_Box {lo hi c a d e : ℝ} (ha : 0 < a) (he : 0 < e) (h0 : 0 ≤ c - a) (h1 : c + a ≤ Real.pi / 6) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hv0 : 0 ≤ d - e) (hv1 : d + e ≤ 1) {W : ℝ} (hW : W = ∫ z, wid lo hi (c + a * z.1) ∂U) (hW0 : 0 < W)
    {k et : ℝ} (hk : ∀ x, |x| ≤ 1 → |wid lo hi (c + a * x) / W - (1 + k * x)| ≤ et) {z : PQ → ℝ} (hz : Measurable z) (i : ℤ) :
    dgt (nu (Box lo hi (c - a) (c + a) (d - e) (d + e))) z i =
      dgt (lam fun x => wid lo hi (c + a * x) / W) (fun t => z (pt lo hi (c + a * t.1) (d + e * t.2))) i :=
  (box_law ha he h0 h1 hlo hlh hv0 hv1 hW hW0 hk).2.2 (fun y => H (z y - i)) (continuous_H.measurable.comp (hz.sub_const _)) 1 fun y => by
    rw [abs_of_nonneg (H_mem _).1]; exact (H_mem _).2

/-- The full circle minus the disks plus the lenses: decompositions of the arcs give that of the partner (compare `Arcs.dig_fN`, `Arcs.dig_fM`). -/
theorem partner_dec {ι ι' : Type*} (F : Finset ι) (P : Finset ι') {n : ℕ} {a A dl rs : ι → ℤ → ℝ} {a' A' dl' rs' : ι' → ℤ → ℝ}
    (h : ∀ i ∈ F, Dec n (a i) (A i) (dl i) (rs i)) (h' : ∀ i ∈ P, Dec n (a' i) (A' i) (dl' i) (rs' i)) :
    Dec n (fun k => 1 - ∑ i ∈ F, a i k + ∑ i ∈ P, a' i k) (fun k => 1 - ∑ i ∈ F, A i k + ∑ i ∈ P, A' i k)
      (fun k => ∑ i ∈ F, dl i k + ∑ i ∈ P, dl' i k) (fun k => ∑ i ∈ F, rs i k + ∑ i ∈ P, rs' i k) := by
  have one : Dec n (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) := ⟨fun _ => 0, fun _ => 0, fun _ => rfl, fun _ => by simp⟩
  have h1 := Dec.sum F (fun _ => 1) (fun _ _ => zero_le_one) h
  have h2 := Dec.sum P (fun _ => 1) (fun _ _ => zero_le_one) h'
  simp only [one_mul] at h1 h2
  have h3 := (one.add (h1.smul (-1))).add h2
  simp only [abs_neg, abs_one, one_mul, neg_one_mul, zero_add, ← sub_eq_add_neg] at h3
  exact h3

/-! ### The function `g` of `RULE.md` -/

/-- `g(β) = r² + L² - 2 r L cos(β - ψ) + 2 √σ (L cos(ψ - u) - r cos(β - u))` for the disk about `l + √σ u`, `l = circ L ψ`. -/
def gR (σ L ψ u r β : ℝ) : ℝ := r ^ 2 + L ^ 2 - 2 * r * L * Real.cos (β - ψ) + 2 * √σ * (L * Real.cos (ψ - u) - r * Real.cos (β - u))
/-- its derivative -/
def gR' (σ L ψ u r β : ℝ) : ℝ := 2 * r * L * Real.sin (β - ψ) + 2 * √σ * (r * Real.sin (β - u))

theorem gR_eq {σ : ℝ} (hσ : 0 ≤ σ) (L ψ u r β : ℝ) : nsq (circ r β - (circ L ψ + circ √σ u)) - σ = gR σ L ψ u r β := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h30 : √3 ≠ (0 : ℝ) := by positivity
  have hs : √σ ^ 2 = σ := Real.sq_sqrt hσ
  have e : 3 * (r * Real.sin β / √3 - (L * Real.sin ψ / √3 + √σ * Real.sin u / √3)) ^ 2 = (r * Real.sin β - (L * Real.sin ψ + √σ * Real.sin u)) ^ 2 := by
    rw [← add_div, ← sub_div, div_pow, h3]; ring
  simp only [nsq, circ, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, gR]
  rw [e, Real.cos_sub, Real.cos_sub, Real.cos_sub]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq β + L ^ 2 * Real.sin_sq_add_cos_sq ψ + √σ ^ 2 * Real.sin_sq_add_cos_sq u + hs

theorem gR_deriv (σ L ψ u r β : ℝ) : HasDerivAt (gR σ L ψ u r) (gR' σ L ψ u r β) β := by
  have c : ∀ a : ℝ, HasDerivAt (fun β => Real.cos (β - a)) (-Real.sin (β - a)) β := fun a => by
    simpa using (Real.hasDerivAt_cos (β - a)).comp_sub_const β a
  have h := (((c ψ).const_mul (2 * r * L)).const_sub (r ^ 2 + L ^ 2)).add ((((c u).const_mul r).const_sub (L * Real.cos (ψ - u))).const_mul (2 * √σ))
  exact h.congr_deriv (by unfold gR'; ring)

/-- A zero of `g` with positive slope is the end `φ + hw`, one with negative slope the start `φ - hw`, up to whole turns; `R`, `φ` are the polar coordinates of the center. -/
theorem end_of_root {σ L ψ u r R φ x : ℝ} (hσ : 0 ≤ σ) (hr : 0 < r) (hR : 0 < R) (hc : circ L ψ + circ √σ u = circ R φ) (h : gR σ L ψ u r x = 0) :
    (0 < gR' σ L ψ u r x → ∃ m : ℤ, x + m * (2 * Real.pi) = φ + Disks.hw σ R r) ∧
      (gR' σ L ψ u r x < 0 → ∃ m : ℤ, x + m * (2 * Real.pi) = φ - Disks.hw σ R r) := by
  have eg : gR σ L ψ u r = fun β => r ^ 2 + R ^ 2 - 2 * r * R * Real.cos (β - φ) - σ := by
    funext β; rw [← gR_eq hσ, hc, Disks.nsq_circ_sub]
  have eg' : gR' σ L ψ u r x = 2 * r * R * Real.sin (x - φ) := by
    have c : HasDerivAt (fun β => Real.cos (β - φ)) (-Real.sin (x - φ)) x := by simpa using (Real.hasDerivAt_cos (x - φ)).comp_sub_const x φ
    have h2 := ((c.const_mul (2 * r * R)).const_sub (r ^ 2 + R ^ 2)).sub_const σ
    have h1 := gR_deriv σ L ψ u r x
    rw [eg] at h1
    rw [h1.unique h2]; ring
  have hcos : Real.cos (x - φ) = Disks.gc σ R r := by
    rw [eg] at h; beta_reduce at h
    unfold Disks.gc; rw [eq_div_iff (by positivity)]; linarith
  have hrR : 0 < 2 * r * R := by positivity
  obtain ⟨m, hm⟩ := Disks.exists_turn (x - φ)
  obtain ⟨y, hy⟩ : ∃ y, y = x - φ + m * (2 * Real.pi) := ⟨_, rfl⟩
  have cy : Real.cos y = Disks.gc σ R r := by rw [hy, Real.cos_add_int_mul_two_pi, hcos]
  have sy : Real.sin y = Real.sin (x - φ) := by rw [hy, Real.sin_add_int_mul_two_pi]
  rw [← hy] at hm
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  rw [eg', ← sy]
  constructor <;> intro hs <;> refine ⟨m, ?_⟩
  · have s0 : 0 < Real.sin y := pos_of_mul_pos_right hs hrR.le
    have y0 : 0 ≤ y := by
      by_contra hc; exact absurd s0 (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_le.1 hc).le m1))
    rw [Disks.hw, ← cy, Real.arccos_cos y0 m2, hy]; ring
  · have s0 : Real.sin y < 0 := by
      by_contra hc; exact absurd hs (not_lt.2 (mul_nonneg hrR.le (not_lt.1 hc)))
    have y0 : y ≤ 0 := by
      by_contra hc; exact absurd s0 (not_lt.2 (Real.sin_nonneg_of_nonneg_of_le_pi (not_le.1 hc).le m2))
    rw [Disks.hw, ← cy, ← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith), hy]; ring

/-- **`del`**: a model `m` with `|g(m)| ≤ γ δ` and slope at least `γ > 0` on `[m - δ, m + δ]` is within `δ` of the end; with slope at most `-γ`, of the start. -/
theorem model_near {σ L ψ u r R φ m γ δ : ℝ} (hσ : 0 ≤ σ) (hr : 0 < r) (hR : 0 < R) (hc : circ L ψ + circ √σ u = circ R φ) (hγ : 0 < γ) (hδ : 0 ≤ δ)
    (hg : |gR σ L ψ u r m| ≤ γ * δ) :
    ((∀ x ∈ Set.Icc (m - δ) (m + δ), γ ≤ gR' σ L ψ u r x) → ∃ j : ℤ, |φ + Disks.hw σ R r + j * (2 * Real.pi) - m| ≤ δ) ∧
      ((∀ x ∈ Set.Icc (m - δ) (m + δ), gR' σ L ψ u r x ≤ -γ) → ∃ j : ℤ, |φ - Disks.hw σ R r + j * (2 * Real.pi) - m| ≤ δ) := by
  constructor <;> intro hs
  · obtain ⟨x, hx, e⟩ := root_near hδ (fun x _ => gR_deriv σ L ψ u r x) hs hg
    obtain ⟨j, hj⟩ := (end_of_root hσ hr hR hc e).1 (hγ.trans_le (hs x hx))
    exact ⟨-j, by rw [← hj, abs_le]; push_cast; constructor <;> linarith [hx.1, hx.2]⟩
  · obtain ⟨x, hx, e⟩ := root_near (g := fun x => -gR σ L ψ u r x) (g' := fun x => -gR' σ L ψ u r x) (γ := γ) hδ
      (fun x _ => (gR_deriv σ L ψ u r x).neg) (fun x hx => by have := hs x hx; beta_reduce; linarith)
      (by rw [abs_neg]; exact hg)
    obtain ⟨j, hj⟩ := (end_of_root hσ hr hR hc (neg_eq_zero.1 e)).2 (by linarith [hs x hx])
    exact ⟨-j, by rw [← hj, abs_le]; push_cast; constructor <;> linarith [hx.1, hx.2]⟩

theorem ray_step {f f' : ℝ → ℝ} {C : ℝ} (n : ℕ) (h0 : f 0 = 0) (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f' t| ≤ C * t ^ n) : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ C / (n + 1) * t ^ (n + 1) := by
  intro t ht
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := f) (f' := f') (a := 0) (b := 1) (B := fun t => C / (n + 1) * t ^ (n + 1))
    (B' := fun t => C * t ^ n) (fun x hx => (hf x hx).continuousAt.continuousWithinAt) (fun x hx => (hf x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)
    (by simp [h0]) (fun x => ?_) (fun x hx => hb x ⟨hx.1, hx.2.le⟩) ht
  have := (hasDerivAt_pow (n + 1) x).const_mul (C / (n + 1))
  refine this.congr_deriv ?_
  push_cast; field_simp

/-- **Remainder along a ray** (`deltest.py`): `h t = g(model at t)`. With exact Taylor coefficients the first three terms vanish; with rounded ones they stay. -/
theorem ray_bound {h h₁ h₂ h₃ : ℝ → ℝ} {C : ℝ} (d₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h₁ t) t) (d₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h₁ (h₂ t) t)
    (d₃ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h₂ (h₃ t) t) (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h₃ t| ≤ C) :
    |h 1| ≤ |h 0| + |h₁ 0| + |h₂ 0| / 2 + C / 6 := by
  have a1 := ray_step (f := fun t => h₂ t - h₂ 0) (f' := h₃) (C := C) 0 (sub_self _) (fun t ht => (d₃ t ht).sub_const _) (by simpa using hC)
  have a2 := ray_step (f := fun t => h₁ t - h₁ 0 - h₂ 0 * t) (f' := fun t => h₂ t - h₂ 0) (C := C) 1 (by simp)
    (fun t ht => (((d₂ t ht).sub_const (h₁ 0)).sub ((hasDerivAt_id t).const_mul (h₂ 0))).congr_deriv (by ring)) (by simpa using a1)
  have a3 := ray_step (f := fun t => h t - h 0 - h₁ 0 * t - h₂ 0 * t ^ 2 / 2) (f' := fun t => h₁ t - h₁ 0 - h₂ 0 * t) (C := C / 2) 2 (by simp)
    (fun t ht => by
      have := (((d₁ t ht).sub_const (h 0)).sub ((hasDerivAt_id t).const_mul (h₁ 0))).sub (((hasDerivAt_pow 2 t).const_mul (h₂ 0)).div_const 2)
      refine this.congr_deriv ?_
      push_cast; ring) (fun t ht => by have := a2 t ht; norm_num at this ⊢; exact this) 1 ⟨zero_le_one, le_rfl⟩
  norm_num at a3
  have e : h 1 = (h 1 - h 0 - h₁ 0 - h₂ 0 / 2) + (h 0 + h₁ 0 + h₂ 0 / 2) := by ring
  have b1 := abs_add_le (h 0 + h₁ 0) (h₂ 0 / 2)
  have b2 := abs_add_le (h 0) (h₁ 0)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at b1
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

end SigmaFifteen.Rule
