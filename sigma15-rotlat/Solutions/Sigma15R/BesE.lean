import Solutions.Sigma15R.BesD
import Mathlib.Analysis.Convex.Deriv
/-! # Scans of Bessel series: between the nodes -/
set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
namespace SigmaFifteen.Bes
open SigmaFourteen.Rotlat SigmaFifteen.FarR Set

/-- linear interpolation -/
def lin (a b u v x : ℝ) : ℝ := ((b - x) * u + (x - a) * v) / (b - a)
/-- `f` differs from its linear interpolation on `[a, b]` like a function with second derivative at most `M` -/
def Near (M : ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop := ∀ x ∈ Icc a b, |f x - lin a b (f a) (f b) x| ≤ M * ((x - a) * (b - x) / 2)

theorem lin_mono {a b u v u' v' x : ℝ} (hx : x ∈ Icc a b) (hab : a < b) (h1 : u ≤ u') (h2 : v ≤ v') : lin a b u v x ≤ lin a b u' v' x := by
  unfold lin
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ b - x by linarith [hx.2]); have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ x - a by linarith [hx.1])
  linarith
theorem lin_const {a b c x : ℝ} (hab : a < b) : lin a b c c x = c := by
  unfold lin; have : b - a ≠ 0 := by linarith
  field_simp; ring
theorem lin_add_const {a b u v c x : ℝ} (hab : a < b) : lin a b (u + c) (v + c) x = lin a b u v x + c := by
  unfold lin; have : b - a ≠ 0 := by linarith
  field_simp; ring
theorem lin_le {a b u v c x : ℝ} (hx : x ∈ Icc a b) (hab : a < b) (h1 : u ≤ c) (h2 : v ≤ c) : lin a b u v x ≤ c := (lin_mono hx hab h1 h2).trans (lin_const hab).le

theorem Near.of_deriv2 {f f' f'' : ℝ → ℝ} {a b M : ℝ} (hab : a < b) (h1 : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (h2 : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hM : ∀ x ∈ Icc a b, |f'' x| ≤ M) : Near M f a b := by
  have key : ∀ s : ℝ, |s| = 1 → ∀ x ∈ Icc a b, s * (f x - lin a b (f a) (f b) x) ≤ M * ((x - a) * (b - x) / 2) := fun s hs x hx => by
    have cv : ConvexOn ℝ (Icc a b) fun x => s * f x + M * x ^ 2 / 2 := by
      refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => s * f' x + M * x) (f'' := fun x => s * f'' x + M) (convex_Icc a b) ?_ ?_ ?_ ?_
      · intro x hx
        exact ((h1 x hx).continuousAt.const_mul s).continuousWithinAt.add (by fun_prop)
      · intro x hx
        refine HasDerivAt.hasDerivWithinAt ?_
        exact (((h1 x (interior_subset hx)).const_mul s).add (((hasDerivAt_pow 2 x).const_mul M).div_const 2)).congr_deriv (by simp; ring)
      · intro x hx
        refine HasDerivAt.hasDerivWithinAt ?_
        exact (((h2 x (interior_subset hx)).const_mul s).add ((hasDerivAt_id x).const_mul M)).congr_deriv (by simp)
      · intro x hx
        have := (abs_le.1 ((abs_mul s _).trans_le ((by rw [hs, one_mul]; exact hM x (interior_subset hx)) : |s| * |f'' x| ≤ M))).1
        linarith
    have p : 0 < b - a := by linarith
    have h := cv.2 (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) (show 0 ≤ (b - x) / (b - a) from div_nonneg (by linarith [hx.2]) p.le) (show 0 ≤ (x - a) / (b - a) from div_nonneg (by linarith [hx.1]) p.le) (by field_simp; ring)
    simp only [smul_eq_mul] at h
    have ex : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by field_simp; ring
    rw [ex] at h
    unfold lin
    have e2 : (b - x) / (b - a) * (s * f a + M * a ^ 2 / 2) + (x - a) / (b - a) * (s * f b + M * b ^ 2 / 2) - M * x ^ 2 / 2 =
        s * (((b - x) * f a + (x - a) * f b) / (b - a)) + M * ((x - a) * (b - x) / 2) := by field_simp; ring
    linarith
  intro x hx
  have h1 := key 1 (by simp) x hx; have h2 := key (-1) (by simp) x hx
  rw [abs_le]; constructor <;> linarith

theorem Near.add {f g : ℝ → ℝ} {a b M N : ℝ} (hf : Near M f a b) (hg : Near N g a b) : Near (M + N) (fun x => f x + g x) a b := fun x hx => by
  have h := (abs_add_le _ _).trans (add_le_add (hf x hx) (hg x hx))
  have e : f x + g x - lin a b (f a + g a) (f b + g b) x = (f x - lin a b (f a) (f b) x) + (g x - lin a b (g a) (g b) x) := by unfold lin; ring
  rw [e]; refine h.trans (le_of_eq ?_); ring
theorem Near.const_mul {f : ℝ → ℝ} {a b M : ℝ} (hf : Near M f a b) (c : ℝ) : Near (|c| * M) (fun x => c * f x) a b := fun x hx => by
  have e : c * f x - lin a b (c * f a) (c * f b) x = c * (f x - lin a b (f a) (f b) x) := by unfold lin; ring
  simp only; rw [e, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hf x hx) (abs_nonneg c)
theorem Near.mono {f : ℝ → ℝ} {a b M N : ℝ} (hf : Near M f a b) (h : M ≤ N) : Near N f a b := fun x hx =>
  (hf x hx).trans (mul_le_mul_of_nonneg_right h (div_nonneg (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])) (by norm_num)))
theorem Near.const (c : ℝ) {a b : ℝ} (hab : a < b) : Near 0 (fun _ => c) a b := fun x _ => by simp only; rw [lin_const hab]; simp
theorem Near.sum {α : Type*} {F : α → ℝ → ℝ} {K : α → ℝ} {a b : ℝ} (hab : a < b) : ∀ l : List α, (∀ t ∈ l, Near (K t) (F t) a b) →
    Near (l.map K).sum (fun x => (l.map fun t => F t x).sum) a b
  | [], _ => by simpa using Near.const 0 hab
  | t :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact (h t List.mem_cons_self).add (Near.sum hab l fun t ht => h t (List.mem_cons_of_mem _ ht))
/-- the bound that the scans use -/
theorem Near.le {f : ℝ → ℝ} {a b M x : ℝ} (hf : Near M f a b) (hM : 0 ≤ M) (hx : x ∈ Icc a b) : f x ≤ lin a b (f a) (f b) x + M * (b - a) ^ 2 / 8 := by
  have h := (abs_le.1 (hf x hx)).2
  have : (x - a) * (b - x) / 2 ≤ (b - a) ^ 2 / 8 := by nlinarith [sq_nonneg (2 * x - a - b)]
  have := mul_le_mul_of_nonneg_left this hM
  linarith

/-! ### The three variables -/
theorem near_cos (m : ℕ) {a b : ℝ} (hab : a < b) : Near ((m : ℝ) ^ 2) (fun φ => Real.cos (m * φ)) a b := by
  refine Near.of_deriv2 (f' := fun φ => -(m * Real.sin (m * φ))) (f'' := fun φ => -(m ^ 2 * Real.cos (m * φ))) hab (fun x _ => ?_) (fun x _ => ?_) fun x _ => ?_
  · exact (((hasDerivAt_id x).const_mul (m : ℝ)).cos).congr_deriv (by simp; ring)
  · exact ((((hasDerivAt_id x).const_mul (m : ℝ)).sin).const_mul (m : ℝ)).neg.congr_deriv (by simp; ring)
  · rw [abs_neg, abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- bound of the second derivatives of the terms of a shell -/
def KB (N : ℕ) : ℝ := wn N ^ 2 * (8 / 10 / √(wn N) * (111 / 2 * wn N / (111 / 2 * wn N - 63)))

theorem KB_amp {N : ℕ} (hN : 4 ≤ N) {R0 ρ : ℝ} (h0 : 111 / 2 ≤ R0) (h : R0 ≤ ρ) :
    wn N ^ 2 * (7997 / 10000 / √(wn N * ρ) * (111 / 2 * wn N / (111 / 2 * wn N - 63))) * (8 / 10 / (7997 / 10000)) ≤ KB N / √R0 ∧ 188 ≤ 111 / 2 * wn N ∧ 111 / 2 * wn N ≤ wn N * ρ := by
  have k0 := wn_lo hN
  have kp : 0 < wn N := by linarith
  have Rp : 0 < R0 := by linarith
  have s1 : √(wn N * ρ) = √(wn N) * √ρ := Real.sqrt_mul kp.le _
  have a1 := Real.sqrt_pos.2 kp; have a2 := Real.sqrt_pos.2 Rp
  have a3 : √R0 ≤ √ρ := Real.sqrt_le_sqrt h
  have k63 : 0 < 111 / 2 * wn N - 63 := by linarith
  refine ⟨?_, by linarith, by nlinarith⟩
  unfold KB; rw [s1]
  have e : wn N ^ 2 * (7997 / 10000 / (√(wn N) * √ρ) * (111 / 2 * wn N / (111 / 2 * wn N - 63))) * (8 / 10 / (7997 / 10000)) =
      wn N ^ 2 * (8 / 10 / √(wn N) * (111 / 2 * wn N / (111 / 2 * wn N - 63))) / √ρ := by
    have : 0 < √ρ := by linarith
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_left (by positivity) a2 a3

theorem KB_nonneg {N : ℕ} (hN : 4 ≤ N) : 0 ≤ KB N := by
  have k0 := wn_lo hN
  have k63 : 0 < 111 / 2 * wn N - 63 := by linarith
  have : 0 < wn N := by linarith
  unfold KB; positivity

theorem near_BJ {N m : ℕ} (hN : 4 ≤ N) (hm : m ≤ 60) {R0 a b : ℝ} (h0 : 111 / 2 ≤ R0) (ha : R0 ≤ a) (hab : a < b) : Near (KB N / √R0) (fun r => BJ m (wn N * r)) a b := by
  refine Near.of_deriv2 (f' := fun r => wn N * D1 m (wn N * r)) (f'' := fun r => wn N * (wn N * D2 m (wn N * r))) hab (fun x _ => ?_) (fun x _ => ?_) fun x hx => ?_
  · exact ((hasDerivAt_BJ m _).comp x ((hasDerivAt_id x).const_mul (wn N))).congr_deriv (by simp; ring)
  · exact (((hasDerivAt_D1 m _).comp x ((hasDerivAt_id x).const_mul (wn N))).const_mul (wn N)).congr_deriv (by simp only [id]; ring)
  · obtain ⟨h1, h2, h3⟩ := KB_amp hN h0 (ha.trans hx.1)
    have h := D2_le h2 h3 hm
    rw [← mul_assoc, ← sq, abs_mul, abs_of_nonneg (sq_nonneg (wn N))]
    refine le_trans ?_ h1
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (wn N))
    refine h'.trans (le_mul_of_one_le_right ((mul_nonneg (sq_nonneg _) (abs_nonneg _)).trans h') (by norm_num))

/-- the third side as a function of the first -/
theorem opp_eq (r z φ : ℝ) : opp r z φ = √((r - z * Real.cos φ) ^ 2 + (z * Real.sin φ) ^ 2) := by
  unfold opp; congr 1; linear_combination (-(z ^ 2)) * Real.sin_sq_add_cos_sq φ
theorem near_opp {N : ℕ} (hN : 4 ≤ N) {R0 z φ a b : ℝ} (h0 : 111 / 2 ≤ R0) (hz : |z| ≤ 4) (ha : ∀ r ∈ Icc a b, R0 ≤ opp r z φ) (hab : a < b) :
    Near (KB N / √R0) (fun r => BJ 0 (wn N * opp r z φ)) a b := by
  set c := z * Real.cos φ with hc
  set s := z * Real.sin φ with hs
  have hs4 : s ^ 2 ≤ 16 := by
    have := sq_le_sq' (abs_le.1 hz).1 (abs_le.1 hz).2
    rw [hs, mul_pow]; nlinarith [Real.sin_sq_le_one φ, sq_nonneg z, sq_nonneg (Real.sin φ)]
  have R0p : 0 < R0 := by linarith
  have hρ : ∀ r ∈ Icc a b, HasDerivAt (fun r => opp r z φ) ((r - c) / opp r z φ) r ∧ opp r z φ ^ 2 = (r - c) ^ 2 + s ^ 2 := fun r hr => by
    have p := R0p.trans_le (ha r hr)
    have sq : opp r z φ ^ 2 = (r - c) ^ 2 + s ^ 2 := by rw [opp_eq]; exact Real.sq_sqrt (by positivity)
    refine ⟨?_, sq⟩
    have h1 : HasDerivAt (fun r => (r - c) ^ 2 + s ^ 2) (2 * (r - c)) r := (((hasDerivAt_id r).sub_const c).pow 2).add_const (s ^ 2) |>.congr_deriv (by simp)
    have h2 := h1.sqrt (by rw [← sq]; positivity)
    have e : (fun r => opp r z φ) = fun r => √((r - c) ^ 2 + s ^ 2) := funext fun r => opp_eq r z φ
    rw [e]; refine h2.congr_deriv ?_
    rw [opp_eq, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  refine Near.of_deriv2 (f' := fun r => wn N * (D1 0 (wn N * opp r z φ) * ((r - c) / opp r z φ)))
    (f'' := fun r => wn N * (D2 0 (wn N * opp r z φ) * (wn N * ((r - c) / opp r z φ)) * ((r - c) / opp r z φ) + D1 0 (wn N * opp r z φ) * (s ^ 2 / opp r z φ ^ 3))) hab (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
  · exact ((hasDerivAt_BJ 0 _).comp x ((hρ x hx).1.const_mul (wn N))).congr_deriv (by ring)
  · have p := R0p.trans_le (ha x hx)
    have d1 := (hasDerivAt_D1 0 (wn N * opp x z φ)).comp x ((hρ x hx).1.const_mul (wn N))
    have d2 : HasDerivAt (fun r => (r - c) / opp r z φ) (s ^ 2 / opp x z φ ^ 3) x := by
      refine (((hasDerivAt_id x).sub_const c).div (hρ x hx).1 p.ne').congr_deriv ?_
      have := (hρ x hx).2
      simp only [id]; field_simp; linear_combination this
    exact (d1.mul d2).const_mul (wn N)
  · obtain ⟨h1, h2, h3⟩ := KB_amp hN h0 (ha x hx)
    have p := R0p.trans_le (ha x hx)
    have k0 := wn_lo hN
    have e2 := D2_le h2 h3 (m := 0) (by norm_num); have e1 := D1_le h2 h3 (m := 0) (by norm_num)
    set ρ := opp x z φ with hρ'
    set A := 7997 / 10000 / √(wn N * ρ) * (111 / 2 * wn N / (111 / 2 * wn N - 63)) with hA
    have A0 : 0 ≤ A := (abs_nonneg _).trans e1
    have t1 : ((x - c) / ρ) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity), (hρ x hx).2]; nlinarith [sq_nonneg s]
    have t2 : s ^ 2 / ρ ^ 3 ≤ 1 / 10000 := by
      have : (111 / 2 : ℝ) ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ (by norm_num) (h0.trans (ha x hx)) 3
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; norm_num at this; linarith
    have e : wn N * (D2 0 (wn N * ρ) * (wn N * ((x - c) / ρ)) * ((x - c) / ρ) + D1 0 (wn N * ρ) * (s ^ 2 / ρ ^ 3)) =
        wn N ^ 2 * (D2 0 (wn N * ρ) * ((x - c) / ρ) ^ 2 + D1 0 (wn N * ρ) * (s ^ 2 / ρ ^ 3 / wn N)) := by field_simp
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg (wn N))]
    refine le_trans ?_ h1
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ((x - c) / ρ)), abs_of_nonneg (by positivity : 0 ≤ s ^ 2 / ρ ^ 3 / wn N)]
    have t3 : s ^ 2 / ρ ^ 3 / wn N ≤ 1 / 10000 := (div_le_self (by positivity) (by linarith)).trans t2
    have u1 : |D2 0 (wn N * ρ)| * ((x - c) / ρ) ^ 2 ≤ A * 1 := mul_le_mul e2 t1 (sq_nonneg _) A0
    have u2 : |D1 0 (wn N * ρ)| * (s ^ 2 / ρ ^ 3 / wn N) ≤ A * (1 / 10000) := mul_le_mul e1 t3 (by positivity) A0
    have : A * 1 + A * (1 / 10000) ≤ A * (8 / 10 / (7997 / 10000)) := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by norm_num) A0
    linarith

/-! ### Series -/
def sum1 (l : List (ℕ × ℝ)) : ℝ := (l.map fun t => |t.2| * KB t.1).sum
def sum2 (l : List (ℕ × ℕ × ℝ)) : ℝ := (l.map fun t => |t.2.2| * KB t.1).sum
theorem lsum_div {α : Type*} (f g : α → ℝ) (R : ℝ) : ∀ l : List α, (l.map fun t => f t * (g t / R)).sum = (l.map fun t => f t * g t).sum / R
  | [] => by simp
  | t :: l => by simp only [List.map_cons, List.sum_cons, add_div, lsum_div f g R l, mul_div_assoc]
theorem ser1_near {c0 : ℝ} {l : List (ℕ × ℝ)} (hl : ∀ t ∈ l, 4 ≤ t.1) {R0 a b : ℝ} (h0 : 111 / 2 ≤ R0) (ha : R0 ≤ a) (hab : a < b) : Near (sum1 l / √R0) (ser1 c0 l) a b := by
  have h := (Near.const c0 hab).add (Near.sum (F := fun t r => t.2 * BJ 0 (wn t.1 * r)) (K := fun t => |t.2| * (KB t.1 / √R0)) hab l fun t ht => (near_BJ (hl t ht) (by norm_num) h0 ha hab).const_mul t.2)
  refine h.mono (le_of_eq ?_)
  rw [zero_add]; exact lsum_div _ _ _ _
theorem ser1_opp_near {c0 : ℝ} {l : List (ℕ × ℝ)} (hl : ∀ t ∈ l, 4 ≤ t.1) {R0 z φ a b : ℝ} (h0 : 111 / 2 ≤ R0) (hz : |z| ≤ 4) (ha : ∀ r ∈ Icc a b, R0 ≤ opp r z φ) (hab : a < b) :
    Near (sum1 l / √R0) (fun r => ser1 c0 l (opp r z φ)) a b := by
  have h := (Near.const c0 hab).add (Near.sum (F := fun t r => t.2 * BJ 0 (wn t.1 * opp r z φ)) (K := fun t => |t.2| * (KB t.1 / √R0)) hab l fun t ht => (near_opp (hl t ht) h0 hz ha hab).const_mul t.2)
  refine h.mono (le_of_eq ?_)
  rw [zero_add]; exact lsum_div _ _ _ _
theorem ser2_near {c0 : ℝ} {l : List (ℕ × ℕ × ℝ)} (hl : ∀ t ∈ l, 4 ≤ t.1 ∧ t.2.1 ≤ 60) (φ : ℝ) {R0 a b : ℝ} (h0 : 111 / 2 ≤ R0) (ha : R0 ≤ a) (hab : a < b) : Near (sum2 l / √R0) (fun r => ser2 c0 l r φ) a b := by
  have h := (Near.const c0 hab).add (Near.sum (F := fun t r => t.2.2 * BJ t.2.1 (wn t.1 * r) * Real.cos (t.2.1 * φ)) (K := fun t => |t.2.2| * (KB t.1 / √R0)) hab l fun t ht => by
    have := ((near_BJ (hl t ht).1 (hl t ht).2 h0 ha hab).const_mul (t.2.2 * Real.cos (t.2.1 * φ)))
    have k : 0 ≤ KB t.1 / √R0 := div_nonneg (KB_nonneg (hl t ht).1) (Real.sqrt_nonneg _)
    refine Near.mono (M := |t.2.2 * Real.cos (t.2.1 * φ)| * (KB t.1 / √R0)) ?_ (mul_le_mul_of_nonneg_right (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) k)
    have e : (fun r => t.2.2 * BJ t.2.1 (wn t.1 * r) * Real.cos (t.2.1 * φ)) = fun r => t.2.2 * Real.cos (t.2.1 * φ) * BJ t.2.1 (wn t.1 * r) := funext fun r => by ring
    rw [e]; exact this)
  refine h.mono (le_of_eq ?_)
  rw [zero_add]; exact lsum_div _ _ _ _

/-! ### Beyond a distance -/
theorem BJ_env {N m : ℕ} (hN : 4 ≤ N) (hm : m ≤ 60) {R r : ℝ} (hR : 1000 ≤ R) (hr : R ≤ r) : |BJ m (wn N * r)| ≤ 8145 / 10000 / √(wn N) / √R := by
  have k0 := wn_lo hN
  have kp : 0 < wn N := by linarith
  have h := BI_amp62 (X := 3627) (x := wn N * r) (by norm_num) (by nlinarith) (m := m) (by omega)
  rw [BJ_eq]; refine h.trans ?_
  have a1 := Real.sqrt_pos.2 kp; have a2 : 0 < √R := Real.sqrt_pos.2 (by linarith)
  rw [Real.sqrt_mul kp.le]
  have a3 : √(wn N) * √R ≤ √(wn N) * √r := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) a1.le
  have b1 : 7997 / 10000 / (√(wn N) * √r) ≤ 7997 / 10000 / (√(wn N) * √R) := div_le_div_of_nonneg_left (by norm_num) (by positivity) a3
  have b2 : (7997 : ℝ) / 10000 / (√(wn N) * √R) * (3627 / (3627 - 63)) = 7997 / 10000 * (3627 / (3627 - 63)) / (√(wn N) * √R) := by ring
  refine (mul_le_mul_of_nonneg_right b1 (by norm_num)).trans ?_
  rw [b2, div_div (8145 / 10000 : ℝ)]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
def env1 (l : List (ℕ × ℝ)) : ℝ := (l.map fun t => |t.2| * (8145 / 10000 / √(wn t.1))).sum
def env2 (l : List (ℕ × ℕ × ℝ)) : ℝ := (l.map fun t => |t.2.2| * (8145 / 10000 / √(wn t.1))).sum
theorem sum_le_env {α : Type*} (f g : α → ℝ) (R : ℝ) : ∀ l : List α, (∀ t ∈ l, f t ≤ g t / √R) → (l.map f).sum ≤ (l.map g).sum / √R
  | [], _ => by simp
  | t :: l, h => by
    simp only [List.map_cons, List.sum_cons, add_div]
    exact add_le_add (h t List.mem_cons_self) (sum_le_env f g R l fun t ht => h t (List.mem_cons_of_mem _ ht))
theorem ser1_env {c0 : ℝ} {l : List (ℕ × ℝ)} (hl : ∀ t ∈ l, 4 ≤ t.1) {R r : ℝ} (hR : 1000 ≤ R) (hr : R ≤ r) : ser1 c0 l r ≤ c0 + env1 l / √R := by
  refine add_le_add le_rfl (sum_le_env _ _ _ l fun t ht => ?_)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (BJ_env (hl t ht) (by norm_num) hR hr) (abs_nonneg _)
theorem ser2_env {c0 : ℝ} {l : List (ℕ × ℕ × ℝ)} (hl : ∀ t ∈ l, 4 ≤ t.1 ∧ t.2.1 ≤ 60) (φ : ℝ) {R r : ℝ} (hR : 1000 ≤ R) (hr : R ≤ r) : ser2 c0 l r φ ≤ c0 + env2 l / √R := by
  refine add_le_add le_rfl (sum_le_env _ _ _ l fun t ht => ?_)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, mul_div_assoc]
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
  exact mul_le_mul_of_nonneg_left (BJ_env (hl t ht).1 (hl t ht).2 hR hr) (abs_nonneg _)
end SigmaFifteen.Bes
