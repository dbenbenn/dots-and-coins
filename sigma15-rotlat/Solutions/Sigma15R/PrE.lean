import Solutions.Sigma15R.PrD
/-! # Pairs: rules for pieces of the direction, in real numbers

`J` is the pair term in one direction, `V` an upper bound of `2 J` where both partners reach; elsewhere `J = 0`. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR
open MeasureTheory SigmaFourteen Finset SigmaFifteen SigmaFifteen.One

/-! ### Rules for a piece `[p, q]` -/
section rules
variable {J V : ℝ → ℝ} {g : ℝ → Prop} {p q c T Vl Vh e : ℝ}

theorem rule_zero (hpq : p ≤ q) (hJ : IntervalIntegrable J volume p q) (h : ∀ u ∈ Set.Icc p q, J u ≤ 0) : ∫ u in p..q, J u ≤ 0 := by
  have := intervalIntegral.integral_mono_on hpq hJ (intervalIntegrable_const (c := (0 : ℝ))) h
  simpa using this
theorem rule_const (hpq : p ≤ q) (hJ : IntervalIntegrable J volume p q) (h : ∀ u ∈ Set.Icc p q, J u ≤ Vh / 2) : ∫ u in p..q, J u ≤ Vh * (q - p) / 2 := by
  have := intervalIntegral.integral_mono_on hpq hJ (intervalIntegrable_const (c := Vh / 2)) h
  rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
theorem rule_smooth (hpq : p ≤ q) (hJ : IntervalIntegrable J volume p q) (hV : Continuous V) (h : ∀ u ∈ Set.Icc p q, J u ≤ V u / 2) : ∫ u in p..q, J u ≤ (∫ u in p..q, V u) / 2 := by
  have := intervalIntegral.integral_mono_on hpq hJ (hV.div_const 2).continuousOn.intervalIntegrable h
  rwa [intervalIntegral.integral_div] at this

/-- moving end: the integral from `T` to `c` -/
theorem int_move (hV : Continuous V) (hc : c ∈ Set.Icc p q) (hT : T ∈ Set.Icc p q) (hl : ∀ u ∈ Set.Icc p q, Vl ≤ V u) (hh : ∀ u ∈ Set.Icc p q, V u ≤ Vh) (he : |T - c| ≤ e) :
    ∫ u in T..c, V u ≤ (Vl + Vh) / 2 * (c - T) + (Vh - Vl) / 2 * e := by
  have hlh : Vl ≤ Vh := (hl c hc).trans (hh c hc)
  have he' := abs_le.1 he
  have iV : ∀ a b, IntervalIntegrable V volume a b := fun a b => hV.intervalIntegrable a b
  rcases le_total T c with h | h
  · have := intervalIntegral.integral_mono_on h (iV T c) (intervalIntegrable_const (c := Vh)) fun u hu => hh u ⟨hT.1.trans hu.1, hu.2.trans hc.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    nlinarith [mul_nonneg (sub_nonneg.2 hlh) (show 0 ≤ e - (c - T) by linarith)]
  · have := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c := Vl)) (iV c T) fun u hu => hl u ⟨hc.1.trans hu.1, hu.2.trans hT.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [intervalIntegral.integral_symm]
    nlinarith [mul_nonneg (sub_nonneg.2 hlh) (show 0 ≤ e - (T - c) by linarith)]

/-- **one end, good side on the right** (`V` of one sign) -/
theorem rule_right (hJ : IntervalIntegrable J volume p q) (hV : Continuous V) (hc : c ∈ Set.Icc p q) (hT : T ∈ Set.Icc p q)
    (hl : ∀ u ∈ Set.Icc p q, Vl ≤ V u) (hh : ∀ u ∈ Set.Icc p q, V u ≤ Vh) (he : |T - c| ≤ e) (h1 : ∀ u ∈ Set.Icc p q, J u ≤ 0 ∨ J u ≤ V u / 2)
    (h2 : (Vh ≤ 0 ∧ ∀ u ∈ Set.Icc p q, T < u → J u ≤ V u / 2) ∨ (0 ≤ Vl ∧ ∀ u ∈ Set.Icc p q, u < T → J u ≤ 0)) :
    ∫ u in p..q, J u ≤ ((∫ u in c..q, V u) + (Vl + Vh) / 2 * (c - T) + (Vh - Vl) / 2 * e) / 2 := by
  have m := int_move hV hc hT hl hh he
  have iV : ∀ a b, IntervalIntegrable V volume a b := fun a b => hV.intervalIntegrable a b
  have i1 : IntervalIntegrable J volume p T := hJ.mono_set (by rw [Set.uIcc_of_le hT.1, Set.uIcc_of_le (hT.1.trans hT.2)]; exact Set.Icc_subset_Icc_right hT.2)
  have i2 : IntervalIntegrable J volume T q := hJ.mono_set (by rw [Set.uIcc_of_le hT.2, Set.uIcc_of_le (hT.1.trans hT.2)]; exact Set.Icc_subset_Icc_left hT.1)
  have neg : ∀ {a b : ℝ}, a ≤ b → IntervalIntegrable J volume a b → (∀ u ∈ Set.Ioo a b, J u ≤ 0) → ∫ u in a..b, J u ≤ 0 := fun {a b} hab hi h => by
    have := intervalIntegral.integral_mono_on_of_le_Ioo hab hi (intervalIntegrable_const (c := (0 : ℝ))) h
    simpa using this
  have a1 : ∫ u in p..T, J u ≤ 0 := neg hT.1 i1 fun u hu => by
    have hu' : u ∈ Set.Icc p q := ⟨hu.1.le, hu.2.le.trans hT.2⟩
    rcases h2 with ⟨a, -⟩ | ⟨-, b⟩
    · rcases h1 u hu' with h | h
      · exact h
      · linarith [hh u hu']
    · exact b u hu' hu.2
  have a2 : ∫ u in T..q, J u ≤ (∫ u in T..q, V u) / 2 := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo hT.2 i2 (hV.div_const 2).continuousOn.intervalIntegrable fun u hu => by
      have hu' : u ∈ Set.Icc p q := ⟨hT.1.trans hu.1.le, hu.2.le⟩
      rcases h2 with ⟨-, b⟩ | ⟨a, -⟩
      · exact b u hu' hu.1
      · rcases h1 u hu' with h | h
        · linarith [hl u hu']
        · exact h
    rwa [intervalIntegral.integral_div] at this
  have s1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have s2 := intervalIntegral.integral_add_adjacent_intervals (iV T c) (iV c q)
  linarith

/-- **one end, good side on the left** -/
theorem rule_left (hJ : IntervalIntegrable J volume p q) (hV : Continuous V) (hc : c ∈ Set.Icc p q) (hT : T ∈ Set.Icc p q)
    (hl : ∀ u ∈ Set.Icc p q, Vl ≤ V u) (hh : ∀ u ∈ Set.Icc p q, V u ≤ Vh) (he : |T - c| ≤ e) (h1 : ∀ u ∈ Set.Icc p q, J u ≤ 0 ∨ J u ≤ V u / 2)
    (h2 : (Vh ≤ 0 ∧ ∀ u ∈ Set.Icc p q, u < T → J u ≤ V u / 2) ∨ (0 ≤ Vl ∧ ∀ u ∈ Set.Icc p q, T < u → J u ≤ 0)) :
    ∫ u in p..q, J u ≤ ((∫ u in p..c, V u) + (Vl + Vh) / 2 * (T - c) + (Vh - Vl) / 2 * e) / 2 := by
  have r := rule_right (J := fun u => J (-u)) (V := fun u => V (-u)) (p := -q) (q := -p) (c := -c) (T := -T) (Vl := Vl) (Vh := Vh) (e := e)
    (by have := (IntervalIntegrable.comp_mul_left (c := -1) hJ); simpa [div_neg, neg_one_mul] using this.symm) (hV.comp continuous_neg) ⟨neg_le_neg hc.2, neg_le_neg hc.1⟩ ⟨neg_le_neg hT.2, neg_le_neg hT.1⟩
    (fun u hu => hl _ ⟨le_neg.2 hu.2, neg_le.2 hu.1⟩) (fun u hu => hh _ ⟨le_neg.2 hu.2, neg_le.2 hu.1⟩) (by rw [show -T - -c = -(T - c) by ring, abs_neg]; exact he)
    (fun u hu => h1 _ ⟨le_neg.2 hu.2, neg_le.2 hu.1⟩) (h2.imp (fun h => ⟨h.1, fun u hu a => h.2 _ ⟨le_neg.2 hu.2, neg_le.2 hu.1⟩ (by linarith)⟩) fun h => ⟨h.1, fun u hu a => h.2 _ ⟨le_neg.2 hu.2, neg_le.2 hu.1⟩ (by linarith)⟩)
  rw [intervalIntegral.integral_comp_neg (fun u => J u), intervalIntegral.integral_comp_neg (fun u => V u)] at r
  simp only [neg_neg] at r
  linarith

/-- **a short good gap with two moving ends**, `V ≤ Vh ≤ 0` -/
theorem rule_gap {Ta Tb : ℝ} (hJ : IntervalIntegrable J volume p q) (ha : p ≤ Ta) (hb : Tb ≤ q) (hpq : p ≤ q) (hVh : Vh ≤ 0) (h1 : ∀ u ∈ Set.Icc p q, J u ≤ 0)
    (h2 : ∀ u ∈ Set.Icc p q, Ta < u → u < Tb → J u ≤ Vh / 2) : ∫ u in p..q, J u ≤ Vh * (Tb - Ta) / 2 := by
  rcases le_total Ta Tb with h | h
  · have sub : ∀ {a b : ℝ}, p ≤ a → a ≤ b → b ≤ q → IntervalIntegrable J volume a b := fun {a b} x y z => hJ.mono_set (by rw [Set.uIcc_of_le y, Set.uIcc_of_le hpq]; exact Set.Icc_subset_Icc x z)
    have i1 := sub le_rfl ha (h.trans hb); have i2 := sub ha h hb; have i3 := sub (ha.trans h) hb le_rfl
    have a1 := rule_zero ha i1 fun u hu => h1 u ⟨hu.1, hu.2.trans (h.trans hb)⟩
    have a3 := rule_zero hb i3 fun u hu => h1 u ⟨(ha.trans h).trans hu.1, hu.2⟩
    have a2 := intervalIntegral.integral_mono_on_of_le_Ioo h i2 (intervalIntegrable_const (c := Vh / 2)) fun u hu => h2 u ⟨ha.trans hu.1.le, hu.2.le.trans hb⟩ hu.1 hu.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at a2
    have s1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
    have s2 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
    linarith
  · have := rule_zero hpq hJ h1
    nlinarith
end rules

/-! ### The discs -/
def rho (u : ℝ) : ℝ := √(ww u)
theorem rho_sq (u : ℝ) : rho u ^ 2 = ww u := Real.sq_sqrt (ww_pos u).le
theorem rho_pos (u : ℝ) : 0 < rho u := Real.sqrt_pos.2 (ww_pos u)
theorem one_le_rho (u : ℝ) : 1 ≤ rho u := by unfold rho; rw [Real.one_le_sqrt]; unfold ww; linarith [sq_nonneg u]
/-- positive: the disc does not cut the direction -/
def FF (N a b u : ℝ) : ℝ := rho u * N - (a + u * b)

/-- the tangent of `rho` -/
theorem rho_tangent (u v : ℝ) : (1 + v * u / 3) / rho v ≤ rho u := by
  rw [div_le_iff₀ (rho_pos v)]
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (rho_pos u).le (rho_pos v).le) |>.2
  rw [mul_pow, rho_sq, rho_sq]; unfold ww; nlinarith [sq_nonneg (u - v)]

theorem rho_convex : ConvexOn ℝ Set.univ rho := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  set m := s * x + t * y
  have e : rho m = (1 + m * m / 3) / rho m := by rw [eq_div_iff (rho_pos m).ne', ← sq, rho_sq]; unfold ww; ring
  have a := mul_le_mul_of_nonneg_left (rho_tangent x m) hs
  have b := mul_le_mul_of_nonneg_left (rho_tangent y m) ht
  have h2 : 1 + m * m / 3 = s * (1 + m * x / 3) + t * (1 + m * y / 3) := by simp only [m]; linear_combination (-1 : ℝ) * hst
  calc rho m = (1 + m * m / 3) / rho m := e
    _ = s * ((1 + m * x / 3) / rho m) + t * ((1 + m * y / 3) / rho m) := by rw [h2]; ring
    _ ≤ _ := add_le_add a b

theorem FF_convex {N a b : ℝ} (hN : 0 ≤ N) : ConvexOn ℝ Set.univ (FF N a b) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have h := mul_le_mul_of_nonneg_right (rho_convex.2 (Set.mem_univ x) (Set.mem_univ y) hs ht hst) hN
  simp only [smul_eq_mul] at h ⊢; unfold FF
  have : a = s * a + t * a := by rw [← add_mul, hst, one_mul]
  nlinarith

theorem FF_max {N a b u v w : ℝ} (hN : 0 ≤ N) (h1 : u ≤ v) (h2 : v ≤ w) : FF N a b v ≤ max (FF N a b u) (FF N a b w) :=
  (FF_convex hN).le_max_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _) ⟨h1, h2⟩

/-- the slope is measured by a tangent: `F` at `T` nonnegative and a tangent there that does not fall -/
theorem FF_right {N a b T u : ℝ} (hN : 0 ≤ N) (h0 : 0 ≤ FF N a b T) (h1 : 0 ≤ N * (T / 3) / rho T - b) (hu : T ≤ u) : 0 ≤ FF N a b u := by
  have t := mul_le_mul_of_nonneg_right (rho_tangent u T) hN
  have e : FF N a b T = (1 + T * T / 3) / rho T * N - (a + T * b) := by
    unfold FF; congr 2; rw [eq_div_iff (rho_pos T).ne', ← sq, rho_sq]; unfold ww; ring
  have : (1 + T * u / 3) / rho T * N - (a + u * b) = FF N a b T + (u - T) * (N * (T / 3) / rho T - b) := by rw [e]; ring
  have := mul_nonneg (sub_nonneg.2 hu) h1
  unfold FF at *; linarith
theorem FF_left {N a b T u : ℝ} (hN : 0 ≤ N) (h0 : 0 ≤ FF N a b T) (h1 : N * (T / 3) / rho T - b ≤ 0) (hu : u ≤ T) : 0 ≤ FF N a b u := by
  have t := mul_le_mul_of_nonneg_right (rho_tangent u T) hN
  have e : FF N a b T = (1 + T * T / 3) / rho T * N - (a + T * b) := by
    unfold FF; congr 2; rw [eq_div_iff (rho_pos T).ne', ← sq, rho_sq]; unfold ww; ring
  have : (1 + T * u / 3) / rho T * N - (a + u * b) = FF N a b T + (T - u) * (-(N * (T / 3) / rho T - b)) := by rw [e]; ring
  have := mul_nonneg (sub_nonneg.2 hu) (neg_nonneg.2 h1)
  unfold FF at *; linarith

/-- the seven discs of a partner in a chart -/
structure Pd (x : PQ) (N a b : ℕ → ℝ) : Prop where
  n0 : ∀ j < 13, 0 ≤ N j
  near : ∀ j < 13, ∀ u s : ℝ, 0 < s → fN x (s, s * (u / 3)) = 1 → s * (a j + u * b j) < N j
  bad : ∀ j < 13, ∀ u : ℝ, FF (N j) (a j) (b j) u < 0 → ∀ s : ℝ, 0 < s → fM x (s, s * (u / 3)) = 0
  good : ∀ u : ℝ, (∀ j < 13, 0 ≤ FF (N j) (a j) (b j) u) → ∀ s : ℝ, 0 < s → fM x (s, s * (u / 3)) = 1

/-- the square of the length at which a disc is reached -/
def SQ (N a b u : ℝ) : ℝ := (N / (a + u * b)) ^ 2
theorem Pd.sq_le {x : PQ} {N a b : ℕ → ℝ} (h : Pd x N a b) {j : ℕ} (hj : j < 13) {u : ℝ} (hp : 0 < a j + u * b j) (s : ℝ) (hs : 0 < s) (hf : fN x (s, s * (u / 3)) = 1) :
    s ^ 2 ≤ SQ (N j) (a j) (b j) u :=
  pow_le_pow_left₀ hs.le ((le_div_iff₀ hp).2 (h.near j hj u s hs hf).le) 2

theorem between {a b u0 u1 u : ℝ} (hu : u ∈ Set.Icc u0 u1) (h0 : 0 < a + u0 * b) (h1 : 0 < a + u1 * b) : 0 < a + u * b := by
  rcases le_total 0 b with h | h
  · nlinarith [mul_le_mul_of_nonneg_right hu.1 h]
  · nlinarith [mul_le_mul_of_nonpos_right hu.2 h]

/-- linear interpolation on `[u0, u1]` -/
def chd (u0 u1 P0 P1 u : ℝ) : ℝ := P0 + (P1 - P0) * ((u - u0) / (u1 - u0))
theorem SQ_chord {N a b u0 u1 u P0 P1 : ℝ} (h01 : u0 < u1) (hu : u ∈ Set.Icc u0 u1) (h0 : 0 < a + u0 * b) (h1 : 0 < a + u1 * b)
    (p0 : SQ N a b u0 ≤ P0) (p1 : SQ N a b u1 ≤ P1) : SQ N a b u ≤ chd u0 u1 P0 P1 u := by
  set t := (u - u0) / (u1 - u0) with ht
  have hd : 0 < u1 - u0 := sub_pos.2 h01
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hu.1) hd.le
  have t1 : t ≤ 1 := (div_le_one hd).2 (by linarith [hu.2])
  have e : a + u * b = (1 - t) * (a + u0 * b) + t * (a + u1 * b) := by
    have : t * (u1 - u0) = u - u0 := div_mul_cancel₀ _ hd.ne'
    linear_combination (-b) * this
  have c := (convexOn_zpow (𝕜 := ℝ) (-2)).2 (Set.mem_Ioi.2 h0) (Set.mem_Ioi.2 h1) (sub_nonneg.2 t1) t0 (by ring)
  simp only [smul_eq_mul, ← e] at c
  have f : ∀ x : ℝ, SQ N a b x = N ^ 2 * (a + x * b) ^ (-2 : ℤ) := fun x => by unfold SQ; rw [div_pow, zpow_neg, div_eq_mul_inv]; rfl
  have c2 := mul_le_mul_of_nonneg_left c (sq_nonneg N)
  rw [← f u] at c2
  calc SQ N a b u ≤ (1 - t) * SQ N a b u0 + t * SQ N a b u1 := by rw [f u0, f u1]; linarith
    _ ≤ (1 - t) * P0 + t * P1 := add_le_add (mul_le_mul_of_nonneg_left p0 (sub_nonneg.2 t1)) (mul_le_mul_of_nonneg_left p1 t0)
    _ = _ := by unfold chd; ring
theorem SQ_lower {N a b u0 u1 u P : ℝ} (hN : 0 ≤ N) (hu : u ∈ Set.Icc u0 u1) (h0 : 0 < a + u0 * b) (h1 : 0 < a + u1 * b)
    (p0 : P ≤ SQ N a b u0) (p1 : P ≤ SQ N a b u1) : P ≤ SQ N a b u := by
  have hp := between hu h0 h1
  have m : ∀ {v : ℝ}, 0 < a + v * b → a + u * b ≤ a + v * b → SQ N a b v ≤ SQ N a b u := fun {v} hv h =>
    pow_le_pow_left₀ (div_nonneg hN hv.le) (div_le_div_of_nonneg_left hN hp h) 2
  rcases le_total 0 b with h | h
  · exact p1.trans (m h1 (by linarith [mul_le_mul_of_nonneg_right hu.2 h]))
  · exact p0.trans (m h0 (by linarith [mul_le_mul_of_nonpos_right hu.1 h]))
theorem chd_le {u0 u1 P0 P1 u M : ℝ} (h01 : u0 < u1) (hu : u ∈ Set.Icc u0 u1) (h0 : P0 ≤ M) (h1 : P1 ≤ M) : chd u0 u1 P0 P1 u ≤ M := by
  have hd : 0 < u1 - u0 := sub_pos.2 h01
  have t0 : 0 ≤ (u - u0) / (u1 - u0) := div_nonneg (sub_nonneg.2 hu.1) hd.le
  have t1 : (u - u0) / (u1 - u0) ≤ 1 := (div_le_one hd).2 (by linarith [hu.2])
  unfold chd; nlinarith
theorem le_chd {u0 u1 P0 P1 u M : ℝ} (h01 : u0 < u1) (hu : u ∈ Set.Icc u0 u1) (h0 : M ≤ P0) (h1 : M ≤ P1) : M ≤ chd u0 u1 P0 P1 u := by
  have := chd_le h01 hu (neg_le_neg h0) (neg_le_neg h1); unfold chd at *; linarith
theorem int_chd {u0 u1 : ℝ} (h01 : u0 < u1) (P0 P1 a b : ℝ) : ∫ u in a..b, chd u0 u1 P0 P1 u = (b - a) * (chd u0 u1 P0 P1 a + chd u0 u1 P0 P1 b) / 2 := by
  have e : ∀ u, chd u0 u1 P0 P1 u = (P0 - (P1 - P0) * u0 / (u1 - u0)) + (P1 - P0) / (u1 - u0) * u := fun u => by unfold chd; ring
  simp only [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

/-! ### The weights -/
/-- the clipped sum -/
def Phi (w : ℕ → ℝ) (G : ℝ) : ℝ := ∑ l ∈ range 3, w l * max 0 (min (b15 (l + 1)) G - b15 l)
theorem sum_ell (w : ℕ → ℝ) (u S : ℝ) : ∑ l ∈ range 3, w l * ell l u S = Phi w (min S 1 * ww u) / ww u := by
  have hw := ww_pos u
  unfold Phi; rw [sum_div]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_div_assoc]; congr 1
  unfold ell
  rw [eq_div_iff hw.ne', max_mul_of_nonneg _ _ hw.le, zero_mul, sub_mul, div_mul_cancel₀ _ hw.ne', min_mul_of_nonneg _ _ hw.le, min_mul_of_nonneg _ _ hw.le, div_mul_cancel₀ _ hw.ne', one_mul, min_assoc, min_mul_of_nonneg _ _ hw.le, one_mul, min_comm (ww u)]

/-- a straight line above the clipped sum on `[lo, hi]` gives a bound that is linear in `S` -/
theorem ell_line {w : ℕ → ℝ} {u S lo hi s k : ℝ} (hs : 0 ≤ s) (h1 : lo ≤ min S 1 * ww u) (h2 : min S 1 * ww u ≤ hi) (h : ∀ G, lo ≤ G → G ≤ hi → Phi w G ≤ s * G + k) :
    ∑ l ∈ range 3, w l * ell l u S ≤ s * S + k * (1 / ww u) := by
  have hw := ww_pos u
  rw [sum_ell, div_le_iff₀ hw]
  refine (h _ h1 h2).trans ?_
  have : (s * S + k * (1 / ww u)) * ww u = s * (S * ww u) + k := by field_simp
  rw [this]
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left S 1) hw.le) hs
  linarith
theorem ell_full {w : ℕ → ℝ} (hw : ∀ l < 3, 0 ≤ w l) (u S : ℝ) : ∑ l ∈ range 3, w l * ell l u S ≤ ∑ l ∈ range 3, w l * ell l u 1 := by
  refine sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (hw l (mem_range.1 hl))
  unfold ell
  exact max_le_max le_rfl (sub_le_sub_right ((min_le_left _ _).trans (le_min le_rfl (min_le_right _ _))) _)
end SigmaFifteen.FarR
