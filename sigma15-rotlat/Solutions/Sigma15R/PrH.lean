import Solutions.Sigma15R.PrE
/-! # Pairs: one rule for all pieces of the direction (real numbers)

`V` of a piece is below a chord `L`; the good directions of the piece lie between `α` and `β`; then `2 ∫ J ≤ (β - α) (L α + L β) / 2`. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR
open MeasureTheory SigmaFourteen Finset SigmaFifteen SigmaFifteen.One

section rules
variable {J : ℝ → ℝ} {p q L0 L1 α β : ℝ}

theorem cont_chd (u0 u1 P0 P1 : ℝ) : Continuous (chd u0 u1 P0 P1) := by unfold chd; fun_prop
theorem chd_left {u0 u1 : ℝ} (P0 P1 : ℝ) : chd u0 u1 P0 P1 u0 = P0 := by unfold chd; simp
theorem chd_right {u0 u1 : ℝ} (h : u0 < u1) (P0 P1 : ℝ) : chd u0 u1 P0 P1 u1 = P1 := by unfold chd; rw [div_self (sub_pos.2 h).ne']; ring
theorem chd_mono {u0 u1 u P0 P1 Q0 Q1 : ℝ} (h01 : u0 < u1) (hu : u ∈ Set.Icc u0 u1) (h0 : P0 ≤ Q0) (h1 : P1 ≤ Q1) : chd u0 u1 P0 P1 u ≤ chd u0 u1 Q0 Q1 u := by
  have hd : 0 < u1 - u0 := sub_pos.2 h01
  have t0 : 0 ≤ (u - u0) / (u1 - u0) := div_nonneg (sub_nonneg.2 hu.1) hd.le
  have t1 : (u - u0) / (u1 - u0) ≤ 1 := (div_le_one hd).2 (by linarith [hu.2])
  unfold chd; nlinarith

/-- the good directions are not used -/
theorem rule_pos (hpq : p < q) (hJ : IntervalIntegrable J volume p q) (h : ∀ u ∈ Set.Icc p q, J u ≤ 0 ∨ J u ≤ chd p q L0 L1 u / 2) :
    2 * ∫ u in p..q, J u ≤ (q - p) * (max L0 0 + max L1 0) / 2 := by
  have k : ∀ u ∈ Set.Icc p q, J u ≤ chd p q (max L0 0) (max L1 0) u / 2 := fun u hu => by
    have a := le_chd hpq hu (le_max_right L0 0) (le_max_right L1 0)
    have b := chd_mono hpq hu (le_max_left L0 0) (le_max_left L1 0)
    rcases h u hu with h | h <;> linarith
  have := rule_smooth hpq.le hJ (cont_chd p q (max L0 0) (max L1 0)) k
  rw [int_chd hpq, chd_left, chd_right hpq] at this
  linarith

/-- **the rule of a piece** -/
theorem rule_trap (hpq : p < q) (hJ : IntervalIntegrable J volume p q) (h : ∀ u ∈ Set.Icc p q, J u ≤ 0 ∨ J u ≤ chd p q L0 L1 u / 2) (ha : p ≤ α) (hb : β ≤ q)
    (hg : ∀ u ∈ Set.Icc p q, α < u → u < β → J u ≤ chd p q L0 L1 u / 2) (hs : (α = p ∧ β = q) ∨ (L0 ≤ 0 ∧ L1 ≤ 0 ∧ chd p q L0 L1 α ≤ 0 ∧ chd p q L0 L1 β ≤ 0)) :
    2 * ∫ u in p..q, J u ≤ (β - α) * (chd p q L0 L1 α + chd p q L0 L1 β) / 2 := by
  have cJ : ∀ {a b : ℝ}, p ≤ a → a ≤ b → b ≤ q → IntervalIntegrable J volume a b := fun {a b} x y z => hJ.mono_set (by rw [Set.uIcc_of_le y, Set.uIcc_of_le hpq.le]; exact Set.Icc_subset_Icc x z)
  have mid : p ≤ α → α ≤ β → β ≤ q → 2 * ∫ u in α..β, J u ≤ (β - α) * (chd p q L0 L1 α + chd p q L0 L1 β) / 2 := fun a b c => by
    have := intervalIntegral.integral_mono_on_of_le_Ioo b (cJ a b c) (((cont_chd p q L0 L1).div_const 2).intervalIntegrable _ _) fun u hu => hg u ⟨a.trans hu.1.le, hu.2.le.trans c⟩ hu.1 hu.2
    rw [intervalIntegral.integral_div, int_chd hpq] at this; linarith
  rcases hs with ⟨rfl, rfl⟩ | ⟨h0, h1, h2, h3⟩
  · exact mid le_rfl hpq.le le_rfl
  · have nJ : ∀ u ∈ Set.Icc p q, J u ≤ 0 := fun u hu => (h u hu).elim id fun k => by linarith [chd_le hpq hu h0 h1]
    rcases le_total α β with hab | hab
    · have i1 := cJ le_rfl ha (hab.trans hb); have i2 := cJ ha hab hb; have i3 := cJ (ha.trans hab) hb le_rfl
      have a1 := rule_zero ha i1 fun u hu => nJ u ⟨hu.1, hu.2.trans (hab.trans hb)⟩
      have a3 := rule_zero hb i3 fun u hu => nJ u ⟨(ha.trans hab).trans hu.1, hu.2⟩
      have a2 := mid ha hab hb
      have s1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
      have s2 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
      linarith
    · have := rule_zero hpq.le hJ nJ
      nlinarith
end rules

/-! ### `V` below a chord -/
/-- `1 / w` is concave, and the chord misses at most `h² / 12` -/
theorem inv_ww_chd {p q u : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) (hu : u ∈ Set.Icc p q) :
    chd p q (1 / ww p) (1 / ww q) u ≤ 1 / ww u ∧ 1 / ww u ≤ chd p q (1 / ww p) (1 / ww q) u + (q - p) ^ 2 / 12 := by
  have wp := ww_pos p; have wq := ww_pos q; have wu := ww_pos u
  have hd : 0 < q - p := sub_pos.2 hpq
  have e : 1 / ww u - chd p q (1 / ww p) (1 / ww q) u = (u - p) * (q - u) * ((1 - (p * u + u * q + q * p) / 3) / (3 * (ww p * ww u * ww q))) := by
    unfold chd; field_simp; unfold ww; ring
  have h1 : 1 ≤ ww p := by unfold ww; nlinarith [sq_nonneg p]
  have h2 : 1 ≤ ww q := by unfold ww; nlinarith [sq_nonneg q]
  have h3 : 1 ≤ ww u := by unfold ww; nlinarith [sq_nonneg u]
  have u0 : 0 ≤ u := hp.trans hu.1
  have u1 : u ≤ 1 := hu.2.trans hq
  have q0 : 0 ≤ q := hp.trans hpq.le
  have n0 : 0 ≤ 1 - (p * u + u * q + q * p) / 3 := by
    nlinarith [mul_le_one₀ (hpq.le.trans hq) u0 u1, mul_le_one₀ u1 q0 hq, mul_le_one₀ hq hp (hpq.le.trans hq)]
  have n1 : 1 - (p * u + u * q + q * p) / 3 ≤ 1 := by nlinarith [mul_nonneg hp u0, mul_nonneg u0 q0, mul_nonneg q0 hp]
  have d1 : 1 ≤ ww p * ww u * ww q := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h3) h2
  have f0 : 0 ≤ (1 - (p * u + u * q + q * p) / 3) / (3 * (ww p * ww u * ww q)) := by positivity
  have f1 : (1 - (p * u + u * q + q * p) / 3) / (3 * (ww p * ww u * ww q)) ≤ 1 / 3 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have g0 : 0 ≤ (u - p) * (q - u) := mul_nonneg (sub_nonneg.2 hu.1) (sub_nonneg.2 hu.2)
  have g1 : (u - p) * (q - u) ≤ (q - p) ^ 2 / 4 := by nlinarith [sq_nonneg (u - p - (q - u))]
  have m := mul_le_mul g1 f1 f0 (by positivity)
  constructor
  · linarith [mul_nonneg g0 f0]
  · linarith

theorem Phi_add (v w : ℕ → ℝ) (G : ℝ) : Phi (fun l => v l + w l) G = Phi v G + Phi w G := by unfold Phi; rw [← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring

/-- bound of the term of one partner on a piece -/
def TB (X : PQ) (w : ℕ → ℝ) (p q : ℝ) (T : ℝ → ℝ) : Prop := ∀ u ∈ Set.Icc p q, ∃ S : ℝ, (∀ s : ℝ, 0 < s → s ≤ 1 → fN X (s, s * (u / 3)) = 1 → s ^ 2 ≤ S) ∧ Phi w (min S 1 * ww u) / ww u ≤ T u

theorem TB_full (X : PQ) (w : ℕ → ℝ) (p q : ℝ) : TB X w p q fun u => Phi w (ww u) / ww u := fun u _ =>
  ⟨1, fun s h0 h1 _ => by nlinarith, by simp⟩

theorem TB_line {X : PQ} {N a b : ℕ → ℝ} (h : Pd X N a b) {j : ℕ} (hj : j < 13) {w : ℕ → ℝ} {p q S0 S1 m lo hi s k : ℝ} (hp : 0 ≤ p) (hpq : p < q) (h0 : 0 < a j + p * b j) (h1 : 0 < a j + q * b j)
    (s0 : SQ (N j) (a j) (b j) p ≤ S0) (s1 : SQ (N j) (a j) (b j) q ≤ S1) (m0 : m ≤ SQ (N j) (a j) (b j) p) (m1 : m ≤ SQ (N j) (a j) (b j) q) (mn : 0 ≤ m)
    (hlo : lo ≤ min m 1 * ww p) (hhi : min (max S0 S1) 1 * ww q ≤ hi) (hs : 0 ≤ s) (hl : ∀ G, lo ≤ G → G ≤ hi → Phi w G ≤ s * G + k) :
    TB X w p q fun u => s * chd p q S0 S1 u + k * (1 / ww u) := fun u hu => by
  have hu' := between hu h0 h1
  have c := SQ_chord hpq hu h0 h1 s0 s1
  have d := SQ_lower (h.n0 j hj) hu h0 h1 m0 m1
  have cm := chd_le hpq hu (le_max_left S0 S1) (le_max_right S0 S1)
  have wp : ww p ≤ ww u := by unfold ww; nlinarith [hu.1]
  have wq : ww u ≤ ww q := by unfold ww; nlinarith [hu.1, hu.2]
  have pp := ww_pos p; have pu := ww_pos u
  refine ⟨SQ (N j) (a j) (b j) u, fun s s0 _ hf => h.sq_le hj hu' s s0 hf, ?_⟩
  have l := hl (min (SQ (N j) (a j) (b j) u) 1 * ww u) (hlo.trans (mul_le_mul (min_le_min_right 1 d) wp pp.le (le_min (sq_nonneg _) zero_le_one)))
    ((mul_le_mul (min_le_min_right 1 (c.trans cm)) wq pu.le (le_min ((sq_nonneg _).trans (c.trans cm)) zero_le_one)).trans hhi)
  rw [div_le_iff₀ pu]
  refine l.trans ?_
  have e : (s * chd p q S0 S1 u + k * (1 / ww u)) * ww u = s * (chd p q S0 S1 u * ww u) + k := by field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((min_le_left _ (1 : ℝ)).trans c) pu.le) hs
  linarith

theorem Vd_eq (v w : ℕ → ℝ) (u Sx Sy : ℝ) : Vd v w u Sx Sy = Phi (fun l => -k0 l) (ww u) / ww u + Phi v (min Sx 1 * ww u) / ww u + Phi w (min Sy 1 * ww u) / ww u := by
  rw [← sum_ell v, ← sum_ell w]
  have : Phi (fun l => -k0 l) (ww u) / ww u = ∑ l ∈ range 3, -k0 l * ell l u 1 := by rw [sum_ell]; simp
  rw [this]; unfold Vd; rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => by ring

/-- **`J` below a function**, for any two bounds of the terms of the partners -/
theorem Jd_or {X Y : PQ} {N a b N' a' b' : ℕ → ℝ} (hX : Pd X N a b) (hY : Pd Y N' a' b') {v w : ℕ → ℝ} (hvw : (v = wA ∧ w = wB) ∨ (v = wB ∧ w = wA)) {p q : ℝ} {T T' : ℝ → ℝ}
    (hT : TB X v p q T) (hT' : TB Y w p q T') {u : ℝ} (hu : u ∈ Set.Icc p q) :
    (Jd X Y u ≤ 0 ∨ Jd X Y u ≤ (Phi (fun l => -k0 l) (ww u) / ww u + T u + T' u) / 2) ∧
    ((∀ j < 13, 0 ≤ FF (N j) (a j) (b j) u) → (∀ j < 13, 0 ≤ FF (N' j) (a' j) (b' j) u) → Jd X Y u ≤ (Phi (fun l => -k0 l) (ww u) / ww u + T u + T' u) / 2) := by
  have g : (∀ j < 13, 0 ≤ FF (N j) (a j) (b j) u) → (∀ j < 13, 0 ≤ FF (N' j) (a' j) (b' j) u) → Jd X Y u ≤ (Phi (fun l => -k0 l) (ww u) / ww u + T u + T' u) / 2 := fun h h' => by
    obtain ⟨S, s1, s2⟩ := hT u hu; obtain ⟨S', s1', s2'⟩ := hT' u hu
    have k := Jd_good (hX.good u h) (hY.good u h') s1 s1'
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine k.1.trans ?_; rw [Vd_eq]; linarith
    · refine k.2.trans ?_; rw [Vd_eq]; linarith
  refine ⟨?_, g⟩
  by_cases h : ∀ j < 13, 0 ≤ FF (N j) (a j) (b j) u
  · by_cases h' : ∀ j < 13, 0 ≤ FF (N' j) (a' j) (b' j) u
    · exact Or.inr (g h h')
    · push Not at h'; obtain ⟨j, hj, h'⟩ := h'
      exact Or.inl (Jd_bad fun s hs => Or.inr (hY.bad j hj u h' s hs)).le
  · push Not at h; obtain ⟨j, hj, h⟩ := h
    exact Or.inl (Jd_bad fun s hs => Or.inl (hX.bad j hj u h s hs)).le

/-- the line of the terms that depend on `w` only, and the sum of all as a chord -/
theorem lines_chd {p q u K s L0 L1 : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) (hu : u ∈ Set.Icc p q) {A0 A1 : ℝ}
    (h0 : s + K * (1 / ww p) + max K 0 * ((q - p) ^ 2 / 12) + A0 ≤ L0) (h1 : s + K * (1 / ww q) + max K 0 * ((q - p) ^ 2 / 12) + A1 ≤ L1) :
    s + K * (1 / ww u) + chd p q A0 A1 u ≤ chd p q L0 L1 u := by
  refine le_trans ?_ (chd_mono hpq hu h0 h1)
  obtain ⟨c, d⟩ := inv_ww_chd hp hpq hq hu
  have : K * (1 / ww u) ≤ K * chd p q (1 / ww p) (1 / ww q) u + max K 0 * ((q - p) ^ 2 / 12) := by
    rcases le_total K 0 with h | h
    · rw [max_eq_right h]; linarith [mul_le_mul_of_nonpos_left c h]
    · rw [max_eq_left h]; nlinarith [mul_le_mul_of_nonneg_left d h]
  refine le_trans (add_le_add_left (add_le_add_right this s) _) (le_of_eq ?_)
  unfold chd; ring

/-! ### Lines below `ρ N - a - u b` -/
theorem line_rho {K1 K2 u : ℝ} (h : K1 ^ 2 + 3 * K2 ^ 2 ≤ 1) : K1 + K2 * u ≤ rho u := by
  refine abs_le_of_sq_le_sq' ?_ (rho_pos u).le |>.2
  rw [rho_sq]; unfold ww
  nlinarith [sq_nonneg (K1 * u - 3 * K2), sq_nonneg u]
theorem good_right {N a b K1 K2 T u : ℝ} (hN : 0 ≤ N) (h : K1 ^ 2 + 3 * K2 ^ 2 ≤ 1) (h0 : 0 ≤ K1 * N - a + (K2 * N - b) * T) (h1 : 0 ≤ K2 * N - b) (hu : T ≤ u) : 0 ≤ FF N a b u := by
  have := mul_le_mul_of_nonneg_right (line_rho (u := u) h) hN
  unfold FF; nlinarith [mul_le_mul_of_nonneg_left hu h1]
theorem good_left {N a b K1 K2 T u : ℝ} (hN : 0 ≤ N) (h : K1 ^ 2 + 3 * K2 ^ 2 ≤ 1) (h0 : 0 ≤ K1 * N - a + (K2 * N - b) * T) (h1 : K2 * N - b ≤ 0) (hu : u ≤ T) : 0 ≤ FF N a b u := by
  have := mul_le_mul_of_nonneg_right (line_rho (u := u) h) hN
  unfold FF; nlinarith [mul_le_mul_of_nonpos_left hu h1]
/-- a disc that never cuts -/
theorem good_all {N a b K1 K2 u : ℝ} (hN : 0 ≤ N) (h : K1 ^ 2 + 3 * K2 ^ 2 ≤ 1) (h0 : 0 ≤ K1 * N - a) (h1 : 0 ≤ K1 * N - a + (K2 * N - b)) (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ FF N a b u := by
  have := mul_le_mul_of_nonneg_right (line_rho (u := u) h) hN
  unfold FF; nlinarith [mul_nonneg (sub_nonneg.2 hu.2) h0, mul_nonneg hu.1 h1]
end SigmaFifteen.FarR
