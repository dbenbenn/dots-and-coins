import Solutions.Sigma15R.OneSemE
/-! # One far partner: semantics of the program, part F (the call `part`) -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen I64

theorem mnw_le {b : Nat} (m : I64 140737488355328) (x : I64 b) : (mnw m x).z ≤ m.z := by
  unfold mnw; split_ifs with h1 h2
  · exact le_refl _
  · rw [le_iff] at h1; show x.z ≤ m.z; omega
  · have := m.h; have e : lo47.z = -140737488355328 := by decide
    rw [e]; unfold I64.z; omega
theorem mnw_le' {b : Nat} (m : I64 140737488355328) (x : I64 b) (hx : -140737488355328 ≤ x.z) : (mnw m x).z ≤ x.z := by
  unfold mnw; split_ifs with h1 h2
  · rwa [le_iff] at h1
  · exact le_refl _
  · exfalso; apply h2
    have := m.h
    rw [le_iff] at h1
    have e1 : lo47.v.toInt = -140737488355328 := by decide
    have e2 : hi47.v.toInt = 140737488355328 := by decide
    constructor
    · rw [Int64.le_iff_toInt_le, e1]; exact hx
    · rw [Int64.le_iff_toInt_le, e2]; unfold I64.z at h1 hx; omega

theorem upd_le (s : St) (L : Q8 Lt) (bit : UInt8) (sure : Bool) (sc : Float) (hL : (Q8.ends (-35184372088832 : ℝ) (-35184372088832)).le L.R) :
    (stQ (s.upd L bit sure sc)).le (stQ s) ∧ (stQ (s.upd L bit sure sc)).le L.R := by
  obtain ⟨a, b, c, d, e, f, g, k⟩ := hL
  unfold Q8.R Q8.map Q8.ends at a b c d e f g k; simp only at a b c d e f g k
  have l : ∀ (m : I64 140737488355328) (x : Lt), (-35184372088832 : ℝ) ≤ x.z → ((mnw m x).z : ℝ) ≤ x.z := fun m x h =>
    by exact_mod_cast mnw_le' m x (by have : (-35184372088832 : ℤ) ≤ x.z := by exact_mod_cast h
                                      omega)
  have l' : ∀ (m : I64 140737488355328) (x : Lt), ((mnw m x).z : ℝ) ≤ m.z := fun m x => by exact_mod_cast mnw_le m x
  unfold stQ St.upd Q8.le Q8.R Q8.map; simp only
  exact ⟨⟨l' _ _, l' _ _, l' _ _, l' _ _, l' _ _, l' _ _, l' _ _, l' _ _⟩, ⟨l _ _ a, l _ _ b, l _ _ c, l _ _ d, l _ _ e, l _ _ f, l _ _ g, l _ _ k⟩⟩

theorem ms_or {m b : UInt8} (h : b ≠ 0) : (m ||| b) &&& b ≠ 0 := fun k => h (by
  have := un_or_zero (u := b) (e := m) (b := b) (by rwa [UInt8.or_comm]); rwa [UInt8.and_self] at this)
theorem ms_or' {m b b' : UInt8} (h : m &&& b' ≠ 0) : (m ||| b) &&& b' ≠ 0 := fun k => h (un_or_zero k)

theorem stab_upd (s : St) (L : Q8 Lt) (bit : UInt8) (sure : Bool) (sc : Float) (hL : (Q8.ends (-35184372088832 : ℝ) (-35184372088832)).le L.R) :
    Stab s (s.upd L bit sure sc) := by
  refine ⟨fun b k => ms_or' k, ⟨if sure then 0 else bit, ?_⟩, fun k => k, (upd_le s L bit sure sc hL).1⟩
  unfold St.upd; cases sure <;> simp
theorem stab_bad (s : St) (bit : UInt8) : Stab s (s.bad bit) :=
  ⟨fun b k => ms_or' k, ⟨bit, rfl⟩, fun k => by simp [St.bad] at k, by unfold St.bad stQ; exact Q8.le_refl _⟩

theorem ends_lo {q : Q8 ℝ} {e0 e1 : ℝ} (h : (Q8.ends e0 e1).le q) (h0 : -35184372088832 ≤ e0) (h1 : -35184372088832 ≤ e1) :
    (Q8.ends (-35184372088832 : ℝ) (-35184372088832)).le q := by
  obtain ⟨a, b, c, d, e, f, g, k⟩ := h
  unfold Q8.ends at a b c d e f g k ⊢; simp only at a b c d e f g k
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem lo_R {L : Q8 Lt} (h : L.all (fun v _ => le lo45 v) () () = true) : (Q8.ends (-35184372088832 : ℝ) (-35184372088832)).le L.R := by
  obtain ⟨a, b, c, d, e, f, g, k⟩ := all_lo h
  unfold Q8.ends Q8.R Q8.map Q8.le; simp only
  exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c, by exact_mod_cast d, by exact_mod_cast e, by exact_mod_cast f, by exact_mod_cast g, by exact_mod_cast k⟩

theorem all_lo_of {N : Nat} {q : Q8 (I64 N)} (h : (Q8.ends (-35184372088832 : ℝ) (-35184372088832)).le q.R) : q.all (fun v _ => le lo45 v) () () = true := by
  obtain ⟨a, b, c, d, e, f, g, k⟩ := h
  unfold Q8.ends Q8.R Q8.map at a b c d e f g k; simp only at a b c d e f g k
  have e0 : lo45.z = -35184372088832 := by decide
  simp only [Q8.all, Bool.and_eq_true, le_iff, e0]
  exact ⟨⟨⟨⟨⟨⟨⟨by exact_mod_cast a, by exact_mod_cast b⟩, by exact_mod_cast c⟩, by exact_mod_cast d⟩, by exact_mod_cast e⟩, by exact_mod_cast f⟩, by exact_mod_cast g⟩, by exact_mod_cast k⟩

/-- the lower bounds of `lowL` are lower bounds of `σ²`, if they are above `- 2^45` -/
theorem lowL_rel {n : Nd} {V1 V2 U1 U2 : I64 5120} {x0 x1 : I64 196608} {y0 y1 : I64 98304} {sm} {px py A sb : Float} {L : Q8 Lt}
    (hsm : ∀ x0' x1' y0' y1', sm = some (x0', x1', y0', y1') → x0'.z = x0.z ∧ x1'.z = x1.z ∧ y0'.z = y0.z ∧ y1'.z = y1.z)
    (h : lowL V1 V2 U1 U2 x0 x1 y0 y1 sm px py A sb = some L) (hL : (Q8.ends (-35184372088832 : ℝ) (-35184372088832)).le L.R) :
    (geoOf n V1 V2 U1 U2 x0 x1 y0 y1).Rel L.R := by
  rcases lowL_cases h with ⟨_, Y1, Y2, W, R, hp, rfl⟩ | ⟨x0', x1', y0', y1', hs, Y1, Y2, W, R, hp, rfl⟩
  · obtain ⟨k1, k2⟩ := prmS_ok hp
    rw [map8_LS Y1 Y2 W R n]
    exact Geo.rel_LS _ k1 k2
  · obtain ⟨k1, k2⟩ := prmT_ok hp
    obtain ⟨e1, e2, e3, e4⟩ := hsm _ _ _ _ hs
    have hall := all_lo_of hL
    exact Geo.rel_mono _ (Geo.rel_LT _ k1 k2) (map8_LT (n := n) e1 e2 e3 e4 hall)

/-- **one partner** -/
theorem part_ok (Ok : ℝ → ℝ → Prop) {n : Nd} (hn : NdOK n) {V1 V2 U1 U2 : I64 5120} {x0 x1 : I64 196608} {y0 y1 : I64 98304} {sm} {bit : UInt8} {s : St} {res : Option St}
    (hx : x0.z ≤ x1.z) (hy : y0.z ≤ y1.z) (hbit : bit ≠ 0)
    (hsm : ∀ x0' x1' y0' y1', sm = some (x0', x1', y0', y1') → x0'.z = x0.z ∧ x1'.z = x1.z ∧ y0'.z = y0.z ∧ y1'.z = y1.z)
    (h : part n V1 V2 U1 U2 x0 x1 y0 y1 sm bit s = res) :
    (res = none → (geoOf n V1 V2 U1 U2 x0 x1 y0 y1).Kill) ∧ (∀ s', res = some s' → PartOK Ok (geoOf n V1 V2 U1 U2 x0 x1 y0 y1) s' bit ∧ Stab s s') := by
  set G := geoOf n V1 V2 U1 U2 x0 x1 y0 y1 with hG
  have e2pos : (-35184372088832 : ℝ) ≤ n.e20.z ∧ (-35184372088832 : ℝ) ≤ n.e21.z := by
    have a := hn.e2 0 le_rfl zero_le_one; have b := hn.e2 1 zero_le_one le_rfl
    unfold lin at a b; simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at a b
    have : (0 : ℝ) ≤ min ((1 + 3 / 36) / (1 + 3 * tAt n 0 ^ 2)) 1 := le_min (by positivity) zero_le_one
    have : (0 : ℝ) ≤ min ((1 + 3 / 36) / (1 + 3 * tAt n 1 ^ 2)) 1 := le_min (by positivity) zero_le_one
    constructor
    · have := le_trans ‹(0 : ℝ) ≤ min ((1 + 3 / 36) / (1 + 3 * tAt n 0 ^ 2)) 1› a
      have : (0 : ℝ) ≤ n.e20.z := by have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 2 ^ 45 by norm_num); simpa using this
      linarith
    · have := le_trans ‹(0 : ℝ) ≤ min ((1 + 3 / 36) / (1 + 3 * tAt n 1 ^ 2)) 1› b
      have : (0 : ℝ) ≤ n.e21.z := by have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 2 ^ 45 by norm_num); simpa using this
      linarith
  rcases part_cases h with ⟨rfl, k⟩ | ⟨rfl, k⟩ | rfl | ⟨px, py, A, sb, L, hL, rfl, k⟩ | ⟨px, py, A, sb, L, sc, hL, k, rfl⟩
  · -- `(v, c) ≤ 0`
    refine ⟨(fun e => by cases e), fun s' e => ?_⟩
    cases e
    refine ⟨Or.inl (G.irr_on (G.neg_irr ?_) Ok), Stab.refl _⟩
    simp only [map8, Q8.all, Bool.and_eq_true, negV, le_iff, aV, z_add, z_mul, z_c] at k
    have e0 : (0 : Int64).toInt = 0 := rfl
    rw [e0] at k
    obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, k⟩ := k
    unfold Geo.aQ Q8.ends Q8.le; simp only [hG, geoOf]
    exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c, by exact_mod_cast d, by exact_mod_cast e, by exact_mod_cast f, by exact_mod_cast g, by exact_mod_cast k⟩
  · -- killed
    refine ⟨fun _ => G.m0_kill hn hx hy ?_, fun s' e => (by cases e)⟩
    simp only [map8, Q8.all, Bool.and_eq_true, m0V, lt_iff, aV, nV, z_add, z_mul, z_c] at k
    have e1 : (67108864 : Int64).toInt = 67108864 := rfl
    have e3 : (3 : Int64).toInt = 3 := rfl
    rw [e1, e3] at k
    obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, k⟩ := k
    intro x hx' y hy'
    simp only [hG, geoOf, List.mem_cons, List.not_mem_nil, or_false] at hx' hy' ⊢
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact ⟨a, e⟩
    · exact ⟨c, g⟩
    · exact ⟨b, f⟩
    · exact ⟨d, k⟩
  · -- nothing known
    refine ⟨(fun e => by cases e), fun s' e => ?_⟩
    cases e
    refine ⟨Or.inr ⟨ms_or hbit, fun k => by simp [St.bad] at k, fun k => ?_⟩, stab_bad s bit⟩
    exact absurd k (by simp only [St.bad]; exact ms_or hbit)
  · -- beyond the line `e₂`
    refine ⟨(fun e => by cases e), fun s' e => ?_⟩
    cases e
    have he := all_ends k
    have rel := lowL_rel (n := n) hsm hL (ends_lo he e2pos.1 e2pos.2)
    exact ⟨Or.inl (G.irr_on (G.irr2_irr (G.rel_e2 hn rel he)) Ok), Stab.refl _⟩
  · -- new lower bounds
    refine ⟨(fun e => by cases e), fun s' e => ?_⟩
    cases e
    have hlo := lo_R k
    have rel := lowL_rel (n := n) hsm hL hlo
    obtain ⟨_, hle⟩ := upd_le s L bit _ sc hlo
    refine ⟨Or.inr ⟨by simp only [St.upd]; exact ms_or hbit, fun _ => G.rel_mono rel hle, fun k => ?_⟩, stab_upd s L bit _ sc hlo⟩
    cases hs : L.all (fun v e => le e v) n.t0 n.t1
    · exfalso; simp only [St.upd, hs] at k; exact ms_or hbit k
    · exact G.rel_sure hn rel (all_ends hs)
end SigmaFifteen.FarR.OneB
