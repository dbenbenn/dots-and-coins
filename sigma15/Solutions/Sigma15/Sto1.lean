import Solutions.Sigma15.StoP
import Solutions.Sigma15.TriK7
import Solutions.Sigma15.TriA
/-! # The pair table T: the function, and that it is what the triangle check needs -/
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Real Tri Tri.K

/-- the data are meaningful -/
structure Tab.OK (Q : Tab) : Prop where
  inc : Inc Q.Y
  sp : ∀ c c', 1 ≤ Q.sp c c'
  mz : ∀ c c' a b t0 t t1, t0 ≤ t → t < t1 → t1 ≤ 1024 → Q.rz c c' a b t ≤ Q.mz c c' a b t0 t1

/-- the value of the table at the places `u`, `v` in the cells `c`, `c'` -/
noncomputable def Tab.val (Q : Tab) (c c' a b t : ℕ) (u v g : ℝ) : ℝ :=
  ((1 - g) * bl (tvv Q.tv t) c c' u v + g * bl (tvv Q.tv (t + 1)) c c' u v + 2 * Q.rz c c' a b t - 2 * Q.oT) / 2 ^ 16
/-- a way to read the table at the distances `p`, `q` and the angle `θ` -/
structure Tab.Rep (Q : Tab) (p q θ : ℝ) (c c' a b t : ℕ) (g : ℝ) : Prop where
  hc : c' ≤ c
  lt : c + 1 < Q.Y.size
  ha : a < Q.sp c c'
  hb : b < Q.sp c c'
  hab : c = c' → b ≤ a
  ht : t < 1024
  hg : g ∈ Set.Icc (0 : ℝ) 1
  hθ : θ = (t + g) * π / 1024
  pa : (a : ℝ) ≤ plc Q.Y c p * Q.sp c c' ∧ plc Q.Y c p * Q.sp c c' ≤ a + 1
  pb : (b : ℝ) ≤ plc Q.Y c' q * Q.sp c c' ∧ plc Q.Y c' q * Q.sp c c' ≤ b + 1
/-- **the function T**: the least value -/
noncomputable def Tab.T (Q : Tab) (p q θ : ℝ) : ℝ :=
  sInf {v | ∃ c c' a b t g, Q.Rep (max p (nd Q.Y 0)) (max q (nd Q.Y 0)) θ c c' a b t g ∧ v = Q.val c c' a b t (plc Q.Y c (max p (nd Q.Y 0))) (plc Q.Y c' (max q (nd Q.Y 0))) g}

theorem place01 {x : ℝ} {a s : ℕ} (hs : a < s) (h : (a : ℝ) ≤ x * s ∧ x * s ≤ a + 1) : x ∈ Set.Icc (0 : ℝ) 1 := by
  have s0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have s1 : (a : ℝ) + 1 ≤ s := by exact_mod_cast hs
  exact ⟨by by_contra k; nlinarith [mul_neg_of_neg_of_pos (not_le.1 k) s0, (Nat.cast_nonneg a : (0 : ℝ) ≤ a)], by by_contra k; nlinarith [mul_lt_mul_of_pos_right (not_le.1 k) s0]⟩
theorem bl_nonneg {v : ℕ → ℕ → ℝ} {c c' : ℕ} {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (h : ∀ k l, 0 ≤ v k l) : 0 ≤ bl v c c' a b := by
  have a0 := ha.1; have a1 := sub_nonneg.2 ha.2; have b0 := hb.1; have b1 := sub_nonneg.2 hb.2
  unfold bl
  have := h c c'; have := h c (c' + 1); have := h (c + 1) c'; have := h (c + 1) (c' + 1)
  positivity
section
variable {Q : Tab}
theorem Tab.val_ge {p q θ : ℝ} {c c' a b t : ℕ} {g : ℝ} (h : Q.Rep p q θ c c' a b t g) : -(2 * (Q.oT : ℝ)) / 2 ^ 16 ≤ Q.val c c' a b t (plc Q.Y c p) (plc Q.Y c' q) g := by
  unfold Tab.val
  have n : ∀ t k l, 0 ≤ tvv Q.tv t k l := fun t k l => by unfold tvv; positivity
  have x := bl_nonneg (c := c) (c' := c') (place01 h.ha h.pa) (place01 h.hb h.pb) (n t)
  have y := bl_nonneg (c := c) (c' := c') (place01 h.ha h.pa) (place01 h.hb h.pb) (n (t + 1))
  have g0 := h.hg.1; have g1 := sub_nonneg.2 h.hg.2
  gcongr
  have := mul_nonneg g1 x; have := mul_nonneg g0 y
  have : (0 : ℝ) ≤ Q.rz c c' a b t := Nat.cast_nonneg _
  linarith
theorem Tab.T_le {p q θ : ℝ} {c c' a b t : ℕ} {g : ℝ} (h : Q.Rep (max p (nd Q.Y 0)) (max q (nd Q.Y 0)) θ c c' a b t g) :
    Q.T p q θ ≤ Q.val c c' a b t (plc Q.Y c (max p (nd Q.Y 0))) (plc Q.Y c' (max q (nd Q.Y 0))) g := by
  refine csInf_le ⟨-(2 * (Q.oT : ℝ)) / 2 ^ 16, ?_⟩ ⟨c, c', a, b, t, g, h, rfl⟩
  rintro v ⟨c, c', a, b, t, g, h, rfl⟩
  exact Tab.val_ge h

/-! ## Reading -/
theorem step_angle {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) : ∃ t : ℕ, t < 1024 ∧ ∃ g ∈ Set.Icc (0 : ℝ) 1, θ = (t + g) * π / 1024 := by
  obtain ⟨t, -, ht, g, hg, e⟩ := step_of (t0 := 0) (t1 := 1024) (by norm_num) (by simpa using h0) (h1.trans (le_of_eq (by unfold st; push_cast; ring)))
  exact ⟨t, ht, g, hg, by rw [e]; unfold st; ring⟩
/-- the first cell that reaches `x` -/
theorem cellY (hQ : Q.OK) {x : ℝ} (h0 : nd Q.Y 0 ≤ x) (h1 : x ≤ nd Q.Y (Q.Y.size - 1)) :
    ∃ c, c + 1 < Q.Y.size ∧ nd Q.Y c ≤ x ∧ x ≤ nd Q.Y (c + 1) ∧ ∀ d, x ≤ nd Q.Y (d + 1) → c ≤ d := by
  classical
  have sz := hQ.inc.1
  have e : ∃ k, x ≤ nd Q.Y (k + 1) := ⟨Q.Y.size - 2, by rwa [show Q.Y.size - 2 + 1 = Q.Y.size - 1 by omega]⟩
  have le := Nat.find_min' e (m := Q.Y.size - 2) (by rwa [show Q.Y.size - 2 + 1 = Q.Y.size - 1 by omega])
  refine ⟨Nat.find e, by omega, ?_, Nat.find_spec e, fun d hd => Nat.find_min' e hd⟩
  rcases k : Nat.find e with _ | i
  · exact h0
  · exact (not_le.1 (Nat.find_min e (m := i) (by omega))).le
theorem nd_lt (hQ : Q.OK) {c : ℕ} (h : c + 1 < Q.Y.size) : nd Q.Y c < nd Q.Y (c + 1) := by
  have := hQ.inc.2 c h; unfold nd; gcongr
theorem plc_mem (hQ : Q.OK) {c : ℕ} (h : c + 1 < Q.Y.size) {x : ℝ} (h0 : nd Q.Y c ≤ x) (h1 : x ≤ nd Q.Y (c + 1)) : plc Q.Y c x ∈ Set.Icc (0 : ℝ) 1 := by
  have := sub_pos.2 (nd_lt hQ h)
  exact ⟨div_nonneg (by linarith) this.le, (div_le_one this).2 (by linarith)⟩
/-- the first part that reaches the place -/
theorem partY {x : ℝ} (h0 : 0 ≤ x) {s : ℕ} (h1 : x ≤ s) (hs : 1 ≤ s) : ∃ a, a < s ∧ (a : ℝ) ≤ x ∧ x ≤ a + 1 ∧ ∀ d : ℕ, x ≤ d + 1 → a ≤ d := by
  have c := Nat.ceil_le.2 h1
  refine ⟨⌈x⌉₊ - 1, by omega, ?_, ?_, fun d hd => ?_⟩
  · rcases Nat.eq_zero_or_pos ⌈x⌉₊ with e | e
    · rw [e]; simpa using h0
    · have := Nat.ceil_lt_add_one h0
      rw [Nat.cast_sub e]; push_cast; linarith
  · have a := Nat.le_ceil x
    have : ((⌈x⌉₊ : ℕ) : ℝ) ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : ⌈x⌉₊ ≤ ⌈x⌉₊ - 1 + 1)
    linarith
  · have : ⌈x⌉₊ ≤ d + 1 := Nat.ceil_le.2 (by push_cast; exact hd)
    omega
theorem rep_exists (hQ : Q.OK) {p q θ : ℝ} (hq : nd Q.Y 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ nd Q.Y (Q.Y.size - 1)) (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    ∃ c c' a b t g, Q.Rep p q θ c c' a b t g := by
  obtain ⟨c, c1, c2, c3, c4⟩ := cellY hQ (hq.trans hqp) hp
  obtain ⟨c', d1, d2, d3, d4⟩ := cellY hQ hq (hqp.trans hp)
  obtain ⟨t, ht, g, hg, e⟩ := step_angle h0 h1
  have s1 := hQ.sp c c'
  have s0 : (0 : ℝ) ≤ Q.sp c c' := Nat.cast_nonneg _
  have mp := plc_mem hQ c1 c2 c3; have mq := plc_mem hQ d1 d2 d3
  obtain ⟨a, a1, a2, a3, a4⟩ := partY (mul_nonneg mp.1 s0) (mul_le_of_le_one_left s0 mp.2) s1
  obtain ⟨b, b1, b2, b3, b4⟩ := partY (mul_nonneg mq.1 s0) (mul_le_of_le_one_left s0 mq.2) s1
  have hc := d4 c (hqp.trans c3)
  refine ⟨c, c', a, b, t, g, hc, c1, a1, b1, fun h => b4 a ?_, ht, hg, e, ⟨a2, a3⟩, ⟨b2, b3⟩⟩
  subst h
  refine le_trans ?_ a3
  refine mul_le_mul_of_nonneg_right ?_ s0
  unfold plc
  have := nd_lt hQ c1
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- **`Facts.pair`** from the bounds for every way to read the table -/
theorem pair_of_cov (hQ : Q.OK) {V : ℝ → ℝ → ℝ → ℝ} {R : ℝ} (hR : R ≤ nd Q.Y (Q.Y.size - 1))
    (H : ∀ p q θ : ℝ, 0 < q → q ≤ p → ∀ c c' a b t g, Q.Rep (max p (nd Q.Y 0)) (max q (nd Q.Y 0)) θ c c' a b t g →
      V p q θ ≤ Q.val c c' a b t (plc Q.Y c (max p (nd Q.Y 0))) (plc Q.Y c' (max q (nd Q.Y 0))) g) :
    ∀ r s θ : ℝ, 0 < s → s ≤ r → r ≤ R → 0 ≤ θ → θ ≤ π → V r s θ ≤ Q.T r s θ := fun r s θ hs hr hR' h0 h1 => by
  have top : nd Q.Y 0 ≤ nd Q.Y (Q.Y.size - 1) := by
    obtain ⟨n, hn⟩ : ∃ n, Q.Y.size - 1 = n := ⟨_, rfl⟩
    rw [hn]
    have hn : n < Q.Y.size := by have := hQ.inc.1; omega
    clear hR
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have : ∀ n, n < Q.Y.size → nd Q.Y 0 ≤ nd Q.Y n := fun n => by
        induction n with
        | zero => intro _; exact le_rfl
        | succ n ih => intro h; exact (ih (by omega)).trans (nd_lt hQ h).le
      exact this _ hn
  obtain ⟨c, c', a, b, t, g, h⟩ := rep_exists hQ (le_max_right s (nd Q.Y 0)) (max_le_max_right (nd Q.Y 0) hr) (max_le (hR'.trans hR) top) h0 h1
  refine le_csInf ⟨_, c, c', a, b, t, g, h, rfl⟩ ?_
  rintro v ⟨c, c', a, b, t, g, h, rfl⟩
  exact H r s θ hs hr c c' a b t g h
end
end SigmaFifteen.Sto
