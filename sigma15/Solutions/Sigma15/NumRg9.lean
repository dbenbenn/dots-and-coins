import Solutions.Sigma15.NumRg8
import Solutions.Sigma15.NumRg0
/-!
# The integer checker: every lattice point outside the list has no arc
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num.Rg
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs
attribute [local irreducible] TU STEP PM noarc

/-! ### Indices -/
theorem ptI_inj {i i' : ℕ} (h : ptI i = ptI i') : i = i' := by
  simp only [ptI, Prod.mk.injEq] at h; omega
theorem adist_sq (a b : ℕ) : ((adist a b : ℕ) : ℤ) ^ 2 = ((a : ℤ) - b) ^ 2 := by
  simp only [adist, add', sub']
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
theorem ptN_eq (i : ℕ) : ((ptN i : ℕ) : ℤ) = (2 * (ptI i).1 + (ptI i).2) ^ 2 + 3 * (ptI i).2 ^ 2 := by
  have e : ptN i = adist (2 * (i % 128) + i / 128) 192 * adist (2 * (i % 128) + i / 128) 192 + 3 * (adist (i / 128) 64 * adist (i / 128) 64) := rfl
  rw [e]; push_cast
  have h1 := adist_sq (2 * (i % 128) + i / 128) 192; have h2 := adist_sq (i / 128) 64
  rw [← pow_two, ← pow_two, h1, h2]; simp only [ptI]; push_cast; ring
theorem nsq_latPt (i j : ℤ) : nsq (latPt i j) = (2 * i + j) ^ 2 + 3 * j ^ 2 := by simp [nsq, latPt]
theorem ptN_nsq (i : ℕ) : ((ptN i : ℕ) : ℝ) = nsq (latPt (ptI i).1 (ptI i).2) := by
  rw [nsq_latPt]; exact_mod_cast ptN_eq i

theorem _root_.SigmaFifteen.Num.Cell.OK.rp_le {C : Cell} (hC : C.OK) : C.rp ≤ 60 * 2 ^ 28 := by
  obtain ⟨rc, rho, h1, h2, h3, h4, rfl⟩ := hC.is; exact h4
theorem small_int {a b : ℤ} (h : (2 * a + b) ^ 2 + 3 * b ^ 2 ≤ 3900) : -36 ≤ a ∧ a ≤ 36 ∧ -36 ≤ b ∧ b ≤ 36 := by
  have h1 : 3 * b ^ 2 ≤ 3900 := by nlinarith [sq_nonneg (2 * a + b)]
  have h2 : 3 * a ^ 2 ≤ 3900 := by nlinarith [sq_nonneg (a + 2 * b)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
/-- the indices of the ring are far from the border of the grid -/
theorem ann_bd {C : Cell} (hC : C.OK) {i : ℕ} (h : annIn C i = true) : 28 ≤ i % 128 ∧ i % 128 ≤ 100 ∧ 28 ≤ i / 128 ∧ i / 128 ≤ 100 := by
  have h1 := hC.rp_le
  simp only [annIn, Nat.ble_eq, shl', mul', add', Q2] at h
  have h2 : ptN i ≤ 3900 := by
    have : (C.rp + 619951129) * (C.rp + 619951129) ≤ (60 * 2 ^ 28 + 619951129) * (60 * 2 ^ 28 + 619951129) := Nat.mul_le_mul (by omega) (by omega)
    norm_num at this h ⊢; omega
  have h3 : ((ptN i : ℕ) : ℤ) ≤ 3900 := by exact_mod_cast h2
  rw [ptN_eq] at h3
  have := small_int h3
  simp only [ptI] at this; omega

/-- the three directions -/
def dir (d : ℕ) : ℤ × ℤ := if d = 0 then (1, 0) else if d = 1 then (0, 1) else (1, -1)
theorem ptI_nb {i d : ℕ} (h : 28 ≤ i % 128 ∧ i % 128 ≤ 100 ∧ 28 ≤ i / 128 ∧ i / 128 ≤ 100) (hd : d < 3) : ptI (nb d i) = ((ptI i).1 + (dir d).1, (ptI i).2 + (dir d).2) := by
  obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  all_goals simp only [nb, dir, ptI, Prod.mk.injEq, if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]; omega

/-! ### The disks that matter -/
theorem lor' (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem rf_bit (X i : ℕ) : Nat.beq (rf X i 1) 0 = !X.testBit i := by
  have hb : rf X i 1 = if X.testBit i then 1 else 0 := by
    rw [rf_eq, pow_one, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (X / 2 ^ i) with h | h <;> simp [h]
  rw [hb]; cases X.testBit i <;> rfl
section
attribute [local irreducible] annLo annIn
theorem annOK_succ (C : Cell) (AN fuel idx : ℕ) :
    annOK C AN (fuel + 1) idx = (cond (Nat.beq (rf AN idx 1) 0) (annLo C idx || !annIn C idx) (annIn C idx) && annOK C AN fuel (idx + 1)) := rfl
theorem ann_spec {C : Cell} {AN : ℕ} : ∀ fuel idx, annOK C AN fuel idx = true → ∀ i, idx ≤ i → i < idx + fuel →
    (AN.testBit i = true → annIn C i = true) ∧ (AN.testBit i = false → annLo C i = true ∨ annIn C i = false)
  | 0, _, _, i, h1, h2 => by omega
  | fuel + 1, idx, h, i, h1, h2 => by
    rw [annOK_succ, Bool.and_eq_true, rf_bit] at h
    obtain ⟨h3, h4⟩ := h
    by_cases hi : i = idx
    · rw [← hi] at h3
      generalize AN.testBit i = x at h3 ⊢
      generalize annLo C i = P at h3 ⊢
      generalize annIn C i = Q at h3 ⊢
      revert h3; cases x <;> cases P <;> cases Q <;> simp
    · exact ann_spec fuel (idx + 1) h4 i (by omega) (by omega)
end

theorem noarcs_succ (b : Box) (C : Cell) (H fuel k Y : ℕ) : noarcs b C H (fuel + 1) k Y =
    ((noarc b C (rf H (14 * k) 14) && (noarcs b C H fuel (k + 1) (Nat.lor Y (Nat.shiftLeft 1 (rf H (14 * k) 14)))).1), (noarcs b C H fuel (k + 1) (Nat.lor Y (Nat.shiftLeft 1 (rf H (14 * k) 14)))).2) := rfl
theorem noarcs_spec {b : Box} {C : Cell} {H : ℕ} : ∀ fuel k Y, (noarcs b C H fuel k Y).1 = true → ∀ i, (noarcs b C H fuel k Y).2.testBit i = true → Y.testBit i = true ∨ (i < 16384 ∧ noarc b C i = true)
  | 0, _, _, _, i, h => Or.inl h
  | fuel + 1, k, Y, h1, i, h2 => by
    rw [noarcs_succ, lor', shl', one_mul] at h1 h2
    rw [Bool.and_eq_true] at h1
    rcases noarcs_spec fuel (k + 1) _ h1.2 i h2 with h | h
    · rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [← h]; exact ⟨rf_lt H (14 * k) 14, h1.1⟩)
    · exact Or.inr h

theorem nsq_tri {a b : PQ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : nsq a ≤ s ^ 2) (hb : nsq b ≤ t ^ 2) : nsq (a + b) ≤ (s + t) ^ 2 := by
  have h1 : (a.1 * b.1 + 3 * a.2 * b.2) ^ 2 ≤ (s * t) ^ 2 := by
    have e : (a.1 * b.1 + 3 * a.2 * b.2) ^ 2 + 3 * (a.1 * b.2 - a.2 * b.1) ^ 2 = nsq a * nsq b := by simp only [nsq]; ring
    have := mul_le_mul ha hb (PartA1.nsq_nonneg b) (sq_nonneg s)
    rw [mul_pow]; nlinarith [sq_nonneg (a.1 * b.2 - a.2 * b.1)]
  have h2 := (abs_le_of_sq_le_sq' h1 (by positivity)).2
  have e : nsq (a + b) = nsq a + nsq b + 2 * (a.1 * b.1 + 3 * a.2 * b.2) := by simp only [nsq, Prod.fst_add, Prod.snd_add]; ring
  rw [e]; nlinarith
theorem latPt_tri {l y u : PQ} {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hu : nsq u = r ^ 2) (hy : nsq y ≤ c ^ 2) (h : nsq (u + l - y) ≤ c ^ 2) :
    √(nsq l) ≤ 2 * c + r ∧ r ≤ 2 * c + √(nsq l) := by
  have h1 : nsq ((u + l - y) + y) ≤ (c + c) ^ 2 := nsq_tri hc hc h hy
  have n : ∀ a : PQ, nsq (-a) = nsq a := fun a => by simp [nsq]
  constructor
  · have h2 := nsq_tri (by linarith) hr h1 ((n u).trans hu).le
    rw [show u + l - y + y + -u = l by abel] at h2
    exact Real.sqrt_le_iff.2 ⟨by linarith, by rw [← two_mul] at h2; exact h2⟩
  · have h2 := nsq_tri (by linarith) (Real.sqrt_nonneg (nsq l)) h1 (((n l).le).trans (Real.sq_sqrt (PartA1.nsq_nonneg l)).ge)
    rw [show u + l - y + y + -l = u by abel, hu, ← two_mul] at h2
    exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

/-- **Cover**: a disk that meets the circle is in the list. -/
theorem cover {b : Box} {C : Cell} {S : Set (PQ × ℝ × ℝ)} {AN X Q : ℕ} (hb : b.OKS S) (hC : C.OK) (hA : annOK C AN 16384 0 = true) (hX : AN = X ||| Q)
    (hQ : ∀ i, Q.testBit i = true → i < 16384 ∧ noarc b C i = true) {y : PQ} (hy : y ∈ Yof S) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} {l : ℤ × ℤ}
    (h : nsq (circ (C.rr p) α + latPt l.1 l.2 - y) ≤ nsq y) : ∃ i, X.testBit i = true ∧ ptI i = l := by
  obtain ⟨u, v, hS⟩ := hy
  obtain ⟨-, -, y1, y2, y3⟩ := hb.pts y u v hS
  obtain ⟨r0, r1, r2⟩ := hC.rrr_mem hp
  have hrp := hC.rp_le
  have c1 : nsq y ≤ (115473 / 100000 : ℝ) ^ 2 := by norm_num; linarith
  obtain ⟨t1, t2⟩ := latPt_tri (l := latPt l.1 l.2) r2.le (by norm_num) (SectorAux.nsq_circ _ α) c1 (h.trans c1)
  obtain ⟨L, hL⟩ : ∃ L, L = √(nsq (latPt l.1 l.2)) := ⟨_, rfl⟩
  rw [← hL] at t1 t2
  have L0 : 0 ≤ L := by rw [hL]; exact Real.sqrt_nonneg _
  have L2 : L ^ 2 = nsq (latPt l.1 l.2) := by rw [hL]; exact Real.sq_sqrt (PartA1.nsq_nonneg _)
  have r60 := hC.rr01.2
  have hl : (2 * l.1 + l.2) ^ 2 + 3 * l.2 ^ 2 ≤ 3900 := by
    have : nsq (latPt l.1 l.2) ≤ 3900 := by rw [← L2]; nlinarith
    rw [nsq_latPt] at this; exact_mod_cast this
  obtain ⟨b1, b2, b3, b4⟩ := small_int hl
  obtain ⟨i, hi⟩ : ∃ i, i = 128 * (l.2 + 64).toNat + (l.1 + 64).toNat := ⟨_, rfl⟩
  have hil : ptI i = l := by
    refine Prod.ext ?_ ?_ <;> simp only [ptI] <;> omega
  have hi' : i < 16384 := by omega
  have hN : ((ptN i : ℕ) : ℝ) = L ^ 2 := by rw [ptN_nsq, hil, L2]
  have A := ann_spec 16384 0 hA i (Nat.zero_le _) (by omega)
  have e0 : (C.rl : ℝ) = 2 ^ 28 * C.r0 := by unfold Cell.r0; field_simp
  have e1 : (C.rp : ℝ) = 2 ^ 28 * C.r1 := by unfold Cell.r1; field_simp
  cases hx : AN.testBit i
  · exfalso
    rcases A.2 hx with h1 | h1
    · simp only [annLo, Bool.and_eq_true, blt_iff, shl', mul', sub'] at h1
      obtain ⟨h1, h2⟩ := h1
      have h2 : ((ptN i : ℕ) : ℝ) * 2 ^ 56 < ((C.rl - Q2 : ℕ) : ℝ) * ((C.rl - Q2 : ℕ) : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_sub h1.le, hN, e0] at h2
      have h1 : (Q2 : ℝ) < C.rl := by exact_mod_cast h1
      rw [e0] at h1
      have q : (Q2 : ℝ) = 619951129 := by norm_num [Q2]
      rw [q] at h1 h2
      have h3 : 2 ^ 28 * L < 2 ^ 28 * C.r0 - 619951129 := by
        by_contra hc; push Not at hc
        have := mul_self_le_mul_self (by linarith) hc
        rw [show (2 : ℝ) ^ 28 * L * (2 ^ 28 * L) = L ^ 2 * 2 ^ 56 by ring] at this
        exact absurd h2 (not_lt.2 this)
      norm_num at h3; linarith
    · have h1 : ¬ annIn C i = true := by rw [h1]; simp
      simp only [annIn, Nat.ble_eq, shl', mul', add'] at h1
      have h2 : ((C.rp + Q2 : ℕ) : ℝ) * ((C.rp + Q2 : ℕ) : ℝ) < ((ptN i : ℕ) : ℝ) * 2 ^ 56 := by exact_mod_cast not_le.1 h1
      have q : (Q2 : ℝ) = 619951129 := by norm_num [Q2]
      push_cast at h2
      rw [hN, e1, q] at h2
      have h3 : 2 ^ 28 * L ≤ 2 ^ 28 * C.r1 + 619951129 := by norm_num; linarith
      have := mul_self_le_mul_self (by positivity) h3
      nlinarith
  · have ha := A.1 hx
    rw [hX, Nat.testBit_or, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact ⟨i, hx, hil⟩
    · exfalso
      have := noarc_sound' hb hC hi' ha (hQ i hx).2 hS hp α
      unfold GG ptL at this; rw [hil] at this; linarith

/-! ### Neighbors -/
theorem dir_ne (d : ℕ) : dir d ≠ (0, 0) := by unfold dir; split_ifs <;> simp
theorem dir_inj {d d' : ℕ} (hd : d < 3) (hd' : d' < 3) (h : dir d = dir d') : d = d' := by
  obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  all_goals obtain rfl | rfl | rfl : d' = 0 ∨ d' = 1 ∨ d' = 2 := by omega
  all_goals simp [dir] at h ⊢
theorem dir_neg (d d' : ℕ) : ¬ ((dir d).1 + (dir d').1 = 0 ∧ (dir d).2 + (dir d').2 = 0) := by unfold dir; split_ifs <;> simp
/-- neighbors differ by one of the directions -/
theorem dir_of_near {a b : ℤ × ℤ} (hab : a ≠ b) (h : nsq (latPt a.1 a.2 - latPt b.1 b.2) < 16 / 3) :
    ∃ d < 3, b = (a.1 + (dir d).1, a.2 + (dir d).2) ∨ a = (b.1 + (dir d).1, b.2 + (dir d).2) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  obtain ⟨u, hu⟩ : ∃ u, u = b1 - a1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = b2 - a2 := ⟨_, rfl⟩
  have h1 : (2 * u + v) ^ 2 + 3 * v ^ 2 ≤ 5 := by
    have e : nsq (latPt a1 a2 - latPt b1 b2) = (((2 * u + v) ^ 2 + 3 * v ^ 2 : ℤ) : ℝ) := by
      rw [hu, hv]; simp only [nsq, latPt, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
    dsimp only at h
    rw [e] at h
    have : (((2 * u + v) ^ 2 + 3 * v ^ 2 : ℤ) : ℝ) < ((6 : ℤ) : ℝ) := by push_cast at h ⊢; linarith
    have := Int.cast_lt.1 this; omega
  have v1 : -1 ≤ v ∧ v ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * u + v)]
  have u1 : -1 ≤ u ∧ u ≤ 1 := by constructor <;> nlinarith [sq_nonneg (u + 2 * v)]
  have h0 : ¬ (u = 0 ∧ v = 0) := fun ⟨h1, h2⟩ => hab (by rw [Prod.mk.injEq]; omega)
  simp only [Prod.mk.injEq]
  obtain ⟨v1, v2⟩ := v1; obtain ⟨u1, u2⟩ := u1
  interval_cases u <;> interval_cases v <;> first
    | (exfalso; revert h1; norm_num; done)
    | (exfalso; exact h0 ⟨rfl, rfl⟩)
    | exact ⟨0, by norm_num, by simp [dir]; omega⟩
    | exact ⟨1, by norm_num, by simp [dir]; omega⟩
    | exact ⟨2, by norm_num, by simp [dir]; omega⟩
end SigmaFifteen.Num.Rg
