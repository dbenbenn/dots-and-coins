import Solutions.Sigma15R.PpSb
/-! # Polynomial side: the entries of the three tables in complex numbers -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Pair.Pp
open Finset

theorem expI (x : ℝ) : Complex.exp (x * Complex.I) = ⟨Real.cos x, Real.sin x⟩ := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]
  · rw [Complex.exp_ofReal_mul_I_im]
theorem expI_quarter (φ : ℝ) (k : ℕ) : Complex.I ^ k * Complex.exp (φ * Complex.I) = Complex.exp (((φ + k * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, mul_comm Complex.I, ← mul_assoc, ih, expI, expI]
    have e : φ + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) = φ + k * (Real.pi / 2) + Real.pi / 2 := by push_cast; ring
    rw [e, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    apply Complex.ext <;> simp

/-- the exact entry -/
def tau (θ φ : ℝ) (k : ℕ) : ℂ := (Complex.I * θ) ^ k / k.factorial * Complex.exp (φ * Complex.I)
theorem tau_norm (θ φ : ℝ) (k : ℕ) : ‖tau θ φ k‖ = |θ| ^ k / k.factorial := by
  unfold tau; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]

theorem ent_cx {th : ℕ} {θ : ℝ} (h : |(th : ℝ) / 2 ^ 50 - θ| ≤ 2 / 2 ^ 50) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (j k : ℕ) {φ : ℝ} (hφ : ∃ n : ℤ, Real.pi * j / 65536 = φ + n * (2 * Real.pi)) :
    ‖(⟨((rn (cs (j + 32768 * k) * pw th k)).toInt : ℝ) / 2 ^ 26, ((rn (cs (j + 32768 * (k + 3)) * pw th k)).toInt : ℝ) / 2 ^ 26⟩ : ℂ) - tau θ φ k‖ ≤ 4 / 5 / 2 ^ 26 := by
  obtain ⟨n, hn⟩ := hφ
  have a := (ent_near h h0 h1 (j + 32768 * k) k).1
  have b := (ent_near h h0 h1 (j + 32768 * (k + 3)) k).1
  have e1 : Real.cos (Real.pi * ((j + 32768 * k : ℕ) : ℝ) / 65536) = Real.cos (φ + k * (Real.pi / 2)) := by
    rw [show Real.pi * ((j + 32768 * k : ℕ) : ℝ) / 65536 = Real.pi * j / 65536 + k * (Real.pi / 2) by push_cast; ring, hn, show φ + n * (2 * Real.pi) + k * (Real.pi / 2) = φ + k * (Real.pi / 2) + n * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
  have e2 : Real.cos (Real.pi * ((j + 32768 * (k + 3) : ℕ) : ℝ) / 65536) = Real.sin (φ + k * (Real.pi / 2)) := by
    rw [show Real.pi * ((j + 32768 * (k + 3) : ℕ) : ℝ) / 65536 = Real.pi * j / 65536 + k * (Real.pi / 2) + 3 * (Real.pi / 2) by push_cast; ring, hn,
      show φ + n * (2 * Real.pi) + k * (Real.pi / 2) + 3 * (Real.pi / 2) = φ + k * (Real.pi / 2) - Real.pi / 2 + (n + 1 : ℤ) * (2 * Real.pi) by push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_sub_pi_div_two]
  rw [e1] at a; rw [e2] at b
  have e : tau θ φ k = ⟨Real.cos (φ + k * (Real.pi / 2)) * (θ ^ k / k.factorial), Real.sin (φ + k * (Real.pi / 2)) * (θ ^ k / k.factorial)⟩ := by
    have : tau θ φ k = (Complex.I ^ k * Complex.exp (φ * Complex.I)) * ((θ ^ k / k.factorial : ℝ) : ℂ) := by unfold tau; push_cast; rw [mul_pow]; ring
    rw [this, expI_quarter, expI]; generalize θ ^ k / (k.factorial : ℝ) = Q; apply Complex.ext <;> simp
  rw [e]
  refine (nrm (h := 51 / 100 / 2 ^ 26) ?_ ?_).trans (by norm_num)
  · simpa using a
  · simpa using b

theorem neg_toInt {x : Int64} (h : |x.toInt| ≤ 67108865) : (0 - x).toInt = -x.toInt := by
  rw [Int64.toInt_sub]; have e : (0 : Int64).toInt = 0 := rfl
  rw [e]; have := abs_le.1 h
  exact (Int.bmod_eq_of_le (by omega) (by omega)).trans (by ring)

/-! ### Table over `a` -/
theorem tab1_get {s r i a : ℕ} {neg : Bool} (hr : r < 256) (hi : i < 8) (ha : a < 49) :
    (tab1 s neg)[(r * 8 + i) * 49 + a]! = let x := rn (cs (a * (2 * r + 1) * 256 + 32768 * (i + s)) * pw (th1 a) i); if neg then 0 - x else x := by
  unfold tab1
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_ofFn]
  dsimp only
  rw [show ((r * 8 + i) * 49 + a) % 49 = a by omega, show ((r * 8 + i) * 49 + a) / 49 = r * 8 + i by omega, show (r * 8 + i) % 8 = i by omega, show ((r * 8 + i) * 49 + a) / 392 = r by omega]
theorem tab2_get {s r j b : ℕ} {neg : Bool} (hr : r < 512) (hj : j < 8) (hb : b < 167) :
    (tab2 s neg)[(r * 8 + j) * 167 + b]! = let x := rn (cs (ang (((b : ℤ) - 83) * (2 * r + 1) * 128) + 32768 * (j + s) + (if (b : ℤ) - 83 < 0 then 65536 * j else 0)) * pw (th2 ((b : ℤ) - 83).natAbs) j); if neg then 0 - x else x := by
  unfold tab2
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_ofFn]
  dsimp only
  rw [show ((r * 8 + j) * 167 + b) % 167 = b by omega, show ((r * 8 + j) * 167 + b) / 167 = r * 8 + j by omega, show (r * 8 + j) % 8 = j by omega, show ((r * 8 + j) * 167 + b) / 1336 = r by omega]
theorem tab3_get {hs J s k m : ℕ} {neg : Bool} (hk : k < 8) (hm : m < 61) :
    (tab3 hs J s neg)[61 * k + m]! = let x := rn (cs (m * J + 32768 * (k + s)) * pw (th3 hs m) k); if neg then 0 - x else x := by
  unfold tab3
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_ofFn]
  dsimp only
  rw [show (61 * k + m) / 61 = k by omega, show (61 * k + m) % 61 = m by omega]

theorem pi_a {a : ℕ} (ha : a ≤ 48) : Real.pi * a / 256 ≤ 3 / 5 := by
  have : (a : ℝ) ≤ 48 := by exact_mod_cast ha
  have p := Real.pi_lt_d2; have := mul_le_mul p.le this (by positivity) (by norm_num); linarith
theorem pi_b {b : ℕ} (hb : b ≤ 83) : Real.pi * b / 512 ≤ 13 / 25 := by
  have : (b : ℝ) ≤ 83 := by exact_mod_cast hb
  have p := Real.pi_lt_d2; have := mul_le_mul p.le this (by positivity) (by norm_num); linarith
theorem m_hs {hs m : ℕ} (h : 7 ≤ hs) (hm : m ≤ 60) : (m : ℝ) / 2 ^ hs ≤ 47 / 100 := by
  have : (m : ℝ) ≤ 60 := by exact_mod_cast hm
  have q : (2 : ℝ) ^ 7 ≤ 2 ^ hs := pow_le_pow_right₀ (by norm_num) h
  rw [div_le_iff₀ (by positivity)]; linarith

/-- what the three tables contain -/
structure TabOK (C S N : Array Int64) (o : ℕ) (t : ℂ) : Prop where
  c : |C[o]!.toInt| ≤ 67108865
  s : |S[o]!.toInt| ≤ 67108865
  n : N[o]!.toInt = -S[o]!.toInt
  e : ‖cx 26 C S o - t‖ ≤ 4 / 5 / 2 ^ 26

theorem tab1_ok (i1 : ℤ) {i a : ℕ} (hi : i < 8) (ha : a < 49) :
    TabOK (tab1 0 false) (tab1 3 false) (tab1 3 true) (((i1 % 256).toNat * 8 + i) * 49 + a) (tau (Real.pi * a / 256) (Real.pi * a * ((2 * i1 + 1) / 256)) i) := by
  have hr : (i1 % 256).toNat < 256 := by omega
  have hr' : (((i1 % 256).toNat : ℤ) : ℝ) = i1 - 256 * (i1 / 256 : ℤ) := by
    have : (((i1 % 256).toNat : ℤ)) = i1 - 256 * (i1 / 256 : ℤ) := by omega
    rw [this]; push_cast; ring
  set r := (i1 % 256).toNat
  have t := th1_near (show a ≤ 48 by omega); have p0 : 0 ≤ Real.pi * a / 256 := by positivity
  have p1 := (pi_a (show a ≤ 48 by omega)).trans (by norm_num : (3 / 5 : ℝ) ≤ 1)
  have k3 := (ent_near t p0 p1 (a * (2 * r + 1) * 256 + 32768 * (i + 3)) i).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tab1_get hr hi ha]; exact (ent_near t p0 p1 _ i).2
  · rw [tab1_get hr hi ha]; exact k3
  · rw [tab1_get hr hi ha, tab1_get hr hi ha]; exact neg_toInt k3
  · unfold cx; rw [tab1_get hr hi ha, tab1_get hr hi ha]
    refine ent_cx t p0 p1 (a * (2 * r + 1) * 256) i ⟨-(a * (i1 / 256)), ?_⟩
    push_cast at hr' ⊢; rw [hr']; ring

theorem tab2_ok (i2 : ℤ) {j b : ℕ} (hj : j < 8) (hb : b < 167) :
    TabOK (tab2 0 false) (tab2 3 false) (tab2 3 true) (((i2 % 512).toNat * 8 + j) * 167 + b) (tau (Real.pi * ((b : ℝ) - 83) / 512) (Real.pi * ((b : ℝ) - 83) * ((2 * i2 + 1) / 512)) j) := by
  have hr : (i2 % 512).toNat < 512 := by omega
  have hr' : (((i2 % 512).toNat : ℤ) : ℝ) = i2 - 512 * (i2 / 512 : ℤ) := by
    have : (((i2 % 512).toNat : ℤ)) = i2 - 512 * (i2 / 512 : ℤ) := by omega
    rw [this]; push_cast; ring
  set r := (i2 % 512).toNat
  set B : ℤ := (b : ℤ) - 83 with hB
  have eB : (b : ℝ) - 83 = B := by rw [hB]; push_cast; ring
  have hB' : B.natAbs ≤ 83 := by omega
  have t := th2_near hB'; have p0 : 0 ≤ Real.pi * B.natAbs / 512 := by positivity
  have p1 := (pi_b hB').trans (by norm_num : (13 / 25 : ℝ) ≤ 1)
  set J := ang (B * (2 * r + 1) * 128) + (if B < 0 then 65536 * j else 0) with hJ
  have g : ∀ s : ℕ, ∀ neg : Bool, (tab2 s neg)[(r * 8 + j) * 167 + b]! = let x := rn (cs (J + 32768 * (j + s)) * pw (th2 B.natAbs) j); if neg then 0 - x else x := fun s neg => by
    rw [tab2_get hr hj hb]; dsimp only; rw [← hB, show ang (B * (2 * r + 1) * 128) + 32768 * (j + s) + (if B < 0 then 65536 * j else 0) = J + 32768 * (j + s) by rw [hJ]; ring]
  have k3 := (ent_near t p0 p1 (J + 32768 * (j + 3)) j).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [g]; exact (ent_near t p0 p1 _ j).2
  · rw [g]; exact k3
  · rw [g, g]; exact neg_toInt k3
  · unfold cx; rw [g, g]
    have ha : ∃ n : ℤ, Real.pi * (ang (B * (2 * r + 1) * 128) : ℝ) / 65536 = Real.pi * B * ((2 * i2 + 1) / 512) + n * (2 * Real.pi) := by
      have e : ((ang (B * (2 * r + 1) * 128) : ℤ) : ℝ) = B * (2 * r + 1) * 128 - 131072 * ((B * (2 * r + 1) * 128) / 131072 : ℤ) := by
        have : (ang (B * (2 * r + 1) * 128) : ℤ) = B * (2 * r + 1) * 128 - 131072 * ((B * (2 * r + 1) * 128) / 131072 : ℤ) := by unfold ang; omega
        rw [this]; push_cast; ring
      refine ⟨-(B * (i2 / 512)) - (B * (2 * r + 1) * 128) / 131072, ?_⟩
      push_cast at e hr' ⊢; rw [e, hr']; ring
    obtain ⟨n, hn⟩ := ha
    rw [eB]
    rcases lt_or_ge B 0 with h | h
    · have eN : (B.natAbs : ℝ) = -B := by rw [Nat.cast_natAbs, abs_of_neg h]; push_cast; rfl
      have e : tau (Real.pi * B / 512) (Real.pi * B * ((2 * i2 + 1) / 512)) j = tau (Real.pi * B.natAbs / 512) (Real.pi * B * ((2 * i2 + 1) / 512) + j * Real.pi) j := by
        unfold tau
        have q : Complex.exp (((Real.pi * B * ((2 * i2 + 1) / 512) + j * Real.pi : ℝ) : ℂ) * Complex.I) = (-1) ^ j * Complex.exp (((Real.pi * B * ((2 * i2 + 1) / 512) : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm]; congr 1
          rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
        rw [q, eN, show Complex.I * ((Real.pi * (-B : ℝ) / 512 : ℝ) : ℂ) = (-1) * (Complex.I * ((Real.pi * B / 512 : ℝ) : ℂ)) by push_cast; ring, mul_pow]
        have : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
        linear_combination (-(Complex.I * ((Real.pi * B / 512 : ℝ) : ℂ)) ^ j / j.factorial * Complex.exp (((Real.pi * B * ((2 * i2 + 1) / 512) : ℝ) : ℂ) * Complex.I)) * this
      rw [e]
      refine ent_cx t p0 p1 J j ⟨n, ?_⟩
      rw [hJ, if_pos h]; push_cast; rw [mul_add, add_div, hn]; ring
    · have eN : (B.natAbs : ℝ) = B := by rw [Nat.cast_natAbs, abs_of_nonneg h]
      have r := ent_cx t p0 p1 J j (φ := Real.pi * B * ((2 * i2 + 1) / 512)) ⟨n, by rw [hJ, if_neg (by omega), add_zero]; exact hn⟩
      rwa [eN] at r

theorem tab3_ok {hs J k m : ℕ} (h : 7 ≤ hs) (h' : hs ≤ 12) (hk : k < 8) (hm : m < 61) :
    TabOK (tab3 hs J 0 false) (tab3 hs J 3 false) (tab3 hs J 3 true) (61 * k + m) (tau (m / 2 ^ hs) (m * (Real.pi * J / 65536)) k) := by
  have t : |(th3 hs m : ℝ) / 2 ^ 50 - m / 2 ^ hs| ≤ 2 / 2 ^ 50 := by rw [th3_eq (by omega), sub_self, abs_zero]; positivity
  have p0 : (0 : ℝ) ≤ m / 2 ^ hs := by positivity
  have p1 := (m_hs h (show m ≤ 60 by omega)).trans (by norm_num : (47 / 100 : ℝ) ≤ 1)
  have k3 := (ent_near t p0 p1 (m * J + 32768 * (k + 3)) k).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tab3_get hk hm]; exact (ent_near t p0 p1 _ k).2
  · rw [tab3_get hk hm]; exact k3
  · rw [tab3_get hk hm, tab3_get hk hm]; exact neg_toInt k3
  · unfold cx; rw [tab3_get hk hm, tab3_get hk hm]
    exact ent_cx t p0 p1 (m * J) k ⟨0, by push_cast; ring⟩
end SigmaFifteen.FarR.Pair.Pp
