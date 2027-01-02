import Solutions.Sigma15R.PpC
import Solutions.Sigma15R.PrG
import Solutions.Sigma15R.OneSumI
/-! # Polynomial side: the tables -/
set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
namespace SigmaFifteen.FarR.Pair.Pp
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen Finset

/-! ### Cosines -/
def csCh (j : ℕ) : Bool := srok ((Pi60 * j) ^ 2) (wc ((2 ^ 76) ^ 2)) 18 (2 ^ 50) (cosV j)
theorem cs_all : (List.range 65537).all csCh = true := by native_decide

theorem rem38 : (4 : ℝ) ^ 38 / (38).factorial ≤ 1 / 2 ^ 60 := by norm_num [Nat.factorial]
theorem pi60 : |Real.pi - Pi60 / 2 ^ 60| ≤ 1 / 2 ^ 59 := by
  have h1 := Real.pi_gt_d20; have h2 := Real.pi_lt_d20
  unfold Pi60; rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith
theorem cosV_near {j : ℕ} (hj : j ≤ 65536) : |(cosV j : ℝ) / 2 ^ 50 - Real.cos (Real.pi * j / 65536)| ≤ 1 / 2 ^ 49 := by
  have h1 := sr_near (wc_pos (by positivity)) (by norm_num) ⟨9, rfl⟩ (List.all_eq_true.1 cs_all j (List.mem_range.2 (by omega)))
  rw [← cosT_sr] at h1
  set y : ℝ := ((Pi60 * j : ℕ) : ℝ) / ((2 ^ 76 : ℕ) : ℝ) with hy
  have hj' : (j : ℝ) ≤ 65536 := by exact_mod_cast hj
  have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have ey : y = Pi60 / 2 ^ 60 * j / 65536 := by rw [hy]; push_cast; ring
  have hp := pi60
  have h2 : |y - Real.pi * j / 65536| ≤ 1 / 2 ^ 59 := by
    rw [ey, show (Pi60 : ℝ) / 2 ^ 60 * j / 65536 - Real.pi * j / 65536 = -((Real.pi - Pi60 / 2 ^ 60) * (j / 65536)) by ring, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ j / 65536)]
    have : (j : ℝ) / 65536 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hj'
    nlinarith [abs_nonneg (Real.pi - Pi60 / 2 ^ 60)]
  have y4 : |y| ≤ 4 := by
    have y0 : 0 ≤ y := by rw [ey]; positivity
    rw [abs_of_nonneg y0, ey]
    have : (Pi60 : ℝ) / 2 ^ 60 ≤ 4 := by unfold Pi60; norm_num
    have q : (0:ℝ) ≤ Pi60 / 2 ^ 60 := by positivity
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have h3 := (cos_taylor 19 y).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) y4 _) (by positivity))
  have h3 := h3.trans rem38
  have h4 := (Real.abs_cos_sub_cos_le y (Real.pi * j / 65536)).trans h2
  have h1 := abs_le.1 h1; have h3 := abs_le.1 h3; have h4 := abs_le.1 h4
  rw [show 18 + 1 = 19 from rfl] at h1
  push_cast at h1
  rw [abs_le]; constructor <;> norm_num at h1 h3 h4 ⊢ <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]

theorem cosH_get {i : ℕ} (hi : i ≤ 65536) : cosH[i]! = cosV i := by
  unfold cosH; rw [getElem!_pos _ i (by simp; omega), Array.getElem_ofFn]
theorem cs_near (j : ℕ) : |(cs j : ℝ) / 2 ^ 50 - Real.cos (Real.pi * j / 65536)| ≤ 1 / 2 ^ 49 := by
  have hr : j % 131072 < 131072 := Nat.mod_lt _ (by norm_num)
  have ej : (j : ℝ) = 131072 * (j / 131072 : ℕ) + (j % 131072 : ℕ) := by exact_mod_cast (Nat.div_add_mod j 131072).symm
  have c : Real.cos (Real.pi * j / 65536) = Real.cos (Real.pi * (j % 131072 : ℕ) / 65536) := by
    rw [show Real.pi * j / 65536 = Real.pi * (j % 131072 : ℕ) / 65536 + (j / 131072 : ℕ) * (2 * Real.pi) by rw [ej]; push_cast; ring_nf, Real.cos_add_nat_mul_two_pi]
  rw [c]; unfold cs; dsimp only
  split_ifs with h
  · rw [cosH_get h]; exact cosV_near h
  · have hf : 131072 - j % 131072 ≤ 65536 := by omega
    rw [cosH_get hf]
    have := cosV_near hf
    rwa [Nat.cast_sub hr.le, show Real.pi * ((131072 : ℕ) - (j % 131072 : ℕ) : ℝ) / 65536 = 2 * Real.pi - Real.pi * (j % 131072 : ℕ) / 65536 by push_cast; ring, Real.cos_two_pi_sub] at this

/-! ### Powers -/
theorem pf_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (k : ℕ) : 0 ≤ θ ^ k / k.factorial ∧ θ ^ k / k.factorial ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 ((pow_le_one₀ h0 h1).trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)))⟩
theorem fdiv (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ a / b ∧ (a : ℝ) / b < (a / b : ℕ) + 1 := by
  have h : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨Nat.cast_div_le, ?_⟩
  rw [div_lt_iff₀ h]; have := Nat.lt_div_mul_add (a := a) hb; have : a < (a / b + 1) * b := by linarith
  exact_mod_cast this
theorem pw_near {th : ℕ} {θ : ℝ} (h : |(th : ℝ) / 2 ^ 50 - θ| ≤ 2 / 2 ^ 50) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : ∀ k, |(pw th k : ℝ) / 2 ^ 50 - θ ^ k / k.factorial| ≤ 5 / 2 ^ 50
  | 0 => by unfold pw; norm_num
  | k + 1 => by
    obtain ⟨q0, q1⟩ := pf_le h0 h1 k
    set Q := θ ^ k / k.factorial with hQ
    have e : θ ^ (k + 1) / (k + 1).factorial = Q * θ / (k + 1) := by rw [hQ, Nat.factorial_succ, pow_succ]; push_cast; field_simp
    obtain ⟨f1, f2⟩ := fdiv (pw th k * th) (1125899906842624 * (k + 1)) (by positivity)
    have hE : ((pw th k * th : ℕ) : ℝ) / ((1125899906842624 * (k + 1) : ℕ) : ℝ) = 2 ^ 50 * (((pw th k : ℝ) / 2 ^ 50) * (th / 2 ^ 50) / (k + 1)) := by push_cast; field_simp; norm_num
    rw [hE] at f1 f2; clear hE
    have h := abs_le.1 h
    have kp : (0 : ℝ) < k + 1 := by positivity
    have key : |((pw th k : ℝ) / 2 ^ 50) * (th / 2 ^ 50) - Q * θ| ≤ 4 / 2 ^ 50 * ((k : ℝ) + 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [hQ, pw]; norm_num at h ⊢; rw [abs_le]; constructor <;> linarith [h.1, h.2]
      · have ih := pw_near (abs_le.2 h) h0 h1 k
        rw [← hQ] at ih
        have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have e2 : (pw th k : ℝ) / 2 ^ 50 * (th / 2 ^ 50) - Q * θ = (pw th k / 2 ^ 50 - Q) * (th / 2 ^ 50) + Q * (th / 2 ^ 50 - θ) := by ring
        rw [e2]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have t1 : |(th : ℝ) / 2 ^ 50| ≤ 1 + 1 / 5 := by rw [abs_of_nonneg (by positivity)]; norm_num at h ⊢; linarith [h.2]
        have a1 := mul_le_mul ih t1 (abs_nonneg _) (by positivity)
        have a2 := mul_le_mul (show |Q| ≤ 1 by rw [abs_of_nonneg q0]; exact q1) (abs_le.2 h) (abs_nonneg _) (by norm_num)
        nlinarith
    have key : |((pw th k : ℝ) / 2 ^ 50) * (th / 2 ^ 50) / ((k : ℝ) + 1) - Q * θ / ((k : ℝ) + 1)| ≤ 4 / 2 ^ 50 := by
      rw [← sub_div, abs_div, abs_of_pos kp, div_le_iff₀ kp]; exact key
    rw [e]; unfold pw
    have key := abs_le.1 key; clear e hQ
    rw [abs_le]
    generalize (pw th k : ℝ) / 2 ^ 50 * (th / 2 ^ 50) / (k + 1) = z at *
    generalize ((pw th k * th / (1125899906842624 * (k + 1)) : ℕ) : ℝ) = w at *
    constructor <;> linarith [key.1, key.2]

theorem ofInt_toInt' {z : ℤ} (h : |z| < 9223372036854775808) : (Int64.ofInt z).toInt = z := by
  rw [abs_lt] at h
  exact OneB.I64.ofInt_ok (N := z.natAbs) le_rfl (by omega)
theorem idiv (a : ℤ) {b : ℤ} (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ a / b ∧ (a : ℝ) / b < (a / b : ℤ) + 1 := by
  have h : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ h]; exact_mod_cast Int.ediv_mul_le a hb.ne'
  · rw [div_lt_iff₀ h]; exact_mod_cast Int.lt_ediv_add_one_mul_self a hb

/-- an entry of a table -/
theorem ent_near {th : ℕ} {θ : ℝ} (h : |(th : ℝ) / 2 ^ 50 - θ| ≤ 2 / 2 ^ 50) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (j k : ℕ) :
    |((rn (cs j * pw th k)).toInt : ℝ) / 2 ^ 26 - Real.cos (Real.pi * j / 65536) * (θ ^ k / k.factorial)| ≤ 51 / 100 / 2 ^ 26 ∧ |(rn (cs j * pw th k)).toInt| ≤ 67108865 := by
  have a := cs_near j; have b := pw_near h h0 h1 k
  obtain ⟨q0, q1⟩ := pf_le h0 h1 k
  have c := Real.abs_cos_le_one (Real.pi * j / 65536)
  generalize Real.cos (Real.pi * j / 65536) = C at *
  generalize θ ^ k / (k.factorial : ℝ) = Q at *
  have m : |(cs j : ℝ) * pw th k / 2 ^ 100 - C * Q| ≤ 1 / 2 ^ 46 := by
    have e : (cs j : ℝ) * pw th k / 2 ^ 100 - C * Q = (cs j / 2 ^ 50 - C) * (pw th k / 2 ^ 50 - Q) + (cs j / 2 ^ 50 - C) * Q + C * (pw th k / 2 ^ 50 - Q) := by ring
    rw [e]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have q : |Q| ≤ 1 := by rw [abs_of_nonneg q0]; exact q1
    have e1 := mul_le_mul a b (abs_nonneg _) (by positivity); have e2 := mul_le_mul a q (abs_nonneg _) (by positivity); have e3 := mul_le_mul c b (abs_nonneg _) (by norm_num)
    refine (add_le_add (add_le_add e1 e2) e3).trans (by norm_num)
  obtain ⟨f1, f2⟩ := idiv (cs j * pw th k + 9444732965739290427392) (b := 18889465931478580854784) (by norm_num)
  have cq : |C * Q| ≤ 1 := by rw [abs_mul, abs_of_nonneg q0]; exact mul_le_one₀ c q0 q1
  have m := abs_le.1 m; have cq := abs_le.1 cq
  push_cast at f1 f2
  set z : ℤ := (cs j * pw th k + 9444732965739290427392) / 18889465931478580854784 with hz
  have hE : ((cs j : ℝ) * pw th k + 9444732965739290427392) / 18889465931478580854784 = 2 ^ 26 * ((cs j : ℝ) * pw th k / 2 ^ 100) + 1 / 2 := by norm_num; ring
  rw [hE] at f1 f2
  generalize (cs j : ℝ) * pw th k / 2 ^ 100 = w at *
  have n1 : |(z : ℝ) / 2 ^ 26 - C * Q| ≤ 51 / 100 / 2 ^ 26 := by rw [abs_le]; constructor <;> norm_num at m f1 f2 ⊢ <;> linarith [m.1, m.2]
  have n2 : |z| ≤ 67108865 := by
    have x1 : (z : ℝ) < ((67108866 : ℤ) : ℝ) := by push_cast; have := (abs_le.1 n1).2; norm_num at this ⊢; linarith [cq.2]
    have x2 : ((-67108866 : ℤ) : ℝ) < z := by push_cast; have := (abs_le.1 n1).1; norm_num at this ⊢; linarith [cq.1]
    have x1 := Int.cast_lt.1 x1; have x2 := Int.cast_lt.1 x2
    rw [abs_le]; constructor <;> omega
  have r : (rn (cs j * pw th k)).toInt = z := by unfold rn; rw [← hz]; exact ofInt_toInt' (by omega)
  rw [r]; exact ⟨n1, n2⟩

theorem th1_near {a : ℕ} (ha : a ≤ 48) : |(th1 a : ℝ) / 2 ^ 50 - Real.pi * a / 256| ≤ 2 / 2 ^ 50 := by
  obtain ⟨f1, f2⟩ := fdiv (Pi60 * a) 262144 (by norm_num)
  have h := abs_le.1 pi60
  have a1 : (a : ℝ) ≤ 48 := by exact_mod_cast ha
  have a0 : (0 : ℝ) ≤ a := by positivity
  have e : ((Pi60 * a : ℕ) : ℝ) / (262144 : ℕ) = 2 ^ 50 * (Pi60 / 2 ^ 60 * a / 256) := by push_cast; ring
  rw [e] at f1 f2; unfold th1
  generalize ((Pi60 * a / 262144 : ℕ) : ℝ) = w at *
  generalize (Pi60 : ℝ) / 2 ^ 60 = p at *
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg a0 (sub_nonneg.2 h.1), mul_nonneg a0 (sub_nonneg.2 h.2)]
theorem th2_near {a : ℕ} (ha : a ≤ 83) : |(th2 a : ℝ) / 2 ^ 50 - Real.pi * a / 512| ≤ 2 / 2 ^ 50 := by
  obtain ⟨f1, f2⟩ := fdiv (Pi60 * a) 524288 (by norm_num)
  have h := abs_le.1 pi60
  have a1 : (a : ℝ) ≤ 83 := by exact_mod_cast ha
  have a0 : (0 : ℝ) ≤ a := by positivity
  have e : ((Pi60 * a : ℕ) : ℝ) / (524288 : ℕ) = 2 ^ 50 * (Pi60 / 2 ^ 60 * a / 512) := by push_cast; ring
  rw [e] at f1 f2; unfold th2
  generalize ((Pi60 * a / 524288 : ℕ) : ℝ) = w at *
  generalize (Pi60 : ℝ) / 2 ^ 60 = p at *
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg a0 (sub_nonneg.2 h.1), mul_nonneg a0 (sub_nonneg.2 h.2)]
theorem th3_eq {hs m : ℕ} (h : hs ≤ 50) : (th3 hs m : ℝ) / 2 ^ 50 = m / 2 ^ hs := by
  unfold th3; push_cast; rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add, Nat.sub_add_cancel h]
end SigmaFifteen.FarR.Pair.Pp
