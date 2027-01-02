import Solutions.Sigma15R.BesB
/-! # Scans of Bessel series: the numbers of a shell, the first two values, the recurrence -/
set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
namespace SigmaFifteen.Bes
open SigmaFourteen.Rotlat SigmaFifteen.FarR

theorem pi_sq_bd' : 9869604401 / 10 ^ 9 ≤ Real.pi ^ 2 ∧ Real.pi ^ 2 ≤ 9869604402 / 10 ^ 9 := by
  have h1 := Real.pi_gt_d20; have h2 := Real.pi_lt_d20
  constructor
  · calc _ ≤ (3.14159265358979323846 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1.le 2
  · calc _ ≤ (3.14159265358979323847 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le h2.le 2
      _ ≤ _ := by norm_num

theorem wn_sq (N : ℕ) : wn N ^ 2 = Real.pi ^ 2 * N / 3 := by
  unfold wn; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
theorem wn_lo {N : ℕ} (h : 4 ≤ N) : 3627 / 1000 ≤ wn N := by
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by unfold wn; have := Real.pi_pos; positivity) ?_
  rw [wn_sq]
  have h : (4 : ℝ) ≤ N := by exact_mod_cast h
  have := pi_sq_bd'.1
  have : 9869604401 / 10 ^ 9 * 4 ≤ Real.pi ^ 2 * N := mul_le_mul this h (by norm_num) (by positivity)
  norm_num at this ⊢; linarith

/-- what the check of a shell gives -/
structure ShR (s : Sh) : Prop where
  N4 : 4 ≤ s.N
  T : |(s.T : ℝ) / 2 ^ 62 - √((s.N : ℝ) / 12)| ≤ 1 / 2 ^ 62
  a : |(s.a : ℝ) / 2 ^ 31 - cc / √(wn s.N)| ≤ 16 / 2 ^ 31
  i : |(s.i : ℝ) / 2 ^ 35 - 1 / (8 * wn s.N)| ≤ 2 / 2 ^ 35
  d : wn s.N ^ 2 * (8 / 10 / √(wn s.N) * (111 / 2 * wn s.N / (111 / 2 * wn s.N - 63))) ≤ s.d / 2 ^ 10
  g : 8145 / 10000 / √(wn s.N) ≤ s.g / 2 ^ 40

theorem near_of_pow {x y e : ℝ} {n : ℕ} (hn : n ≠ 0) (hx : 0 ≤ x) (hy : 0 ≤ y + e) (h1 : (y - e) ^ n ≤ x ^ n) (h2 : x ^ n ≤ (y + e) ^ n) : |y - x| ≤ e := by
  have a := le_of_pow_le_pow_left₀ hn hx h1
  have b := le_of_pow_le_pow_left₀ hn hy h2
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 1000000 in
theorem shOK_sound {s : Sh} {kl kh : ℕ} (h : shOK s kl kh = true) : ShR s := by
  unfold shOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  have Rh14 : (8192 : ℝ) ^ 2 * (kh : ℝ) ^ 3 * (111 * kl) ^ 2 ≤ 100 * (s.d : ℝ) ^ 2 * (111 * kl - 2 * 63 * 2 ^ 40) ^ 2 * 2 ^ 120 := by
    have := h14
    zify [h13.le] at this
    exact_mod_cast this
  have Rh11 : (3 * 10 ^ 9 * (kl : ℝ) ^ 2) ≤ 9869604401 * s.N * 2 ^ 80 := by exact_mod_cast h11
  have Rh12 : 9869604402 * (s.N : ℝ) * 2 ^ 80 ≤ 3 * 10 ^ 9 * (kh : ℝ) ^ 2 := by exact_mod_cast h12
  have Rh3 : (12 * (s.T : ℝ) ^ 2) ≤ s.N * 2 ^ 124 := by exact_mod_cast h3
  have Rh4 : (s.N : ℝ) * 2 ^ 124 ≤ 12 * ((s.T : ℝ) + 1) ^ 2 := by exact_mod_cast h4
  have Rh5 : (100 : ℝ) ≤ s.a := by exact_mod_cast h5
  have Rh7 : ((s.a : ℝ) - 16) ^ 4 * s.N * 9869604402 * 10 ^ 28 ≤ 5641896 ^ 4 * 3 * 2 ^ 124 * 10 ^ 9 := by exact_mod_cast h7
  have Rh8 : (5641896 : ℝ) ^ 4 * 3 * 2 ^ 124 * 10 ^ 9 ≤ ((s.a : ℝ) + 16) ^ 4 * s.N * 9869604401 * 10 ^ 28 := by exact_mod_cast h8
  have Rh6 : (100 : ℝ) ≤ s.i := by exact_mod_cast h6
  have Rh9 : ((s.i : ℝ) - 2) ^ 2 * 64 * s.N * 9869604402 ≤ 3 * 2 ^ 70 * 10 ^ 9 := by exact_mod_cast h9
  have Rh10 : (3 : ℝ) * 2 ^ 70 * 10 ^ 9 ≤ ((s.i : ℝ) + 2) ^ 2 * 64 * s.N * 9869604401 := by exact_mod_cast h10
  have Rh13 : 2 * 63 * 2 ^ 40 < 111 * (kl : ℝ) := by exact_mod_cast h13
  have Rh15 : (8145 : ℝ) ^ 2 * 2 ^ 120 ≤ 10 ^ 8 * (s.g : ℝ) ^ 2 * kl := by exact_mod_cast h15
  clear h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have k0 := wn_lo h1
  have kp : 0 < wn s.N := by linarith
  have ks := wn_sq s.N
  obtain ⟨p1, p2⟩ := pi_sq_bd'
  have Np : (0 : ℝ) < s.N := by have : (4 : ℝ) ≤ s.N := by exact_mod_cast h1
                                linarith
  set k := wn s.N with hk
  have sp : 0 < √k := Real.sqrt_pos.2 kp
  have ss : √k ^ 2 = k := Real.sq_sqrt kp.le
  have s4 : √k ^ 4 = Real.pi ^ 2 * s.N / 3 := by rw [← ks, show 4 = 2 * 2 from rfl, pow_mul, ss]
  -- bounds of the wave number
  have l1 : (kl : ℝ) / 2 ^ 40 ≤ k := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) kp.le ?_
    have : (3 * 10 ^ 9 * (kl : ℝ) ^ 2) ≤ 9869604401 * s.N * 2 ^ 80 := Rh11
    rw [ks, div_pow, div_le_iff₀ (by positivity)]
    have : 9869604401 / 10 ^ 9 * s.N ≤ Real.pi ^ 2 * s.N := by gcongr
    norm_num at *; nlinarith
  have l2 : k ≤ (kh : ℝ) / 2 ^ 40 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have : 9869604402 * (s.N : ℝ) * 2 ^ 80 ≤ 3 * 10 ^ 9 * (kh : ℝ) ^ 2 := Rh12
    rw [ks, div_pow, le_div_iff₀ (by positivity)]
    have : Real.pi ^ 2 * s.N ≤ 9869604402 / 10 ^ 9 * s.N := by gcongr
    norm_num at *; nlinarith
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  · have a1 : (12 * (s.T : ℝ) ^ 2) ≤ s.N * 2 ^ 124 := Rh3
    have a2 : (s.N : ℝ) * 2 ^ 124 ≤ 12 * ((s.T : ℝ) + 1) ^ 2 := Rh4
    have hs : √((s.N : ℝ) / 12) ^ 2 = s.N / 12 := Real.sq_sqrt (by positivity)
    have b1 : (s.T : ℝ) / 2 ^ 62 ≤ √((s.N : ℝ) / 12) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, div_le_iff₀ (by positivity)]; norm_num at *; linarith
    have b2 : √((s.N : ℝ) / 12) ≤ ((s.T : ℝ) + 1) / 2 ^ 62 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_pow, le_div_iff₀ (by positivity)]; norm_num at *; linarith
    rw [add_div] at b2
    rw [abs_le]; constructor <;> linarith
  · have a0 : (100 : ℝ) ≤ s.a := Rh5
    have a1 : ((s.a : ℝ) - 16) ^ 4 * s.N * 9869604402 * 10 ^ 28 ≤ 5641896 ^ 4 * 3 * 2 ^ 124 * 10 ^ 9 := Rh7
    have a2 : (5641896 : ℝ) ^ 4 * 3 * 2 ^ 124 * 10 ^ 9 ≤ ((s.a : ℝ) + 16) ^ 4 * s.N * 9869604401 * 10 ^ 28 := Rh8
    have hc : (0 : ℝ) < cc := by unfold cc; norm_num
    have x4 : (cc / √k) ^ 4 * (Real.pi ^ 2 * s.N) = 3 * cc ^ 4 := by rw [div_pow, s4]; field_simp
    have ce : cc ^ 4 = 5641896 ^ 4 / 10 ^ 28 := by unfold cc; norm_num
    refine near_of_pow (n := 4) (by norm_num) (by positivity) (by positivity) ?_ ?_
    · refine le_of_mul_le_mul_right (a := Real.pi ^ 2 * s.N) ?_ (by positivity)
      rw [x4, ce, ← sub_div, div_pow]
      have : ((s.a : ℝ) - 16) ^ 4 * (Real.pi ^ 2 * s.N) ≤ ((s.a : ℝ) - 16) ^ 4 * (9869604402 / 10 ^ 9 * s.N) := by gcongr
      norm_num at a1 this ⊢; linarith
    · refine le_of_mul_le_mul_right (a := Real.pi ^ 2 * s.N) ?_ (by positivity)
      rw [x4, ce, ← add_div, div_pow]
      have : ((s.a : ℝ) + 16) ^ 4 * (9869604401 / 10 ^ 9 * s.N) ≤ ((s.a : ℝ) + 16) ^ 4 * (Real.pi ^ 2 * s.N) := by gcongr
      norm_num at a2 this ⊢; linarith
  · have a0 : (100 : ℝ) ≤ s.i := Rh6
    have a1 : ((s.i : ℝ) - 2) ^ 2 * 64 * s.N * 9869604402 ≤ 3 * 2 ^ 70 * 10 ^ 9 := Rh9
    have a2 : (3 : ℝ) * 2 ^ 70 * 10 ^ 9 ≤ ((s.i : ℝ) + 2) ^ 2 * 64 * s.N * 9869604401 := Rh10
    have x2 : (1 / (8 * k)) ^ 2 * (Real.pi ^ 2 * s.N) = 3 / 64 := by rw [div_pow, mul_pow, ks]; field_simp; norm_num
    refine near_of_pow (n := 2) (by norm_num) (by positivity) (by positivity) ?_ ?_
    · refine le_of_mul_le_mul_right (a := Real.pi ^ 2 * s.N) ?_ (by positivity)
      rw [x2, ← sub_div, div_pow]
      have : ((s.i : ℝ) - 2) ^ 2 * (Real.pi ^ 2 * s.N) ≤ ((s.i : ℝ) - 2) ^ 2 * (9869604402 / 10 ^ 9 * s.N) := by gcongr
      norm_num at a1 this ⊢; linarith
    · refine le_of_mul_le_mul_right (a := Real.pi ^ 2 * s.N) ?_ (by positivity)
      rw [x2, ← add_div, div_pow]
      have : ((s.i : ℝ) + 2) ^ 2 * (9869604401 / 10 ^ 9 * s.N) ≤ ((s.i : ℝ) + 2) ^ 2 * (Real.pi ^ 2 * s.N) := by gcongr
      norm_num at a2 this ⊢; linarith
  · have a13 : 2 * 63 * 2 ^ 40 < 111 * (kl : ℝ) := Rh13
    have a14 := Rh14
    set x := (kl : ℝ) / 2 ^ 40 with hx
    have ex : (kl : ℝ) = x * 2 ^ 40 := by rw [hx]; field_simp
    set y := (kh : ℝ) / 2 ^ 40 with hy
    have ey : (kh : ℝ) = y * 2 ^ 40 := by rw [hy]; field_simp
    rw [ex] at a13 a14; rw [ey] at a14
    have x63 : 0 < 111 / 2 * x - 63 := by norm_num at a13 ⊢; linarith
    have k63 : 0 < 111 / 2 * k - 63 := by linarith
    have a14 : (8 / 10) ^ 2 * y ^ 3 * (111 / 2 * x) ^ 2 ≤ (s.d / 2 ^ 10 : ℝ) ^ 2 * (111 / 2 * x - 63) ^ 2 := by
      norm_num at a14 ⊢; nlinarith
    have e : k ^ 2 * (8 / 10 / √k * (111 / 2 * k / (111 / 2 * k - 63))) = 8 / 10 * √k ^ 3 * (111 / 2 * k / (111 / 2 * k - 63)) := by
      have : k ^ 2 = √k ^ 4 := by rw [show 4 = 2 * 2 from rfl, pow_mul, ss]
      rw [this]; field_simp
    rw [e]
    have m1 : 111 / 2 * k / (111 / 2 * k - 63) ≤ 111 / 2 * x / (111 / 2 * x - 63) := by
      rw [div_le_div_iff₀ k63 x63]; nlinarith
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have s6 : (√k ^ 3) ^ 2 = k ^ 3 := by rw [← pow_mul, mul_comm 3 2, pow_mul, ss]
    calc _ = (8 / 10) ^ 2 * k ^ 3 * (111 / 2 * k / (111 / 2 * k - 63)) ^ 2 := by rw [mul_pow, mul_pow, s6]
      _ ≤ (8 / 10) ^ 2 * y ^ 3 * (111 / 2 * x / (111 / 2 * x - 63)) ^ 2 := by gcongr
      _ = (8 / 10) ^ 2 * y ^ 3 * (111 / 2 * x) ^ 2 / (111 / 2 * x - 63) ^ 2 := by rw [div_pow (111 / 2 * x)]; exact (mul_div_assoc _ _ _).symm
      _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; exact a14
  · have a15 : (8145 : ℝ) ^ 2 * 2 ^ 120 ≤ 10 ^ 8 * (s.g : ℝ) ^ 2 * kl := Rh15
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [div_pow _ (√k), ss, div_le_iff₀ kp]
    have : (s.g / 2 ^ 40 : ℝ) ^ 2 * (kl / 2 ^ 40) ≤ (s.g / 2 ^ 40 : ℝ) ^ 2 * k := by gcongr
    refine le_trans ?_ this
    rw [show (s.g / 2 ^ 40 : ℝ) ^ 2 * (kl / 2 ^ 40) = s.g ^ 2 * kl / 2 ^ 120 by ring, le_div_iff₀ (by positivity)]
    norm_num at a15 ⊢; linarith

/-! ### The first two values -/
/-- the numbers of a distance -/
structure RR (e j : ℕ) (w q : ℤ) : Prop where
  j0 : 0 < j
  jm : j ≤ 2 ^ 24
  r0 : 111 / 2 ≤ (j : ℝ) / 2 ^ e
  w : |(w : ℝ) / 2 ^ 33 - 1 / √((j : ℝ) / 2 ^ e)| ≤ 1 / 2 ^ 33
  q : |(q : ℝ) / 2 ^ 36 - 1 / ((j : ℝ) / 2 ^ e)| ≤ 1 / 2 ^ 36

theorem RR_of {e j : ℕ} (jm : j ≤ 2 ^ 24) (r0 : 111 / 2 ≤ (j : ℝ) / 2 ^ e) {w : ℕ} (h : wOK e j w = true) : RR e j w (Int.ofNat (2 ^ (36 + e) / j)) := by
  have p2 : (0 : ℝ) < 2 ^ e := by positivity
  have jp : (0 : ℝ) < j := by rw [le_div_iff₀ p2] at r0; nlinarith
  have j0 : 0 < j := by exact_mod_cast jp
  unfold wOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have a1 : (w : ℝ) * w * j ≤ 2 ^ (66 + e) := by exact_mod_cast h.1
  have a2 : (2 : ℝ) ^ (66 + e) ≤ (w + 1) * (w + 1) * j := by exact_mod_cast h.2
  rw [pow_add] at a1 a2
  refine ⟨j0, jm, r0, ?_, ?_⟩
  · set r := (j : ℝ) / 2 ^ e with hr
    have rp : 0 < r := by positivity
    have ej : (j : ℝ) = r * 2 ^ e := by rw [hr]; field_simp
    have ss : √r ^ 2 = r := Real.sq_sqrt rp.le
    have sp := Real.sqrt_pos.2 rp
    rw [ej, ← mul_assoc] at a1 a2
    have a1 := le_of_mul_le_mul_right a1 p2; have a2 := le_of_mul_le_mul_right a2 p2
    have b1 : (w : ℝ) / 2 ^ 33 ≤ 1 / √r := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
      rw [div_pow, div_pow, ss, div_le_div_iff₀ (by positivity) rp]; norm_num at *; nlinarith
    have b2 : 1 / √r ≤ ((w : ℝ) + 1) / 2 ^ 33 := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
      rw [div_pow, div_pow, ss, div_le_div_iff₀ rp (by positivity)]; norm_num at *; nlinarith
    rw [add_div] at b2; push_cast
    rw [abs_le]; constructor <;> linarith
  · set Q := 2 ^ (36 + e) / j with hQ
    have c1 : Q * j ≤ 2 ^ (36 + e) := Nat.div_mul_le_self _ _
    have c2 : 2 ^ (36 + e) < (Q + 1) * j := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) j0
    have c1 : (Q : ℝ) * j ≤ 2 ^ (36 + e) := by exact_mod_cast c1
    have c2 : (2 : ℝ) ^ (36 + e) ≤ (Q + 1) * j := by exact_mod_cast c2.le
    rw [pow_add] at c1 c2
    rw [show ((Int.ofNat Q : ℤ) : ℝ) = Q from Int.cast_natCast _, one_div_div]
    have b1 : (Q : ℝ) / 2 ^ 36 ≤ 2 ^ e / j := by rw [div_le_div_iff₀ (by positivity) jp]; linarith
    have b2 : (2 : ℝ) ^ e / j ≤ ((Q : ℝ) + 1) / 2 ^ 36 := by rw [div_le_div_iff₀ jp (by positivity)]; linarith
    rw [add_div] at b2
    rw [abs_le]; constructor <;> linarith

/-- product of approximations with a floor -/
theorem ms_near {x y : ℤ} {a b c k : ℕ} (hk : a + b = c + k) {X Y ex ey BX BY : ℝ} (hx : |(x : ℝ) / 2 ^ a - X| ≤ ex) (hy : |(y : ℝ) / 2 ^ b - Y| ≤ ey) (bX : |X| ≤ BX) (bY : |Y| ≤ BY) :
    |(ms x y k : ℝ) / 2 ^ c - X * Y| ≤ ex * (BY + ey) + BX * ey + 1 / 2 ^ c := by
  have h := ms_real x y k
  have e : (x : ℝ) * y / 2 ^ k = (x / 2 ^ a) * (y / 2 ^ b) * 2 ^ c := by
    have : (2 : ℝ) ^ a * 2 ^ b = 2 ^ c * 2 ^ k := by rw [← pow_add, ← pow_add, hk]
    field_simp; linear_combination (x * y : ℝ) * this
  rw [e] at h
  set x' := (x : ℝ) / 2 ^ a; set y' := (y : ℝ) / 2 ^ b
  have pc : (0 : ℝ) < 2 ^ c := by positivity
  have fl : |(ms x y k : ℝ) / 2 ^ c - x' * y'| ≤ 1 / 2 ^ c := by
    rw [show (ms x y k : ℝ) / 2 ^ c - x' * y' = ((ms x y k : ℝ) - x' * y' * 2 ^ c) / 2 ^ c by field_simp, abs_div, abs_of_pos pc]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩) pc.le
  have pr : |x' * y' - X * Y| ≤ ex * (BY + ey) + BX * ey := by
    rw [show x' * y' - X * Y = (x' - X) * (Y + (y' - Y)) + X * (y' - Y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := (abs_add_le Y (y' - Y)).trans (add_le_add bY hy)
    exact add_le_add (mul_le_mul hx h1 (abs_nonneg _) ((abs_nonneg _).trans hx)) (mul_le_mul bX hy (abs_nonneg _) ((abs_nonneg _).trans bX))
  have := (abs_add_le _ _).trans (add_le_add fl pr)
  rw [sub_add_sub_cancel] at this; linarith

set_option maxHeartbeats 2000000 in
theorem j01_near {s : Sh} (hs : ShR s) {e j : ℕ} {w q : ℤ} (hr : RR e j w q) :
    201 ≤ wn s.N * (j / 2 ^ e) ∧
    |((j01 tab s e j w q).1 : ℝ) / 2 ^ 33 - BI 0 (wn s.N * (j / 2 ^ e))| ≤ 8 / 10 ^ 7 ∧ |((j01 tab s e j w q).2.1 : ℝ) / 2 ^ 33 - BI 1 (wn s.N * (j / 2 ^ e))| ≤ 8 / 10 ^ 7 ∧
    |((j01 tab s e j w q).2.2 : ℝ) / 2 ^ 40 - 1 / (8 * (wn s.N * (j / 2 ^ e)))| ≤ 4 / 2 ^ 40 := by
  have k0 := wn_lo hs.N4
  obtain ⟨j0, jm, r0, hw, hq⟩ := hr
  set k := wn s.N with hk
  set r := (j : ℝ) / 2 ^ e with hrr
  have kp : 0 < k := by linarith
  have rp : 0 < r := by linarith
  set x := k * r with hx
  have xp : 0 < x := by positivity
  have x1 : 201 ≤ x := by rw [hx]; nlinarith
  refine ⟨x1, ?_⟩
  -- the angle
  set T := s.T >>> e with hT
  have hTx : |2 * Real.pi * ((T : ℝ) * j) / 2 ^ 62 - x| ≤ 1 / 2 ^ 34 := by
    have pi2 := Real.pi_lt_d2; have pi0 := Real.pi_pos
    have p2 : (0 : ℝ) < 2 ^ e := by positivity
    have t1 : (T : ℝ) * 2 ^ e ≤ s.T := by
      have : T * 2 ^ e ≤ s.T := by rw [hT, Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self _ _
      exact_mod_cast this
    have t2 : (s.T : ℝ) ≤ (T + 1) * 2 ^ e := by
      have : s.T < (T + 1) * 2 ^ e := by rw [hT, Nat.shiftRight_eq_div_pow]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)
      exact_mod_cast this.le
    have h1 : |(T : ℝ) * 2 ^ e / 2 ^ 62 - √((s.N : ℝ) / 12)| ≤ 2 * 2 ^ e / 2 ^ 62 := by
      have hT' := abs_le.1 hs.T
      have o : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
      have o' : (1 : ℝ) / 2 ^ 62 ≤ 2 ^ e / 2 ^ 62 := div_le_div_of_nonneg_right o (by positivity)
      have a1 : (T : ℝ) * 2 ^ e / 2 ^ 62 ≤ s.T / 2 ^ 62 := div_le_div_of_nonneg_right t1 (by positivity)
      have a2 : (s.T : ℝ) / 2 ^ 62 ≤ T * 2 ^ e / 2 ^ 62 + 2 ^ e / 2 ^ 62 := by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have e3 : (2 : ℝ) * 2 ^ e / 2 ^ 62 = 2 ^ e / 2 ^ 62 + 2 ^ e / 2 ^ 62 := by ring
      rw [e3, abs_le]; constructor <;> linarith [hT'.1, hT'.2]
    have e1 : 2 * Real.pi * ((T : ℝ) * j) / 2 ^ 62 - x = 2 * Real.pi * r * ((T : ℝ) * 2 ^ e / 2 ^ 62 - √((s.N : ℝ) / 12)) := by
      rw [hx, hk, hrr]; unfold wn; field_simp
    rw [e1, abs_mul, abs_of_pos (by positivity)]
    have jm' : (j : ℝ) ≤ 2 ^ 24 := by exact_mod_cast jm
    calc _ ≤ 2 * Real.pi * r * (2 * 2 ^ e / 2 ^ 62) := by gcongr
      _ = 4 * Real.pi * j / 2 ^ 62 := by rw [hrr]; field_simp; ring
      _ ≤ 4 * 3.15 * 2 ^ 24 / 2 ^ 62 := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨c1, c2⟩ := cs_ang T j
  have c1 : |((cs tab (ang T j)).1 : ℝ) / 2 ^ 30 - Real.cos x| ≤ 61 / 10 / 2 ^ 30 := by
    have := abs_le.1 ((Real.abs_cos_sub_cos_le _ _).trans hTx); have c1 := abs_le.1 c1
    rw [abs_le]; norm_num at this c1 ⊢; constructor <;> linarith [this.1, this.2, c1.1, c1.2]
  have c2 : |((cs tab (ang T j)).2 : ℝ) / 2 ^ 30 - Real.sin x| ≤ 61 / 10 / 2 ^ 30 := by
    have := abs_le.1 ((Real.abs_sin_sub_sin_le _ _).trans hTx); have c2 := abs_le.1 c2
    rw [abs_le]; norm_num at this c2 ⊢; constructor <;> linarith [this.1, this.2, c2.1, c2.2]
  -- the factors
  have sk : 0 < √k := Real.sqrt_pos.2 kp
  have sr : 0 < √r := Real.sqrt_pos.2 rp
  have sx : √x = √k * √r := by rw [hx, Real.sqrt_mul kp.le]
  have hcc : cc = 5641896 / 10 ^ 7 := rfl
  have bα : |cc / √k| ≤ 297 / 1000 := by
    rw [abs_of_pos (by rw [hcc]; positivity), div_le_iff₀ sk]
    have : (19 / 10 : ℝ) ≤ √k := Real.le_sqrt_of_sq_le (by linarith)
    rw [hcc]; linarith
  have bω : |1 / √r| ≤ 1343 / 10000 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ sr]
    have : (7449 / 1000 : ℝ) ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  have bι : |1 / (8 * k)| ≤ 35 / 1000 := by rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; linarith
  have bq : |1 / r| ≤ 181 / 10000 := by rw [abs_of_pos (by positivity), div_le_iff₀ rp]; linarith
  have hA := ms_near (k := 29) (c := 35) (by norm_num) hs.a hw bα bω
  have hI := ms_near (k := 31) (c := 40) (by norm_num) hs.i hq bι bq
  have eA : cc / √k * (1 / √r) = cc / √x := by rw [sx]; field_simp
  have eI : 1 / (8 * k) * (1 / r) = 1 / (8 * x) := by rw [hx]; field_simp
  rw [eA] at hA; rw [eI] at hI
  have ej : j01 tab s e j w q = (ms (ms s.a w 29) ((cs tab (ang T j)).1 + (cs tab (ang T j)).2 - ms ((cs tab (ang T j)).1 - (cs tab (ang T j)).2) (ms s.i q 31) 40) 32,
      ms (ms s.a w 29) (3 * ms ((cs tab (ang T j)).1 + (cs tab (ang T j)).2) (ms s.i q 31) 40 - ((cs tab (ang T j)).1 - (cs tab (ang T j)).2)) 32, ms s.i q 31) := rfl
  rw [ej]; simp only
  set C := (cs tab (ang T j)).1; set S := (cs tab (ang T j)).2
  set A := ms s.a w 29; set I := ms s.i q 31
  have hA : |(A : ℝ) / 2 ^ 35 - cc / √x| ≤ 10 / 2 ^ 33 := hA.trans (by norm_num)
  have hI : |(I : ℝ) / 2 ^ 40 - 1 / (8 * x)| ≤ 4 / 2 ^ 40 := hI.trans (by norm_num)
  have bI : |1 / (8 * x)| ≤ 7 / 10 ^ 4 := by rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; linarith
  have bA : |cc / √x| ≤ 399 / 10000 := by
    rw [abs_of_pos (by rw [hcc]; positivity), div_le_iff₀ (by positivity)]
    have : (1417 / 100 : ℝ) ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
    rw [hcc]; linarith
  have cs1 := Real.sin_sq_add_cos_sq x
  have bp : |Real.cos x + Real.sin x| ≤ 1415 / 1000 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (Real.cos x - Real.sin x)]) (by norm_num)
  have bm : |Real.cos x - Real.sin x| ≤ 1415 / 1000 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (Real.cos x + Real.sin x)]) (by norm_num)
  have hp : |((C + S : ℤ) : ℝ) / 2 ^ 30 - (Real.cos x + Real.sin x)| ≤ 122 / 10 / 2 ^ 30 := by
    have a := abs_le.1 c1; have b := abs_le.1 c2; push_cast
    rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have hm : |((C - S : ℤ) : ℝ) / 2 ^ 30 - (Real.cos x - Real.sin x)| ≤ 122 / 10 / 2 ^ 30 := by
    have a := abs_le.1 c1; have b := abs_le.1 c2; push_cast
    rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have m1 := ms_near (k := 40) (c := 30) (by norm_num) hm hI bm bI
  have m2 := ms_near (k := 40) (c := 30) (by norm_num) hp hI bp bI
  have bs : ∀ u : ℝ, |u| ≤ 1415 / 1000 → |u * (1 / (8 * x))| ≤ 1 / 1000 := fun u hu => by
    rw [abs_mul]; exact (mul_le_mul hu bI (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have b1 := bs _ bm; have b2 := bs _ bp
  have n1 : |((C + S - ms (C - S) I 40 : ℤ) : ℝ) / 2 ^ 30 - ((Real.cos x + Real.sin x) - (Real.cos x - Real.sin x) * (1 / (8 * x)))| ≤ 14 / 2 ^ 30 := by
    have a := abs_le.1 hp; have b := abs_le.1 m1; push_cast at a b ⊢
    rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have n2 : |((3 * ms (C + S) I 40 - (C - S) : ℤ) : ℝ) / 2 ^ 30 - (3 * ((Real.cos x + Real.sin x) * (1 / (8 * x))) - (Real.cos x - Real.sin x))| ≤ 17 / 2 ^ 30 := by
    have a := abs_le.1 hm; have b := abs_le.1 m2; push_cast at a b ⊢
    rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have B1 : |(Real.cos x + Real.sin x) - (Real.cos x - Real.sin x) * (1 / (8 * x))| ≤ 142 / 100 := by
    refine (abs_sub _ _).trans ?_; linarith
  have B2 : |3 * ((Real.cos x + Real.sin x) * (1 / (8 * x))) - (Real.cos x - Real.sin x)| ≤ 142 / 100 := by
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  have f1 := ms_near (k := 32) (c := 33) (by norm_num) hA n1 bA B1
  have f2 := ms_near (k := 32) (c := 33) (by norm_num) hA n2 bA B2
  have sx0 : 0 < √x := Real.sqrt_pos.2 xp
  have conv : ∀ b y : ℝ, |√x * b - y| ≤ 1 / 10 ^ 5 → |b - y / √x| ≤ 71 / 10 ^ 8 := fun b y h => by
    rw [show b - y / √x = (√x * b - y) / √x by field_simp, abs_div, abs_of_pos sx0, div_le_iff₀ sx0]
    have : (1417 / 100 : ℝ) ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
    refine h.trans ?_; norm_num at this ⊢; linarith
  have g1 := conv _ _ (J0_near (by linarith : 188 ≤ x))
  have g2 := conv _ _ (J1_near (by linarith : 188 ≤ x))
  have e1 : cc / √x * ((Real.cos x + Real.sin x) - (Real.cos x - Real.sin x) * (1 / (8 * x))) = (cp x - cq x / (8 * x)) / √x := by unfold cp cq; field_simp
  have e2 : cc / √x * (3 * ((Real.cos x + Real.sin x) * (1 / (8 * x))) - (Real.cos x - Real.sin x)) = (3 * cp x / (8 * x) - cq x) / √x := by unfold cp cq; field_simp
  rw [e1] at f1; rw [e2] at f2
  refine ⟨?_, ?_, hI⟩
  · have a := abs_le.1 f1; have b := abs_le.1 g1
    rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith [a.1, a.2, b.1, b.2]
  · have a := abs_le.1 f2; have b := abs_le.1 g2
    rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-! ### The recurrence of the program -/
/-- the value of the mode `m` -/
def vv (dl v0 v1 : ℤ) : ℕ → ℤ
  | 0 => v0
  | 1 => v1
  | m + 2 => ms ((m + 1) * dl) (vv dl v0 v1 (m + 1)) 31 - vv dl v0 v1 m

theorem row_get (dl v0 v1 : ℤ) : ∀ (as cs : List ℤ) (m : ℕ), as.length = cs.length →
    row dl ((m + 1) * dl) (vv dl v0 v1 m) (vv dl v0 v1 (m + 1)) as cs = (List.range as.length).map fun i => as.getD i 0 + cs.getD i 0 * vv dl v0 v1 (m + i)
  | [], cs, m, h => by cases cs <;> rfl
  | a :: as, [], m, h => by simp at h
  | a :: as, c :: cs, m, h => by
    have ih := row_get dl v0 v1 as cs (m + 1) (by simpa using h)
    have e : ((m : ℤ) + 1) * dl + dl = ((m + 1 : ℕ) + 1) * dl := by push_cast; ring
    have e2 : ms (((m : ℤ) + 1) * dl) (vv dl v0 v1 (m + 1)) 31 - vv dl v0 v1 m = vv dl v0 v1 (m + 1 + 1) := rfl
    unfold row
    rw [e, e2, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, List.getD_cons_succ]
    rw [show m + 1 + i = m + i.succ by omega]

theorem vv_near {x : ℝ} (hx : 201 ≤ x) {dl v0 v1 : ℤ} (h0 : |(v0 : ℝ) / 2 ^ 33 - BI 0 x| ≤ 8 / 10 ^ 7) (h1 : |(v1 : ℝ) / 2 ^ 33 - BI 1 x| ≤ 8 / 10 ^ 7)
    (hd : |(dl : ℝ) / 2 ^ 31 - 2 / x| ≤ 2 / 2 ^ 31) : ∀ m ≤ 60, |(vv dl v0 v1 m : ℝ) / 2 ^ 33 - BI m x| ≤ 3 / 10 ^ 6 := by
  have xp : 0 < x := by linarith
  set a : ℕ → ℝ := fun m => (vv dl v0 v1 m : ℝ) / 2 ^ 33 - BI m x with ha
  have bJ : ∀ m : ℕ, m ≤ 61 → |BI m x| ≤ 83 / 1000 := fun m hm => by
    refine (BI_amp62 (X := 201) (by norm_num) hx (by omega)).trans ?_
    have : (1417 / 100 : ℝ) ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
    calc _ ≤ 7997 / 10000 / (1417 / 100) * (201 / (201 - 63) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have T0 : a 0 ^ 2 + a 1 ^ 2 - 2 / x * a 0 * a 1 ≤ (12 / 10 ^ 7) ^ 2 := by
    have e0 : a 0 = (v0 : ℝ) / 2 ^ 33 - BI 0 x := by simp [ha, vv]
    have e1 : a 1 = (v1 : ℝ) / 2 ^ 33 - BI 1 x := by simp [ha, vv]
    rw [← e0] at h0; rw [← e1] at h1
    have s0 := sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2; have s1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have l : 2 / x ≤ 2 / 201 := by gcongr
    have l0 : 0 ≤ 2 / x := by positivity
    have : -(2 / x * a 0 * a 1) ≤ 2 / 201 * ((a 0 ^ 2 + a 1 ^ 2) / 2) := by
      have h2 : -(a 0 * a 1) ≤ (a 0 ^ 2 + a 1 ^ 2) / 2 := by nlinarith [sq_nonneg (a 0 + a 1)]
      have h3 : 0 ≤ (a 0 ^ 2 + a 1 ^ 2) / 2 := by positivity
      calc _ = 2 / x * -(a 0 * a 1) := by ring
        _ ≤ 2 / x * ((a 0 ^ 2 + a 1 ^ 2) / 2) := by gcongr
        _ ≤ _ := by gcongr
    norm_num at s0 s1 this ⊢; linarith
  have key : ∀ M : ℕ, M ≤ 60 → ∀ m ≤ M, |a m| ≤ 3 / 10 ^ 6 ∧ |a (m + 1)| ≤ 3 / 10 ^ 6 := by
    intro M
    induction M with
    | zero => intro _ m hm; obtain rfl : m = 0 := by omega
              constructor
              · have : a 0 = (v0 : ℝ) / 2 ^ 33 - BI 0 x := by simp [ha, vv]
                rw [this]; exact h0.trans (by norm_num)
              · have : a (0 + 1) = (v1 : ℝ) / 2 ^ 33 - BI 1 x := by simp [ha, vv]
                rw [this]; exact h1.trans (by norm_num)
    | succ M ih =>
      intro hM m hm
      have ih := ih (by omega)
      have hM' : ((M + 1 : ℕ) : ℝ) ≤ 60 := by exact_mod_cast hM
      have st := rec_stable (M := M + 1) (x := x) (T := 12 / 10 ^ 7) (ρ := 12 / 10 ^ 9) (by linarith) (by norm_num) (by norm_num) (a := a) T0 (fun i hi => by
        have i60 : (i : ℝ) + 1 ≤ 60 := by exact_mod_cast (by omega : i + 1 ≤ 60)
        have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        have hv := (ih i (by omega)).2
        have bv : |(vv dl v0 v1 (i + 1) : ℝ) / 2 ^ 33| ≤ 84 / 1000 := by
          have h1 := abs_add_le (a (i + 1)) (BI ((i + 1 : ℕ) : ℤ) x)
          simp only [ha, sub_add_cancel] at h1 hv
          have := bJ (i + 1) (by omega); linarith
        have hf := ms_near (x := (i + 1) * dl) (y := vv dl v0 v1 (i + 1)) (a := 31) (b := 33) (c := 33) (k := 31) (by norm_num) (X := 2 * (i + 1) / x) (Y := (vv dl v0 v1 (i + 1) : ℝ) / 2 ^ 33)
          (ex := 120 / 2 ^ 31) (ey := 0) (BX := 60 / 100) (BY := 84 / 1000) (by
            have e : (((i + 1 : ℤ) * dl : ℤ) : ℝ) / 2 ^ 31 - 2 * (i + 1) / x = (i + 1) * ((dl : ℝ) / 2 ^ 31 - 2 / x) := by push_cast; ring
            rw [e, abs_mul, abs_of_nonneg (by positivity)]
            calc _ ≤ 60 * (2 / 2 ^ 31 : ℝ) := by gcongr
              _ = _ := by norm_num) (by simp) (by
            rw [abs_of_nonneg (by positivity), div_le_iff₀ xp]; linarith) bv
        have e : a (i + 2) - (2 * (i + 1) / x * a (i + 1) - a i) = ((ms ((i + 1) * dl) (vv dl v0 v1 (i + 1)) 31 : ℤ) : ℝ) / 2 ^ 33 - 2 * (i + 1) / x * ((vv dl v0 v1 (i + 1) : ℝ) / 2 ^ 33) := by
          simp only [ha]; rw [BI_next i xp]
          have : vv dl v0 v1 (i + 2) = ms ((i + 1) * dl) (vv dl v0 v1 (i + 1)) 31 - vv dl v0 v1 i := rfl
          rw [this]; push_cast; ring
        rw [e]; exact hf.trans (by norm_num)) m hm
      have mM : (m : ℝ) ≤ 60 := by exact_mod_cast hm.trans hM
      have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have bd : (12 / 10 ^ 7 + m * (12 / 10 ^ 9)) * (x / (x - m - 1)) ≤ 3 / 10 ^ 6 := by
        have c1 : x / (x - m - 1) ≤ 201 / 140 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
        have c2 : 0 ≤ x / (x - m - 1) := div_nonneg xp.le (by linarith)
        calc _ ≤ (12 / 10 ^ 7 + 60 * (12 / 10 ^ 9)) * (201 / 140 : ℝ) := by gcongr
          _ ≤ _ := by norm_num
      exact ⟨st.1.trans bd, st.2.trans bd⟩
  intro m hm; exact (key 60 le_rfl m hm).1

theorem dl_near {x : ℝ} (hx : 201 ≤ x) {I : ℤ} (h : |(I : ℝ) / 2 ^ 40 - 1 / (8 * x)| ≤ 4 / 2 ^ 40) : |((I >>> 5 : ℤ) : ℝ) / 2 ^ 31 - 2 / x| ≤ 2 / 2 ^ 31 := by
  have f := shr_real I 5
  have e : 2 / x = 16 * (1 / (8 * x)) := by have : 0 < x := by linarith
                                            field_simp; norm_num
  rw [e]
  have h := abs_le.1 h
  rw [abs_le]; norm_num at f h ⊢; constructor <;> linarith [f.1, f.2, h.1, h.2]
end SigmaFifteen.Bes
