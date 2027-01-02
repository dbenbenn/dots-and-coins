import Solutions.Sigma14R.RF
/-! Certified values: alternating series in integer arithmetic; the amplitudes at `188`. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace SigmaFourteen.Rotlat
open Finset

/-- numerators of the partial sums of `∑ (-1)^i x^i / D i`, `D (i + 1) = w i * D i` -/
def sr (x : ℕ) (w : ℕ → ℕ) (n : ℕ) : ℤ := @Nat.rec (fun _ => ℤ) 1 (fun n ih => ((x ^ (n + 1) : ℕ) : ℤ) - (w n : ℤ) * ih) n
def dn (w : ℕ → ℕ) (n : ℕ) : ℕ := @Nat.rec (fun _ => ℕ) 1 (fun n ih => Nat.mul (w n) ih) n

theorem dn_pos {w : ℕ → ℕ} (hw : ∀ n, 0 < w n) : ∀ n, 0 < dn w n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (hw n) (dn_pos hw n)

theorem sr_sum (x : ℕ) {w : ℕ → ℕ} (hw : ∀ n, 0 < w n) (n : ℕ) : ∑ i ∈ range (n + 1), (-1 : ℝ) ^ i * ((x : ℝ) ^ i / dn w i) = (-1) ^ n * sr x w n / dn w n := by
  induction n with
  | zero => simp [sr, dn]
  | succ n ih =>
    rw [sum_range_succ, ih]
    have e1 : (sr x w (n + 1) : ℝ) = (x : ℝ) ^ (n + 1) - w n * sr x w n := by
      have : sr x w (n + 1) = ((x ^ (n + 1) : ℕ) : ℤ) - (w n : ℤ) * sr x w n := rfl
      rw [this]; push_cast; ring
    have e2 : (dn w (n + 1) : ℝ) = w n * dn w n := by
      have : dn w (n + 1) = w n * dn w n := rfl
      rw [this]; push_cast; ring
    have h1 : (w n : ℝ) ≠ 0 := by have := hw n; positivity
    have h2 : (dn w n : ℝ) ≠ 0 := by have := dn_pos hw n; positivity
    rw [e1, e2, pow_succ]; field_simp; ring

/-- the partial sum with `n + 1` terms (`n` even) is `v / S` up to `1 / S` -/
def srok (x : ℕ) (w : ℕ → ℕ) (n S : ℕ) (v : ℤ) : Bool := Nat.ble (Int.natAbs (sr x w n * S - v * dn w n)) (dn w n)

theorem sr_near {x : ℕ} {w : ℕ → ℕ} (hw : ∀ n, 0 < w n) {n S : ℕ} {v : ℤ} (hS : 0 < S) (hn : Even n) (h : srok x w n S v = true) :
    |∑ i ∈ range (n + 1), (-1 : ℝ) ^ i * ((x : ℝ) ^ i / dn w i) - v / S| ≤ 1 / S := by
  rw [sr_sum x hw, hn.neg_one_pow, one_mul]
  have h := Nat.le_of_ble_eq_true h
  have h' : |sr x w n * S - v * dn w n| ≤ (dn w n : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
  have h' : |(sr x w n : ℝ) * S - v * dn w n| ≤ dn w n := by exact_mod_cast h'
  have p : (0:ℝ) < dn w n := by exact_mod_cast dn_pos hw n
  have q : (0:ℝ) < S := by exact_mod_cast hS
  rw [show (sr x w n : ℝ) / dn w n - v / S = (sr x w n * S - v * dn w n) / (dn w n * S) by field_simp, abs_div, abs_of_pos (mul_pos p q), div_le_div_iff₀ (mul_pos p q) q, one_mul]
  exact mul_le_mul_of_nonneg_right h' q.le

/-! ### The four series -/

def wc (m : ℕ) (n : ℕ) : ℕ := (2 * n + 1) * (2 * n + 2) * m
def ws (m : ℕ) (n : ℕ) : ℕ := (2 * n + 2) * (2 * n + 3) * m
def wj (n : ℕ) : ℕ := (n + 1) * (n + 1)
def wk (n : ℕ) : ℕ := (n + 1) * (n + 2)

theorem dn_wc (m n : ℕ) : dn (wc m) n = (2 * n).factorial * m ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : dn (wc m) (n + 1) = wc m n * dn (wc m) n := rfl
    rw [this, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; unfold wc; ring
theorem dn_ws (m n : ℕ) : dn (ws m) n = (2 * n + 1).factorial * m ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : dn (ws m) (n + 1) = ws m n * dn (ws m) n := rfl
    rw [this, ih, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Nat.factorial_succ (2 * n + 1 + 1), Nat.factorial_succ (2 * n + 1)]; unfold ws; ring
theorem dn_wj (n : ℕ) : dn wj n = n.factorial ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : dn wj (n + 1) = wj n * dn wj n := rfl
    rw [this, ih, Nat.factorial_succ]; unfold wj; ring
theorem dn_wk (n : ℕ) : dn wk n = n.factorial * (n + 1).factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : dn wk (n + 1) = wk n * dn wk n := rfl
    rw [this, ih, Nat.factorial_succ (n + 1), Nat.factorial_succ n]; unfold wk; ring

theorem cosT_sr (N a m : ℕ) : cosT N ((a : ℝ) / m) = ∑ i ∈ range N, (-1 : ℝ) ^ i * (((a ^ 2 : ℕ) : ℝ) ^ i / dn (wc (m ^ 2)) i) := by
  unfold cosT; refine sum_congr rfl fun i _ => ?_
  rw [dn_wc]; push_cast; rw [div_pow, ← pow_mul, ← pow_mul]; congr 1; rw [div_div]; congr 1; ring
theorem sinT_sr (N a m : ℕ) : sinT N ((a : ℝ) / m) = (a : ℝ) / m * ∑ i ∈ range N, (-1 : ℝ) ^ i * (((a ^ 2 : ℕ) : ℝ) ^ i / dn (ws (m ^ 2)) i) := by
  unfold sinT; rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
  rw [dn_ws]; push_cast; rw [pow_succ, div_pow, ← pow_mul, ← pow_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · field_simp

theorem cm_eq (n : ℕ) : cm n = (2 * n).factorial / (4 ^ n * (n.factorial : ℝ) ^ 2) := by
  induction n with
  | zero => simp [cm]
  | succ n ih =>
    unfold cm at *; rw [prod_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n), Nat.factorial_succ n]
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring

theorem Js_sr (N a : ℕ) : ∑ n ∈ range N, (-1) ^ n * ((2 * a : ℝ) ^ (2 * n) / (2 * n).factorial) * cm n = ∑ i ∈ range N, (-1 : ℝ) ^ i * (((a ^ 2 : ℕ) : ℝ) ^ i / dn wj i) := by
  refine sum_congr rfl fun i _ => ?_
  have p : (4:ℝ) ^ i = 2 ^ (2 * i) := by rw [pow_mul]; norm_num
  rw [dn_wj, cm_eq, mul_pow, p]
  have : ((2 * i).factorial : ℝ) ≠ 0 := by positivity
  push_cast; rw [← pow_mul]; field_simp
theorem Ks_sr (N a : ℕ) : ∑ n ∈ range N, (-1) ^ n * ((2 * a : ℝ) ^ (2 * n + 1) / (2 * n + 1).factorial) * cm (n + 1) = a * ∑ i ∈ range N, (-1 : ℝ) ^ i * (((a ^ 2 : ℕ) : ℝ) ^ i / dn wk i) := by
  rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
  have p : (4:ℝ) ^ i = 2 ^ (2 * i) := by rw [pow_mul]; norm_num
  rw [dn_wk, cm_eq, pow_succ, mul_pow, show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Nat.factorial_succ (2 * i + 1), Nat.factorial_succ i, pow_succ (4:ℝ), p]
  have : ((2 * i + 1).factorial : ℝ) ≠ 0 := by positivity
  push_cast; rw [← pow_mul]; field_simp; ring

/-! ### The values at `188` -/
theorem num_J : srok (94 ^ 2) wj 300 (10 ^ 15) 16593958902829 = true := by decide +kernel
theorem num_K : srok (94 ^ 2) wk 300 (10 ^ 15) (-592888751215) = true := by decide +kernel
theorem num_c : srok (188 ^ 2) (wc (1 ^ 2)) 300 (10 ^ 15) (879702927248347) = true := by decide +kernel
theorem num_s : srok (188 ^ 2) (ws (1 ^ 2)) 300 (10 ^ 15) (-2529381218149) = true := by decide +kernel
theorem rem188 : Nat.ble (10 ^ 15 * 188 ^ 603) (Nat.factorial 602) = true := by decide +kernel

theorem rem_le {n : ℕ} (h1 : 602 ≤ n) (h2 : n ≤ 603) : (188 : ℝ) ^ n / n.factorial ≤ 1 / 10 ^ 15 := by
  have h := Nat.le_of_ble_eq_true rem188
  have h : (10 : ℝ) ^ 15 * 188 ^ 603 ≤ (Nat.factorial 602 : ℝ) := by exact_mod_cast h
  have a : (188 : ℝ) ^ n ≤ 188 ^ 603 := pow_le_pow_right₀ (by norm_num) h2
  have b : (Nat.factorial 602 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem J188 : |J 188 - 16593958902829 / 10 ^ 15| ≤ 2 / 10 ^ 15 := by
  have h1 := J_series 301 (z := 188) (by norm_num)
  have h2 := sr_near (w := wj) (fun n => by unfold wj; positivity) (S := 10 ^ 15) (by norm_num) ⟨150, rfl⟩ num_J
  have e := Js_sr 301 94
  rw [show (2 * (94 : ℕ) : ℝ) = 188 by norm_num] at e
  rw [← e] at h2
  have h3 := rem_le (n := 2 * 301) (by norm_num) (by norm_num)
  generalize ∑ n ∈ range 301, (-1) ^ n * ((188:ℝ) ^ (2 * n) / (2 * n).factorial) * cm n = s at *
  have h1 := abs_le.1 (h1.trans h3)
  have h2 := abs_le.1 h2
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem J1188 : |J1 188 - 94 * 592888751215 / 10 ^ 15| ≤ 95 / 10 ^ 15 := by
  have h1 := J1_series 301 (z := 188) (by norm_num)
  have h2 := sr_near (w := wk) (fun n => by unfold wk; positivity) (S := 10 ^ 15) (by norm_num) ⟨150, rfl⟩ num_K
  have e := Ks_sr 301 94
  rw [show (2 * (94 : ℕ) : ℝ) = 188 by norm_num] at e
  rw [e] at h1
  have h3 := rem_le (n := 2 * 301 + 1) (by norm_num) (by norm_num)
  generalize ∑ i ∈ range (300 + 1), (-1 : ℝ) ^ i * (((94 ^ 2 : ℕ) : ℝ) ^ i / dn wk i) = s at *
  have h1 := abs_le.1 (h1.trans h3)
  have h2 := abs_le.1 h2
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem c188 : |Real.cos 188 - (879702927248347) / 10 ^ 15| ≤ 2 / 10 ^ 15 := by
  have h1 := cos_taylor 301 188
  have h2 := sr_near (w := wc (1 ^ 2)) (fun n => by unfold wc; positivity) (S := 10 ^ 15) (by norm_num) ⟨150, rfl⟩ num_c
  have e := cosT_sr 301 188 1
  rw [show ((188 : ℕ) : ℝ) / (1 : ℕ) = 188 by norm_num] at e
  rw [← e] at h2
  have h3 := rem_le (n := 2 * 301) (by norm_num) (by norm_num)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 188)] at h1
  have h1 := abs_le.1 (h1.trans h3)
  have h2 := abs_le.1 h2
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem s188 : |Real.sin 188 - 188 * (-2529381218149) / 10 ^ 15| ≤ 189 / 10 ^ 15 := by
  have h1 := sin_taylor 301 188
  have h2 := sr_near (w := ws (1 ^ 2)) (fun n => by unfold ws; positivity) (S := 10 ^ 15) (by norm_num) ⟨150, rfl⟩ num_s
  have e := sinT_sr 301 188 1
  rw [show ((188 : ℕ) : ℝ) / (1 : ℕ) = 188 by norm_num] at e
  rw [e] at h1
  have h3 := rem_le (n := 2 * 301 + 1) (by norm_num) (by norm_num)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 188)] at h1
  generalize ∑ i ∈ range (300 + 1), (-1 : ℝ) ^ i * (((188 ^ 2 : ℕ) : ℝ) ^ i / dn (ws (1 ^ 2)) i) = s at *
  have h1 := abs_le.1 (h1.trans h3)
  have h2 := abs_le.1 h2
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem sqrt188 : |√188 - 137113092008 / 10 ^ 10| ≤ 1 / 10 ^ 10 := by
  rw [abs_le]; constructor
  · have : (137113092007 / 10 ^ 10 : ℝ) ≤ √188 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  · have : √188 ≤ (137113092009 / 10 ^ 10 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith

theorem mul_near {x y a b e f : ℝ} (hx : |x - a| ≤ e) (hy : |y - b| ≤ f) (hb : |b| ≤ 14) (ha : |a| ≤ 14) (hf : f ≤ 1) : |x * y - a * b| ≤ 15 * e + 14 * f := by
  have e' : x * y - a * b = (x - a) * (y - b) + (x - a) * b + a * (y - b) := by ring
  have p := abs_nonneg (x - a); have q := abs_nonneg (y - b)
  rw [e']
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_add_le ((x - a) * (y - b)) ((x - a) * b)
  rw [abs_mul, abs_mul] at h1; rw [abs_mul a]
  have a1 : |x - a| * |y - b| ≤ e := by nlinarith
  have a2 : |x - a| * |b| ≤ 14 * e := by nlinarith [abs_nonneg b]
  have a3 : |a| * |y - b| ≤ 14 * f := by nlinarith [abs_nonneg a]
  linarith

theorem near_trans {x a b e f : ℝ} (h : |x - a| ≤ e) (h' : |a - b| ≤ f) : |x - b| ≤ e + f := (abs_sub_le x a b).trans (add_le_add h h')

theorem u188 : |u 188 - 2275249013821 / 10 ^ 13| ≤ 2 / 10 ^ 9 := by
  have h := mul_near sqrt188 J188 (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  exact (near_trans h (f := 1 / 10 ^ 10) (by rw [abs_le]; constructor <;> norm_num)).trans (by norm_num)

theorem v188 : |v 188 - 7647575324402 / 10 ^ 13| ≤ 2 / 10 ^ 9 := by
  have e : v 188 = √188 * (J 188 / 376 + J1 188) := by
    unfold v
    have hs : √188 ^ 2 = (188:ℝ) := Real.sq_sqrt (by norm_num)
    have h0 : √188 ≠ 0 := by positivity
    field_simp; rw [hs]; ring
  have a := abs_le.1 J188; have b := abs_le.1 J1188
  have h1 : |J 188 / 376 + J1 188 - (16593958902829 / 10 ^ 15 / 376 + 94 * 592888751215 / 10 ^ 15)| ≤ 96 / 10 ^ 15 := by
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  rw [e]
  have h := mul_near sqrt188 h1 (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  exact (near_trans h (f := 1 / 10 ^ 10) (by rw [abs_le]; constructor <;> norm_num)).trans (by norm_num)

theorem Am188 : |Am 188 - 5638146295 / 10 ^ 10| ≤ 1 / 10 ^ 7 := by
  have h1 := mul_near u188 c188 (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  have h2 := mul_near v188 s188 (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  have h1 := abs_le.1 h1; have h2 := abs_le.1 h2
  unfold Am; rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith [h1.1, h1.2, h2.1, h2.2]
theorem Bm188 : |Bm 188 - 5645659640 / 10 ^ 10| ≤ 1 / 10 ^ 7 := by
  have h1 := mul_near u188 s188 (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  have h2 := mul_near v188 c188 (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  have h1 := abs_le.1 h1; have h2 := abs_le.1 h2
  unfold Bm; rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem E188 : (u 188 ^ 2 + v 188 ^ 2) * Real.exp (1 / (4 * 188)) ≤ (7985 / 10000) ^ 2 := by
  have h1 := abs_le.1 u188; have h2 := abs_le.1 v188
  have a : u 188 ^ 2 ≤ (227525 / 10 ^ 6) ^ 2 := by apply sq_le_sq' <;> norm_num at h1 ⊢ <;> linarith [h1.1, h1.2]
  have b : v 188 ^ 2 ≤ (764758 / 10 ^ 6) ^ 2 := by apply sq_le_sq' <;> norm_num at h2 ⊢ <;> linarith [h2.1, h2.2]
  have c : Real.exp (1 / (4 * 188)) ≤ 752 / 751 := by
    have := Real.add_one_le_exp (-(1 / (4 * 188)) : ℝ)
    rw [Real.exp_neg] at this
    have p := Real.exp_pos (1 / (4 * 188) : ℝ)
    rw [le_inv_comm₀ (by norm_num) p] at this
    refine this.trans (by norm_num)
  calc _ ≤ ((227525 / 10 ^ 6) ^ 2 + (764758 / 10 ^ 6) ^ 2) * (752 / 751 : ℝ) := by gcongr
    _ ≤ _ := by norm_num

/-- **the mean of a wave, phase-free** -/
theorem J_amp {z : ℝ} (hz : 188 ≤ z) : |√z * J z| ≤ 7985 / 10000 := u_le (by norm_num) hz (by norm_num) E188

/-- **the mean of a wave with its phase** -/
theorem J_phase {z : ℝ} (hz : 188 ≤ z) : |√z * J z - (5638146295 / 10 ^ 10 * Real.cos z + 5645659640 / 10 ^ 10 * Real.sin z)| ≤ 2125 / 10 ^ 6 := by
  have h := u_asym (by norm_num) hz (by norm_num) E188
  have e : √z * J z - (5638146295 / 10 ^ 10 * Real.cos z + 5645659640 / 10 ^ 10 * Real.sin z) =
      (u z - (Am 188 * Real.cos z + Bm 188 * Real.sin z)) + ((Am 188 - 5638146295 / 10 ^ 10) * Real.cos z + (Bm 188 - 5645659640 / 10 ^ 10) * Real.sin z) := by unfold u; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h2 := abs_add_le ((Am 188 - 5638146295 / 10 ^ 10) * Real.cos z) ((Bm 188 - 5645659640 / 10 ^ 10) * Real.sin z)
  rw [abs_mul, abs_mul] at h2
  have a : |Am 188 - 5638146295 / 10 ^ 10| * |Real.cos z| ≤ 1 / 10 ^ 7 := by nlinarith [Am188, Real.abs_cos_le_one z, abs_nonneg (Real.cos z), abs_nonneg (Am 188 - 5638146295 / 10 ^ 10)]
  have b : |Bm 188 - 5645659640 / 10 ^ 10| * |Real.sin z| ≤ 1 / 10 ^ 7 := by nlinarith [Bm188, Real.abs_sin_le_one z, abs_nonneg (Real.sin z), abs_nonneg (Bm 188 - 5645659640 / 10 ^ 10)]
  norm_num at h a b h2 ⊢; linarith
end SigmaFourteen.Rotlat
