import Solutions.Sigma14R.RL
import Solutions.Sigma14R.RH
/-! The sum of the means of the waves is below `κ` at every distance from `52` on. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace SigmaFourteen.Rotlat
open Finset PartB

structure Wv where
  q : ℕ
  c : ℤ
  P : ℤ
  Q : ℤ
  T : ℕ
  v : ℤ
  e : ℤ × ℤ
  lo : List (ℤ × ℤ)
  hi : List (ℤ × ℤ)

noncomputable def omq (q : ℕ) : ℝ := 2 * Real.pi * √((q : ℝ) / 3)
noncomputable def thq (q : ℕ) : ℝ := omq q / 128

/-- the certified data of a wave -/
structure Wv.OK (w : Wv) : Prop where
  q1 : 1 ≤ w.q
  hP : |3 * w.c / √(omq w.q) * (5638146295 / 10 ^ 10) - w.P| ≤ 1
  hQ : |3 * w.c / √(omq w.q) * (5645659640 / 10 ^ 10) - w.Q| ≤ 1
  l1 : (w.e :: w.lo).length = 9
  l2 : w.hi.length = 7
  o1 : Ok (Complex.exp (thq w.q * Complex.I)) (1 / 2 ^ 22) 0 (w.e :: w.lo)
  o2 : Ok (Complex.exp (thq w.q * Complex.I)) (1 / 2 ^ 22) 9 w.hi

noncomputable def ampok (c P : ℤ) (q a : ℕ) : Bool :=
  (fun n p => and' (and' (Nat.blt 0 p) (Nat.blt 0 n)) (and' (Nat.beq (Int.toNat (c * P)) (Nat.mul n p))
    (and' (Nat.ble (Nat.mul (Nat.mul (Nat.pow (Nat.sub p 1) 4) (Nat.mul q 39478420)) (10 ^ 40)) (Nat.mul (Nat.pow (Nat.mul (Nat.mul 3 n) a) 4) 3000000))
      (Nat.ble (Nat.mul (Nat.pow (Nat.mul (Nat.mul 3 n) a) 4) 3000000) (Nat.mul (Nat.mul (Nat.pow (Nat.add p 1) 4) (Nat.mul q 39478416)) (10 ^ 40)))))) (Int.natAbs c) (Int.natAbs P)

theorem pi_sq_bd : 9869604 / 10 ^ 6 ≤ Real.pi ^ 2 ∧ Real.pi ^ 2 ≤ 9869605 / 10 ^ 6 := by
  have h1 := Real.pi_gt_d20; have h2 := Real.pi_lt_d20
  constructor
  · calc _ ≤ (3.14159265358979323846 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1.le 2
  · calc _ ≤ (3.14159265358979323847 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le h2.le 2
      _ ≤ _ := by norm_num

theorem omq_pos {q : ℕ} (hq : 1 ≤ q) : 0 < omq q := by
  have : (0:ℝ) < q := by exact_mod_cast hq
  have := Real.pi_pos; unfold omq; positivity
theorem omq_sq (q : ℕ) : omq q ^ 2 = 4 * Real.pi ^ 2 * q / 3 := by
  unfold omq; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

theorem ampok_sound {c P : ℤ} {q a : ℕ} (hq : 1 ≤ q) (h : ampok c P q a = true) : |3 * c / √(omq q) * (a / 10 ^ 10) - P| ≤ 1 := by
  unfold ampok at h; simp only at h
  obtain ⟨h1, h⟩ := and'_iff.1 h
  obtain ⟨p0, n0⟩ := and'_iff.1 h1
  obtain ⟨hs, h⟩ := and'_iff.1 h
  obtain ⟨h1, h2⟩ := and'_iff.1 h
  have p0 : 0 < P.natAbs := Nat.le_of_ble_eq_true p0
  have n0 : 0 < c.natAbs := Nat.le_of_ble_eq_true n0
  have hs : (c * P).toNat = c.natAbs * P.natAbs := Nat.eq_of_beq_eq_true hs
  have hpos : 0 < c * P := by
    by_contra hh
    rw [Int.toNat_of_nonpos (by omega)] at hs
    exact absurd hs.symm (Nat.mul_pos n0 p0).ne'
  have h1 := Nat.le_of_ble_eq_true h1; have h2 := Nat.le_of_ble_eq_true h2
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Nat.pow_eq] at h1 h2
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have o0 := omq_pos hq
  have key : ∀ n p : ℕ, 0 < p → (p - 1) ^ 4 * (q * 39478420) * 10 ^ 40 ≤ (3 * n * a) ^ 4 * 3000000 → (3 * n * a) ^ 4 * 3000000 ≤ (p + 1) ^ 4 * (q * 39478416) * 10 ^ 40 →
      |3 * (n : ℝ) / √(omq q) * (a / 10 ^ 10) - p| ≤ 1 := fun n p p0 h1 h2 => by
    set x : ℝ := 3 * (n : ℝ) / √(omq q) * (a / 10 ^ 10) with hx
    have x0 : 0 ≤ x := by positivity
    have s4 : √(omq q) ^ 4 = 4 * Real.pi ^ 2 * q / 3 := by rw [← omq_sq, show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt o0.le]
    have x4 : x ^ 4 * (4 * Real.pi ^ 2 * q / 3) * 10 ^ 40 = (3 * n * a) ^ 4 := by
      rw [← s4, hx]; have := Real.sqrt_pos.2 o0; field_simp
    have h1 := (Nat.cast_le (α := ℝ)).2 h1; have h2 := (Nat.cast_le (α := ℝ)).2 h2
    push_cast [Nat.cast_sub (show 1 ≤ p from p0)] at h1 h2
    rw [← x4] at h1 h2
    obtain ⟨b1, b2⟩ := pi_sq_bd
    have p1 : (1:ℝ) ≤ p := by exact_mod_cast p0
    have l1 : ((p : ℝ) - 1) ^ 4 ≤ x ^ 4 := by
      have : ((p : ℝ) - 1) ^ 4 * (q * 39478420 * 10 ^ 40) ≤ x ^ 4 * (q * 39478420 * 10 ^ 40) := by
        calc _ = ((p : ℝ) - 1) ^ 4 * (q * 39478420) * 10 ^ 40 := by ring
          _ ≤ x ^ 4 * (4 * Real.pi ^ 2 * q / 3) * 10 ^ 40 * 3000000 := by norm_num at h1 ⊢; linarith
          _ = x ^ 4 * (q * (Real.pi ^ 2 * 4 * 10 ^ 6) * 10 ^ 40) := by ring
          _ ≤ _ := by gcongr; linarith
      exact le_of_mul_le_mul_right this (by positivity)
    have l2 : x ^ 4 ≤ ((p : ℝ) + 1) ^ 4 := by
      have : x ^ 4 * (q * 39478416 * 10 ^ 40) ≤ ((p : ℝ) + 1) ^ 4 * (q * 39478416 * 10 ^ 40) := by
        calc _ ≤ x ^ 4 * (q * (Real.pi ^ 2 * 4 * 10 ^ 6) * 10 ^ 40) := by gcongr; linarith
          _ = x ^ 4 * (4 * Real.pi ^ 2 * q / 3) * 10 ^ 40 * 3000000 := by ring
          _ ≤ ((p : ℝ) + 1) ^ 4 * (q * 39478416) * 10 ^ 40 := by norm_num at h2 ⊢; linarith
          _ = _ := by ring
      exact le_of_mul_le_mul_right this (by positivity)
    have := le_of_pow_le_pow_left₀ (by norm_num) x0 l1
    have := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) l2
    rw [abs_le]; constructor <;> linarith
  have k := key c.natAbs P.natAbs p0 h1 h2
  rcases lt_or_ge 0 c with hc | hc
  · have hP : 0 < P := by by_contra hh; nlinarith
    rw [Nat.cast_natAbs, Nat.cast_natAbs, abs_of_pos hc, abs_of_pos hP] at k; exact k
  · have hP : P < 0 := by by_contra hh; nlinarith
    have hc : c < 0 := by omega
    rw [Nat.cast_natAbs, Nat.cast_natAbs, abs_of_neg hc, abs_of_neg hP] at k
    push_cast at k
    rw [show 3 * -(c:ℝ) / √(omq q) * (a / 10 ^ 10) - -(P:ℝ) = -(3 * c / √(omq q) * (a / 10 ^ 10) - P) by ring, abs_neg] at k; exact k

noncomputable def wok (w : Wv) : Bool :=
  and' (and' (and' (Nat.blt 0 w.q) (Nat.ble w.q 1400)) (and' (ampok w.c w.P w.q 5638146295) (ampok w.c w.Q w.q 5645659640)))
  (and' (and' (Nat.beq w.lo.length 8) (Nat.beq w.hi.length 7))
  (and' (and' (Nat.ble (Nat.mul (Nat.mul w.T w.T) 12288) (Nat.mul (Nat.mul P60 P60) w.q)) (Nat.ble (Nat.mul (Nat.mul P60 P60) w.q) (Nat.mul (Nat.mul (Nat.add w.T 1) (Nat.add w.T 1)) 12288)))
  (and' (and' (srok (w.T ^ 2) (wc ((2 ^ 60) ^ 2)) 8 (2 ^ 40) w.e.1) (srok (w.T ^ 2) (ws ((2 ^ 60) ^ 2)) 8 (2 ^ 40) w.v))
  (and' (Nat.ble (Int.natAbs (w.e.2 * 1152921504606846976 - w.T * w.v)) 1152921504606846976) (chain (w.lo ++ w.hi) w.e)))))

theorem wok_sound {w : Wv} (h : wok w = true) : w.OK := by
  obtain ⟨h1, h⟩ := and'_iff.1 h
  obtain ⟨a1, a2⟩ := and'_iff.1 h1
  obtain ⟨q1, q2⟩ := and'_iff.1 a1
  obtain ⟨p1, p2⟩ := and'_iff.1 a2
  obtain ⟨h1, h⟩ := and'_iff.1 h
  obtain ⟨l1, l2⟩ := and'_iff.1 h1
  obtain ⟨h1, h⟩ := and'_iff.1 h
  obtain ⟨t1, t2⟩ := and'_iff.1 h1
  obtain ⟨h1, h⟩ := and'_iff.1 h
  obtain ⟨s1, s2⟩ := and'_iff.1 h1
  obtain ⟨s3, ch⟩ := and'_iff.1 h
  have q1 : 1 ≤ w.q := Nat.le_of_ble_eq_true q1
  have q2 : w.q ≤ 1400 := Nat.le_of_ble_eq_true q2
  have l1 : w.lo.length = 8 := Nat.eq_of_beq_eq_true l1
  have l2 : w.hi.length = 7 := Nat.eq_of_beq_eq_true l2
  have p1 := ampok_sound q1 p1; have p2 := ampok_sound q1 p2
  have t1 : w.T * w.T * 12288 ≤ P60 * P60 * w.q := Nat.le_of_ble_eq_true t1
  have t2 : P60 * P60 * w.q ≤ (w.T + 1) * (w.T + 1) * 12288 := Nat.le_of_ble_eq_true t2
  set y : ℝ := (w.T : ℝ) / ((2 ^ 60 : ℕ) : ℝ) with hy
  have q0 : (0:ℝ) < w.q := by exact_mod_cast q1
  have q2' : (w.q : ℝ) ≤ 1400 := by exact_mod_cast q2
  set u : ℝ := √((w.q : ℝ) / 12288)
  have u0 : 0 ≤ u := Real.sqrt_nonneg _
  have uu : u ^ 2 * 12288 = w.q := by rw [Real.sq_sqrt (by positivity)]; field_simp
  have u1 : u ≤ 338 / 1000 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by norm_num)]; linarith
  have thu : thq w.q = Real.pi * u := by
    have : √((w.q : ℝ) / 3) = 64 * u := by
      rw [show (w.q : ℝ) / 3 = 64 ^ 2 * (w.q / 12288) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    unfold thq omq; rw [this]; ring
  have t1 : (w.T : ℝ) ≤ P60 * u := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have : ((w.T : ℝ) * w.T * 12288) ≤ P60 * P60 * w.q := by exact_mod_cast t1
    rw [← uu] at this; nlinarith
  have t2 : P60 * u ≤ (w.T : ℝ) + 1 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have : (P60 * P60 * w.q : ℝ) ≤ ((w.T : ℝ) + 1) * (w.T + 1) * 12288 := by exact_mod_cast t2
    rw [← uu] at this; nlinarith
  have yt : |y - thq w.q| ≤ 1 / 2 ^ 58 := by
    have e : y - thq w.q = (w.T - P60 * u) / 2 ^ 60 + -((Real.pi - P60 / 2 ^ 60) * u) := by rw [hy, thu]; push_cast; ring
    rw [e]
    have a1 : |((w.T : ℝ) - P60 * u) / 2 ^ 60| ≤ 1 / 2 ^ 60 := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 60)]; gcongr; rw [abs_le]; constructor <;> linarith
    have a2 : |-((Real.pi - P60 / 2 ^ 60) * u)| ≤ 1 / 2 ^ 59 * 1 := by
      rw [abs_neg, abs_mul, abs_of_nonneg u0]; exact mul_le_mul P60_near (by linarith) u0 (by positivity)
    refine ((abs_add_le _ _).trans (add_le_add a1 a2)).trans (by norm_num)
  have y0 : 0 ≤ y := by positivity
  have y1 : y ≤ 11 / 10 := by
    have := (abs_le.1 yt).2
    have h3 := Real.pi_lt_d2
    have : Real.pi * u ≤ 3.15 * (338 / 1000) := by gcongr
    rw [thu] at *; norm_num at *; linarith
  have c1 := sr_near (wc_pos (by positivity)) (by norm_num) ⟨4, rfl⟩ s1
  have c2 := sr_near (ws_pos (by positivity)) (by norm_num) ⟨4, rfl⟩ s2
  rw [← cosT_sr] at c1
  have e2 := sinT_sr (8 + 1) w.T (2 ^ 60)
  rw [← hy] at c1 e2
  have r1 := cos_taylor 9 y; have r2 := sin_taylor 9 y
  have r1 : |Real.cos y - cosT 9 y| ≤ 1 / 2 ^ 41 := by
    refine r1.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ((abs_of_nonneg y0).le.trans y1) _) (by positivity)).trans ?_)
    norm_num [Nat.factorial]
  have r2 : |Real.sin y - sinT 9 y| ≤ 1 / 2 ^ 41 := by
    refine r2.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ((abs_of_nonneg y0).le.trans y1) _) (by positivity)).trans ?_)
    norm_num [Nat.factorial]
  have d1 := (Real.abs_cos_sub_cos_le y (thq w.q)).trans yt
  have d2 := (Real.abs_sin_sub_sin_le y (thq w.q)).trans yt
  have f1 : |(w.e.1 : ℝ) / 2 ^ 40 - Real.cos (thq w.q)| ≤ 2 / 2 ^ 40 := by
    have c1 := abs_le.1 c1; have r1 := abs_le.1 r1; have d1 := abs_le.1 d1
    push_cast at c1; norm_num at c1 r1 d1 ⊢
    rw [abs_le]; constructor <;> linarith [c1.1, c1.2, r1.1, r1.2, d1.1, d1.2]
  have f2 : |(w.e.2 : ℝ) / 2 ^ 40 - Real.sin (thq w.q)| ≤ 3 / 2 ^ 40 := by
    have s3 := Nat.le_of_ble_eq_true s3
    have s3 : |w.e.2 * 1152921504606846976 - w.T * w.v| ≤ 1152921504606846976 := by rw [Int.abs_eq_natAbs]; exact_mod_cast s3
    have s3 : |(w.e.2 : ℝ) * 1152921504606846976 - w.T * w.v| ≤ 1152921504606846976 := by exact_mod_cast s3
    have g1 : |(w.e.2 : ℝ) / 2 ^ 40 - y * (w.v / 2 ^ 40)| ≤ 1 / 2 ^ 40 := by
      rw [show (w.e.2 : ℝ) / 2 ^ 40 - y * (w.v / 2 ^ 40) = (w.e.2 * 1152921504606846976 - w.T * w.v) / (1152921504606846976 * 2 ^ 40) by rw [hy]; push_cast; field_simp, abs_div,
        abs_of_pos (by positivity : (0:ℝ) < 1152921504606846976 * 2 ^ 40), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have g2 : |y * (w.v / 2 ^ 40) - sinT 9 y| ≤ 11 / 10 * (1 / 2 ^ 40) := by
      rw [e2, ← mul_sub, abs_mul, abs_of_nonneg y0, abs_sub_comm]
      refine mul_le_mul y1 ?_ (abs_nonneg _) (by norm_num)
      push_cast at c2 ⊢; norm_num at c2 ⊢; exact c2
    have g1 := abs_le.1 g1; have g2 := abs_le.1 g2; have r2 := abs_le.1 r2; have d2 := abs_le.1 d2
    norm_num at g1 g2 r2 d2 ⊢
    rw [abs_le]; constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, r2.1, r2.2, d2.1, d2.2]
  have hz : ‖Complex.exp (thq w.q * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have f : ‖cx (2 ^ 40) w.e.1 w.e.2 - Complex.exp (thq w.q * Complex.I) ^ 2 ^ 0‖ ≤ (8 * 2 ^ 0 - 3) / 2 ^ 40 := by
    have e : cx (2 ^ 40) w.e.1 w.e.2 - Complex.exp (thq w.q * Complex.I) ^ 2 ^ 0 = ⟨(w.e.1 : ℝ) / 2 ^ 40 - Real.cos (thq w.q), (w.e.2 : ℝ) / 2 ^ 40 - Real.sin (thq w.q)⟩ := by
      apply Complex.ext <;> simp [cx, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [e]; refine ((cx_norm _ _).trans (add_le_add f1 f2)).trans (by norm_num)
  have ok := chain_sound hz (w.lo ++ w.hi) w.e 0 (by rw [List.length_append, l1, l2]) f ch
  rw [← List.cons_append] at ok
  obtain ⟨o1, o2⟩ := ok.append
  have l1' : (w.e :: w.lo).length = 9 := by rw [List.length_cons, l1]
  rw [l1'] at o2
  exact ⟨q1, by exact_mod_cast p1, by exact_mod_cast p2, l1', l2, o1, o2⟩

end SigmaFourteen.Rotlat
