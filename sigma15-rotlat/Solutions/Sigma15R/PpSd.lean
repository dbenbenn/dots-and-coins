import Solutions.Sigma15R.PpSc
import Solutions.Sigma15R.PrB
/-! # Polynomial side: preparation of the coefficients (phases, powers) -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Pair.Pp
open Finset

/-- a complex number from two integers -/
def zc (p : ℤ × ℤ) (s : ℕ) : ℂ := ⟨(p.1 : ℝ) / 2 ^ s, (p.2 : ℝ) / 2 ^ s⟩
/-- `exp (-i (ch a b + π / 2))` -/
def zt (a b : ℤ) : ℂ := Complex.exp (((-(ch a b + Real.pi / 2) : ℝ) : ℂ) * Complex.I)
theorem zt_norm (a b : ℤ) : ‖zt a b‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem zt_eq (a b : ℤ) : zt a b = ⟨-Real.sin (ch a b), -Real.cos (ch a b)⟩ := by
  unfold zt; rw [expI, Real.cos_neg, Real.sin_neg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

theorem sq_near (K N : ℕ) (hN : 0 < N) : |((Nat.sqrt (K / N) : ℕ) : ℝ) - √((K : ℝ) / N)| ≤ 1 := by
  have a := Nat.sqrt_le' (K / N); have b := Nat.lt_succ_sqrt' (K / N)
  have b : K / N < (Nat.sqrt (K / N) + 1) ^ 2 := b
  have a : Nat.sqrt (K / N) ^ 2 * N ≤ K := (Nat.le_div_iff_mul_le hN).1 a
  have b : K < (Nat.sqrt (K / N) + 1) ^ 2 * N := (Nat.div_lt_iff_lt_mul hN).1 b
  have p : (0 : ℝ) < N := by exact_mod_cast hN
  have a : ((Nat.sqrt (K / N) : ℕ) : ℝ) ^ 2 ≤ K / N := by rw [le_div_iff₀ p]; exact_mod_cast a
  have b : (K : ℝ) / N < (((Nat.sqrt (K / N) : ℕ) : ℝ) + 1) ^ 2 := by rw [div_lt_iff₀ p]; exact_mod_cast b
  have a := Real.le_sqrt_of_sq_le a
  have b := (Real.sqrt_lt' (by positivity)).2 b
  rw [abs_le]; constructor <;> linarith

theorem ch_cs {a b : ℤ} (h : 0 < 3 * a * a + b * b) : Real.cos (ch a b) = a * √3 / √(3 * a * a + b * b) ∧ Real.sin (ch a b) = b / √(3 * a * a + b * b) := by
  have h30 : (0 : ℝ) < √3 := by positivity
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hR : (0 : ℝ) < 3 * a * a + b * b := by exact_mod_cast h
  set w : ℂ := ⟨a, b / √3⟩ with hw
  have hn : ‖w‖ * √3 = √(3 * a * a + b * b) := by
    rw [Complex.norm_def, Complex.normSq_apply, ← Real.sqrt_mul (by nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im])]
    congr 1; simp only [hw]; field_simp; rw [show √3 ^ 2 = √3 * √3 by ring, h3]; ring
  have hs : (0 : ℝ) < √(3 * a * a + b * b) := Real.sqrt_pos.2 hR
  have hp : 0 < ‖w‖ := by by_contra k; have : ‖w‖ = 0 := le_antisymm (not_lt.1 k) (norm_nonneg _); rw [this, zero_mul] at hn; linarith
  have hc : ‖w‖ * Real.cos (ch a b) = a := Complex.norm_mul_cos_arg w
  have hs' : ‖w‖ * Real.sin (ch a b) = b / √3 := Complex.norm_mul_sin_arg w
  rw [← hn]
  constructor
  · rw [eq_div_iff (by positivity), ← hc]; ring
  · rw [eq_div_iff (by positivity), show Real.sin (ch a b) * (‖w‖ * √3) = (‖w‖ * Real.sin (ch a b)) * √3 by ring, hs']; field_simp

theorem sgn_near {K N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) (a : ℤ) (hK : (K : ℝ) = (t * a.natAbs) ^ 2 * 2 ^ 160) :
    |(((if a < 0 then -((Nat.sqrt (K / N) : ℕ) : ℤ) else ((Nat.sqrt (K / N) : ℕ) : ℤ)) : ℤ) : ℝ) / 2 ^ 80 - a * t / √N| ≤ 1 / 2 ^ 80 := by
  have p : (0 : ℝ) < N := by exact_mod_cast hN
  have h := sq_near K N hN
  have e : √((K : ℝ) / N) = t * a.natAbs / √N * 2 ^ 80 := by
    rw [hK, Real.sqrt_div' _ p.le, show (t * a.natAbs) ^ 2 * 2 ^ 160 = (t * a.natAbs * 2 ^ 80) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
  rw [e] at h
  have k : |((Nat.sqrt (K / N) : ℕ) : ℝ) / 2 ^ 80 - t * a.natAbs / √N| ≤ 1 / 2 ^ 80 := by
    rw [show ((Nat.sqrt (K / N) : ℕ) : ℝ) / 2 ^ 80 - t * a.natAbs / √N = (((Nat.sqrt (K / N) : ℕ) : ℝ) - t * a.natAbs / √N * 2 ^ 80) / 2 ^ 80 by field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)]
    exact div_le_div_of_nonneg_right h (by positivity)
  split_ifs with q
  · rw [Nat.cast_natAbs, abs_of_neg q] at k
    rw [← abs_neg]; refine le_trans (le_of_eq ?_) k; congr 1; push_cast; ring
  · rw [Nat.cast_natAbs, abs_of_nonneg (not_lt.1 q)] at k
    refine le_trans (le_of_eq ?_) k; congr 1; push_cast; ring

theorem unit80_near (a b : ℤ) : ‖zc (unit80 a b) 80 - zt a b‖ ≤ 3 / 2 / 2 ^ 80 := by
  rw [zt_eq]
  by_cases h : (3 * a * a + b * b).toNat = 0
  · have h0 := Int.toNat_eq_zero.1 h
    have hz : a = 0 ∧ b = 0 := by constructor <;> nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    obtain ⟨rfl, rfl⟩ := hz
    have e : ch 0 0 = 0 := by unfold ch; simp only [Int.cast_zero, zero_div]; exact Complex.arg_zero
    rw [e]; unfold unit80 zc; dsimp only; rw [if_pos h]
    refine (nrm (h := 1 / 2 ^ 80) ?_ ?_).trans (by norm_num) <;> norm_num
  · have hp : 0 < 3 * a * a + b * b := by omega
    have hN : 0 < (3 * a * a + b * b).toNat := by omega
    have eN : (((3 * a * a + b * b).toNat : ℕ) : ℝ) = 3 * a * a + b * b := by
      have : (((3 * a * a + b * b).toNat : ℕ) : ℤ) = 3 * a * a + b * b := Int.toNat_of_nonneg hp.le
      exact_mod_cast this
    have x := sgn_near hN (Real.sqrt_nonneg 3) a (K := 3 * a.natAbs * a.natAbs * 1461501637330902918203684832716283019655932542976) (by
      push_cast; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring)
    have y := sgn_near hN zero_le_one b (K := b.natAbs * b.natAbs * 1461501637330902918203684832716283019655932542976) (by push_cast; ring)
    obtain ⟨c1, c2⟩ := ch_cs hp
    rw [eN] at x y; rw [mul_one, ← c2] at y; rw [← c1] at x
    unfold unit80 zc; dsimp only; rw [if_neg h]
    refine (nrm (h := 1 / 2 ^ 80) ?_ ?_).trans (by norm_num)
    · rw [← abs_neg]; refine le_trans (le_of_eq ?_) y; congr 1; simp only [Complex.sub_re]; push_cast; ring
    · rw [← abs_neg]; refine le_trans (le_of_eq ?_) x; congr 1; simp only [Complex.sub_im]; push_cast; ring

theorem fl_near (z : ℤ) {b : ℤ} (hb : 0 < b) : |((z / b : ℤ) : ℝ) - z / b| ≤ 1 := by
  obtain ⟨h1, h2⟩ := idiv z hb; rw [abs_le]; constructor <;> linarith
theorem cm_near (p q : ℤ × ℤ) : ‖zc (cm p q) 80 - zc p 80 * zc q 80‖ ≤ 3 / 2 / 2 ^ 80 := by
  have k : ∀ z : ℤ, |((z / 1208925819614629174706176 : ℤ) : ℝ) / 2 ^ 80 - z / 2 ^ 160| ≤ 1 / 2 ^ 80 := fun z => by
    have := fl_near z (b := 1208925819614629174706176) (by norm_num)
    rw [show ((z / 1208925819614629174706176 : ℤ) : ℝ) / 2 ^ 80 - z / 2 ^ 160 = (((z / 1208925819614629174706176 : ℤ) : ℝ) - z / (1208925819614629174706176 : ℤ)) / 2 ^ 80 by push_cast; ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)]
    exact div_le_div_of_nonneg_right this (by positivity)
  refine (nrm (h := 1 / 2 ^ 80) ?_ ?_).trans (by norm_num)
  · refine le_trans (le_of_eq ?_) (k (p.1 * q.1 - p.2 * q.2)); congr 1; simp only [zc, cm, Complex.sub_re, Complex.mul_re]; push_cast; ring
  · refine le_trans (le_of_eq ?_) (k (p.1 * q.2 + p.2 * q.1)); congr 1; simp only [zc, cm, Complex.sub_im, Complex.mul_im]; push_cast; ring

/-- the next power -/
theorem pow_step {z p : ℤ × ℤ} {ζ : ℂ} {m : ℕ} (hζ : ‖ζ‖ = 1) (hm : m ≤ 61) (hz : ‖zc z 80 - ζ‖ ≤ 3 / 2 / 2 ^ 80) (hp : ‖zc p 80 - ζ ^ m‖ ≤ 4 * m / 2 ^ 80) :
    ‖zc (cm p z) 80 - ζ ^ (m + 1)‖ ≤ 4 * (m + 1 : ℕ) / 2 ^ 80 := by
  have hc := cm_near p z
  have hm' : (m : ℝ) ≤ 61 := by exact_mod_cast hm
  rw [show zc (cm p z) 80 - ζ ^ (m + 1) = (zc (cm p z) 80 - zc p 80 * zc z 80) + ((zc p 80 - ζ ^ m) * (zc z 80 - ζ) + (zc p 80 - ζ ^ m) * ζ + ζ ^ m * (zc z 80 - ζ)) by ring]
  refine (norm_add_le _ _).trans ?_
  have e := (norm_add_le ((zc p 80 - ζ ^ m) * (zc z 80 - ζ) + (zc p 80 - ζ ^ m) * ζ) (ζ ^ m * (zc z 80 - ζ))).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, hζ, one_pow, one_mul, mul_one] at e
  have q := mul_le_mul hp hz (norm_nonneg _) (by positivity)
  have q2 : 4 * (m : ℝ) / 2 ^ 80 * (3 / 2 / 2 ^ 80) ≤ 1 / 2 / 2 ^ 80 := by
    rw [show 4 * (m : ℝ) / 2 ^ 80 * (3 / 2 / 2 ^ 80) = (6 * m / 2 ^ 80) / 2 ^ 80 by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  refine (add_le_add hc (e.trans (add_le_add (add_le_add (q.trans q2) hp) hz))).trans (sub_nonneg.1 ?_)
  rw [show 4 * ((m + 1 : ℕ) : ℝ) / 2 ^ 80 - (3 / 2 / 2 ^ 80 + (1 / 2 / 2 ^ 80 + 4 * (m : ℝ) / 2 ^ 80 + 3 / 2 / 2 ^ 80)) = 1 / 2 / 2 ^ 80 by push_cast; ring]
  positivity

/-- the coefficient of a wave as a complex number: `(c - i d) exp (-i m (ch + π / 2))` -/
def gm (z : ℂ) (t : ℤ × ℤ) (m : ℕ) : ℂ := ⟨(t.1 : ℝ) / 2 ^ 30, -(t.2 : ℝ) / 2 ^ 30⟩ * z ^ m
def ci (t : Int64 × Int64) (s : ℕ) : ℂ := ⟨(t.1.toInt : ℝ) / 2 ^ s, (t.2.toInt : ℝ) / 2 ^ s⟩

theorem rot_one {t p : ℤ × ℤ} {ζ : ℂ} {m : ℕ} (hζ : ‖ζ‖ = 1) (hm : m ≤ 60) (hp : ‖zc p 80 - ζ ^ m‖ ≤ 4 * m / 2 ^ 80) (h1 : t.1.natAbs ≤ 1099511627776) (h2 : t.2.natAbs ≤ 1099511627776) :
    ‖ci (Int64.ofInt ((t.1 * p.1 + t.2 * p.2 + 151115727451828646838272) / 302231454903657293676544), Int64.ofInt ((t.1 * p.2 - t.2 * p.1 + 151115727451828646838272) / 302231454903657293676544)) 32 - gm ζ t m‖ ≤ 4 / 5 / 2 ^ 32 := by
  have hm' : (m : ℝ) ≤ 60 := by exact_mod_cast hm
  set c : ℂ := ⟨(t.1 : ℝ) / 2 ^ 30, -(t.2 : ℝ) / 2 ^ 30⟩ with hc
  have h1 : |(t.1 : ℝ)| ≤ 2 ^ 40 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h1
  have h2 : |(t.2 : ℝ)| ≤ 2 ^ 40 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h2
  have cn : ‖c‖ ≤ 2 ^ 11 := by
    refine (nrm (h := 2 ^ 10) ?_ ?_).trans (by norm_num)
    · rw [hc]; dsimp only; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30), div_le_iff₀ (by positivity)]; linarith
    · rw [hc]; dsimp only; rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30), div_le_iff₀ (by positivity)]; linarith
  have P : ‖zc p 80‖ ≤ 5 / 4 := by
    have := norm_sub_norm_le (zc p 80) (ζ ^ m); rw [norm_pow, hζ, one_pow] at this
    have : 4 * (m : ℝ) / 2 ^ 80 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; norm_num; linarith
    linarith
  have A : ‖c * zc p 80 - gm ζ t m‖ ≤ 1 / 100 / 2 ^ 32 := by
    unfold gm; rw [← hc, ← mul_sub, norm_mul]
    refine (mul_le_mul cn hp (norm_nonneg _) (by positivity)).trans ?_
    rw [show (2 : ℝ) ^ 11 * (4 * m / 2 ^ 80) = m * (2 ^ 13 / 2 ^ 80) by ring]
    refine (mul_le_mul_of_nonneg_right hm' (by positivity)).trans (by norm_num)
  have B : ∀ z : ℤ, |(z : ℝ) / 2 ^ 110| ≤ 2 ^ 12 → |((Int64.ofInt ((z + 151115727451828646838272) / 302231454903657293676544)).toInt : ℝ) / 2 ^ 32 - z / 2 ^ 110| ≤ 1 / 2 / 2 ^ 32 := fun z hz => by
    obtain ⟨f1, f2⟩ := idiv (z + 151115727451828646838272) (b := 302231454903657293676544) (by norm_num)
    push_cast at f1 f2
    have hz := abs_le.1 hz
    rw [show ((z : ℝ) + 151115727451828646838272) / 302231454903657293676544 = 2 ^ 32 * (z / 2 ^ 110) + 1 / 2 by norm_num; ring] at f1 f2
    have r : |(z + 151115727451828646838272) / 302231454903657293676544| < 9223372036854775808 := by
      have a : ((((z + 151115727451828646838272) / 302231454903657293676544 : ℤ)) : ℝ) < ((9223372036854775808 : ℤ) : ℝ) := by push_cast; linarith [hz.2]
      have b : ((-9223372036854775808 : ℤ) : ℝ) < (((z + 151115727451828646838272) / 302231454903657293676544 : ℤ) : ℝ) := by push_cast; linarith [hz.1]
      exact abs_lt.2 ⟨Int.cast_lt.1 b, Int.cast_lt.1 a⟩
    rw [ofInt_toInt' r, abs_le]; constructor <;> linarith
  have e1 : ((t.1 * p.1 + t.2 * p.2 : ℤ) : ℝ) / 2 ^ 110 = (c * zc p 80).re := by rw [hc]; simp only [zc, Complex.mul_re]; push_cast; ring
  have e2 : ((t.1 * p.2 - t.2 * p.1 : ℤ) : ℝ) / 2 ^ 110 = (c * zc p 80).im := by rw [hc]; simp only [zc, Complex.mul_im]; push_cast; ring
  have M : ‖c * zc p 80‖ ≤ 2 ^ 12 := by rw [norm_mul]; exact (mul_le_mul cn P (norm_nonneg _) (by positivity)).trans (by norm_num)
  have b1 := B (t.1 * p.1 + t.2 * p.2) (by rw [e1]; exact (Complex.abs_re_le_norm _).trans M)
  have b2 := B (t.1 * p.2 - t.2 * p.1) (by rw [e2]; exact (Complex.abs_im_le_norm _).trans M)
  rw [e1] at b1; rw [e2] at b2
  have N := nrm (z := ci (Int64.ofInt ((t.1 * p.1 + t.2 * p.2 + 151115727451828646838272) / 302231454903657293676544), Int64.ofInt ((t.1 * p.2 - t.2 * p.1 + 151115727451828646838272) / 302231454903657293676544)) 32 - c * zc p 80) b1 b2
  have T := (norm_add_le _ _).trans (add_le_add N A)
  rw [sub_add_sub_cancel] at T
  exact T.trans (by norm_num)

theorem rot_length (z : ℤ × ℤ) : ∀ (l : List (ℤ × ℤ)) (p : ℤ × ℤ), (rot z p l).length = l.length
  | [], _ => rfl
  | (C, D) :: l, p => by unfold rot; rw [List.length_cons, rot_length z l, List.length_cons]
theorem rot_get {z : ℤ × ℤ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hz : ‖zc z 80 - ζ‖ ≤ 3 / 2 / 2 ^ 80) : ∀ (l : List (ℤ × ℤ)) (p : ℤ × ℤ) (m : ℕ), m + l.length ≤ 61 → ‖zc p 80 - ζ ^ m‖ ≤ 4 * m / 2 ^ 80 →
    (∀ t ∈ l, t.1.natAbs ≤ 1099511627776 ∧ t.2.natAbs ≤ 1099511627776) → ∀ (i : ℕ) (hi : i < l.length), ‖ci ((rot z p l)[i]'(by rw [rot_length]; exact hi)) 32 - gm ζ l[i] (m + i)‖ ≤ 4 / 5 / 2 ^ 32
  | [], _, _, _, _, _, i, hi => absurd hi (by simp)
  | (C, D) :: l, p, m, hm, hp, ht, i, hi => by
    rw [List.length_cons] at hm
    cases i with
    | zero => exact rot_one (t := (C, D)) hζ (by omega) hp (ht _ List.mem_cons_self).1 (ht _ List.mem_cons_self).2
    | succ i =>
      have := rot_get hζ hz l (cm p z) (m + 1) (by omega) (pow_step hζ (by omega) hz hp) (fun t h => ht t (List.mem_cons_of_mem _ h)) i (by simpa using hi)
      rw [show m + (i + 1) = m + 1 + i by ring]; exact this
end SigmaFifteen.FarR.Pair.Pp
