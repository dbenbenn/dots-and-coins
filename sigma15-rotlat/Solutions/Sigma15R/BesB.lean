import Solutions.Sigma15R.BesA
import Solutions.Sigma15R.BesC
/-! # Scans of Bessel series: machine words, the table of angles, interpolation -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Bes
open SigmaFourteen.Rotlat

theorem ms_eq (a b : Int) (k : Nat) : ms a b k = (a * b) >>> k := by
  unfold ms
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have e : ((a.toInt64 * b.toInt64).toInt) = a * b := by
      rw [Int64.toInt_mul]
      have ea : a.toInt64.toInt = a := Int64.toInt_ofInt_of_le (by norm_num; omega) (by norm_num; omega)
      have eb : b.toInt64.toInt = b := Int64.toInt_ofInt_of_le (by norm_num; omega) (by norm_num; omega)
      rw [ea, eb]
      have : |a * b| ≤ 2147483648 * 2147483648 := by
        rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩) (abs_nonneg _) (by norm_num)
      rw [abs_le] at this
      apply Int.bmod_eq_of_le <;> omega
    rw [← e]
    have hk : ((Int.ofNat k).toInt64.toBitVec.smod 64).toNat = k := by interval_cases k <;> rfl
    change ((a.toInt64 * b.toInt64) >>> (Int.ofNat k).toInt64).toBitVec.toInt = _
    rw [Int64.toBitVec_shiftRight, BitVec.toInt_sshiftRight', hk]; rfl
  · rfl

theorem shr_real (a : ℤ) (k : ℕ) : (a : ℝ) / 2 ^ k - 1 < ((a >>> k : ℤ) : ℝ) ∧ ((a >>> k : ℤ) : ℝ) ≤ a / 2 ^ k := by
  rw [Int.shiftRight_eq_div_pow]
  have p : (0 : ℝ) < 2 ^ k := by positivity
  have h1 := Int.ediv_mul_le a (b := ((2 ^ k : ℕ) : ℤ)) (by positivity)
  have h2 := Int.lt_ediv_add_one_mul_self a (b := ((2 ^ k : ℕ) : ℤ)) (by positivity)
  have h1 : ((a / ((2 ^ k : ℕ) : ℤ) : ℤ) : ℝ) * 2 ^ k ≤ a := by exact_mod_cast h1
  have h2 : (a : ℝ) < (((a / ((2 ^ k : ℕ) : ℤ) : ℤ) : ℝ) + 1) * 2 ^ k := by exact_mod_cast h2
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ p]; exact h2
  · rw [le_div_iff₀ p]; exact h1
theorem ms_real (a b : ℤ) (k : ℕ) : (a : ℝ) * b / 2 ^ k - 1 < (ms a b k : ℝ) ∧ (ms a b k : ℝ) ≤ a * b / 2 ^ k := by
  rw [ms_eq]; have := shr_real (a * b) k; push_cast at this; exact this

/-! ### The table -/
def th0 : ℝ := 2 * Real.pi / 4096
def yy : ℝ := 2 * 3.14159265358979323846 / 4096
theorem th0_near : |th0 - yy| ≤ 1 / 10 ^ 22 := by
  have h1 := Real.pi_gt_d20; have h2 := Real.pi_lt_d20
  unfold th0 yy; rw [abs_le]; constructor <;> norm_num at * <;> linarith
theorem C1_near : |(C1 : ℝ) / 2 ^ 60 - Real.cos th0| ≤ 1 / 2 ^ 59 := by
  have a := (Real.abs_cos_sub_cos_le yy th0).trans ((abs_sub_comm _ _).le.trans th0_near)
  have b := cos_taylor 4 yy
  have e : |(C1 : ℝ) / 2 ^ 60 - cosT 4 yy| ≤ 1 / 2 ^ 60 := by
    unfold cosT yy C1; rw [abs_le]; constructor <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  have b' : |yy| ^ (2 * 4) / (2 * 4).factorial ≤ 1 / 10 ^ 22 := by
    rw [abs_of_pos (by unfold yy; norm_num)]; unfold yy; norm_num [Nat.factorial]
  have b := abs_le.1 (b.trans b'); have a := abs_le.1 a; have e := abs_le.1 e
  rw [abs_le]; norm_num at a b e ⊢; constructor <;> linarith [a.1, a.2, b.1, b.2, e.1, e.2]
theorem S1_near : |(S1 : ℝ) / 2 ^ 60 - Real.sin th0| ≤ 1 / 2 ^ 59 := by
  have a := (Real.abs_sin_sub_sin_le yy th0).trans ((abs_sub_comm _ _).le.trans th0_near)
  have b := sin_taylor 4 yy
  have e : |(S1 : ℝ) / 2 ^ 60 - sinT 4 yy| ≤ 1 / 2 ^ 60 := by
    unfold sinT yy S1; rw [abs_le]; constructor <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  have b' : |yy| ^ (2 * 4 + 1) / (2 * 4 + 1).factorial ≤ 1 / 10 ^ 22 := by
    rw [abs_of_pos (by unfold yy; norm_num)]; unfold yy; norm_num [Nat.factorial]
  have b := abs_le.1 (b.trans b'); have a := abs_le.1 a; have e := abs_le.1 e
  rw [abs_le]; norm_num at a b e ⊢; constructor <;> linarith [a.1, a.2, b.1, b.2, e.1, e.2]

/-- the point of the plane with integer coordinates in the unit `2^-60` -/
def pt (p : ℤ × ℤ) : ℂ := ⟨(p.1 : ℝ) / 2 ^ 60, (p.2 : ℝ) / 2 ^ 60⟩
theorem norm_mk (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ≤ |a| + |b| := Complex.norm_le_abs_re_add_abs_im ⟨a, b⟩

theorem rot_near (n : ℕ) (hn : n ≤ 4096) : ‖pt (rot n) - Complex.exp ((n * th0 : ℝ) * Complex.I)‖ ≤ n / 2 ^ 56 := by
  induction n with
  | zero =>
    have : pt (rot 0) = 1 := by apply Complex.ext <;> simp [pt, rot] <;> norm_num
    rw [this]; simp
  | succ n ih =>
    have ih := ih (by omega)
    set z := pt (rot n) with hz
    set ζ := Complex.exp ((n * th0 : ℝ) * Complex.I) with hζ
    set w : ℂ := pt (C1, S1) with hw
    set ω := Complex.exp ((th0 : ℝ) * Complex.I) with hω
    have nζ : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have nω : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hn' : (n : ℝ) ≤ 4096 := by exact_mod_cast (by omega : n ≤ 4096)
    have nz : ‖z‖ ≤ 2 := by
      have := norm_add_le (z - ζ) ζ
      rw [sub_add_cancel, nζ] at this
      have : (n : ℝ) / 2 ^ 56 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have ew : ‖w - ω‖ ≤ 1 / 2 ^ 58 := by
      have e : w - ω = ⟨(C1 : ℝ) / 2 ^ 60 - Real.cos th0, (S1 : ℝ) / 2 ^ 60 - Real.sin th0⟩ := by
        apply Complex.ext <;> simp [hw, hω, pt, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rw [e]; refine (norm_mk _ _).trans ((add_le_add C1_near S1_near).trans (by norm_num))
    have er : ‖pt (rot (n + 1)) - z * w‖ ≤ 1 / 2 ^ 59 := by
      have e1 : rot (n + 1) = (((rot n).1 * C1 - (rot n).2 * S1) >>> 60, ((rot n).2 * C1 + (rot n).1 * S1) >>> 60) := rfl
      have a := shr_real ((rot n).1 * C1 - (rot n).2 * S1) 60
      have b := shr_real ((rot n).2 * C1 + (rot n).1 * S1) 60
      rw [e1]
      set A := ((rot n).1 * C1 - (rot n).2 * S1) >>> 60
      set B := ((rot n).2 * C1 + (rot n).1 * S1) >>> 60
      have e : pt (A, B) - z * w = ⟨((A : ℝ) - ((rot n).1 * C1 - (rot n).2 * S1 : ℤ) / 2 ^ 60) / 2 ^ 60, ((B : ℝ) - ((rot n).2 * C1 + (rot n).1 * S1 : ℤ) / 2 ^ 60) / 2 ^ 60⟩ := by
        apply Complex.ext <;> simp [hz, hw, pt] <;> ring
      rw [e]
      have k : ∀ x y : ℝ, y - 1 < x ∧ x ≤ y → |(x - y) / 2 ^ 60| ≤ 1 / 2 ^ 60 := fun x y h => by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)]
        exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩) (by positivity)
      exact (norm_mk _ _).trans ((add_le_add (k _ _ a) (k _ _ b)).trans (by norm_num))
    have es : Complex.exp ((((n + 1 : ℕ) : ℝ) * th0 : ℝ) * Complex.I) = ζ * ω := by
      rw [hζ, hω, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [es, show pt (rot (n + 1)) - ζ * ω = (pt (rot (n + 1)) - z * w) + (z - ζ) * ω + z * (w - ω) by ring]
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, nω, mul_one]
    have : ‖z‖ * ‖w - ω‖ ≤ 2 * (1 / 2 ^ 58) := mul_le_mul nz ew (norm_nonneg _) (by norm_num)
    push_cast; rw [add_div]
    have e1 : (1 : ℝ) / 2 ^ 59 + 2 * (1 / 2 ^ 58) ≤ 1 / 2 ^ 56 := by norm_num
    linarith

theorem tabA_ok (n : ℕ) : ∀ (m : ℕ) (A : Array (ℤ × ℤ)), A.size = m → (∀ i < m, A[i]! = ((rot i).1 >>> 30, (rot i).2 >>> 30)) →
    ∀ i < m + n, (tabA n (rot m) A)[i]! = ((rot i).1 >>> 30, (rot i).2 >>> 30) := by
  induction n with
  | zero => intro m A _ h i hi; exact h i hi
  | succ n ih =>
    intro m A hs h i hi
    refine ih (m + 1) _ (by simp [hs]) (fun k hk => ?_) i (by omega)
    rcases Nat.lt_or_ge k m with hk' | hk'
    · rw [← h k hk']
      simp only [getElem!_def, Array.getElem?_push, hs, if_neg (show ¬ k = m by omega)]
    · obtain rfl : k = A.size := by omega
      subst hs
      simp
theorem tab_get {i : ℕ} (h : i < 4096) : tab[i]! = ((rot i).1 >>> 30, (rot i).2 >>> 30) := tabA_ok 4096 0 #[] rfl (fun i hi => absurd hi (by omega)) i (by omega)
theorem tab_near {i : ℕ} (h : i < 4096) : |((tab[i]!).1 : ℝ) / 2 ^ 30 - Real.cos (i * th0)| ≤ 1001 / 1000 / 2 ^ 30 ∧ |((tab[i]!).2 : ℝ) / 2 ^ 30 - Real.sin (i * th0)| ≤ 1001 / 1000 / 2 ^ 30 := by
  rw [tab_get h]
  have r := rot_near i h.le
  have hi : (i : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 44 := by
    have : (i : ℝ) ≤ 4096 := by exact_mod_cast h.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have r1 := (Complex.abs_re_le_norm _).trans (r.trans hi)
  have r2 := (Complex.abs_im_le_norm _).trans (r.trans hi)
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re] at r1
  rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im] at r2
  have a := shr_real (rot i).1 30; have b := shr_real (rot i).2 30
  simp only [pt] at r1 r2
  have k : ∀ x y z : ℝ, |x / 2 ^ 60 - z| ≤ 1 / 2 ^ 44 → x / 2 ^ 30 - 1 < y ∧ y ≤ x / 2 ^ 30 → |y / 2 ^ 30 - z| ≤ 1001 / 1000 / 2 ^ 30 := fun x y z h1 h2 => by
    have h1 := abs_le.1 h1
    rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  exact ⟨k _ _ _ r1 a, k _ _ _ r2 b⟩

theorem prod_near {x y a b e f : ℝ} (hx : |x - a| ≤ e) (hy : |y - b| ≤ f) (ha : |a| ≤ 1) : |x * y - a * b| ≤ e * (|b| + f) + f := by
  have e' : x * y - a * b = (x - a) * (b + (y - b)) + a * (y - b) := by ring
  rw [e']
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := (abs_add_le b (y - b)).trans (add_le_add le_rfl hy)
  have e0 := (abs_nonneg _).trans hx
  have h2 := mul_le_mul hx h1 (abs_nonneg _) e0
  have h3 : |a| * |y - b| ≤ 1 * f := mul_le_mul ha hy (abs_nonneg _) (by norm_num)
  linarith

/-- **the angle function** -/
theorem cs_near {t : ℕ} (ht : t < 2 ^ 62) :
    |((cs tab t).1 : ℝ) / 2 ^ 30 - Real.cos (2 * Real.pi * t / 2 ^ 62)| ≤ 6 / 2 ^ 30 ∧ |((cs tab t).2 : ℝ) / 2 ^ 30 - Real.sin (2 * Real.pi * t / 2 ^ 62)| ≤ 6 / 2 ^ 30 := by
  set i := t >>> 50 with hi
  set R := t % 1125899906842624 with hR
  have ti : i = t / 1125899906842624 := by rw [hi, Nat.shiftRight_eq_div_pow]
  have i4 : i < 4096 := by rw [ti]; omega
  have eT : t = 1125899906842624 * i + R := by rw [ti, hR]; omega
  have R1 : R < 1125899906842624 := Nat.mod_lt _ (by norm_num)
  set δ := 2 * Real.pi * R / 2 ^ 62 with hδ
  have ang : 2 * Real.pi * t / 2 ^ 62 = i * th0 + δ := by
    have : (t : ℝ) = 1125899906842624 * i + R := by exact_mod_cast eT
    rw [this, hδ]; unfold th0; ring
  set d := ms (Int.ofNat (R >>> 20)) PI2 40 with hd
  set c := 1073741824 - ms d d 31 with hc
  have e1 : cs tab t = (ms (tab[i]!).1 c 30 - ms (tab[i]!).2 d 30, ms (tab[i]!).2 c 30 + ms (tab[i]!).1 d 30) := by
    unfold cs; rw [← hi, Nat.mod_eq_of_lt i4]
  obtain ⟨t1, t2⟩ := tab_near i4
  rw [e1, ang]
  set C := (tab[i]!).1; set S := (tab[i]!).2
  have pi1 := Real.pi_gt_d6; have pi2 := Real.pi_lt_d6
  have pp1 := Real.pi_gt_d20; have pp2 := Real.pi_lt_d20
  -- the small angle
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have R2 : (R : ℝ) ≤ 1125899906842624 := by exact_mod_cast R1.le
  have δ0 : 0 ≤ δ := by positivity
  have δ1 : δ ≤ 154 / 10 ^ 5 := by
    rw [hδ, div_le_iff₀ (by positivity)]
    have : 2 * Real.pi * R ≤ 2 * 3.141593 * 1125899906842624 := by gcongr
    norm_num at this ⊢; linarith
  have L : (R : ℝ) / 2 ^ 20 - 1 ≤ ((R >>> 20 : ℕ) : ℝ) ∧ ((R >>> 20 : ℕ) : ℝ) ≤ R / 2 ^ 20 := by
    rw [Nat.shiftRight_eq_div_pow]
    constructor
    · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      have : R ≤ (R / 2 ^ 20 + 1) * 2 ^ 20 := by omega
      exact_mod_cast this
    · rw [le_div_iff₀ (by positivity)]
      have : R / 2 ^ 20 * 2 ^ 20 ≤ R := Nat.div_mul_le_self _ _
      exact_mod_cast this
  have dn : |(d : ℝ) / 2 ^ 30 - δ| ≤ 1005 / 1000 / 2 ^ 30 := by
    have h := ms_real (Int.ofNat (R >>> 20)) PI2 40
    rw [← hd] at h
    set l := ((R >>> 20 : ℕ) : ℝ) with hl
    have hP : ((PI2 : ℤ) : ℝ) = 1686629713 := by unfold PI2; norm_num
    rw [hP, show ((Int.ofNat (R >>> 20) : ℤ) : ℝ) = l from by rw [hl]; exact Int.cast_natCast _] at h
    have l0 : 0 ≤ l := Nat.cast_nonneg _
    have u1 : l * 1686629713 / 2 ^ 40 ≤ δ * 2 ^ 30 := by
      have : l * 1686629713 ≤ R / 2 ^ 20 * (2 * Real.pi * 2 ^ 28) := mul_le_mul L.2 (by norm_num at pp1 ⊢; linarith) (by norm_num) (by positivity)
      rw [hδ, div_le_iff₀ (by positivity)]; refine this.trans (le_of_eq ?_); ring
    have u2 : δ * 2 ^ 30 ≤ l * 1686629713 / 2 ^ 40 + 4 / 1000 := by
      have a1 : (R : ℝ) / 2 ^ 20 * (2 * Real.pi * 2 ^ 28) ≤ (l + 1) * 1686629714 := mul_le_mul (by linarith [L.1]) (by norm_num at pp2 ⊢; linarith) (by positivity) (by linarith)
      have a2 : l ≤ 1073741824 := by have := L.2; norm_num at this ⊢; linarith
      have e : δ * 2 ^ 30 = R / 2 ^ 20 * (2 * Real.pi * 2 ^ 28) / 2 ^ 40 := by rw [hδ]; ring
      rw [e, ← sub_nonneg]
      have : R / 2 ^ 20 * (2 * Real.pi * 2 ^ 28) / 2 ^ 40 ≤ (l + 1) * 1686629714 / 2 ^ 40 := div_le_div_of_nonneg_right a1 (by positivity)
      norm_num at this ⊢; linarith
    rw [abs_le]; constructor <;> norm_num at h u1 u2 ⊢ <;> linarith [h.1, h.2]
  have dn' := abs_le.1 dn
  set D := (d : ℝ) / 2 ^ 30 with hD
  have cn : |(c : ℝ) / 2 ^ 30 - Real.cos δ| ≤ 101 / 100 / 2 ^ 30 := by
    have h := ms_real d d 31
    have b := cos_taylor 2 δ
    rw [abs_of_nonneg δ0] at b
    have eb : cosT 2 δ = 1 - δ ^ 2 / 2 := by unfold cosT; norm_num [Finset.sum_range_succ]; ring
    rw [eb] at b
    have b' : δ ^ (2 * 2) / ((2 * 2).factorial : ℝ) ≤ 1 / 10 ^ 12 := by
      have : δ ^ (2 * 2) ≤ (154 / 10 ^ 5) ^ (2 * 2) := pow_le_pow_left₀ δ0 δ1 _
      norm_num [Nat.factorial] at this ⊢; linarith
    have b := abs_le.1 (b.trans b')
    have ec : (c : ℝ) = 1073741824 - ms d d 31 := by rw [hc]; push_cast; ring
    have ed : (d : ℝ) * d / 2 ^ 31 = D ^ 2 / 2 * 2 ^ 30 := by rw [hD]; ring
    rw [ed] at h
    have sq : |D ^ 2 - δ ^ 2| ≤ 4 / 1000 / 2 ^ 30 := by
      rw [show D ^ 2 - δ ^ 2 = (D - δ) * (D + δ) by ring, abs_mul]
      have : |D + δ| ≤ 31 / 10 ^ 4 := by rw [abs_le]; constructor <;> norm_num at dn' ⊢ <;> linarith [dn'.1, dn'.2]
      calc _ ≤ 1005 / 1000 / 2 ^ 30 * (31 / 10 ^ 4) := mul_le_mul dn this (abs_nonneg _) (by positivity)
        _ ≤ _ := by norm_num
    have sq := abs_le.1 sq
    rw [ec, abs_le]; constructor <;> norm_num at h sq b ⊢ <;> linarith [h.1, h.2, sq.1, sq.2, b.1, b.2]
  have sn : |D - Real.sin δ| ≤ 168 / 100 / 2 ^ 30 := by
    have b := sin_taylor 1 δ
    rw [abs_of_nonneg δ0, show sinT 1 δ = δ by unfold sinT; norm_num] at b
    have b' : δ ^ (2 * 1 + 1) / ((2 * 1 + 1).factorial : ℝ) ≤ 66 / 100 / 2 ^ 30 := by
      have : δ ^ (2 * 1 + 1) ≤ (154 / 10 ^ 5) ^ (2 * 1 + 1) := pow_le_pow_left₀ δ0 δ1 _
      norm_num [Nat.factorial] at this ⊢; linarith
    have b := abs_le.1 (b.trans b')
    rw [abs_le]; constructor <;> norm_num at dn' b ⊢ <;> linarith [dn'.1, dn'.2, b.1, b.2]
  have cb := Real.abs_cos_le_one δ
  have sb : |Real.sin δ| ≤ 154 / 10 ^ 5 := Real.abs_sin_le_abs.trans (by rw [abs_of_nonneg δ0]; exact δ1)
  have fl : ∀ x y : ℤ, |(ms x y 30 : ℝ) / 2 ^ 30 + 1 / 2 / 2 ^ 30 - (x : ℝ) / 2 ^ 30 * (y / 2 ^ 30)| ≤ 1 / 2 / 2 ^ 30 := fun x y => by
    have h := ms_real x y 30
    have e : (x : ℝ) / 2 ^ 30 * (y / 2 ^ 30) = x * y / 2 ^ 30 / 2 ^ 30 := by ring
    rw [e]; set P := (x : ℝ) * y / 2 ^ 30
    rw [abs_le]; constructor <;> norm_num at h ⊢ <;> linarith [h.1, h.2]
  have big : ∀ X x : ℝ, |X - x| ≤ 1001 / 1000 / 2 ^ 30 → |x| ≤ 1 → |X * ((c : ℝ) / 2 ^ 30) - x * Real.cos δ| ≤ 202 / 100 / 2 ^ 30 ∧ |X * D - x * Real.sin δ| ≤ 169 / 100 / 2 ^ 30 := fun X x h1 h2 => by
    have a := prod_near h1 cn h2; have b := prod_near h1 sn h2
    constructor
    · refine a.trans ?_
      have : 1001 / 1000 / 2 ^ 30 * (|Real.cos δ| + 101 / 100 / 2 ^ 30) ≤ 1001 / 1000 / 2 ^ 30 * (1 + 101 / 100 / 2 ^ 30) := by gcongr
      norm_num at this ⊢; linarith
    · refine b.trans ?_
      have : 1001 / 1000 / 2 ^ 30 * (|Real.sin δ| + 168 / 100 / 2 ^ 30) ≤ 1001 / 1000 / 2 ^ 30 * (154 / 10 ^ 5 + 168 / 100 / 2 ^ 30) := by gcongr
      norm_num at this ⊢; linarith
  obtain ⟨c1, c2⟩ := big _ _ t1 (Real.abs_cos_le_one _)
  obtain ⟨s1, s2⟩ := big _ _ t2 (Real.abs_sin_le_one _)
  have f1 := fl C c; have f2 := fl S d; have f3 := fl S c; have f4 := fl C d
  rw [← hD] at f2 f4
  have fin : ∀ a b A' B' x y : ℝ, |a / 2 ^ 30 + 1 / 2 / 2 ^ 30 - A'| ≤ 1 / 2 / 2 ^ 30 → |b / 2 ^ 30 + 1 / 2 / 2 ^ 30 - B'| ≤ 1 / 2 / 2 ^ 30 → |A' - x| ≤ 202 / 100 / 2 ^ 30 → |B' - y| ≤ 169 / 100 / 2 ^ 30 →
      |(a - b) / 2 ^ 30 - (x - y)| ≤ 6 / 2 ^ 30 ∧ |(a + b) / 2 ^ 30 - (x + y)| ≤ 6 / 2 ^ 30 := fun a b A' B' x y h1 h2 h3 h4 => by
    have h1 := abs_le.1 h1; have h2 := abs_le.1 h2; have h3 := abs_le.1 h3; have h4 := abs_le.1 h4
    constructor <;> rw [abs_le] <;> constructor <;> norm_num at h1 h2 h3 h4 ⊢ <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  rw [Real.cos_add, Real.sin_add]
  constructor
  · push_cast; exact (fin _ _ _ _ _ _ f1 f2 c1 s2).1
  · push_cast; exact (fin _ _ _ _ _ _ f3 f4 s1 c2).2

/-- the angle `T j` -/
theorem ang_eq (T j : ℕ) : ang T j = T * j % 2 ^ 62 := by
  unfold ang
  rw [UInt64.toNat_mul]
  simp only [Nat.toUInt64, UInt64.toNat_ofNat']
  rw [← Nat.mul_mod, Nat.mod_mod_of_dvd _ (by norm_num)]; norm_num
theorem cs_ang (T j : ℕ) : |((cs tab (ang T j)).1 : ℝ) / 2 ^ 30 - Real.cos (2 * Real.pi * (T * j) / 2 ^ 62)| ≤ 6 / 2 ^ 30 ∧
    |((cs tab (ang T j)).2 : ℝ) / 2 ^ 30 - Real.sin (2 * Real.pi * (T * j) / 2 ^ 62)| ≤ 6 / 2 ^ 30 := by
  have h := cs_near (t := ang T j) (by rw [ang_eq]; exact Nat.mod_lt _ (by norm_num))
  have e : 2 * Real.pi * ((T : ℝ) * j) / 2 ^ 62 = 2 * Real.pi * (ang T j : ℕ) / 2 ^ 62 + ((T * j / 2 ^ 62 : ℕ) : ℝ) * (2 * Real.pi) := by
    have : ((T * j : ℕ) : ℝ) = 2 ^ 62 * ((T * j / 2 ^ 62 : ℕ) : ℝ) + (ang T j : ℕ) := by rw [ang_eq]; exact_mod_cast (Nat.div_add_mod (T * j) (2 ^ 62)).symm
    push_cast at this; rw [this]; ring
  rw [e, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]; exact h
end SigmaFifteen.Bes
