import Solutions.Sigma14R.RM
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
/-! From the packed blocks to all distances from `52` on. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace SigmaFourteen.Rotlat
open Finset PartB

def Wv.n (w : Wv) : ℕ := Int.natAbs w.P + Int.natAbs w.Q
theorem Wv.n_eq (w : Wv) : (w.n : ℝ) = |(w.P : ℝ)| + |(w.Q : ℝ)| := by
  unfold Wv.n; push_cast [Nat.cast_natAbs]; rfl
/-- the value of a wave with integer amplitudes -/
noncomputable def Wv.g (w : Wv) (φ : ℝ) : ℝ := w.P * Real.cos φ + w.Q * Real.sin φ

noncomputable def Wv.run (w : Wv) (u : ℕ) : ℤ := high (w.e :: w.lo) w.hi u w.P (-w.Q)
noncomputable def rowsum (l : List Wv) (u : ℕ) : ℤ := @List.rec Wv (fun _ => ℤ) 0 (fun w _ ih => ih + w.run u) l
/-- the same sum with an evaluated accumulator -/
noncomputable def rowsumF (l : List Wv) (u : ℕ) : ℤ → ℤ := @List.rec Wv (fun _ => ℤ → ℤ) (fun s => s) (fun w _ ih s => fz ih (s + w.run u)) l
theorem rowsumF_eq (u : ℕ) : ∀ (l : List Wv) (s : ℤ), rowsumF l u s = rowsum l u + s
  | [], s => by change s = 0 + s; ring
  | w :: l, s => by
    have e : rowsumF (w :: l) u s = fz (rowsumF l u) (s + w.run u) := rfl
    have e' : rowsum (w :: l) u = rowsum l u + w.run u := rfl
    rw [e, fz_eq, rowsumF_eq u l, e']; ring
def nsum (f : Wv → ℕ) (l : List Wv) : ℕ := @List.rec Wv (fun _ => ℕ) 0 (fun w _ ih => Nat.add ih (f w)) l
noncomputable def gsum (l : List Wv) (r : ℝ) : ℝ := (l.map fun w => w.g (omq w.q * r)).sum

theorem run_sound {w : Wv} (h : w.OK) {u : ℕ} (hu : u < 128) :
    ∃ f : ℕ → ℤ, w.run u = ∑ j ∈ range 512, f j * (2 ^ 672) ^ j ∧ ∀ j < 512, |(f j : ℝ) / 2 ^ 640 - w.g (omq w.q * (((512 * u + j : ℕ) : ℝ) / 128))| ≤ (w.n : ℝ) / 2 ^ 17 := by
  set ζ := Complex.exp (thq w.q * Complex.I) with hζ
  have hz : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have p0 : Pk (2 ^ 672) 1 w.P (-w.Q) 1 (fun j => cx 1 w.P (-w.Q) * ζ ^ j) (w.n) 1 := by
    refine ⟨fun _ => w.P, fun _ => -w.Q, by simp, by simp, fun j hj => ?_⟩
    have j0 : j = 0 := by omega
    subst j0
    simp only [pow_zero, mul_one, sub_self, norm_zero, mul_zero, le_refl, and_true]
    refine (cx_norm _ _).trans (le_of_eq ?_)
    rw [w.n_eq]; push_cast; simp
  obtain ⟨S', f, g, h1, _, h3⟩ := high_sound (ζ := ζ) (δ := 1 / 2 ^ 22) hz (by norm_num) h.o1 w.hi 9 u _ _ 1 _ 1 le_rfl (by rw [h.l2]; exact hu) h.o2 p0
  rw [h.l1] at h1 h3; rw [h.l2] at h3
  refine ⟨f, h1, fun j hj => ?_⟩
  have h3 := (h3 j hj).2
  have e1 : (1:ℝ) * (2 ^ 40) ^ (7 + 9) = 2 ^ 640 := by rw [one_mul, ← pow_mul]
  rw [e1] at h3
  have re : (cx (2 ^ 640) (f j) (g j) - cx 1 w.P (-w.Q) * ζ ^ (2 ^ 9 * u + j)).re = (f j : ℝ) / 2 ^ 640 - w.g (omq w.q * (((512 * u + j : ℕ) : ℝ) / 128)) := by
    have z : ζ ^ (2 ^ 9 * u + j) = Complex.exp (((omq w.q * (((512 * u + j : ℕ) : ℝ) / 128) : ℝ) : ℂ) * Complex.I) := by
      rw [hζ, ← Complex.exp_nat_mul]; congr 1; unfold thq; push_cast; ring
    rw [z, Complex.sub_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp only [cx, Wv.g]; push_cast; ring
  rw [← re]
  refine (Complex.abs_re_le_norm _).trans (h3.trans ?_)
  have : ((1:ℝ) * (1 + 1 / 2 ^ 22) ^ (7 + 9) - 1) ≤ 1 / 2 ^ 17 := by norm_num
  calc _ ≤ (w.n : ℝ) * (1 / 2 ^ 17) := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    _ = _ := by ring

theorem rowsum_sound {u : ℕ} (hu : u < 128) : ∀ l : List Wv, (∀ w ∈ l, w.OK) →
    ∃ f : ℕ → ℤ, rowsum l u = ∑ j ∈ range 512, f j * (2 ^ 672) ^ j ∧ ∀ j < 512, |(f j : ℝ) / 2 ^ 640 - gsum l (((512 * u + j : ℕ) : ℝ) / 128)| ≤ (nsum Wv.n l : ℝ) / 2 ^ 17 ∧ |gsum l (((512 * u + j : ℕ) : ℝ) / 128)| ≤ (nsum Wv.n l : ℝ)
  | [], _ => ⟨fun _ => 0, by simp [rowsum], fun j _ => by simp [gsum, nsum]⟩
  | w :: l, h => by
    obtain ⟨f, f1, f2⟩ := rowsum_sound hu l fun w hw => h w (List.mem_cons_of_mem _ hw)
    obtain ⟨g, g1, g2⟩ := run_sound (h w (List.mem_cons_self ..)) hu
    refine ⟨fun j => f j + g j, ?_, fun j hj => ?_⟩
    · have : rowsum (w :: l) u = rowsum l u + w.run u := rfl
      rw [this, f1, g1, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    · have e1 : nsum Wv.n (w :: l) = nsum Wv.n l + w.n := rfl
      have e2 : ∀ r, gsum (w :: l) r = w.g (omq w.q * r) + gsum l r := fun r => by unfold gsum; rw [List.map_cons, List.sum_cons]
      obtain ⟨a1, a2⟩ := f2 j hj
      rw [e1, e2]; push_cast at a1 a2 ⊢
      have b := g2 j hj; push_cast at b
      constructor
      · have k : ∀ F G X Y N M D c : ℝ, |F / D - Y| ≤ N / c → |G / D - X| ≤ M / c → |(F + G) / D - (X + Y)| ≤ (N + M) / c := fun F G X Y N M D c h1 h2 => by
          rw [show (F + G) / D - (X + Y) = (F / D - Y) + (G / D - X) by ring, add_div]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
        exact k _ _ _ _ _ _ _ _ a1 b
      · refine (abs_add_le _ _).trans ?_
        have : ∀ φ, |w.g φ| ≤ w.n := fun φ => by
          rw [w.n_eq]; unfold Wv.g
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
          · exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
          · exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
        linarith [this (omq w.q * ((512 * u + j) / 128))]

def oh2 (n : ℕ) : ℕ := Nat.mul (Nat.div (Nat.sub (2 ^ Nat.mul 672 n) 1) (Nat.sub (2 ^ 672) 1)) (2 ^ 671)
theorem oh2_eq (n : ℕ) : oh2 n = ∑ a ∈ range n, 2 ^ 671 * (2 ^ 672) ^ a := by
  have g := Nat.geomSum_eq (m := 2 ^ 672) (Nat.one_lt_two_pow (by norm_num) |> fun h => h) n
  rw [← mul_sum, g, ← pow_mul, mul_comm]; rfl

theorem dig2 {R n a : ℕ} {f : ℕ → ℕ} (hR : R = ∑ a ∈ range n, f a * (2 ^ 672) ^ a) (ha : a < n) (hf : ∀ a, f a < 2 ^ 672) :
    Nat.land (Nat.shiftRight R (Nat.mul 672 a)) (Nat.sub (2 ^ 672) 1) = f a := by
  have e1 : ∀ x, Nat.land x (Nat.sub (2 ^ 672) 1) = x % 2 ^ 672 := fun x => Nat.and_two_pow_sub_one_eq_mod x 672
  have e2 : Nat.shiftRight R (Nat.mul 672 a) = R / (2 ^ 672) ^ a := by rw [← pow_mul]; exact Nat.shiftRight_eq_div_pow _ _
  rw [e1, e2, hR]
  exact digit_sum (Nat.two_pow_pos 672) f n a ha fun n _ => hf n

noncomputable def blkok (l : List Wv) (κ E u : ℕ) : Bool :=
  force (fun R => allB 512 fun j => (fun x => Nat.ble (Nat.mul 128 (Nat.mul x x)) (Nat.mul (Nat.mul κ κ) (Nat.add (Nat.mul 512 u) j)))
    (Nat.sub (Nat.add (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight R (Nat.mul 672 j)) (Nat.sub (2 ^ 672) 1)) 640) 1) E) 2147483648)) (Int.toNat (rowsumF l u 0 + oh2 512))

theorem lane_bd {f : ℤ} {L m E x κ J : ℕ} (hL : (L : ℤ) = f + 2 ^ 671) (hm : m = Nat.shiftRight L 640) (hx : m + 1 + E ≤ x + 2147483648) (h : 128 * (x * x) ≤ κ * κ * J) : (f : ℝ) / 2 ^ 640 + E ≤ κ * √((J : ℝ) / 128) := by
  have h1 : L < (m + 1) * 2 ^ 640 := by
    rw [hm, show Nat.shiftRight L 640 = L / 2 ^ 640 from Nat.shiftRight_eq_div_pow _ _]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 640)).1 (Nat.lt_succ_self _)
  have h1 : (L : ℝ) < (m + 1) * 2 ^ 640 := by exact_mod_cast h1
  have hL : (L : ℝ) = f + 2 ^ 671 := by exact_mod_cast hL
  have h2 : (f : ℝ) / 2 ^ 640 ≤ m + 1 - 2147483648 := by
    rw [div_le_iff₀ (by positivity)]
    have : (2:ℝ) ^ 671 = 2147483648 * 2 ^ 640 := by rw [show (671:ℕ) = 31 + 640 from rfl, pow_add]; norm_num
    rw [this] at hL; linarith
  have h3 : (m : ℝ) + 1 + E - 2147483648 ≤ x := by
    have : (m : ℝ) + 1 + E ≤ x + 2147483648 := by exact_mod_cast hx
    linarith
  have h4 : (x : ℝ) ≤ κ * √((J : ℝ) / 128) := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : (128 * (x * x) : ℝ) ≤ κ * κ * J := by exact_mod_cast h
    linarith
  linarith

theorem blkok_sound {l : List Wv} (hl : ∀ w ∈ l, w.OK) {κ E u : ℕ} (hn : nsum Wv.n l ≤ 1000000000) (hu : u < 128) (h : blkok l κ E u = true) :
    ∀ j < 512, gsum l (((512 * u + j : ℕ) : ℝ) / 128) + E ≤ κ * √(((512 * u + j : ℕ) : ℝ) / 128) + nsum Wv.n l / 2 ^ 17 := by
  intro j hj
  obtain ⟨f, f1, f2⟩ := rowsum_sound hu l hl
  have hn' : (nsum Wv.n l : ℝ) ≤ 1000000000 := by exact_mod_cast hn
  have n0 : (0:ℝ) ≤ nsum Wv.n l := Nat.cast_nonneg _
  have fb : ∀ j < 512, |f j| < 2 ^ 671 := fun j hj => by
    obtain ⟨a1, a2⟩ := f2 j hj
    have : |(f j : ℝ) / 2 ^ 640| ≤ 2000000000 := by
      have := abs_add_le ((f j : ℝ) / 2 ^ 640 - gsum l (((512 * u + j : ℕ) : ℝ) / 128)) (gsum l (((512 * u + j : ℕ) : ℝ) / 128))
      rw [sub_add_cancel] at this
      have : (nsum Wv.n l : ℝ) / 2 ^ 17 ≤ nsum Wv.n l := div_le_self n0 (by norm_num)
      linarith
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 640), div_le_iff₀ (by positivity)] at this
    have k : |(f j : ℝ)| < 2 ^ 671 := lt_of_le_of_lt this (by rw [show (671:ℕ) = 31 + 640 from rfl, pow_add]; gcongr; norm_num)
    exact_mod_cast k
  set F : ℕ → ℕ := fun j => if j < 512 then (f j + 2 ^ 671).toNat else 0
  have Fe : ∀ j < 512, ((F j : ℕ) : ℤ) = f j + 2 ^ 671 := fun j hj => by
    simp only [F, if_pos hj]; rw [Int.toNat_of_nonneg]; have := abs_lt.1 (fb j hj); linarith [this.1]
  have Fl : ∀ j, F j < 2 ^ 672 := fun j => by
    by_cases c : j < 512
    · have := Fe j c; have b := abs_lt.1 (fb j c)
      have : ((F j : ℕ) : ℤ) < 2 ^ 672 := by rw [this, pow_succ (2:ℤ) 671]; linarith [b.2]
      exact_mod_cast this
    · simp only [F, if_neg c]; exact Nat.two_pow_pos 672
  have hR : Int.toNat (rowsum l u + oh2 512) = ∑ j ∈ range 512, F j * (2 ^ 672) ^ j := by
    have : rowsum l u + oh2 512 = ((∑ j ∈ range 512, F j * (2 ^ 672) ^ j : ℕ) : ℤ) := by
      rw [f1, oh2_eq, Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [Nat.cast_mul, Nat.cast_mul, Fe j (mem_range.1 hj), Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]; ring
    rw [this, Int.toNat_natCast]
  unfold blkok at h; rw [force_eq, rowsumF_eq, add_zero] at h
  have h := allB_iff h j hj
  simp only at h
  rw [dig2 hR hj Fl] at h
  have h := lane_bd (Fe j hj) rfl (Nat.le_add_of_sub_le le_rfl) (Nat.le_of_ble_eq_true h)
  have a1 := (abs_le.1 (f2 j hj).1).1
  have e : Nat.add (Nat.mul 512 u) j = 512 * u + j := rfl
  rw [e] at h
  linarith

/-! ### Between the nodes -/

noncomputable def Fr (l : List Wv) (r : ℝ) : ℝ := (l.map fun w => 3 * (w.c : ℝ) * J (omq w.q * r)).sum

/-- the error of a wave, in units `10^-6` -/
def Wv.err (w : Wv) : ℕ := 2000000 + 4250 * (Int.natAbs w.P + 1) + 101 * (w.n * w.q) + 8 * w.n
def Wv.a (w : Wv) : ℕ := Int.natAbs w.P + 1

theorem Wv.OK.A_le {w : Wv} (h : w.OK) : |3 * (w.c : ℝ) / √(omq w.q)| * (5638146295 / 10 ^ 10) ≤ w.a := by
  have := h.hP
  have e : ((w.a : ℕ) : ℝ) = |(w.P : ℝ)| + 1 := by unfold Wv.a; push_cast [Nat.cast_natAbs]; rfl
  rw [e]
  have t := abs_add_le (3 * (w.c : ℝ) / √(omq w.q) * (5638146295 / 10 ^ 10) - (w.P : ℝ)) (w.P : ℝ)
  rw [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 5638146295 / 10 ^ 10)] at t
  linarith

theorem omq_188 {q : ℕ} (hq : 1 ≤ q) {r : ℝ} (hr : 52 ≤ r) : 188 ≤ omq q * r := by
  have : (36275 / 10000 : ℝ) ≤ omq q := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (omq_pos hq).le ?_
    rw [omq_sq]
    have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    have := pi_sq_bd.1
    nlinarith
  nlinarith

theorem amp_J {w : Wv} (h : w.OK) {r : ℝ} (hr : 0 < r) : √r * (3 * (w.c : ℝ) * J (omq w.q * r)) = 3 * (w.c : ℝ) / √(omq w.q) * (√(omq w.q * r) * J (omq w.q * r)) := by
  have o := omq_pos h.q1
  rw [Real.sqrt_mul o.le]; have := Real.sqrt_pos.2 o; field_simp

theorem wave_interp {w : Wv} (h : w.OK) {r0 s : ℝ} (hr : 52 ≤ r0) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    √(r0 + s / 128) * (3 * (w.c : ℝ) * J (omq w.q * (r0 + s / 128))) ≤ (1 - s) * w.g (omq w.q * r0) + s * w.g (omq w.q * (r0 + 1 / 128)) + w.err / 10 ^ 6 - w.n / 2 ^ 17 := by
  set r := r0 + s / 128 with hrd
  have r52 : 52 ≤ r := by rw [hrd]; linarith [div_nonneg s0 (by norm_num : (0:ℝ) ≤ 128)]
  rw [amp_J h (by linarith)]
  set A : ℝ := 3 * (w.c : ℝ) / √(omq w.q)
  set z := omq w.q * r with hz
  have j := abs_le.1 (J_phase (omq_188 h.q1 r52))
  have hA := h.A_le
  have t1 : A * (√z * J z) ≤ A * (5638146295 / 10 ^ 10 * Real.cos z + 5645659640 / 10 ^ 10 * Real.sin z) + |A| * (2125 / 10 ^ 6) := by
    have : A * (√z * J z) - A * (5638146295 / 10 ^ 10 * Real.cos z + 5645659640 / 10 ^ 10 * Real.sin z) ≤ |A| * (2125 / 10 ^ 6) := by
      rw [← mul_sub]; refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (J_phase (omq_188 h.q1 r52)) (abs_nonneg _)
    linarith
  have t2 : A * (5638146295 / 10 ^ 10 * Real.cos z + 5645659640 / 10 ^ 10 * Real.sin z) ≤ w.g z + 2 := by
    have e : A * (5638146295 / 10 ^ 10 * Real.cos z + 5645659640 / 10 ^ 10 * Real.sin z) - w.g z = (A * (5638146295 / 10 ^ 10) - w.P) * Real.cos z + (A * (5645659640 / 10 ^ 10) - w.Q) * Real.sin z := by unfold Wv.g; ring
    have a1 : (A * (5638146295 / 10 ^ 10) - w.P) * Real.cos z ≤ 1 := by
      refine (le_abs_self _).trans ?_; rw [abs_mul]; exact mul_le_one₀ h.hP (abs_nonneg _) (Real.abs_cos_le_one _)
    have a2 : (A * (5645659640 / 10 ^ 10) - w.Q) * Real.sin z ≤ 1 := by
      refine (le_abs_self _).trans ?_; rw [abs_mul]; exact mul_le_one₀ h.hQ (abs_nonneg _) (Real.abs_sin_le_one _)
    linarith
  have t3 : w.g z ≤ (1 - s) * w.g (omq w.q * r0) + s * w.g (omq w.q * (r0 + 1 / 128)) + w.n * (omq w.q / 128) ^ 2 / 8 := by
    have i1 := interp_abs (omq w.q * r0) (omq w.q / 128) s s0 s1
    have i2 := interp_abs (omq w.q * r0 - Real.pi / 2) (omq w.q / 128) s s0 s1
    have sc : ∀ x, Real.cos (x - Real.pi / 2) = Real.sin x := Real.cos_sub_pi_div_two
    rw [show omq w.q * r0 - Real.pi / 2 + omq w.q / 128 = omq w.q * r0 + omq w.q / 128 - Real.pi / 2 by ring, show omq w.q * r0 - Real.pi / 2 + omq w.q / 128 * s = omq w.q * r0 + omq w.q / 128 * s - Real.pi / 2 by ring, sc, sc, sc] at i2
    have e1 : omq w.q * r0 + omq w.q / 128 = omq w.q * (r0 + 1 / 128) := by ring
    have e2 : omq w.q * r0 + omq w.q / 128 * s = z := by rw [hz, hrd]; ring
    rw [e1, e2] at i1 i2
    have b : ∀ p X e : ℝ, |X| ≤ e → -(p * X) ≤ |p| * e := fun p X e hX => by
      refine (neg_le_abs _).trans ?_; rw [abs_mul]; exact mul_le_mul_of_nonneg_left hX (abs_nonneg _)
    have b1 := b w.P _ _ i1; have b2 := b w.Q _ _ i2
    rw [w.n_eq]; unfold Wv.g; linarith
  have t4 : (w.n : ℝ) * (omq w.q / 128) ^ 2 / 8 ≤ 101 * (w.n * w.q) / 10 ^ 6 := by
    rw [div_pow, omq_sq]
    have := pi_sq_bd.2
    have nn : (0:ℝ) ≤ w.n * w.q := by positivity
    have : (w.n : ℝ) * (4 * Real.pi ^ 2 * w.q / 3 / 128 ^ 2) / 8 = (w.n * w.q) * Real.pi ^ 2 / 98304 := by ring
    rw [this, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  have t5 : |A| * (2125 / 10 ^ 6) ≤ 4250 * (w.a : ℝ) / 10 ^ 6 := by
    have := abs_nonneg A
    have : |A| ≤ 2 * w.a := by linarith
    linarith
  have t6 : ((w.err : ℕ) : ℝ) / 10 ^ 6 = 2 + 4250 * (w.a : ℝ) / 10 ^ 6 + 101 * (w.n * w.q) / 10 ^ 6 + 8 * w.n / 10 ^ 6 := by
    unfold Wv.err Wv.a; push_cast; ring
  have n0 : (0:ℝ) ≤ w.n := Nat.cast_nonneg _
  rw [t6]
  have : (w.n : ℝ) / 2 ^ 17 ≤ 8 * w.n / 10 ^ 6 := by rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
  linarith

theorem sum_interp {r0 s : ℝ} (hr : 52 ≤ r0) (s0 : 0 ≤ s) (s1 : s ≤ 1) : ∀ l : List Wv, (∀ w ∈ l, w.OK) →
    √(r0 + s / 128) * Fr l (r0 + s / 128) ≤ (1 - s) * gsum l r0 + s * gsum l (r0 + 1 / 128) + nsum Wv.err l / 10 ^ 6 - nsum Wv.n l / 2 ^ 17
  | [], _ => by simp [Fr, gsum, nsum]
  | w :: l, h => by
    have ih := sum_interp hr s0 s1 l fun w hw => h w (List.mem_cons_of_mem _ hw)
    have h0 := wave_interp (h w (List.mem_cons_self ..)) hr s0 s1
    have e1 : ∀ f, nsum f (w :: l) = nsum f l + f w := fun f => rfl
    have e2 : ∀ r, gsum (w :: l) r = w.g (omq w.q * r) + gsum l r := fun r => by unfold gsum; rw [List.map_cons, List.sum_cons]
    have e3 : ∀ r, Fr (w :: l) r = 3 * (w.c : ℝ) * J (omq w.q * r) + Fr l r := fun r => by unfold Fr; rw [List.map_cons, List.sum_cons]
    rw [e1, e1, e2, e2, e3]; push_cast
    rw [mul_add, add_div, add_div]; linarith

theorem far_sum {r : ℝ} (hr : 52 ≤ r) : ∀ l : List Wv, (∀ w ∈ l, w.OK) → √r * Fr l r ≤ 14163 / 10000 * nsum Wv.a l
  | [], _ => by simp [Fr, nsum]
  | w :: l, h => by
    have ih := far_sum hr l fun w hw => h w (List.mem_cons_of_mem _ hw)
    have h0 := h w (List.mem_cons_self ..)
    have e1 : nsum Wv.a (w :: l) = nsum Wv.a l + w.a := rfl
    have e3 : Fr (w :: l) r = 3 * (w.c : ℝ) * J (omq w.q * r) + Fr l r := by unfold Fr; rw [List.map_cons, List.sum_cons]
    have k : √r * (3 * (w.c : ℝ) * J (omq w.q * r)) ≤ 14163 / 10000 * w.a := by
      rw [amp_J h0 (by linarith)]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (J_amp (omq_188 h0.q1 hr)) (abs_nonneg _)).trans ?_
      have := h0.A_le; have := abs_nonneg (3 * (w.c : ℝ) / √(omq w.q))
      linarith
    rw [e1, e3, mul_add]; push_cast; linarith

/-- **the sum of the waves at every distance from `52` on** -/
theorem F_le {l : List Wv} (hl : ∀ w ∈ l, w.OK) {κ E : ℕ} (hn : nsum Wv.n l ≤ 1000000000) (hE : nsum Wv.err l ≤ E * 1000000) (hf : 14163 * nsum Wv.a l ≤ 170000 * κ)
    (hb : ∀ u < 60, blkok l κ E (u + 13) = true) {r : ℝ} (hr : 52 ≤ r) : Fr l r ≤ κ := by
  have r0 : 0 < √r := Real.sqrt_pos.2 (by linarith)
  have k0 : (0:ℝ) ≤ κ := Nat.cast_nonneg κ
  suffices h : √r * Fr l r ≤ √r * κ from le_of_mul_le_mul_left h r0
  rcases le_or_gt 289 r with c | c
  · have h1 := far_sum hr l hl
    have h2 : (17:ℝ) ≤ √r := by rw [show (17:ℝ) = √(17 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]; exact Real.sqrt_le_sqrt (by linarith)
    have hf : (14163 * nsum Wv.a l : ℝ) ≤ 170000 * κ := by exact_mod_cast hf
    nlinarith
  · have node : ∀ i : ℕ, 6656 ≤ i → i < 37376 → gsum l ((i : ℝ) / 128) + E ≤ κ * √((i : ℝ) / 128) + nsum Wv.n l / 2 ^ 17 := fun i h1 h2 => by
      have := blkok_sound hl hn (by omega) (hb (i / 512 - 13) (by omega)) (i % 512) (Nat.mod_lt _ (by norm_num))
      rwa [show 512 * (i / 512 - 13 + 13) + i % 512 = i by omega] at this
    have p : 0 ≤ 128 * r := by linarith
    set i := ⌊128 * r⌋₊
    have i1 : (i : ℝ) ≤ 128 * r := Nat.floor_le p
    have i2 : 128 * r < i + 1 := Nat.lt_floor_add_one _
    have i3 : 6656 ≤ i := Nat.le_floor (by push_cast; linarith)
    have i4 : i < 36992 := (Nat.floor_lt p).2 (by push_cast; linarith)
    have n1 := node i i3 (by omega); have n2 := node (i + 1) (by omega) (by omega)
    set s := 128 * r - i with hs
    have s0 : 0 ≤ s := by linarith
    have s1 : s ≤ 1 := by linarith
    have i3' : (6656:ℝ) ≤ i := by exact_mod_cast i3
    have q := sum_interp (r0 := (i:ℝ) / 128) (s := s) (by linarith) s0 s1 l hl
    rw [show (i:ℝ) / 128 + s / 128 = r by rw [hs]; ring, show (i:ℝ) / 128 + 1 / 128 = ((i + 1 : ℕ) : ℝ) / 128 by push_cast; ring] at q
    have con := Real.strictConcaveOn_sqrt.concaveOn.2 (show (i:ℝ) / 128 ∈ Set.Ici 0 from by simp only [Set.mem_Ici]; positivity) (show ((i + 1 : ℕ) : ℝ) / 128 ∈ Set.Ici 0 from by simp only [Set.mem_Ici]; positivity) (sub_nonneg.2 s1) s0 (by ring)
    simp only [smul_eq_mul] at con
    rw [show (1 - s) * ((i:ℝ) / 128) + s * (((i + 1 : ℕ) : ℝ) / 128) = r by rw [hs]; push_cast; ring] at con
    have hE : (nsum Wv.err l : ℝ) ≤ E * 1000000 := by exact_mod_cast hE
    have m1 := mul_le_mul_of_nonneg_left n1 (sub_nonneg.2 s1)
    have m2 := mul_le_mul_of_nonneg_left n2 s0
    have m3 := mul_le_mul_of_nonneg_left con k0
    have hE' : (nsum Wv.err l : ℝ) / 10 ^ 6 ≤ E := by rw [div_le_iff₀ (by norm_num)]; linarith
    nlinarith

end SigmaFourteen.Rotlat
