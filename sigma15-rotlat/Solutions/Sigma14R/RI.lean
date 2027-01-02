import Solutions.Sigma14R.RH
import Solutions.Sigma14.PartB23
/-! A trigonometric polynomial on a grid: whole rows are packed into one integer. Kernel checks and their meaning. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace SigmaFourteen.Rotlat
open Finset PartB

/-! ### The table of cosines -/

/-- `cos (π t / 2048) = cos (π (fo t) / 2048)`, `fo t ≤ 2048` -/
def fo (t : ℕ) : ℕ := Nat.sub (Nat.mod t 4096) (Nat.sub (Nat.mod t 4096) (Nat.sub 4096 (Nat.mod t 4096)))
def ci0 (TB j : ℕ) : ℤ := (Nat.land (Nat.shiftRight TB (Nat.mul 32 j)) 4294967295 : ℤ) - 16777216
def ci (TB t : ℕ) : ℤ := ci0 TB (fo t)
def CosTab (TB : ℕ) : Prop := ∀ j ≤ 2048, |(ci0 TB j : ℝ) / 2 ^ 24 - Real.cos (Real.pi * j / 2048)| ≤ 1 / 2 ^ 23

/-- `π 2^60` -/
def P60 : ℕ := 3622009729038561421
theorem P60_near : |Real.pi - P60 / 2 ^ 60| ≤ 1 / 2 ^ 59 := by
  have h1 := Real.pi_gt_d20; have h2 := Real.pi_lt_d20
  unfold P60; rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith

noncomputable def tabok (TB : ℕ) : Bool := allB 2049 fun j => srok ((P60 * j) ^ 2) (wc ((2 ^ 71) ^ 2)) 14 (2 ^ 24) (ci0 TB j)

theorem wc_pos {m : ℕ} (hm : 0 < m) (n : ℕ) : 0 < wc m n := by unfold wc; positivity
theorem ws_pos {m : ℕ} (hm : 0 < m) (n : ℕ) : 0 < ws m n := by unfold ws; positivity

theorem rem30 : (4 : ℝ) ^ 30 / (30).factorial ≤ 1 / 2 ^ 40 := by norm_num [Nat.factorial]

theorem tabok_sound {TB : ℕ} (h : tabok TB = true) : CosTab TB := by
  intro j hj
  have h1 := sr_near (wc_pos (by positivity)) (by norm_num) ⟨7, rfl⟩ (allB_iff h j (by omega))
  rw [← cosT_sr] at h1
  set y : ℝ := ((P60 * j : ℕ) : ℝ) / ((2 ^ 71 : ℕ) : ℝ) with hy
  have hj' : (j : ℝ) ≤ 2048 := by exact_mod_cast hj
  have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have ey : y = P60 / 2 ^ 60 * j / 2048 := by rw [hy]; push_cast; ring
  have hp := P60_near
  have h2 : |y - Real.pi * j / 2048| ≤ 1 / 2 ^ 59 := by
    rw [ey, show (P60 : ℝ) / 2 ^ 60 * j / 2048 - Real.pi * j / 2048 = -((Real.pi - P60 / 2 ^ 60) * (j / 2048)) by ring, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ j / 2048)]
    have : (j : ℝ) / 2048 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hj'
    nlinarith [abs_nonneg (Real.pi - P60 / 2 ^ 60)]
  have y4 : |y| ≤ 4 := by
    have y0 : 0 ≤ y := by rw [ey]; positivity
    rw [abs_of_nonneg y0, ey]
    have : (P60 : ℝ) / 2 ^ 60 ≤ 4 := by unfold P60; norm_num
    have q : (0:ℝ) ≤ P60 / 2 ^ 60 := by positivity
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have h3 := (cos_taylor 15 y).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) y4 _) (by positivity))
  have h3 := h3.trans rem30
  have h4 := (Real.abs_cos_sub_cos_le y (Real.pi * j / 2048)).trans h2
  have h1 := abs_le.1 h1; have h3 := abs_le.1 h3; have h4 := abs_le.1 h4
  rw [show 14 + 1 = 15 from rfl] at h1
  push_cast at h1
  rw [abs_le]; constructor <;> norm_num at h1 h3 h4 ⊢ <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]

theorem ci_near {TB : ℕ} (h : CosTab TB) (t : ℕ) : |(ci TB t : ℝ) / 2 ^ 24 - Real.cos (Real.pi * t / 2048)| ≤ 1 / 2 ^ 23 := by
  have e : (t : ℝ) = 4096 * (t / 4096 : ℕ) + (t % 4096 : ℕ) := by exact_mod_cast (Nat.div_add_mod t 4096).symm
  have c : Real.cos (Real.pi * t / 2048) = Real.cos (Real.pi * (t % 4096 : ℕ) / 2048) := by
    rw [show Real.pi * t / 2048 = Real.pi * (t % 4096 : ℕ) / 2048 + (t / 4096 : ℕ) * (2 * Real.pi) by rw [e]; push_cast; ring_nf, Real.cos_add_nat_mul_two_pi]
  have hr : t % 4096 < 4096 := Nat.mod_lt _ (by norm_num)
  have f : fo t = t % 4096 - (t % 4096 - (4096 - t % 4096)) := rfl
  unfold ci; rw [c]
  rcases le_total (t % 4096) 2048 with h1 | h1
  · rw [show fo t = t % 4096 by omega]; exact h _ h1
  · rw [show fo t = 4096 - t % 4096 by omega]
    have := h (4096 - t % 4096) (by omega)
    rwa [Nat.cast_sub hr.le, show Real.pi * ((4096 : ℕ) - (t % 4096 : ℕ) : ℝ) / 2048 = 2 * Real.pi - Real.pi * (t % 4096 : ℕ) / 2048 by push_cast; ring, Real.cos_two_pi_sub] at this

theorem ci_abs {TB : ℕ} (h : CosTab TB) (t : ℕ) : |(ci TB t : ℝ)| ≤ 2 ^ 25 := by
  have h1 := abs_le.1 (ci_near h t); have h2 := abs_le.1 (Real.abs_cos_le_one (Real.pi * t / 2048))
  rw [abs_le]; constructor
  · have : (-2 : ℝ) ≤ (ci TB t : ℝ) / 2 ^ 24 := by norm_num at h1 ⊢; linarith [h1.1, h2.1]
    rw [le_div_iff₀ (by positivity)] at this; linarith
  · have : (ci TB t : ℝ) / 2 ^ 24 ≤ 2 := by norm_num at h1 ⊢; linarith [h1.2, h2.2]
    rw [div_le_iff₀ (by positivity)] at this; linarith

/-! ### Rows -/

/-- the values `cos (2 π m a / 2048)`, `a < 1026`, packed -/
def vz (TB m n : ℕ) : ℤ := @Nat.rec (fun _ => ℤ) 0 (fun a ih => ih + ci TB (Nat.mul (Nat.mul 2 m) a) * ((2 ^ Nat.mul 80 a : ℕ) : ℤ)) n
theorem vz_eq (TB m n : ℕ) : vz TB m n = ∑ a ∈ range n, ci TB (2 * m * a) * (2 ^ 80) ^ a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    change vz TB m n + ci TB (2 * m * n) * ((2 ^ (80 * n) : ℕ) : ℤ) = _
    rw [Nat.cast_pow, pow_mul]; rfl

/-- an orbit `(m, k)` with coefficient `c` and the packed rows of its three waves -/
structure Orb where
  m : ℕ
  k : ℕ
  c : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ

structure Orb.OK (TB : ℕ) (o : Orb) : Prop where
  le : o.k ≤ o.m
  h1 : o.v1 = vz TB o.m 1026
  h2 : o.v2 = vz TB (o.m + o.k) 1026
  h3 : o.v3 = vz TB o.k 1026

def orow (TB b : ℕ) (o : Orb) : ℤ :=
  o.c * (ci TB (Nat.mul (Nat.add o.m (Nat.mul 2 o.k)) b) * o.v1 + ci TB (Nat.mul (Nat.sub o.m o.k) b) * o.v2 + ci TB (Nat.mul (Nat.add (Nat.mul 2 o.m) o.k) b) * o.v3)
def rowT (TB b : ℕ) (l : List Orb) : ℤ := @List.rec Orb (fun _ => ℤ) 0 (fun o _ ih => ih + orow TB b o) l
def sumc (l : List Orb) : ℕ := @List.rec Orb (fun _ => ℕ) 0 (fun o _ ih => Nat.add ih (Int.natAbs o.c)) l
def sumq (l : List Orb) : ℕ := @List.rec Orb (fun _ => ℕ) 0 (fun o _ ih => Nat.add ih (Nat.mul (Int.natAbs o.c) (o.m * o.m + o.m * o.k + o.k * o.k))) l

/-- the exact value at the node `(a, b)`, times `2^48` -/
def ov (TB a b : ℕ) (o : Orb) : ℤ :=
  o.c * (ci TB ((o.m + 2 * o.k) * b) * ci TB (2 * o.m * a) + ci TB ((o.m - o.k) * b) * ci TB (2 * (o.m + o.k) * a) + ci TB ((2 * o.m + o.k) * b) * ci TB (2 * o.k * a))
def lv (TB a b : ℕ) (l : List Orb) : ℤ := (l.map (ov TB a b)).sum

theorem rowT_eq {TB b : ℕ} : ∀ {l : List Orb}, (∀ o ∈ l, o.OK TB) → rowT TB b l = ∑ a ∈ range 1026, lv TB a b l * (2 ^ 80) ^ a
  | [], _ => by simp [rowT, lv]
  | o :: l, h => by
    have h0 := h o (List.mem_cons_self ..)
    have ih := rowT_eq (b := b) (l := l) fun o ho => h o (List.mem_cons_of_mem _ ho)
    have e : rowT TB b (o :: l) = rowT TB b l + orow TB b o := rfl
    rw [e, ih]
    have : ∀ a, lv TB a b (o :: l) = lv TB a b l + ov TB a b o := fun a => by unfold lv; rw [List.map_cons, List.sum_cons, add_comm]
    simp only [this, add_mul, sum_add_distrib]
    congr 1
    change o.c * (ci TB ((o.m + 2 * o.k) * b) * o.v1 + ci TB ((o.m - o.k) * b) * o.v2 + ci TB ((2 * o.m + o.k) * b) * o.v3) = _
    rw [h0.h1, h0.h2, h0.h3, vz_eq, vz_eq, vz_eq, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    unfold ov; ring

theorem abs_ov {TB : ℕ} (h : CosTab TB) (a b : ℕ) (o : Orb) : |(ov TB a b o : ℝ)| ≤ 3 * 2 ^ 50 * (Int.natAbs o.c : ℕ) := by
  have p : ∀ s t, |(ci TB s : ℝ) * ci TB t| ≤ 2 ^ 50 := fun s t => by
    rw [abs_mul]; calc _ ≤ (2:ℝ) ^ 25 * 2 ^ 25 := mul_le_mul (ci_abs h s) (ci_abs h t) (abs_nonneg _) (by positivity)
      _ = 2 ^ 50 := by norm_num
  have e : ((Int.natAbs o.c : ℕ) : ℝ) = |(o.c : ℝ)| := by rw [Nat.cast_natAbs]; push_cast; rfl
  unfold ov; push_cast; rw [e, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  linarith [p ((o.m + 2 * o.k) * b) (2 * o.m * a), p ((o.m - o.k) * b) (2 * (o.m + o.k) * a), p ((2 * o.m + o.k) * b) (2 * o.k * a)]

theorem abs_lv {TB : ℕ} (h : CosTab TB) (a b : ℕ) : ∀ l : List Orb, |(lv TB a b l : ℝ)| ≤ 3 * 2 ^ 50 * sumc l
  | [] => by simp [lv, sumc]
  | o :: l => by
    have ih := abs_lv h a b l
    have e : sumc (o :: l) = sumc l + Int.natAbs o.c := rfl
    have e' : lv TB a b (o :: l) = ov TB a b o + lv TB a b l := by unfold lv; rw [List.map_cons, List.sum_cons]
    rw [e, e']; push_cast
    have := abs_ov h a b o
    push_cast at this
    exact (abs_add_le _ _).trans (by linarith)

/-- evaluates `R` before `f` is unfolded -/
def force (f : ℕ → Bool) (R : ℕ) : Bool := @Nat.rec (fun _ => Bool) (f 0) (fun n _ => f (Nat.succ n)) R
theorem force_eq (f : ℕ → Bool) (R : ℕ) : force f R = f R := by cases R <;> rfl

/-- `2^79` in every lane -/
def ohn (n : ℕ) : ℕ := Nat.mul (Nat.div (Nat.sub (2 ^ Nat.mul 80 n) 1) (Nat.sub (2 ^ 80) 1)) (2 ^ 79)
theorem ohn_eq (n : ℕ) : ohn n = ∑ a ∈ range n, 2 ^ 79 * (2 ^ 80) ^ a := by
  have g := Nat.geomSum_eq (m := 2 ^ 80) (by norm_num) n
  rw [← mul_sum, g, ← pow_mul, mul_comm]; rfl

/-- lane `a` of 24 bits: `0`, or `1` more than the bound -/
def ul (u a : ℕ) : ℕ := Nat.land (Nat.shiftRight u (Nat.mul 24 a)) 16777215
/-- the row `b` of the polynomial is above the bounds -/
noncomputable def rowP (TB : ℕ) (l : List Orb) (p0 e u b : ℕ) : Bool :=
  force (fun R => allB 1026 fun a => or' (Nat.beq (ul u a) 0)
    (Nat.ble (Nat.add (2 ^ 79) (Nat.mul (2 ^ 48) (Nat.add (Nat.mul 16 (ul u a)) e))) (Nat.add (Nat.land (Nat.shiftRight R (Nat.mul 80 a)) (Nat.sub (2 ^ 80) 1)) (Nat.mul (2 ^ 48) p0))))
    (Int.toNat (rowT TB b l + ohn 1026))

theorem dig_of {R n a : ℕ} {f : ℕ → ℕ} (hR : R = ∑ a ∈ range n, f a * (2 ^ 80) ^ a) (ha : a < n) (hf : ∀ a, f a < 2 ^ 80) :
    Nat.land (Nat.shiftRight R (Nat.mul 80 a)) (Nat.sub (2 ^ 80) 1) = f a := by
  have e1 : ∀ x, Nat.land x (Nat.sub (2 ^ 80) 1) = x % 2 ^ 80 := fun x => Nat.and_two_pow_sub_one_eq_mod x 80
  have e2 : Nat.shiftRight R (Nat.mul 80 a) = R / (2 ^ 80) ^ a := by rw [← pow_mul]; exact Nat.shiftRight_eq_div_pow _ _
  rw [e1, e2, hR]
  exact digit_sum (Nat.two_pow_pos 80) f n a ha fun n _ => hf n

theorem pack_nat {R : ℤ} {O n : ℕ} {t : ℕ → ℤ} {f : ℕ → ℕ} {H B : ℤ} (hR : R = ∑ a ∈ range n, t a * B ^ a) (hO : (O : ℤ) = ∑ a ∈ range n, H * B ^ a) (hf : ∀ a, (f a : ℤ) = t a + H) :
    R + O = ∑ a ∈ range n, (f a : ℤ) * B ^ a := by
  rw [hR, hO, ← sum_add_distrib]; exact sum_congr rfl fun a _ => by rw [hf]; ring

theorem chk_of {G H u e f p : ℕ} (h : Nat.ble (Nat.add G (Nat.mul H (Nat.add (Nat.mul 16 u) e))) (Nat.add f (Nat.mul H p)) = true) {t : ℝ} (ht : (f : ℝ) = t + G) (hH : 0 < H) :
    16 * (u : ℝ) + e ≤ p + t / H := by
  have h : G + H * (16 * u + e) ≤ f + H * p := Nat.le_of_ble_eq_true h
  have h : (G : ℝ) + H * (16 * u + e) ≤ f + H * p := by exact_mod_cast h
  have hH : (0:ℝ) < H := by exact_mod_cast hH
  rw [← sub_le_iff_le_add', le_div_iff₀ hH]; rw [ht] at h; nlinarith

theorem rowP_sound {TB : ℕ} (hTB : CosTab TB) {l : List Orb} (hl : ∀ o ∈ l, o.OK TB) (hs : Nat.blt (Nat.mul (3 * 2 ^ 50) (sumc l)) (2 ^ 79) = true) {p0 e u b : ℕ}
    (h : rowP TB l p0 e u b = true) : ∀ a < 1026, ul u a = 0 ∨ (16 * (ul u a : ℝ) + e ≤ p0 + (lv TB a b l : ℝ) / (2 ^ 48 : ℕ)) := by
  intro a ha
  unfold rowP at h; rw [force_eq] at h
  have h := allB_iff h a ha
  rcases or'_iff.1 h with h | h
  · exact .inl (Nat.eq_of_beq_eq_true h)
  right
  have hs : Nat.mul (3 * 2 ^ 50) (sumc l) < 2 ^ 79 := Nat.le_of_ble_eq_true hs
  have hs' : (3 * 2 ^ 50 * sumc l : ℝ) < 2 ^ 79 := by
    have := (Nat.cast_lt (α := ℝ)).2 hs
    rw [Nat.mul_eq] at this; push_cast at this; norm_num at this ⊢; exact this
  have bd : ∀ a, |lv TB a b l| < 2 ^ 79 := fun a => by have := (abs_lv hTB a b l).trans_lt hs'; exact_mod_cast this
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ a, (f a : ℤ) = lv TB a b l + 2 ^ 79 :=
    ⟨fun a => (lv TB a b l + 2 ^ 79).toNat, fun a => Int.toNat_of_nonneg (by have := abs_lt.1 (bd a); linarith)⟩
  have hf' : ∀ a, f a < 2 ^ 80 := fun a => by
    have h1 := abs_lt.1 (bd a); have h2 := hf a
    have : (f a : ℤ) < 2 ^ 80 := by rw [h2, show (2:ℤ) ^ 80 = 2 ^ 79 + 2 ^ 79 by norm_num]; linarith
    exact_mod_cast this
  have hO : ((ohn 1026 : ℕ) : ℤ) = ∑ a ∈ range 1026, (2 ^ 79 : ℤ) * (2 ^ 80) ^ a := by rw [ohn_eq]; push_cast; rfl
  have eR := pack_nat (rowT_eq (b := b) hl) hO hf
  have eR : (rowT TB b l + ohn 1026).toNat = ∑ a ∈ range 1026, f a * (2 ^ 80) ^ a := by
    rw [eR, show (∑ a ∈ range 1026, (f a : ℤ) * (2 ^ 80) ^ a) = ((∑ a ∈ range 1026, f a * (2 ^ 80) ^ a : ℕ) : ℤ) by push_cast; rfl]
    exact Int.toNat_natCast _
  rw [dig_of eR ha hf'] at h
  exact chk_of h (t := (lv TB a b l : ℝ)) (by have := congrArg (Int.cast : ℤ → ℝ) (hf a); push_cast at this ⊢; norm_num at this ⊢; exact this) (Nat.two_pow_pos 48)

/-! ### Interpolation between the nodes -/

theorem interp (σ θ w s : ℝ) (hσ : |σ| ≤ 1) (h0 : 0 ≤ s) (h1 : s ≤ 1) : σ * Real.cos (θ + w * s) ≤ (1 - s) * (σ * Real.cos θ) + s * (σ * Real.cos (θ + w)) + w ^ 2 / 8 := by
  have d1 : ∀ x : ℝ, HasDerivAt (fun x => σ * Real.cos (θ + w * x) + w ^ 2 * x ^ 2 / 2) (-(σ * w * Real.sin (θ + w * x)) + w ^ 2 * x) x := fun x => by
    have a : HasDerivAt (fun x : ℝ => θ + w * x) w x := by simpa using ((hasDerivAt_id x).const_mul w).const_add θ
    have b := ((hasDerivAt_pow 2 x).const_mul (w ^ 2)).div_const 2
    exact ((a.cos.const_mul σ).add b).congr_deriv (by push_cast; ring)
  have d2 : ∀ x : ℝ, HasDerivAt (fun x => -(σ * w * Real.sin (θ + w * x)) + w ^ 2 * x) (-(σ * w * (w * Real.cos (θ + w * x))) + w ^ 2) x := fun x => by
    have a : HasDerivAt (fun x : ℝ => θ + w * x) w x := by simpa using ((hasDerivAt_id x).const_mul w).const_add θ
    exact (((a.sin.const_mul (σ * w)).neg).add ((hasDerivAt_id x).const_mul (w ^ 2))).congr_deriv (by ring)
  have c : ConvexOn ℝ Set.univ (fun x => σ * Real.cos (θ + w * x) + w ^ 2 * x ^ 2 / 2) := by
    refine convexOn_univ_of_deriv2_nonneg (fun x => (d1 x).differentiableAt) ?_ fun x => ?_
    · rw [show deriv (fun x => σ * Real.cos (θ + w * x) + w ^ 2 * x ^ 2 / 2) = _ from funext fun x => (d1 x).deriv]
      exact fun x => (d2 x).differentiableAt
    · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
      rw [show deriv (fun x => σ * Real.cos (θ + w * x) + w ^ 2 * x ^ 2 / 2) = _ from funext fun x => (d1 x).deriv, (d2 x).deriv]
      have : |σ * Real.cos (θ + w * x)| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hσ (abs_nonneg _) (Real.abs_cos_le_one _)
      nlinarith [(abs_le.1 this).2, sq_nonneg w]
  have := c.2 (Set.mem_univ 0) (Set.mem_univ 1) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, add_zero] at this
  nlinarith [mul_nonneg (sq_nonneg w) (sq_nonneg (s - 1 / 2))]

theorem interp_abs (θ w s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : |(1 - s) * Real.cos θ + s * Real.cos (θ + w) - Real.cos (θ + w * s)| ≤ w ^ 2 / 8 := by
  have a := interp 1 θ w s (by simp) h0 h1; have b := interp (-1) θ w s (by simp) h0 h1
  rw [abs_le]; constructor <;> linarith

/-- bilinear interpolation -/
def bil (s t f00 f10 f01 f11 : ℝ) : ℝ := (1 - t) * ((1 - s) * f00 + s * f10) + t * ((1 - s) * f01 + s * f11)

theorem bil_mono {s t f00 f10 f01 f11 g00 g10 g01 g11 : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) (h1 : f00 ≤ g00) (h2 : f10 ≤ g10) (h3 : f01 ≤ g01) (h4 : f11 ≤ g11) :
    bil s t f00 f10 f01 f11 ≤ bil s t g00 g10 g01 g11 := by
  have := sub_nonneg.2 s1; have := sub_nonneg.2 t1
  unfold bil; gcongr

theorem bil_C (m n : ℤ) (a b : ℕ) {s t : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    |bil s t (C m n (a / 1024, b / 2048)) (C m n ((a + 1) / 1024, b / 2048)) (C m n (a / 1024, (b + 1) / 2048)) (C m n ((a + 1) / 1024, (b + 1) / 2048)) - C m n ((a + s) / 1024, (b + t) / 2048)|
      ≤ Real.pi ^ 2 * (4 * (m:ℝ) ^ 2 + (n:ℝ) ^ 2) / 2 ^ 25 := by
  have f := interp_abs (Real.pi * (m * (a / 1024))) (Real.pi * m / 1024) s s0 s1
  have g := interp_abs (Real.pi * (n * (b / 2048))) (Real.pi * n / 2048) t t0 t1
  unfold bil C; simp only
  rw [show Real.pi * (m * (((a:ℝ) + 1) / 1024)) = Real.pi * (m * (a / 1024)) + Real.pi * m / 1024 by ring, show Real.pi * (n * (((b:ℝ) + 1) / 2048)) = Real.pi * (n * (b / 2048)) + Real.pi * n / 2048 by ring,
    show Real.pi * (m * (((a:ℝ) + s) / 1024)) = Real.pi * (m * (a / 1024)) + Real.pi * m / 1024 * s by ring, show Real.pi * (n * (((b:ℝ) + t) / 2048)) = Real.pi * (n * (b / 2048)) + Real.pi * n / 2048 * t by ring]
  have c1 := Real.abs_cos_le_one (Real.pi * (m * (a / 1024)) + Real.pi * m / 1024 * s)
  have c2 := Real.abs_cos_le_one (Real.pi * (n * (b / 2048)))
  have c3 := Real.abs_cos_le_one (Real.pi * (n * (b / 2048)) + Real.pi * n / 2048)
  generalize Real.cos (Real.pi * (m * (a / 1024))) = f0 at *
  generalize Real.cos (Real.pi * (m * (a / 1024)) + Real.pi * m / 1024) = f1 at *
  generalize Real.cos (Real.pi * (m * (a / 1024)) + Real.pi * m / 1024 * s) = f2 at *
  generalize Real.cos (Real.pi * (n * (b / 2048))) = g0 at *
  generalize Real.cos (Real.pi * (n * (b / 2048)) + Real.pi * n / 2048) = g1 at *
  generalize Real.cos (Real.pi * (n * (b / 2048)) + Real.pi * n / 2048 * t) = g2 at *
  have c4 : |(1 - t) * g0 + t * g1| ≤ 1 := by
    have a1 := abs_le.1 c2; have a2 := abs_le.1 c3
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg t0 (by linarith [a2.1] : 0 ≤ 1 + g1), mul_nonneg t0 (by linarith [a2.2] : 0 ≤ 1 - g1), mul_nonneg (sub_nonneg.2 t1) (by linarith [a1.1] : 0 ≤ 1 + g0), mul_nonneg (sub_nonneg.2 t1) (by linarith [a1.2] : 0 ≤ 1 - g0)]
  rw [show (1 - t) * ((1 - s) * (f0 * g0) + s * (f1 * g0)) + t * ((1 - s) * (f0 * g1) + s * (f1 * g1)) - f2 * g2 =
    ((1 - s) * f0 + s * f1 - f2) * ((1 - t) * g0 + t * g1) + f2 * ((1 - t) * g0 + t * g1 - g2) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a1 := mul_le_mul f c4 (abs_nonneg _) (by positivity)
  have a2 := mul_le_mul c1 g (abs_nonneg _) (by norm_num)
  refine (add_le_add a1 a2).trans (le_of_eq ?_)
  ring
end SigmaFourteen.Rotlat
