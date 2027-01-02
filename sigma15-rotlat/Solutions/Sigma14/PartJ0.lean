import Solutions.Sigma14.PartH3
/-!
# The numeric tables of the circle sums: symmetries, trees, and the check of the angle tables

`Sym K`, `Sym (C - E)`; lemmas that carry a property of all leaves of a tree to `trGet`; a linear check of a window of angles
(rotation by one step of the grid, in units `2^-100`, compared with the 128-bit entries of the window).
-/
set_option autoImplicit false
namespace SigmaFourteen.PartJ
open PartH Complex

/-! ### Symmetries -/

theorem symK : Sym K := ⟨PartC1.K_add_lat, PartC1.K_rotL, PartC1.K_refL⟩

theorem symE (C : ℝ) : Sym (fun x => C - E x) :=
  ⟨fun x i j => congrArg (C - ·) (PartC1.E_add_lat x i j), fun x => congrArg (C - ·) (PartC1.E_rotL x), fun x => congrArg (C - ·) (PartC1.E_refL x)⟩

/-! ### Trees -/

lemma trGet_nd (l r : Tr) (id : ℕ) : trGet (Tr.nd l r) id = if id % 2 = 0 then trGet l (id / 2) else trGet r (id / 2) := by
  have e : trGet (Tr.nd l r) id = @Bool.rec (fun _ => ℕ) (trGet r (Nat.shiftRight id 1)) (trGet l (Nat.shiftRight id 1)) (Nat.beq (Nat.land id 1) 0) := rfl
  have a : Nat.land id 1 = id % 2 := Nat.and_one_is_mod id
  have b : Nat.shiftRight id 1 = id / 2 := Nat.shiftRight_eq_div_pow id 1
  rw [e, a, b]
  rcases Nat.mod_two_eq_zero_or_one id with h | h <;> rw [h] <;> rfl

/-- every leaf has the property `P` -/
inductive AllLf (P : ℕ → Prop) : Tr → Prop
  | lf {n : ℕ} (h : P n) : AllLf P (Tr.lf n)
  | nd {l r : Tr} (hl : AllLf P l) (hr : AllLf P r) : AllLf P (Tr.nd l r)

lemma AllLf.get {P : ℕ → Prop} {T : Tr} (h : AllLf P T) : ∀ id : ℕ, P (trGet T id) := by
  induction h with
  | lf h => exact fun _ => h
  | nd _ _ il ir => intro id; rw [trGet_nd]; split_ifs; exacts [il _, ir _]

/-- the leaves of a tree of depth `d` that sits at the indices `v + m * id` have the properties `P (v + m * id)` -/
inductive IxLf (P : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Tr → Prop
  | lf {n v m : ℕ} (h : P v n) : IxLf P 0 v m (Tr.lf n)
  | nd {d v m : ℕ} {l r : Tr} (hl : IxLf P d v (2 * m) l) (hr : IxLf P d (v + m) (2 * m) r) : IxLf P (d + 1) v m (Tr.nd l r)

lemma IxLf.get {P : ℕ → ℕ → Prop} {d v m : ℕ} {T : Tr} (h : IxLf P d v m T) : ∀ id < 2 ^ d, P (v + m * id) (trGet T id) := by
  induction h with
  | lf h => intro id hid; have : id = 0 := by simpa using hid
            subst this; exact h
  | @nd d v m l r _ _ il ir =>
    intro id hid
    have h2 : id / 2 < 2 ^ d := by rw [pow_succ] at hid; omega
    rw [trGet_nd]
    split_ifs with h0
    · have := il _ h2
      rwa [show v + 2 * m * (id / 2) = v + m * id by rw [mul_comm 2 m, mul_assoc]; congr 2; omega] at this
    · have := ir _ h2
      rwa [show v + m + 2 * m * (id / 2) = v + m * id by
        have e : id = 2 * (id / 2) + 1 := by omega
        conv_rhs => rw [e]
        ring] at this

/-! ### The check of a window of angles -/

noncomputable section

/-- `cos` and `sin / √3` of one step `(π/6)/2^16`, units `2^-100` -/
def cA : Nat := nat_lit 1267650600187771164497884452451
def sA : Nat := nat_lit 5847330354666712699012806
def nxC (c s : Nat) : Nat := Nat.shiftRight (Nat.sub (Nat.mul c cA) (Nat.mul (nat_lit 3) (Nat.mul s sA))) (nat_lit 100)
def nxS (c s : Nat) : Nat := Nat.shiftRight (Nat.add (Nat.mul s cA) (Nat.mul c sA)) (nat_lit 100)
def rnd (c : Nat) : Nat := Nat.shiftRight (Nat.add c (nat_lit 549755813888)) (nat_lit 40)
def entA (c s : Nat) : Nat := Nat.add (rnd c) (Nat.shiftLeft (rnd s) (nat_lit 64))
/-- the entries `l, ..., l + n` of the window `W` are the rounded states that start with `c, s`; the last state is `ce, se` -/
def wchk (W n : Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Bool)
    (fun l c s ce se => and2 (Nat.beq (tent W l) (entA c s)) (and2 (Nat.beq c ce) (Nat.beq s se)))
    (fun _ ih l c s ce se => and2 (Nat.beq (tent W l) (entA c s)) (ih (Nat.add l (nat_lit 1)) (nxC c s) (nxS c s) ce se)) n

lemma and2_iff {x y : Bool} : and2 x y = true ↔ x = true ∧ y = true := by cases x <;> cases y <;> simp [and2]

lemma nxC_eq (c s : ℕ) : nxC c s = (c * cA - 3 * (s * sA)) / 2 ^ 100 := Nat.shiftRight_eq_div_pow _ _
lemma nxS_eq (c s : ℕ) : nxS c s = (s * cA + c * sA) / 2 ^ 100 := Nat.shiftRight_eq_div_pow _ _
lemma rnd_eq (c : ℕ) : rnd c = (c + 2 ^ 39) / 2 ^ 40 := Nat.shiftRight_eq_div_pow _ _
lemma entA_eq (c s : ℕ) : entA c s = rnd c + rnd s * 2 ^ 64 := congrArg (rnd c + ·) (Nat.shiftLeft_eq _ _)

/-- the state as a complex number -/
def zst (c s : ℕ) : ℂ := ⟨(c : ℝ) / 2 ^ 100, √3 * ((s : ℝ) / 2 ^ 100)⟩

/-- the state `c, s` is the direction number `j` of the grid, with an error that grows linearly -/
def Inv (j c s : ℕ) : Prop := ‖zst c s - exp ((th j : ℝ) * I)‖ ≤ (j : ℝ) / 2 ^ 82

lemma inv_zero : Inv 0 (2 ^ 100) 0 := by
  have e : ((2 ^ 100 : ℕ) : ℝ) = 2 ^ 100 := by norm_num
  have t : zst (2 ^ 100) 0 = 1 := by
    apply Complex.ext
    · simp only [zst, e]; rw [div_self (by positivity)]; rfl
    · simp only [zst, Nat.cast_zero, zero_div, mul_zero]; rfl
  unfold Inv
  rw [t]; simp [th]

lemma step_err : ‖zst cA sA - exp ((th 1 : ℝ) * I)‖ ≤ 1 / 2 ^ 84 := by
  obtain ⟨d, hd⟩ : ∃ d, d = th 1 := ⟨_, rfl⟩
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have d1 : (3.14159265358979323846 : ℝ) / 393216 ≤ d := by rw [hd]; unfold th; push_cast; linarith
  have d2 : d ≤ (3.14159265358979323847 : ℝ) / 393216 := by rw [hd]; unfold th; push_cast; linarith
  have d0 : 0 ≤ d := le_trans (by norm_num) d1
  rw [← hd]
  have q1 : (1.7320508075688772935274463415 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have q2 : √3 ≤ (1.7320508075688772935274463416 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hn : ‖(d : ℂ) * I‖ = d := by simp [abs_of_nonneg d0]
  have hd' : d ≤ 1 := d2.trans (by norm_num)
  have T := Complex.exp_bound (x := (d : ℂ) * I) (by rw [hn]; exact hd') (n := 5) (by norm_num)
  rw [hn] at T
  have S : ∑ m ∈ Finset.range 5, ((d : ℂ) * I) ^ m / (m.factorial : ℂ) = ((1 - d ^ 2 / 2 + d ^ 4 / 24 : ℝ) : ℂ) + ((d - d ^ 3 / 6 : ℝ) : ℂ) * I := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    have i2 : (I : ℂ) ^ 2 = -1 := I_sq
    have i3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, i2]; ring
    have i4 : (I : ℂ) ^ 4 = 1 := by rw [pow_succ, i3]; linear_combination -i2
    simp only [mul_pow, i2, i3, i4]
    push_cast; ring
  rw [S] at T
  have p2l := pow_le_pow_left₀ (by norm_num) d1 2
  have p2u := pow_le_pow_left₀ d0 d2 2
  have p3l := pow_le_pow_left₀ (by norm_num) d1 3
  have p3u := pow_le_pow_left₀ d0 d2 3
  have p4l := pow_le_pow_left₀ (by norm_num) d1 4
  have p4u := pow_le_pow_left₀ d0 d2 4
  have p5u := pow_le_pow_left₀ d0 d2 5
  have T' : ‖exp ((d : ℂ) * I) - (((1 - d ^ 2 / 2 + d ^ 4 / 24 : ℝ) : ℂ) + ((d - d ^ 3 / 6 : ℝ) : ℂ) * I)‖ ≤ 1 / 10 ^ 27 := by
    refine T.trans ((mul_le_mul_of_nonneg_right p5u (by positivity)).trans ?_)
    norm_num [Nat.factorial]
  have hc : ((cA : ℕ) : ℝ) = 1267650600187771164497884452451 := by unfold cA; norm_num
  have hs : ((sA : ℕ) : ℝ) = 5847330354666712699012806 := by unfold sA; norm_num
  have R : ‖zst cA sA - (((1 - d ^ 2 / 2 + d ^ 4 / 24 : ℝ) : ℂ) + ((d - d ^ 3 / 6 : ℝ) : ℂ) * I)‖ ≤ 1 / 10 ^ 27 + 2.7 / 10 ^ 26 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
    · have : (zst cA sA - (((1 - d ^ 2 / 2 + d ^ 4 / 24 : ℝ) : ℂ) + ((d - d ^ 3 / 6 : ℝ) : ℂ) * I)).re = (1267650600187771164497884452451 : ℝ) / 2 ^ 100 - (1 - d ^ 2 / 2 + d ^ 4 / 24) := by
        rw [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, Complex.ofReal_re]; simp only [zst, hc]; ring
      rw [this, abs_le]
      norm_num at p2l p2u p4l p4u ⊢
      constructor <;> linarith
    · have : (zst cA sA - (((1 - d ^ 2 / 2 + d ^ 4 / 24 : ℝ) : ℂ) + ((d - d ^ 3 / 6 : ℝ) : ℂ) * I)).im = √3 * ((5847330354666712699012806 : ℝ) / 2 ^ 100) - (d - d ^ 3 / 6) := by
        rw [Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, Complex.ofReal_im]; simp only [zst, hs]; ring
      rw [this, abs_le]
      norm_num at p3l p3u d1 d2 q1 q2 ⊢
      constructor <;> linarith
  calc _ = ‖(zst cA sA - (((1 - d ^ 2 / 2 + d ^ 4 / 24 : ℝ) : ℂ) + ((d - d ^ 3 / 6 : ℝ) : ℂ) * I)) -
        (exp ((d : ℂ) * I) - (((1 - d ^ 2 / 2 + d ^ 4 / 24 : ℝ) : ℂ) + ((d - d ^ 3 / 6 : ℝ) : ℂ) * I))‖ := by congr 1; ring
    _ ≤ (1 / 10 ^ 27 + 2.7 / 10 ^ 26) + 1 / 10 ^ 27 := (norm_sub_le _ _).trans (add_le_add R T')
    _ ≤ _ := by norm_num

lemma floor_real (n : ℕ) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ((n / 2 ^ 100 : ℕ) : ℝ) = (n : ℝ) / 2 ^ 100 - t := by
  refine ⟨(n : ℝ) / 2 ^ 100 - ((n / 2 ^ 100 : ℕ) : ℝ), ?_, ?_, by ring⟩
  · have := @Nat.cast_div_le ℝ _ _ _ n (2 ^ 100)
    push_cast at this ⊢; linarith
  · have h : n < (n / 2 ^ 100 + 1) * 2 ^ 100 := by omega
    have h' : (n : ℝ) < (((n / 2 ^ 100 : ℕ) : ℝ) + 1) * 2 ^ 100 := by exact_mod_cast h
    have : (n : ℝ) / 2 ^ 100 < ((n / 2 ^ 100 : ℕ) : ℝ) + 1 := by rwa [div_lt_iff₀ (by positivity)]
    linarith

lemma s3sq : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
lemma s3one : (1 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
lemma s3two : √3 ≤ (2 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

/-- the components of the state -/
lemma Inv.comp {j c s : ℕ} (h : Inv j c s) : |(c : ℝ) / 2 ^ 100 - Real.cos (th j)| ≤ (j : ℝ) / 2 ^ 82 ∧
    |(s : ℝ) / 2 ^ 100 - Real.sin (th j) / √3| ≤ (j : ℝ) / 2 ^ 82 := by
  unfold Inv at h
  constructor
  · refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans h)
    rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re]; rfl
  · have a : |√3 * ((s : ℝ) / 2 ^ 100) - Real.sin (th j)| ≤ (j : ℝ) / 2 ^ 82 := by
      refine le_trans (le_of_eq ?_) ((Complex.abs_im_le_norm _).trans h)
      rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im]; rfl
    have p : (0 : ℝ) < √3 := by positivity
    have e : √3 * ((s : ℝ) / 2 ^ 100) - Real.sin (th j) = √3 * ((s : ℝ) / 2 ^ 100 - Real.sin (th j) / √3) := by field_simp
    rw [e, abs_mul, abs_of_pos p] at a
    exact (le_mul_of_one_le_left (abs_nonneg _) s3one).trans a

lemma th_range {j : ℕ} (hj : j ≤ 65536) : 0 ≤ th j ∧ th j ≤ 11 / 20 := by
  have hj' : (j : ℝ) ≤ 65536 := by exact_mod_cast hj
  have := Real.pi_lt_d2
  have p := Real.pi_pos
  unfold th
  refine ⟨by positivity, ?_⟩
  calc (j : ℝ) * (Real.pi / 6 / 2 ^ 16) ≤ 65536 * (Real.pi / 6 / 2 ^ 16) := by gcongr
    _ ≤ _ := by norm_num at this ⊢; linarith

/-- the sizes of the components -/
lemma Inv.size {j c s : ℕ} (hj : j ≤ 65536) (h : Inv j c s) : 2 ^ 99 ≤ c ∧ c ≤ 2 ^ 101 ∧ s ≤ 2 ^ 101 := by
  obtain ⟨h1, h2⟩ := h.comp
  obtain ⟨t0, t1⟩ := th_range hj
  have hj' : (j : ℝ) / 2 ^ 82 ≤ 1 / 10 := by
    have : (j : ℝ) ≤ 65536 := by exact_mod_cast hj
    rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  have c1 : 4 / 5 ≤ Real.cos (th j) := by have := Real.one_sub_sq_div_two_le_cos (x := th j); nlinarith
  have c2 := Real.cos_le_one (th j)
  have s1 : Real.sin (th j) / √3 ≤ 1 := (div_le_one (by positivity)).2 ((Real.sin_le_one _).trans s3one)
  rw [abs_le] at h1 h2
  have a1 : (1 / 2 : ℝ) ≤ (c : ℝ) / 2 ^ 100 := by linarith [h1.1]
  have a2 : (c : ℝ) / 2 ^ 100 ≤ 2 := by linarith [h1.2]
  have a3 : (s : ℝ) / 2 ^ 100 ≤ 2 := by linarith [h2.2]
  rw [le_div_iff₀ (by positivity)] at a1
  rw [div_le_iff₀ (by positivity)] at a2 a3
  refine ⟨?_, ?_, ?_⟩
  · have : ((2 ^ 99 : ℕ) : ℝ) ≤ c := by push_cast; linarith
    exact_mod_cast this
  · have : (c : ℝ) ≤ ((2 ^ 101 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : (s : ℝ) ≤ ((2 ^ 101 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

lemma Inv.step {j c s : ℕ} (hj : j ≤ 65536) (h : Inv j c s) : Inv (j + 1) (nxC c s) (nxS c s) := by
  obtain ⟨z1, z2, z3⟩ := h.size hj
  have hle : 3 * (s * sA) ≤ c * cA := by
    calc 3 * (s * sA) ≤ 3 * (2 ^ 101 * sA) := by gcongr
      _ ≤ 2 ^ 99 * cA := by unfold sA cA; norm_num
      _ ≤ c * cA := by gcongr
  obtain ⟨t1, t10, t11, e1⟩ := floor_real (c * cA - 3 * (s * sA))
  obtain ⟨t2, t20, t21, e2⟩ := floor_real (s * cA + c * sA)
  rw [Nat.cast_sub hle] at e1
  push_cast at e1 e2
  have ez : zst (nxC c s) (nxS c s) = zst c s * zst cA sA - ⟨t1 / 2 ^ 100, √3 * (t2 / 2 ^ 100)⟩ := by
    rw [nxC_eq, nxS_eq]
    apply Complex.ext
    · simp only [zst, Complex.sub_re, Complex.mul_re]
      push_cast at e1 ⊢; rw [e1]; linear_combination ((s : ℝ) / 2 ^ 100 * (sA / 2 ^ 100)) * s3sq
    · simp only [zst, Complex.sub_im, Complex.mul_im]
      push_cast at e2 ⊢; rw [e2]; ring
  have et : exp ((th (j + 1) : ℝ) * I) = exp ((th j : ℝ) * I) * exp ((th 1 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; unfold th; push_cast; ring
  have nt : ‖(⟨t1 / 2 ^ 100, √3 * (t2 / 2 ^ 100)⟩ : ℂ)‖ ≤ 3 / 2 ^ 100 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have b1 : |t1 / 2 ^ 100| ≤ 1 / 2 ^ 100 := by rw [abs_of_nonneg (by positivity)]; gcongr
    have b2 : |√3 * (t2 / 2 ^ 100)| ≤ 2 * (1 / 2 ^ 100) := by
      rw [abs_of_nonneg (by positivity)]
      have := s3two
      gcongr
    calc _ ≤ 1 / 2 ^ 100 + 2 * (1 / 2 ^ 100) := add_le_add b1 b2
      _ = _ := by ring
  have n1 : ‖exp ((th 1 : ℝ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have nz : ‖zst c s‖ ≤ 2 := by
    have a : ‖zst c s‖ ≤ ‖zst c s - exp ((th j : ℝ) * I)‖ + ‖exp ((th j : ℝ) * I)‖ := by
      simpa using norm_add_le (zst c s - exp ((th j : ℝ) * I)) (exp ((th j : ℝ) * I))
    rw [Complex.norm_exp_ofReal_mul_I] at a
    have b : (j : ℝ) / 2 ^ 82 ≤ 1 := by
      have : (j : ℝ) ≤ 65536 := by exact_mod_cast hj
      rw [div_le_iff₀ (by positivity)]; norm_num; linarith
    have := h
    unfold Inv at this
    linarith
  unfold Inv
  calc _ = ‖(zst c s - exp ((th j : ℝ) * I)) * exp ((th 1 : ℝ) * I) + zst c s * (zst cA sA - exp ((th 1 : ℝ) * I)) - ⟨t1 / 2 ^ 100, √3 * (t2 / 2 ^ 100)⟩‖ := by
        rw [ez, et]; congr 1; ring
    _ ≤ (j : ℝ) / 2 ^ 82 * 1 + 2 * (1 / 2 ^ 84) + 3 / 2 ^ 100 := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) nt)
        · rw [norm_mul, n1]; exact mul_le_mul_of_nonneg_right h (by norm_num)
        · rw [norm_mul]; exact mul_le_mul nz step_err (norm_nonneg _) (by norm_num)
    _ ≤ _ := by push_cast; rw [add_div]; norm_num; linarith

/-- the entry `l` of the window `W` is the direction `j` -/
def EntOK (W l j : ℕ) : Prop := |((tent W l % 2 ^ 64 : ℕ) : ℝ) / 2 ^ 60 - Real.cos (th j)| ≤ 1 / 2 ^ 55 ∧
    |((tent W l / 2 ^ 64 : ℕ) : ℝ) / 2 ^ 60 - Real.sin (th j) / √3| ≤ 1 / 2 ^ 55

lemma rnd_real (c : ℕ) : |((rnd c : ℕ) : ℝ) / 2 ^ 60 - (c : ℝ) / 2 ^ 100| ≤ 1 / 2 ^ 60 := by
  rw [rnd_eq]
  have h1 : (c + 2 ^ 39) / 2 ^ 40 * 2 ^ 40 ≤ c + 2 ^ 39 := Nat.div_mul_le_self _ _
  have h2 : c + 2 ^ 39 ≤ (c + 2 ^ 39) / 2 ^ 40 * 2 ^ 40 + 2 ^ 40 := by omega
  generalize (c + 2 ^ 39) / 2 ^ 40 = a at *
  have h1' : (a : ℝ) * 2 ^ 40 ≤ c + 2 ^ 39 := by exact_mod_cast h1
  have h2' : (c : ℝ) + 2 ^ 39 ≤ a * 2 ^ 40 + 2 ^ 40 := by exact_mod_cast h2
  have e : (a : ℝ) / 2 ^ 60 - (c : ℝ) / 2 ^ 100 = (a * 2 ^ 40 - c) / 2 ^ 100 := by ring
  have e' : (1 : ℝ) / 2 ^ 60 = 2 ^ 40 / 2 ^ 100 := by norm_num
  rw [e, e', abs_le, ← neg_div]
  constructor <;> gcongr <;> norm_num at h1' h2' ⊢ <;> linarith

lemma Inv.ent {W l j c s : ℕ} (hj : j ≤ 65536) (h : Inv j c s) (he : tent W l = entA c s) : EntOK W l j := by
  obtain ⟨_, z2, _⟩ := h.size hj
  have hr : rnd c < 2 ^ 64 := by rw [rnd_eq]; omega
  have lo : entA c s % 2 ^ 64 = rnd c := by rw [entA_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hi : entA c s / 2 ^ 64 = rnd s := by rw [entA_eq, Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt hr, zero_add]
  obtain ⟨h1, h2⟩ := h.comp
  have hb : (j : ℝ) / 2 ^ 82 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 55 := by
    have : (j : ℝ) ≤ 65536 := by exact_mod_cast hj
    have : (j : ℝ) / 2 ^ 82 ≤ 65536 / 2 ^ 82 := by gcongr
    refine (add_le_add_left this _).trans (by norm_num)
  unfold EntOK
  rw [he, lo, hi]
  constructor
  · exact (abs_sub_le _ _ _).trans ((add_comm _ _).trans_le ((add_le_add h1 (rnd_real c)).trans hb))
  · exact (abs_sub_le _ _ _).trans ((add_comm _ _).trans_le ((add_le_add h2 (rnd_real s)).trans hb))

lemma wchk_zero (W l c s ce se : ℕ) : wchk W 0 l c s ce se = and2 (Nat.beq (tent W l) (entA c s)) (and2 (Nat.beq c ce) (Nat.beq s se)) := rfl
lemma wchk_succ (W n l c s ce se : ℕ) : wchk W (n + 1) l c s ce se = and2 (Nat.beq (tent W l) (entA c s)) (wchk W n (l + 1) (nxC c s) (nxS c s) ce se) := rfl

lemma wchk_sound {W ce se : ℕ} : ∀ (n l j c s : ℕ), j + n ≤ 65536 → Inv j c s → wchk W n l c s ce se = true →
    (∀ m ≤ n, EntOK W (l + m) (j + m)) ∧ Inv (j + n) ce se
  | 0, l, j, c, s, hj, h, hk => by
    rw [wchk_zero, and2_iff, and2_iff] at hk
    obtain ⟨a, b, d⟩ := hk
    have b := Nat.eq_of_beq_eq_true b
    have d := Nat.eq_of_beq_eq_true d
    subst b d
    refine ⟨fun m hm => ?_, h⟩
    obtain rfl : m = 0 := by omega
    exact h.ent (by omega) (Nat.eq_of_beq_eq_true a)
  | n + 1, l, j, c, s, hj, h, hk => by
    rw [wchk_succ, and2_iff] at hk
    obtain ⟨a, b⟩ := hk
    obtain ⟨i1, i2⟩ := wchk_sound n (l + 1) (j + 1) _ _ (by omega) (h.step (by omega)) b
    refine ⟨fun m hm => ?_, by rwa [show j + (n + 1) = j + 1 + n by omega]⟩
    rcases m with _ | m
    · exact h.ent (by omega) (Nat.eq_of_beq_eq_true a)
    · have := i1 m (by omega)
      rwa [show l + 1 + m = l + (m + 1) by omega, show j + 1 + m = j + (m + 1) by omega] at this

/-- the window number `h` is correct -/
def WinOK (h W : ℕ) : Prop := ∀ l ≤ 1024, EntOK W l (1024 * h + l)

lemma win_step {h h' W c s ce se : ℕ} (hh : h < 64) (e : h' = h + 1) (hi : Inv (1024 * h) c s) (hk : wchk W 1024 0 c s ce se = true) :
    WinOK h W ∧ Inv (1024 * h') ce se := by
  obtain ⟨a, b⟩ := wchk_sound 1024 0 (1024 * h) c s (by omega) hi hk
  refine ⟨fun l hl => ?_, by rw [e, Nat.mul_succ]; exact b⟩
  have := a l hl
  rwa [zero_add] at this

theorem angOK_of {T : Tr} (h : IxLf WinOK 6 0 1 T) : AngOK T := fun a ha l hl => by
  have := h.get a ha l hl
  rw [zero_add, one_mul] at this
  exact this

end
end SigmaFourteen.PartJ
