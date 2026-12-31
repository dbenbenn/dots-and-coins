import Solutions.Sigma15.NumSpec
/-!
# Packed polynomials: arithmetic, lanes
-/
set_option autoImplicit false
namespace SigmaFifteen.Num
open Finset

namespace Pol
/-- a constant -/
def cst (c : ℤ) : Pol := ⟨c, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def add (P Q : Pol) : Pol := ⟨P.b + Q.b, P.x + Q.x, P.y + Q.y, P.z + Q.z, P.xx + Q.xx, P.xy + Q.xy, P.yy + Q.yy, P.xz + Q.xz, P.yz + Q.yz, P.zz + Q.zz⟩
def smul (c : ℤ) (P : Pol) : Pol := ⟨c * P.b, c * P.x, c * P.y, c * P.z, c * P.xx, c * P.xy, c * P.yy, c * P.xz, c * P.yz, c * P.zz⟩
/-- the product without the terms of degree 3 and 4 -/
def mul (P Q : Pol) : Pol where
  b := P.b * Q.b
  x := P.b * Q.x + P.x * Q.b
  y := P.b * Q.y + P.y * Q.b
  z := P.b * Q.z + P.z * Q.b
  xx := P.b * Q.xx + P.xx * Q.b + P.x * Q.x
  xy := P.b * Q.xy + P.xy * Q.b + P.x * Q.y + P.y * Q.x
  yy := P.b * Q.yy + P.yy * Q.b + P.y * Q.y
  xz := P.b * Q.xz + P.xz * Q.b + P.x * Q.z + P.z * Q.x
  yz := P.b * Q.yz + P.yz * Q.b + P.y * Q.z + P.z * Q.y
  zz := P.b * Q.zz + P.zz * Q.b + P.z * Q.z
/-- sum of the absolute coefficients -/
def n1 (P : Pol) : ℤ := |P.b| + P.s1 + P.s2
theorem neg_def (P : Pol) : -P = ⟨-P.b, -P.x, -P.y, -P.z, -P.xx, -P.xy, -P.yy, -P.xz, -P.yz, -P.zz⟩ := rfl

theorem s1_nonneg (P : Pol) : 0 ≤ P.s1 := by unfold s1; positivity
theorem s2_nonneg (P : Pol) : 0 ≤ P.s2 := by unfold s2; positivity
theorem n1_nonneg (P : Pol) : 0 ≤ P.n1 := by have := s1_nonneg P; have := s2_nonneg P; unfold n1; positivity

/-- the packed form in terms of the lane `t = 2 ^ 160` -/
def encT (t : ℤ) (P : Pol) : ℤ := P.b + P.x * t ^ 7 + P.y * t ^ 8 + P.z * t ^ 10 + P.xx * t ^ 14 + P.xy * t ^ 15 + P.yy * t ^ 16 + P.xz * t ^ 17 + P.yz * t ^ 18 + P.zz * t ^ 20
theorem enc_eq (P : Pol) : P.enc = P.encT (2 ^ 160) := by
  unfold enc encT; simp only [← pow_mul, Nat.reduceMul]
theorem encT_add (t : ℤ) (P Q : Pol) : (P.add Q).encT t = P.encT t + Q.encT t := by simp only [encT, add]; ring
theorem encT_smul (t c : ℤ) (P : Pol) : (P.smul c).encT t = c * P.encT t := by simp only [encT, smul]; ring
theorem encT_neg (t : ℤ) (P : Pol) : (-P).encT t = -P.encT t := by simp only [encT, neg_def]; ring
theorem encT_cst (t c : ℤ) : (cst c).encT t = c := by simp [encT, cst]
theorem encT_mul (t : ℤ) (P Q : Pol) : t ^ 21 ∣ P.encT t * Q.encT t - (P.mul Q).encT t := by
  obtain ⟨b, x, y, z, xx, xy, yy, xz, yz, zz⟩ := P
  obtain ⟨b', x', y', z', xx', xy', yy', xz', yz', zz'⟩ := Q
  refine ⟨(x * xx' + xx * x') + (x * xy' + xy * x' + y * xx' + xx * y') * t + (x * yy' + yy * x' + y * xy' + xy * y') * t ^ 2
    + (x * xz' + xz * x' + y * yy' + yy * y' + z * xx' + xx * z') * t ^ 3 + (x * yz' + yz * x' + y * xz' + xz * y' + z * xy' + xy * z') * t ^ 4
    + (y * yz' + yz * y' + z * yy' + yy * z') * t ^ 5 + (x * zz' + zz * x' + z * xz' + xz * z') * t ^ 6 + (y * zz' + zz * y' + z * yz' + yz * z') * t ^ 7 + (z * zz' + zz * z') * t ^ 9
    + (xx * xx') * t ^ 7 + (xx * xy' + xy * xx') * t ^ 8 + (xx * yy' + yy * xx' + xy * xy') * t ^ 9 + (xx * xz' + xz * xx' + xy * yy' + yy * xy') * t ^ 10
    + (xx * yz' + yz * xx' + xy * xz' + xz * xy' + yy * yy') * t ^ 11 + (xy * yz' + yz * xy' + yy * xz' + xz * yy') * t ^ 12
    + (xx * zz' + zz * xx' + yy * yz' + yz * yy' + xz * xz') * t ^ 13 + (xy * zz' + zz * xy' + xz * yz' + yz * xz') * t ^ 14 + (yy * zz' + zz * yy' + yz * yz') * t ^ 15
    + (xz * zz' + zz * xz') * t ^ 16 + (yz * zz' + zz * yz') * t ^ 17 + (zz * zz') * t ^ 19, ?_⟩
  simp only [encT, mul]; ring

/-! ### Values -/
def lin (P : Pol) (x y z : ℝ) : ℝ := P.x * x + P.y * y + P.z * z
def quad (P : Pol) (x y z : ℝ) : ℝ := P.xx * x ^ 2 + P.xy * (x * y) + P.yy * y ^ 2 + P.xz * (x * z) + P.yz * (y * z) + P.zz * z ^ 2
/-- the part of the product that `mul` drops -/
def dr (P Q : Pol) (x y z : ℝ) : ℝ := P.lin x y z * Q.quad x y z + P.quad x y z * Q.lin x y z + P.quad x y z * Q.quad x y z
theorem ev_eq (P : Pol) (x y z : ℝ) : P.ev x y z = P.b + P.lin x y z + P.quad x y z := by simp only [ev, lin, quad]; ring
theorem ev_add (P Q : Pol) (x y z : ℝ) : (P.add Q).ev x y z = P.ev x y z + Q.ev x y z := by simp only [ev, add]; push_cast; ring
theorem ev_smul (c : ℤ) (P : Pol) (x y z : ℝ) : (P.smul c).ev x y z = c * P.ev x y z := by simp only [ev, smul]; push_cast; ring
theorem ev_neg (P : Pol) (x y z : ℝ) : (-P).ev x y z = -P.ev x y z := by simp only [ev, neg_def]; push_cast; ring
theorem ev_cst (c : ℤ) (x y z : ℝ) : (cst c).ev x y z = c := by simp [ev, cst]
theorem ev_mul (P Q : Pol) (x y z : ℝ) : (P.mul Q).ev x y z = P.ev x y z * Q.ev x y z - P.dr Q x y z := by
  simp only [ev, mul, dr, lin, quad]; push_cast; ring

section
variable {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
include hx hy hz
omit hx hy hz in
theorem abs_mul_le (c : ℤ) {u : ℝ} (hu : |u| ≤ 1) : |(c : ℝ) * u| ≤ |(c : ℝ)| := by
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hu
omit hz in
theorem abs_mul1 : |x * y| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hx (abs_nonneg _) hy
theorem lin_le (P : Pol) : |P.lin x y z| ≤ P.s1 := by
  unfold lin s1; push_cast
  refine (abs_add_three _ _ _).trans ?_
  exact add_le_add (add_le_add (abs_mul_le _ hx) (abs_mul_le _ hy)) (abs_mul_le _ hz)
theorem quad_le (P : Pol) : |P.quad x y z| ≤ P.s2 := by
  unfold quad s2; push_cast
  have h1 := abs_mul1 hx hy; have h2 := abs_mul1 hx hz; have h3 := abs_mul1 hy hz
  have h4 := abs_mul1 hx hx; have h5 := abs_mul1 hy hy; have h6 := abs_mul1 hz hz
  rw [← pow_two] at h4 h5 h6
  repeat' refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  all_goals apply abs_mul_le; assumption
theorem dr_le (P Q : Pol) : |P.dr Q x y z| ≤ P.s1 * Q.s2 + P.s2 * Q.s1 + P.s2 * Q.s2 := by
  have a := lin_le hx hy hz P; have b := lin_le hx hy hz Q; have c := quad_le hx hy hz P; have d := quad_le hx hy hz Q
  unfold dr
  refine (abs_add_three _ _ _).trans ?_
  simp only [abs_mul]
  have := (abs_nonneg _).trans a; have := (abs_nonneg _).trans c
  gcongr
/-- the range of the polynomial with the squares in `[0, 1]` -/
theorem ev_range (P : Pol) : |2 * P.ev x y z - (2 * P.b + P.xx + P.yy + P.zz)| ≤ 2 * (P.s1 + P.s2) - (|P.xx| + |P.yy| + |P.zz|) := by
  have h1 := abs_mul1 hx hy; have h2 := abs_mul1 hx hz; have h3 := abs_mul1 hy hz
  have sq : ∀ {u : ℝ}, |u| ≤ 1 → |2 * u ^ 2 - 1| ≤ 1 := fun {u} hu => by
    have := (sq_le_one_iff_abs_le_one u).2 hu; have := sq_nonneg u; rw [abs_le]; constructor <;> linarith
  have e : 2 * P.ev x y z - (2 * P.b + P.xx + P.yy + P.zz) = 2 * (P.x * x) + 2 * (P.y * y) + 2 * (P.z * z) + P.xx * (2 * x ^ 2 - 1) + 2 * (P.xy * (x * y)) + P.yy * (2 * y ^ 2 - 1)
    + 2 * (P.xz * (x * z)) + 2 * (P.yz * (y * z)) + P.zz * (2 * z ^ 2 - 1) := by unfold ev; ring
  rw [e]
  have two : ∀ {a c : ℝ}, |a| ≤ c → |2 * a| ≤ 2 * c := fun {a c} h => by rw [abs_mul, abs_two]; linarith
  have s : (2 * (P.s1 + P.s2) - (|P.xx| + |P.yy| + |P.zz|) : ℝ) = 2 * |(P.x : ℝ)| + 2 * |(P.y : ℝ)| + 2 * |(P.z : ℝ)| + |(P.xx : ℝ)| + 2 * |(P.xy : ℝ)| + |(P.yy : ℝ)|
    + 2 * |(P.xz : ℝ)| + 2 * |(P.yz : ℝ)| + |(P.zz : ℝ)| := by unfold s1 s2; push_cast; ring
  push_cast at s ⊢
  rw [s]
  repeat' refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact two (abs_mul_le _ hx)
  · exact two (abs_mul_le _ hy)
  · exact two (abs_mul_le _ hz)
  · exact abs_mul_le _ (sq hx)
  · exact two (abs_mul_le _ h1)
  · exact abs_mul_le _ (sq hy)
  · exact two (abs_mul_le _ h2)
  · exact two (abs_mul_le _ h3)
  · exact abs_mul_le _ (sq hz)
end

/-! ### Sums of coefficients -/
theorem s1_add (P Q : Pol) : (P.add Q).s1 ≤ P.s1 + Q.s1 := by
  simp only [s1, add]; linarith [abs_add_le P.x Q.x, abs_add_le P.y Q.y, abs_add_le P.z Q.z]
theorem s2_add (P Q : Pol) : (P.add Q).s2 ≤ P.s2 + Q.s2 := by
  simp only [s2, add]; linarith [abs_add_le P.xx Q.xx, abs_add_le P.xy Q.xy, abs_add_le P.yy Q.yy, abs_add_le P.xz Q.xz, abs_add_le P.yz Q.yz, abs_add_le P.zz Q.zz]
theorem s1_smul (c : ℤ) (P : Pol) : (P.smul c).s1 = |c| * P.s1 := by simp only [s1, smul, abs_mul]; ring
theorem s2_smul (c : ℤ) (P : Pol) : (P.smul c).s2 = |c| * P.s2 := by simp only [s2, smul, abs_mul]; ring
theorem s1_neg (P : Pol) : (-P).s1 = P.s1 := by simp only [s1, neg_def, abs_neg]
theorem s2_neg (P : Pol) : (-P).s2 = P.s2 := by simp only [s2, neg_def, abs_neg]
theorem s1_cst (c : ℤ) : (cst c).s1 = 0 := by simp [s1, cst]
theorem s2_cst (c : ℤ) : (cst c).s2 = 0 := by simp [s2, cst]
theorem s1_mul (P Q : Pol) : (P.mul Q).s1 ≤ |P.b| * Q.s1 + P.s1 * |Q.b| := by
  have h : ∀ a b c d : ℤ, |a * b + c * d| ≤ |a| * |b| + |c| * |d| := fun a b c d => by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
  simp only [s1, mul]; linarith [h P.b Q.x P.x Q.b, h P.b Q.y P.y Q.b, h P.b Q.z P.z Q.b]
theorem s2_mul (P Q : Pol) : (P.mul Q).s2 ≤ |P.b| * Q.s2 + P.s2 * |Q.b| + P.s1 * Q.s1 := by
  have h3 : ∀ a b c d e f : ℤ, |a * b + c * d + e * f| ≤ |a| * |b| + |c| * |d| + |e| * |f| := fun a b c d e f => by
    simp only [← abs_mul]; exact abs_add_three _ _ _
  have h4 : ∀ a b c d e f g i : ℤ, |a * b + c * d + e * f + g * i| ≤ |a| * |b| + |c| * |d| + |e| * |f| + |g| * |i| := fun a b c d e f g i => by
    have := h3 a b c d e f; have := abs_add_le (a * b + c * d + e * f) (g * i); rw [abs_mul g i] at this; linarith
  simp only [s2, mul, s1]
  linarith [h3 P.b Q.xx P.xx Q.b P.x Q.x, h3 P.b Q.yy P.yy Q.b P.y Q.y, h3 P.b Q.zz P.zz Q.b P.z Q.z, h4 P.b Q.xy P.xy Q.b P.x Q.y P.y Q.x,
    h4 P.b Q.xz P.xz Q.b P.x Q.z P.z Q.x, h4 P.b Q.yz P.yz Q.b P.y Q.z P.z Q.y]
theorem n1_add (P Q : Pol) : (P.add Q).n1 ≤ P.n1 + Q.n1 := by
  have := s1_add P Q; have := s2_add P Q; have : |(P.add Q).b| ≤ |P.b| + |Q.b| := abs_add_le _ _; unfold n1; linarith
theorem n1_smul (c : ℤ) (P : Pol) : (P.smul c).n1 = |c| * P.n1 := by
  have : |(P.smul c).b| = |c| * |P.b| := abs_mul _ _
  rw [n1, n1, s1_smul, s2_smul, this]; ring
theorem n1_neg (P : Pol) : (-P).n1 = P.n1 := by have : |(-P).b| = |P.b| := abs_neg _; rw [n1, n1, s1_neg, s2_neg, this]
theorem n1_cst (c : ℤ) : (cst c).n1 = |c| := by rw [n1, s1_cst, s2_cst]; simp [cst]
theorem n1_mul (P Q : Pol) : (P.mul Q).n1 ≤ P.n1 * Q.n1 := by
  have h1 := s1_mul P Q; have h2 := s2_mul P Q; have h3 : |(P.mul Q).b| = |P.b| * |Q.b| := abs_mul _ _
  have := mul_nonneg (s1_nonneg P) (s2_nonneg Q); have := mul_nonneg (s2_nonneg P) (s1_nonneg Q); have := mul_nonneg (s2_nonneg P) (s2_nonneg Q)
  unfold n1; nlinarith
theorem le_n1 (P : Pol) : |P.b| ≤ P.n1 ∧ |P.x| ≤ P.n1 ∧ |P.y| ≤ P.n1 ∧ |P.z| ≤ P.n1 ∧ |P.xx| ≤ P.n1 ∧ |P.xy| ≤ P.n1 ∧ |P.yy| ≤ P.n1 ∧ |P.xz| ≤ P.n1 ∧ |P.yz| ≤ P.n1 ∧ |P.zz| ≤ P.n1 := by
  have h0 := abs_nonneg P.b; have h1 := abs_nonneg P.x; have h2 := abs_nonneg P.y; have h3 := abs_nonneg P.z; have h4 := abs_nonneg P.xx; have h5 := abs_nonneg P.xy
  have h6 := abs_nonneg P.yy; have h7 := abs_nonneg P.xz; have h8 := abs_nonneg P.yz; have h9 := abs_nonneg P.zz
  unfold n1 s1 s2; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
end Pol

/-! ### Residues -/
theorem PM_eq : PM = (2 ^ 160) ^ 21 := by rw [← pow_mul]; exact pow' 2 3360
theorem PM_cast : (PM : ℤ) = (2 ^ 160) ^ 21 := by
  rw [PM_eq]; norm_cast
theorem PM_pos : 0 < PM := by rw [PM_eq]; positivity

/-- congruence with a packed polynomial; `Rep` without the bound -/
def Rq (a : ℕ) (P : Pol) : Prop := (a : ℤ) ≡ P.enc [ZMOD PM]
theorem Rep.q {a : ℕ} {P : Pol} (h : Rep a P) : Rq a P := h.2
section
variable {a b : ℕ} {P Q : Pol}
theorem Rq.mod (h : Rq a P) : Rep (a %' PM) P := by
  refine ⟨Nat.mod_lt _ PM_pos, ?_⟩
  rw [mod', Int.natCast_mod]; exact (Int.mod_modEq _ _).trans h
theorem Rq.add (h : Rq a P) (h' : Rq b Q) : Rq (a +' b) (P.add Q) := by
  unfold Rq at *; rw [Pol.enc_eq, Pol.encT_add, ← Pol.enc_eq, ← Pol.enc_eq, add', Nat.cast_add]; exact Int.ModEq.add h h'
theorem Rq.mul (h : Rq a P) (h' : Rq b Q) : Rq (a *' b) (P.mul Q) := by
  unfold Rq at *; rw [mul', Nat.cast_mul]
  refine (Int.ModEq.mul h h').trans ?_
  rw [Pol.enc_eq, Pol.enc_eq, Pol.enc_eq, PM_cast]
  exact ((Int.modEq_iff_dvd.2 (Pol.encT_mul _ P Q))).symm
theorem Rq.nsmul (c : ℕ) (h : Rq a P) : Rq (c *' a) (P.smul c) := by
  unfold Rq at *; rw [Pol.enc_eq, Pol.encT_smul, ← Pol.enc_eq, mul', Nat.cast_mul]; exact Int.ModEq.mul_left _ h
theorem Rq.shl (k : ℕ) (h : Rq a P) : Rq (a <<' k) (P.smul (2 ^ k)) := by
  have := h.nsmul (2 ^ k); rw [shl', mul_comm]; push_cast at this; exact this
theorem Rq.cst (c : ℕ) : Rq c (Pol.cst c) := by unfold Rq; rw [Pol.enc_eq, Pol.encT_cst]
theorem Rep.neg (h : Rep a P) : Rq (neg a) (-P) := by
  unfold Rq; rw [Pol.enc_eq, Pol.encT_neg, ← Pol.enc_eq, Num.neg, sub', Nat.cast_sub h.1.le]
  have := h.2
  generalize (PM : ℤ) = m at *
  exact (Int.modEq_iff_dvd.2 (by obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 this; exact ⟨-k - 1, by linear_combination -hk⟩))
theorem Rq.congr (h : Rq a P) (e : P = Q) : Rq a Q := e ▸ h
end

/-! ### Lanes -/
theorem PQ2_eq : PQ2 = 2 ^ 158 * (1 + (2 ^ 160) ^ 7 + (2 ^ 160) ^ 8 + (2 ^ 160) ^ 10 + (2 ^ 160) ^ 14 + (2 ^ 160) ^ 15 + (2 ^ 160) ^ 16 + (2 ^ 160) ^ 17 + (2 ^ 160) ^ 18 + (2 ^ 160) ^ 20) := by
  have e : ∀ k, 2 ^ (160 * k) = (2 ^ 160) ^ k := fun k => pow_mul _ _ _
  rw [← e 7, ← e 8, ← e 10, ← e 14, ← e 15, ← e 16, ← e 17, ← e 18, ← e 20]
  have f : ∀ k, Nat.shiftLeft 1 k = 2 ^ k := fun k => by rw [shl', one_mul]
  change Nat.shiftLeft 1 158 * (1 + Nat.shiftLeft 1 (160 * 7) + Nat.shiftLeft 1 (160 * 8) + Nat.shiftLeft 1 (160 * 10) + Nat.shiftLeft 1 (160 * 14) + Nat.shiftLeft 1 (160 * 15)
    + Nat.shiftLeft 1 (160 * 16) + Nat.shiftLeft 1 (160 * 17) + Nat.shiftLeft 1 (160 * 18) + Nat.shiftLeft 1 (160 * 20)) = _
  simp only [f]
/-- the coefficients plus `c`, as natural lanes; lanes not in use are `0` -/
def cof (f : ℤ → ℕ) (P : Pol) : ℕ → ℕ
  | 0 => f P.b | 7 => f P.x | 8 => f P.y | 10 => f P.z | 14 => f P.xx | 15 => f P.xy | 16 => f P.yy | 17 => f P.xz | 18 => f P.yz | 20 => f P.zz | _ => 0
theorem val_cof (f : ℤ → ℕ) (P : Pol) : val 160 21 (cof f P) = f P.b + f P.x * (2 ^ 160) ^ 7 + f P.y * (2 ^ 160) ^ 8 + f P.z * (2 ^ 160) ^ 10 + f P.xx * (2 ^ 160) ^ 14 + f P.xy * (2 ^ 160) ^ 15
    + f P.yy * (2 ^ 160) ^ 16 + f P.xz * (2 ^ 160) ^ 17 + f P.yz * (2 ^ 160) ^ 18 + f P.zz * (2 ^ 160) ^ 20 := by
  simp only [val, pow_mul]
  generalize 2 ^ 160 = t
  simp only [sum_range_succ, range_zero, sum_empty, cof, zero_mul, pow_zero, mul_one, zero_add, add_zero]
theorem cof_lt {f : ℤ → ℕ} {M : ℕ} (hM : 0 < M) (h : ∀ c, f c < M) (P : Pol) (i : ℕ) : cof f P i < M := by
  unfold cof; split <;> first | exact h _ | exact hM
theorem geo_val_cast (f : ℤ → ℕ) (g : ℤ → ℤ) (P : Pol) (h : ∀ c, |c| ≤ P.n1 → (f c : ℤ) = g c) : ((val 160 21 (cof f P) : ℕ) : ℤ) =
    (⟨g P.b, g P.x, g P.y, g P.z, g P.xx, g P.xy, g P.yy, g P.xz, g P.yz, g P.zz⟩ : Pol).enc := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := P.le_n1
  rw [val_cof, Pol.enc_eq, Pol.encT]
  simp only [← h _ h0, ← h _ h1, ← h _ h2, ← h _ h3, ← h _ h4, ← h _ h5, ← h _ h6, ← h _ h7, ← h _ h8, ← h _ h9]
  push_cast; rfl

/-- **The biased lanes** -/
theorem bias_eq {a : ℕ} {P : Pol} (h : Rq a P) (hP : P.n1 < 2 ^ 157) : bias a = val 160 21 (cof (fun c => (c + 2 ^ 158).toNat) P) := by
  have hl : val 160 21 (cof (fun c => (min c (2 ^ 157) + 2 ^ 158).toNat) P) < PM := by
    rw [PM_eq, ← pow_mul]
    exact val_lt fun i _ => cof_lt (by norm_num) (fun c => by have := min_le_right c (2 ^ 157); norm_num at this ⊢; omega) P i
  have hc : val 160 21 (cof (fun c => (min c (2 ^ 157) + 2 ^ 158).toNat) P) = val 160 21 (cof (fun c => (c + 2 ^ 158).toNat) P) := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := P.le_n1
    have m : ∀ c, |c| ≤ P.n1 → min c (2 ^ 157) = c := fun c hc => min_eq_left ((le_abs_self c).trans (hc.trans hP.le))
    rw [val_cof, val_cof, m _ h0, m _ h1, m _ h2, m _ h3, m _ h4, m _ h5, m _ h6, m _ h7, m _ h8, m _ h9]
  rw [hc] at hl
  rw [bias, mod', ← Nat.mod_eq_of_lt hl]
  refine Int.natCast_modEq_iff.1 ?_
  rw [geo_val_cast _ (fun c => c + 2 ^ 158) P (fun c hc => Int.toNat_of_nonneg (by have := neg_abs_le c; have : (2 : ℤ) ^ 157 ≤ 2 ^ 158 := by norm_num
                                                                                   linarith)), add', Nat.cast_add]
  refine (Int.ModEq.add_right _ h).trans ?_
  refine congrArg (· % (PM : ℤ)) ?_
  rw [PQ2_eq, Pol.enc_eq, Pol.enc_eq]; simp only [Pol.encT]; push_cast; ring

/-- `monus` with only some of the lanes in use -/
theorem monus_val' {w n : ℕ} {f g h : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) (hh : ∀ i < n, h i = 2 ^ w ∨ h i = 0 ∧ f i = 0 ∧ g i = 0) :
    monus w (val (w + 1) n h) (val (w + 1) n f) (val (w + 1) n g) = val (w + 1) n fun i => f i - g i := by
  have h2 : 2 ^ (w + 1) = 2 * 2 ^ w := by ring
  have hp : 0 < 2 ^ w := by positivity
  simp only [monus, add', sub', land', shr']
  rw [val_add, val_sub (fun i hi => by have := hg i hi; rcases hh i hi with h | h <;> omega)]
  have ht : ∀ i < n, f i + h i - g i < 2 ^ (w + 1) := fun i hi => by have := hf i hi; rcases hh i hi with h | h <;> omega
  rw [val_and ht (fun i hi => by rcases hh i hi with h | h <;> omega)]
  have hb : ∀ i < n, (f i + h i - g i) &&& h i = if h i ≠ 0 ∧ g i ≤ f i then 2 ^ w else 0 := by
    intro i hi
    rcases hh i hi with e | ⟨e, -, -⟩
    swap
    · simp [e]
    rw [e, Nat.and_two_pow]
    have h1 := hf i hi; have h3 := hg i hi
    by_cases h : g i ≤ f i
    · have : (f i + 2 ^ w - g i).testBit w = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : (f i + 2 ^ w - g i) / 2 ^ w = 1 := by
          rw [Nat.div_eq_iff hp]; omega
        simp [this]
      simp [this, h]
    · have : (f i + 2 ^ w - g i).testBit w = false := Nat.testBit_lt_two_pow (by omega)
      simp [this, h]
  rw [val_congr hb, val_div hp (fun i _ => by split_ifs <;> simp), val_sub (fun i _ => Nat.div_le_self _ _)]
  have hc : ∀ i < n, (if h i ≠ 0 ∧ g i ≤ f i then 2 ^ w else 0) - (if h i ≠ 0 ∧ g i ≤ f i then 2 ^ w else 0) / 2 ^ w = if h i ≠ 0 ∧ g i ≤ f i then 2 ^ w - 1 else 0 := by
    intro i _; split_ifs <;> simp [Nat.div_self hp]
  rw [val_congr hc, val_and ht (fun i _ => by split_ifs <;> omega)]
  refine val_congr fun i hi => ?_
  have h1 := hf i hi; have h3 := hg i hi
  rcases hh i hi with e | ⟨e, e1, e2⟩
  swap
  · simp [e, e1, e2]
  have e' : h i ≠ 0 := by omega
  simp only [e', ne_eq, not_false_eq_true, true_and]
  rw [e]
  split_ifs with h
  · rw [Nat.and_two_pow_sub_one_eq_mod, show f i + 2 ^ w - g i = f i - g i + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.and_zero]; omega

/-- a number is its sum of lanes modulo `2 ^ w - 1` -/
theorem val_modEq_sum (w n : ℕ) (f : ℕ → ℕ) : val w n f ≡ ∑ i ∈ range n, f i [MOD 2 ^ w - 1] := by
  have h1 : 2 ^ w ≡ 1 [MOD 2 ^ w - 1] := ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 dvd_rfl).symm
  induction n generalizing f with
  | zero => exact Nat.ModEq.refl _
  | succ n ih =>
    rw [val_succ, sum_range_succ', add_comm (f 0)]
    simpa using ((h1.mul (ih fun i => f (i + 1)))).add_right (f 0)

theorem geo_adist_cast (a b : ℕ) : (adist a b : ℤ) = |(a : ℤ) - b| := by
  simp only [adist, add', sub']; rcases le_total a b with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

section
variable {a : ℕ} {P : Pol} (h : Rq a P) (hP : P.n1 < 2 ^ 157)
include h hP
theorem lane_eq (k : ℕ) (hk : k < 21) : lane (bias a) k = cof (fun c => (min c (2 ^ 157) + 2 ^ 158).toNat) P k := by
  have m : ∀ c, |c| ≤ P.n1 → min c (2 ^ 157) = c := fun c hc => min_eq_left ((le_abs_self c).trans (hc.trans hP.le))
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := P.le_n1
  have hc : val 160 21 (cof (fun c => (c + 2 ^ 158).toNat) P) = val 160 21 (cof (fun c => (min c (2 ^ 157) + 2 ^ 158).toNat) P) := by
    rw [val_cof, val_cof, m _ h0, m _ h1, m _ h2, m _ h3, m _ h4, m _ h5, m _ h6, m _ h7, m _ h8, m _ h9]
  rw [lane, bias_eq h hP, hc, mod', shr', mul']
  exact val_lane (w := 160) (fun i _ => cof_lt (by norm_num) (fun c => by have := min_le_right c (2 ^ 157); norm_num at this ⊢; omega) P i) hk
omit h in
theorem lane_cast (c : ℤ) (hc : |c| ≤ P.n1) : (((min c (2 ^ 157) + 2 ^ 158).toNat : ℕ) : ℤ) = c + c0 := by
  have e : ((c0 : ℕ) : ℤ) = 2 ^ 158 := by rw [show c0 = 2 ^ 158 from pow' 2 158]; norm_cast
  rw [min_eq_left ((le_abs_self c).trans (hc.trans hP.le)), e]
  refine Int.toNat_of_nonneg ?_
  have := neg_abs_le c; have : (2 : ℤ) ^ 157 ≤ 2 ^ 158 := by norm_num
  linarith
theorem lane0 : (lane (bias a) 0 : ℤ) = P.b + c0 := by rw [lane_eq h hP 0 (by norm_num)]; exact lane_cast hP _ P.le_n1.1
theorem lane14 : (lane (bias a) 14 : ℤ) = P.xx + c0 := by rw [lane_eq h hP 14 (by norm_num)]; exact lane_cast hP _ P.le_n1.2.2.2.2.1
theorem lane16 : (lane (bias a) 16 : ℤ) = P.yy + c0 := by rw [lane_eq h hP 16 (by norm_num)]; exact lane_cast hP _ P.le_n1.2.2.2.2.2.2.1
theorem lane20 : (lane (bias a) 20 : ℤ) = P.zz + c0 := by rw [lane_eq h hP 20 (by norm_num)]; exact lane_cast hP _ P.le_n1.2.2.2.2.2.2.2.2.2
theorem absSum_eq : (absSum (bias a) : ℤ) = P.n1 := by
  set B : ℤ → ℕ := fun c => (min c (2 ^ 157) + 2 ^ 158).toNat
  have m : ∀ c, |c| ≤ P.n1 → min c (2 ^ 157) = c := fun c hc => min_eq_left ((le_abs_self c).trans (hc.trans hP.le))
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := P.le_n1
  have hc : bias a = val 160 21 (cof B P) := by
    rw [bias_eq h hP, val_cof, val_cof]; simp only [B]; rw [m _ h0, m _ h1, m _ h2, m _ h3, m _ h4, m _ h5, m _ h6, m _ h7, m _ h8, m _ h9]
  have q : PQ2 = val 160 21 (cof (fun _ => 2 ^ 158) P) := by rw [val_cof, PQ2_eq]; ring
  have p : PH = val 160 21 (cof (fun _ => 2 ^ 159) P) := by rw [PH, mul', PQ2_eq, val_cof]; ring
  have hB : ∀ i, cof B P i < 2 ^ 159 := cof_lt (by norm_num) (fun c => by simp only [B]; have := min_le_right c (2 ^ 157); norm_num at this ⊢; omega) P
  have hQ : ∀ i, cof (fun _ => 2 ^ 158) P i < 2 ^ 159 := cof_lt (by norm_num) (fun c => by norm_num) P
  have hH : ∀ i, cof (fun _ => 2 ^ 159) P i = 2 ^ 159 ∨ cof (fun _ => 2 ^ 159) P i = 0 ∧ cof B P i = 0 ∧ cof (fun _ => 2 ^ 158) P i = 0 := fun i => by
    unfold cof; split <;> simp
  have e : monus 159 PH (bias a) PQ2 +' monus 159 PH PQ2 (bias a) = val 160 21 (fun i => (cof B P i - cof (fun _ => 2 ^ 158) P i) + (cof (fun _ => 2 ^ 158) P i - cof B P i)) := by
    rw [hc, p, q, monus_val' (w := 159) (fun i _ => hB i) (fun i _ => hQ i) (fun i _ => hH i),
      monus_val' (w := 159) (fun i _ => hQ i) (fun i _ => hB i) (fun i _ => (hH i).imp id fun t => ⟨t.1, t.2.2, t.2.1⟩), add', val_add]
  have c' : ∀ c, |c| ≤ P.n1 → (((B c - 2 ^ 158) + (2 ^ 158 - B c) : ℕ) : ℤ) = |c| := fun c hc => by
    have := lane_cast hP c hc
    have e2 := geo_adist_cast (B c) c0
    rw [this, add_sub_cancel_right] at e2
    rw [← e2, show c0 = 2 ^ 158 from pow' 2 158]; rfl
  have s : ((∑ i ∈ range 21, ((cof B P i - cof (fun _ => 2 ^ 158) P i) + (cof (fun _ => 2 ^ 158) P i - cof B P i)) : ℕ) : ℤ) = P.n1 := by
    simp only [sum_range_succ, range_zero, sum_empty, cof, Nat.sub_self, zero_add, add_zero]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
      c' _ h0, c' _ h1, c' _ h2, c' _ h3, c' _ h4, c' _ h5, c' _ h6, c' _ h7, c' _ h8, c' _ h9]
    unfold Pol.n1 Pol.s1 Pol.s2; ring
  rw [absSum, e, sub', mod', show LB = 2 ^ 160 from pow' 2 160, val_modEq_sum, Nat.mod_eq_of_lt, s]
  have : (2 : ℤ) ^ 157 < 2 ^ 160 - 1 := by norm_num
  refine Int.ofNat_lt.1 ?_
  rw [s, Nat.cast_sub Nat.one_le_two_pow]; push_cast; linarith

/-- twice the center and twice the radius of the range -/
theorem rngC_eq : (rngC (bias a) : ℤ) = 2 * P.b + P.xx + P.yy + P.zz + 5 * c0 := by
  simp only [rngC, add', mul']; push_cast; rw [lane0 h hP, lane14 h hP, lane16 h hP, lane20 h hP]; ring
theorem rngR_eq : (rngR (bias a) : ℤ) = 2 * (P.s1 + P.s2) - (|P.xx| + |P.yy| + |P.zz|) := by
  have a0 := geo_adist_cast (lane (bias a) 0) c0; have a1 := geo_adist_cast (lane (bias a) 14) c0
  have a2 := geo_adist_cast (lane (bias a) 16) c0; have a3 := geo_adist_cast (lane (bias a) 20) c0
  rw [lane0 h hP, add_sub_cancel_right] at a0; rw [lane14 h hP, add_sub_cancel_right] at a1
  rw [lane16 h hP, add_sub_cancel_right] at a2; rw [lane20 h hP, add_sub_cancel_right] at a3
  have s := absSum_eq h hP
  simp only [rngR, add', mul', sub']
  have := P.s1_nonneg
  have : |P.xx| + |P.yy| + |P.zz| ≤ P.s2 := by unfold Pol.s2; have := abs_nonneg P.xy; have := abs_nonneg P.xz; have := abs_nonneg P.yz; linarith
  have := abs_nonneg P.xx; have := abs_nonneg P.yy; have := abs_nonneg P.zz; have := abs_nonneg P.b
  unfold Pol.n1 at s
  omega
end
end SigmaFifteen.Num
