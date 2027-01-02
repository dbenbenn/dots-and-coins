import Solutions.Sigma14.Tow
import Solutions.Sigma14.PartG2
/-!
# Moving cones: the integers, affine forms and their products
-/
set_option autoImplicit false
namespace SigmaFourteen.PartW
open Mov Check

noncomputable section

/-! ### Integers -/
lemma isb_eq (m n : ℕ) : isb m n = (m : ℤ) - n := by
  unfold isb
  cases h : Nat.ble n m with
  | true =>
    have h : n ≤ m := Nat.le_of_ble_eq_true h
    change ((m - n : ℕ) : ℤ) = _
    exact Nat.cast_sub h
  | false =>
    have h : ¬ n ≤ m := fun hh => by rw [Nat.ble_eq_true_of_le hh] at h; exact absurd h (by decide)
    change Int.negSucc (n - m - 1) = _
    rw [Int.negSucc_eq]; omega
lemma ing_eq (n : ℕ) : ing n = -(n : ℤ) := by unfold ing; rw [isb_eq]; simp
lemma iad_eq (a b : ℤ) : iad a b = a + b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => rfl
    | negSucc n => change isb m (n + 1) = _; rw [isb_eq, Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_natCast]; ring
  | negSucc m => cases b with
    | ofNat n => change isb n (m + 1) = _; rw [isb_eq, Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_natCast]; ring
    | negSucc n => rfl
lemma inv_eq (a : ℤ) : Mov.inv a = -a := by
  cases a with
  | ofNat m => exact ing_eq m
  | negSucc m => rfl
lemma isu_eq (a b : ℤ) : isu a b = a - b := by unfold isu; rw [iad_eq, inv_eq]; ring
lemma imu_eq (a b : ℤ) : imu a b = a * b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => rfl
    | negSucc n => change ing (m * (n + 1)) = _; rw [ing_eq, Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_natCast]; ring
  | negSucc m => cases b with
    | ofNat n => change ing ((m + 1) * n) = _; rw [ing_eq, Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_natCast]; ring
    | negSucc n => rfl
lemma iab_eq (a : ℤ) : iab a = |a| := by
  cases a with
  | ofNat m => exact (abs_of_nonneg (Int.natCast_nonneg m)).symm
  | negSucc m => rw [abs_of_neg (Int.negSucc_lt_zero m)]; rfl
lemma ipo_iff (a : ℤ) : ipo a = true ↔ 0 ≤ a := by
  cases a with
  | ofNat m => exact ⟨fun _ => Int.natCast_nonneg m, fun _ => rfl⟩
  | negSucc m => exact ⟨fun h => absurd h (by change ¬ (false = true); decide), fun h => absurd h (not_le.2 (Int.negSucc_lt_zero m))⟩
lemma ifI_eq (c : Bool) (a b : ℤ) : ifI c a b = if c = true then a else b := by cases c <;> rfl
lemma imx_eq (a b : ℤ) : imx a b = max a b := by
  unfold imx; rw [ifI_eq]; split_ifs with h
  all_goals rw [ipo_iff, isu_eq] at h
  · exact (max_eq_right (by linarith)).symm
  · exact (max_eq_left (by linarith)).symm
lemma iNat_nonneg {a : ℤ} (h : 0 ≤ a) : ((iNat a : ℕ) : ℤ) = a := by
  cases a with
  | ofNat m => rfl
  | negSucc m => exact absurd h (not_le.2 (Int.negSucc_lt_zero m))
lemma iNat_real {a : ℤ} (h : 0 ≤ a) : ((iNat a : ℕ) : ℝ) = a := by
  have := iNat_nonneg h
  exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
/-- the quotient is within one of the real one -/
lemma idi_real (a : ℤ) {d : ℤ} (hd : 0 < d) : |(idi a d : ℝ) - a / d| ≤ 1 := by
  have hD := iNat_real hd.le
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn : 0 < iNat d := by have : (0 : ℝ) < iNat d := by rw [hD]; exact hd'
                             exact_mod_cast this
  have key : ∀ m : ℕ, |((m / iNat d : ℕ) : ℝ) - m / d| ≤ 1 := fun m => by
    have u : ((m / iNat d : ℕ) : ℝ) ≤ (m : ℝ) / iNat d := Nat.cast_div_le
    have l := Nat.lt_div_mul_add (a := m) hn
    have l' : (m : ℝ) < ((m / iNat d : ℕ) : ℝ) * iNat d + iNat d := by exact_mod_cast l
    rw [hD] at u l'
    have l2 : (m : ℝ) / d ≤ ((m / iNat d : ℕ) : ℝ) + 1 := by rw [div_le_iff₀ hd']; linarith
    rw [abs_le]; constructor <;> linarith
  cases a with
  | ofNat m =>
    have : idi (Int.ofNat m) d = ((m / iNat d : ℕ) : ℤ) := rfl
    rw [this]; exact key m
  | negSucc m =>
    have : idi (Int.negSucc m) d = ing ((m + 1) / iNat d) := rfl
    rw [this, ing_eq, Int.negSucc_eq]
    have := key (m + 1)
    rw [Nat.cast_add, Nat.cast_one] at this
    rw [Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_add, Int.cast_natCast, Int.cast_one]
    have e : ∀ x y : ℝ, |-x - -(y) / d| = |x - y / d| := fun x y => by rw [← abs_neg]; congr 1; ring
    first | exact (e _ _).trans_le this | (rw [show (-1 - (m : ℝ)) = -((m : ℝ) + 1) by ring]; exact (e _ _).trans_le this)
lemma fo_eq (a : ℤ) (k : ℤ → ℕ) : fo a k = k a := by
  cases a with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl
lemma fA_eq (x : Af) (k : Af → ℕ) : fA x k = k x := by unfold fA; rw [fo_eq, fo_eq, fo_eq]
lemma iff_eq (c : Bool) (a b : ℕ) : Mov.iff c a b = if c = true then a else b := by cases c <;> rfl

/-! ### Going on with a value -/
/-- the function fails or goes on with a value with the property `P` -/
def Rz {α : Type} (R : ℕ) (r : α → ℕ) (P : α → Prop) : Prop := R = BIG ∨ ∃ x, R = r x ∧ P x
/-- the same with nothing to go on with -/
def Ry (R r : ℕ) (P : Prop) : Prop := R = BIG ∨ R = r ∧ P

lemma Rz.bind {α β : Type} {R : ℕ} {f : α → ℕ} {r : β → ℕ} {P : α → Prop} {Q : β → Prop} (h : Rz R f P) (H : ∀ x, P x → Rz (f x) r Q) : Rz R r Q := by
  rcases h with h | ⟨x, e, p⟩
  · exact .inl h
  · rw [e]; exact H x p
lemma Rz.bindy {α : Type} {R r : ℕ} {f : α → ℕ} {P : α → Prop} {Q : Prop} (h : Rz R f P) (H : ∀ x, P x → Ry (f x) r Q) : Ry R r Q := by
  rcases h with h | ⟨x, e, p⟩
  · exact .inl h
  · rw [e]; exact H x p
lemma Rz.mk' {α : Type} {r : α → ℕ} {P : α → Prop} (x : α) (h : P x) : Rz (r x) r P := .inr ⟨x, rfl, h⟩
lemma Rz.big {α : Type} {r : α → ℕ} {P : α → Prop} : Rz BIG r P := .inl rfl
lemma Rz.mono {α : Type} {R : ℕ} {r : α → ℕ} {P Q : α → Prop} (h : Rz R r P) (H : ∀ x, P x → Q x) : Rz R r Q := by
  rcases h with h | ⟨x, e, p⟩
  exacts [.inl h, .inr ⟨x, e, H x p⟩]
/-- a test before going on -/
lemma Rz.test {α : Type} {c : Bool} {a : ℕ} {r : α → ℕ} {P : α → Prop} (H : c = true → Rz a r P) : Rz (Mov.iff c a BIG) r P := by
  rw [iff_eq]; split_ifs with h
  exacts [H h, .inl rfl]
lemma Ry.test {c : Bool} {a r : ℕ} {P : Prop} (H : c = true → Ry a r P) : Ry (Mov.iff c a BIG) r P := by
  rw [iff_eq]; split_ifs with h
  exacts [H h, .inl rfl]

/-! ### Affine forms on the box -/
def ev (x : Af) (s t : ℝ) : ℝ := x.c + s * x.a + t * x.b

lemma ev_aad (x y : Af) (s t : ℝ) : ev (aad x y) s t = ev x s t + ev y s t := by
  simp only [ev, aad, iad_eq]; push_cast; ring
lemma ev_asu (x y : Af) (s t : ℝ) : ev (asu x y) s t = ev x s t - ev y s t := by
  simp only [ev, asu, isu_eq]; push_cast; ring
lemma ev_acs (c : ℤ) (s t : ℝ) : ev (acs c) s t = c := by simp [ev, acs]

lemma rad_eq (x : Af) : ((rad x : ℤ) : ℝ) = max |(x.a : ℝ)| |(x.b : ℝ)| := by
  unfold rad; rw [imx_eq, iab_eq, iab_eq]; push_cast; rfl
lemma rad_nonneg (x : Af) : (0 : ℝ) ≤ rad x := by rw [rad_eq]; exact (abs_nonneg _).trans (le_max_left _ _)

variable {s t : ℝ}

lemma dev_le (x : Af) (hst : |s| + |t| ≤ 1) : |s * (x.a : ℝ) + t * x.b| ≤ rad x := by
  rw [rad_eq]; exact PartG.lin_le hst (le_max_left _ _) (le_max_right _ _)
lemma le_hiA (x : Af) (hst : |s| + |t| ≤ 1) : ev x s t ≤ hiA x := by
  have := (abs_le.1 (dev_le x hst)).2
  unfold hiA ev; rw [iad_eq]; push_cast; linarith
lemma loA_le (x : Af) (hst : |s| + |t| ≤ 1) : (loA x : ℝ) ≤ ev x s t := by
  have := (abs_le.1 (dev_le x hst)).1
  unfold loA ev; rw [isu_eq]; push_cast; linarith

lemma qX_ge (x y : Af) : |(x.a : ℝ) * y.b + x.b * y.a| ≤ 2 * (qX x y : ℝ) := by
  have h0 : (0 : ℤ) ≤ |x.a * y.b + x.b * y.a| := abs_nonneg _
  have e : qX x y = (((iNat |x.a * y.b + x.b * y.a| + 1) / 2 : ℕ) : ℤ) := by
    unfold qX; rw [iab_eq, iad_eq, imu_eq, imu_eq]; rfl
  have h1 := iNat_nonneg h0
  have h2 : |x.a * y.b + x.b * y.a| ≤ 2 * qX x y := by rw [e]; omega
  exact_mod_cast h2
lemma qX_nonneg (x y : Af) : (0 : ℝ) ≤ qX x y := by have := (abs_nonneg _).trans (qX_ge x y); linarith

lemma quad_le {A B X M : ℝ} (hst : |s| + |t| ≤ 1) (hA : A ≤ M) (hB : B ≤ M) (hX : |X| ≤ 2 * M) : s ^ 2 * A + t ^ 2 * B + s * t * X ≤ M := by
  have hM : 0 ≤ M := by have := (abs_nonneg _).trans hX; linarith
  have h1 : s * t * X ≤ |s| * |t| * (2 * M) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]; gcongr
  have h2 : (|s| + |t|) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hst
  have h3 : s ^ 2 * A ≤ s ^ 2 * M := by gcongr
  have h4 : t ^ 2 * B ≤ t ^ 2 * M := by gcongr
  have h5 : (|s| + |t|) ^ 2 * M ≤ 1 * M := by gcongr
  have e : (|s| + |t|) ^ 2 * M = s ^ 2 * M + t ^ 2 * M + |s| * |t| * (2 * M) := by rw [add_sq, sq_abs, sq_abs]; ring
  linarith

lemma qU_eq (x y : Af) : ((qU x y : ℤ) : ℝ) = max (max ((x.a : ℝ) * y.a) (x.b * y.b)) (qX x y) := by
  unfold qU; rw [imx_eq, imx_eq, imu_eq, imu_eq]; push_cast; rfl
lemma qD_eq (x y : Af) : ((qD x y : ℤ) : ℝ) = max (max (-((x.a : ℝ) * y.a)) (-(x.b * y.b))) (qX x y) := by
  unfold qD; rw [imx_eq, imx_eq, imu_eq, imu_eq, inv_eq, inv_eq]; push_cast; rfl
lemma qU_nonneg (x y : Af) : (0 : ℝ) ≤ qU x y := by rw [qU_eq]; exact (qX_nonneg x y).trans (le_max_right _ _)
lemma qD_nonneg (x y : Af) : (0 : ℝ) ≤ qD x y := by rw [qD_eq]; exact (qX_nonneg x y).trans (le_max_right _ _)

lemma ev_mul (x y : Af) (s t : ℝ) : ev x s t * ev y s t = ev (pr x y) s t + (s ^ 2 * ((x.a : ℝ) * y.a) + t ^ 2 * (x.b * y.b) + s * t * (x.a * y.b + x.b * y.a)) := by
  simp only [ev, pr, iad_eq, imu_eq]; push_cast; ring
lemma mul_le_pr (x y : Af) (hst : |s| + |t| ≤ 1) : ev x s t * ev y s t ≤ ev (pr x y) s t + qU x y := by
  rw [ev_mul]
  have := quad_le (A := (x.a : ℝ) * y.a) (B := x.b * y.b) (X := x.a * y.b + x.b * y.a) (M := qU x y) hst (by rw [qU_eq]; exact (le_max_left _ _).trans (le_max_left _ _))
    (by rw [qU_eq]; exact (le_max_right _ _).trans (le_max_left _ _)) ((qX_ge x y).trans (by rw [qU_eq]; linarith [le_max_right (max ((x.a : ℝ) * y.a) (x.b * y.b)) (qX x y)]))
  linarith
lemma pr_le_mul (x y : Af) (hst : |s| + |t| ≤ 1) : ev (pr x y) s t - qD x y ≤ ev x s t * ev y s t := by
  rw [ev_mul]
  have := quad_le (A := -((x.a : ℝ) * y.a)) (B := -(x.b * y.b)) (X := -(x.a * y.b + x.b * y.a)) (M := qD x y) hst (by rw [qD_eq]; exact (le_max_left _ _).trans (le_max_left _ _))
    (by rw [qD_eq]; exact (le_max_right _ _).trans (le_max_left _ _)) (by rw [abs_neg]; exact (qX_ge x y).trans (by rw [qD_eq]; linarith [le_max_right (max (-((x.a : ℝ) * y.a)) (-(x.b * y.b))) (qX x y)]))
  linarith

end
end SigmaFourteen.PartW
