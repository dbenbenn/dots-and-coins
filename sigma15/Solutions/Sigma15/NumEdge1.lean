import Solutions.Sigma15.NumEdgeS
import Solutions.Sigma15.NumLane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
/-!
# Polynomials as lists: values and bounds
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num

/-- the value at `x` of the polynomial with the coefficients `e a` -/
def evG {α : Type} (e : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a :: p => e a + x * evG e x p
/-- the value of a polynomial -/
def ev (p : List ℤ) (x : ℝ) : ℝ := evG (fun a : ℤ => (a : ℝ)) x p
/-- the value in two variables -/
def ev2 (p : List (List ℤ)) (x y : ℝ) : ℝ := evG (fun r => ev r x) y p

section G
variable {α β : Type} {e : α → ℝ} {f : α → α → α} {s : ℕ → α → α} {z : α}

theorem evG_add (hf : ∀ a b, e (f a b) = e a + e b) (x : ℝ) (p q : List α) : evG e x (addG f p q) = evG e x p + evG e x q := by
  induction p generalizing q with
  | nil => simp [addG, evG]
  | cons a p ih => cases q with
    | nil => simp [addG, evG]
    | cons b q => simp only [addG, evG, hf, ih]; ring
theorem evG_map {e' : β → ℝ} {g : α → β} {k : ℝ} (hg : ∀ a, e' (g a) = k * e a) (x : ℝ) (p : List α) : evG e' x (mapG g p) = k * evG e x p := by
  induction p with
  | nil => simp [mapG, evG]
  | cons a p ih => simp only [mapG, evG, hg, ih]; ring

/-- the value of a combination of `cos (k φ), cos ((k + 1) φ), …` -/
def evC (e : α → ℝ) (φ : ℝ) : ℝ → List α → ℝ
  | _, [] => 0
  | k, a :: p => e a * Real.cos (k * φ) + evC e φ (k + 1) p
theorem evC_add (hf : ∀ a b, e (f a b) = e a + e b) (φ k : ℝ) (p q : List α) : evC e φ k (addG f p q) = evC e φ k p + evC e φ k q := by
  induction p generalizing q k with
  | nil => simp [addG, evC]
  | cons a p ih => cases q with
    | nil => simp [addG, evC]
    | cons b q => simp only [addG, evC, hf, ih]; ring
theorem evC_two (φ k : ℝ) (p : List α) : 2 * Real.cos φ * evC e φ k p = evC e φ (k + 1) p + evC e φ (k - 1) p := by
  induction p generalizing k with
  | nil => simp [evC]
  | cons a p ih =>
    have h : 2 * Real.cos φ * Real.cos (k * φ) = Real.cos ((k + 1) * φ) + Real.cos ((k - 1) * φ) := by
      rw [show (k + 1) * φ = k * φ + φ by ring, show (k - 1) * φ = k * φ - φ by ring, Real.cos_add, Real.cos_sub]; ring
    simp only [evC, mul_add, ih]
    rw [show k + 1 - 1 = k by ring, show k - 1 + 1 = k by ring]
    linear_combination e a * h
theorem evC_dbl (hf : ∀ a b, e (f a b) = e a + e b) (hz : e z = 0) (φ : ℝ) (p : List α) : evC e φ 0 (dblX f z p) = 2 * Real.cos φ * evC e φ 0 p := by
  rw [evC_two, dblX, evC_add hf, evC_add hf]
  have h : evC e φ 0 (tlG p) = evC e φ (0 - 1) p - e (hdG z p) * Real.cos φ := by
    cases p with
    | nil => simp [tlG, hdG, evC, hz]
    | cons a p => simp only [tlG, hdG, evC, zero_sub, neg_mul, one_mul, Real.cos_neg, neg_add_cancel]; ring
  rw [h]
  simp only [evC, hz]; norm_num
/-- **The Chebyshev basis** -/
theorem evC_ch (hf : ∀ a b, e (f a b) = e a + e b) (hz : e z = 0) (hs : ∀ k a, e (s k a) = k * e a) (φ : ℝ) (p : List α) :
    evC e φ 0 (chG f s z p) = 2 ^ lenG p * evG e (Real.cos φ) p := by
  induction p with
  | nil => simp [chG, evC, evG]
  | cons a p ih =>
    rw [chG, evC_add hf, evC_dbl hf hz, ih]
    simp only [evC, evG, hs, lenG, shl', add']
    push_cast
    rw [zero_mul, Real.cos_zero]; ring
end G

/-! ### One variable -/
section one
variable (x : ℝ) (p q : List ℤ)
theorem ev_addL : ev (addL p q) x = ev p x + ev q x := evG_add (fun a b => by push_cast [show Int.add a b = a + b from rfl]; rfl) x p q
theorem ev_smL (c : ℕ) : ev (smL c p) x = c * ev p x := evG_map (fun a => by push_cast [show Int.mul (Int.ofNat c) a = (c : ℤ) * a from rfl]; rfl) x p
theorem ev_negL : ev (negL p) x = - ev p x := by
  rw [← neg_one_mul]; exact evG_map (fun a => by push_cast [show Int.neg a = -a from rfl]; ring) x p
theorem ev_mulL : ev (mulL p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mulL, ev, evG]
  | cons a p ih =>
    have h1 : ev (mapG (Int.mul a) q) x = a * ev q x := evG_map (fun b => by push_cast [show Int.mul a b = a * b from rfl]; rfl) x q
    have h2 : ev (Int.ofNat 0 :: mulL p q) x = x * ev (mulL p q) x := by simp [ev, evG]
    have h3 : ev (a :: p) x = a + x * ev p x := rfl
    rw [mulL, ev_addL, h1, h2, ih, h3]; ring
theorem ev_cons (a : ℤ) : ev (a :: p) x = a + x * ev p x := rfl
theorem ev_one (a : ℤ) : ev [a] x = a := by simp [ev, evG]
theorem ev_der : HasDerivAt (ev p) (ev (derL p) x) x := by
  induction p with
  | nil => exact hasDerivAt_const x 0
  | cons a p ih =>
    have h2 : ev (Int.ofNat 0 :: derL p) x = x * ev (derL p) x := by simp [ev, evG]
    rw [derL, ev_addL, h2]
    exact (((hasDerivAt_id x).mul ih).const_add (a : ℝ)).congr_deriv (by simp)
end one

theorem evC_sabs (φ k : ℝ) (p : List ℤ) : |evC (fun a : ℤ => (a : ℝ)) φ k p| ≤ sabs p := by
  induction p generalizing k with
  | nil => simp [evC, sabs]
  | cons a p ih =>
    have e : ((sabs (a :: p) : ℕ) : ℝ) = |(a : ℝ)| + sabs p := by
      simp only [sabs, add']; push_cast [Nat.cast_natAbs]; rfl
    rw [e, evC]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih _))
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
theorem shift_bd {v : ℝ} {n k : ℕ} (h : |2 ^ k * v| ≤ n) : |v| ≤ ((n >>' k +' 1 : ℕ) : ℝ) := by
  have p : (0 : ℝ) < 2 ^ k := by positivity
  rw [abs_mul, abs_of_pos p] at h
  have : (n : ℝ) ≤ 2 ^ k * ((n / 2 ^ k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_mul_div_succ n (Nat.two_pow_pos k)).le
  rw [add', shr']
  exact le_of_mul_le_mul_left (h.trans this) p
/-- **Bound of a polynomial** -/
theorem bd1_ok {x : ℝ} (hx : |x| ≤ 1) (p : List ℤ) : |ev p x| ≤ bd1 p := by
  have a := abs_le.1 hx
  refine shift_bd ?_
  have := evC_sabs (Real.arccos x) 0 (chG Int.add (fun c => Int.mul (Int.ofNat c)) (Int.ofNat 0) p)
  rw [evC_ch (fun a b => by push_cast [show Int.add a b = a + b from rfl]; rfl) (by simp) (fun k a => by push_cast [show Int.mul (Int.ofNat k) a = (k : ℤ) * a from rfl]; rfl),
    Real.cos_arccos a.1 a.2] at this
  exact this

/-! ### Two variables -/
section two
variable (x y : ℝ) (p q : List (List ℤ))
theorem ev2_addR : ev2 (addR p q) x y = ev2 p x y + ev2 q x y := evG_add (fun a b => ev_addL x a b) y p q
theorem ev2_smR (c : ℕ) : ev2 (smR c p) x y = c * ev2 p x y := evG_map (fun a => ev_smL x a c) y p
theorem ev2_negR : ev2 (negR p) x y = - ev2 p x y := by
  rw [← neg_one_mul]; exact evG_map (fun a => by rw [ev_negL, neg_one_mul]) y p
theorem ev2_mulR : ev2 (mulR p q) x y = ev2 p x y * ev2 q x y := by
  induction p with
  | nil => simp [mulR, ev2, evG]
  | cons a p ih =>
    have h1 : ev2 (mapG (mulL a) q) x y = ev a x * ev2 q x y := evG_map (fun b => ev_mulL x a b) y q
    have h2 : ev2 ([] :: mulR p q) x y = y * ev2 (mulR p q) x y := by simp [ev2, evG, ev]
    have h3 : ev2 (a :: p) x y = ev a x + y * ev2 p x y := rfl
    rw [mulR, ev2_addR, h1, h2, ih, h3]; ring
theorem ev2_cons (a : List ℤ) : ev2 (a :: p) x y = ev a x + y * ev2 p x y := rfl
theorem ev2_one (a : List ℤ) : ev2 [a] x y = ev a x := by simp [ev2, evG]
end two
theorem evC_sbd {x : ℝ} (hx : |x| ≤ 1) (φ k : ℝ) (p : List (List ℤ)) : |evC (fun r => ev r x) φ k p| ≤ sbd p := by
  induction p generalizing k with
  | nil => simp [evC, sbd]
  | cons a p ih =>
    have e : ((sbd (a :: p) : ℕ) : ℝ) = bd1 a + sbd p := by simp only [sbd, add']; push_cast; rfl
    rw [e, evC]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih _))
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (bd1_ok hx a)
/-- **Bound of a polynomial in two variables** -/
theorem bd2_ok {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (p : List (List ℤ)) : |ev2 p x y| ≤ bd2 p := by
  have a := abs_le.1 hy
  refine shift_bd ?_
  have := evC_sbd hx (Real.arccos y) 0 (chG addL smL [] p)
  rw [evC_ch (e := fun r => ev r x) (fun a b => ev_addL x a b) (by simp [ev, evG]) (fun k a => ev_smL x a k), Real.cos_arccos a.1 a.2] at this
  exact this

/-- the values at the ends, and the range -/
theorem valP_ok (p : List ℤ) : ev p 1 = valP p := by
  induction p with
  | nil => simp [ev, evG, valP]
  | cons a p ih => rw [ev_cons, ih, valP, one_mul]; push_cast [show Int.add a (valP p) = a + valP p from rfl]; rfl
theorem valM_ok (p : List ℤ) : ev p (-1) = valM p := by
  induction p with
  | nil => simp [ev, evG, valM]
  | cons a p ih =>
    rw [ev_cons, ih, valM]
    have : (Int.add a (Int.neg (valM p)) : ℤ) = a + -valM p := rfl
    rw [this]; push_cast; ring
theorem ev_sabs {x : ℝ} (hx : |x| ≤ 1) (p : List ℤ) : |ev p x| ≤ sabs p := by
  induction p with
  | nil => simp [ev, evG, sabs]
  | cons a p ih =>
    have e : ((sabs (a :: p) : ℕ) : ℝ) = |(a : ℝ)| + sabs p := by simp only [sabs, add']; push_cast [Nat.cast_natAbs]; rfl
    rw [e, ev_cons]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans ih
theorem leZ_ok {a : ℕ} {b : ℤ} (h : leZ a b = true) : (a : ℝ) ≤ b := by
  cases b with
  | ofNat n => simp only [leZ, Nat.ble_eq] at h; rw [Int.ofNat_eq_natCast]; exact_mod_cast h
  | negSucc n => simp [leZ] at h
theorem geZ_ok {a : ℕ} {b : ℤ} (h : geZ b a = true) : (b : ℝ) ≤ a := by
  cases b with
  | ofNat n => simp only [geZ, Nat.ble_eq] at h; rw [Int.ofNat_eq_natCast]; exact_mod_cast h
  | negSucc n => exact_mod_cast ((Int.negSucc_lt_zero n).le.trans (Int.natCast_nonneg a))
theorem ev_range {x : ℝ} (hx : |x| ≤ 1) {p : List ℤ} {a b : ℕ} (h0 : leZ (a +' sabs (tlG p)) (hdG (Int.ofNat 0) p) = true)
    (h1 : geZ (Int.add (hdG (Int.ofNat 0) p) (Int.ofNat (sabs (tlG p)))) b = true) : (a : ℝ) ≤ ev p x ∧ ev p x ≤ b := by
  have h0 := leZ_ok h0
  have h1 := geZ_ok h1
  rw [show (Int.add (hdG (Int.ofNat 0) p) (Int.ofNat (sabs (tlG p))) : ℤ) = hdG (Int.ofNat 0) p + (sabs (tlG p) : ℤ) from rfl] at h1
  rw [add'] at h0
  push_cast at h0 h1
  cases p with
  | nil => simp only [ev, evG, hdG, tlG, sabs, Int.ofNat_eq_natCast] at *; push_cast at *; constructor <;> linarith
  | cons c p =>
    simp only [hdG, tlG] at h0 h1
    have t : |x * ev p x| ≤ sabs p := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (ev_sabs hx p)
    have t := abs_le.1 t
    rw [ev_cons]; constructor <;> linarith
end SigmaFifteen.Num
