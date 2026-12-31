import Solutions.Sigma15.OneSpec
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Algebra.Order.Floor.Semifield
/-!
# Weights, part 1: the grid of atoms, the densities, and the exactness of the recursions
-/
set_option autoImplicit false
open MeasureTheory SigmaFourteen Finset
namespace SigmaFifteen.One
open SigmaFifteen SigmaFifteen.OneArc
noncomputable section

/-! ### The grid -/
/-- line `j` of the grid in `λ` -/
def gl (j : ℕ) : ℝ := (bA + 9 * j : ℕ) / 2 ^ (8 + Dm)
/-- line `i` of the grid in `w` -/
def gw (i : ℕ) : ℝ := i / (48 * 2 ^ Dm)
/-- the rectangle of atoms `[i, i + z) × [j, j + z')` -/
def Rc (i j z z' : ℕ) : Set PQ := LW (gl j) (gl (j + z')) (gw i) (gw (i + z))
/-- the atom of a point -/
def ai (y : PQ) : ℕ := ⌊y.2 / y.1 * (48 * 2 ^ Dm)⌋₊
def aj (y : PQ) : ℕ := ⌊(y.1 * 2 ^ (8 + Dm) - bA) / 9⌋₊

theorem bA_eq : (bA : ℝ) = 220 * 2 ^ Dm := by unfold bA; push_cast; ring
theorem gl_pos (j : ℕ) : 0 < gl j := by
  have : 0 < bA := by unfold bA; positivity
  unfold gl; positivity
theorem gl_mono {j j' : ℕ} (h : j ≤ j') : gl j ≤ gl j' := by unfold gl; gcongr
theorem gw_mono {j j' : ℕ} (h : j ≤ j') : gw j ≤ gw j' := by unfold gw; gcongr
theorem gw_nonneg (i : ℕ) : 0 ≤ gw i := by unfold gw; positivity
theorem gl_zero : gl 0 = 1 - 9 / 64 := by
  unfold gl; push_cast; rw [bA_eq, pow_add]; field_simp; ring
theorem gl_top : gl (4 * 2 ^ Dm) = 1 := by
  unfold gl; push_cast; rw [bA_eq, pow_add]; field_simp; norm_num
theorem gw_top : gw (16 * 2 ^ Dm) = 1 / 3 := by
  unfold gw; push_cast; field_simp; norm_num
theorem gw_zero : gw 0 = 0 := by simp [gw]

theorem mem_Rc {i j z z' : ℕ} {y : PQ} (h : y ∈ Rc i j z z') : 0 < y.1 ∧ gl j ≤ y.1 ∧ y.1 < gl (j + z') ∧ gw i ≤ y.2 / y.1 ∧ y.2 / y.1 < gw (i + z) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := h
  have p := (gl_pos j).trans_le a
  exact ⟨p, a, b, by rwa [le_div_iff₀ p, mul_comm], by rwa [div_lt_iff₀ p, mul_comm]⟩

/-- the atom of a point of a rectangle belongs to it, and contains the point -/
theorem atom_mem {i j z z' : ℕ} {y : PQ} (h : y ∈ Rc i j z z') :
    i ≤ ai y ∧ ai y < i + z ∧ j ≤ aj y ∧ aj y < j + z' ∧ y ∈ Rc (ai y) (aj y) 1 1 := by
  obtain ⟨p, a, b, c, d⟩ := mem_Rc h
  have k1 : (0 : ℝ) < 48 * 2 ^ Dm := by positivity
  have k2 : (0 : ℝ) < 2 ^ (8 + Dm) := by positivity
  have c' : (i : ℝ) ≤ y.2 / y.1 * (48 * 2 ^ Dm) := by unfold gw at c; rwa [div_le_iff₀ k1] at c
  have d' : y.2 / y.1 * (48 * 2 ^ Dm) < (i + z : ℕ) := by unfold gw at d; rwa [lt_div_iff₀ k1] at d
  have a' : (j : ℝ) ≤ (y.1 * 2 ^ (8 + Dm) - bA) / 9 := by
    unfold gl at a; rw [div_le_iff₀ k2] at a; push_cast at a; linarith
  have b' : (y.1 * 2 ^ (8 + Dm) - bA) / 9 < (j + z' : ℕ) := by
    unfold gl at b; rw [lt_div_iff₀ k2] at b; push_cast at b ⊢; linarith
  have n1 := (Nat.cast_nonneg (α := ℝ) i).trans c'
  have n2 := (Nat.cast_nonneg (α := ℝ) j).trans a'
  refine ⟨Nat.le_floor c', (Nat.floor_lt n1).2 d', Nat.le_floor a', (Nat.floor_lt n2).2 b', ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · have := Nat.floor_le n2; unfold gl; rw [div_le_iff₀ k2]; push_cast; unfold aj; linarith
  · have := Nat.lt_floor_add_one ((y.1 * 2 ^ (8 + Dm) - bA) / 9); unfold gl; rw [lt_div_iff₀ k2]; push_cast; unfold aj; linarith
  · have := Nat.floor_le n1; rw [mul_comm, ← le_div_iff₀ p]; unfold gw; rw [div_le_iff₀ k1]; exact this
  · have := Nat.lt_floor_add_one (y.2 / y.1 * (48 * 2 ^ Dm)); rw [mul_comm, ← div_lt_iff₀ p]; unfold gw; rw [lt_div_iff₀ k1]; push_cast; exact this

/-! ### Bands -/
theorem band_mono {i j i' j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') : band i j ≤ band i' j' := by unfold band; dsimp only; gcongr
theorem band_eq (i j : ℕ) : band i j = ⌊36 * (gl j ^ 2 * (1 + 3 * gw i ^ 2))⌋₊ := by
  have e : 36 * (gl j ^ 2 * (1 + 3 * gw i ^ 2)) = ((36 * ((bA + 9 * j) * (bA + 9 * j)) * (bB + i * i) : ℕ) : ℝ) / (bC : ℕ) := by
    unfold gl gw bB bC; push_cast
    have h4 : (4 : ℝ) ^ Dm = (2 ^ Dm) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4, pow_add]; field_simp; ring
  rw [e, Nat.floor_div_eq_div]; rfl
theorem nsq_eq {y : PQ} (h : 0 < y.1) : nsq y = y.1 ^ 2 * (1 + 3 * (y.2 / y.1) ^ 2) := by unfold nsq; field_simp
/-- the band of a point lies between those of the corners of its atom -/
theorem band_pt {i j z z' : ℕ} {y : PQ} (h : y ∈ Rc i j z z') : band i j ≤ ⌊36 * nsq y⌋₊ ∧ ⌊36 * nsq y⌋₊ ≤ band (i + z) (j + z') := by
  obtain ⟨p, a, b, c, d⟩ := mem_Rc h
  have := gw_nonneg i; have := gl_pos j
  rw [band_eq, band_eq, nsq_eq p]
  have h2 := (gw_nonneg i).trans c
  constructor <;> apply Nat.floor_le_floor <;> gcongr

theorem cU_anti : ∀ a < 13, ∀ b < 13, a ≤ b → cU.getD b 0 ≤ cU.getD a 0 := by decide
theorem cA_anti : ∀ a < 13, ∀ b < 13, a ≤ b → cA.getD b 0 ≤ cA.getD a 0 := by decide
theorem cU_le : ∀ a < 13, cA.getD a 0 ≤ cU.getD a 0 ∧ cU.getD a 0 ≤ 2 ^ 20 := by decide
theorem getD_big {c : Array ℕ} (hc : c.size = 12) {b : ℕ} (h : 12 ≤ b) : c.getD b 0 = 0 := by
  simp [Array.getD, hc, Nat.not_lt.2 h]
theorem anti_of {c : Array ℕ} (hc : c.size = 12) (h : ∀ a < 13, ∀ b < 13, a ≤ b → c.getD b 0 ≤ c.getD a 0) {a b : ℕ} (hab : a ≤ b) : c.getD b 0 ≤ c.getD a 0 := by
  by_cases hb : 12 ≤ b
  · rw [getD_big hc hb]; exact Nat.zero_le _
  · exact h a (by omega) b (by omega) hab
theorem cU_antitone {a b : ℕ} (h : a ≤ b) : cU.getD b 0 ≤ cU.getD a 0 := anti_of rfl cU_anti h
theorem cA_antitone {a b : ℕ} (h : a ≤ b) : cA.getD b 0 ≤ cA.getD a 0 := anti_of rfl cA_anti h
theorem cA_le_cU (a : ℕ) : cA.getD a 0 ≤ cU.getD a 0 ∧ cU.getD a 0 ≤ 2 ^ 20 := by
  by_cases h : 12 ≤ a
  · rw [getD_big rfl h, getD_big rfl h]; simp
  · exact cU_le a (by omega)
theorem cof_le {c : Array ℕ} (h : ∀ a, c.getD a 0 ≤ 2 ^ 20) (b : ℕ) : cof c b ≤ 2 ^ 20 := by unfold cof; split_ifs; exacts [Nat.zero_le _, h _]
theorem cC_le (b : ℕ) : cC b ≤ 2 ^ 20 := (Nat.sub_le _ _).trans (cof_le (fun a => (cA_le_cU a).2) b)

/-! ### The densities -/
/-- coefficient of an atom in `uD`: blocks of side 32 beginning in band 40 or more have one coefficient -/
def qU (i j : ℕ) : ℕ := if 40 ≤ band (32 * (i / 32)) (32 * (j / 32)) then cof cU (band (32 * (i / 32)) (32 * (j / 32))) else
  if band (i + 1) (j + 1) < 36 then 0 else cof cU (max 36 (band i j))
def qM (i j : ℕ) : ℕ := if band i j < 36 then 0 else cof cA (band (i + 1) (j + 1))
/-- blocks of side `2^e` -/
def qC (e i j : ℕ) : ℕ :=
  let I := 2 ^ e * (i / 2 ^ e); let J := 2 ^ e * (j / 2 ^ e)
  if band I J < 36 || band I J + 1 < band (I + 2 ^ e) (J + 2 ^ e) then 0 else min (cC (band I J)) (cC (band (I + 2 ^ e) (J + 2 ^ e)))
/-- the density with coefficients `q`, unit `2^-20` -/
def den (q : ℕ → ℕ → ℕ) (y : PQ) : ℝ := q (ai y) (aj y) / 2 ^ 20
/-- `a + c` from above -/
def uD : PQ → ℝ := den qU
/-- `a` from below -/
def vD : PQ → ℝ := den qM
/-- `c` from below -/
def tD (e : ℕ) : PQ → ℝ := den (qC e)

theorem qU_le (i j : ℕ) : qU i j ≤ 2 ^ 20 := by unfold qU; split_ifs <;> first | exact Nat.zero_le _ | exact cof_le (fun a => (cA_le_cU a).2) _
theorem qM_le (i j : ℕ) : qM i j ≤ 2 ^ 20 := by unfold qM; split_ifs <;> first | exact Nat.zero_le _ | exact cof_le (fun a => (cA_le_cU a).1.trans (cA_le_cU a).2) _
theorem qC_le (e i j : ℕ) : qC e i j ≤ 2 ^ 20 := by unfold qC; dsimp only; split_ifs <;> first | exact Nat.zero_le _ | exact (min_le_left _ _).trans (cC_le _)

theorem den_ok {q : ℕ → ℕ → ℕ} (h : ∀ i j, q i j ≤ 2 ^ 20) : Dens (den q) where
  meas := by
    have h1 : Measurable ai := Nat.measurable_floor.comp ((measurable_snd.div measurable_fst).mul_const _)
    have h2 : Measurable aj := Nat.measurable_floor.comp (((measurable_fst.mul_const _).sub_const _).div_const _)
    have h3 : Measurable fun p : ℕ × ℕ => (q p.1 p.2 : ℝ) / 2 ^ 20 := measurable_of_countable _
    exact h3.comp (h1.prodMk h2)
  nn y := by unfold den; positivity
  le y := by unfold den; rw [div_le_one (by positivity)]; exact_mod_cast h _ _
theorem uD_ok : Dens uD := den_ok qU_le
theorem vD_ok : Dens vD := den_ok qM_le
theorem tD_ok (e : ℕ) : Dens (tD e) := den_ok (qC_le e)

theorem HB_eq : HB = Rc 0 0 (16 * 2 ^ Dm) (4 * 2 ^ Dm) := by unfold HB Rc; rw [zero_add, zero_add, gl_zero, gl_top, gw_zero, gw_top]

theorem in_block {i j z z' : ℕ} {y : PQ} (h : y ∈ Rc i j z z') (m : ℕ) (hm : 0 < m) :
    y ∈ Rc (m * (ai y / m)) (m * (aj y / m)) m m := by
  obtain ⟨-, -, -, -, hy⟩ := atom_mem h
  obtain ⟨⟨a, b⟩, c, d⟩ := hy
  have p := (gl_pos _).trans_le a
  have e1 := Nat.mul_div_le (ai y) m; have e2 := Nat.lt_mul_div_succ (ai y) hm
  have e3 := Nat.mul_div_le (aj y) m; have e4 := Nat.lt_mul_div_succ (aj y) hm
  rw [mul_add, mul_one] at e2 e4
  exact ⟨⟨(gl_mono e3).trans a, b.trans_le (gl_mono e4)⟩, (mul_le_mul_of_nonneg_left (gw_mono e1) p.le).trans c, d.trans_le (mul_le_mul_of_nonneg_left (gw_mono e2) p.le)⟩

theorem uD_ge {y : PQ} (h : y ∈ HB) (h1 : 1 ≤ nsq y) : dU (bn y) ≤ uD y := by
  rw [HB_eq] at h
  have b36 : 36 ≤ ⌊36 * nsq y⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hb := (band_pt (in_block h 32 (by norm_num))).1
  obtain ⟨-, -, -, -, hy⟩ := atom_mem h
  have ha := band_pt hy
  unfold uD den dU bn
  gcongr
  unfold qU cof
  rw [if_neg (by omega : ¬ band (ai y + 1) (aj y + 1) < 36)]
  split_ifs <;> first | omega | (apply cU_antitone; omega)
theorem vD_le {y : PQ} (h : y ∈ HB) : vD y ≤ dA (bn y) := by
  rw [HB_eq] at h
  obtain ⟨-, -, -, -, hy⟩ := atom_mem h
  have ha := band_pt hy
  unfold vD den dA bn
  gcongr
  unfold qM cof
  split_ifs <;> first | exact Nat.zero_le _ | (apply cA_antitone; omega)
theorem vD_zero {y : PQ} (h : y ∈ HB) (h1 : nsq y < 1) : vD y = 0 := by
  rw [HB_eq] at h
  obtain ⟨-, -, -, -, hy⟩ := atom_mem h
  have ha := band_pt hy
  have : ⌊36 * nsq y⌋₊ < 36 := (Nat.floor_lt (by unfold nsq; positivity)).2 (by push_cast; linarith)
  unfold vD den qM; rw [if_pos (by omega)]; simp
theorem tD_le (e : ℕ) {y : PQ} (h : y ∈ HB) : tD e y ≤ dU (bn y) - dA (bn y) := by
  rw [HB_eq] at h
  have hb := band_pt (in_block h (2 ^ e) (by positivity))
  have hc := (cA_le_cU (bn y)).1
  unfold tD den dU dA
  rw [← sub_div, ← Nat.cast_sub hc]
  gcongr
  unfold qC; dsimp only
  split_ifs with h0
  · exact Nat.zero_le _
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h0
    have key : ∀ b, 36 ≤ b → ⌊36 * nsq y⌋₊ = b → cC b ≤ cU.getD (bn y) 0 - cA.getD (bn y) 0 := fun b h1 h2 => by
      unfold cC cof bn; rw [h2, if_neg (by omega), if_neg (by omega)]
    rcases (by omega : ⌊36 * nsq y⌋₊ = band (2 ^ e * (ai y / 2 ^ e)) (2 ^ e * (aj y / 2 ^ e)) ∨
      ⌊36 * nsq y⌋₊ = band (2 ^ e * (ai y / 2 ^ e) + 2 ^ e) (2 ^ e * (aj y / 2 ^ e) + 2 ^ e)) with k | k
    · exact (min_le_left _ _).trans (key _ (by omega) k)
    · exact (min_le_right _ _).trans (key _ (by omega) k)
theorem tD_zero (e : ℕ) {y : PQ} (h : y ∈ HB) (h1 : nsq y < 1) : tD e y = 0 := by
  rw [HB_eq] at h
  have hb := band_pt (in_block h (2 ^ e) (by positivity))
  have : ⌊36 * nsq y⌋₊ < 36 := (Nat.floor_lt (by unfold nsq; positivity)).2 (by push_cast; linarith)
  unfold tD den qC; dsimp only
  rw [if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq]; left; omega)]; simp

/-- almost everywhere on the half sector -/
theorem ae_Hs_HB : ∀ᵐ y : PQ, y ∈ Hs → y ∈ HB ∧ 1 ≤ nsq y := by
  filter_upwards [Hs_ae_eq] with y hy h
  have : y ∈ (LW (1 - 9 / 64) 1 0 (1 / 3) ∩ {y | 1 ≤ nsq y} : Set PQ) := by
    exact (Eq.mp hy h)
  exact this
theorem uD_ge_ae : ∀ᵐ y : PQ, y ∈ Hs → dU (bn y) ≤ uD y := by filter_upwards [ae_Hs_HB] with y h k using uD_ge (h k).1 (h k).2
theorem vD_le_ae : ∀ᵐ y : PQ, y ∈ Hs → vD y ≤ dA (bn y) := by filter_upwards [ae_Hs_HB] with y h k using vD_le (h k).1
theorem tD_le_ae (e : ℕ) : ∀ᵐ y : PQ, y ∈ Hs → tD e y ≤ dU (bn y) - dA (bn y) := by filter_upwards [ae_Hs_HB] with y h k using tD_le e (h k).1
end
end SigmaFifteen.One
