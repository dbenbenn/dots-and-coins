import Solutions.Sigma15.NumRg1
import Solutions.Sigma15.NumGood
import Solutions.Sigma15.NumGeoS
/-!
# The integer checker: one step of the first pass
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num.Rg
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs

theorem rf_eq (h k w : ℕ) : rf h k w = h / 2 ^ k % 2 ^ w := by simp only [rf, shr', mod', shl', one_mul]
theorem rf_lt (h k w : ℕ) : rf h k w < 2 ^ w := by rw [rf_eq]; exact Nat.mod_lt _ (by positivity)

/-! ### Range records -/
def gi (g : ℕ) : ℕ := rf g 176 14
def gsl (g : ℕ) : ℕ := rf g 0 44
def gsh (g : ℕ) : ℕ := rf g 44 44
def gel (g : ℕ) : ℕ := rf g 88 44
def geh (g : ℕ) : ℕ := rf g 132 44
/-- flags of the end and of the start -/
def gfE (g : ℕ) : ℕ := rf g 190 3
def gfS (g : ℕ) : ℕ := rf g 193 3

theorem rf_peel {a m : ℕ} (h : a < 2 ^ m) (b k w : ℕ) : rf (a + 2 ^ m * b) (m + k) w = rf b k w := by
  rw [rf_eq, rf_eq, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]
theorem rf_low {a m : ℕ} (h : a < 2 ^ m) (b : ℕ) : rf (a + 2 ^ m * b) 0 m = a := by
  rw [rf_eq, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
theorem rgp_aux (B sl sh el eh t c d e : ℕ) (h1 : c = B * B) (h2 : d = B * (B * B)) (h3 : e = B * (B * (B * B))) : sl + sh * B + el * c + eh * d + t * e = sl + B * (sh + B * (el + B * (eh + B * t))) := by
  rw [h1, h2, h3]; ring
theorem rgp_eq (sl sh el eh t : ℕ) : rgp sl sh el eh t = sl + sh * 2 ^ 44 + el * 2 ^ 88 + eh * 2 ^ 132 + t * 2 ^ 176 := by
  unfold rgp
  rw [shl', shl', shl', shl']; rfl
theorem rgp_dec {sl sh el eh i f f' q : ℕ} (h1 : sl < 2 ^ 44) (h2 : sh < 2 ^ 44) (h3 : el < 2 ^ 44) (h4 : eh < 2 ^ 44) (hi : i < 2 ^ 14) (hf : f < 2 ^ 3) (hf' : f' < 2 ^ 3) (hq : q < 2 ^ 27)
    {g : ℕ} (hg : g = rgp sl sh el eh (i + (f + f' * 2 ^ 3) * 2 ^ 14 + q * 2 ^ 20)) :
    g < 2 ^ 224 ∧ gsl g = sl ∧ gsh g = sh ∧ gel g = el ∧ geh g = eh ∧ gi g = i ∧ gfE g = f ∧ gfS g = f' := by
  obtain ⟨t, ht⟩ : ∃ t, t = i + (f + f' * 2 ^ 3) * 2 ^ 14 + q * 2 ^ 20 := ⟨_, rfl⟩
  have e : g = sl + 2 ^ 44 * (sh + 2 ^ 44 * (el + 2 ^ 44 * (eh + 2 ^ 44 * t))) := by
    rw [hg, ← ht, rgp_eq]
    exact rgp_aux _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have hT : ∀ k w, rf g (44 + (44 + (44 + (44 + k)))) w = rf t k w := fun k w => by rw [e, rf_peel h1, rf_peel h2, rf_peel h3, rf_peel h4]
  have t0 : t < 2 ^ 48 := by omega
  refine ⟨by rw [e]; clear hT e; norm_num at *; omega, by rw [gsl, e, rf_low h1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gsh, e, show 44 = 44 + 0 from rfl, rf_peel h1, rf_low h2]
  · rw [gel, e, show 88 = 44 + (44 + 0) from rfl, rf_peel h1, rf_peel h2, rf_low h3]
  · rw [geh, e, show 132 = 44 + (44 + (44 + 0)) from rfl, rf_peel h1, rf_peel h2, rf_peel h3, rf_low h4]
  · rw [gi, show 176 = 44 + (44 + (44 + (44 + 0))) from rfl, hT, rf_eq]; omega
  · rw [gfE, show 190 = 44 + (44 + (44 + (44 + 14))) from rfl, hT, rf_eq]; omega
  · rw [gfS, show 193 = 44 + (44 + (44 + (44 + 17))) from rfl, hT, rf_eq]; omega

theorem rgp_223 {sl sh el eh i f f' q : ℕ} (h1 : sl < 2 ^ 44) (h2 : sh < 2 ^ 44) (h3 : el < 2 ^ 44) (h4 : eh < 2 ^ 44) (hi : i < 2 ^ 14) (hf : f < 2 ^ 3) (hf' : f' < 2 ^ 3) (hq : q < 2 ^ 27)
    {g : ℕ} (hg : g = rgp sl sh el eh (i + (f + f' * 2 ^ 3) * 2 ^ 14 + q * 2 ^ 20)) : g < 2 ^ 223 := by
  obtain ⟨t, ht⟩ : ∃ t, t = i + (f + f' * 2 ^ 3) * 2 ^ 14 + q * 2 ^ 20 := ⟨_, rfl⟩
  rw [hg, ← ht, rgp_eq]
  have t0 : t < 2 ^ 47 := by omega
  clear ht hg
  norm_num at *; omega

/-- start and end of the arc of a record, in cells -/
def gzs (F : Fmt) (C : Cell) (g : ℕ) : ℝ → PQ → ℝ := zs F C (gi g) (gsl g) (geh g)
def gze (F : Fmt) (C : Cell) (g : ℕ) : ℝ → PQ → ℝ := ze F C (gi g) (gsl g) (geh g)

/-- a sound range record -/
structure GR (F : Fmt) (C : Cell) (Y : Set PQ) (g : ℕ) : Prop where
  hs : gsl g ≤ gsh g
  he : gel g ≤ geh g
  sh : gsh g ≤ geh g
  sl : gsl g ≤ gel g
  lt : gsl g < geh g
  turn : geh g < gsl g + TU
  rng : ∀ y ∈ Y, ∀ p ∈ Set.Icc (0 : ℝ) 1, (gsl g : ℝ) / F.T ≤ gzs F C g p y ∧ gzs F C g p y ≤ (gsh g : ℝ) / F.T ∧ (gel g : ℝ) / F.T ≤ gze F C g p y ∧ gze F C g p y ≤ (geh g : ℝ) / F.T ∧
    gzs F C g p y ≤ gze F C g p y

/-- the points of a set of triples (point, coordinates) -/
def Yof (S : Set (PQ × ℝ × ℝ)) : Set PQ := {η | ∃ x y, (η, x, y) ∈ S}
/-- a random point `E` in the set `Y` of points -/
structure Pts {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → PQ) (Y : Set PQ) : Prop where
  meas : Measurable E
  mem : ∀ᵐ ω ∂μ, E ω ∈ Y
  hex : Y ⊆ Hex
  lo : ∀ y ∈ Y, 1 ≤ nsq y
  hi : ∀ y ∈ Y, nsq y < 4 / 3

section
variable {Ω : Type*} [MeasurableSpace Ω]
theorem pts {μ : Measure Ω} {E : Ω → PQ} {φ : Ω → ℝ × ℝ} {b : Box} {S : Set (PQ × ℝ × ℝ)} (hb : b.OKS S) (hL : Law μ S E φ) : Pts μ E (Yof S) :=
  ⟨hL.meas, hL.mem.mono fun _ h => ⟨_, _, h⟩, fun _ ⟨x, y, h⟩ => (hb.pts _ x y h).2.2.2.2, fun _ ⟨x, y, h⟩ => (hb.pts _ x y h).2.2.1, fun _ ⟨x, y, h⟩ => (hb.pts _ x y h).2.2.2.1⟩

/-- digits of the end and of the start of a record -/
def dE (F : Fmt) (C : Cell) (μ : Measure Ω) (E : Ω → PQ) (g : ℕ) (p : ℝ) (i : ℤ) : ℝ := dg μ F.n (fun ω => gze F C g p (E ω)) i
def dB (F : Fmt) (C : Cell) (μ : Measure Ω) (E : Ω → PQ) (g : ℕ) (p : ℝ) (i : ℤ) : ℝ := dg μ F.n (fun ω => gzs F C g p (E ω)) i
/-- what the first pass deposits for a record: the ends without a flag -/
def DD (F : Fmt) (C : Cell) (μ : Measure Ω) (E : Ω → PQ) (g : ℕ) (p : ℝ) (i : ℤ) : ℝ :=
  (if gfS g = 0 then sgn true * dB F C μ E g p i else 0) + if gfE g = 0 then sgn false * dE F C μ E g p i else 0
end

/-! ### Regular ends -/
theorem adist_cast (a b : ℕ) : (adist a b : ℝ) = |(a : ℝ) - b| := by
  simp only [adist, add', sub']
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by rw [sub_nonpos]; exact_mod_cast h)]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by rw [sub_nonneg]; exact_mod_cast h)]
theorem posE_range {h k : ℕ} (hk : endOK h k = true) {x y p : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ k ∧ ((endP h k).lo : ℝ) + k ≤ posE h x y p ∧ posE h x y p + k ≤ (endP h k).hi ∧ (endP h k).lo < (endP h k).hi := by
  simp only [endOK, Bool.and_eq_true, Nat.ble_eq, add', mul', mod'] at hk
  obtain ⟨h1, h2⟩ := hk
  simp only [endP, add', mul', mod', sub']
  have e1 := adist_cast (fld h 41) h0; have e2 := adist_cast (fld h 69) h0; have e3 := adist_cast (fld h 97) h0
  have t : ∀ u v : ℝ, |v| ≤ 1 → |u * v| ≤ |u| := fun u v hv => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hv
  have t1 := abs_le.1 (t ((fld h 41 : ℝ) - h0) x hx); have t2 := abs_le.1 (t ((fld h 69 : ℝ) - h0) y hy)
  have t3 := abs_le.1 (t ((fld h 97 : ℝ) - h0) (2 * p - 1) (by rw [abs_le]; constructor <;> linarith [hp.1, hp.2]))
  have eH : (H0 : ℝ) = 4096 * h0 := by norm_num [H0, h0]
  rw [← e1] at t1; rw [← e2] at t2; rw [← e3] at t3
  have ew : posE h x y p = ((h % 8192 * STEP : ℕ) : ℝ) + 4096 * (((fld h 13 : ℝ) - h0) + ((fld h 41 : ℝ) - h0) * x + ((fld h 69 : ℝ) - h0) * y + ((fld h 97 : ℝ) - h0) * (2 * p - 1)) := by
    unfold posE; push_cast; rfl
  rw [ew]
  generalize h % 8192 * STEP = W at *
  generalize adist (fld h 41) h0 = A at *
  generalize adist (fld h 69) h0 = B at *
  generalize adist (fld h 97) h0 = D at *
  generalize fld h 13 = c at *
  have h1' : (H0 : ℝ) + 4096 * (A + B + D) + k ≤ W + 4096 * c := by exact_mod_cast h1
  have el : ((W + 4096 * c - H0 - (4096 * A + 4096 * B + 4096 * D + k) : ℕ) : ℝ) = W + 4096 * c - H0 - (4096 * A + 4096 * B + 4096 * D + k) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have eh : ((W + 4096 * c - H0 + (4096 * A + 4096 * B + 4096 * D + k) : ℕ) : ℝ) = W + 4096 * c - H0 + (4096 * A + 4096 * B + 4096 * D + k) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  rw [el, eh, eH]
  refine ⟨h2, by linarith [t1.1, t2.1, t3.1], by linarith [t1.2, t2.2, t3.2], by omega⟩

/-! ### One step -/
/-- the result of a step with the record `g` in lane `k` -/
structure StepOK (F : Fmt) (C : Cell) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → PQ) (Y : Set PQ) (k g : ℕ) (s s' : DS) : Prop where
  ok : s.ok = true
  lt : s.prev < gi g
  bd : g < 2 ^ 224
  prev : s'.prev = gi g
  X : s'.X = s.X + 2 ^ gi g
  RG : s'.RG = s.RG + g * 2 ^ (224 * k)
  nE : s'.nE = s.nE + if gfE g = 0 then 0 else 1
  nS : s'.nS = s.nS + if gfS g = 0 then 0 else 1
  geo : annIn C (gi g) = true → GR F C Y g ∧ ∀ N a, Good F N s.A a → Good F (N + 2 * (F.n + 2)) s'.A fun p i => a p i + DD F C μ E g p i

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := Nat.beq_eq ▸ Iff.rfl
theorem beq_dec (a b : ℕ) : Nat.beq a b = decide (a = b) := by rw [Bool.eq_iff_iff, beq_iff, decide_eq_true_iff]
theorem blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by rw [Nat.blt_eq]

end SigmaFifteen.Num.Rg
