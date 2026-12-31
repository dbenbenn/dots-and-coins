import Solutions.Sigma15.NumLane
import Mathlib.Data.ZMod.Basic
/-!
# Packed periodic strings: lane operations, rotations, reversal, cyclic products
-/
set_option autoImplicit false
namespace SigmaFifteen.Num
open Finset

/-- a sum over one period may be shifted -/
theorem sum_per {M : Type*} [AddCommGroup M] {n : ℕ} {G : ℤ → M} (hG : ∀ i, G (i + n) = G i) (c : ℤ) :
    ∑ i ∈ range n, G (i + c) = ∑ i ∈ range n, G i := by
  have h1 : ∀ c : ℤ, ∑ i ∈ range n, G (i + (c + 1)) = ∑ i ∈ range n, G (i + c) := by
    intro c
    have a := sum_range_succ (fun i : ℕ => G (i + c)) n
    have b := sum_range_succ' (fun i : ℕ => G (i + c)) n
    rw [a] at b
    have e : G ((n : ℤ) + c) = G (((0 : ℕ) : ℤ) + c) := by rw [add_comm, hG]; simp
    rw [e] at b
    rw [add_right_cancel b]
    refine sum_congr rfl fun i _ => ?_
    congr 1; push_cast; ring
  induction c using Int.induction_on with
  | zero => simp
  | succ c ih => rw [h1, ih]
  | pred c ih => rw [← ih, ← h1]; simp

variable {F : Fmt} {a b M N : ℕ} {x y : ℤ → ℕ}

/-- `a` is the packed form of the periodic string `x`, whose lanes are at most `M`. -/
structure Pk (F : Fmt) (a : ℕ) (x : ℤ → ℕ) (M : ℕ) : Prop where
  eq : a = val F.w F.n fun i => x i
  per : ∀ i, x (i + F.n) = x i
  le : ∀ i, x i ≤ M

theorem Fmt.OK.T_le (hF : F.OK) : F.T ≤ 2 ^ 37 := by
  have h1 := hF.dvd
  have h2 := hF.n64
  have h3 : TU < 2 ^ 43 := by norm_num [TU, NA, STEP]
  by_contra h
  have : 2 ^ 37 * 64 ≤ F.T * F.n := Nat.mul_le_mul (by omega) h2
  omega
theorem Fmt.OK.nT_le (hF : F.OK) : F.n * F.T ≤ 2 ^ 43 := by
  rw [mul_comm, hF.dvd]; norm_num [TU, NA, STEP]
theorem Fmt.OK.T_pos (hF : F.OK) : 0 < F.T := by
  have h1 := hF.dvd
  have h3 : 0 < TU := by norm_num [TU, NA, STEP]
  exact Nat.pos_of_ne_zero fun h => by rw [h] at h1; omega
theorem Fmt.OK.big (hF : F.OK) (h : M < 2 ^ 127) : M < 2 ^ (F.w - 1) :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by have := hF.w; omega))
theorem Fmt.OK.big' (hF : F.OK) (h : M < 2 ^ 127) : M < 2 ^ F.w - 1 := by
  have h1 := hF.big h
  have h2 : 2 ^ F.w = 2 * 2 ^ (F.w - 1) := by rw [← pow_succ']; congr 1; have := hF.w; omega
  omega

namespace Pk
theorem imp (h : Pk F a x M) (h' : ∀ i, x i ≤ N) : Pk F a x N := ⟨h.eq, h.per, h'⟩
theorem congr (h : Pk F a x M) (h' : ∀ i, x i = y i) : Pk F a y M := (funext h' : x = y) ▸ h
theorem add (h : Pk F a x M) (h' : Pk F b y N) : Pk F (a + b) (fun i => x i + y i) (M + N) :=
  ⟨by rw [h.eq, h'.eq, val_add], fun i => by rw [h.per, h'.per], fun i => add_le_add (h.le i) (h'.le i)⟩
theorem smul (h : Pk F a x M) (c : ℕ) : Pk F (c * a) (fun i => c * x i) (c * M) :=
  ⟨by rw [h.eq, val_mul], fun i => by rw [h.per], fun i => Nat.mul_le_mul_left _ (h.le i)⟩
theorem const (hF : F.OK) (c : ℕ) : Pk F (c * F.J) (fun _ => c) c :=
  ⟨by rw [hF.J, val_mul]; simp, fun _ => rfl, fun _ => le_rfl⟩
theorem sub (h : Pk F a x M) (h' : Pk F b y N) (hl : ∀ i, y i ≤ x i) : Pk F (a - b) (fun i => x i - y i) M :=
  ⟨by rw [h.eq, h'.eq, val_sub fun i _ => hl i], fun i => by rw [h.per, h'.per], fun i => (Nat.sub_le _ _).trans (h.le i)⟩
theorem monus (hF : F.OK) (h : Pk F a x M) (h' : Pk F b y N) (hM : M < 2 ^ 127) (hN : N < 2 ^ 127) : Pk F (fmonus F a b) (fun i => x i - y i) M :=
  ⟨by rw [h.eq, h'.eq, fmonus_val hF (fun i _ => (h.le i).trans_lt (hF.big hM)) (fun i _ => (h'.le i).trans_lt (hF.big hN))],
    fun i => by rw [h.per, h'.per], fun i => (Nat.sub_le _ _).trans (h.le i)⟩
theorem max (hF : F.OK) (h : Pk F a x M) (h' : Pk F b y N) (hM : M < 2 ^ 127) (hN : N < 2 ^ 127) : Pk F (fmax F a b) (fun i => max (x i) (y i)) (max M N) :=
  ⟨by rw [h.eq, h'.eq, fmax_val hF (fun i _ => (h.le i).trans_lt (hF.big hM)) (fun i _ => (h'.le i).trans_lt (hF.big hN))],
    fun i => by rw [h.per, h'.per], fun i => max_le_max (h.le i) (h'.le i)⟩
theorem min (hF : F.OK) (h : Pk F a x M) (h' : Pk F b y N) (hM : M < 2 ^ 127) (hN : N < 2 ^ 127) : Pk F (fmin F a b) (fun i => min (x i) (y i)) (min M N) :=
  ⟨by rw [h.eq, h'.eq, fmin_val hF (fun i _ => (h.le i).trans_lt (hF.big hM)) (fun i _ => (h'.le i).trans_lt (hF.big hN))],
    fun i => by rw [h.per, h'.per], fun i => min_le_min (h.le i) (h'.le i)⟩
end Pk

/-! ### Residues modulo `B ^ n - 1`: `B` is a root of unity -/
/-- `B` as a unit -/
def ub (hF : F.OK) : (ZMod F.BN)ˣ := Units.ofPowEqOne ((2 : ZMod F.BN) ^ F.w) F.n (by
  have h := two_pow_modEq hF F.n
  rw [Nat.mod_self, Nat.mul_zero, pow_zero] at h
  have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  rw [← pow_mul]; push_cast at this; exact this) (by have := hF.n64; omega)
theorem ub_pow (hF : F.OK) : ub hF ^ F.n = 1 := Units.pow_ofPowEqOne _ _
theorem ub_val (hF : F.OK) : ((ub hF : (ZMod F.BN)ˣ) : ZMod F.BN) = 2 ^ F.w := rfl
theorem ub_per (hF : F.OK) (i : ℤ) : ub hF ^ (i + F.n) = ub hF ^ i := by rw [zpow_add, zpow_natCast, ub_pow, mul_one]

/-- `a` is congruent to the packed form of the periodic string `x` -/
structure Cg (hF : F.OK) (a : ℕ) (x : ℤ → ℕ) : Prop where
  per : ∀ i, x (i + F.n) = x i
  eq : (a : ZMod F.BN) = ∑ i ∈ range F.n, (x i : ZMod F.BN) * ((ub hF ^ (i : ℤ) : (ZMod F.BN)ˣ) : ZMod F.BN)

theorem val_cast (hF : F.OK) (f : ℕ → ℕ) : ((val F.w F.n f : ℕ) : ZMod F.BN) = ∑ i ∈ range F.n, (f i : ZMod F.BN) * ((ub hF ^ (i : ℤ) : (ZMod F.BN)ˣ) : ZMod F.BN) := by
  unfold val; push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [zpow_natCast, Units.val_pow_eq_pow_val, ub_val, pow_mul]

theorem Pk.cg (hF : F.OK) (h : Pk F a x M) : Cg hF a x := ⟨h.per, by rw [h.eq, val_cast hF]⟩
/-- lanes of a residue -/
theorem Cg.pk {hF : F.OK} (h : Cg hF a x) (hx : ∀ i, x i ≤ M) (hM : M < 2 ^ 127) : Pk F (a % F.BN) x M := by
  refine ⟨?_, h.per, hx⟩
  apply mod_eq_val hF
  · rw [← ZMod.natCast_eq_natCast_iff, h.eq, val_cast hF]
  · exact fun i _ => (hx i).trans_lt (hF.big' hM)
theorem Cg.add {hF : F.OK} (h : Cg hF a x) (h' : Cg hF b y) : Cg hF (a + b) fun i => x i + y i :=
  ⟨fun i => by rw [h.per, h'.per], by push_cast; rw [h.eq, h'.eq, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring⟩
theorem Cg.smul {hF : F.OK} (h : Cg hF a x) (c : ℕ) : Cg hF (a * c) fun i => x i * c :=
  ⟨fun i => by rw [h.per], by push_cast; rw [h.eq, sum_mul]; exact sum_congr rfl fun i _ => by ring⟩
/-- multiplication by a power of `B` -/
theorem Cg.rot {hF : F.OK} (h : Cg hF a x) (m : ℕ) (c : ℤ) (hm : ∃ q : ℤ, (m : ℤ) + c = q * F.n) : Cg hF (a * 2 ^ (F.w * m)) fun i => x (i + c) := by
  have e : ∀ i : ℤ, x (i + F.n + c) = x (i + c) := fun i => by rw [add_right_comm, h.per]
  refine ⟨e, ?_⟩
  obtain ⟨q, hq⟩ := hm
  have hu : ub hF ^ (m : ℤ) = ub hF ^ (-c) := by
    rw [show (m : ℤ) = F.n * q + -c by linarith, zpow_add, zpow_mul, zpow_natCast, ub_pow, one_zpow, one_mul]
  have h2 : ((a * 2 ^ (F.w * m) : ℕ) : ZMod F.BN) = a * ((ub hF ^ (m : ℤ) : (ZMod F.BN)ˣ) : ZMod F.BN) := by
    push_cast; rw [zpow_natCast, Units.val_pow_eq_pow_val, ub_val, pow_mul]
  rw [h2, hu, h.eq, sum_mul, ← sum_per (G := fun i => (x i : ZMod F.BN) * ((ub hF ^ (i : ℤ) : (ZMod F.BN)ˣ) : ZMod F.BN) * ((ub hF ^ (-c) : (ZMod F.BN)ˣ) : ZMod F.BN))
    (fun i => by simp only [h.per, ub_per]) c]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel_right]

theorem Pk.rotU (hF : F.OK) (h : Pk F a x M) (hM : M < 2 ^ 127) : Pk F (rotU F a) (fun i => x (i + 1)) M := by
  simp only [Num.rotU, mod', shl', mul', sub']
  refine ((h.cg hF).rot (F.n - 1) 1 ⟨1, ?_⟩).pk (fun i => h.le _) hM
  have := hF.n64; push_cast [Nat.cast_sub (show 1 ≤ F.n by omega)]; ring
theorem Pk.rotD (hF : F.OK) (h : Pk F a x M) (hM : M < 2 ^ 127) : Pk F (rotD F a) (fun i => x (i - 1)) M := by
  simp only [Num.rotD, mod', shl']
  have := ((h.cg hF).rot 1 (-1) ⟨0, by simp⟩).pk (fun i => h.le _) hM
  rwa [mul_one] at this

/-! ### Reversal and products -/
theorem rev_val (k : ℕ) (f : ℕ → ℕ) (r : ℕ) (hf : ∀ i < k, f i < 2 ^ F.w) :
    rev F k (val F.w k f) r = r * (2 ^ F.w) ^ k + ∑ i ∈ range k, f i * (2 ^ F.w) ^ (k - 1 - i) := by
  induction k generalizing f r with
  | zero => simp [rev]
  | succ k ih =>
    have h0 := hf 0 (by omega)
    simp only [rev, shr', shl', add', mod', one_mul]
    rw [val_succ, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0,
      ih (fun i => f (i + 1)) _ (fun i hi => hf _ (by omega)), sum_range_succ']
    have : ∑ i ∈ range k, f (i + 1) * (2 ^ F.w) ^ (k + 1 - 1 - (i + 1)) = ∑ i ∈ range k, f (i + 1) * (2 ^ F.w) ^ (k - 1 - i) :=
      sum_congr rfl fun i _ => by congr 2; omega
    rw [this]; simp only [Nat.add_sub_cancel, Nat.sub_zero]; ring

/-- the reversed string, in powers of `B` -/
theorem Pk.rev_cast (hF : F.OK) (h : Pk F a x M) (hM : M < 2 ^ 127) :
    ((rev F F.n a 0 * 2 ^ F.w : ℕ) : ZMod F.BN) = ∑ i ∈ range F.n, (x i : ZMod F.BN) * ((ub hF ^ (-(i : ℤ)) : (ZMod F.BN)ˣ) : ZMod F.BN) := by
  rw [h.eq, rev_val _ _ _ fun i _ => (h.le i).trans_lt (by have := hF.big' hM; omega)]
  push_cast
  rw [zero_mul, zero_add, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [← ub_val hF, ← Units.val_pow_eq_pow_val, mul_assoc, ← Units.val_mul, ← pow_succ, ← ub_per, ← zpow_natCast]
  congr 3; omega

/-- cyclic correlation -/
def cc (n : ℕ) (x y : ℤ → ℕ) (k : ℤ) : ℕ := ∑ i ∈ range n, x i * y (i + k)
theorem cc_le {n : ℕ} (hx : ∀ i, x i ≤ M) (hy : ∀ i, y i ≤ N) (k : ℤ) : cc n x y k ≤ n * (M * N) := by
  have := sum_le_card_nsmul (range n) (fun i : ℕ => x i * y (i + k)) (M * N) fun i _ => Nat.mul_le_mul (hx _) (hy _)
  simpa [cc] using this
/-- **the product**: `rx * y` has the lanes `∑ i, x i * y (i + k)` -/
theorem Pk.mul_rev (hF : F.OK) (h : Pk F a x M) (hM : M < 2 ^ 127) (h' : Pk F b y N) : Cg hF (rev F F.n a 0 * 2 ^ F.w * b) (cc F.n x y) := by
  refine ⟨fun k => sum_congr rfl fun i _ => by rw [← add_assoc, h'.per], ?_⟩
  rw [Nat.cast_mul, h.rev_cast hF hM, (h'.cg hF).eq, sum_mul]
  simp only [cc]; push_cast
  simp only [sum_mul]
  rw [sum_comm (s := range F.n) (t := range F.n) (f := fun k i => _ * _ * _)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_per (G := fun j => (y j : ZMod F.BN) * ((ub hF ^ j : (ZMod F.BN)ˣ) : ZMod F.BN)) (fun j => by simp only [h'.per, ub_per]) i, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have : ((ub hF ^ (k : ℤ) : (ZMod F.BN)ˣ) : ZMod F.BN) = ((ub hF ^ (-(i : ℤ)) : (ZMod F.BN)ˣ) : ZMod F.BN) * ((ub hF ^ ((k : ℤ) + i) : (ZMod F.BN)ˣ) : ZMod F.BN) := by
    rw [← Units.val_mul, ← zpow_add]; congr 2; ring
  rw [this, add_comm (i : ℤ) k]; ring
/-- the correlation in the other order -/
theorem cc_comm {n : ℕ} (hx : ∀ i, x (i + n) = x i) (hy : ∀ i, y (i + n) = y i) (k : ℤ) : cc n y x k = cc n x y (-k) := by
  have := sum_per (M := ℤ) (n := n) (G := fun i => (x i : ℤ) * y (i + -k)) (fun i => by rw [hx, add_right_comm, hy]) k
  simp only [cc]; zify
  rw [← this]; refine sum_congr rfl fun i _ => ?_
  rw [add_neg_cancel_right, mul_comm]
theorem Pk.sym (hF : F.OK) (h : Pk F a x M) (hM : M < 2 ^ 127) (h' : Pk F b y N) (hN : N < 2 ^ 127) :
    Cg hF (sym a (rev F F.n a 0 * 2 ^ F.w) b (rev F F.n b 0 * 2 ^ F.w)) fun k => cc F.n x y k + cc F.n x y (-k) := by
  have := (h.mul_rev hF hM h').add (h'.mul_rev hF hN h)
  simp only [cc_comm h.per h'.per] at this
  simpa only [Num.sym, add', mul'] using this
end SigmaFifteen.Num
