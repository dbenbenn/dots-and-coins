import Solutions.Sigma15.NumDer
import Solutions.Sigma15.NumX
/-!
# Packed strings with lanes of 64 bits

The tools of `NumLane`, `NumDer1`, `NumDer` for the stored formats (lanes below `2 ^ 63`, a tile has at most `2 ^ 12` units); names end in `S`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open Finset

/-- what the proofs use of a stored format -/
structure Fmt.OKw (F : Fmt) : Prop where
  n64 : 64 ≤ F.n
  n1536 : F.n ≤ 1536
  T_pos : 0 < F.T
  T12 : F.T ≤ 2 ^ 12
  w : 64 ≤ F.w
  BN : F.BN = 2 ^ (F.w * F.n) - 1
  J : F.J = val F.w F.n fun _ => 1

variable {F : Fmt} {f g : ℕ → ℕ}
theorem fmonus_valS (hF : F.OKw) (hf : ∀ i < F.n, f i < 2 ^ (F.w - 1)) (hg : ∀ i < F.n, g i < 2 ^ (F.w - 1)) :
    fmonus F (val F.w F.n f) (val F.w F.n g) = val F.w F.n fun i => f i - g i := by
  have hw : F.w = F.w - 1 + 1 := by have := hF.w; omega
  have := monus_val hf hg
  rw [← hw] at this
  rw [← this]; simp only [fmonus, sub', shl', hF.J, mul_comm _ (2 ^ (F.w - 1)), val_mul, mul_one]
theorem fmax_valS (hF : F.OKw) (hf : ∀ i < F.n, f i < 2 ^ (F.w - 1)) (hg : ∀ i < F.n, g i < 2 ^ (F.w - 1)) :
    fmax F (val F.w F.n f) (val F.w F.n g) = val F.w F.n fun i => max (f i) (g i) := by
  rw [fmax, fmonus_valS hF hf hg, add', val_add]; exact val_congr fun i _ => by omega
theorem fmin_valS (hF : F.OKw) (hf : ∀ i < F.n, f i < 2 ^ (F.w - 1)) (hg : ∀ i < F.n, g i < 2 ^ (F.w - 1)) :
    fmin F (val F.w F.n f) (val F.w F.n g) = val F.w F.n fun i => min (f i) (g i) := by
  rw [fmin, fmonus_valS hF hf hg, sub', val_sub fun i _ => by omega]; exact val_congr fun i _ => by omega

/-! ### Residues modulo `B ^ n - 1` -/
theorem two_pow_modEqS (hF : F.OKw) (k : ℕ) : 2 ^ (F.w * k) ≡ 2 ^ (F.w * (k % F.n)) [MOD F.BN] := by
  have h1 : 2 ^ (F.w * F.n) ≡ 1 [MOD F.BN] := by
    rw [hF.BN]; exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 dvd_rfl |>.symm
  conv_lhs => rw [← Nat.div_add_mod k F.n, Nat.mul_add, pow_add, ← mul_assoc, pow_mul]
  simpa using (h1.pow (k / F.n)).mul_right (2 ^ (F.w * (k % F.n)))

/-- a residue whose lanes are known and not all full -/
theorem mod_eq_valS (hF : F.OKw) {a : ℕ} (h : a ≡ val F.w F.n f [MOD F.BN]) (hf : ∀ i < F.n, f i < 2 ^ F.w - 1) : a % F.BN = val F.w F.n f := by
  rw [h, Nat.mod_eq_of_lt]
  have h1 := val_mono (w := F.w) (f := f) (g := fun _ => 2 ^ F.w - 2) (n := F.n) fun i hi => by have := hf i hi; omega
  have h2 := val_one_mul F.w F.n
  have h3 : val F.w F.n (fun _ => 2 ^ F.w - 2) + val F.w F.n (fun _ => 1) = val F.w F.n (fun _ => 1) * (2 ^ F.w - 1) := by
    rw [val_add, mul_comm, val_mul]; refine val_congr fun i _ => ?_
    have : 2 ^ 1 ≤ 2 ^ F.w := Nat.pow_le_pow_right (by norm_num) (by have := hF.w; omega)
    omega
  have h4 : 0 < val F.w F.n fun _ => 1 := by
    have := hF.n64
    exact lt_of_lt_of_le (by norm_num : 0 < 1 * 2 ^ (F.w * 0)) (single_le_sum (f := fun i => 1 * 2 ^ (F.w * i)) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega)))
  rw [hF.BN]; omega


variable {a b M N : ℕ} {x y : ℤ → ℕ}
theorem Fmt.OKw.big (hF : F.OKw) (h : M < 2 ^ 63) : M < 2 ^ (F.w - 1) :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by have := hF.w; omega))
theorem Fmt.OKw.big' (hF : F.OKw) (h : M < 2 ^ 63) : M < 2 ^ F.w - 1 := by
  have h1 := hF.big h
  have h2 : 2 ^ F.w = 2 * 2 ^ (F.w - 1) := by rw [← pow_succ']; congr 1; have := hF.w; omega
  omega

namespace Pk
theorem constS (hF : F.OKw) (c : ℕ) : Pk F (c * F.J) (fun _ => c) c :=
  ⟨by rw [hF.J, val_mul]; simp, fun _ => rfl, fun _ => le_rfl⟩
theorem monusS (hF : F.OKw) (h : Pk F a x M) (h' : Pk F b y N) (hM : M < 2 ^ 63) (hN : N < 2 ^ 63) : Pk F (fmonus F a b) (fun i => x i - y i) M :=
  ⟨by rw [h.eq, h'.eq, fmonus_valS hF (fun i _ => (h.le i).trans_lt (hF.big hM)) (fun i _ => (h'.le i).trans_lt (hF.big hN))],
    fun i => by rw [h.per, h'.per], fun i => (Nat.sub_le _ _).trans (h.le i)⟩
theorem maxS (hF : F.OKw) (h : Pk F a x M) (h' : Pk F b y N) (hM : M < 2 ^ 63) (hN : N < 2 ^ 63) : Pk F (fmax F a b) (fun i => Max.max (x i) (y i)) (Max.max M N) :=
  ⟨by rw [h.eq, h'.eq, fmax_valS hF (fun i _ => (h.le i).trans_lt (hF.big hM)) (fun i _ => (h'.le i).trans_lt (hF.big hN))],
    fun i => by rw [h.per, h'.per], fun i => max_le_max (h.le i) (h'.le i)⟩
theorem minS (hF : F.OKw) (h : Pk F a x M) (h' : Pk F b y N) (hM : M < 2 ^ 63) (hN : N < 2 ^ 63) : Pk F (fmin F a b) (fun i => Min.min (x i) (y i)) (Min.min M N) :=
  ⟨by rw [h.eq, h'.eq, fmin_valS hF (fun i _ => (h.le i).trans_lt (hF.big hM)) (fun i _ => (h'.le i).trans_lt (hF.big hN))],
    fun i => by rw [h.per, h'.per], fun i => min_le_min (h.le i) (h'.le i)⟩
end Pk

/-! ### Residues modulo `B ^ n - 1`: `B` is a root of unity -/
/-- `B` as a unit -/
def ubS (hF : F.OKw) : (ZMod F.BN)ˣ := Units.ofPowEqOne ((2 : ZMod F.BN) ^ F.w) F.n (by
  have h := two_pow_modEqS hF F.n
  rw [Nat.mod_self, Nat.mul_zero, pow_zero] at h
  have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  rw [← pow_mul]; push_cast at this; exact this) (by have := hF.n64; omega)
theorem ub_powS (hF : F.OKw) : ubS hF ^ F.n = 1 := Units.pow_ofPowEqOne _ _
theorem ub_valS (hF : F.OKw) : ((ubS hF : (ZMod F.BN)ˣ) : ZMod F.BN) = 2 ^ F.w := rfl
theorem ub_perS (hF : F.OKw) (i : ℤ) : ubS hF ^ (i + F.n) = ubS hF ^ i := by rw [zpow_add, zpow_natCast, ub_powS, mul_one]

/-- `a` is congruent to the packed form of the periodic string `x` -/
structure CgS (hF : F.OKw) (a : ℕ) (x : ℤ → ℕ) : Prop where
  per : ∀ i, x (i + F.n) = x i
  eq : (a : ZMod F.BN) = ∑ i ∈ range F.n, (x i : ZMod F.BN) * ((ubS hF ^ (i : ℤ) : (ZMod F.BN)ˣ) : ZMod F.BN)

theorem val_castS (hF : F.OKw) (f : ℕ → ℕ) : ((val F.w F.n f : ℕ) : ZMod F.BN) = ∑ i ∈ range F.n, (f i : ZMod F.BN) * ((ubS hF ^ (i : ℤ) : (ZMod F.BN)ˣ) : ZMod F.BN) := by
  unfold val; push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [zpow_natCast, Units.val_pow_eq_pow_val, ub_valS, pow_mul]

theorem Pk.cgS (hF : F.OKw) (h : Pk F a x M) : CgS hF a x := ⟨h.per, by rw [h.eq, val_castS hF]⟩
/-- lanes of a residue -/
theorem CgS.pk {hF : F.OKw} (h : CgS hF a x) (hx : ∀ i, x i ≤ M) (hM : M < 2 ^ 63) : Pk F (a % F.BN) x M := by
  refine ⟨?_, h.per, hx⟩
  apply mod_eq_valS hF
  · rw [← ZMod.natCast_eq_natCast_iff, h.eq, val_castS hF]
  · exact fun i _ => (hx i).trans_lt (hF.big' hM)
theorem CgS.add {hF : F.OKw} (h : CgS hF a x) (h' : CgS hF b y) : CgS hF (a + b) fun i => x i + y i :=
  ⟨fun i => by rw [h.per, h'.per], by push_cast; rw [h.eq, h'.eq, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring⟩
theorem CgS.smul {hF : F.OKw} (h : CgS hF a x) (c : ℕ) : CgS hF (a * c) fun i => x i * c :=
  ⟨fun i => by rw [h.per], by push_cast; rw [h.eq, sum_mul]; exact sum_congr rfl fun i _ => by ring⟩
/-- multiplication by a power of `B` -/
theorem CgS.rot {hF : F.OKw} (h : CgS hF a x) (m : ℕ) (c : ℤ) (hm : ∃ q : ℤ, (m : ℤ) + c = q * F.n) : CgS hF (a * 2 ^ (F.w * m)) fun i => x (i + c) := by
  have e : ∀ i : ℤ, x (i + F.n + c) = x (i + c) := fun i => by rw [add_right_comm, h.per]
  refine ⟨e, ?_⟩
  obtain ⟨q, hq⟩ := hm
  have hu : ubS hF ^ (m : ℤ) = ubS hF ^ (-c) := by
    rw [show (m : ℤ) = F.n * q + -c by linarith, zpow_add, zpow_mul, zpow_natCast, ub_powS, one_zpow, one_mul]
  have h2 : ((a * 2 ^ (F.w * m) : ℕ) : ZMod F.BN) = a * ((ubS hF ^ (m : ℤ) : (ZMod F.BN)ˣ) : ZMod F.BN) := by
    push_cast; rw [zpow_natCast, Units.val_pow_eq_pow_val, ub_valS, pow_mul]
  rw [h2, hu, h.eq, sum_mul, ← sum_per (G := fun i => (x i : ZMod F.BN) * ((ubS hF ^ (i : ℤ) : (ZMod F.BN)ˣ) : ZMod F.BN) * ((ubS hF ^ (-c) : (ZMod F.BN)ˣ) : ZMod F.BN))
    (fun i => by simp only [h.per, ub_perS]) c]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel_right]

theorem Pk.rotUS (hF : F.OKw) (h : Pk F a x M) (hM : M < 2 ^ 63) : Pk F (Num.rotU F a) (fun i => x (i + 1)) M := by
  simp only [Num.rotU, mod', shl', mul', sub']
  refine ((h.cgS hF).rot (F.n - 1) 1 ⟨1, ?_⟩).pk (fun i => h.le _) hM
  have := hF.n64; push_cast [Nat.cast_sub (show 1 ≤ F.n by omega)]; ring
theorem Pk.rotDS (hF : F.OKw) (h : Pk F a x M) (hM : M < 2 ^ 63) : Pk F (Num.rotD F a) (fun i => x (i - 1)) M := by
  simp only [Num.rotD, mod', shl']
  have := ((h.cgS hF).rot 1 (-1) ⟨0, by simp⟩).pk (fun i => h.le _) hM
  rwa [mul_one] at this

/-! ### Reversal and products -/
/-- the reversed string, in powers of `B` -/
theorem Pk.rev_castS (hF : F.OKw) (h : Pk F a x M) (hM : M < 2 ^ 63) :
    ((rev F F.n a 0 * 2 ^ F.w : ℕ) : ZMod F.BN) = ∑ i ∈ range F.n, (x i : ZMod F.BN) * ((ubS hF ^ (-(i : ℤ)) : (ZMod F.BN)ˣ) : ZMod F.BN) := by
  rw [h.eq, rev_val _ _ _ fun i _ => (h.le i).trans_lt (by have := hF.big' hM; omega)]
  push_cast
  rw [zero_mul, zero_add, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [← ub_valS hF, ← Units.val_pow_eq_pow_val, mul_assoc, ← Units.val_mul, ← pow_succ, ← ub_perS, ← zpow_natCast]
  congr 3; omega

/-- **the product**: `rx * y` has the lanes `∑ i, x i * y (i + k)` -/
theorem Pk.mul_revS (hF : F.OKw) (h : Pk F a x M) (hM : M < 2 ^ 63) (h' : Pk F b y N) : CgS hF (rev F F.n a 0 * 2 ^ F.w * b) (cc F.n x y) := by
  refine ⟨fun k => sum_congr rfl fun i _ => by rw [← add_assoc, h'.per], ?_⟩
  rw [Nat.cast_mul, h.rev_castS hF hM, (h'.cgS hF).eq, sum_mul]
  simp only [cc]; push_cast
  simp only [sum_mul]
  rw [sum_comm (s := range F.n) (t := range F.n) (f := fun k i => _ * _ * _)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_per (G := fun j => (y j : ZMod F.BN) * ((ubS hF ^ j : (ZMod F.BN)ˣ) : ZMod F.BN)) (fun j => by simp only [h'.per, ub_perS]) i, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have : ((ubS hF ^ (k : ℤ) : (ZMod F.BN)ˣ) : ZMod F.BN) = ((ubS hF ^ (-(i : ℤ)) : (ZMod F.BN)ˣ) : ZMod F.BN) * ((ubS hF ^ ((k : ℤ) + i) : (ZMod F.BN)ˣ) : ZMod F.BN) := by
    rw [← Units.val_mul, ← zpow_add]; congr 2; ring
  rw [this, add_comm (i : ℤ) k]; ring
theorem Pk.symS (hF : F.OKw) (h : Pk F a x M) (hM : M < 2 ^ 63) (h' : Pk F b y N) (hN : N < 2 ^ 63) :
    CgS hF (Num.sym a (rev F F.n a 0 * 2 ^ F.w) b (rev F F.n b 0 * 2 ^ F.w)) fun k => cc F.n x y k + cc F.n x y (-k) := by
  have := (h.mul_revS hF hM h').add (h'.mul_revS hF hN h)
  simp only [cc_comm h.per h'.per] at this
  simpa only [Num.sym, add', mul'] using this

theorem LaneBd.pkS {F : Fmt} (hF : F.OKw) {a M : ℕ} (h : LaneBd F a M) : ∃ x, Pk F a x M := by
  obtain ⟨f, e, hf⟩ := h
  have hn : (0 : ℤ) < F.n := by have := hF.n64; omega
  refine ⟨fun i => f (i % F.n).toNat, ?_, fun i => by simp, fun i => hf _ ?_⟩
  · rw [e]; refine val_congr fun i hi => ?_
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
  · have := Int.emod_lt_of_pos i hn; have := Int.emod_nonneg i hn.ne'; omega
theorem Pk.lanS {F : Fmt} (hF : F.OKw) {a M : ℕ} {x : ℤ → ℕ} (h : Pk F a x M) (hM : M < 2 ^ 63) (i : ℤ) : Num.lan F a i = (x i : ℝ) / F.T := by
  have hn : (0 : ℤ) < F.n := by have := hF.n64; omega
  have h1 := Int.emod_lt_of_pos i hn; have h2 := Int.emod_nonneg i hn.ne'
  unfold Num.lan
  rw [h.eq, val_lane (fun j _ => (h.le j).trans_lt (by have := hF.big' hM; omega)) (by omega), Int.toNat_of_nonneg h2, per_mod h.per]

/-- a cut difference that is `0` -/
theorem Pk.le_of_zeroS {F : Fmt} (hF : F.OKw) {a M : ℕ} {x y : ℤ → ℕ} (h : Pk F a (fun i => x i - y i) M) (h0 : a = 0) (hM : M < 2 ^ 63) (i : ℤ) : x i ≤ y i := by
  have e := h.lanS hF hM i
  have h1 : (F.T : ℝ) ≠ 0 := by exact_mod_cast hF.T_pos.ne'
  rw [h0, show Num.lan F 0 i = 0 by simp [Num.lan], eq_comm, div_eq_zero_iff, or_iff_left h1] at e
  exact Nat.sub_eq_zero_iff_le.1 (Nat.cast_eq_zero.1 e)

/-! ### Convexity -/
theorem Pk.vaS' {F : Fmt} (hF : F.OKw) {a : ℕ} {x : ℤ → ℕ} (h : Pk F a x F.T) : Pk F (Num.vaS F a) (fun i => vaL F.T (x i)) (16 * F.T) := by
  have hT := hF.T12
  have j : ∀ c, Pk F (c * (F.T * F.J)) (fun _ => c * F.T) (c * F.T) := fun c => (Pk.constS hF F.T).smul c
  have j1 := Pk.constS hF F.T
  simp only [Num.vaS, add', mul']
  exact Pk.imp ((((((h.smul 64).minS hF (j1.add (h.smul 48)) (by omega) (by omega)).minS hF ((j 4).add (h.smul 32)) (by omega) (by omega)).minS hF
    ((j 9).add (h.smul 16)) (by omega) (by omega)).minS hF (j 16) (by omega) (by omega))) fun i => vaL_le _ _
theorem Pk.cwS' {F : Fmt} (hF : F.OKw) {a : ℕ} {x : ℤ → ℕ} (h : Pk F a x F.T) : Pk F (Num.cwS F a) (fun i => cwL F.T (x i)) (128 * F.T) := by
  have hT := hF.T12
  have u := (Pk.constS hF F.T).sub h h.le
  simp only [Num.cwS, add', mul', sub']
  have t : ∀ c d, Pk F (c * a + d * (F.T * F.J - a)) (fun i => c * x i + d * (F.T - x i)) (c * F.T + d * F.T) := fun c d => (h.smul c).add (u.smul d)
  have t1 : Pk F (16384 * a + (F.T * F.J - a)) (fun i => 16384 * x i + (F.T - x i)) (16384 * F.T + F.T) := (h.smul _).add u
  exact Pk.imp (((((h.add u).smul 128).minS hF (t 256 64) (by omega) (by omega)).minS hF ((t 512 32).minS hF (t 1024 16) (by omega) (by omega)) (by omega) (by omega)).minS hF
    ((t 2048 8).minS hF (t 4096 4) (by omega) (by omega)) (by omega) (by omega) |>.minS hF ((t 8192 2).minS hF t1 (by omega) (by omega)) (by omega) (by omega))
    fun i => cwL_le (h.le i)


/-- lane `i mod n` as a number -/
def ln (F : Fmt) (a : ℕ) (i : ℤ) : ℕ := a / 2 ^ (F.w * (i % F.n).toNat) % 2 ^ F.w
theorem Pk.ln_eq {F : Fmt} (hF : F.OKw) {a M : ℕ} {x : ℤ → ℕ} (h : Pk F a x M) (hM : M < 2 ^ 63) (i : ℤ) : Num.ln F a i = x i := by
  have e := h.lanS hF hM i
  have hT : (F.T : ℝ) ≠ 0 := by exact_mod_cast hF.T_pos.ne'
  rw [Num.lan, div_left_inj' hT] at e
  exact Nat.cast_injective e
theorem LaneBd.ln {F : Fmt} (hF : F.OKw) {a M : ℕ} (h : LaneBd F a M) (hM : M < 2 ^ 63) : Pk F a (ln F a) M := by
  obtain ⟨x, hx⟩ := h.pkS hF
  exact hx.congr fun i => (hx.ln_eq hF hM i).symm

/-- lanewise division by `2 ^ s` -/
theorem val_shr {w s : ℕ} (hs : s ≤ w) (n : ℕ) {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ w) :
    val w n f / 2 ^ s &&& val w n (fun _ => 2 ^ (w - s) - 1) = val w n fun i => f i / 2 ^ s := by
  have hw : 2 ^ w = 2 ^ s * 2 ^ (w - s) := by rw [← pow_add]; congr 1; omega
  have p1 : 0 < 2 ^ s := by positivity
  have p2 : 0 < 2 ^ (w - s) := by positivity
  induction n generalizing f with
  | zero => simp [val]
  | succ n ih =>
    rw [val_succ, val_succ, val_succ, ← ih (f := fun i => f (i + 1)) (fun i hi => hf _ (by omega))]
    generalize val w n (fun i => f (i + 1)) = V
    generalize val w n (fun _ => 2 ^ (w - s) - 1) = M
    have h0 : f 0 / 2 ^ s < 2 ^ (w - s) := by rw [Nat.div_lt_iff_lt_mul p1, mul_comm, ← hw]; exact hf 0 (by omega)
    have h1 : f 0 / 2 ^ s + 2 ^ (w - s) * (V % 2 ^ s) < 2 ^ w := by
      have := Nat.mod_lt V p1
      have := Nat.mul_le_mul_left (2 ^ (w - s)) (show V % 2 ^ s + 1 ≤ 2 ^ s by omega)
      rw [mul_comm (2 ^ (w - s)) (2 ^ s), ← hw] at this; rw [mul_add] at this; omega
    have h2 : 2 ^ (w - s) - 1 < 2 ^ w := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.sub_le w s); omega
    have e : (f 0 + 2 ^ w * V) / 2 ^ s = 2 ^ w * (V / 2 ^ s) + (f 0 / 2 ^ s + 2 ^ (w - s) * (V % 2 ^ s)) := by
      rw [hw, mul_assoc, Nat.add_mul_div_left _ _ p1]
      conv_lhs => rw [← Nat.div_add_mod V (2 ^ s)]
      ring
    have e' : (f 0 / 2 ^ s + 2 ^ (w - s) * (V % 2 ^ s)) &&& (2 ^ (w - s) - 1) = f 0 / 2 ^ s := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have h3 : f 0 / 2 ^ s < 2 ^ w := h0.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le w s))
    rw [e, add_comm (2 ^ (w - s) - 1)]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, add_comm (f 0 / 2 ^ s) (2 ^ w * _), Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2, Nat.testBit_two_pow_mul_add _ h3]
    split_ifs
    · rw [← Nat.testBit_and, e']
    · rw [← Nat.testBit_and]
/-- the covariance factors in units of `1 / 16` -/
theorem Pk.shr4 {F : Fmt} (hF : F.OKw) {a M : ℕ} {x : ℤ → ℕ} (h : Pk F a x M) (hM : M < 2 ^ 63) :
    Pk F (((a >>' 4) &' (F.J *' (1 <<' (F.w -' 4) -' 1))) +' F.J) (fun i => x i / 16 + 1) (M / 16 + 1) := by
  refine ⟨?_, fun i => by rw [h.per], fun i => by have := h.le i; omega⟩
  simp only [add', mul', shl', sub', shr', land', one_mul]
  have := val_shr (w := F.w) (s := 4) (by have := hF.w; omega) F.n (f := fun i => x i) fun i _ => (h.le i).trans_lt (by have := hF.big' hM; omega)
  rw [h.eq, hF.J, mul_comm (val _ _ _), val_mul]
  simp only [mul_one]
  rw [this, val_add]; rfl
/-- **The mean of a string**: lanes by a residue. -/
theorem lsum_val {F : Fmt} (hF : F.OKw) (h64 : F.w = 64) {f : ℕ → ℕ} {M : ℕ} (hM : M ≤ 2 ^ 49) (h : ∀ i < F.n, f i ≤ M) : lsum F (val F.w F.n f) = ∑ i ∈ range F.n, f i := by
  have h1 : ∑ i ∈ range F.n, f i ≤ F.n * M := by simpa using sum_le_card_nsmul (range F.n) f M fun i hi => h i (mem_range.1 hi)
  have h2 : F.n * M ≤ 1536 * 2 ^ 49 := Nat.mul_le_mul hF.n1536 hM
  have h3 : val F.w F.n f ≡ ∑ i ∈ range F.n, f i [MOD 2 ^ 64 - 1] := by
    unfold val; rw [h64]
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast
    refine sum_congr rfl fun i _ => ?_
    have z : ((2 : ZMod (2 ^ 64 - 1)) ^ 64) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff (2 ^ 64) 1 (2 ^ 64 - 1)).2 (by decide)
      push_cast at this; exact this
    rw [pow_mul, z, one_pow, mul_one]
  simp only [lsum, mod', sub', shl', one_mul]
  rw [h64] at h3 ⊢; rw [h3, Nat.mod_eq_of_lt (by omega)]
/-- a lane is at most the sum -/
theorem per_le_sum {n : ℕ} (hn : 0 < n) {x : ℤ → ℕ} (h : ∀ i, x (i + n) = x i) (i : ℤ) : x i ≤ ∑ j ∈ range n, x j := by
  have hn' : (0 : ℤ) < n := by omega
  have h1 := Int.emod_lt_of_pos i hn'; have h2 := Int.emod_nonneg i hn'.ne'
  have := single_le_sum (f := fun j : ℕ => x j) (fun _ _ => Nat.zero_le _) (mem_range.2 (show (i % n).toNat < n by omega))
  rwa [Int.toNat_of_nonneg h2, per_mod h] at this
end SigmaFifteen.Num
