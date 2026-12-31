import Solutions.Sigma15.NumSpec
import Solutions.Sigma15.Boxes
/-!
# The integer checker: periodic integer strings, their residues, and the meaning of the accumulators
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

/-! ### Strings -/
/-- one period of a string of integers as a number -/
def sval (F : Fmt) (f : ℤ → ℤ) : ℤ := ∑ k ∈ range F.n, f k * 2 ^ (F.w * k)
/-- the string `f` has the period `n`, entries at most `M`, and the residue `a` -/
structure PStr (F : Fmt) (M a : ℤ) (f : ℤ → ℤ) : Prop where
  per : ∀ i, f (i + F.n) = f i
  bd : ∀ i, |f i| ≤ M
  eq : a ≡ sval F f [ZMOD F.BN]
/-- one at the tile `p` -/
def tat (n p : ℕ) (i : ℤ) : ℤ := if (n : ℤ) ∣ i - p then 1 else 0
/-- `1` or `-1` -/
def sgz (sg : Bool) : ℤ := if sg then 1 else -1

variable {F : Fmt}
theorem PStr.mono {M M' a : ℤ} {f : ℤ → ℤ} (h : PStr F M a f) (hM : M ≤ M') : PStr F M' a f := ⟨h.per, fun i => (h.bd i).trans hM, h.eq⟩
theorem PStr.zero : PStr F 0 0 fun _ => 0 := ⟨fun _ => rfl, fun _ => by simp, by simp [sval]⟩
theorem PStr.add {M M' a b : ℤ} {f g : ℤ → ℤ} (h : PStr F M a f) (h' : PStr F M' b g) : PStr F (M + M') (a + b) fun i => f i + g i := by
  refine ⟨fun i => by rw [h.per, h'.per], fun i => (abs_add_le _ _).trans (add_le_add (h.bd i) (h'.bd i)), ?_⟩
  have : sval F (fun i => f i + g i) = sval F f + sval F g := by simp only [sval, add_mul, sum_add_distrib]
  rw [this]; exact h.eq.add h'.eq
theorem PStr.smul {M a : ℤ} {f : ℤ → ℤ} (h : PStr F M a f) (c : ℤ) : PStr F (|c| * M) (c * a) fun i => c * f i := by
  refine ⟨fun i => by rw [h.per], fun i => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.bd i) (abs_nonneg _), ?_⟩
  have : sval F (fun i => c * f i) = c * sval F f := by simp only [sval, mul_sum, mul_assoc]
  rw [this]; exact h.eq.mul_left c
theorem PStr.congr {M a : ℤ} {f g : ℤ → ℤ} (h : PStr F M a f) (hg : ∀ i, f i = g i) : PStr F M a g := by
  have : f = g := funext hg
  rwa [← this]
theorem PStr.sum {M : ℤ} (m : ℕ) {a : ℕ → ℤ} {f : ℕ → ℤ → ℤ} (h : ∀ j < m, PStr F M (a j) (f j)) :
    PStr F (m * M) (∑ j ∈ range m, a j) fun i => ∑ j ∈ range m, f j i := by
  induction m with
  | zero => simpa using PStr.zero
  | succ m ih =>
    simp only [sum_range_succ]
    exact ((ih fun j hj => h j (by omega)).add (h m (by omega))).mono (by push_cast; linarith)
theorem PStr.shift (hF : F.OK) {M a : ℤ} {f : ℤ → ℤ} (h : PStr F M a f) : PStr F M (2 ^ F.w * a) fun i => f (i - 1) := by
  refine ⟨fun i => by rw [← h.per (i - 1)]; congr 1; ring, fun i => h.bd _, (h.eq.mul_left _).trans ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, F.n = n + 1 := ⟨F.n - 1, by have := hF.n64; omega⟩
  have hB : (2 : ℤ) ^ (F.w * (n + 1)) ≡ 1 [ZMOD F.BN] := by
    have := two_pow_modEq hF F.n
    rw [Nat.mod_self, mul_zero, pow_zero, hn] at this
    simpa using (Int.natCast_modEq_iff.2 this)
  have e1 : 2 ^ F.w * sval F f = (∑ k ∈ range n, f k * 2 ^ (F.w * (k + 1))) + f n * 2 ^ (F.w * (n + 1)) := by
    rw [sval, hn, mul_sum, sum_range_succ]
    congr 1
    · exact sum_congr rfl fun k _ => by rw [mul_add, pow_add]; ring
    · rw [mul_add, pow_add]; ring
  have e2 : sval F (fun i => f (i - 1)) = (∑ k ∈ range n, f k * 2 ^ (F.w * (k + 1))) + f n * 1 := by
    rw [sval, hn, sum_range_succ']
    congr 1
    · exact sum_congr rfl fun k _ => by push_cast; rw [add_sub_cancel_right]
    · have := h.per (-1)
      rw [hn] at this; push_cast at this
      simp only [Nat.cast_zero, zero_sub, mul_zero, pow_zero]
      rw [← this]; congr 2; ring
  rw [e1, e2]
  exact (hB.mul_left _).add_left _

theorem tat_nonneg (n p : ℕ) (i : ℤ) : 0 ≤ tat n p i := by unfold tat; split_ifs <;> simp
theorem ps_pt (hF : F.OK) (p : ℕ) : PStr F 1 (2 ^ (F.w * p)) (tat F.n p) ∧ sval F (tat F.n p) = 2 ^ (F.w * (p % F.n)) := by
  have hn := hF.n64
  have e : sval F (tat F.n p) = 2 ^ (F.w * (p % F.n)) := by
    rw [sval, sum_eq_single (p % F.n)]
    · have : (F.n : ℤ) ∣ ((p % F.n : ℕ) : ℤ) - p := by
        push_cast; exact (Int.modEq_iff_dvd.1 (Int.mod_modEq p F.n).symm)
      rw [tat, if_pos this, one_mul]
    · intro b hb hne
      rw [tat, if_neg, zero_mul]
      intro hd
      have h1 := (Int.modEq_iff_dvd.2 hd).symm
      have h2 : b ≡ p [MOD F.n] := Int.natCast_modEq_iff.1 h1
      rw [mem_range] at hb
      exact hne (by rw [← h2, Nat.mod_eq_of_lt hb])
    · intro h; exact absurd (mem_range.2 (Nat.mod_lt _ (by omega))) h
  refine ⟨⟨fun i => ?_, fun i => ?_, ?_⟩, e⟩
  · unfold tat
    have : (F.n : ℤ) ∣ i + F.n - p ↔ (F.n : ℤ) ∣ i - p := by
      rw [show i + (F.n : ℤ) - p = i - p + F.n by ring]; exact dvd_add_self_right
    simp only [this]
  · unfold tat; split_ifs <;> simp
  · rw [e]; exact_mod_cast Int.natCast_modEq_iff.2 (two_pow_modEq hF p)

theorem put_eq (c p : ℕ) : put F c p = c * 2 ^ (F.w * (p % F.n)) := by simp [put, Nat.shiftLeft_eq]
theorem ps_put (hF : F.OK) (c p : ℕ) : PStr F c (put F c p) fun i => c * tat F.n p i := by
  have h := (ps_pt hF p).1.smul c
  have e := (ps_pt hF p).2
  refine ⟨h.per, by simpa using h.bd, ?_⟩
  have : sval F (fun i => c * tat F.n p i) = c * sval F (tat F.n p) := by simp only [sval, mul_sum, mul_assoc]
  rw [this, e, put_eq]; push_cast; rfl
theorem put_le (hF : F.OK) {c p : ℕ} (hc : c < 2 ^ F.w) : put F c p ≤ F.BN := by
  have h1 : p % F.n + 1 ≤ F.n := Nat.mod_lt _ (by have := hF.n64; omega)
  rw [put_eq, hF.BN]
  have h2 : c * 2 ^ (F.w * (p % F.n)) < 2 ^ F.w * 2 ^ (F.w * (p % F.n)) := Nat.mul_lt_mul_of_pos_right hc (by positivity)
  have h3 : 2 ^ F.w * 2 ^ (F.w * (p % F.n)) ≤ 2 ^ (F.w * F.n) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  omega
theorem ps_sput (hF : F.OK) (sg : Bool) {x y : ℕ} (p : ℕ) (hx : x < 2 ^ F.w) (hy : y < 2 ^ F.w) :
    PStr F |(x : ℤ) - y| (sput F sg x y p) fun i => sgz sg * ((x : ℤ) - y) * tat F.n p i := by
  have key : ∀ {x y : ℕ}, y < 2 ^ F.w → PStr F |(x : ℤ) - y| (put F x p + (F.BN - put F y p) : ℕ) fun i => ((x : ℤ) - y) * tat F.n p i := by
    intro x y hy
    have h1 := (ps_put hF x p).add ((ps_put hF y p).smul (-1))
    refine ⟨fun i => by rw [(ps_pt hF p).1.per], fun i => ?_, ?_⟩
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ((ps_pt hF p).1.bd i)
    · have h2 := h1.eq
      have e : (fun i => (x : ℤ) * tat F.n p i + -1 * (y * tat F.n p i)) = fun i => ((x : ℤ) - y) * tat F.n p i := by ext i; ring
      rw [e] at h2
      refine Int.ModEq.trans ?_ h2
      rw [Nat.cast_add, Nat.cast_sub (put_le hF hy)]
      refine Int.modEq_iff_dvd.2 ⟨-1, by ring⟩
  cases sg
  · have := key (x := y) hx
    rw [abs_sub_comm] at this
    exact (this.congr fun i => by simp only [sgz]; norm_num)
  · exact (key hy).congr fun i => by simp [sgz]

/-! ### Accumulators -/
/-- the digits, in units, that the integer strings describe -/
def digZ (F : Fmt) (A : Acc) (u v r : ℤ → ℤ) (i : ℤ) : ℤ := u i + v (i - 1) - v i + F.T * r i + F.T * ((A.Cp : ℤ) - A.Cm)
/-- the integer strings behind the accumulators -/
structure GoodDat (F : Fmt) (N : ℕ) (A : Acc) (u0 u1 v0 v1 dl rs r : ℤ → ℤ) (E d : ℤ) : Prop where
  hu0 : PStr F (N * 2 ^ 48) A.U0 u0
  hu1 : PStr F (N * 2 ^ 48) A.U1 u1
  hv0 : PStr F (N * 2 ^ 48) A.V0 v0
  hv1 : PStr F (N * 2 ^ 48) A.V1 v1
  hdl : PStr F (N * 2 ^ 48) A.DL dl
  hrs : PStr F (N * 2 ^ 48) A.RS rs
  hdl0 : ∀ i, 0 ≤ dl i
  hrs0 : ∀ i, 0 ≤ rs i
  hr : PStr F (N * 2 ^ 13) E r
  hrun : (A.Rp : ℤ) - A.Rm = (2 ^ F.w - 1) * E + d
  hd : |d| ≤ N
  hcp : A.Cp ≤ N
  hcm : A.Cm ≤ N

/-- After deposits of total weight `N` the accumulators describe the strings `a p`, `p ∈ [0, 1]`. -/
def Good (F : Fmt) (N : ℕ) (A : Acc) (a : ℝ → ℤ → ℝ) : Prop :=
  ∃ (u0 u1 v0 v1 dl rs r : ℤ → ℤ) (E d : ℤ), GoodDat F N A u0 u1 v0 v1 dl rs r E d ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1,
    Dec F.n (a p) (fun i => ((1 - p) * digZ F A u0 v0 r i + p * digZ F A u1 v1 r i) / F.T) (fun i => dl i / F.T) (fun i => rs i / F.T)

/-- sum of two accumulators -/
def Acc.add (A A' : Acc) : Acc :=
  ⟨A.U0 + A'.U0, A.U1 + A'.U1, A.V0 + A'.V0, A.V1 + A'.V1, A.DL + A'.DL, A.RS + A'.RS, A.Rp + A'.Rp, A.Rm + A'.Rm, A.Cp + A'.Cp, A.Cm + A'.Cm⟩

theorem good_zero (_ : F.OK) : Good F 0 Acc.zero fun _ _ => 0 := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, ?_, fun p _ => ?_⟩
  · have z : ∀ M : ℤ, PStr F ((0 : ℕ) * M) ((0 : ℕ) : ℤ) fun _ => 0 := fun M => by simpa using PStr.zero
    exact ⟨z _, z _, z _, z _, z _, z _, fun _ => le_rfl, fun _ => le_rfl, z _, by simp [Acc.zero], by simp, le_rfl, le_rfl⟩
  · exact ⟨fun _ => 0, fun _ => 0, fun _ => rfl, fun i => by simp [digZ, Acc.zero]⟩

theorem Good.mono {N N' : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (h : Good F N A a) (hN : N ≤ N') : Good F N' A a := by
  obtain ⟨u0, u1, v0, v1, dl, rs, r, E, d, h, h'⟩ := h
  have hN' : (N : ℤ) ≤ N' := by exact_mod_cast hN
  have m : ∀ {M : ℤ}, 0 ≤ M → (N : ℤ) * M ≤ N' * M := fun hM => mul_le_mul_of_nonneg_right hN' hM
  exact ⟨u0, u1, v0, v1, dl, rs, r, E, d, ⟨h.hu0.mono (m (by norm_num)), h.hu1.mono (m (by norm_num)), h.hv0.mono (m (by norm_num)), h.hv1.mono (m (by norm_num)),
    h.hdl.mono (m (by norm_num)), h.hrs.mono (m (by norm_num)), h.hdl0, h.hrs0, h.hr.mono (m (by norm_num)), h.hrun, h.hd.trans hN', h.hcp.trans hN, h.hcm.trans hN⟩, h'⟩

theorem Good.add {N N' : ℕ} {A A' : Acc} {a a' : ℝ → ℤ → ℝ} (h : Good F N A a) (h' : Good F N' A' a') :
    Good F (N + N') (A.add A') fun p i => a p i + a' p i := by
  obtain ⟨u0, u1, v0, v1, dl, rs, r, E, d, h, k⟩ := h
  obtain ⟨u0', u1', v0', v1', dl', rs', r', E', d', h', k'⟩ := h'
  have m : ∀ {M : ℤ} {x y : ℕ} {f g : ℤ → ℤ}, PStr F (N * M) x f → PStr F (N' * M) y g → PStr F ((N + N' : ℕ) * M) (x + y : ℕ) fun i => f i + g i := by
    intro M x y f g h1 h2; push_cast; rw [add_mul]; exact h1.add h2
  refine ⟨_, _, _, _, _, _, fun i => r i + r' i, E + E', d + d', ⟨m h.hu0 h'.hu0, m h.hu1 h'.hu1, m h.hv0 h'.hv0, m h.hv1 h'.hv1, m h.hdl h'.hdl, m h.hrs h'.hrs,
    fun i => add_nonneg (h.hdl0 i) (h'.hdl0 i), fun i => add_nonneg (h.hrs0 i) (h'.hrs0 i), (h.hr.add h'.hr).mono (by push_cast; linarith), ?_, ?_, ?_, ?_⟩, fun p hp => ?_⟩
  · have := h.hrun; have := h'.hrun
    simp only [Acc.add]; push_cast; linarith
  · push_cast; exact (abs_add_le _ _).trans (add_le_add h.hd h'.hd)
  · exact add_le_add h.hcp h'.hcp
  · exact add_le_add h.hcm h'.hcm
  · convert Dec.add (k p hp) (k' p hp) using 1
    · ext i; simp only [digZ, Acc.add]; push_cast; ring
    · ext i; push_cast; ring
    · ext i; push_cast; ring

theorem Fmt.OK.tile_pos (hF : F.OK) : 0 < F.T := by
  rcases Nat.eq_zero_or_pos F.T with h | h
  · have := hF.dvd; rw [h, zero_mul] at this; norm_num [TU, NA, STEP] at this
  · exact h

theorem Good.turn (hF : F.OK) {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (h : Good F N A a) (sg : Bool) :
    Good F (N + 1) (A.turn sg) fun p i => a p i + sgn sg := by
  have hT : (F.T : ℝ) ≠ 0 := by have := hF.tile_pos; positivity
  have h1 : Good F 1 (Acc.zero.turn sg) fun _ _ => sgn sg := by
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, ?_, fun p _ => ?_⟩
    · have z : ∀ M : ℤ, 0 ≤ M → PStr F ((1 : ℕ) * M) ((0 : ℕ) : ℤ) fun _ => 0 := fun M hM => by simpa using PStr.zero.mono hM
      refine ⟨z _ (by norm_num), z _ (by norm_num), z _ (by norm_num), z _ (by norm_num), z _ (by norm_num), z _ (by norm_num), fun _ => le_rfl, fun _ => le_rfl,
        z _ (by norm_num), by simp [Acc.zero, Acc.turn], by simp, ?_, ?_⟩ <;> cases sg <;> simp [Acc.zero, Acc.turn]
    · refine ⟨fun _ => 0, fun _ => 0, fun _ => rfl, fun i => ?_⟩
      cases sg <;> simp [digZ, Acc.zero, Acc.turn, sgn] <;> field_simp <;> ring
  have h2 := h.add h1
  have e : A.add (Acc.zero.turn sg) = A.turn sg := by cases sg <;> simp [Acc.add, Acc.zero, Acc.turn]
  rwa [e] at h2

end SigmaFifteen.Num
