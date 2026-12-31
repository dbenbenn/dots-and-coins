import Solutions.Sigma15.OneCellB
/-! # The one-partner bound by arcs: sums over the lattice, one cell of distances -/
set_option autoImplicit false
open MeasureTheory SigmaFourteen Finset
namespace SigmaFifteen.One
open SigmaFifteen SigmaFifteen.OneArc
noncomputable section

/-! ### Folds -/
theorem fold_ge {f : ℕ → Acc → Acc} {g : ℕ → ℝ} {ε : ℝ} (n : ℕ) (h : ∀ i < n, ∀ S, S.val ε + g i ≤ (f i S).val ε) (S : Acc) :
    S.val ε + ∑ i ∈ range n, g i ≤ ((List.range n).foldl (fun S i => f i S) S).val ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, sum_range_succ]
    have := h n n.lt_succ_self ((List.range n).foldl (fun S i => f i S) S)
    have := ih fun i hi => h i (hi.trans n.lt_succ_self)
    simp only [List.foldl_cons, List.foldl_nil]; linarith
theorem fold_le {f : ℕ → Acc → Acc} {g : ℕ → ℝ} {ε : ℝ} (n : ℕ) (h : ∀ i < n, ∀ S, (f i S).val ε ≤ S.val ε + g i) (S : Acc) :
    ((List.range n).foldl (fun S i => f i S) S).val ε ≤ S.val ε + ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, sum_range_succ]
    have := h n n.lt_succ_self ((List.range n).foldl (fun S i => f i S) S)
    have := ih fun i hi => h i (hi.trans n.lt_succ_self)
    simp only [List.foldl_cons, List.foldl_nil]; linarith
def z0 : Acc := ⟨0, 0, 0, 0⟩
theorem z0_val (ε : ℝ) : z0.val ε = 0 := by simp [z0, Acc.val]
theorem overL_ge {f : ℕ → ℕ → Acc → Acc} {g : ℕ → ℕ → ℝ} {ε : ℝ} (h : ∀ i < 73, ∀ j < 73, ∀ S, S.val ε + g i j ≤ (f i j S).val ε) :
    ∑ i ∈ range 73, ∑ j ∈ range 73, g i j ≤ (overL f z0).val ε := by
  have := fold_ge (ε := ε) 73 (fun i hi S => fold_ge 73 (fun j hj S => h i hi j hj S) S) z0
  rw [z0_val, zero_add] at this; exact this
theorem overL_le {f : ℕ → ℕ → Acc → Acc} {g : ℕ → ℕ → ℝ} {ε : ℝ} (h : ∀ i < 73, ∀ j < 73, ∀ S, (f i j S).val ε ≤ S.val ε + g i j) :
    (overL f z0).val ε ≤ ∑ i ∈ range 73, ∑ j ∈ range 73, g i j := by
  have := fold_le (ε := ε) 73 (fun i hi S => fold_le 73 (fun j hj S => h i hi j hj S) S) z0
  rw [z0_val, zero_add] at this; exact this

/-! ### The lattice points -/
/-- lattice point number `(i, j)` -/
def ix (i j : ℕ) : ℤ × ℤ := ((i : ℤ) - 36, (j : ℤ) - 36)
theorem lat_eq {i j : ℕ} : lat i j = (2 * i + j + 148, j + 220) := by simp only [lat, Jm]; refine Prod.ext ?_ ?_ <;> simp <;> omega
theorem lOf_lat (i j : ℕ) : lOf (lat i j).1 (lat i j).2 = lp (ix i j) := by
  rw [lat_eq]; unfold lOf lp latPt ix; push_cast; refine Prod.ext ?_ ?_ <;> simp <;> ring
/-- `F0`: the points of the program, `F1`: one more on every side -/
def Fx (n : ℕ) : Finset (ℤ × ℤ) := (range n ×ˢ range n).image fun p => ix p.1 p.2
def F0 : Finset (ℤ × ℤ) := Fx 73
def F1 : Finset (ℤ × ℤ) := Finset.Icc (-37) 37 ×ˢ Finset.Icc (-37) 37
theorem ix_inj : Function.Injective fun p : ℕ × ℕ => ix p.1 p.2 := fun a b h => by
  simp only [ix, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
theorem mem_F0 {a : ℤ × ℤ} : a ∈ F0 ↔ (-36 ≤ a.1 ∧ a.1 ≤ 36) ∧ -36 ≤ a.2 ∧ a.2 ≤ 36 := by
  simp only [F0, Fx, mem_image, mem_product, mem_range, ix, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨h1, h2⟩, rfl⟩; dsimp only; omega
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨(a.1 + 36).toNat, (a.2 + 36).toNat, ⟨by omega, by omega⟩, Prod.ext (by simp only; omega) (by simp only; omega)⟩
theorem sum_ix (n : ℕ) (g : ℤ × ℤ → ℝ) : ∑ a ∈ Fx n, g a = ∑ i ∈ range n, ∑ j ∈ range n, g (ix i j) := by
  rw [Fx, sum_image fun a _ b _ h => ix_inj h, sum_product]
theorem sum_F0 (g : ℤ × ℤ → ℝ) : ∑ a ∈ F0, g a = ∑ i ∈ range 73, ∑ j ∈ range 73, g (ix i j) :=
  sum_ix 73 g
theorem mem_F1 {a : ℤ × ℤ} : a ∈ F1 ↔ (-37 ≤ a.1 ∧ a.1 ≤ 37) ∧ -37 ≤ a.2 ∧ a.2 ≤ 37 := by simp only [F1, mem_product, mem_Icc]
attribute [irreducible] F0 F1
theorem F0_sub : F0 ⊆ F1 := by
  intro a h
  rw [mem_F0] at h; rw [mem_F1]; omega
theorem far_norm {a : ℤ × ℤ} (h : a ∉ F0) : 64 ≤ √(nsq (lp a)) := by
  rw [mem_F0] at h
  refine Real.le_sqrt_of_sq_le ?_
  have h : 37 ^ 2 ≤ a.1 ^ 2 ∨ 37 ^ 2 ≤ a.2 ^ 2 := by
    by_contra hn
    push Not at hn
    exact h ⟨abs_le.1 (by have := abs_lt_of_sq_lt_sq hn.1 (by norm_num); omega), abs_le.1 (by have := abs_lt_of_sq_lt_sq hn.2 (by norm_num); omega)⟩
  have : (64 : ℤ) ^ 2 ≤ (2 * a.1 + a.2) ^ 2 + 3 * a.2 ^ 2 := by rcases h with h | h <;> nlinarith [sq_nonneg (a.1 + 2 * a.2), sq_nonneg (2 * a.1 + a.2)]
  have : ((64 : ℤ) : ℝ) ^ 2 ≤ (2 * a.1 + a.2) ^ 2 + 3 * a.2 ^ 2 := by exact_mod_cast this
  simpa [nsq, lp, latPt] using this

/-- the three neighbors -/
def D3 : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 1)}
def G1 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (F0 ×ˢ D3).image fun p => (p.1, p.1 + p.2)
theorem sum_G1 (g : ℤ × ℤ → ℤ × ℤ → ℝ) : ∑ q ∈ G1, g q.1 q.2 = ∑ i ∈ range 73, ∑ j ∈ range 73, (g (ix i j) (ix i j + (1, 0)) + g (ix i j) (ix i j + (0, 1)) + g (ix i j) (ix i j + (-1, 1))) := by
  rw [G1, sum_image fun a _ b _ h => by
    simp only [Prod.mk.injEq] at h; obtain ⟨h1, h2⟩ := h; rw [h1] at h2; exact Prod.ext h1 (add_left_cancel h2), sum_product, sum_F0]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [D3, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]
theorem G1_ok : ∀ q ∈ G1, q.1 ∈ F1 ∧ q.2 ∈ F1 ∧ q.1 ≠ q.2 ∧ (q.2, q.1) ∉ G1 := by
  intro q hq
  simp only [G1, mem_image, mem_product, D3, mem_insert, mem_singleton, mem_F0, Prod.exists] at hq ⊢
  obtain ⟨a, b, c, d, ⟨h1, h2⟩, rfl⟩ := hq
  simp only [mem_F1, ne_eq, Prod.mk.injEq, not_exists, not_and, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
  refine ⟨by omega, by omega, by omega, ?_⟩
  rintro a' b' c' d' h2' h3 h4 h5
  omega

attribute [irreducible] G1

/-! ### The arcs as functions of the point -/
/-- the arc in units, `r` fixed -/
def FN (r : ℝ) (a : ℤ × ℤ) (y : PQ) : ℝ := ha * hf r (lp a) y
theorem ha_pos : 0 < ha := by unfold ha; positivity
theorem FN_mem (r : ℝ) (a : ℤ × ℤ) (y : PQ) : 0 ≤ FN r a y ∧ FN r a y ≤ ha :=
  ⟨mul_nonneg ha_pos.le (hf_mem r _ _).1, mul_le_of_le_one_right ha_pos.le (hf_mem r _ _).2⟩
theorem FN_eq (r : ℝ) (a : ℤ × ℤ) (y : PQ) : FN r a y = arcU (xf r (lp a) y) := rfl
theorem bdN (ρ : ℝ → ℝ) (a : ℤ × ℤ) : Bd fun ε y => FN (ρ ε) a y :=
  ⟨fun ε => (meas_hf (ρ ε) (lp a)).const_mul _, fun ε y => (FN_mem _ _ _).1, ha, fun ε y => (FN_mem _ _ _).2⟩
theorem bdL (ρ : ℝ → ℝ) (a b : ℤ × ℤ) : Bd fun ε y => ovU (ρ ε) a b y :=
  ⟨fun ε => (meas_ov (ρ ε) a b).const_mul _, fun ε y => mul_nonneg (by have := ha_pos; positivity) (ov_mem _ _ _ _).1, 2 * ha,
    fun ε y => mul_le_of_le_one_right (by have := ha_pos; positivity) (ov_mem _ _ _ _).2⟩
theorem FN_zero {r : ℝ} {a : ℤ × ℤ} {y : PQ} (h : 1 ≤ xf r (lp a) y) : FN r a y = 0 := by
  rw [FN_eq, arcU, Real.arccos_eq_zero.2 h]; simp
/-- a direction in terms of `w` -/
theorem dir_eq {y : PQ} (h : y ∈ HB) : Disks.dir y = dirw (y.2 / y.1) := by
  have y0 : 0 < y.1 := lt_of_lt_of_le (by norm_num) h.1.1
  have e : √(nsq y) = y.1 * √(1 + 3 * (y.2 / y.1) ^ 2) := by
    rw [show nsq y = y.1 ^ 2 * (1 + 3 * (y.2 / y.1) ^ 2) by unfold nsq; field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq y0.le]
  have p : 0 < √(1 + 3 * (y.2 / y.1) ^ 2) := Real.sqrt_pos.2 (by positivity)
  unfold Disks.dir dirw
  rw [e]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp
theorem lp_zero : lp (0, 0) = 0 := by simp [lp, latPt]
theorem hf_dir_zero {y : PQ} (h : y ∈ HB) {r : ℝ} (hr : 0 < r) : hf r 0 (Disks.dir y) = Real.arccos (r / 2) / Real.pi := by
  have h0 : nsq (Disks.dir y) = 1 := Disks.nsq_dir (Pt.ne (HB_Pt h))
  have e : xf r 0 (Disks.dir y) = r / 2 := by
    unfold xf
    rw [zero_sub, show nsq (-Disks.dir y) = nsq (Disks.dir y) by simp [nsq], h0]
    simp [nsq, ip]; field_simp
  rw [hf, e]

/-! ### Trees over the whole region -/
theorem roots_ge {s : ℕ} (hs : s ≤ Dm) {u : PQ → ℝ} {F : ℝ → PQ → ℝ} (hF : Bd F) (iu : IntegrableOn u HB) {ε : ℝ} {f : ℕ → ℕ → Acc → Acc}
    (h : ∀ i < 16, ∀ j < 4, ∀ S, S.val ε + 2 ^ 26 * (∫ y in bx s 0 i j, u y * F ε y) ≤ (f i j S).val ε) (S : Acc) :
    S.val ε + 2 ^ 26 * (∫ y in SB s, u y * F ε y) ≤ (roots f S).val ε := by
  rw [← roots_int hs (hF.int mHB iu ε), mul_sum]
  simp only [mul_sum]
  exact fold_ge 16 (fun i hi S => fold_ge 4 (fun j hj S => h i hi j hj S) S) S
theorem roots_le {s : ℕ} (hs : s ≤ Dm) {u : PQ → ℝ} {F : ℝ → PQ → ℝ} (hF : Bd F) (iu : IntegrableOn u HB) {ε : ℝ} {f : ℕ → ℕ → Acc → Acc}
    (h : ∀ i < 16, ∀ j < 4, ∀ S, (f i j S).val ε ≤ S.val ε + 2 ^ 26 * (∫ y in bx s 0 i j, u y * F ε y)) (S : Acc) :
    (roots f S).val ε ≤ S.val ε + 2 ^ 26 * (∫ y in SB s, u y * F ε y) := by
  rw [← roots_int hs (hF.int mHB iu ε), mul_sum]
  simp only [mul_sum]
  exact fold_le 16 (fun i hi S => fold_le 4 (fun j hj S => h i hi j hj S) S) S
theorem int_SB {s : ℕ} {u f : PQ → ℝ} (h : ∀ y ∈ HB, y ∉ SB s → f y = 0) : ∫ y in SB s, u y * f y = ∫ y in HB, u y * f y :=
  (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero mHB (SB_sub s) fun y hy => by rw [h y hy.1 hy.2, mul_zero]).symm

/-! ### What is known of the environment -/
/-- everything about `Env` that the sums use, for densities `u, v, tt` -/
structure EnvOK (E : Env) (u v tt : PQ → ℝ) : Prop where
  tab : TabOK E.T
  t : TreeOK E.t 0 E.lev u
  ts : TreeOK E.ts E.s E.levS u
  dt : E.lev ≤ Dm
  dts : E.s + E.levS ≤ Dm
  tm : TreeMOK E.tm E.levM v
  W0 : (E.W0 : ℝ) / 2 ^ 50 ≤ ∫ y in HB, v y
  cc : (E.cc : ℝ) / 2 ^ 40 ≤ ∫ y in Hs, tt y

theorem nl_zero {i j : ℕ} : nsqL (lat i j).1 (lat i j).2 = 0 ↔ ix i j = 0 := by
  rw [lat_eq]
  simp only [nsqL, dist, ix, Prod.mk_eq_zero]
  constructor
  · intro h
    have h1 := Nat.eq_zero_of_add_eq_zero h
    have h2 := mul_self_eq_zero.1 h1.1
    have h3 := mul_self_eq_zero.1 (by omega : (if j + 220 ≤ 256 then 256 - (j + 220) else j + 220 - 256) * (if j + 220 ≤ 256 then 256 - (j + 220) else j + 220 - 256) = 0)
    split_ifs at h2 h3 <;> omega
  · rintro ⟨h1, h2⟩
    have e1 : i = 36 := by omega
    have e2 : j = 36 := by omega
    subst e1 e2; rfl

section Cell
variable {E : Env} {u v tt : PQ → ℝ} (hE : EnvOK E u v tt) (hu : ∀ y, 0 ≤ u y) (hv : ∀ y, 0 ≤ v y) (iu : IntegrableOn u HB) (iv : IntegrableOn v HB)
  {rc a : ℕ} {ρ : ℝ → ℝ}
include hE hu iu

/-- outside of the strip a lattice point other than 0 has no arc -/
def StripZ (s : ℕ) (ρ : ℝ → ℝ) : Prop := ∀ ε ∈ I1, ∀ b : ℤ × ℤ, b ≠ 0 → ∀ y ∈ HB, y ∉ SB s → FN (ρ ε) b y = 0
def FarZ (C : Cel) (ρ : ℝ → ℝ) : Prop := ∀ i < 73, ∀ j < 73, far C (nsqL (lat i j).1 (lat i j).2) = true → ∀ ε ∈ I1, ∀ y, Pt y → FN (ρ ε) (ix i j) y = 0

theorem N_ok (P0 P : Par) (e0 : P0.t = E.t ∧ P0.lev = E.lev ∧ P0.C = P.C) (e : P.t = E.ts ∧ P.lev = E.levS) (hst : StripZ E.s ρ) (hfar : FarZ P.C ρ)
    (H0 : ∀ i < 73, ∀ j < 73, let l := lat i j; far P.C (nsqL l.1 l.2) = false → HypN P0 l.1 l.2 (nsqL l.1 l.2) fun ε y => FN (ρ ε) (ix i j) y)
    (H : ∀ i < 73, ∀ j < 73, let l := lat i j; far P.C (nsqL l.1 l.2) = false → HypN P l.1 l.2 (nsqL l.1 l.2) fun ε y => FN (ρ ε) (ix i j) y) {ε : ℝ} (hε : ε ∈ I1) :
    ∑ b ∈ F0, 2 ^ 26 * (∫ y in HB, u y * FN (ρ ε) b y) ≤ (cellNsum P0 P).val ε := by
  rw [sum_F0]
  refine overL_ge fun i hi j hj S => ?_
  dsimp only
  split_ifs with h1 h2
  · rw [int_zero_on mHB fun y hy => hfar i hi j hj h1 ε hε y (HB_Pt hy)]; simp
  · have hF := bdN ρ (ix i j)
    rw [← SB_zero]
    exact roots_ge (Nat.zero_le _) hF iu (fun a ha b hb S => recN_ok (s := 0) (by rw [e0.1, e0.2.1]; exact hE.t) (by rw [e0.2.1]; have := hE.dt; omega) hu iu
      (H0 i hi j hj (by simpa using h1)) hε _ 0 a b S (by omega) (by omega) (by omega) (by omega)) S
  · have hF := bdN ρ (ix i j)
    rw [← int_SB (s := E.s) fun y hy hn => hst ε hε _ (fun h => h2 (nl_zero.2 h)) y hy hn]
    exact roots_ge (by have := hE.dts; omega) hF iu (fun a ha b hb S => recN_ok (s := E.s) (by rw [e.1, e.2]; exact hE.ts) (by rw [e.2]; exact hE.dts) hu iu
      (H i hi j hj (by simpa using h1)) hε _ 0 a b S (by omega) (by omega) (by omega) (by omega)) S

/-- the sum of the first cell -/
def cellZsum (P0 P : Par) : Acc := overL (fun i j S =>
      let l := lat i j; let nl := nsqL l.1 l.2
      let Q := if nl = 0 then P0 else P
      if far P.C nl then S else roots (fun a b S => recZ Q l.1 l.2 nl (Q.lev + 1) 0 4 a b S) S) ⟨0, 0, 0, 0⟩
theorem Z_ok (P0 P : Par) (e0 : P0.t = E.t ∧ P0.lev = E.lev ∧ P0.C = P.C) (e : P.t = E.ts ∧ P.lev = E.levS) (hst : StripZ E.s ρ) (hfar : FarZ P.C ρ)
    (H0 : ∀ i < 73, ∀ j < 73, let l := lat i j; far P.C (nsqL l.1 l.2) = false → HypZ P0 l.1 l.2 (nsqL l.1 l.2) fun ε y => FN (ρ ε) (ix i j) y)
    (H : ∀ i < 73, ∀ j < 73, let l := lat i j; far P.C (nsqL l.1 l.2) = false → HypZ P l.1 l.2 (nsqL l.1 l.2) fun ε y => FN (ρ ε) (ix i j) y) {ε : ℝ} (hε : ε ∈ I1) :
    ∑ b ∈ F0, 2 ^ 26 * (∫ y in HB, u y * FN (ρ ε) b y) ≤ (cellZsum P0 P).val ε := by
  rw [sum_F0]
  refine overL_ge fun i hi j hj S => ?_
  dsimp only
  by_cases h1 : far P.C (nsqL (lat i j).1 (lat i j).2) = true
  · rw [if_pos h1, int_zero_on mHB fun y hy => hfar i hi j hj h1 ε hε y (HB_Pt hy)]; simp
  rw [if_neg h1]
  have hF := bdN ρ (ix i j)
  by_cases h2 : nsqL (lat i j).1 (lat i j).2 = 0
  · rw [if_pos h2, ← SB_zero]
    exact roots_ge (Nat.zero_le _) hF iu (fun a ha b hb S => recZ_ok (s := 0) (by rw [e0.1, e0.2.1]; exact hE.t) (by rw [e0.2.1]; have := hE.dt; omega) hu iu
      (H0 i hi j hj (by simpa using h1)) hε _ 0 a b S (by omega) (by omega) (by omega) (by omega)) S
  · rw [if_neg h2, ← int_SB (s := E.s) fun y hy hn => hst ε hε _ (fun h => h2 (nl_zero.2 h)) y hy hn]
    exact roots_ge (by have := hE.dts; omega) hF iu (fun a ha b hb S => recZ_ok (s := E.s) (by rw [e.1, e.2]; exact hE.ts) (by rw [e.2]; exact hE.dts) hu iu
      (H i hi j hj (by simpa using h1)) hε _ 0 a b S (by omega) (by omega) (by omega) (by omega)) S

/-- the three neighbors in the program -/
def dN3 : List ((ℕ × ℕ × ℕ) × (ℤ × ℤ)) := [((2, 0, 0), (1, 0)), ((1, 0, 1), (0, 1)), ((0, 1, 1), (-1, 1))]

set_option maxHeartbeats 2000000 in
theorem L_ok (P : Par) (e : P.t = E.ts ∧ P.lev = E.levS)
    (H : ∀ i < 73, ∀ j < 73, ∀ p m q dd, ((p, m, q), dd) ∈ dN3 → far P.C (nsqL (lat i j).1 (lat i j).2) = false →
      far P.C (nsqL ((lat i j).1 + p - m) ((lat i j).2 + q)) = false →
      HypL P (lat i j).1 (lat i j).2 (nsqL (lat i j).1 (lat i j).2) ((lat i j).1 + p - m) ((lat i j).2 + q) (nsqL ((lat i j).1 + p - m) ((lat i j).2 + q)) p m q
        fun ε y => ovU (ρ ε) (ix i j) (ix i j + dd) y) {ε : ℝ} (hε : ε ∈ I1) :
    (cellLsum P).val ε ≤ ∑ q ∈ G1, 2 ^ 26 * (∫ y in HB, u y * ovU (ρ ε) q.1 q.2 y) := by
  rw [sum_G1 fun a b => 2 ^ 26 * (∫ y in HB, u y * ovU (ρ ε) a b y)]
  refine overL_le fun i hi j hj S => ?_
  have nn : ∀ d : ℤ × ℤ, 0 ≤ (2 : ℝ) ^ 26 * (∫ y in HB, u y * ovU (ρ ε) (ix i j) (ix i j + d) y) := fun d => mul_nonneg (by positivity) ((bdL ρ _ _).int_nn hu _ ε)
  have H := H i hi j hj
  dsimp only
  generalize (lat i j).1 = l1 at H ⊢
  generalize (lat i j).2 = l2 at H ⊢
  by_cases h1 : far P.C (nsqL l1 l2) = true
  · rw [if_pos h1]; linarith [nn (1, 0), nn (0, 1), nn (-1, 1)]
  rw [if_neg h1]
  have key : ∀ p m q dd, ((p, m, q), dd) ∈ dN3 → ∀ S : Acc, (if far P.C (nsqL (l1 + p - m) (l2 + q)) = true then S else
      roots (fun a b S => recL P l1 l2 (nsqL l1 l2) (l1 + p - m) (l2 + q) (nsqL (l1 + p - m) (l2 + q)) p m q (P.lev + 1) 0 4 a b S) S).val ε ≤
      S.val ε + 2 ^ 26 * (∫ y in HB, u y * ovU (ρ ε) (ix i j) (ix i j + dd) y) := fun p m q dd hd S => by
    split_ifs with h2
    · linarith [nn dd]
    have hF := bdL ρ (ix i j) (ix i j + dd)
    refine (roots_le (s := E.s) (by have := hE.dts; omega) hF iu (fun a ha b hb S => recL_ok (s := E.s) (by rw [e.1, e.2]; exact hE.ts) (by rw [e.2]; exact hE.dts) hu iu
      (H p m q dd hd (by simpa using h1) (by simpa using h2)) hε _ 0 a b S (by omega) (by omega) (by omega) (by omega)) S).trans ?_
    have := setIntegral_mono_set (hF.int mHB iu ε) (Filter.Eventually.of_forall fun y => mul_nonneg (hu y) (hF.nn ε y)) (SB_sub E.s).eventuallyLE
    linarith
  have k1 := key 2 0 0 (1, 0) (by simp [dN3]) S
  have k2 := key 1 0 1 (0, 1) (by simp [dN3])
  have k3 := key 0 1 1 (-1, 1) (by simp [dN3])
  refine (k3 _).trans ?_
  have k2' := k2 (if far P.C (nsqL (l1 + 2 - 0) (l2 + 0)) = true then S else
      roots (fun a b S => recL P l1 l2 (nsqL l1 l2) (l1 + 2 - 0) (l2 + 0) (nsqL (l1 + 2 - 0) (l2 + 0)) 2 0 0 (P.lev + 1) 0 4 a b S) S)
  linarith

omit hu iu
include hv iv
theorem M_ok (P : ParM) (e : P.t = E.tm) (H : ∀ i < 73, ∀ j < 73, let l := lat i j; far P.C (nsqL l.1 l.2) = false → HypM P l.1 l.2 (nsqL l.1 l.2) fun ε p => ha * hf (ρ ε) (lp (ix i j)) (dirw p.1))
    (hr : ∀ ε ∈ I1, 0 < ρ ε)
    (Z : (zeroM P.T P.C).1 ≠ 0 → (zeroM P.T P.C).2 ≤ (zeroM P.T P.C).1 ∧ ∀ ε ∈ I1, (zeroM P.T P.C).1 + sgn false (zeroM P.T P.C).2 * ε ≤ arcU (ρ ε / 2)) {ε : ℝ} (hε : ε ∈ I1) :
    (cellMsum P E.levM E.W0).val ε ≤ ∑ b ∈ F0, 2 ^ 26 * (∫ y in HB, v y * (ha * hf (ρ ε) (lp b) (Disks.dir y))) := by
  rw [sum_F0]
  refine overL_le fun i hi j hj S => ?_
  have nn : 0 ≤ (2 : ℝ) ^ 26 * (∫ y in HB, v y * (ha * hf (ρ ε) (lp (ix i j)) (Disks.dir y))) :=
    mul_nonneg (by positivity) (integral_nonneg fun y => mul_nonneg (hv y) (mul_nonneg ha_pos.le (hf_mem _ _ _).1))
  dsimp only
  split_ifs with h1 h2
  · linarith
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
    obtain ⟨z1, z2⟩ := Z h2.2
    have e0 : lp (ix i j) = 0 := by rw [nl_zero.1 h2.1]; exact lp_zero
    have c : ∫ y in HB, v y * (ha * hf (ρ ε) (lp (ix i j)) (Disks.dir y)) = (∫ y in HB, v y) * arcU (ρ ε / 2) := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun mHB fun y hy => ?_
      simp only [e0, hf_dir_zero hy (hr ε hε), arcU]
    rw [c]
    have h3 := S.val_sub E.W0 (zeroM P.T P.C).1 false (zeroM P.T P.C).2 z1 hε
    have hd' : ((zeroM P.T P.C).2 : ℝ) ≤ (zeroM P.T P.C).1 := by exact_mod_cast z1
    have hv0 : 0 ≤ (zeroM P.T P.C).1 + sgn false (zeroM P.T P.C).2 * ε := by
      have d0 : (0 : ℝ) ≤ (zeroM P.T P.C).2 := Nat.cast_nonneg _
      simp only [sgn, if_false, Bool.false_eq_true]; nlinarith [hε.1, hε.2]
    have h4 := (mul_le_mul_of_nonneg_right hE.W0 hv0).trans (mul_le_mul_of_nonneg_left (z2 ε hε) (integral_nonneg hv))
    have h5 : (2 : ℝ) ^ 26 * (E.W0 / 2 ^ 50 * ((zeroM P.T P.C).1 + sgn false (zeroM P.T P.C).2 * ε)) = E.W0 * ((zeroM P.T P.C).1 + sgn false (zeroM P.T P.C).2 * ε) / 2 ^ 24 := by ring
    linarith [mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 ^ 26 by positivity)]
  · have hh := H i hi j hj (by simpa using h1)
    have c : ∫ y in HB, v y * (ha * hf (ρ ε) (lp (ix i j)) (Disks.dir y)) = ∫ y in HB, v y * (ha * hf (ρ ε) (lp (ix i j)) (dirw (y.2 / y.1))) :=
      setIntegral_congr_fun mHB fun y hy => by simp only [dir_eq hy]
    rw [c, ← rootsM_int (hh.bd.int mHB iv ε), mul_sum]
    exact fold_le 16 (fun a ha S => recM_ok (by rw [e]; exact hE.tm) hv iv hh hε _ 0 a S (by omega) (by omega) (by omega)) S
end Cell

/-- **Sums to the one-partner term.** `N, L, M` in the units of the program. -/
theorem total {L : ℕ} {b : ℕ → ℝ} (h1 : b 0 = 1) (hm : Monotone b) (hL : 4 / 3 ≤ b L) (q : ℕ → Quad) {u v t : PQ → ℝ}
    (iu : IntegrableOn u HB) (iv : IntegrableOn v HB) (it : IntegrableOn t Hs)
    (h2 : ∀ l < L, ∀ᵐ y, y ∈ HalfBand b l → (q l).aN ≤ u y) (h3 : ∀ l < L, ∀ᵐ y, y ∈ HalfBand b l → v y ≤ (q l).aM)
    (h4 : ∀ l < L, ∀ᵐ y, y ∈ HalfBand b l → t y ≤ (q l).cc) (hu0 : ∀ y, 0 ≤ u y) (hv0 : ∀ y, 0 ≤ v y) (hv1 : ∀ y ∈ HB, nsq y < 1 → v y = 0) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 60)
    {N Λ M T : ℝ} (hN : ∑ a ∈ F0, 2 ^ 26 * (∫ y in HB, u y * FN r a y) ≤ N) (hΛ : Λ ≤ ∑ g ∈ G1, 2 ^ 26 * (∫ y in HB, u y * ovU r g.1 g.2 y))
    (hM : M ≤ ∑ a ∈ F0, 2 ^ 26 * (∫ y in HB, v y * (ha * hf r (lp a) (Disks.dir y)))) (hT : T ≤ ∫ y in Hs, t y) :
    -(Sterm L b q r) ≤ (2 * N - Λ - 2 * M - 3 * 2 ^ 59 * T) / 2 ^ 57 := by
  have no : ∀ a, a ∉ F0 → ∀ y, Pt y → NoArc r y a := fun a ha y hy => noArc_of_norm hy hr (Or.inl (by linarith [far_norm ha]))
  have z : ∀ a ∈ F1, a ∉ F0 → (∫ y in HB, u y * hf r (lp a) y) = 0 := fun a _ ha => int_zero_on mHB fun y hy => by
    have hy := HB_Pt hy
    have hm : √(nsq y) < 1.1548 := by rw [Real.sqrt_lt' (by norm_num)]; exact hy.2.2.trans (by norm_num)
    have h0 : 0 < nsq (lp a - y) := by rw [nsq_sub_comm]; exact Real.sqrt_pos.1 (cen hy a).1
    have t1 := sqrt_nsq_add_le (lp a - y) y
    rw [sub_add_cancel] at t1
    exact hf_zero_of_far hr h0 (Or.inl (by linarith [far_norm ha]))
  have := Sterm_le_box h1 hm hL q iu iv it h2 h3 h4 hu0 hv0 hv1 hr F1 F0 (fun a ha => no a fun h => ha (F0_sub h)) G1 G1_ok
  refine this.trans ?_
  rw [← sum_subset F0_sub z]
  have e1 : ∑ a ∈ F0, 2 ^ 26 * (∫ y in HB, u y * FN r a y) = 2 ^ 26 * ha * ∑ a ∈ F0, ∫ y in HB, u y * hf r (lp a) y := by
    rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
    simp only [FN, mul_left_comm _ ha, integral_const_mul]; ring
  have e2 : ∑ g ∈ G1, 2 ^ 26 * (∫ y in HB, u y * ovU r g.1 g.2 y) = 2 ^ 27 * ha * ∑ g ∈ G1, ∫ y in HB, u y * ov r g.1 g.2 y := by
    rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
    simp only [ovU, mul_left_comm _ (2 * ha), integral_const_mul]; ring
  have e3 : ∑ a ∈ F0, 2 ^ 26 * (∫ y in HB, v y * (ha * hf r (lp a) (Disks.dir y))) = 2 ^ 26 * ha * ∑ a ∈ F0, ∫ y in HB, v y * hf r (lp a) (Disks.dir y) := by
    rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
    simp only [mul_left_comm _ ha, integral_const_mul]; ring
  rw [e1] at hN; rw [e2] at hΛ; rw [e3] at hM
  unfold ha at hN hΛ hM
  rw [le_div_iff₀ (by positivity)]
  norm_num at hN hΛ hM ⊢
  linarith
end
end SigmaFifteen.One
