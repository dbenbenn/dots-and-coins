import Solutions.Sigma15.NumPair3
/-!
# The integer checker: one corner of a table, and one product in real numbers
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open Finset Tile

variable {F : Fmt} {W : ℕ}
/-- **One corner of the table**, lane by lane. -/
theorem corner (hF : F.OKw) {p n l c o tt : ℕ} {P N L C : ℤ → ℕ} (hp : CgS hF p P) (hn : CgS hF n N) (hl : CgS hF l L) (hc : CgS hF c C)
    (bP : ∀ k, P k ≤ 2 ^ 16 * (3072 * 2 ^ 24)) (bN : ∀ k, N k ≤ 2 ^ 16 * (3072 * 2 ^ 24)) (bL : ∀ k, L k ≤ 2 ^ 16 * (3072 * 1638400 * 2 ^ 12)) (bC : ∀ k, C k ≤ 2 ^ 16 * (3073 * 2 ^ 30))
    (ho : o ≤ 2 ^ 61) (ht : LaneBd F tt (2 ^ 62))
    (h : Nat.beq (fmonus F ((p %' F.BN) <<' 8 +' ((l <<' 2) %' F.BN +' fmax F (c %' F.BN) (rotD F (c %' F.BN)) +' o *' F.J)) (tt +' (n %' F.BN) <<' 8)) 0 = true) (k : ℤ) :
    256 * P k + 4 * L k + C k + o ≤ ln F tt k + 256 * N k ∧ 256 * P (k + 1) + 4 * L (k + 1) + C k + o ≤ ln F tt (k + 1) + 256 * N (k + 1) := by
  have e := Nat.eq_of_beq_eq_true h
  simp only [shl', mod', mul', add'] at e
  have a1 := (hp.pk bP (by norm_num)).smul 256
  have a2 := (hl.smul (2 ^ 2)).pk (M := 2 ^ 16 * (3072 * 1638400 * 2 ^ 12) * 4) (fun k => by have := bL k; omega) (by norm_num)
  have a3 := hc.pk bC (by norm_num)
  have a4 := a3.maxS hF (a3.rotDS hF (by norm_num)) (by norm_num) (by norm_num)
  have a5 := a1.add ((a2.add a4).add (Pk.constS hF o))
  have a6 := (ht.ln hF (by norm_num)).add ((hn.pk bN (by norm_num)).smul 256)
  rw [show p % F.BN * 2 ^ 8 = 256 * (p % F.BN) by ring, show n % F.BN * 2 ^ 8 = 256 * (n % F.BN) by ring] at e
  have key := (a5.monusS hF a6 (by simp only [max_self]; omega) (by norm_num)).le_of_zeroS hF e (by simp only [max_self]; omega)
  have k1 := key k
  have k2 := key (k + 1)
  rw [add_sub_cancel_right] at k2
  have := le_max_left (C k) (C (k - 1)); have := le_max_right (C (k + 1)) (C k)
  omega

/-! ### Real numbers -/
/-- four corners, two grid angles -/
def wz (p p' g : ℝ) (z z' : Fin 4 → ℝ) : ℝ :=
  (1 - p) * (1 - p') * ((1 - g) * z 0 + g * z' 0) + (1 - p) * p' * ((1 - g) * z 1 + g * z' 1) + p * (1 - p') * ((1 - g) * z 2 + g * z' 2) + p * p' * ((1 - g) * z 3 + g * z' 3)
theorem wz_mono {p p' g : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1) {z z' t t' : Fin 4 → ℝ} (h : ∀ q, z q ≤ t q) (h' : ∀ q, z' q ≤ t' q) :
    wz p p' g z z' ≤ wz p p' g t t' := by
  obtain ⟨p0, p1⟩ := hp
  obtain ⟨q0, q1⟩ := hp'
  obtain ⟨g0, g1⟩ := hg
  have a := sub_nonneg.2 p1; have b := sub_nonneg.2 q1; have c := sub_nonneg.2 g1
  have k : ∀ q, (1 - g) * z q + g * z' q ≤ (1 - g) * t q + g * t' q := fun q => add_le_add (mul_le_mul_of_nonneg_left (h q) c) (mul_le_mul_of_nonneg_left (h' q) g0)
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (k 0) (mul_nonneg a b)) (mul_le_mul_of_nonneg_left (k 1) (mul_nonneg a q0)))
    (mul_le_mul_of_nonneg_left (k 2) (mul_nonneg p0 b))) (mul_le_mul_of_nonneg_left (k 3) (mul_nonneg p0 q0))
/-- the lanes of a product at the corner `q`, covariances at `k₀` -/
def PT.z (F : Fmt) (x : PT) (k₀ k : ℤ) (q : Fin 4) : ℝ := 256 * x.P F (cA q) (cB q) k - 256 * x.N F (cA q) (cB q) k + 4 * x.L F k + x.C F k₀
/-- the coefficient `k` in units of `u` serves for `K` -/
def Coef.For (k : Coef) (u K : ℝ) : Prop := (k.neg = false ∧ K ≤ 0 ∧ -K ≤ k.up * u) ∨ (k.neg = true ∧ k.dn * u ≤ K ∧ K ≤ k.up * u)

theorem c2_cast (n : ℕ) (x y : ℤ → ℕ) (k : ℤ) : (c2 n x y k : ℝ) = cc n x y k + cc n x y (-k) := by unfold c2; push_cast; rfl

/-- **One product** -/
theorem two_le (hF : F.OKw) (x : PT) {u K : ℝ} (hu : 0 ≤ u) (hK : x.1.For u K) {p p' g : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    two F.n (x.2.1.strS F) (x.2.2.strS F) K p p' k g ≤ u / (2 ^ 8 * F.n * (F.T : ℝ) ^ 2) * wz p p' g (x.z F k k) (x.z F k (k + 1)) := by
  obtain ⟨κ, X, Y⟩ := x
  have hTr : (0 : ℝ) < F.T := by exact_mod_cast hF.T_pos
  have hnr : (0 : ℝ) < F.n := by have := hF.n64; exact_mod_cast (show 0 < F.n by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (F.T : ℝ) ^ 2 * F.n := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have dc : ∀ a b j, dcor F.n (lan F a) (lan F b) j = cc F.n (ln F a) (ln F b) j / c := fun a b j => by rw [hc]; exact dcor_cc (fun _ => rfl) (fun _ => rfl) j
  have em : ∀ j, Tile.main F.n (X.strS F) (Y.strS F) p p' j = ((1 - p) * (1 - p') * cc F.n (ln F X.m0) (ln F Y.m0) j + (1 - p) * p' * cc F.n (ln F X.m0) (ln F Y.m1) j +
      p * (1 - p') * cc F.n (ln F X.m1) (ln F Y.m0) j + p * p' * cc F.n (ln F X.m1) (ln F Y.m1) j) / c := fun j => by
    simp only [Tile.main, Der.strS, Der.str, dc]; ring
  have el : ∀ j, lin F.n (X.strS F) (Y.strS F) j = (cc F.n (ln F X.dl) (ln F Y.gr0) j + cc F.n (ln F X.rs) (ln F Y.up) j + cc F.n (ln F X.up) (ln F Y.rs) j +
      (cc F.n (ln F X.gr) (ln F Y.dv) j : ℝ) / 64) / c := fun j => by
    have e : dcor F.n (lan F X.gr) (fun i => lan F Y.dv i / 64 - lan F Y.dl i) j = dcor F.n (lan F X.gr) (lan F Y.dv) j / 64 - dcor F.n (lan F X.gr) (lan F Y.dl) j := by
      simp only [dcor, mul_sub, sum_sub_distrib, ← mul_div_assoc, ← sum_div]; ring
    simp only [lin, Der.strS, Der.str]
    rw [e]; simp only [dc]; ring
  have ew : ∀ j, dcor F.n (X.strS F).w (Y.strS F).wt j = cc F.n (ln F X.w) (ln F Y.wt) j / (2 ^ 8 * c) := fun j => by
    rw [dcor_cc (x := ln F X.w) (y := ln F Y.wt) (T := 16 * F.T) (fun i => by simp only [Der.strS]; rw [lan, div_div, mul_comm (F.T : ℝ)]; rfl)
      (fun i => by simp only [Der.strS]; rw [lan, div_div, mul_comm (F.T : ℝ)]; rfl), hc]
    congr 1; ring
  obtain ⟨p0, p1⟩ := hp
  obtain ⟨q0, q1⟩ := hp'
  obtain ⟨g0, g1⟩ := hg
  have a := sub_nonneg.2 p1; have b := sub_nonneg.2 q1; have d := sub_nonneg.2 g1
  unfold two
  have hA : 0 ≤ ang (Tile.main F.n (X.strS F) (Y.strS F) p p') k g + ang (Tile.main F.n (X.strS F) (Y.strS F) p p') (-k - 1) (1 - g) := by
    simp only [ang, em, sub_sub_cancel]; positivity
  have hB : 0 ≤ (dcor F.n (X.strS F).w (Y.strS F).wt k + dcor F.n (X.strS F).w (Y.strS F).wt (-k - 1)) +
      (ang (lin F.n (X.strS F) (Y.strS F)) k g + ang (lin F.n (X.strS F) (Y.strS F)) (-k - 1) (1 - g)) := by
    simp only [ang, el, ew, sub_sub_cancel]; positivity
  have e0 : (2 : ℝ) ^ 8 * F.n * (F.T : ℝ) ^ 2 = 256 * c := by rw [hc]; ring
  have e1 : -k - 1 = -(k + 1) := by ring
  have e2 : -(k + 1) + 1 = -k := by ring
  rcases hK with ⟨s, h0, h1⟩ | ⟨s, h0, h1⟩ <;> dsimp only at s h0 h1
  · rw [abs_of_nonpos h0]
    refine (add_le_add (show _ ≤ κ.up * u * _ by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right h1 hA) (mul_le_mul_of_nonneg_right h1 hB)).trans_eq ?_
    rw [e0]
    simp only [ang, em, el, ew, sub_sub_cancel, wz, PT.z, PT.P, PT.N, PT.L, PT.C, s, cA, cB, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast [c2_cast]
    field_simp
    simp
    ring
  · have hK0 : 0 ≤ K := (mul_nonneg (Nat.cast_nonneg _) hu).trans h0
    rw [abs_of_nonneg hK0]
    refine (add_le_add (neg_le_neg (mul_le_mul_of_nonneg_right h0 hA)) (mul_le_mul_of_nonneg_right h1 hB)).trans_eq ?_
    rw [e0]
    simp only [ang, em, el, ew, sub_sub_cancel, wz, PT.z, PT.P, PT.N, PT.L, PT.C, s, cA, cB, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast [c2_cast]
    field_simp
    simp
    ring

/-- the sum over a list -/
theorem wz_sum (S : List PT) (p p' g : ℝ) (k₀ k : ℤ) :
    (S.map fun x => wz p p' g (x.z F k₀ k) (x.z F k₀ (k + 1))).sum = wz p p' g
      (fun q => 256 * ((S.map fun x => x.P F (cA q) (cB q) k).sum : ℕ) - 256 * ((S.map fun x => x.N F (cA q) (cB q) k).sum : ℕ) + 4 * ((S.map fun x => x.L F k).sum : ℕ) + ((S.map fun x => x.C F k₀).sum : ℕ))
      (fun q => 256 * ((S.map fun x => x.P F (cA q) (cB q) (k + 1)).sum : ℕ) - 256 * ((S.map fun x => x.N F (cA q) (cB q) (k + 1)).sum : ℕ) + 4 * ((S.map fun x => x.L F (k + 1)).sum : ℕ) +
        ((S.map fun x => x.C F k₀).sum : ℕ)) := by
  induction S with
  | nil => simp [wz]
  | cons x S ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; push_cast; simp only [wz, PT.z]; ring
end SigmaFifteen.Num
