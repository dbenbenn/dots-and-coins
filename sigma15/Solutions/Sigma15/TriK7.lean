import Solutions.Sigma15.TriK5
/-! # Triangles, tables: the computed tables are bounds -/
set_option autoImplicit false
namespace SigmaFifteen.Tri.K
open Finset SigmaFourteen Real

/-- **What the check of the data says** -/
structure Inp.Good (I : Inp) : Prop where
  size : 3 ≤ I.X.size
  zero : I.X[0]! = 0
  incX : Inc I.X
  le : I.X[I.X.size - 1]! ≤ 17179869184
  top : 15032385536 ≤ I.X[I.X.size - 1]!
  incN : Inc I.c.N
  first : I.c.N[0]! = I.X[1]!
  incY : Inc I.Y
  oT : I.oT ≤ 67108864
  cN : Cells I.X I.c.N I.lN
  cT : Cells I.X I.Y I.lT
  flat : ∀ g < 4096, I.V[g]! = I.V[4096]!
  thr : 0 < I.thr
theorem Inp.chk_ok {I : Inp} (h : I.chk = true) : I.Good := by
  unfold Inp.chk at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j⟩, k⟩, l⟩, m⟩ := h
  exact ⟨a, b, ⟨by omega, incr_ok c⟩, d, e, ⟨(cells_ok j).1, incr_ok f⟩, g, ⟨(cells_ok k).1, incr_ok h⟩, i, (cells_ok j).2, (cells_ok k).2, l, m⟩
theorem Inc.le_last {Y : Array ℕ} (h : Inc Y) {i : ℕ} : ∀ {j : ℕ}, i ≤ j → j < Y.size → Y[i]! ≤ Y[j]!
  | 0, a, _ => by rw [Nat.le_zero.1 a]
  | j + 1, a, b => by
    rcases Nat.lt_or_eq_of_le a with e | e
    · exact (h.le_last (Nat.le_of_lt_succ e) (by omega)).trans (h.2 j b).le
    · rw [e]
theorem C_cast (c : Cer) : c.cert.C = (dot c.kap c.kap c.R 0 : ℝ) / 2 ^ 32 := by
  unfold PartB.Cert.C Cer.cert; rw [dot_eq, zero_add]; push_cast; rw [sum_div]
  exact sum_congr rfl fun r _ => by ring

/-- **The computed tables bound the functions of the triangle condition.** -/
theorem mkDat_ok {I : Inp} (h : I.chk = true) {tv : ℕ → ℕ → ℕ → ℕ} {raise : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {T : ℝ → ℝ → ℝ → ℝ} (hT : TOK I.X I.Y I.oT tv raise T) :
    (mkDat I tv raise).OK 15 I.c.cert (I.c0 / 2 ^ 32) (Sv I.X I.V) T := by
  have G := I.chk_ok h
  have x1 : (mkDat I tv raise).x 1 = nd I.X 1 := rfl
  have hF : ∀ i j t : ℕ, i < I.X.size → j < I.X.size → t ≤ 1024 → Gt I.c (67108864 - I.oT) I.Y tv t (xc I.X i) (xc I.X j) ≤ (mkDat I tv raise).f i j t :=
    fun i j t hi hj ht => F_ge I.c _ tv G.incN G.incY G.cN G.cT hi hj ht
  refine
    { size := G.size
      zero := G.zero
      mono := G.incX.2
      small := fun i hi => (G.incX.le_last (show i ≤ I.X.size - 1 from Nat.le_sub_one_of_lt hi) (by have := G.size; omega)).trans (G.le.trans (by norm_num))
      top := ?_
      cosU := fun t ht => (mkC_ok ht).1
      cosL := fun t ht => (mkC_ok ht).2.1
      cosT := fun t ht => (mkC_ok ht).2.2
      blocks := fun i j t hi hj ht => G_ge _ hi hj ht
      corner := fun A B hA hB hAB s hs s' hs' t0 t t1 h01 h12 h2 g hg hp hpq =>
        corner_F I.c G.oT G.zero G.size G.incX G.incN G.first G.incY G.cN G.cT hT hF hA hB hAB hs hs' h01 h12 h2 hg hp hpq
      side := fun A hA s hs _ => ?_
      clampP := fun m r p _ => cert_clamp I.c G.incN G.first m r p
      clampS := fun p _ => Sv_clamp G.zero G.incX G.flat p
      clampT := hT.clamp
      sum := ?_ }
  · have a : (15032385536 : ℝ) ≤ I.X[I.X.size - 1]! := by exact_mod_cast G.top
    change _ ≤ (I.X[I.X.size - 1]! : ℝ) / 2 ^ 28
    rw [le_div_iff₀ (by positivity)]; push_cast; linarith
  · have := side_M I.c (V := I.V) G.zero G.size G.incX G.incN G.first G.cN hA hs
    unfold sideF
    rw [show (((15 : ℕ) : ℝ) - 2) = 13 by norm_num]
    exact this
  · have t := G.thr
    change ((I.thr.toNat : ℕ) : ℝ) < _
    have e : ((I.thr.toNat : ℕ) : ℝ) = I.thr := by exact_mod_cast Int.toNat_of_nonneg t.le
    rw [e, C_cast]; unfold Inp.thr
    have k := Int.lt_ediv_add_one_mul_self (3 * 256 * (I.c0 + dot I.c.kap I.c.kap I.c.R 0)) (show (0 : ℤ) < 182 by norm_num)
    generalize 3 * 256 * (I.c0 + dot I.c.kap I.c.kap I.c.R 0) / 182 = z at *
    have k : (3 * 256 * (I.c0 + dot I.c.kap I.c.kap I.c.R 0) : ℝ) < (z + 1) * 182 := by exact_mod_cast k
    push_cast; norm_num at k ⊢; linarith
end SigmaFifteen.Tri.K
