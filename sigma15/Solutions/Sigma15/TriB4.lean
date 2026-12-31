import Solutions.Sigma15.TriB3
/-! # Triangles: whole cells, the tree, the run -/
set_option autoImplicit false
namespace SigmaFifteen.Tri
open Real SigmaFourteen

section
variable {D : Dat} {n : ℕ} {c : PartB.Cert} {C0 : ℝ} {S : ℝ → ℝ} {T : ℝ → ℝ → ℝ → ℝ} (H : D.OK n c C0 S T)
include H

/-! ## A whole cell -/
omit H in
theorem good0 {i m : ℕ} (h : i + 1 < m) : (⟨i, 0, 0⟩ : Iv).good m := ⟨h, by norm_num, by norm_num⟩
omit H in
theorem pl0 (i : ℕ) (s : ℝ) : (⟨i, 0, 0⟩ : Iv).pl s = s := by unfold Iv.pl; simp
omit H in
theorem pt0 (D : Dat) (i : ℕ) : D.pt ⟨i, 0, 0⟩ 0 = D.X[i]! <<< 12 ∧ D.pt ⟨i, 0, 0⟩ 1 = D.X[i + 1]! <<< 12 := by
  unfold Dat.pt Iv.a; simp [Nat.shiftLeft_eq]
theorem qcor {i j k : ℕ} (hi : i + 1 < D.m) (hj : j + 1 < D.m) (hk : k + 1 < D.m) (hji : j ≤ i) {s s' s'' θ : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1) (hs'' : s'' ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc 0 π)
    (hq : 0 < D.at j s') (hqp : D.at j s' ≤ D.at i s) (hw : Law (D.at i s) (D.at j s') (D.at k s'') θ) :
    ∃ t0 t1, D.rng (D.X[i]! <<< 12) (D.X[i + 1]! <<< 12) (D.X[j]! <<< 12) (D.X[j + 1]! <<< 12) (D.X[k]! <<< 12) (D.X[k + 1]! <<< 12) = (t0, t1) ∧
      2 ^ 16 * cornerF c T (D.at i s) (D.at j s') θ + 2 ^ 26 ≤
        a2 (fun e e' => ((rmax D.F[pid (i + e) (j + e')]! D.G[pid (i + e) (j + e')]! t0 t1 : ℕ) : ℝ)) s s' + D.Z i 0 0 j 0 0 t0 t1 := by
  have hI := good0 hi; have hJ := good0 hj; have hK := good0 hk
  have hp := hq.trans_le hqp
  have eI := D.pt_s hI s; have eJ := D.pt_s hJ s'; have eK := H.pt_mem hK hs''
  rw [pl0] at eI eJ eK
  obtain ⟨t0, t1, e, b, t, ht0, ht1, g, hg, hθ'⟩ := rng_ok (θ := θ) H.cos (p0 := D.pt ⟨i, 0, 0⟩ 0) (p1 := D.pt ⟨i, 0, 0⟩ 1) (q0 := D.pt ⟨j, 0, 0⟩ 0) (q1 := D.pt ⟨j, 0, 0⟩ 1) hs hs'
    (w := 2 ^ 40 * D.at k s'') (by rw [eI]; positivity) (by rw [eJ]; positivity) hθ
    (by rw [eI, eJ]; unfold Law at hw ⊢; rw [mul_pow, hw]; ring) (H.pt_mono hI) (H.pt_mono hJ) eK.1 eK.2
  rw [(pt0 D i).1, (pt0 D i).2, (pt0 D j).1, (pt0 D j).2, (pt0 D k).1, (pt0 D k).2] at e
  refine ⟨t0, t1, e, ?_⟩
  have h := H.corner ⟨i, 0, 0⟩ ⟨j, 0, 0⟩ hI hJ hji s hs s' hs' t0 t t1 ht0 ht1 b g hg (by rwa [pl0]) (by rwa [pl0, pl0])
  rw [pl0, pl0, show ((t : ℝ) + g) * π / 1024 = θ by rw [hθ']; unfold st; ring] at h
  refine h.trans (add_le_add ?_ le_rfl)
  have B : ∀ r : ℕ, t0 ≤ r → r ≤ t1 → D.bil i j r s s' ≤ a2 (fun e e' => ((rmax D.F[pid (i + e) (j + e')]! D.G[pid (i + e) (j + e')]! t0 t1 : ℕ) : ℝ)) s s' := fun r h0 h1 => by
    have := a2_mono hs hs' (f := fun e e' => D.f (i + e) (j + e') r) (g := fun e e' => ((rmax D.F[pid (i + e) (j + e')]! D.G[pid (i + e) (j + e')]! t0 t1 : ℕ) : ℝ))
      fun e he e' he' => by
        unfold Dat.f
        exact_mod_cast rmax_le (fun t ht => H.blocks (i + e) (j + e') t (by omega) (by omega) ht) b h0 h1
    refine le_trans (le_of_eq ?_) this
    simp only [a2, a1, Dat.bil, add_zero]; ring
  have b1 := mul_le_mul_of_nonneg_left (B t ht0 (by omega)) (by linarith [hg.2] : (0 : ℝ) ≤ 1 - g)
  have b2 := mul_le_mul_of_nonneg_left (B (t + 1) (by omega) (by omega)) hg.1
  dsimp only at b1 b2 ⊢
  linarith

theorem quick_ok {i j k : ℕ} (hi : i + 1 < D.m) (hj : j + 1 < D.m) (hk : k + 1 < D.m) (hji : j ≤ i) (hkj : k ≤ j) {s t u x y z : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hx : x = D.at i s) (hy : y = D.at j t) (hz : z = D.at k u) (h0 : 0 < z) (h1 : z ≤ y) (h2 : y ≤ x) (h3 : x ≤ y + z)
    (h : D.quick i j k = true) : Phi n c C0 S T x y z < 0 := by
  have hy0 := h0.trans_le h1
  have hx0 := hy0.trans_le h2
  obtain ⟨A1, A2, A3⟩ := angle hx0 hy0 h0.le h3 (by linarith) (by linarith)
  obtain ⟨B1, B2, B3⟩ := angle hx0 h0 hy0.le (by linarith) (by linarith) (by linarith)
  obtain ⟨C1, C2, C3⟩ := angle hy0 h0 hx0.le (by linarith) (by linarith) (by linarith)
  obtain ⟨a0, a1', ae, a⟩ := qcor H hi hj hk hji hs ht hu A1 (by rwa [← hy]) (by rwa [← hy, ← hx]) (by rwa [← hx, ← hy, ← hz])
  obtain ⟨b0, b1', be, b⟩ := qcor H hi hk hj (hkj.trans hji) hs hu ht B1 (by rwa [← hz]) (by rw [← hz, ← hx]; linarith) (by rwa [← hx, ← hy, ← hz])
  obtain ⟨d0, d1', de, d⟩ := qcor H hj hk hi hkj ht hu hs C1 (by rwa [← hz]) (by rwa [← hz, ← hy]) (by rwa [← hx, ← hy, ← hz])
  have e1 := H.side _ (good0 hi) s hs (by rw [pl0, ← hx]; exact hx0)
  have e2 := H.side _ (good0 hj) t ht (by rw [pl0, ← hy]; exact hy0)
  have e3 := H.side _ (good0 hk) u hu (by rw [pl0, ← hz]; exact h0)
  rw [pl0] at e1 e2 e3
  rw [← hx, ← hy] at a; rw [← hx, ← hz] at b; rw [← hy, ← hz] at d; rw [← hx] at e1; rw [← hy] at e2; rw [← hz] at e3
  unfold Dat.quick at h
  dsimp only at h
  rw [ae, be, de] at h
  dsimp only at h
  rw [Nat.ble_eq, Nat.shiftLeft_eq] at h
  refine sum_neg H A2 B2 C2 ?_
  have h' := (Nat.cast_le (α := ℝ)).2 h
  rw [Nat.cast_mul, Nat.cast_add] at h'
  refine le_trans ?_ h'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add le_rfl (av_mx8 hs ht hu _)) (by positivity))
  simp only [av, a3, a2, a1, pow_zero, mul_one, add_zero, mul_zero, zero_add, Nat.reduceMul, Nat.reduceAdd] at a b d e1 e2 e3 ⊢
  push_cast at a b d e1 e2 e3 ⊢
  linarith
end
end SigmaFifteen.Tri
