import Solutions.Sigma15.Avg
import Solutions.Sigma15.Diam
/-! Part A, assembly: the facts imply that every set of `n` points is covered. -/
set_option autoImplicit false
namespace SigmaFifteen
open SigmaFourteen Finset

/-- every vector has a polar angle -/
theorem exists_polar (v : PQ) : v = circ √(nsq v) (PartB.toC v).arg := by
  have h3 : √3 ≠ (0 : ℝ) := by positivity
  have hn := PartB.norm_toC v
  ext
  · simp only [circ]; rw [← hn, Complex.norm_mul_cos_arg]; rfl
  · simp only [circ]; rw [← hn, Complex.norm_mul_sin_arg]; simp only [PartB.toC]; field_simp

/-- the comparison at one center -/
theorem center_compare {n : ℕ} (k : Fin n) {κ C0 C Ct M : ℝ} {St Sf dg : Fin n → ℝ} {Vt Tt P : Fin n → Fin n → ℝ}
    (h1 : ∀ j, j ≠ k → -(κ * St j) ≤ Sf j) (h2 : ∀ j l, j ≠ k → l ≠ k → -(κ * Vt j l) ≤ Tt j l)
    (hQ : 0 ≤ C + ∑ j ∈ univ.erase k, dg j + ∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j, P j l)
    (h4 : κ * (M - Ct) ≤ C0) :
    κ * M - κ * (Ct + ∑ j ∈ univ.erase k, St j + (∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j, Vt j l) / 2) ≤
      (C0 + C) + ∑ j ∈ univ.erase k, (Sf j + dg j) + ∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j, (P j l + Tt j l / 2) := by
  have e2 : -(κ * ∑ j ∈ univ.erase k, St j) ≤ ∑ j ∈ univ.erase k, Sf j := by
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_le_sum fun j hj => h1 j (ne_of_mem_erase hj)
  have e3 : -(κ * ∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j, Vt j l) ≤
      ∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j, Tt j l := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun j hj => ?_
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_le_sum fun l hl => h2 j l (ne_of_mem_erase hj) (ne_of_mem_erase (mem_of_mem_erase hl))
  simp only [sum_add_distrib, ← sum_div]
  linarith

theorem small_cover {n L : ℕ} (hn : 3 ≤ n) {b : ℕ → ℝ} {q : ℕ → Quad} {c : PartB.Cert} {κ C0 : ℝ} {S : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ → ℝ} (F : Facts n L b q c κ C0 S T) (p : Fin n → PQ) (hinj : Function.Injective p)
    (hd : ∀ j k, nsq (p j - p k) ≤ (4 * ((n : ℝ) - 1)) ^ 2) :
    ∃ (α : ℝ) (u : PQ), ∀ k, ∃ i j : ℤ, nsq (rot α (p k) - u - latPt i j) < 1 := by
  by_contra hno
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hB0 : 0 ≤ 4 * ((n : ℝ) - 1) := by linarith
  -- the pair bound without an order of the distances
  set T' : ℝ → ℝ → ℝ → ℝ := fun r s w => if s ≤ r then T r s w else T s r w with hT'
  have T'comm : ∀ r s w, T' r s w = T' s r w := by
    intro r s w; simp only [hT']
    rcases lt_trichotomy r s with h | h | h
    · rw [if_neg (not_le.2 h), if_pos h.le]
    · subst h; rfl
    · rw [if_pos h.le, if_neg (not_le.2 h)]
  set Ph : ℝ → ℝ → ℝ → ℝ := Phi n c C0 S T' with hPh
  have sw12 : ∀ x y z, Ph x y z = Ph y x z := by
    intro x y z; simp only [hPh, Phi]
    rw [c.P_comm x y, PartB.cosl_comm x y, T'comm x y]; ring
  have sw23 : ∀ x y z, Ph x y z = Ph x z y := by
    intro x y z; simp only [hPh, Phi]
    rw [c.P_comm y z, PartB.cosl_comm y z, T'comm y z]; ring
  have hsort : ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → x ≤ 4 * (n - 1) → x ≤ y + z → Ph x y z < 0 := by
    intro x y z hz h1 h2 h3 h4
    have := F.tri x y z hz h1 h2 h3 h4
    simp only [hPh, Phi, hT', if_pos h1, if_pos h2, if_pos (h1.trans h2)] at this ⊢
    exact this
  have hall : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x ≤ 4 * (n - 1) → y ≤ 4 * (n - 1) → z ≤ 4 * (n - 1) →
      x ≤ y + z → y ≤ x + z → z ≤ x + y → Ph x y z < 0 := by
    intro x y z hx hy hz x5 y5 z5 t1 t2 t3
    rcases le_total x y with a | a <;> rcases le_total y z with d | d <;> rcases le_total x z with e | e
    · rw [sw12, sw23, sw12]; exact hsort z y x hx a d z5 (by linarith)
    · rw [sw12, sw23, sw12]; exact hsort z y x hx a d z5 (by linarith)
    · rw [sw12, sw23]; exact hsort y z x hx e d y5 (by linarith)
    · rw [sw12]; exact hsort y x z hz e a y5 (by linarith)
    · rw [sw23, sw12]; exact hsort z x y hy a e z5 (by linarith)
    · rw [sw23]; exact hsort x z y hy d e x5 (by linarith)
    · exact hsort x y z hz d a x5 (by linarith)
    · exact hsort x y z hz d a x5 (by linarith)
  set D : Fin n → Fin n → ℝ := fun k j => √(nsq (p j - p k)) with hD
  have Dcomm : ∀ k j, D k j = D j k := fun k j => by simp only [hD]; rw [PartA3.nsq_neg_sub]
  have Dpos : ∀ k j, j ≠ k → 0 < D k j := fun k j hjk =>
    Real.sqrt_pos.2 (PartA3.nsq_pos (sub_ne_zero.2 fun q => hjk (hinj q)))
  have Dle : ∀ k j, D k j ≤ 4 * (n - 1) := fun k j => Real.sqrt_le_iff.2 ⟨hB0, hd j k⟩
  have Dtri : ∀ k j l, D j l ≤ D k j + D k l := fun k j l => by
    have := PartB.tri_ineq (p l - p k) (p j - p k)
    simp only [sub_sub_sub_cancel_right] at this
    simp only [hD]; linarith
  set φ : Fin n → Fin n → ℝ := fun k j => (PartB.toC (p j - p k)).arg with hφ
  have hcos : ∀ k j l, j ≠ k → l ≠ k → Real.cos (φ k l - φ k j) = PartB.cosl (D k j) (D k l) (D j l) := by
    intro k j l hj hl
    rw [← Real.cos_neg, neg_sub, hφ]
    simp only
    rw [PartB.cos_arg_sub _ _ (sub_ne_zero.2 fun q => hj (hinj q)) (sub_ne_zero.2 fun q => hl (hinj q))]
    simp only [sub_sub_sub_cancel_right]
    rw [show √(nsq (p j - p l)) = D j l from Dcomm l j]
  have key := centres_neg (ι := Fin n) n (by simp) hn (C0 + c.C) (fun k j => S (D k j) + c.dg (D k j))
    (fun k j l => c.P (D k j) (D k l) (PartB.cosl (D k j) (D k l) (D j l)) +
      T' (D k j) (D k l) (Real.arccos (PartB.cosl (D k j) (D k l) (D j l))) / 2)
    (fun j k => by simp only [Dcomm j k]) (by
      intro a e d hea hda hde
      have := hall (D a e) (D a d) (D e d) (Dpos _ _ hea) (Dpos _ _ hda) (Dpos _ _ hde) (Dle _ _) (Dle _ _) (Dle _ _)
        (by have := Dtri d a e; rw [Dcomm d a, Dcomm d e] at this; exact this)
        (by have := Dtri e a d; rw [Dcomm e a] at this; exact this)
        (Dtri a e d)
      simp only [hPh, Phi] at this
      refine lt_of_le_of_lt (le_of_eq ?_) this
      rw [Dcomm d a, Dcomm d e, Dcomm e a, c.P_comm (D e d) (D a e), PartB.cosl_comm (D e d) (D a e),
        T'comm (D e d) (D a e)]
      ring)
  have hav : ∑ k, (Cterm L b q + ∑ j ∈ univ.erase k, Sterm L b q (D k j) +
      (∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j, Vterm L b q (D k j) (D k l) (φ k l - φ k j)) / 2) ≤ 2 * ((n : ℝ) - 1) :=
    averaged (by omega) p L b q F.start F.mono F.valid φ (fun k j => exists_polar _) hno
  have hκ := F.unit
  -- compare center by center
  have hcent := fun k : Fin n => center_compare k (κ := κ) (C0 := C0) (C := c.C) (Ct := Cterm L b q) (M := 2 * ((n : ℝ) - 1) / n)
    (St := fun j => Sterm L b q (D k j)) (Sf := fun j => S (D k j)) (dg := fun j => c.dg (D k j))
    (Vt := fun j l => Vterm L b q (D k j) (D k l) (φ k l - φ k j))
    (Tt := fun j l => T' (D k j) (D k l) (Real.arccos (PartB.cosl (D k j) (D k l) (D j l))))
    (P := fun j l => c.P (D k j) (D k l) (PartB.cosl (D k j) (D k l) (D j l)))
    (fun j hj => F.one (D k j) (Dpos k j hj) (Dle k j))
    (fun j l hj hl => by
      show -(κ * Vterm L b q (D k j) (D k l) (φ k l - φ k j)) ≤ T' (D k j) (D k l) _
      rw [Vterm_arccos, hcos k j l hj hl]
      by_cases h : D k l ≤ D k j
      · rw [show T' (D k j) (D k l) = T (D k j) (D k l) from funext fun w => if_pos h]
        exact F.pair (D k j) (D k l) _ (Dpos k l hl) h (Dle k j) (Real.arccos_nonneg _) (Real.arccos_le_pi _)
      · rw [Vterm_swap, show T' (D k j) (D k l) = T (D k l) (D k j) from funext fun w => if_neg h]
        exact F.pair (D k l) (D k j) _ (Dpos k j hj) (not_le.1 h).le (Dle k l) (Real.arccos_nonneg _) (Real.arccos_le_pi _))
    (by
      have hc := c.center_nonneg F.modes (univ.erase k) (fun j => D k j) (fun j => φ k j)
      refine hc.trans_eq ?_
      congr 1
      refine sum_congr rfl fun j hj => sum_congr rfl fun l hl => ?_
      rw [← hcos k j l (ne_of_mem_erase hj) (ne_of_mem_erase (mem_of_mem_erase hl)), ← Real.cos_neg, neg_sub])
    F.const
  have hsum := sum_le_sum fun k (_ : k ∈ univ) => hcent k
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have h1 : (n : ℝ) * (κ * (2 * (n - 1) / n)) = κ * (2 * (n - 1)) := by field_simp
  have h2 := mul_le_mul_of_nonneg_left hav hκ.le
  rw [mul_sum] at h2
  linarith

theorem points_of_facts {n L : ℕ} (hn : 3 ≤ n) {b : ℕ → ℝ} {q : ℕ → Quad} {c : PartB.Cert} {κ C0 : ℝ} {S : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ → ℝ} (F : Facts n L b q c κ C0 S T) :
    (∀ X : Finset BundoNakai.Plane, X.card = n → BundoNakai.CoverableByDisjointUnitDisks X) ∧
      (n : ℕ∞) ≤ BundoNakai.sigma :=
  points_of_small_diameter (by omega) fun p hinj hd => small_cover hn F p hinj hd

/-- **Fifteen points**, from the facts. -/
theorem fifteen_points_of_facts {L : ℕ} {b : ℕ → ℝ} {q : ℕ → Quad} {c : PartB.Cert} {κ C0 : ℝ} {S : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ → ℝ} (F : Facts 15 L b q c κ C0 S T) :
    (∀ X : Finset BundoNakai.Plane, X.card = 15 → BundoNakai.CoverableByDisjointUnitDisks X) ∧
      15 ≤ BundoNakai.sigma :=
  points_of_facts (by norm_num) F

end SigmaFifteen
