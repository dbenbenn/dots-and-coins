import Solutions.Sigma15R.Avg
import Solutions.Sigma14R.RZ
/-! # One turned and shifted copy, from the triangle inequality for all distances

`S` and `T` of `Phi` are here the averages themselves (`Sf`, `Tf`), full for distances up to `R0` and with the bands `l < L0` beyond. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen
open SigmaFourteen Finset

/-- one-partner average in the unit `κ`, with its sign turned -/
def Sf (R0 : ℝ) (L L0 : ℕ) (b : ℕ → ℝ) (q : ℕ → Quad) (κ r : ℝ) : ℝ := -(κ * Sterm (Lof R0 L L0 r) b q r)
/-- two-partner average in the unit `κ`, with its sign turned -/
def Tf (R0 : ℝ) (L L0 : ℕ) (b : ℕ → ℝ) (q : ℕ → Quad) (κ r s θ : ℝ) : ℝ := -(κ * Vterm (Lof R0 L L0 (max r s)) b q r s θ)

/-- **What the numbers have to supply**, for triangles of all sizes. -/
structure FactsR (n L L0 : ℕ) (R0 : ℝ) (b : ℕ → ℝ) (q : ℕ → Quad) (c : PartB.Cert) (κ C0 : ℝ) : Prop where
  unit : 0 < κ
  start : 1 ≤ b 0
  mono : Monotone b
  bands : L0 ≤ L
  valid : ∀ l < L, (q l).Valid n
  low : ∀ l < L, L0 ≤ l → (q l).Low n
  modes : 0 < c.NM
  const : κ * (2 * (n - 1) / n - Cterm L b q) ≤ C0
  tri : ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → x ≤ y + z → Phi n c C0 (Sf R0 L L0 b q κ) (Tf R0 L L0 b q κ) x y z < 0

theorem copy_PQ {n L L0 : ℕ} (hn : 3 ≤ n) {R0 : ℝ} {b : ℕ → ℝ} {q : ℕ → Quad} {c : PartB.Cert} {κ C0 : ℝ}
    (F : FactsR n L L0 R0 b q c κ C0) (p : Fin n → PQ) (hinj : Function.Injective p) :
    ∃ (α : ℝ) (u : PQ), ∀ k, ∃ i j : ℤ, nsq (rot α (p k) - u - latPt i j) < 1 := by
  by_contra hno
  have Tcomm : ∀ r s w, Tf R0 L L0 b q κ r s w = Tf R0 L L0 b q κ s r w := by
    intro r s w; unfold Tf; rw [max_comm, Vterm_swap]
  set S := Sf R0 L L0 b q κ with hS
  set T := Tf R0 L L0 b q κ with hT
  set Ph : ℝ → ℝ → ℝ → ℝ := Phi n c C0 S T with hPh
  have sw12 : ∀ x y z, Ph x y z = Ph y x z := by
    intro x y z; simp only [hPh, Phi]
    rw [c.P_comm x y, PartB.cosl_comm x y, Tcomm x y]; ring
  have sw23 : ∀ x y z, Ph x y z = Ph x z y := by
    intro x y z; simp only [hPh, Phi]
    rw [c.P_comm y z, PartB.cosl_comm y z, Tcomm y z]; ring
  have hsort : ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → x ≤ y + z → Ph x y z < 0 := F.tri
  have hall : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x ≤ y + z → y ≤ x + z → z ≤ x + y → Ph x y z < 0 := by
    intro x y z hx hy hz t1 t2 t3
    rcases le_total x y with a | a <;> rcases le_total y z with d | d <;> rcases le_total x z with e | e
    · rw [sw12, sw23, sw12]; exact hsort z y x hx a d (by linarith)
    · rw [sw12, sw23, sw12]; exact hsort z y x hx a d (by linarith)
    · rw [sw12, sw23]; exact hsort y z x hx e d (by linarith)
    · rw [sw12]; exact hsort y x z hz e a (by linarith)
    · rw [sw23, sw12]; exact hsort z x y hy a e (by linarith)
    · rw [sw23]; exact hsort x z y hy d e (by linarith)
    · exact hsort x y z hz d a (by linarith)
    · exact hsort x y z hz d a (by linarith)
  set D : Fin n → Fin n → ℝ := fun k j => √(nsq (p j - p k)) with hD
  have Dcomm : ∀ k j, D k j = D j k := fun k j => by simp only [hD]; rw [PartA3.nsq_neg_sub]
  have Dpos : ∀ k j, j ≠ k → 0 < D k j := fun k j hjk =>
    Real.sqrt_pos.2 (PartA3.nsq_pos (sub_ne_zero.2 fun q => hjk (hinj q)))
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
      T (D k j) (D k l) (Real.arccos (PartB.cosl (D k j) (D k l) (D j l))) / 2)
    (fun j k => by simp only [Dcomm j k]) (by
      intro a e d hea hda hde
      have := hall (D a e) (D a d) (D e d) (Dpos _ _ hea) (Dpos _ _ hda) (Dpos _ _ hde)
        (by have := Dtri d a e; rw [Dcomm d a, Dcomm d e] at this; exact this)
        (by have := Dtri e a d; rw [Dcomm e a] at this; exact this)
        (Dtri a e d)
      simp only [hPh, Phi] at this
      refine lt_of_le_of_lt (le_of_eq ?_) this
      rw [Dcomm d a, Dcomm d e, Dcomm e a, c.P_comm (D e d) (D a e), PartB.cosl_comm (D e d) (D a e),
        Tcomm (D e d) (D a e)]
      ring)
  have hav := averaged_far (by omega) p R0 L L0 F.bands b q F.start F.mono F.valid F.low φ (fun k j => exists_polar _) hno
  have hκ := F.unit
  have hcent := fun k : Fin n => center_compare k (κ := κ) (C0 := C0) (C := c.C) (Ct := Cterm L b q) (M := 2 * ((n : ℝ) - 1) / n)
    (St := fun j => Sterm (Lof R0 L L0 (D k j)) b q (D k j)) (Sf := fun j => S (D k j)) (dg := fun j => c.dg (D k j))
    (Vt := fun j l => Vterm (Lof R0 L L0 (max (D k j) (D k l))) b q (D k j) (D k l) (φ k l - φ k j))
    (Tt := fun j l => T (D k j) (D k l) (Real.arccos (PartB.cosl (D k j) (D k l) (D j l))))
    (P := fun j l => c.P (D k j) (D k l) (PartB.cosl (D k j) (D k l) (D j l)))
    (fun j hj => le_rfl)
    (fun j l hj hl => by
      show -(κ * Vterm _ b q (D k j) (D k l) (φ k l - φ k j)) ≤ T (D k j) (D k l) _
      rw [Vterm_arccos, hcos k j l hj hl]
      exact le_rfl)
    (by
      have hc := c.center_nonneg F.modes (univ.erase k) (fun j => D k j) (fun j => φ k j)
      refine hc.trans_eq ?_
      congr 1
      refine sum_congr rfl fun j hj => sum_congr rfl fun l hl => ?_
      rw [← hcos k j l (ne_of_mem_erase hj) (ne_of_mem_erase (mem_of_mem_erase hl)), ← Real.cos_neg, neg_sub])
    F.const
  have hsum := sum_le_sum fun k (_ : k ∈ univ) => hcent k
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have h1 : (n : ℝ) * (κ * (2 * (n - 1) / n)) = κ * (2 * (n - 1)) := by
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h2 := mul_le_mul_of_nonneg_left hav hκ.le
  rw [mul_sum] at h2
  linarith

open BundoNakai Metric PartA4 SigmaFourteen.Rotlat in
/-- **every set of at most `n` points lies in a turned and shifted copy of the densest lattice packing** -/
theorem copy_of_facts {n L L0 : ℕ} (hn : 3 ≤ n) {R0 : ℝ} {b : ℕ → ℝ} {q : ℕ → Quad} {c : PartB.Cert} {κ C0 : ℝ}
    (F : FactsR n L L0 R0 b q c κ C0) (X : Finset Plane) (hX : X.card ≤ n) :
    ∃ f : Plane ≃ᵢ Plane, (X : Set Plane) ⊆ f '' densestPacking := by
  classical
  have : Infinite Plane := Infinite.of_injective (fun r : ℝ => ofPQ (r, 0)) fun a b h => by
    have := congrArg toPQ h; simp only [toPQ_ofPQ] at this; exact (Prod.ext_iff.1 this).1
  obtain ⟨Y, hXY, hY⟩ := Infinite.exists_superset_card_eq X n hX
  let e : Y ≃ Fin n := Y.equivFinOfCardEq hY
  obtain ⟨α, u, h⟩ := copy_PQ hn F (fun k => toPQ (e.symm k)) (fun a b hab => e.symm.injective (Subtype.ext (toPQ_injective hab)))
  refine ⟨(mot α u).symm, fun x hx => ⟨mot α u x, ?_, (mot α u).symm_apply_apply x⟩⟩
  obtain ⟨i, j, hij⟩ := h (e ⟨x, hXY hx⟩)
  rw [Equiv.symm_apply_apply] at hij
  refine Set.mem_iUnion₂.2 ⟨pt (2 * i + j) (√3 * j), ⟨i, j, rfl⟩, ?_⟩
  have t : toPQ (pt (2 * i + j) (√3 * j)) = latPt i j := by
    have := sqrt3_ne
    ext <;> simp [toPQ, pt, latPt]
  have n := nsq_toPQ (mot α u x) (pt (2 * i + j) (√3 * j))
  have m : toPQ (mot α u x) = rot α (toPQ x) - u := toPQ_ofPQ _
  rw [t, m] at n
  rw [mem_ball]
  rw [n] at hij
  exact (sq_lt_one_iff₀ dist_nonneg).1 hij

end SigmaFifteen
#print axioms SigmaFifteen.copy_of_facts
