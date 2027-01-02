import Solutions.Sigma15R.TriH
import Solutions.Sigma15.StoF
/-! # One copy for fifteen points from the stored near data, the far bounds and the check of the far triangles -/
set_option autoImplicit false
namespace SigmaFifteen.FarR
open SigmaFourteen SigmaFifteen SigmaFifteen.Tri SigmaFifteen.One Real

theorem q15_low : ∀ l < 12, 3 ≤ l → (q15 l).Low 15 := by decide +kernel

/-- **the near facts and the triangles with a far side give the facts for all distances** -/
theorem factsR_of {c : PartB.Cert} {C0 : ℝ} {S : ℝ → ℝ} {T : ℝ → ℝ → ℝ → ℝ} (F : Facts 15 12 b15 q15 c (10000 * √3) C0 S T) {t : ℕ → ℝ}
    (far : ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → x ≤ y + z → 56 < x → Phi 15 (cut c t) C0 S15 T15 x y z < 0) :
    FactsR 15 12 3 56 b15 q15 (cut c t) κ C0 := by
  refine ⟨F.unit, F.start, F.mono, by norm_num, F.valid, q15_low, F.modes, F.const, fun x y z hz hzy hyx hxs => ?_⟩
  rcases lt_or_ge 56 x with h | h
  · exact far x y z hz hzy hyx hxs h
  have hy := hz.trans_le hzy
  have hx := hy.trans_le hyx
  have e : (4 * (((15 : ℕ) : ℝ) - 1)) = 56 := by norm_num
  have tri := F.tri x y z hz hzy hyx (by rw [e]; exact h) hxs
  have hS : ∀ r, 0 < r → r ≤ 56 → S15 r ≤ S r := fun r a b => by rw [S15_near b]; exact F.one r a (by rw [e]; exact b)
  have hT : ∀ r s w, 0 < s → s ≤ r → r ≤ 56 → T15 r s (arccos w) ≤ T r s (arccos w) := fun r s w a b d => by
    rw [T15_near d (b.trans d)]; exact F.pair r s _ a b (by rw [e]; exact d) (arccos_nonneg _) (arccos_le_pi _)
  have y56 := hyx.trans h; have z56 := hzy.trans y56
  refine lt_of_le_of_lt ?_ tri
  unfold Phi
  rw [cut_C, cut_dg h, cut_dg y56, cut_dg z56, cut_P h y56, cut_P h z56, cut_P y56 z56]
  have a := hS x hx h; have b := hS y hy y56; have d := hS z hz z56
  have a' := hT x y (PartB.cosl x y z) hy hyx h; have b' := hT x z (PartB.cosl x z y) hz (hzy.trans hyx) h; have d' := hT y z (PartB.cosl y z x) hz hzy y56
  unfold S15 at a b d; unfold T15 at a' b' d'
  push_cast; linarith

/-- every cell but the last one lies in one of the ranges -/
def coverF (l : List (ℕ × ℕ)) (m : ℕ) : Bool := (List.range m).all fun i => Nat.ble m (i + 1) || l.any fun r => Nat.ble r.1 i && Nat.blt i r.2
theorem coverF_ok {l : List (ℕ × ℕ)} {m : ℕ} (h : coverF l m = true) {f : ℕ → ℕ → Bool} (H : ∀ r ∈ l, f r.1 r.2 = true) :
    ∀ i, i + 1 < m → ∃ i0 i1, i0 ≤ i ∧ i < i1 ∧ f i0 i1 = true := by
  intro i h2
  have h := List.all_eq_true.1 h i (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, Nat.ble_eq, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  obtain h | ⟨r, hr, a, b⟩ := h
  · omega
  · exact ⟨r.1, r.2, a, b, H r hr⟩

open Sto Num Tri.K in
/-- **`FactsR` from stored data**: the hypotheses of `Sto.fifteen_of_store` for the rule `b15`, `q15`, the far bounds, and the check of the far triangles in ranges `l2` -/
theorem factsR_of_store {R : Raw} {I : Inp} {l : List Rn} (eY : I.Y = R.Y) (eo : I.oT = R.oT) {m : ℤ} (h : fineB R.tab I l m = true)
    (const : 10000 * √3 * (2 * (((15 : ℕ) : ℝ) - 1) / ((15 : ℕ) : ℝ) - Cterm 12 b15 q15) ≤ m / 1000)
    (one : ∀ r ∈ l, r.run.OK 12 b15 q15) (pair : ∀ c c', c' ≤ c → c + 1 < R.Y.size → Cell 12 b15 q15 R.tab c c')
    (strip : ∀ c, c + 1 < R.Y.size → Strip 12 b15 q15 R.tab c) (corner : Part 12 b15 q15 R.tab 0 0 0 0 true true)
    {k0 : ℕ} {l0 l1 : List (ℕ × ℕ)} (c0 : coverB l0 I.X.size = true) (c1 : coverB l1 I.X.size = true)
    (tri0 : ∀ r ∈ l0, (dat R.tab I).run k0 r.1 r.2 = true) (tri1 : ∀ r ∈ l1, (dat R.tab I).runT k0 r.1 r.2 = true)
    {C : FarC} (F : FarBounds C.t1 C.t2 C.t3 C.B C.E C.J) (f23 : far23 (dat R.tab I) I C = true)
    {l2 : List (ℕ × ℕ)} (c2 : coverF l2 I.X.size = true) (f1 : ∀ r ∈ l2, far1 (dat R.tab I) I C r.1 r.2 = true) :
    FactsR 15 12 3 56 b15 q15 (cut I.c.cert C.t) κ (I.c0 / 2 ^ 32) := by
  simp only [fineB, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hc, hn⟩, hV⟩, hj⟩, h0⟩, ht⟩, hT⟩, hm⟩ := h
  have G := I.chk_ok hc
  have hQ : R.tab.OK := R.tab_ok (eY ▸ G.incY)
  have cl : cells I.X R.tab.Y I.lT = true := by
    have := hc
    simp only [Inp.chk, Bool.and_eq_true] at this
    have := this.1.1.2
    rw [eY] at this; exact this
  have T := tok (lT := I.lT) hQ G.zero h0 G.incX cl
  change TOK I.X R.Y R.oT _ _ _ at T
  rw [← eY, ← eo] at T
  have facts := facts_of_runs (I := I) (l := l) T b15_start b15_mono q15_valid (const.trans (by
      have : (m : ℝ) * 4294967296 ≤ 1000 * I.c0 := by exact_mod_cast hm
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; norm_num; linarith))
    (fun r s θ a b c d e => pair_of_cells hQ pair strip corner (by
      unfold nd
      rw [le_div_iff₀ (by positivity)]
      have : (15032385536 : ℝ) ≤ (R.tab.Y[R.tab.Y.size - 1]! : ℕ) := by exact_mod_cast ht
      exact le_trans (le_of_eq (by norm_num)) this) r s θ a b c d e) one hj
    (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hc, hn⟩, hV⟩) hT k0
    (coverB_ok c0 (f := fun a b => (dat R.tab I).run k0 a b) tri0) (coverB_ok c1 (f := fun a b => (dat R.tab I).runT k0 a b) tri1)
  have e : (4 * (((15 : ℕ) : ℝ) - 1)) = 56 := by norm_num
  exact factsR_of facts (far_neg hc hn T F f23 (coverF_ok c2 (f := fun a b => far1 (dat R.tab I) I C a b) f1)
    (fun r a b => by rw [S15_near b]; exact facts.one r a (by rw [e]; exact b))
    (fun r s θ a b d p q => by rw [T15_near d (b.trans d)]; exact facts.pair r s θ a b (by rw [e]; exact d) p q))

open Sto Num Tri.K BundoNakai in
/-- **One turned and shifted copy of the densest packing for every set of at most fifteen points**, from the same -/
theorem copy_of_store {R : Raw} {I : Inp} {l : List Rn} (eY : I.Y = R.Y) (eo : I.oT = R.oT) {m : ℤ} (h : fineB R.tab I l m = true)
    (const : 10000 * √3 * (2 * (((15 : ℕ) : ℝ) - 1) / ((15 : ℕ) : ℝ) - Cterm 12 b15 q15) ≤ m / 1000)
    (one : ∀ r ∈ l, r.run.OK 12 b15 q15) (pair : ∀ c c', c' ≤ c → c + 1 < R.Y.size → Cell 12 b15 q15 R.tab c c')
    (strip : ∀ c, c + 1 < R.Y.size → Strip 12 b15 q15 R.tab c) (corner : Part 12 b15 q15 R.tab 0 0 0 0 true true)
    {k0 : ℕ} {l0 l1 : List (ℕ × ℕ)} (c0 : coverB l0 I.X.size = true) (c1 : coverB l1 I.X.size = true)
    (tri0 : ∀ r ∈ l0, (dat R.tab I).run k0 r.1 r.2 = true) (tri1 : ∀ r ∈ l1, (dat R.tab I).runT k0 r.1 r.2 = true)
    {C : FarC} (F : FarBounds C.t1 C.t2 C.t3 C.B C.E C.J) (f23 : far23 (dat R.tab I) I C = true)
    {l2 : List (ℕ × ℕ)} (c2 : coverF l2 I.X.size = true) (f1 : ∀ r ∈ l2, far1 (dat R.tab I) I C r.1 r.2 = true)
    (X : Finset Plane) (hX : X.card ≤ 15) : ∃ f : Plane ≃ᵢ Plane, (X : Set Plane) ⊆ f '' densestPacking :=
  copy_of_facts (by norm_num) (factsR_of_store eY eo h const one pair strip corner c0 c1 tri0 tri1 F f23 c2 f1) X hX
end SigmaFifteen.FarR
#print axioms SigmaFifteen.FarR.copy_of_store
