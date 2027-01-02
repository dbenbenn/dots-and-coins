import Solutions.Sigma15R.FarOne
import Solutions.Sigma15R.BesN
/-! # Joining the modules of a run of the scans of E and J (`bes/bulk.py`) -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace SigmaFifteen.Bes
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen.FarR Finset

theorem all2 {α : Type*} {f : α → Bool} {l l' : List α} (h : l.all f = true) (h' : l'.all f = true) : (l ++ l').all f = true := by rw [List.all_append, h, h']; rfl

/-- the series of `s3` as the scans use it -/
noncomputable def SS (r : ℝ) : ℝ := ser1 (rnd0 8 OneB.Sm.c0S OneB.Sm.lS / 2 ^ 24) (toR1 (rnd 8 OneB.Sm.lS)) r
abbrev OS : On := onOf 8 OneB.Sm.c0S OneB.Sm.lS

/-- a bound of the series from `R` on, from one farther out -/
theorem sb_step {R R' : ℕ} {t t' : ℤ} (h' : ∀ r : ℝ, (R' : ℝ) ≤ r → SS r ≤ t' / 2 ^ 16) (ht : t' ≤ t) {bl : List (ℕ × ℕ × ℕ)} (hc : chain 0 R' 0 R bl = true) (hb : (bl.all fun b => blkO OS t b.1 b.2.1 b.2.2) = true) :
    ∀ r : ℝ, (R : ℝ) ≤ r → SS r ≤ t / 2 ^ 16 := fun r hr =>
  cover (Q := fun r => SS r ≤ t / 2 ^ 16) (fun r hr => (h' r (by simpa using hr)).trans (le16 ht)) bl 0 R hc (fun b hb' _ => blkO_sound (onOf_ok far1.1) (List.all_eq_true.1 hb b hb')) r (by simpa using hr)
theorem sb_tail {R : ℕ} {t : ℤ} (h : tailO OS t 0 R = true) : ∀ r : ℝ, (R : ℝ) ≤ r → SS r ≤ t / 2 ^ 16 := fun _ hr => tailO_sound (onOf_ok far1.1) h (by simpa using hr)

/-- a table `(R, t)` of bounds from `R` on -/
def SbT (T : List (ℕ × ℤ)) : Prop := ∀ a ∈ T, ∀ r : ℝ, (a.1 : ℝ) ≤ r → SS r ≤ a.2 / 2 ^ 16
def sbOK (T : List (ℕ × ℤ)) (bS : List (ℤ × ℕ × ℕ × ℕ)) : Bool := bS.all fun b => T.any fun a => a.2 == b.1 && decide (a.1 * 2 ^ b.2.1 ≤ b.2.2.1)
theorem sb_use {T : List (ℕ × ℤ)} (hT : SbT T) {bS : List (ℤ × ℕ × ℕ × ℕ)} (h : sbOK T bS = true) : ∀ b ∈ bS, ∀ r : ℝ, (b.2.2.1 : ℝ) / 2 ^ b.2.1 ≤ r → SS r ≤ b.1 / 2 ^ 16 := by
  intro b hb r hr
  obtain ⟨a, ha, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 h b hb)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rw [← h.1]; refine hT a ha r (le_trans ?_ hr)
  rw [le_div_iff₀ (by positivity)]; exact_mod_cast h.2

section
variable {NM : ℕ} {Ns : List ℕ} {p : List ℤ} {A : Array (Array ℤ)} {cl : List (ℕ × ℕ × ℕ × ℤ)} {ts : List ℤ}
/-- what part C proves for the cells of a group of J -/
def HypJ (NM : ℕ) (Ns : List ℕ) (p : List ℤ) (A : Array (Array ℤ)) (cl : List (ℕ × ℕ × ℕ × ℤ)) : Prop :=
  ∀ C ∈ cl, TwoHyp C.2.1 C.2.2.1 ((p.getD C.1 0 : ℤ) / 2 ^ 24) ((p.getD (C.1 + 1) 0 : ℤ) / 2 ^ 24) (serA NM Ns A[C.1]!) (serA NM Ns A[C.1 + 1]!)
/-- the same for E -/
def HypE (NM : ℕ) (Ns : List ℕ) (p : List ℤ) (A : Array (Array ℤ)) (cl : List (ℕ × ℕ × ℕ × ℤ)) : Prop :=
  ∀ C ∈ cl, OneHyp C.2.1 C.2.2.1 ((p.getD C.1 0 : ℤ) / 2 ^ 24) ((p.getD (C.1 + 1) 0 : ℤ) / 2 ^ 24) (serA NM Ns A[C.1]!) (serA NM Ns A[C.1 + 1]!)
def FldE (E : List (ℕ × ℕ × ℤ)) : Prop := ∀ c ∈ E, ∀ z : ℝ, InCell c z → ∀ r θ : ℝ, 56 < r → s3 r + v3 r z θ ≤ c.2.2 / 2 ^ 16
def FldJ (J : List (ℕ × ℕ × ℤ)) : Prop := ∀ c ∈ J, ∀ z : ℝ, InCell c z → ∀ x y : ℝ, 56 < y → y ≤ x → x ≤ y + z →
  s3 x + s3 y + v3 x z (FarR.ang x z y) + v3 y z (FarR.ang y z x) + v3 x y (FarR.ang x y z) ≤ c.2.2 / 2 ^ 16
theorem FldE.app {a b : List (ℕ × ℕ × ℤ)} (h : FldE a) (h' : FldE b) : FldE (a ++ b) := fun c hc => (List.mem_append.1 hc).elim (h c) (h' c)
theorem FldJ.app {a b : List (ℕ × ℕ × ℤ)} (h : FldJ a) (h' : FldJ b) : FldJ (a ++ b) := fun c hc => (List.mem_append.1 hc).elim (h c) (h' c)
theorem FldE.nil : FldE [] := fun _ h => absurd h List.not_mem_nil
theorem FldJ.nil : FldJ [] := fun _ h => absurd h List.not_mem_nil

/-- **a group of cells of E** -/
theorem groupE (hP : prOK NM Ns p A = true) (hc : cellsOK A.size ts cl = true) {R1 : ℕ} {bl : List (ℕ × ℕ × ℕ)} (hch : chain 0 R1 0 56 bl = true)
    (hb : (bl.all fun b => blkP (mkPr NM Ns p A) OS 0 0 ts b.1 b.2.1 b.2.2) = true) (ht : tailP (mkPr NM Ns p A) OS 1 ts 0 R1 = true) (hC : HypE NM Ns p A cl) : FldE (cl.map Prod.snd) := fun c hc' => by
  obtain ⟨C, hC', rfl⟩ := List.mem_map.1 hc'
  exact pair_field OneB.s3_le far1.1 hP hc hC hch (List.all_eq_true.1 hb) ht C hC'
/-- **a group of cells of J** -/
theorem groupJ (hP : prOK NM Ns p A = true) (hc : cellsOK A.size ts cl = true) {T : List (ℕ × ℤ)} (hT : SbT T) {f g R2 R1 : ℕ} {bJ : List (ℕ × ℕ × ℕ)} {bS : List (ℤ × ℕ × ℕ × ℕ)}
    (h1 : chain 0 R2 0 56 bJ = true) (h2 : chain 0 R1 0 R2 (bS.map Prod.snd) = true)
    (hJ : (bJ.all fun b => blkJ (mkPr NM Ns p A) OS cl b.1 f g b.2.1 b.2.2) = true)
    (hB : (bS.all fun b => blkP (mkPr NM Ns p A) OS 248 b.1 ts b.2.1 b.2.2.1 b.2.2.2) = true) (hs : sbOK T bS = true)
    (ht : tailP (mkPr NM Ns p A) OS 2 ts 0 R1 = true) (hC : HypJ NM Ns p A cl) : FldJ (cl.map Prod.snd) := fun c hc' => by
  obtain ⟨C, hC', rfl⟩ := List.mem_map.1 hc'
  exact two_field OneB.s3_le far1.1 hP hc hC h1 h2 (List.all_eq_true.1 hJ) (List.all_eq_true.1 hB) (sb_use hT hs) ht C hC'
/-- the waves of part C at the nodes of a group, checked against the coefficients of the scans -/
def wdsOK (NM : ℕ) (Ns : List ℕ) (p : List ℤ) (A : Array (Array ℤ)) (w : Array (ℤ × List WD)) : Bool := (List.range A.size).all fun i => wdOK NM Ns (w[i]!).1 (w[i]!).2 (p.getD i 0) A[i]!
theorem wds_at {w : Array (ℤ × List WD)} (h : wdsOK NM Ns p A w = true) {i : ℕ} (hi : i < A.size) : wdOK NM Ns (w[i]!).1 (w[i]!).2 (p.getD i 0) A[i]! = true := List.all_eq_true.1 h i (List.mem_range.2 hi)
/-- **the hypothesis of a group of J from the inequalities of part C** -/
theorem hypJ_of {w : Array (ℤ × List WD)} (hw : wdsOK NM Ns p A w = true) (hc : cellsOK A.size ts cl = true)
    (H : ∀ C ∈ cl, ∀ z ∈ Set.Icc ((C.2.1 : ℝ) / 2 ^ 28) ((C.2.2.1 : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), ¬ isLat x → ¬ isLat (circ z ψ) → ¬ isLat (x - circ z ψ) →
      FarR.Hs x (circ z ψ) ≤ lin ((C.2.1 : ℝ) / 2 ^ 28) ((C.2.2.1 : ℝ) / 2 ^ 28) (TP ((w[C.1]!).1 / 2 ^ 30) (wavesR (w[C.1]!).2) x ψ) (TP ((w[C.1 + 1]!).1 / 2 ^ 30) (wavesR (w[C.1 + 1]!).2) x ψ) z) :
    HypJ NM Ns p A cl := fun C hC => by
  have h := List.all_eq_true.1 hc C hC
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hi, h0⟩, h1⟩, h4⟩, _⟩, _⟩ := h
  exact two_cell h0 h1 h4 (wds_at hw (by omega)) (wds_at hw hi) (H C hC)
/-- the same for E -/
theorem hypE_of {w : Array (ℤ × List WD)} (hw : wdsOK NM Ns p A w = true) (hc : cellsOK A.size ts cl = true)
    (H : ∀ C ∈ cl, ∀ z ∈ Set.Icc ((C.2.1 : ℝ) / 2 ^ 28) ((C.2.2.1 : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), ¬ isLat x → ¬ isLat (circ z ψ) →
      Fp x (circ z ψ) ≤ lin ((C.2.1 : ℝ) / 2 ^ 28) ((C.2.2.1 : ℝ) / 2 ^ 28) (TP ((w[C.1]!).1 / 2 ^ 30) (wavesR (w[C.1]!).2) x ψ) (TP ((w[C.1 + 1]!).1 / 2 ^ 30) (wavesR (w[C.1 + 1]!).2) x ψ) z) :
    HypE NM Ns p A cl := fun C hC => by
  have h := List.all_eq_true.1 hc C hC
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hi, h0⟩, h1⟩, _⟩, _⟩, _⟩ := h
  exact one_cell h0 h1 (wds_at hw (by omega)) (wds_at hw hi) (H C hC)
theorem SbT.nil : SbT [] := fun _ h => absurd h List.not_mem_nil
theorem SbT.cons {T : List (ℕ × ℤ)} (h : SbT T) {R : ℕ} {t : ℤ} (h' : ∀ r : ℝ, (R : ℝ) ≤ r → SS r ≤ t / 2 ^ 16) : SbT ((R, t) :: T) := fun a ha => by
  rcases List.mem_cons.1 ha with rfl | ha
  · exact h'
  · exact h a ha
end
/-- **`FarBounds`** from the fields as they come out of the groups -/
theorem far_join {E J : List (ℕ × ℕ × ℤ)} (hE : FldE E) (hJ : FldJ J) : FarBounds 452854 473170 493487 50463 E J := far_of_pairs hE hJ
end SigmaFifteen.Bes
