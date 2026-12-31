import Solutions.Sigma15.SxE2
import Solutions.Sigma15.NumColG
import Solutions.Sigma15.FiCol
/-!
# What the strings need of a bin

`BinC.Good g b`: the pieces of the bin `b` of the grid `g`, whatever table of directions checked them. From `BinC.chk` (3072 directions) and from `BinC.chkF` (finer directions, `Fi*.lean`).
-/
set_option autoImplicit false
namespace SigmaFifteen.Num
/-- the piece for the finer directions (`uc`, `uh` count these) -/
def Pc.fi (P : Pc) : NumF.Pc := ⟨P.kind, P.uc, P.uh, P.la, P.lb, P.b, P.bM, P.v0, P.v1, P.H, P.w⟩
/-- the check of a bin with finer directions -/
def BinC.chkF (tab : ℕ) (g : GridD) (b : BinC) : Bool :=
  NumF.colGeo tab (NumF.FI *' (g.w *' b.j)) (NumF.FI *' (g.w *' (b.j +' 1))) (4096 *' (g.ld +' b.l)) (4096 *' (g.ld +' b.l +' 1)) (4096 *' g.ld) (b.P.map Pc.fi) b.ew b.et b.V0 b.V1
noncomputable section
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

/-- a set as a mixture of the pieces `RR P`, `P ∈ L`, with the boxes of `P` -/
structure PcsOK (R : Set PQ) (RR : Pc → Set PQ) (L : List Pc) (ew et : ℕ) : Prop where
  reg : Region R
  pos : ∀ y ∈ R, 0 < y.1
  w : (L.map Pc.w).sum = 2 ^ 16
  regP : ∀ P ∈ L, Region (RR P)
  posP : ∀ P ∈ L, ∀ y ∈ RR P, 0 < y.1
  lawN : ∀ P ∈ L, LawOK (RR P) id P.b
  lawM : ∀ P ∈ L, LawOK (RR P) unitPt P.bM
  mean : ∀ F : PQ → ℝ, Measurable F → (∀ y, F y ∈ Set.Icc (0 : ℝ) 1) →
    |∫ y, F y ∂nu R - ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu (RR L[j])| ≤ ew / 2 ^ 30 ∧
    |∫ y, F y ∂nu R - ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu (RR L[j])| ≤ et / 2 ^ 30 * ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu (RR L[j]) ∧
    |∫ y, F y ∂nu R - ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu (RR L[j])| ≤ et / 2 ^ 30 * (1 - ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu (RR L[j]))
/-- **the pieces of a bin are right** -/
def BinC.Good (g : GridD) (b : BinC) : Prop := ∃ RR, PcsOK (g.R (b.l, b.j)) RR b.P b.ew b.et
/-- **its area** -/
def BinC.VolG (g : GridD) (b : BinC) : Prop := (b.V0 : ℝ) ≤ 2 ^ 40 * √3 * volume.real (g.R (b.l, b.j)) ∧ 2 ^ 40 * √3 * volume.real (g.R (b.l, b.j)) ≤ b.V1

theorem eR (g : GridD) (b : BinC) : binR (g.w * b.j) (g.w * (b.j + 1)) (4096 * (g.ld + b.l)) (4096 * (g.ld + b.l + 1)) (4096 * g.ld) = g.R (b.l, b.j) := by
  rw [GridD.R]; exact binR_smul _ _ _ _ _ (by norm_num)
theorem BinC.good {tab : ℕ} {g : GridD} {b : BinC} (ht : TabOK tab) (h : b.chk tab g = true) : b.Good g ∧ b.VolG g := by
  obtain ⟨hc, v⟩ := BinC.ok ht h
  rw [eR] at hc
  have p := BinC.pcs h
  exact ⟨⟨fun P => P.R (4096 * g.ld), hc.reg, hc.pos, hc.w, fun P hP => (pc_ok ht (p P hP)).1, fun P hP => Sx.pc_pos ht (p P hP), fun P hP => (hc.law P hP).2.1, fun P hP => (hc.law P hP).2.2, hc.mean⟩, v⟩

theorem binR_fi (a0 a1 la lb ld : ℕ) : NumF.binR (NumF.FI * a0) (NumF.FI * a1) la lb ld = binR a0 a1 la lb ld := by
  have : ∀ a : ℕ, 2 * Real.pi * ((NumF.FI * a : ℕ) : ℝ) / NumF.NA = 2 * Real.pi * a / NA := fun a => by
    have e : (NumF.NA : ℝ) = NumF.FI * NA := by norm_num [NumF.NA, NumF.FI, NA]
    have f : (NumF.FI : ℝ) ≠ 0 := by norm_num [NumF.FI]
    rw [e]; push_cast; rw [mul_left_comm, mul_div_mul_left _ _ f]
  unfold NumF.binR binR; rw [this, this]
theorem posF {tab ld : ℕ} (ht : NumF.TabOK tab) {P : NumF.Pc} (h : P.chk tab ld = true) : ∀ y ∈ P.R ld, 0 < y.1 := by
  intro y hy
  obtain ⟨u₀, u₁, lo, hi, h1, h2, -, h4, -⟩ := NumF.pc_bin h
  obtain ⟨-, -, -, u, hu, e⟩ := h1 hy
  have hl := (NumF.pc_ok ht h).1.lo y hy
  rw [e]
  have hp := Real.pi_pos
  have : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have : 0 < √(nsq y) := Real.sqrt_pos.2 (by linarith)
  simp only [circ]; positivity
theorem BinC.goodF {tab : ℕ} {g : GridD} {b : BinC} (ht : NumF.TabOK tab) (h : b.chkF tab g = true) : b.Good g ∧ b.VolG g := by
  have hp : ∀ P ∈ b.P, P.fi.chk tab (4096 * g.ld) = true := by
    have h' := h
    simp only [BinC.chkF, NumF.colGeo, Bool.and_eq_true] at h'
    exact fun P hP => NumF.pcAll_ok h'.2 _ (List.mem_map_of_mem hP)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := NumF.colGeo_ok ht h
  simp only [add', mul', binR_fi, eR] at h1 h2 h3 h4 h7
  refine ⟨⟨fun P => P.fi.R (4096 * g.ld), h1, h4, ?_, fun P hP => (NumF.pc_ok ht (hp P hP)).1, fun P hP => posF ht (hp P hP), fun P hP => (NumF.pc_ok ht (hp P hP)).2.2.2.1, fun P hP => (NumF.pc_ok ht (hp P hP)).2.2.2.2, fun F hF h01 => ?_⟩, h2, h3⟩
  · rw [← h5, List.map_map]; rfl
  · have e : ∀ f : NumF.Pc → ℝ, ∑ j : Fin (b.P.map Pc.fi).length, f (b.P.map Pc.fi)[j] = ∑ j : Fin b.P.length, f (b.P[j]).fi := fun f => by
      rw [fin_sumG (b.P.map Pc.fi) f, fin_sumG b.P fun P => f P.fi, List.map_map]; rfl
    have m := h7 F hF h01
    rw [e fun P => (P.w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu (P.R (4096 * g.ld))] at m
    exact m

/-- the areas of all bins from those of the bins with pieces (`volC_ok` without the check of the pieces) -/
theorem volG_ok {tab : ℕ} (ht : TabOK tab) {g : GridD} (B : List BinC) (hB : ∀ b ∈ B, b.VolG g) (h : volChk tab g (B.map fun b => (b.l, b.j, b.V0, b.V1))) : g.VolOK := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have key : ∀ i ∈ g.I, (g.V0 i : ℝ) ≤ 2 ^ 40 * √3 * volume.real (g.R i) ∧ 2 ^ 40 * √3 * volume.real (g.R i) ≤ g.V1 i := by
    rintro ⟨l, j⟩ hi
    rw [GridD.mem_I] at hi
    rcases h6 l (List.mem_range.2 hi.1) j (List.mem_range.2 hi.2) with h | ⟨h0, h⟩
    · obtain ⟨b, hb, e⟩ := List.mem_map.1 h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, e1, e2⟩ := e
      rw [← e1, ← e2]
      exact hB b hb
    · refine ⟨by rw [h0, Nat.cast_zero]; positivity, le_trans ?_ (Nat.cast_le.2 h)⟩
      have hl : (0 : ℝ) < g.ld := by exact_mod_cast h3
      have hq : g.w * (j + 1) ≤ 256 := by rw [← h5, mul_comm g.A]; exact Nat.mul_le_mul_left _ hi.2
      have := (gap_ok (tab := tab) (a := g.w * j) (q := g.w * (j + 1)) (l := g.ld + l) (ld := g.ld) (hi := ((g.ld + l + 1 : ℕ) : ℝ) / g.ld) ht
        (Nat.mul_le_mul_left _ (Nat.le_succ j)) hq (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hl.le)).1
      exact this
  exact ⟨h1, h2, h3, h4, h5, fun i hi => (key i hi).1, fun i hi => (key i hi).2⟩
end
end SigmaFifteen.Num
#print axioms SigmaFifteen.Num.BinC.goodF
#print axioms SigmaFifteen.Num.volG_ok
