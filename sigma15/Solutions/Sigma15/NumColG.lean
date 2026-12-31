import Solutions.Sigma15.NumColGS
import Solutions.Sigma15.NumColC
import Solutions.Sigma15.NumCol
import Solutions.Sigma15.NumGrid
/-!
# The integer checker: the grid layer for bins that are exact unions of pieces
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

theorem binR_smul (a0 a1 la lb ld : ℕ) {c : ℕ} (hc : 0 < c) : binR a0 a1 (c * la) (c * lb) (c * ld) = binR a0 a1 la lb ld := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold binR; push_cast; rw [mul_div_mul_left _ _ hc', mul_div_mul_left _ _ hc']

theorem BinC.ok {tab : ℕ} {g : GridD} {b : BinC} (ht : TabOK tab) (h : b.chk tab g = true) :
    ColOK (binR (g.w * b.j) (g.w * (b.j + 1)) (4096 * (g.ld + b.l)) (4096 * (g.ld + b.l + 1)) (4096 * g.ld)) (4096 * g.ld) b.P b.ew b.et ∧
      (b.V0 : ℝ) ≤ 2 ^ 40 * √3 * volume.real (g.R (b.l, b.j)) ∧ 2 ^ 40 * √3 * volume.real (g.R (b.l, b.j)) ≤ b.V1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := colGeo_ok ht h
  simp only [add', mul'] at h1 h2 h3 h4 h7
  refine ⟨⟨h1, h4, h5, h6, h7⟩, ?_⟩
  rw [GridD.R, ← binR_smul _ _ _ _ _ (show 0 < 4096 by norm_num)]
  exact ⟨h2, h3⟩

theorem volC_ok {tab : ℕ} (ht : TabOK tab) {g : GridD} (B : List BinC) (hB : ∀ b ∈ B, b.chk tab g = true) (h : volChk tab g (B.map fun b => (b.l, b.j, b.V0, b.V1))) : g.VolOK := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have key : ∀ i ∈ g.I, (g.V0 i : ℝ) ≤ 2 ^ 40 * √3 * volume.real (g.R i) ∧ 2 ^ 40 * √3 * volume.real (g.R i) ≤ g.V1 i := by
    rintro ⟨l, j⟩ hi
    rw [GridD.mem_I] at hi
    rcases h6 l (List.mem_range.2 hi.1) j (List.mem_range.2 hi.2) with h | ⟨h0, h⟩
    · obtain ⟨b, hb, e⟩ := List.mem_map.1 h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, e1, e2⟩ := e
      rw [← e1, ← e2]
      exact (BinC.ok ht (hB b hb)).2
    · refine ⟨by rw [h0, Nat.cast_zero]; positivity, le_trans ?_ (Nat.cast_le.2 h)⟩
      have hl : (0 : ℝ) < g.ld := by exact_mod_cast h3
      have hq : g.w * (j + 1) ≤ 256 := by rw [← h5, mul_comm g.A]; exact Nat.mul_le_mul_left _ hi.2
      have := (gap_ok (tab := tab) (a := g.w * j) (q := g.w * (j + 1)) (l := g.ld + l) (ld := g.ld) (hi := ((g.ld + l + 1 : ℕ) : ℝ) / g.ld) ht
        (Nat.mul_le_mul_left _ (Nat.le_succ j)) hq (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hl.le)).1
      exact this
  exact ⟨h1, h2, h3, h4, h5, fun i hi => (key i hi).1, fun i hi => (key i hi).2⟩

theorem cellCN_ok {tab : ℕ} {g : GridD} {b : BinC} (ht : TabOK tab) (hb : b.chk tab g = true) {n : ℕ} {C : Cell} {AN : ℕ} {hs : List RegH} {LN : ℕ} (hC : C.OK) (hn : fmtRC n = true)
    (hA : annOK C AN 16384 0 = true) (h : cellCN tab n C AN b hs LN = true) :
    Stored n C (g.R (b.l, b.j)) 1 LN ∧ (S4.load (mkFmtS n 64) LN).small (mkFmtS n 64) = true := by
  simp only [cellCN, Bool.and_eq_true, Nat.beq_eq] at h
  rw [GridD.R, ← binR_smul _ _ _ _ _ (show 0 < 4096 by norm_num)]
  exact ⟨cellNs_sound ht (BinC.ok ht hb).1 hC (fmtRC_ok hn).1 hA h.1.2 (ew_le _ _) h.1.1, h.2⟩
theorem cellCD_ok {tab : ℕ} {g : GridD} {b : BinC} (ht : TabOK tab) (hb : b.chk tab g = true) {n : ℕ} {C : Cell} {AN : ℕ} {hs hm : List RegH} {LN LD : ℕ} (hC : C.OK) (hn : fmtRC n = true)
    (hA : annOK C AN 16384 0 = true) (h : cellCD tab n C AN b hs hm LN LD = true) :
    (Stored n C (g.R (b.l, b.j)) 1 LN ∧ (S4.load (mkFmtS n 64) LN).small (mkFmtS n 64) = true) ∧
    (Stored n C (g.R (b.l, b.j)) 0 LD ∧ (S4.load (mkFmtS n 64) LD).small (mkFmtS n 64) = true) := by
  simp only [cellCD, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [GridD.R, ← binR_smul _ _ _ _ _ (show 0 < 4096 by norm_num)]
  have := cellDNs_sound ht (BinC.ok ht hb).1 hC (fmtRC_ok hn).1 hA h2 h3 (ew_le _ _) h1
  exact ⟨⟨this.1, h4⟩, this.2, h5⟩
end SigmaFifteen.Num
