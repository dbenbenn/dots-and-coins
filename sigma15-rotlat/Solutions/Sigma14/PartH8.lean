import Solutions.Sigma14.PartH6
import Solutions.Sigma14.PartH7
/-!
# One piece and the loop over the pieces of a run
-/
set_option autoImplicit false
namespace SigmaFourteen.PartH
open MeasureTheory Set

/-- the bound for the part of the arc done -/
noncomputable def Bnd (f : PQ → ℝ) (r r0 : ℝ) (s : St) : Prop :=
  ∫ α in (0 : ℝ)..(s.a * dA), f (circ r α) ≤ dA * ((s.TP : ℝ) - s.TN) / (2 ^ 46 * (3072 * 2 ^ 16)) +
    1 / √3 * (256 / (3072 * 2 ^ 16)) * (r / r0) * ((s.SP : ℝ) - s.SN) / 2 ^ 46 + s.n / 2 ^ 42

/-- everything fixed along a run -/
structure Ctx (f : PQ → ℝ) (ρ r : ℝ) (R0 : ℕ) (WT : Tr) (h blk A1 B1 A2 B2 O1 O2 : ℕ) (sg : Bool) where
  c : ℝ
  s : ℝ
  σ : ℝ
  o : PQ
  lp11 : ℕ
  ln11 : ℕ
  lp12 : ℕ
  ln12 : ℕ
  lp21 : ℕ
  ln21 : ℕ
  lp22 : ℕ
  ln22 : ℕ
  hcs : c ^ 2 + 3 * s ^ 2 = 1
  hσ : σ ^ 2 = 1
  hsym : ∀ x, f (Lm c s σ x + o) = f x
  hO1 : (O1 : ℝ) = (o.1 + 192) * 2 ^ 46
  hO2 : (O2 : ℝ) = (o.2 + 192) * 2 ^ 46
  hOb1 : 64 * 2 ^ 46 ≤ O1
  hOb2 : 64 * 2 ^ 46 ≤ O2
  hR : R0 ≤ 60 * 2 ^ 40
  hR1 : 1 ≤ R0
  hh : h < 64
  hr : 0 < r
  hr2 : r ≤ 2 * ((R0 : ℝ) / 2 ^ 40)
  hρ : |r - (R0 : ℝ) / 2 ^ 40| + (R0 : ℝ) / 2 ^ 40 * (256 * dA) ^ 2 / 8 + 1 / 2 ^ 44 ≤ ρ
  hint : IntervalIntegrable (fun α => f (circ r α)) volume 0 (Real.pi / 6)
  hblk : ∀ i < 64, trec blk i = 0 ∨ RecOK f ρ (trec blk i)
  hang : AngOK WT
  hA1 : A1 = coef (Nat.shiftLeft R0 5) lp11 ln11
  hB1 : B1 = coef (Nat.shiftLeft R0 5) lp12 ln12
  hA2 : A2 = coef (Nat.shiftLeft R0 5) lp21 ln21
  hB2 : B2 = coef (Nat.shiftLeft R0 5) lp22 ln22
  hlt0 : lp11 < 16
  hlt1 : ln11 < 16
  hlt2 : lp12 < 16
  hlt3 : ln12 < 16
  hlt4 : lp21 < 16
  hlt5 : ln21 < 16
  hlt6 : lp22 < 16
  hlt7 : ln22 < 16
  hl11 : (lp11 : ℝ) - ln11 = 2 * c
  hl12 : (lp12 : ℝ) - ln12 = 2 * (-3 * σ * s)
  hl21 : (lp21 : ℝ) - ln21 = 2 * s
  hl22 : (lp22 : ℝ) - ln22 = 2 * (σ * c)
  hL1 : |c| + |-3 * σ * s| ≤ 2
  hL2 : |s| + |σ * c| ≤ 2
  hsg : sg = true ↔ σ = -1

/-- the computed coordinates of the point of the arc at the grid index `1024 h + lo` -/
theorem ctx_pt {f : PQ → ℝ} {ρ r : ℝ} {R0 : ℕ} {WT : Tr} {h blk A1 B1 A2 B2 O1 O2 : ℕ} {sg : Bool}
    (C : Ctx f ρ r R0 WT h blk A1 B1 A2 B2 O1 O2 sg) {lo : ℕ} (hlo : lo ≤ 1024) :
    let θ : ℝ := ((1024 * h + lo : ℕ) : ℝ) * dA
    let P := Lm C.c C.s C.σ (circ ((R0 : ℝ) / 2 ^ 40) θ) + C.o
    |((ykf A1 B1 O1 (tent (trGet WT h) lo) : ℕ) : ℝ) / 2 ^ 46 - (P.1 + 192)| ≤ 1 / 2 ^ 45 ∧
    3 * 2 ^ 46 ≤ ykf A1 B1 O1 (tent (trGet WT h) lo) ∧ ykf A1 B1 O1 (tent (trGet WT h) lo) ≤ O1 + 62 * 2 ^ 46 ∧
    |((ykf A2 B2 O2 (tent (trGet WT h) lo) : ℕ) : ℝ) / 2 ^ 46 - (P.2 + 192)| ≤ 1 / 2 ^ 45 ∧
    3 * 2 ^ 46 ≤ ykf A2 B2 O2 (tent (trGet WT h) lo) ∧ ykf A2 B2 O2 (tent (trGet WT h) lo) ≤ O2 + 62 * 2 ^ 46 := by
  intro θ P
  have hang := C.hang h C.hh lo hlo
  rw [th_eq] at hang
  have hR0 : (R0 : ℝ) / 2 ^ 40 ≤ 60 := by
    have : (R0 : ℝ) ≤ 60 * 2 ^ 40 := by exact_mod_cast C.hR
    rw [div_le_iff₀ (by positivity)]; linarith
  have hR0' : 0 ≤ (R0 : ℝ) / 2 ^ 40 := by positivity
  obtain ⟨b1, b2⟩ := Lm_circ_bd (θ := θ) C.hcs C.hσ hR0' hR0
  have hcf := hang.1
  have hsf := hang.2
  have e1 : (Lm C.c C.s C.σ (circ ((R0 : ℝ) / 2 ^ 40) θ)).1 =
      (R0 : ℝ) / 2 ^ 40 * (C.c * Real.cos θ + (-3 * C.σ * C.s) * (Real.sin θ / √3)) := by
    simp only [Lm, circ]; ring
  have e2 : (Lm C.c C.s C.σ (circ ((R0 : ℝ) / 2 ^ 40) θ)).2 =
      (R0 : ℝ) / 2 ^ 40 * (C.s * Real.cos θ + (C.σ * C.c) * (Real.sin θ / √3)) := by
    simp only [Lm, circ]; ring
  have k1 := yk_coord (R0 := R0) (O := O1) (cf := tent (trGet WT h) lo % 2 ^ 64) (sf := tent (trGet WT h) lo / 2 ^ 64)
    C.hR C.hlt0 C.hlt1 C.hlt2 C.hlt3 C.hOb1 C.hl11 C.hl12 C.hL1 hcf hsf b1 e1
  have k2 := yk_coord (R0 := R0) (O := O2) (cf := tent (trGet WT h) lo % 2 ^ 64) (sf := tent (trGet WT h) lo / 2 ^ 64)
    C.hR C.hlt4 C.hlt5 C.hlt6 C.hlt7 C.hOb2 C.hl21 C.hl22 C.hL2 hcf hsf b2 e2
  have y1 : ykf A1 B1 O1 (tent (trGet WT h) lo) = yk (coef (Nat.shiftLeft R0 5) C.lp11 C.ln11) (coef (Nat.shiftLeft R0 5) C.lp12 C.ln12) O1
      (tent (trGet WT h) lo % 2 ^ 64) (tent (trGet WT h) lo / 2 ^ 64) := by
    rw [← C.hA1, ← C.hB1]; unfold ykf; rw [land_M64, shr_raw]
  have y2 : ykf A2 B2 O2 (tent (trGet WT h) lo) = yk (coef (Nat.shiftLeft R0 5) C.lp21 C.ln21) (coef (Nat.shiftLeft R0 5) C.lp22 C.ln22) O2
      (tent (trGet WT h) lo % 2 ^ 64) (tent (trGet WT h) lo / 2 ^ 64) := by
    rw [← C.hA2, ← C.hB2]; unfold ykf; rw [land_M64, shr_raw]
  rw [y1, y2]
  have o1 : (O1 : ℝ) / 2 ^ 46 = C.o.1 + 192 := by rw [C.hO1]; field_simp
  have o2 : (O2 : ℝ) / 2 ^ 46 = C.o.2 + 192 := by rw [C.hO2]; field_simp
  obtain ⟨k1a, k1b, k1c⟩ := k1
  obtain ⟨k2a, k2b, k2c⟩ := k2
  refine ⟨?_, k1b, k1c, ?_, k2b, k2c⟩
  · have : ((P.1 : ℝ) + 192) = (O1 : ℝ) / 2 ^ 46 + (Lm C.c C.s C.σ (circ ((R0 : ℝ) / 2 ^ 40) θ)).1 := by
      rw [o1]; simp only [P, Prod.fst_add]; ring
    rw [this]; exact k1a
  · have : ((P.2 : ℝ) + 192) = (O2 : ℝ) / 2 ^ 46 + (Lm C.c C.s C.σ (circ ((R0 : ℝ) / 2 ^ 40) θ)).2 := by
      rw [o2]; simp only [P, Prod.snd_add]; ring
    rw [this]; exact k2a

end SigmaFourteen.PartH
