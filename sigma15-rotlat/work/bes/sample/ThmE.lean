import DatE
import Solutions.Sigma15R.BesM
/-! Sample: real series of part B (provisional), the four one-partner fields in full; the hypotheses are part B's theorems -/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SigmaFifteen.Bes.DE
open SigmaFifteen.FarR
theorem c1 : oneOK 8 cS lS 452853 [(8, 56 * 256, 94 * 256), (7, 150 * 128, 250 * 128), (6, 400 * 64, 600 * 64)] 0 1000 := by
  refine ⟨by native_decide, by decide, List.forall_iff_forall_mem.1 ⟨?_, ?_, ?_⟩, by native_decide⟩ <;> native_decide
/-- the field `one1` with `t1 = 6.91` -/
theorem one1 (hS : ∀ r, 0 < r → s3 r ≤ ser1 (cS / 2 ^ (24 + 8)) (toR 8 lS) r) : ∀ r : ℝ, 56 < r → s3 r ≤ (452853 : ℤ) / 2 ^ 16 := one_of_ok hS c1
theorem sameN : lS.map Prod.fst = lB.map Prod.fst := by native_decide
theorem ok_pair : prOK NM Ns p A = true := by native_decide
theorem bE : blkP (mkPr NM Ns p A) (onOf 8 cS lS) 0 0 [429024, 435368] 8 (59 * 256) 256 = true := by native_decide
/-- a sample block of the field `pair` : r in [59, 60], all angles, both nodes -/
theorem sampleE {i : ℕ} (hi : i < 2) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi) {r : ℝ} (hr : r ∈ Set.Icc (59 : ℝ) 60) :
    ser1 (rnd0 8 cS lS / 2 ^ 24) (toR1 (rnd 8 lS)) r + ser2 ((p.getD i 0 : ℤ) / 2 ^ 24) (serA NM Ns A[i]!) r φ ≤ ([429024, 435368].getD i 0 : ℤ) / 2 ^ 16 := by
  have h := blkP_sound (onOf_ok c1.1) (mkPr_ok ok_pair).1 (by norm_num) bE (z := i) hi (φ := φ) (by unfold ph; simpa using h0) h1 (r := r) (by push_cast; norm_num; exact hr)
  rw [L2_mkPr] at h; push_cast at h ⊢; linarith
end SigmaFifteen.Bes.DE
#print axioms SigmaFifteen.Bes.DE.one1
#print axioms SigmaFifteen.Bes.DE.sampleE
