import DatJ
import Solutions.Sigma15R.BesM
/-! Sample: one block of the joint scan, r in [67.25, 67.5], all angles from 248 pi / 512, all z in [2, 2.01] (r = 67.31 is the place of the maximum) -/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SigmaFifteen.Bes.DJ
open SigmaFifteen.FarR
theorem ok_S : shs lS = true := by native_decide
theorem ok_pair : prOK NM Ns p A = true := by native_decide
def cl : List (ℕ × ℕ × ℕ × ℤ) := [(0, 536870912, 539555267, 714342)]
theorem bJ : blkJ (mkPr NM Ns p A) (onOf 8 cS lS) cl 10 8 9 (67 * 1024 + 256) 256 = true := by native_decide
theorem sampleJ {φ ζ r : ℝ} (h0 : ph 248 ≤ φ) (h1 : φ ≤ Real.pi) (hζ : ζ ∈ Set.Icc ((536870912 : ℕ) / 2 ^ 28 : ℝ) ((539555267 : ℕ) / 2 ^ 28)) (hr : r ∈ Set.Icc ((68864 : ℕ) / 2 ^ 10 : ℝ) ((68864 + 256 : ℕ) / 2 ^ 10)) :
    ser1 (rnd0 8 cS lS / 2 ^ 24) (toR1 (rnd 8 lS)) r + ser1 (rnd0 8 cS lS / 2 ^ 24) (toR1 (rnd 8 lS)) (opp r ζ φ) +
      lin ((536870912 : ℕ) / 2 ^ 28) ((539555267 : ℕ) / 2 ^ 28) (ser2 ((p.getD 0 0 : ℤ) / 2 ^ 24) (serA NM Ns A[0]!) r φ) (ser2 ((p.getD 1 0 : ℤ) / 2 ^ 24) (serA NM Ns A[1]!) r φ) ζ ≤ (714342 : ℤ) / 2 ^ 16 := by
  have h := blkJ_sound (onOf_ok ok_S) (mkPr_ok ok_pair).1 bJ (C := (0, 536870912, 539555267, 714342)) (by simp [cl]) h0 h1 hζ hr
  rw [L2_mkPr, L2_mkPr] at h; exact h
end SigmaFifteen.Bes.DJ
#print axioms SigmaFifteen.Bes.DJ.sampleJ
#print axioms SigmaFifteen.Bes.one_field
#print axioms SigmaFifteen.Bes.pair_field
#print axioms SigmaFifteen.Bes.two_field
#print axioms SigmaFifteen.Bes.far_bounds
