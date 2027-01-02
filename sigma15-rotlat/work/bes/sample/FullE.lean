import DatE
import Solutions.Sigma15R.BesM
/-! Sample: the field `pair` in full for one cell z in [2, 2.01], real provisional series -/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SigmaFifteen.Bes.DE
open SigmaFifteen.FarR
def cl : List (ℕ × ℕ × ℕ × ℤ) := [(0, 536870912, 539555267, 435368)]
def bl : List (ℕ × ℕ × ℕ) := [(8, 56 * 256, 16 * 256), (7, 72 * 128, 48 * 128), (6, 120 * 64, 480 * 64), (5, 600 * 32, 1600 * 32)]
theorem pairE (hS : ∀ r, 0 < r → s3 r ≤ ser1 (cS / 2 ^ (24 + 8)) (toR 8 lS) r)
    (hC : ∀ C ∈ cl, OneHyp C.2.1 C.2.2.1 ((p.getD C.1 0 : ℤ) / 2 ^ 24) ((p.getD (C.1 + 1) 0 : ℤ) / 2 ^ 24) (serA NM Ns A[C.1]!) (serA NM Ns A[C.1 + 1]!)) :
    ∀ C ∈ cl, ∀ z : ℝ, InCell C.2 z → ∀ r θ : ℝ, 56 < r → s3 r + v3 r z θ ≤ C.2.2.2 / 2 ^ 16 :=
  pair_field (ts := [429024, 435368]) (bl := bl) (e1 := 0) (j1 := 2200) hS (by native_decide) (by native_decide) (by native_decide) hC (by native_decide)
    (List.all_eq_true.1 (by native_decide : (bl.all fun b => blkP (mkPr NM Ns p A) (onOf 8 cS lS) 0 0 [429024, 435368] b.1 b.2.1 b.2.2) = true)) (by native_decide)
end SigmaFifteen.Bes.DE
#print axioms SigmaFifteen.Bes.DE.pairE
