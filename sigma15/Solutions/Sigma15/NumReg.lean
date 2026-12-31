import Solutions.Sigma15.NumGood
import Solutions.Sigma15.NumGeo
import Solutions.Sigma15.NumTab
import Solutions.Sigma15.NumRg11
/-!
# The integer checker: one region on one cell of distances

* `NumRg1`: the arc of one disk from signs at two angles; positions
* `NumRg2` to `NumRg5`: range records, one step of the first pass
* `NumRg6`, `NumRg7`: lenses, one step of the second pass
* `NumRg8`: the two loops
* `NumRg0`, `NumRg9`, `NumRg10`: digits of `N` for a random point, disks without arcs, digits of `N` from the records
* `NumRg11`: `region_sound'`, the same statement for a random point with uniform coordinates
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs

/-- **One region**: if the tests succeed, the four strings describe the digits of `N` on the cell of distances. -/
theorem region_sound {tab : ℕ} {b : Box} {C : Cell} {G : Reg} {F : Fmt} {AN : ℕ} {H : RegH} (ht : TabOK tab) (hb : b.OK G) (hG : G.OK) (hC : C.OK) (hF : F.OK)
    (hA : annOK C AN 16384 0 = true) (hcnt : H.cnt ≤ 512) (h : regionOK tab b C F AN H = true) (h4 : s4OK F (region tab b C F H) = true) :
    (region tab b C F H).Spec F fun p i => dig (nu G.R) F.n (fun t y => fN (circ (C.rr p) (2 * Real.pi * t)) y) i := by
  obtain ⟨hR, φ, h1, h2, h3⟩ := reg_law hG
  have := hR.isProbabilityMeasure
  have hL : Law (nu G.R) G.S id φ := ⟨measurable_id, h1, (ProbabilityTheory.ae_cond_mem hR.meas).mono fun y hy => h3 y hy⟩
  exact region_sound' ht (hb.oks hG) hL hC hF hA hcnt h h4
end SigmaFifteen.Num
