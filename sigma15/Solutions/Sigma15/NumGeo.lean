import Solutions.Sigma15.NumGeoT
/-!
# The integer checker: the tests on a box of a full region
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen

variable {tab : ℕ} {b : Box} {C : Cell} {G : Reg} {idx : ℕ}
/-- **A regular end**: near the position of the hint there is an angle at which the circle crosses the boundary of the disk, outwards for `sg = 1`, inwards for `sg = 0`. -/
theorem endK_sound (ht : TabOK tab) (hb : b.OK G) (hG : G.OK) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) {sg h : ℕ} (hsg : sg ≤ 1)
    (hk : 1 ≤ endK tab b C (ptX idx) (ptJ idx) (ptN idx) sg h) {x y p : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ α, |α - rad (posE h x y p)| ≤ rad (endK tab b C (ptX idx) (ptJ idx) (ptN idx) sg h) ∧ GG (C.rr p) α (ptL idx) (G.pt x y) = 0 ∧
      (sg = 1 → 0 < VV α (ptL idx) (G.pt x y)) ∧ (sg = 0 → VV α (ptL idx) (G.pt x y) < 0) := by
  obtain ⟨_, _, _, _, _, _, _, H⟩ := ctxG hb hG hC hi ha hx hy
  exact H.endK_pt ht hsg hk hp
theorem outside_sound (ht : TabOK tab) (hb : b.OK G) (hG : G.OK) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) {a : ℕ} (h : outside tab b C idx a = true)
    {x y p : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 < GG (C.rr p) (tang a) (ptL idx) (G.pt x y) := by
  obtain ⟨_, _, _, _, _, _, _, H⟩ := ctxG hb hG hC hi ha hx hy
  exact H.outside_pt ht (pt_mem_Hex hG hx hy) h hp
theorem inside_sound (ht : TabOK tab) (hb : b.OK G) (hG : G.OK) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) {a : ℕ} (h : inside tab b C idx a = true)
    {x y p : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) : GG (C.rr p) (tang a) (ptL idx) (G.pt x y) ≤ 0 := by
  obtain ⟨_, _, _, _, _, _, _, H⟩ := ctxG hb hG hC hi ha hx hy
  exact H.inside_pt ht h hp
theorem side_sound (ht : TabOK tab) (hb : b.OK G) (hG : G.OK) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) {sg a : ℕ} (hsg : sg ≤ 1) (h : sideOK tab b C idx sg a = true)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : (sg = 1 → 0 < VV (tang a) (ptL idx) (G.pt x y)) ∧ (sg = 0 → VV (tang a) (ptL idx) (G.pt x y) < 0) := by
  obtain ⟨_, _, _, _, _, _, _, H⟩ := ctxG hb hG hC hi ha hx hy
  exact H.side_pt ht hsg h
/-- The circle misses the closed disk. -/
theorem noarc_sound (hb : b.OK G) (hG : G.OK) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) (h : noarc b C idx = true)
    {x y p : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (α : ℝ) : 0 < GG (C.rr p) α (ptL idx) (G.pt x y) := by
  obtain ⟨_, _, _, _, _, _, _, H⟩ := ctxG hb hG hC hi ha hx hy
  exact H.noarc_pt (pt_mem_Hex hG hx hy) h hp α
end SigmaFifteen.Num
