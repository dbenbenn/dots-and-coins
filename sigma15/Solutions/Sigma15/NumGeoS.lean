import Solutions.Sigma15.NumGeoT
import Solutions.Sigma15.NumSpec2
/-!
# The tests on a box, for a set of points with coordinates
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Pol

variable {tab : ℕ} {b : Box} {C : Cell} {S : Set (PQ × ℝ × ℝ)} {idx : ℕ}
theorem ctxS (hb : b.OKS S) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) :
    ∃ Px Py Pq rc rho i j, ∀ η x y, (η, x, y) ∈ S → Ctx b C idx η x y Px Py Pq rc rho i j :=
  ctx hb.pol hb.small (fun η x y h => ⟨(hb.pts η x y h).1, (hb.pts η x y h).2.1, (hb.pts η x y h).2.2.2.1.le⟩) hC hi ha
/-- **A regular end**: near the position of the hint there is an angle at which the circle crosses the boundary of the disk, outwards for `sg = 1`, inwards for `sg = 0`. -/
theorem endK_sound' (ht : TabOK tab) (hb : b.OKS S) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) {sg h : ℕ} (hsg : sg ≤ 1)
    (hk : 1 ≤ endK tab b C (ptX idx) (ptJ idx) (ptN idx) sg h) {η : PQ} {x y p : ℝ} (hη : (η, x, y) ∈ S) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ α, |α - rad (posE h x y p)| ≤ rad (endK tab b C (ptX idx) (ptJ idx) (ptN idx) sg h) ∧ GG (C.rr p) α (ptL idx) η = 0 ∧
      (sg = 1 → 0 < VV α (ptL idx) η) ∧ (sg = 0 → VV α (ptL idx) η < 0) := by
  obtain ⟨_, _, _, _, _, _, _, H⟩ := ctxS hb hC hi ha
  exact (H η x y hη).endK_pt ht hsg hk hp
theorem outside_sound' (ht : TabOK tab) (hb : b.OKS S) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) {a : ℕ} (h : outside tab b C idx a = true)
    {η : PQ} {x y p : ℝ} (hη : (η, x, y) ∈ S) (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 < GG (C.rr p) (tang a) (ptL idx) η := by
  obtain ⟨_, _, _, _, _, _, _, H⟩ := ctxS hb hC hi ha
  exact (H η x y hη).outside_pt ht (hb.pts η x y hη).2.2.2.2 h hp
theorem inside_sound' (ht : TabOK tab) (hb : b.OKS S) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) {a : ℕ} (h : inside tab b C idx a = true)
    {η : PQ} {x y p : ℝ} (hη : (η, x, y) ∈ S) (hp : p ∈ Set.Icc (0 : ℝ) 1) : GG (C.rr p) (tang a) (ptL idx) η ≤ 0 := by
  obtain ⟨_, _, _, _, _, _, _, H⟩ := ctxS hb hC hi ha
  exact (H η x y hη).inside_pt ht h hp
theorem side_sound' (ht : TabOK tab) (hb : b.OKS S) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) {sg a : ℕ} (hsg : sg ≤ 1) (h : sideOK tab b C idx sg a = true)
    {η : PQ} {x y : ℝ} (hη : (η, x, y) ∈ S) : (sg = 1 → 0 < VV (tang a) (ptL idx) η) ∧ (sg = 0 → VV (tang a) (ptL idx) η < 0) := by
  obtain ⟨_, _, _, _, _, _, _, H⟩ := ctxS hb hC hi ha
  exact (H η x y hη).side_pt ht hsg h
/-- The circle misses the closed disk. -/
theorem noarc_sound' (hb : b.OKS S) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) (h : noarc b C idx = true)
    {η : PQ} {x y p : ℝ} (hη : (η, x, y) ∈ S) (hp : p ∈ Set.Icc (0 : ℝ) 1) (α : ℝ) : 0 < GG (C.rr p) α (ptL idx) η := by
  obtain ⟨_, _, _, _, _, _, _, H⟩ := ctxS hb hC hi ha
  exact (H η x y hη).noarc_pt (hb.pts η x y hη).2.2.2.2 h hp α
end SigmaFifteen.Num
