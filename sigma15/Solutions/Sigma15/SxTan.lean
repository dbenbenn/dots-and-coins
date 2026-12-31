import Solutions.Sigma15.SxTan4
/-!
# Up to 16384 tiles: the model of a tangent arc
Copy of `NumTan.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF
open SigmaFifteen.Num hiding sq
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule
/-- a coordinate of the box or its negative -/
def IsCoord (u : ℝ → ℝ → ℝ) : Prop := (u = fun x _ => x) ∨ (u = fun x _ => -x) ∨ (u = fun _ y => y) ∨ u = fun _ y => -y
/-- **A tangent arc**: the closed disk covers the angles (positions) `c - √τ` to `c + √τ`, none if `τ < 0`; `c` is the direction of the center in every case. -/
theorem tan_sound' {tab : ℕ} {b : Box} {C : Cell} {S : Set (PQ × ℝ × ℝ)} {idx a : ℕ} (ht : TabOK tab) (hb : b.OKS S) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true)
    (h : (tan tab b C idx a).ok = true) : ∃ u, IsCoord u ∧ ∀ η x y, (η, x, y) ∈ S → ∀ p ∈ Set.Icc (0 : ℝ) 1, ∃ c τ : ℝ, |c - (tan tab b C idx a).fc| ≤ (tan tab b C idx a).df ∧
      (∃ R : ℝ, 0 ≤ R ∧ η - ptL idx = circ R (rad c)) ∧
      |τ - ((1 - p) * (tan tab b C idx a).m0 + p * (tan tab b C idx a).m1 - (tan tab b C idx a).o + (tan tab b C idx a).P * u x y)| ≤ (tan tab b C idx a).e ∧
      τ < (TU / 4 : ℝ) ^ 2 ∧ ∀ α : ℝ, GG (C.rr p) (rad α) (ptL idx) η ≤ 0 ↔ ∃ m : ℤ, (α - c - m * TU) ^ 2 ≤ τ := by
  obtain ⟨Px, Py, Pq, rc, rho, i, j, H⟩ := ctxS hb hC hi ha
  obtain ⟨c, s, t1, t2, hc, hs, hc', hs'⟩ := trig ht a
  obtain ⟨u, hu, hE⟩ := ev_mean (Pol.pG rc rho (Pol.pT ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) rc rho Px Py) (Pol.cst 0) (Pol.pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py) (Pol.pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py))
  refine ⟨u, hu, fun η x y hη p hp => ?_⟩
  have H := H η x y hη
  obtain ⟨e1, e2⟩ := hE x y (2 * p - 1) H.hx H.hy (two_sub_one hp)
  exact Ctx.tan_pt H hc hs hc' hs' rfl (gP0_rep (N := ptN idx) H.Yx H.Yy H.NYx H.NYy H.X H.J t1 t2 H.R H.R2) (gU_rep H.NYx H.NYy H.X H.J t1 t2) (gV_rep H.NYx H.NYy H.X H.J t1 t2)
    (by simp only [tan]) h e1 hp e2
/-- **A tangent arc**: the closed disk covers the angles (positions) `c - √τ` to `c + √τ`, none if `τ < 0`. -/
theorem tan_sound {tab : ℕ} {b : Box} {C : Cell} {S : Set (PQ × ℝ × ℝ)} {idx a : ℕ} (ht : TabOK tab) (hb : b.OKS S) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true)
    (h : (tan tab b C idx a).ok = true) : ∃ u, IsCoord u ∧ ∀ η x y, (η, x, y) ∈ S → ∀ p ∈ Set.Icc (0 : ℝ) 1, ∃ c τ : ℝ, |c - (tan tab b C idx a).fc| ≤ (tan tab b C idx a).df ∧
      |τ - ((1 - p) * (tan tab b C idx a).m0 + p * (tan tab b C idx a).m1 - (tan tab b C idx a).o + (tan tab b C idx a).P * u x y)| ≤ (tan tab b C idx a).e ∧
      τ < (TU / 4 : ℝ) ^ 2 ∧ ∀ α : ℝ, GG (C.rr p) (rad α) (ptL idx) η ≤ 0 ↔ ∃ m : ℤ, (α - c - m * TU) ^ 2 ≤ τ := by
  obtain ⟨u, hu, h⟩ := tan_sound' ht hb hC hi ha h
  refine ⟨u, hu, fun η x y hη p hp => ?_⟩
  obtain ⟨c, τ, h1, -, h2⟩ := h η x y hη p hp
  exact ⟨c, τ, h1, h2⟩
end SigmaFifteen.NF
