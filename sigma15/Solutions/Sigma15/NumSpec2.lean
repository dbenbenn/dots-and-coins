import Solutions.Sigma15.NumSpec
import Solutions.Sigma15.NumU
import Solutions.Sigma15.NumX
import Solutions.Sigma15.NumGeo7
/-!
# The integer checker, second round: what the parts have to prove

The region is replaced by a set of triples (point, coordinates `x`, `y`), so that the same tests serve full regions, regions cut by the hexagon, and the
directions alone (`M`: points of the unit circle).
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

/-- The numbers `b` describe the points: `(η, x, y) ∈ S` is a point with its coordinates in the box. -/
structure Box.OKS (b : Box) (S : Set (PQ × ℝ × ℝ)) : Prop where
  pol : ∃ Px Py Pq : Pol, Rep b.Yx Px ∧ Rep b.Yy Py ∧ Rep b.NYx (-Px) ∧ Rep b.NYy (-Py) ∧ Rep b.Q Pq ∧
    Px.Bd (2 ^ 29) ∧ Py.Bd (2 ^ 29) ∧ Pq.Bd (2 ^ 29) ∧
    Px.s1 + Py.s1 ≤ b.a1 ∧ Px.s2 + Py.s2 ≤ b.a2 ∧ Pq.s2 ≤ b.q2 ∧
    ∀ η x y, (η, x, y) ∈ S → ∀ z : ℝ,
      (η.1 - Px.ev x y z / 2 ^ 28) ^ 2 + (√3 * η.2 - Py.ev x y z / 2 ^ 28) ^ 2 ≤ ((b.eY : ℝ) / 2 ^ 28) ^ 2 ∧ |√(nsq η) - Pq.ev x y z / 2 ^ 28| ≤ (b.eq : ℝ) / 2 ^ 28
  small : b.a1 ≤ 2 ^ 27 ∧ b.a2 ≤ 2 ^ 26 ∧ b.eY ≤ 2 ^ 24 ∧ b.q2 ≤ 2 ^ 26 ∧ b.eq ≤ 2 ^ 24
  pts : ∀ η x y, (η, x, y) ∈ S → |x| ≤ 1 ∧ |y| ≤ 1 ∧ 1 ≤ nsq η ∧ nsq η < 4 / 3 ∧ η ∈ Hex

/-- a random point `E` with uniform coordinates `φ` -/
structure Law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Set (PQ × ℝ × ℝ)) (E : Ω → PQ) (φ : Ω → ℝ × ℝ) : Prop where
  meas : Measurable E
  law : MeasurePreserving φ μ U
  mem : ∀ᵐ ω ∂μ, (E ω, (φ ω).1, (φ ω).2) ∈ S

/-- the triples of a full region -/
def Reg.S (G : Reg) : Set (PQ × ℝ × ℝ) := {t | |t.2.1| ≤ 1 ∧ |t.2.2| ≤ 1 ∧ t.1 = G.pt t.2.1 t.2.2}
theorem Box.OK.oks {b : Box} {G : Reg} (h : b.OK G) (hG : G.OK) : b.OKS G.S := by
  obtain ⟨Px, Py, Pq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h.pol
  refine ⟨⟨Px, Py, Pq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩, h.small, ?_⟩
  · rintro η x y ⟨hx, hy, he⟩; dsimp only at hx hy he; subst he; intro z; exact h12 x y z hx hy
  · rintro η x y ⟨hx, hy, he⟩; dsimp only at hx hy he; subst he
    have a := abs_le.1 hy
    have := hG.lo; have := hG.lohi; have := hG.hi
    have e : nsq (G.pt x y) = (G.lo + G.hi) / 2 + (G.hi - G.lo) / 2 * y := by
      rw [Reg.pt, SectorAux.nsq_circ, Real.sq_sqrt (by nlinarith)]
    rw [e]; exact ⟨hx, hy, by nlinarith, by nlinarith, pt_mem_Hex hG hx hy⟩

/-- digits of `N` for the random point `E` -/
def dN {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) (E : Ω → PQ) (r : ℝ) (i : ℤ) : ℝ := dig μ n (fun t ω => fN (circ r (2 * Real.pi * t)) (E ω)) i
/-- a stored format -/
structure Fmt.OKs (F : Fmt) : Prop where
  n64 : 64 ≤ F.n
  n1536 : F.n ≤ 1536
  is : F = mkFmtS F.n 64
end SigmaFifteen.Num
