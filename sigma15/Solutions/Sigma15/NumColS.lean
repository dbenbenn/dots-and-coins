import Solutions.Sigma15.NumBin
/-!
# The integer checker: a bin as an exact union of pieces in columns (kernel definitions)

The bin: directions `[a0, a1)` in table angles, squared distances `[la / ld, lb / ld)`, cut by the hexagon. It is the disjoint union of pieces in columns of directions `[p, q)` from left to right,
every column a stack of levels from `la` up. The pieces: full (`kind = 0`), from a level up to the edge (`kind = 1`), or everything the bin has in the column between two levels (`kind = 2`), of which only
a small box and the area are known. Before the first column the edge is below `la`. Nothing is given up and nothing is too much; the weights are the areas.
-/
set_option autoImplicit false
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

/-- a piece: levels `[la / ld, lb / ld)` with `ld` of the bin, box, box of the directions, bounds of the area, weight -/
structure Pc where
  (kind uc uh la lb : ℕ)
  (b bM : Box)
  (v0 v1 : ℕ)
  H : EdgeH
  w : ℕ
noncomputable def Pc.R (ld : ℕ) (P : Pc) : Set PQ := if P.kind = 1 then edgeR P.uc P.uh P.la ld else binR (P.uc - P.uh) (P.uc + P.uh) P.la P.lb ld

/-- The box `b` describes the point `E0 y` for a random `y` of `R` (on some probability space with uniform coordinates; for a piece of kind 2 the coordinates have nothing to do with the point). -/
def LawOK (R : Set PQ) (E0 : PQ → PQ) (b : Box) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (E : Ω → PQ) (φ : Ω → ℝ × ℝ) (S : Set (PQ × ℝ × ℝ)), IsProbabilityMeasure μ ∧ Law μ S E φ ∧ b.OKS S ∧ μ.map E = (nu R).map E0

/-! ### Kernel checks -/
/-- the piece as a piece of `NumBinS.lean` (kinds 0 and 1) -/
def Pc.toP (ld : ℕ) (P : Pc) : Piece := ⟨Nat.beq P.kind 1, P.uc, P.uh, P.la, P.lb, ld, P.b, P.bM, P.v0, P.v1, P.H, P.w⟩
/-- Area of the hexagon above the level `l / ld` between the directions `p < q = p + 2 uh`, from below and from above. If the edge is above the level from `p` on, it is `(tan q - tan p - (l / ld) (q - p)) / 2`. -/
def abD (tab p q uh l ld : ℕ) : ℕ := cond (cond (Nat.ble l ld) true (Nat.ble (levD l ld +' 1) (secD (entry tab p))))
  (tnD (entry tab q) -' (tnU (entry tab p) +' uh *' (STEP +' 1) *' l /' ld +' 1)) (gapD tab p q l ld)
def abU (tab p q uh l ld : ℕ) : ℕ := cond (cond (Nat.ble l ld) true (Nat.ble (levD l ld +' 1) (secD (entry tab p))))
  (tnU (entry tab q) -' (tnD (entry tab p) +' uh *' (STEP -' 1) *' l /' ld)) (gapU tab p q l ld)
/-- A box with constant polynomials: the center has the direction of the table entry `e` and the distance `Q0 = ceP Q 0`, up to 3 units; all points with distances `Q0 ± eq` and
directions up to `uh` table angles away are in it. -/
def cstBox (b : Box) (e uh : ℕ) : Bool :=
  (fun X Y Q => frmE b X Y Q && Nat.beq (b.a1 +' b.a2 +' b.q2) 0 && Nat.beq (ceN X 0 +' ceN Y 0 +' ceN Q 0 +' lin1 Q) 0 && Nat.ble (ceP Q 0) 536870912 &&
    (fun x y r => Nat.ble 268435456 (e %' 1073741824) && Nat.ble 268435456 (e /' 1073741824) &&
      Nat.ble (adist (x *' 268435456) (r *' (e %' 1073741824 -' 268435456)) +' r) 536870912 && Nat.ble (adist (y *' 268435456) (r *' (e /' 1073741824 -' 268435456)) +' r) 536870912 &&
      Nat.ble 3 b.eY &&
      (fun t d => Nat.ble (b.eq *' b.eq *' U80 +' r *' (r +' b.eq) *' (t *' t)) (d *' d *' U80)) (uh *' (STEP +' 1)) (b.eY -' 3)) (ceP X 0) (ceP Y 0) (ceP Q 0))
    (bias b.Yx) (bias b.Yy) (bias b.Q)
/-- the distances: `Q0 - eq` below `√(la / ld)`; `Q0 + eq` above `√(lb / ld)`, or above the edge in the last direction (entry `e1`) -/
def radOK (b : Box) (e1 la lb ld : ℕ) : Bool :=
  (fun r => (fun r0 r1 => Nat.ble (r0 *' r0 *' ld) (la <<' 56) && cond (Nat.ble (lb <<' 56) (r1 *' r1 *' ld)) true (Nat.ble (secU e1 *' 65536) (r1 *' r1))) (r -' b.eq) (r +' b.eq)) (ceP (bias b.Q) 0)
/-- a piece of which only a small box and the area are known -/
def blobChk (tab : ℕ) (b bM : Box) (uc uh la lb ld v0 v1 : ℕ) : Bool :=
  Nat.ble 1 uh && Nat.ble uh uc && Nat.ble (uc +' uh) 256 && Nat.ble 1 ld && Nat.ble ld la && Nat.ble la lb && Nat.ble (3 *' lb) (4 *' ld) && Nat.ble 1 v0 &&
  Nat.ble (v0 +' abU tab (uc -' uh) (uc +' uh) uh lb ld) (abD tab (uc -' uh) (uc +' uh) uh la ld) && Nat.ble (abU tab (uc -' uh) (uc +' uh) uh la ld) (v1 +' abD tab (uc -' uh) (uc +' uh) uh lb ld) &&
  cstBox b (entry tab uc) uh && radOK b (entry tab (uc +' uh)) la lb ld && cstBox bM (entry tab uc) uh && Nat.beq (ceP (bias bM.Q) 0) 268435456
def Pc.chk (tab ld : ℕ) (P : Pc) : Bool := cond (Nat.beq P.kind 2) (blobChk tab P.b P.bM P.uc P.uh P.la P.lb ld P.v0 P.v1) (Nat.ble P.kind 1 && (P.toP ld).chk tab)
def pcAll (tab ld : ℕ) : List Pc → Bool
  | [] => true
  | P :: L => P.chk tab ld && pcAll tab ld L
/-- The pieces fill the columns. State: the column `[p, q)` is filled up to the level `l`, everything after `q` is missing (`p = q`: a new column starts). -/
def colOK (tab a1 la lb ld : ℕ) : List Pc → ℕ → ℕ → ℕ → Bool
  | [], p, q, _ => Nat.beq p q && Nat.beq q a1
  | P :: L, p, q, l => Nat.beq P.uc (p +' P.uh) && cond (Nat.beq p q) (Nat.beq P.la la) (Nat.beq P.la l && Nat.beq (P.uc +' P.uh) q) &&
    cond (Nat.beq P.kind 1) (cond (Nat.beq (3 *' lb) (4 *' ld)) true (below (entry tab (P.uc +' P.uh)) lb ld) && colOK tab a1 la lb ld L (P.uc +' P.uh) (P.uc +' P.uh) la)
      (Nat.ble P.la P.lb && Nat.ble P.lb lb && cond (Nat.beq P.lb lb) (colOK tab a1 la lb ld L (P.uc +' P.uh) (P.uc +' P.uh) la) (colOK tab a1 la lb ld L p (P.uc +' P.uh) P.lb))
def sumP (f : Pc → ℕ) : List Pc → ℕ
  | [] => 0
  | P :: L => f P +' sumP f L
/-- the first direction -/
def fstP : List Pc → ℕ
  | [] => 0
  | P :: _ => P.uc -' P.uh
/-- every weight is within `et / 2 ^ 30` (relative) of the true weight, which is between `v0 / V1` and `v1 / V0` -/
def relOK (et V0 V1 : ℕ) : List Pc → Bool
  | [] => true
  | P :: L => Nat.ble (P.v1 *' 70368744177664) ((1073741824 +' et) *' P.w *' V0) && Nat.ble ((1073741824 -' et) *' P.w *' V1) (P.v0 *' 70368744177664) && relOK et V0 V1 L
/-- **The check of a bin as a union of pieces**: `ew / 2 ^ 30` bounds the error of the weights in total variation, `et / 2 ^ 30` the relative error of every weight, `V0`, `V1` the area
(unit `1 / (√3 2 ^ 40)`). -/
def colGeo (tab a0 a1 la lb ld : ℕ) (L : List Pc) (ew et V0 V1 : ℕ) : Bool :=
  Nat.ble a1 256 && Nat.ble 1 ld && Nat.ble ld la && Nat.ble la lb && Nat.ble (3 *' lb) (4 *' ld) &&
  (fun p => Nat.ble a0 p && cond (Nat.beq p a0) true (below (entry tab p) la ld) && colOK tab a1 la lb ld L p p la) (fstP L) &&
  Nat.ble 1 V0 && Nat.ble V0 (sumP Pc.v0 L) && Nat.ble (sumP Pc.v1 L) V1 && Nat.beq (sumP Pc.w L) 65536 &&
  Nat.ble (16384 *' sumP (fun P => P.w *' V1 -' 65536 *' P.v0) L) (ew *' V1) && relOK et V0 V1 L && pcAll tab ld L
end SigmaFifteen.Num
