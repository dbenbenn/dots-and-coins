import Solutions.Sigma15.NumU
import Solutions.Sigma15.NumX
import Mathlib.Algebra.Order.Group.Unbundled.Int
/-!
# The integer checker: the first cell of distances (kernel definitions)

For distances `r ≤ 1 / 16`, down to and including `0`, one region has
* the arc of the disk at the origin: its ends satisfy `r - 2 y e(α) = 0`, that is `G = 0` divided by `r`. The test uses the polynomial of the distance `1` (`G = 1 - 2 y e(α)` there) and adds `r - 1`;
* the six neighbors: they have arcs only for points within `0.675 r` of an edge of the hexagon. The measure of these points is charged to every lane.
-/
set_option autoImplicit false
namespace SigmaFifteen.Num

/-- the cell at the distance `1` -/
def C1 : Cell := mkCell 268435456 1
/-- `r - 2 y e(a + θ)`, scale `2 ^ 140`; the index `8256` is the origin -/
def gP1 (b : Box) (C : Cell) (c s θ : ℕ) : ℕ := (gP b C1 (ptX 8256) (ptJ 8256) (ptN 8256) c s θ +' C.R <<' 112 +' neg (1 <<' 140)) %' PM
/-- as `endK`, for the disk at the origin and the function `r - 2 y e(α)` -/
def endK0 (tab : ℕ) (b : Box) (C : Cell) (sg h : ℕ) : ℕ :=
  (fun e => (fun g => devK 268435456 C1.Rp (g +' errG b C1 (thT h) (g +' 268435456) +' 5) (slope b C1 sg (thT h) (bias (gV b (ptX 8256) (ptJ 8256) (cosR e) (sinR e)))) (thT h >>' 19 +' 2))
    (absG (bias (gP1 b C (cosR e) (sinR e) (thP h))))) (entry tab (h %' 8192))

/-! ### Neighbors -/
/-- the origin's neighbors `± (2, 0)`, `± (1, √3)`, `± (-1, √3)` -/
def nbI : List ℕ := [8257, 8255, 8384, 8128, 8383, 8129]
/-- `|l|² - 2 l y`, scale `2 ^ 56` -/
def gL (b : Box) (idx : ℕ) : ℕ := ((ptN idx) <<' 56 +' neg (((ptX idx *' b.Yx +' ptJ idx *' b.Yy) <<' 1) %' PM)) %' PM
def coZ (z k : ℕ) : ℤ := (lane z k : ℤ) - (c0 : ℤ)
/-- The polynomial with the coefficients `c, cx, …` exceeds `L` if `1 + σ x > m / 2 ^ 19`: it is at least `A + B w + D w²`, `w = 1 + σ x`, and this is at least its value at `w = m / 2 ^ 19` or at `2`. -/
def farT (L : ℕ) (c cx cy cxx cxy cyy σ : ℤ) (m : ℕ) : Bool :=
  (fun A B D : ℤ => decide ((L : ℤ) * 2 ^ 38 < A * 2 ^ 38 + B * m * 2 ^ 19 + D * m ^ 2) &&
      ((decide (D ≤ 0) && decide ((L : ℤ) < A + 2 * B + 4 * D)) || (decide (0 ≤ D) && decide (0 ≤ B * 2 ^ 19 + 2 * D * m))))
    (c - σ * cx + cxx - |cy - σ * cxy| - |cyy|) (σ * cx - 2 * cxx - |cxy|) cxx
/-- the hint of a neighbor: bit 0: the coordinate, bit 1: its sign, then `m` (`2 ^ 20`: everything is charged) -/
def nbOK (b : Box) (C : Cell) (idx h : ℕ) : Bool :=
  (fun L z σ m => Nat.ble 1048576 m || cond (Nat.beq (h %' 2) 0) (farT L (coZ z 0) (coZ z 7) (coZ z 8) (coZ z 14) (coZ z 15) (coZ z 16) σ m)
      (farT L (coZ z 0) (coZ z 8) (coZ z 7) (coZ z 16) (coZ z 15) (coZ z 14) σ m))
    (((27 *' C.rp) /' 10 +' 4 *' b.eY +' 5) <<' 28) (bias (gL b idx)) (cond (Nat.beq ((h /' 2) %' 2) 0) 1 (-1)) (h /' 4)
def nbsOK (b : Box) (C : Cell) (H : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | idx :: L, k => nbOK b C idx (rf H (24 *' k) 24) && nbsOK b C H L (k +' 1)
def nbSum (H : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => nbSum H n +' rf H (24 *' n) 24 /' 4
/-- **At most `m / 2 ^ 20` of the points are near an edge**, from the box; `H`: six hints of 24 bits. -/
def nearOK (b : Box) (C : Cell) (H m : ℕ) : Bool := nbsOK b C H nbI 0 && Nat.ble (nbSum H 6) m
/-- The same for a piece with directions of width `2 uh` and area at least `v0` (unit `1 / (√3 2 ^ 40)`), from the area of the strip along the edge. -/
def stripOK (C : Cell) (uh v0 m : ℕ) : Bool := Nat.ble (9 *' C.rp *' uh *' (STEP +' 1)) (1280 *' v0 *' m)

/-! ### The strings -/
/-- deposits of the arc of the origin; `hs`, `he`: hints of its start and end -/
def acc0 (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (hs he : ℕ) : Acc := uend F false he (endK0 tab b C 1 he) (uend F true hs (endK0 tab b C 0 hs) Acc.zero)
/-- the charge in units -/
def chg0 (F : Fmt) (m : ℕ) : ℕ := cdiv (F.T *' m) 1048576
def region0OK (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (hs he m : ℕ) : Bool :=
  (fun ks ke => (fun ps pe => endOK hs ks && endOK he ke && Nat.ble ps.hi pe.lo && Nat.blt pe.hi (ps.lo +' TU) && Nat.blt pe.hi 17592186044416)
      (endP hs ks) (endP he ke)) (endK0 tab b C 0 hs) (endK0 tab b C 1 he) &&
    (fun A => Nat.beq (A.Rp +' (A.Rm -' A.Rp) /' (1 <<' F.w -' 1) *' (1 <<' F.w -' 1)) A.Rm && s4OK F (finish F A)) (acc0 tab b C F hs he) &&
    Nat.ble C.rp 16777216 && Nat.ble (chg0 F m) 140737488355328
/-- The four strings of one region; `m / 2 ^ 20` of the points may be near an edge. -/
def region0 (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (hs he m : ℕ) : S4 := S4.mix F (chg0 F m) (S4.addw 65536 (finish F (acc0 tab b C F hs he)) S4.zero)
end SigmaFifteen.Num
