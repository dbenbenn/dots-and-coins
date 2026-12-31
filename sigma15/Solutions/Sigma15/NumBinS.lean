import Solutions.Sigma15.NumEdgeS
import Solutions.Sigma15.NumTab
/-!
# The integer checker: a bin as a mixture of pieces (kernel definitions)

The bin: directions `[a0, a1)` in table angles, squared distances `[la / ld, lb / ld)`, cut by the hexagon. The pieces cover the directions from `m` on: edge pieces (from the level `la / ld` to the
edge) up to `m'`, full pieces from there on. What the bin has before `m` (a small triangle, if `m` is just after the direction in which the edge passes the level `la / ld`) is given up; `m = a0` if
nothing is given up. The edge pieces contain the small triangle above the level `lb / ld` before `m'` too much; `m' = m` if there are no edge pieces, `m' = a1` if there are no full pieces.

Levels, `1 / cos²` and its derivative have the scale `2 ^ 40`, areas the unit `1 / (√3 2 ^ 40)`.
-/
set_option autoImplicit false
namespace SigmaFifteen.Num

/-- a piece: box, box of the directions, bounds of the area, weight -/
structure Piece where
  edge : Bool
  uc : ℕ
  uh : ℕ
  la : ℕ
  lb : ℕ
  ld : ℕ
  b : Box
  bM : Box
  v0 : ℕ
  v1 : ℕ
  H : EdgeH
  w : ℕ
def Piece.chk (tab : ℕ) (P : Piece) : Bool :=
  cond P.edge (edgeChk tab P.b P.bM P.uc P.uh P.la P.ld P.v0 P.v1 P.H)
    (regChk tab P.uc P.uh P.la P.lb P.ld && boxChk tab P.b P.uc P.uh P.la P.lb P.ld && unitChk tab P.bM P.uc P.uh &&
      Nat.ble (P.v0 *' P.ld) ((P.lb -' P.la) *' P.uh *' (STEP -' 1)) && Nat.ble ((P.lb -' P.la) *' P.uh *' (STEP +' 1)) (P.v1 *' P.ld))

/-! ### The edge at a table entry `e` -/
/-- `1 / cos²` from below and from above -/
def secD (e : ℕ) : ℕ := (fun c => 79228162514264337593543950336 /' (c *' c)) (e %' 1073741824 -' 268435455)
def secU (e : ℕ) : ℕ := (fun c => 79228162514264337593543950336 /' (c *' c) +' 1) (e %' 1073741824 -' 268435457)
/-- the derivative `2 sin / cos³` -/
def slpD (e : ℕ) : ℕ := (fun c => ((e /' 1073741824 -' 268435457) <<' 97) /' (c *' c *' c)) (e %' 1073741824 -' 268435455)
def slpU (e : ℕ) : ℕ := (fun c => ((e /' 1073741824 -' 268435455) <<' 97) /' (c *' c *' c) +' 1) (e %' 1073741824 -' 268435457)
/-- the level `l / ld` -/
def levD (l ld : ℕ) : ℕ := (l <<' 40) /' ld
/-- the edge is below the level `l / ld` in the direction with the entry `e` -/
def below (e l ld : ℕ) : Bool := Nat.ble (secU e) (levD l ld)
/-- the last direction `≤ p` in which the edge is below the level, at least `a` (or `a` after so many steps) -/
def lastP (tab l ld a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => a
  | n + 1, p => cond (Nat.ble p a) a (cond (below (entry tab p) l ld) p (lastP tab l ld a n (p -' 1)))
/-- area of the triangle over `n` units: `d` height at the end, `d'` at the start, `k` derivative at the start / at the end; `2199023255552 = 2 ^ 41` -/
def triU (k d d' n : ℕ) : ℕ := cond (Nat.ble 1 k) ((d *' d -' d' *' d') /' (4 *' k) +' 1) (d *' (n *' (STEP +' 1)) /' 2199023255552 +' 1)
def triD (k d d' : ℕ) : ℕ := (d *' d -' d' *' d') /' (4 *' k)
/-- The part of the bin above the level `l / ld` with the directions `[a, q)`, from above; from below as long as the edge is under the upper level. -/
def gapU (tab a q l ld : ℕ) : ℕ := cond (Nat.beq q a) 0
  ((fun p => (fun e e' lv => triU (slpD e') (secU e -' lv) (secD e' -' (lv +' 1)) (q -' p)) (entry tab q) (entry tab p) (levD l ld)) (lastP tab l ld a 16 (q -' 1)))
def gapD (tab a q l ld : ℕ) : ℕ := cond (Nat.beq q a) 0
  ((fun p => (fun e e' lv => triD (slpU e) (secD e -' (lv +' 1)) (secU e' -' lv)) (entry tab q) (entry tab p) (levD l ld)) (lastP tab l ld a 16 (q -' 1)))

/-- the pieces are adjacent, start in the direction `p` and end in `a1` -/
def adjOK (a1 la lb ld t : ℕ) : List Piece → ℕ → Bool
  | [], p => Nat.beq p a1
  | P :: L, p => Nat.beq P.uc (p +' P.uh) && Nat.beq P.la la && Nat.beq P.ld ld && cond P.edge (Nat.ble (P.uc +' P.uh) t) (Nat.beq P.lb lb && Nat.ble t p) && adjOK a1 la lb ld t L (P.uc +' P.uh)
def chkAll (tab : ℕ) : List Piece → Bool
  | [] => true
  | P :: L => P.chk tab && chkAll tab L
def sumG (f : Piece → ℕ) : List Piece → ℕ
  | [] => 0
  | P :: L => f P +' sumG f L
/-- areas: `G0 ≤ given up ≤ G1`, `X0 ≤ too much ≤ X1` -/
def areaOK (L : List Piece) (V0 V1 G0 G1 X0 X1 : ℕ) : Bool :=
  Nat.ble 1 V0 && Nat.ble (V0 +' X1) (sumG Piece.v0 L +' G0) && Nat.ble (sumG Piece.v1 L +' G1) (V1 +' X0)
/-- the mixture: `W` the sum of the weights, `N` the excess of the weights over the areas -/
def mixOK (L : List Piece) (ew V0 V1 X1 : ℕ) : Bool :=
  (fun W N => Nat.ble W 65536 && Nat.ble (1073741824 *' X1 *' V1 +' 16384 *' N *' V0 +' 16384 *' (65536 -' W) *' (V0 *' V1)) (ew *' (V0 *' V1)))
    (sumG Piece.w L) (sumG (fun P => P.w *' V1 -' 65536 *' P.v0) L)
/-- **The check of the pieces of a bin**: `ew / 2 ^ 30` bounds the errors of the weights and the parts given up, `V0`, `V1` the area (unit `1 / (√3 2 ^ 40)`). -/
def binGeo (tab a0 a1 la lb ld m m' : ℕ) (L : List Piece) (ew V0 V1 : ℕ) : Bool :=
  Nat.ble a0 m && Nat.ble m m' && Nat.ble m' a1 && Nat.ble a1 256 && Nat.ble 1 ld && Nat.ble ld la && Nat.ble la lb && Nat.ble (3 *' lb) (4 *' ld) &&
  adjOK a1 la lb ld m' L m &&
  (fun G0 G1 X0 X1 => areaOK L V0 V1 G0 G1 X0 X1 && mixOK L ew V0 V1 X1)
    (cond (below (entry tab m) lb ld) (gapD tab a0 m la ld) 0) (gapU tab a0 m la ld) (gapD tab m m' lb ld) (gapU tab m m' lb ld) &&
  chkAll tab L
end SigmaFifteen.Num
