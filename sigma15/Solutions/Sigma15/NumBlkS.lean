import Solutions.Sigma15.NumGridS
/-!
# The integer checker: all pairs of cells inside one cell of the table `T` (`CHECKER.md`, 7)
`T` is bilinear on a rectangle `[R, R + 256 u] × [S, S + 256 v]` of distances (unit `2 ^ (- 28)`), given by packed numbers at the four corners. The cells of distances that cover its sides begin and end at multiples of
`u` and `v`; the table of a pair of cells is interpolated by the kernel, nothing is stored per pair.
-/
set_option autoImplicit false
namespace SigmaFifteen.Num

/-- a cell of distances inside a side of the rectangle: from `a / 256` to `b / 256`, with its strings -/
structure BC where
  (C : Cell)
  (a b : ℕ)
  S : List ℕ
/-- the ends of the cell are where they should be -/
def BC.at (R u : ℕ) (c : BC) : Bool := Nat.beq c.C.rl (R +' c.a *' u) && Nat.beq c.C.rp (R +' c.b *' u) && Nat.blt c.a c.b
/-- the cells of the list cover the part from `a` to `256` -/
def covB : List BC → ℕ → Bool
  | [], a => Nat.ble 256 a
  | c :: L, a => Nat.ble c.a a && covB L c.b
/-- the side of a rectangle -/
def sideB (R u : ℕ) (L : List BC) : Bool := covB L 0 && L.all (BC.at R u)
/-- interpolation between two packed tables, `256` times -/
def lin2 (a x y : ℕ) : ℕ := (256 -' a) *' x +' a *' y
/-- all lanes are below `2 ^ 46` -/
def tabBV (F : Fmt) (t : ℕ) : Bool := Nat.blt t (1 <<' (64 *' F.n)) && Nat.beq ((t >>' 46) &' (262143 *' F.J)) 0
/-- **The check of a rectangle**: `V` the table at the corners, unit `2 ^ 16` times that of `pairG` -/
def blockG (F : Fmt) (k : ℕ) (Cs : List (Coef × ℕ × ℕ)) (o : ℕ) (X Y : List BC) (V00 V01 V10 V11 : ℕ) : Bool :=
  tabBV F V00 && tabBV F V01 && tabBV F V10 && tabBV F V11 && X.all fun x => Y.all fun y =>
    pairG F k Cs o x.S y.S (lin2 y.a (lin2 x.a V00 V10) (lin2 x.a V01 V11)) (lin2 y.b (lin2 x.a V00 V10) (lin2 x.a V01 V11))
      (lin2 y.a (lin2 x.b V00 V10) (lin2 x.b V01 V11)) (lin2 y.b (lin2 x.b V00 V10) (lin2 x.b V01 V11))
end SigmaFifteen.Num
