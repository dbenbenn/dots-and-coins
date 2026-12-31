import Solutions.Sigma15.SxPCell
import Solutions.Sigma15.PrDefS
/-!
# The string program for up to 16384 tiles: strings of a bin, of a cell

`strN`, `strD`: the strings of `N` and of `D = M - N` of a bin with its pieces (weights `w / 2 ^ 16`), as arrays `Pr.Fs` in units of `1 / 4096`.
-/
set_option autoImplicit false
namespace SigmaFifteen.Sx
open Pr (tab gi Fs)

/-- `s[i] =` sum of the entries `f` of the tiles after `i`; `k` tiles are left, `c` is the sum so far -/
def sufGo (X : Array Nat) (f : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, s => s
  | k + 1, c, s => sufGo X f k (c + X[12 * k + f]!) (s.set! k c)
def suf (n : Nat) (X : Array Nat) (f : Nat) : Array Nat := sufGo X f n 0 (Array.replicate n 0)
/-- `⌈x / S⌉` -/
@[inline] def cdN (x S : Nat) : Nat := (x + (S - 1)) / S
@[inline] def dst (x y : Nat) : Nat := if x ≤ y then y - x else x - y
/-- the digits of the tiles at the distance `e`, units `1 / (4096 S)`, `S = 16 T`, plus two tiles; `0` if this is negative -/
def digs (n T : Nat) (sg : Bool) (X p q : Array Nat) (e : Nat) : Array Nat :=
  tab n fun i => let j := (i + (n - 1)) % n
    let a := X[12 * i + e]! + X[12 * j + 4 + e]! + X[12 * i + 6 + e]! + T * (p[i]! + X[12 * n]!)
    let b := X[12 * i + 2 + e]! + X[12 * j + 6 + e]! + X[12 * i + 4 + e]! + T * (q[i]! + X[12 * n + 1]!)
    if sg = true then a + 131072 * T - b else b + 131072 * T - a
/-- **The strings from the accumulators**: rounded to `1 / 4096`; `ew`, `et` the errors of the weights, units `2 ^ (- 30)`; `sg = false`: the negative of the array -/
def fin (n T : Nat) (sg : Bool) (ew et : Nat) (X : Array Nat) : Fs × Bool :=
  let S := 16 * T
  let p := suf n X 10; let q := suf n X 11
  let y0 := digs n T sg X p q 0; let y1 := digs n T sg X p q 1
  let q0 := tab n fun i => (y0[i]! + 8 * T) / S; let q1 := tab n fun i => (y1[i]! + 8 * T) / S
  let dl := tab n fun i => cdN X[12 * i + 8]! S
  let sc := S / 262144 + 1
  let rs := tab n fun i =>
    let r := X[12 * i + 9]! + max (dst y0[i]! (S * q0[i]!)) (dst y1[i]! (S * q1[i]!))
    let u := dl[i]! + dl[(i + (n - 1)) % n]! + cdN r S
    let h := min (max q0[i]! q1[i]! + u - 8192) (12288 + u - min q0[i]! q1[i]!)
    let x := min (ew * 4096) (et * h)
    if x = 0 then cdN r S else cdN (r + (x / 4096 + 1) * sc) S
  (⟨tab n fun i => ((q0[i]! : Nat) : Int) - 8192, tab n fun i => ((q1[i]! : Nat) : Int) - 8192, tab n fun i => ((dl[i]! : Nat) : Int), tab n fun i => ((rs[i]! : Nat) : Int)⟩,
    (List.range n).all fun i => decide (0 < y0[i]!) && decide (0 < y1[i]!))
/-- a piece: its box, the box of its directions, its weight -/
structure Pb where
  b : Num.Box
  bM : Num.Box
  w : Nat
/-- a bin with its pieces, the errors of the weights in units `2 ^ (- 30)` -/
structure Bb where
  k : Nat × Nat
  P : List Pb
  ew : Nat
  et : Nat
/-- what does not change in a cell -/
structure Ctx where
  tab : Nat
  tb : Tb
  C : Num.Cell
  cd : Cd
  n : Nat
  T : Nat
/-- `f` for all pieces, one after the other -/
def addG (f : Pb → Array Nat → Array Nat × Bool) : List Pb → Array Nat → Array Nat × Bool
  | [], A => (A, true)
  | P :: L, A => match f P A with
    | (A, true) => addG f L A
    | (A, false) => (A, false)
/-- `f B`, refused without a box -/
@[inline] def onB (o : Option Bx) (A : Array Nat) (f : Bx → Array Nat × Bool) : Array Nat × Bool :=
  match o with
  | some B => f B
  | none => (A, false)
/-- the region of a piece, with its weight; `M`: the directions of the piece, else the piece -/
def regP (K : Ctx) (M sg : Bool) (P : Pb) (A : Array Nat) : Array Nat × Bool :=
  onB (Bx.of (if M then P.bM else P.b)) A fun B => reg K.tab K.tb K.cd (Bd.of B K.C) K.n K.T P.w sg (TU / 64) A
/-- `f`: the pieces for `N`, `g`: those for `D`, then the finishing steps -/
def binG (f g : Array Nat → Array Nat × Bool) (fn fd : Array Nat → Fs × Bool) (d : Bool) (Z : Array Nat) : Option (List Fs) :=
  match f Z with
  | (_, false) => none
  | (A, true) =>
    match fn A with
    | (_, false) => none
    | (FN, true) =>
      if d then match g A with
        | (_, false) => none
        | (A, true) => match fd A with
          | (_, false) => none
          | (FD, true) => some [FN, FD]
      else some [FN]
/-- **The strings of a bin**: `N`, then `D` if it is wanted -/
def strB (K : Ctx) (b : Bb) (d : Bool) : Option (List Fs) :=
  binG (addG (regP K false true) b.P) (addG (regP K true false) b.P) (fin K.n K.T true b.ew b.et) (fin K.n K.T false b.ew b.et) d (Array.replicate (12 * K.n + 2) 0)
def strBs (K : Ctx) : List (Bb × Bool) → Option (List Fs)
  | [] => some []
  | b :: L => match strB K b.1 b.2 with
    | none => none
    | some X => match strBs K L with
      | none => none
      | some Y => some (X ++ Y)
/-- the keys of these strings -/
def keysB : List (Bb × Bool) → List ((Nat × Nat) × Fin 2)
  | [] => []
  | b :: L => (if b.2 then [(b.1.k, 1), (b.1.k, 0)] else [(b.1.k, 1)]) ++ keysB L
/-- **All strings of a cell of distances**, `n` tiles -/
def strC (tab : Nat) (tb : Tb) (n : Nat) (C : Num.Cell) (L : List (Bb × Bool)) : Option (Array Fs) :=
  if 64 ≤ n ∧ n ≤ 16384 ∧ TU / n * n = TU then match Cd.of C with
    | some cd => (strBs ⟨tab, tb, C, cd, n, TU / n⟩ L).map List.toArray
    | none => none
  else none
end SigmaFifteen.Sx
