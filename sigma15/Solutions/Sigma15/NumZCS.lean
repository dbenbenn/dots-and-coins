import Solutions.Sigma15.NumZS
import Solutions.Sigma15.NumGridS
/-!
# The integer checker: one bin on the first cell of distances (kernel definitions)
As `NumFinS` and `cellKN`, `cellKD` in `NumGridS`, with `region0` for the pieces.
-/
set_option autoImplicit false
namespace SigmaFifteen.Num

/-- hints of a piece on the first cell: the two ends of the arc, the bound `m / 2 ^ 20` of the points near an edge, how it is checked (`strip`: from the area, else from the box with the six hints `nb`) -/
structure Reg0H where
  hs : ℕ
  he : ℕ
  strip : Bool
  nb : ℕ
  m : ℕ
def nearN (C : Cell) (P : Piece) (h : Reg0H) : Bool := cond h.strip (Nat.ble 1 P.v0 && stripOK C P.uh P.v0 h.m) (nearOK P.b C h.nb h.m)
def nearM (C : Cell) (P : Piece) (h : Reg0H) : Bool := nearOK P.bM C h.nb h.m
/-- the strings of all pieces are fine; the list: box, weight, check of the points near an edge, hints -/
def pieces0OK (tab : ℕ) (C : Cell) (F : Fmt) : List (Box × ℕ × Bool × Reg0H) → Bool
  | [] => true
  | x :: L => x.2.2.1 && region0OK tab x.1 C F x.2.2.2.hs x.2.2.2.he x.2.2.2.m && s4OK F (region0 tab x.1 C F x.2.2.2.hs x.2.2.2.he x.2.2.2.m) && pieces0OK tab C F L
/-- the mixture; `e`: errors in units -/
def mix0 (tab : ℕ) (C : Cell) (F : Fmt) (e : ℕ) (L : List (Box × ℕ × Bool × Reg0H)) : S4 :=
  S4.mix F e (L.foldr (fun x t => S4.addw x.2.1 (region0 tab x.1 C F x.2.2.2.hs x.2.2.2.he x.2.2.2.m) t) S4.zero)
def cell0N (tab : ℕ) (C : Cell) (F : Fmt) (e : ℕ) (LL : List (Box × ℕ × Bool × Reg0H)) (LN : ℕ) : Bool :=
  pieces0OK tab C F LL && (fun s => s4OK F s && stOK F s LN F.n 0) (mix0 tab C F e LL) && Nat.blt LN (1 <<' (64 *' F.n)) && Nat.ble e (1 <<' 46)
def cell0DN (tab : ℕ) (C : Cell) (F : Fmt) (e : ℕ) (LL LM : List (Box × ℕ × Bool × Reg0H)) (LN LD : ℕ) : Bool :=
  pieces0OK tab C F LL && pieces0OK tab C F LM && (fun s m => s4OK F s && stOK F s LN F.n 0 && s4OK F m && (fun d => s4OK F d && stOK F d LD F.n 0) (S4.diff F m s))
    (mix0 tab C F e LL) (mix0 tab C F e LM) && Nat.blt LN (1 <<' (64 *' F.n)) && Nat.blt LD (1 <<' (64 *' F.n)) && Nat.ble e (1 <<' 46)
/-- **One bin on the first cell of distances**: `LN` stores the strings of `N`; `hs` the hints of the pieces -/
def cellKN0 (tab : ℕ) (n : ℕ) (C : Cell) (b : BinG) (hs : List Reg0H) (LN : ℕ) : Bool :=
  (fun F => cell0N tab C F (b.ew *' F.T /' 1073741824 +' 1) ((b.P.zip hs).map fun x => (x.1.b, x.1.w, nearN C x.1 x.2, x.2)) LN) (mkFmt n 128) && Nat.beq hs.length b.P.length &&
    S4.small (mkFmtS n 64) (S4.load (mkFmtS n 64) LN)
/-- the same with `LD`, the strings of `D`; `hm` the hints of the directions of the pieces -/
def cellKD0 (tab : ℕ) (n : ℕ) (C : Cell) (b : BinG) (hs hm : List Reg0H) (LN LD : ℕ) : Bool :=
  (fun F => cell0DN tab C F (b.ew *' F.T /' 1073741824 +' 1) ((b.P.zip hs).map fun x => (x.1.b, x.1.w, nearN C x.1 x.2, x.2))
      ((b.P.zip hm).map fun x => (x.1.bM, x.1.w, nearM C x.1 x.2, x.2)) LN LD) (mkFmt n 128) &&
    Nat.beq hs.length b.P.length && Nat.beq hm.length b.P.length && S4.small (mkFmtS n 64) (S4.load (mkFmtS n 64) LN) && S4.small (mkFmtS n 64) (S4.load (mkFmtS n 64) LD)
def cellRC0 (rc rho : ℕ) : Bool := Nat.ble rho 134217728 && Nat.ble rho rc && Nat.ble (rc +' rho) 16106127360
end SigmaFifteen.Num
