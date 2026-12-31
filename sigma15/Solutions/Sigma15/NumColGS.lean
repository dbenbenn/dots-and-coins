import Solutions.Sigma15.NumGridS
import Solutions.Sigma15.NumColS
import Solutions.Sigma15.NumSharpS
/-!
# The integer checker: the grid layer for bins that are exact unions of pieces (kernel definitions)
-/
set_option autoImplicit false
namespace SigmaFifteen.Num

/-- a bin `(l, j)` with its pieces; levels of the pieces over `4096 ld` -/
structure BinC where
  (l j : ℕ)
  P : List Pc
  (ew et V0 V1 : ℕ)
def BinC.chk (tab : ℕ) (g : GridD) (b : BinC) : Bool :=
  colGeo tab (g.w *' b.j) (g.w *' (b.j +' 1)) (4096 *' (g.ld +' b.l)) (4096 *' (g.ld +' b.l +' 1)) (4096 *' g.ld) b.P b.ew b.et b.V0 b.V1
/-- **One bin on one cell of distances**: `LN` stores the strings of `N`; `hs` the hints of the pieces -/
def cellCN (tab : ℕ) (n : ℕ) (C : Cell) (AN : ℕ) (b : BinC) (hs : List RegH) (LN : ℕ) : Bool :=
  (fun F => cellNs tab C F AN (b.ew *' F.T /' 1073741824 +' 1) b.et ((b.P.zip hs).map fun x => (x.1.b, x.1.w, x.2)) LN) (mkFmt n 128) && Nat.beq hs.length b.P.length &&
    S4.small (mkFmtS n 64) (S4.load (mkFmtS n 64) LN)
/-- the same with `LD`, the strings of `D`; `hm` the hints of the directions of the pieces -/
def cellCD (tab : ℕ) (n : ℕ) (C : Cell) (AN : ℕ) (b : BinC) (hs hm : List RegH) (LN LD : ℕ) : Bool :=
  (fun F => cellDNs tab C F AN (b.ew *' F.T /' 1073741824 +' 1) b.et ((b.P.zip hs).map fun x => (x.1.b, x.1.w, x.2)) ((b.P.zip hm).map fun x => (x.1.bM, x.1.w, x.2)) LN LD) (mkFmt n 128) &&
    Nat.beq hs.length b.P.length && Nat.beq hm.length b.P.length && S4.small (mkFmtS n 64) (S4.load (mkFmtS n 64) LN) && S4.small (mkFmtS n 64) (S4.load (mkFmtS n 64) LD)
end SigmaFifteen.Num
