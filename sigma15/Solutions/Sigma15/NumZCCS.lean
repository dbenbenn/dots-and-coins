import Solutions.Sigma15.NumZCS
import Solutions.Sigma15.NumColGS
/-!
# The integer checker: one bin, an exact union of pieces, on the first cell of distances (kernel definitions)
As `cellCN`, `cellCD` in `NumColGS`, with `region0` for the pieces.
-/
set_option autoImplicit false
namespace SigmaFifteen.Num

def nearNC (C : Cell) (P : Pc) (h : Reg0H) : Bool := cond h.strip (Nat.ble 1 P.v0 && stripOK C P.uh P.v0 h.m) (nearOK P.b C h.nb h.m)
def nearMC (C : Cell) (P : Pc) (h : Reg0H) : Bool := nearOK P.bM C h.nb h.m
/-- the mixture of the pieces -/
def mixC0 (tab : ℕ) (C : Cell) (F : Fmt) (L : List (Box × ℕ × Bool × Reg0H)) : S4 :=
  S4.mixC F (L.foldr (fun x t => S4.addw x.2.1 (region0 tab x.1 C F x.2.2.2.hs x.2.2.2.he x.2.2.2.m) t) S4.zero)
def cell0Ns (tab : ℕ) (C : Cell) (F : Fmt) (e et : ℕ) (LL : List (Box × ℕ × Bool × Reg0H)) (LN : ℕ) : Bool :=
  pieces0OK tab C F LL && (fun s => s4OK F s && (fun s => s4OK F s && stOK F s LN F.n 0) (s.sharp F e et)) (mixC0 tab C F LL) && Nat.blt LN (1 <<' (64 *' F.n)) && Nat.ble e (1 <<' 46) && Nat.ble et (1 <<' 40)
def cell0DNs (tab : ℕ) (C : Cell) (F : Fmt) (e et : ℕ) (LL LM : List (Box × ℕ × Bool × Reg0H)) (LN LD : ℕ) : Bool :=
  pieces0OK tab C F LL && pieces0OK tab C F LM &&
    (fun s m => s4OK F s && s4OK F m && (fun s m => s4OK F s && stOK F s LN F.n 0 && s4OK F m && (fun d => s4OK F d && stOK F d LD F.n 0) (S4.diff F m s)) (s.sharp F e et) (m.sharp F e et))
    (mixC0 tab C F LL) (mixC0 tab C F LM) && Nat.blt LN (1 <<' (64 *' F.n)) && Nat.blt LD (1 <<' (64 *' F.n)) && Nat.ble e (1 <<' 46) && Nat.ble et (1 <<' 40)
/-- **One bin on the first cell of distances**: `LN` stores the strings of `N`; `hs` the hints of the pieces -/
def cellCN0 (tab : ℕ) (n : ℕ) (C : Cell) (b : BinC) (hs : List Reg0H) (LN : ℕ) : Bool :=
  (fun F => cell0Ns tab C F (b.ew *' F.T /' 1073741824 +' 1) b.et ((b.P.zip hs).map fun x => (x.1.b, x.1.w, nearNC C x.1 x.2, x.2)) LN) (mkFmt n 128) && Nat.beq hs.length b.P.length &&
    S4.small (mkFmtS n 64) (S4.load (mkFmtS n 64) LN)
/-- the same with `LD`, the strings of `D`; `hm` the hints of the directions of the pieces -/
def cellCD0 (tab : ℕ) (n : ℕ) (C : Cell) (b : BinC) (hs hm : List Reg0H) (LN LD : ℕ) : Bool :=
  (fun F => cell0DNs tab C F (b.ew *' F.T /' 1073741824 +' 1) b.et ((b.P.zip hs).map fun x => (x.1.b, x.1.w, nearNC C x.1 x.2, x.2))
      ((b.P.zip hm).map fun x => (x.1.bM, x.1.w, nearMC C x.1 x.2, x.2)) LN LD) (mkFmt n 128) &&
    Nat.beq hs.length b.P.length && Nat.beq hm.length b.P.length && S4.small (mkFmtS n 64) (S4.load (mkFmtS n 64) LN) && S4.small (mkFmtS n 64) (S4.load (mkFmtS n 64) LD)
end SigmaFifteen.Num
