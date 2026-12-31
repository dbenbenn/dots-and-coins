import Solutions.Sigma15.NumX
import Solutions.Sigma15.NumU
/-!
# The integer checker: what a data file evaluates (`CHECKER.md`, 6)
-/
set_option autoImplicit false
namespace SigmaFifteen.Num

/-! ### Strings of one cell of distances in one bin -/
/-- the strings of all pieces are fine; `bs`: box, weight, hints of the pieces -/
def piecesOK (tab : ℕ) (C : Cell) (F : Fmt) (AN : ℕ) : List (Box × ℕ × RegH) → Bool
  | [] => true
  | x :: L => region2OK tab x.1 C F AN x.2.2 && s4OK F (region2 tab x.1 C F x.2.2) && Nat.ble x.2.2.cnt 512 && piecesOK tab C F AN L
/-- the mixture; `e`: errors in units -/
def mixS (tab : ℕ) (C : Cell) (F : Fmt) (e : ℕ) (L : List (Box × ℕ × RegH)) : S4 :=
  S4.mix F e (L.foldr (fun x t => S4.addw x.2.1 (region2 tab x.1 C F x.2.2) t) S4.zero)
/-- The number `LN` stores the strings of `N` for the pieces `LL`. -/
def cellN (tab : ℕ) (C : Cell) (F : Fmt) (AN e : ℕ) (LL : List (Box × ℕ × RegH)) (LN : ℕ) : Bool :=
  piecesOK tab C F AN LL && (fun s => s4OK F s && stOK F s LN F.n 0) (mixS tab C F e LL) && Nat.blt LN (1 <<' (64 *' F.n)) && Nat.ble e (1 <<' 46)
/-- `LN`, `LD` store the strings of `N` and of `D = M - N`; `LM`: the boxes of the directions with their hints -/
def cellDN (tab : ℕ) (C : Cell) (F : Fmt) (AN e : ℕ) (LL LM : List (Box × ℕ × RegH)) (LN LD : ℕ) : Bool :=
  piecesOK tab C F AN LL && piecesOK tab C F AN LM && (fun s m => s4OK F s && stOK F s LN F.n 0 && s4OK F m && (fun d => s4OK F d && stOK F d LD F.n 0) (S4.diff F m s))
    (mixS tab C F e LL) (mixS tab C F e LM) && Nat.blt LN (1 <<' (64 *' F.n)) && Nat.blt LD (1 <<' (64 *' F.n)) && Nat.ble e (1 <<' 46)

/-! ### One partner -/
/-- sums of all bins: plus and minus at both distances, `up`, `dn` in units of the coefficients, one unit `1 / (n T)` -/
def oneSum (F : Fmt) : List (Coef × S4) → ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
  | [], t => t
  | x :: L, t => oneSum F L (cond x.1.neg
      (t.1 +' x.1.up *' lsum F x.2.rs, t.2.1 +' x.1.up *' lsum F x.2.rs, t.2.2.1 +' x.1.dn *' lsum F x.2.m0, t.2.2.2 +' x.1.dn *' lsum F x.2.m1)
      (t.1 +' x.1.up *' (lsum F x.2.rs +' lsum F x.2.m0), t.2.1 +' x.1.up *' (lsum F x.2.rs +' lsum F x.2.m1), t.2.2.1, t.2.2.2))
def oneOK (F : Fmt) (L : List (Coef × S4)) (o s0 s1 : ℕ) : Bool :=
  (fun t => Nat.ble (t.1 +' o) (s0 +' t.2.2.1) && Nat.ble (t.2.1 +' o) (s1 +' t.2.2.2)) (oneSum F L (0, 0, 0, 0))
end SigmaFifteen.Num
