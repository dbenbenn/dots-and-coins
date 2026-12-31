import Solutions.Sigma15.NumP
/-!
# The integer checker: strings of a bin from its pieces, strings of `D = M - N`, stored strings, and the bound of a pair of cells (`CHECKER.md`, 6)
-/
set_option autoImplicit false
namespace SigmaFifteen.Num

/-! ### Mixtures -/
/-- `w` times the strings `s`, added to `t` -/
def S4.addw (w : ℕ) (s t : S4) : S4 := ⟨t.m0 +' w *' s.m0, t.m1 +' w *' s.m1, t.dl +' w *' s.dl, t.rs +' w *' s.rs⟩
def S4.zero : S4 := ⟨0, 0, 0, 0⟩
/-- lanewise division by `2 ^ 16` -/
def shr16 (F : Fmt) (x : ℕ) : ℕ := (x >>' 16) &' (F.J *' (1 <<' (F.w -' 16) -' 1))
/-- The strings of a mixture from the sum `t` of the strings of its parts with weights of sum at most `2 ^ 16`; `e` (units) bounds everything that is not exact:
weights, parts without strings, parts replaced by neighbors. -/
def S4.mix (F : Fmt) (e : ℕ) (t : S4) : S4 := ⟨shr16 F t.m0, shr16 F t.m1, shr16 F t.dl +' F.J, shr16 F t.rs +' (e +' 2) *' F.J⟩

/-! ### `D = M - N` -/
/-- strings of a nonnegative difference -/
def S4.diff (F : Fmt) (s t : S4) : S4 :=
  ⟨fmonus F s.m0 t.m0, fmonus F s.m1 t.m1, s.dl +' t.dl, s.rs +' t.rs +' fmonus F t.m0 s.m0 +' fmonus F t.m1 s.m1⟩

/-! ### Stored strings
One number with lanes of 64 bits: `m0`, `m1` in 13 bits each, `dl`, `rs` in 19 bits each, unit `1 / 4096` tile. -/
/-- `n` tiles, lanes of `w` bits, unit `1 / 4096` tile -/
def mkFmtS (n w : ℕ) : Fmt := ⟨n, w, 4096, 1 <<' (w *' n) -' 1, (1 <<' (w *' n) -' 1) /' (1 <<' w -' 1)⟩
/-- lanes of `k` bits at the bit `o` of every lane -/
def fldL (F : Fmt) (L o k : ℕ) : ℕ := (L >>' o) &' (F.J *' (1 <<' k -' 1))
/-- the four strings of a stored number, format `F` with lanes of 64 bits -/
def S4.load (F : Fmt) (L : ℕ) : S4 := ⟨fldL F L 0 13, fldL F L 13 13, fldL F L 26 19, fldL F L 45 19⟩
/-- lane `i` of `x`, `64 i` bits further up than in the format `F` with wider lanes -/
def lnS (F : Fmt) (x i : ℕ) : ℕ := (x >>' (F.w *' i)) %' (1 <<' F.w)
/-- The stored number `L` is a rounding of `s`: in every lane the nodes differ by at most the slack of `rs`. -/
def stOK (F : Fmt) (s : S4) (L : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, i =>
      (fun l => (fun a b d r => Nat.ble a 4096 && Nat.ble b 4096 && Nat.ble (4096 *' lnS F s.dl i) (F.T *' d) &&
          Nat.ble (4096 *' lnS F s.rs i +' nmax (adist (4096 *' lnS F s.m0 i) (F.T *' a)) (adist (4096 *' lnS F s.m1 i) (F.T *' b))) (F.T *' r))
        (l %' 8192) ((l >>' 13) %' 8192) ((l >>' 26) %' 524288) (l >>' 45)) ((L >>' (64 *' i)) %' (1 <<' 64)) && stOK F s L fuel (i +' 1)

/-! ### The pair of cells
Strings in a stored format (`T = 4096`, lanes of 64 bits). The factors of the covariance are kept in units of `1 / 16`. -/
def deriveS (F : Fmt) (s : S4) : Der :=
  (fun d => (fun f => ⟨d.m0, d.m1, d.up, d.gr, d.gr0, d.dl, d.rs, d.dv, f d.w, f d.wt⟩) fun x => ((x >>' 4) &' (F.J *' (1 <<' (F.w -' 4) -' 1))) +' F.J) (derive F s)
/-!
For one product: `K ≤ 0`: `neg = false`, everything counts `up` times; `K > 0`: `neg = true`, the main term is subtracted `dn` times, the losses count `up` times. -/
structure Coef where
  neg : Bool
  (up dn : ℕ)
/-- the four main terms, plus and minus, the losses that are interpolated in the angle, and the covariance -/
structure Prods where
  (p00 p01 p10 p11 n00 n01 n10 n11 l c : ℕ)
def Prods.zero : Prods := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- one product: strings and reversed strings of both partners -/
def Prods.add (F : Fmt) (k : Coef) (X RX Y RY : Der) (t : Prods) : Prods :=
  (fun l c => cond k.neg
      ⟨t.p00, t.p01, t.p10, t.p11, t.n00 +' k.dn *' sym X.m0 RX.m0 Y.m0 RY.m0, t.n01 +' k.dn *' sym X.m0 RX.m0 Y.m1 RY.m1, t.n10 +' k.dn *' sym X.m1 RX.m1 Y.m0 RY.m0,
        t.n11 +' k.dn *' sym X.m1 RX.m1 Y.m1 RY.m1, l, c⟩
      ⟨t.p00 +' k.up *' sym X.m0 RX.m0 Y.m0 RY.m0, t.p01 +' k.up *' sym X.m0 RX.m0 Y.m1 RY.m1, t.p10 +' k.up *' sym X.m1 RX.m1 Y.m0 RY.m0,
        t.p11 +' k.up *' sym X.m1 RX.m1 Y.m1 RY.m1, t.n00, t.n01, t.n10, t.n11, l, c⟩)
    (t.l +' k.up *' linS X RX Y RY) (t.c +' k.up *' ((RX.w *' Y.wt) %' F.BN +' rotU F ((RY.wt *' X.w) %' F.BN)))
/-- the sums of all products of the bins: `(coefficient, strings of the first partner, of the second)` -/
def prods (F : Fmt) : List (Coef × (Der × Der) × Der × Der) → Prods → Prods
  | [], t => t
  | x :: L, t => prods F L (t.add F x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
/-- The table `t00, …` (lane `k`: angle `2 π k / n`, unit `2 ^ (- 8) / (n T ^ 2)` over the unit of the coefficients, offset `o`) is an upper bound at every
grid angle: `256 p + 4 l + max (c k) (c (k - 1)) + o ≤ t + 256 n`. -/
def tabOK (F : Fmt) (t : Prods) (o t00 t01 t10 t11 : ℕ) : Bool :=
  (fun l => (fun ck => ck t.p00 t.n00 t00 && ck t.p01 t.n01 t01 && ck t.p10 t.n10 t10 && ck t.p11 t.n11 t11)
      fun p n tt => Nat.beq (fmonus F ((p %' F.BN) <<' 8 +' l) (tt +' (n %' F.BN) <<' 8)) 0)
    ((t.l <<' 2) %' F.BN +' (fun c => fmax F c (rotD F c)) (t.c %' F.BN) +' o *' F.J)

/-! ### One partner -/
/-- sum of the lanes, if it is less than `2 ^ w - 1` -/
def lsum (F : Fmt) (a : ℕ) : ℕ := a %' (1 <<' F.w -' 1)
/-- The lanes of `dl + rs` have a sum of at most `4608` tiles of `4096` units: then no lane of the sums of products overflows (coefficients of sum at most `2 ^ 16`). -/
def S4.small (F : Fmt) (s : S4) : Bool := Nat.ble (lsum F (s.dl +' s.rs)) 18874368
end SigmaFifteen.Num
