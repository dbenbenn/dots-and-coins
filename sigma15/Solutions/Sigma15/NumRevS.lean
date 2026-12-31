import Solutions.Sigma15.NumX
/-!
# The integer checker: products of a pair of cells, each correlation in one direction only (`CHECKER.md`, 6)
-/
set_option autoImplicit false
namespace SigmaFifteen.Num

/-! ### Reversal of a packed string by block swaps -/
/-- swaps neighboring blocks of `s` lanes of `w` bits; `BN = 2 ^ (w n) - 1`, `2 s ∣ n` -/
def swp (w BN x s : ℕ) : ℕ := (fun M => ((x &' M) <<' (w *' s)) +' ((x >>' (w *' s)) &' M)) (BN /' (1 <<' (w *' s) +' 1))
/-- the swaps for blocks of `1, 2, 4, …` lanes -/
def swps (w BN : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, s, x => swps w BN k (2 *' s) (swp w BN x s)
/-- lane `i` goes to lane `n - 1 - i`; `n = 2 ^ k` -/
def revB (F : Fmt) (k a : ℕ) : ℕ := swps F.w F.BN k 1 a

/-! ### Products -/
/-- one product: strings `RX` of the first partner reversed and moved by one lane, strings `Y` of the second: lane `i` gets `∑ j, x j y (j + i)` -/
def Prods.add1 (k : Coef) (RX Y : Der) (t : Prods) : Prods :=
  (fun l c => cond k.neg
      ⟨t.p00, t.p01, t.p10, t.p11, t.n00 +' k.dn *' (RX.m0 *' Y.m0), t.n01 +' k.dn *' (RX.m0 *' Y.m1), t.n10 +' k.dn *' (RX.m1 *' Y.m0), t.n11 +' k.dn *' (RX.m1 *' Y.m1), l, c⟩
      ⟨t.p00 +' k.up *' (RX.m0 *' Y.m0), t.p01 +' k.up *' (RX.m0 *' Y.m1), t.p10 +' k.up *' (RX.m1 *' Y.m0), t.p11 +' k.up *' (RX.m1 *' Y.m1), t.n00, t.n01, t.n10, t.n11, l, c⟩)
    (t.l +' k.up *' ((RX.dl *' Y.gr0 +' RX.rs *' Y.up +' RX.up *' Y.rs) <<' 6 +' RX.gr *' Y.dv)) (t.c +' k.up *' (RX.w *' Y.wt))
def prods1 : List (Coef × Der × Der) → Prods → Prods
  | [], t => t
  | x :: L, t => prods1 L (t.add1 x.1 x.2.1 x.2.2)
/-- a sum and its mirror image -/
def symB (F : Fmt) (k a : ℕ) : ℕ := (fun b => b +' (revB F k b) <<' F.w) (a %' F.BN)
/-- the sums over both orientations; covariances: the angle `- θ` lies between `- (i + 1)` and `- i` -/
def Prods.both (F : Fmt) (k : ℕ) (t : Prods) : Prods :=
  ⟨symB F k t.p00, symB F k t.p01, symB F k t.p10, symB F k t.p11, symB F k t.n00, symB F k t.n01, symB F k t.n10, symB F k t.n11, symB F k t.l, (fun b => b +' revB F k b) (t.c %' F.BN)⟩
/-- the reversed strings, times `B`, for `n = 2 ^ k` -/
def Der.revB (F : Fmt) (k : ℕ) (d : Der) : Der := d.map fun a => (Num.revB F k a) <<' F.w
/-- the sums from stored strings; the elements are taken apart by matching, so that the kernel meets the same term for a string in all pairs of a block and evaluates it once -/
def prodsP (F : Fmt) (k : ℕ) : List (Coef × ℕ × ℕ) → Prods → Prods
  | [], t => t
  | (c, a, b) :: L, t => prodsP F k L (t.add1 c ((deriveS F (S4.load F a)).revB F k) (deriveS F (S4.load F b)))
theorem prodsP_eq (F : Fmt) (k : ℕ) (L : List (Coef × ℕ × ℕ)) (t : Prods) :
    prodsP F k L t = prods1 (L.map fun x => (x.1, (deriveS F (S4.load F x.2.1)).revB F k, deriveS F (S4.load F x.2.2))) t := by
  induction L generalizing t with
  | nil => rfl
  | cons x L ih => exact ih _
/-- **The check of a pair of cells**: `L` lists the coefficients and the stored strings of both partners, `n = 2 ^ k`. -/
def pairOK (F : Fmt) (k : ℕ) (L : List (Coef × ℕ × ℕ)) (o t00 t01 t10 t11 : ℕ) : Bool := tabOK F ((prodsP F k L Prods.zero).both F k) o t00 t01 t10 t11
end SigmaFifteen.Num
