import Solutions.Sigma15.NumS
/-!
# The integer checker: derived strings and products (`CHECKER.md`)
-/
set_option autoImplicit false
namespace SigmaFifteen.Num

/-! ### Lane operations of a format: all lanes below `2 ^ (w - 1)` -/
def fmonus (F : Fmt) (a b : ℕ) : ℕ := monus (F.w -' 1) (F.J <<' (F.w -' 1)) a b
def fmax (F : Fmt) (a b : ℕ) : ℕ := b +' fmonus F a b
def fmin (F : Fmt) (a b : ℕ) : ℕ := a -' fmonus F a b
/-- lane `i` of the result is lane `i + 1`, or `i - 1` -/
def rotU (F : Fmt) (a : ℕ) : ℕ := (a <<' (F.w *' (F.n -' 1))) %' F.BN
def rotD (F : Fmt) (a : ℕ) : ℕ := (a <<' F.w) %' F.BN
/-- lane `i` goes to lane `n - 1 - i` -/
def rev (F : Fmt) : ℕ → ℕ → ℕ → ℕ
  | 0, _, r => r
  | k + 1, a, r => rev F k (a >>' F.w) (r <<' F.w +' a %' (1 <<' F.w))

/-! ### Convexity: `64 a (1 - a)` and `256 √(a (1 - a))` from lines -/
/-- lane minimum of `c ^ 2 T + (64 - 16 c) h`, `c = 0, …, 4`: at least `64 T a (1 - a)` for `T a ≤ h` -/
def vaS (F : Fmt) (h : ℕ) : ℕ :=
  (fun TJ => fmin F (fmin F (fmin F (fmin F (64 *' h) (TJ +' 48 *' h)) (4 *' TJ +' 32 *' h)) (9 *' TJ +' 16 *' h)) (16 *' TJ)) (F.T *' F.J)
/-- lane minimum of `2 ^ (7 + j) h + 2 ^ (7 - j) (T - h)`: at least `256 T √(a (1 - a))` for `T a ≤ h` -/
def cwS (F : Fmt) (h : ℕ) : ℕ :=
  (fun u => fmin F (fmin F (fmin F (fmin F (128 *' (h +' u)) (256 *' h +' 64 *' u)) (fmin F (512 *' h +' 32 *' u) (1024 *' h +' 16 *' u)))
    (fmin F (2048 *' h +' 8 *' u) (4096 *' h +' 4 *' u))) (fmin F (8192 *' h +' 2 *' u) (16384 *' h +' u))) (F.T *' F.J -' h)

/-- The strings of a partner that enter the products: nodes, bounds of the digits, of their differences, of the differences of the nodes, `dl`, `rs`,
`64 (dl + va)`, `256 w`, `256 wt`. -/
structure Der where
  (m0 m1 up gr gr0 dl rs dv w wt : ℕ)
def derive (F : Fmt) (s : S4) : Der :=
  (fun spr => (fun hi lo' => (fun hiU loU' => (fun d => (fun gr0 =>
      ⟨s.m0, s.m1, hi, fmax F d (rotD F d), gr0, s.dl, s.rs, 64 *' s.dl +' fmin F (vaS F hi) (vaS F lo'), fmin F (cwS F hi) (cwS F lo'),
        fmin F (cwS F (fmin F (F.T *' F.J) (hi +' hiU))) (cwS F (fmin F (F.T *' F.J) (lo' +' loU')))⟩)
      ((fun p0 p1 => fmax F (fmonus F p0 s.m0 +' fmonus F s.m0 p0) (fmonus F p1 s.m1 +' fmonus F s.m1 p1)) (rotU F s.m0) (rotU F s.m1)))
      (fmax F (fmonus F (hiU +' lo') (F.T *' F.J)) (fmonus F (hi +' loU') (F.T *' F.J)))) (rotU F hi) (rotU F lo'))
      (fmin F (F.T *' F.J) (fmax F s.m0 s.m1 +' spr)) (F.T *' F.J -' fmonus F (fmin F s.m0 s.m1) spr))
    (s.dl +' rotD F s.dl +' s.rs)
def Der.map (f : ℕ → ℕ) (d : Der) : Der := ⟨f d.m0, f d.m1, f d.up, f d.gr, f d.gr0, f d.dl, f d.rs, f d.dv, f d.w, f d.wt⟩
/-- the reversed strings, times `B`: lane `i` goes to lane `- i` -/
def Der.rev (F : Fmt) (d : Der) : Der := d.map fun a => (Num.rev F F.n a 0) <<' F.w

/-- `∑ i, x i * y (i + k) + ∑ i, x i * y (i - k)` in lane `k`, from both strings and their reversals -/
def sym (x rx y ry : ℕ) : ℕ := rx *' y +' ry *' x
/-- The losses that are interpolated in the angle, `2 ^ 6 T ^ 2 n` times. -/
def linS (X RX Y RY : Der) : ℕ :=
  (sym X.dl RX.dl Y.gr0 RY.gr0 +' sym X.rs RX.rs Y.up RY.up +' sym X.up RX.up Y.rs RY.rs) <<' 6 +' sym X.gr RX.gr Y.dv RY.dv
/-- `- K (cor θ + cor (- θ)) ≤ |K| BB / (2 ^ 16 n T ^ 2)` for `K ≤ 0` -/
def pairS (F : Fmt) (X RX Y RY : Der) : ℕ :=
  (fun l => (fun M => fmax F M (rotU F M) +' (RX.w *' Y.wt +' rotU F ((RY.wt *' X.w) %' F.BN)) %' F.BN)
      (fmax F (fmax F ((sym X.m0 RX.m0 Y.m0 RY.m0 <<' 16 +' l) %' F.BN) ((sym X.m0 RX.m0 Y.m1 RY.m1 <<' 16 +' l) %' F.BN))
        (fmax F ((sym X.m1 RX.m1 Y.m0 RY.m0 <<' 16 +' l) %' F.BN) ((sym X.m1 RX.m1 Y.m1 RY.m1 <<' 16 +' l) %' F.BN))))
    (linS X RX Y RY <<' 10)
/-- every lane is at most `BB` -/
def pairLe (F : Fmt) (X RX Y RY : Der) (BB : ℕ) : Bool := Nat.beq (fmonus F (pairS F X RX Y RY) (BB *' F.J)) 0

end SigmaFifteen.Num
