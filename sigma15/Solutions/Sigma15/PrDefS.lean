import Solutions.Sigma15.PrDef
/-!
# The compiled checker for pairs: strings of the pair bound from strings on finer tiles (no Mathlib)

`N = K n` fine tiles, nodes and slacks in units `1 / T`; sums of `K` fine tiles in units `1 / D`, `D = K T`; strings of the bound in units `1 / U`.
-/
set_option autoImplicit false
namespace SigmaFifteen.Pr

/-- a string on the fine tiles -/
structure Fs where
  m0 : Array Int
  m1 : Array Int
  dl : Array Int
  rs : Array Int
/-- a stored string: lanes of 64 bits, fields of 13, 13, 19, 19 bits -/
def Fs.ofNat (N L : Nat) : Fs :=
  let w := Array.ofFn (n := N) fun j => L >>> (64 * j.val) % 2 ^ 64
  let f := fun o k => tab N fun j => ((w.getD j 0 / 2 ^ o % 2 ^ k : Nat) : Int)
  ⟨f 0 13, f 13 13, f 26 19, f 45 19⟩

/-- `4 * 1024 ^ 2 * D ^ 2` times a bound of `d + t ^ 2 e - (d + t e) ^ 2`, `t = tn / 1024`, for `D d` a mean of `d1, .., d4` up to `ed`, `D e` the same mean of `e1, .., e4` up to `ee` -/
def q4 (D tn d1 d2 d3 d4 e1 e2 e3 e4 ed ee : Int) : Int :=
  let z := fun d e => 1024 * d + tn * e
  let f := fun d e => D * (1048576 * d + tn * tn * e) - z d e * z d e
  let hi := max (max (z d1 e1) (z d2 e2)) (max (z d3 e3) (z d4 e4))
  let lo := min (min (z d1 e1) (z d2 e2)) (min (z d3 e3) (z d4 e4))
  4 * max (max (f d1 e1) (f d2 e2)) (max (f d3 e3) (f d4 e4)) + (hi - lo) * (hi - lo) +
    4 * (1024 * ed * max (iabs (1024 * D - 2 * lo)) (iabs (1024 * D - 2 * hi)) + tn * ee * max (iabs (tn * D - 2 * lo)) (iabs (tn * D - 2 * hi)))
/-- `w / U` is at least the root of the number bounded by `q` -/
def vOK (U D tn w q : Int) : Bool := decide (0 ≤ w) && (decide (U ≤ 2 * w) && decide (tn ≤ 1024) || decide (U * U * q ≤ 4 * 1048576 * (D * D) * (w * w)))

/-- sum of `K` fine tiles from `J` on -/
def sm (N K : Nat) (a : Array Int) (J : Nat) : Int := sumLt K fun t => gi a ((J + t) % N)
/-- sums of the nodes and of the rests, errors of the sums, products `T d (1 - d)` of the fine digits, for all places -/
structure Fx where
  m0 : Array Int
  m1 : Array Int
  r : Array Int
  e : Array Int
  v : Array Int
def Fs.x (N K : Nat) (T : Int) (F : Fs) : Fx :=
  let r := tab N (sm N K F.rs)
  ⟨tab N (sm N K F.m0), tab N (sm N K F.m1), r, tab N fun J => gi F.dl ((J + (N - 1)) % N) + gi F.dl ((J + (K - 1)) % N) + gi r J,
    tab N fun J => let a := gi F.m0 J; let b := gi F.m1 J
      min (T / 4 + 1) ((q4 T 0 a b a b 0 0 0 0 (gi F.dl ((J + (N - 1)) % N) + gi F.dl J + gi F.rs J) 0) / (4 * 1048576 * T) + 1)⟩

/-- both factors of the covariance on the tile `i`: `D + t N`, `t = tn / 1024` -/
def formAt (n K : Nat) (T U : Int) (X Y : Fx) (tn : Int) (w wt : Array Int) (i : Nat) : Bool :=
  let N := K * n; let D := K * T; let J := K * i
  vOK U D tn (gi w i) (q4 D tn (gi X.m0 J) (gi X.m1 J) (gi X.m0 J) (gi X.m1 J) (gi Y.m0 J) (gi Y.m1 J) (gi Y.m0 J) (gi Y.m1 J) (gi X.e J) (gi Y.e J)) &&
  allLt K fun s => let a := (J + s) % N; let b := (J + s + 1) % N; let c := (J + s + K) % N
    vOK U D tn (gi wt i) (q4 D tn (gi X.m0 a) (gi X.m1 a) (gi X.m0 b) (gi X.m1 b) (gi Y.m0 a) (gi Y.m1 a) (gi Y.m0 b) (gi Y.m1 b)
      (max (gi X.e a) (gi X.e b) + gi X.v a + gi X.v c) (max (gi Y.e a) (gi Y.e b) + gi Y.v a + gi Y.v c))

/-- the part over the first `s` fine tiles minus its share, units `1 / (K D)` -/
def cS (N K : Nat) (a : Array Int) (J s : Nat) : Int := K * (sumLt s fun t => gi a ((J + t) % N)) - s * sm N K a J
def eS (N K : Nat) (F : Fs) (r : Array Int) (J s : Nat) : Int :=
  if s = 0 ∨ s = K then 0 else K * gi F.dl ((J + s + (N - 1)) % N) + (K - s) * gi F.dl ((J + (N - 1)) % N) + s * gi F.dl ((J + (K - 1)) % N) + K * gi r J

/-- `|e| ≤ d (1 - d)` for the integral `e` over a part of a tile with the digit `d`; here this is at most `(eh - |ec|) / U` -/
def partOK (D U m0 m1 e ec eh : Int) : Bool :=
  decide (U ≤ 4 * (eh - iabs ec)) || decide (U * q4 D 0 m0 m1 m0 m1 0 0 0 0 e 0 ≤ 4 * 1048576 * (D * D) * (eh - iabs ec))
/-- the digit part of a string on the tile `i`; `S0`, `S1`: what the nodes were moved, units `1 / (D U)` -/
def digAt (n K : Nat) (T U : Int) (F : Fs) (X : Fx) (S0 S1 : Array Int) (s : Str) (i : Nat) : Bool :=
  let N := K * n; let D := K * T; let J := K * i; let J' := (J + K) % N
  let i1 := (i + 1) % n; let i0 := (i + (n - 1)) % n; let i2 := (i + 2) % n
  let d0 := gi F.dl ((J + (N - 1)) % N); let d1 := gi F.dl ((J + (K - 1)) % N); let d2 := gi F.dl ((J' + (K - 1)) % N)
  let res := fun (M m S : Array Int) => iabs (U * gi M J - D * gi m i - (gi S i - gi S i0))
  let s1 := iabs (gi s.ec i1 - gi s.ec i); let s0 := iabs (gi s.ec i - gi s.ec i0)
  let q1 := iabs (gi s.ec i2 - 2 * gi s.ec i1 + gi s.ec i); let q0 := iabs (gi s.ec i1 - 2 * gi s.ec i + gi s.ec i0)
  decide (U * d1 + max (iabs (gi S0 i)) (iabs (gi S1 i)) ≤ D * gi s.dl i) &&
  decide (U * gi X.r J + max (res X.m0 s.m0 S0) (res X.m1 s.m1 S1) ≤ D * gi s.rs i) &&
  (decide (U ≤ gi s.up i) || decide (U * (max (gi X.m0 J) (gi X.m1 J) + gi X.e J) ≤ D * gi s.up i)) &&
  (decide (U ≤ gi s.st i) || decide (U * (max (iabs (gi X.m0 J' - gi X.m0 J)) (iabs (gi X.m1 J' - gi X.m1 J)) + d0 + 2 * d1 + d2 + gi X.r J + gi X.r J') ≤ D * gi s.st i)) &&
  (partOK D U (gi X.m0 J) (gi X.m1 J) (gi X.e J) (gi s.ec i) (gi s.eh i) || allLt K fun t => let c := fun (a : Array Int) t => iabs (U * cS N K a J t - K * D * gi s.ec i) + U * eS N K F X.r J t
    decide (max (max (c F.m0 t) (c F.m1 t)) (max (c F.m0 (t + 1)) (c F.m1 (t + 1))) + U * (K * gi X.v ((J + t) % N)) ≤ K * D * gi s.eh i)) &&
  decide (max (iabs (gi s.m0 i)) (iabs (gi s.m1 i)) + max s1 s0 ≤ gi s.u i) &&
  decide (max (iabs (gi s.m0 i1 - gi s.m0 i)) (iabs (gi s.m1 i1 - gi s.m1 i)) + max q1 q0 ≤ gi s.g i)
/-- a string of `D` or of `N` -/
def digOK (n K : Nat) (T U : Int) (F : Fs) (S0 S1 : Array Int) (s : Str) : Bool :=
  let X := F.x (K * n) K T
  allLt n fun i => digAt n K T U F X S0 S1 s i && formAt n K T U X X 0 s.w s.wt i
/-- a string of `D + t N` -/
def formOK (n K : Nat) (T U : Int) (FD FN : Fs) (tn : Nat) (s : Str) : Bool :=
  let X := FD.x (K * n) K T; let Y := FN.x (K * n) K T
  allLt n (formAt n K T U X Y tn s.w s.wt)
end SigmaFifteen.Pr
