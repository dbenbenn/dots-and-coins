import Solutions.Sigma15.PrFast
/-!
# The compiled checker for pairs: strings of the bound, computed (nothing is claimed about these functions; `digOK`, `formOK` check their results)
-/
set_option autoImplicit false
namespace SigmaFifteen.Pr

def cdiv (a b : Int) : Int := -((-a) / b)
/-- root, rounded up -/
def csqrt (x : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, hi => hi
    | f + 1, lo, hi => if hi ≤ lo + 1 then hi else let m := (lo + hi) / 2; if m * m ≥ x then go f lo m else go f m hi
  if x = 0 then 0 else go 64 0 (2 ^ ((Nat.log2 x) / 2 + 1))
/-- nodes: rounding with the rest carried on; the second array is what was moved -/
def carry (n : Nat) (U D : Int) (m : Nat → Int) : Array Int × Array Int :=
  n.fold (init := (Array.mkEmpty n, Array.mkEmpty n)) fun i _ (a, s) =>
    let x := U * m i + (if i = 0 then 0 else gi s (i - 1))
    let y := (2 * x + D) / (2 * D)
    (a.push y, s.push (x - D * y))
/-- a small number as a floating point number -/
@[inline] def fl (x : Int) : Float := x.toInt64.toFloat
@[inline] def fmx (x y : Float) : Float := if x < y then y else x
@[inline] def fmn (x y : Float) : Float := if x < y then x else y
/-- `q4`; below `2 ^ 53` without rounding -/
@[inline] def q4f (D tn d1 d2 d3 d4 e1 e2 e3 e4 ed ee : Float) : Float :=
  let z1 := 1024 * d1 + tn * e1; let z2 := 1024 * d2 + tn * e2; let z3 := 1024 * d3 + tn * e3; let z4 := 1024 * d4 + tn * e4; let t2 := tn * tn
  let f1 := D * (1048576 * d1 + t2 * e1) - z1 * z1; let f2 := D * (1048576 * d2 + t2 * e2) - z2 * z2
  let f3 := D * (1048576 * d3 + t2 * e3) - z3 * z3; let f4 := D * (1048576 * d4 + t2 * e4) - z4 * z4
  let hi := fmx (fmx z1 z2) (fmx z3 z4); let lo := fmn (fmn z1 z2) (fmn z3 z4); let D1 := 1024 * D; let D2 := tn * D
  4 * fmx (fmx f1 f2) (fmx f3 f4) + (hi - lo) * (hi - lo) + 4 * (1024 * ed * fmx (D1 - 2 * lo).abs (D1 - 2 * hi).abs + tn * ee * fmx (D2 - 2 * lo).abs (D2 - 2 * hi).abs)
/-- the root of `U ^ 2 q / (4 2 ^ 20 D ^ 2)`, rounded up: a guess, repaired upwards (all numbers here are whole and below `2 ^ 53`) -/
def wUp (U D tn : Int) (q : Float) : Int :=
  let c := 2048 * fl D / fl U
  let g := ((fmx q 0).sqrt / c - 0.0000001).ceil; let g := fmx g 0
  let g := if q ≤ (c * g) * (c * g) then g else g + 1
  let w : Int := g.toUInt64.toNat
  if tn ≤ 1024 then min w (cdiv U 2) else w
/-- the factors of the covariance -/
def mkForm (n K : Nat) (T U : Int) (X Y : Fx) (tn : Int) : Array Int × Array Int :=
  let N := K * n; let D := K * T; let fD := fl D; let ft := fl tn; let g := fun (a : Array Int) i => fl (gi a i)
  (tab n fun i => let J := K * i; let x0 := g X.m0 J; let x1 := g X.m1 J; let y0 := g Y.m0 J; let y1 := g Y.m1 J
      wUp U D tn (q4f fD ft x0 x1 x0 x1 y0 y1 y0 y1 (g X.e J) (g Y.e J)),
    tab n fun i => let J := K * i
      wUp U D tn (K.fold (init := 0) fun s _ m => let a := (J + s) % N; let b := (J + s + 1) % N; let c := (J + s + K) % N
        fmx m (q4f fD ft (g X.m0 a) (g X.m1 a) (g X.m0 b) (g X.m1 b) (g Y.m0 a) (g Y.m1 a) (g Y.m0 b) (g Y.m1 b)
          (fl (max (gi X.e a) (gi X.e b) + gi X.v a + gi X.v c)) (fl (max (gi Y.e a) (gi Y.e b) + gi Y.v a + gi Y.v c)))))
/-- the least `w` that `vOK0` accepts: a guess by floating point, repaired upwards -/
def wUp0 (U D q : Int) : Int :=
  if q ≤ 0 then 0 else
  let g := Int.ofNat ((Float.sqrt q.toNat.toUInt64.toFloat * U.toNat.toUInt64.toFloat / (2 * D.toNat.toUInt64.toFloat)).floor.toUInt64.toNat)
  let w := if vOK0 U D g q then g else if vOK0 U D (g + 1) q then g + 1 else g + 2
  min w (cdiv U 2)
/-- `mkForm` for `t = 0` -/
def mkForm0 (n K : Nat) (T U : Int) (X : Fx) : Array Int × Array Int :=
  let N := K * n; let D := K * T
  (tab n fun i => let J := K * i
      wUp0 U D (q40 D (gi X.m0 J) (gi X.m1 J) (gi X.m0 J) (gi X.m1 J) (gi X.e J)),
    tab n fun i => let J := K * i
      wUp0 U D (maxLt K (fun s => let a := (J + s) % N; let b := (J + s + 1) % N; let c := (J + s + K) % N
        q40 D (gi X.m0 a) (gi X.m1 a) (gi X.m0 b) (gi X.m1 b) (max (gi X.e a) (gi X.e b) + gi X.v a + gi X.v c)) 0))
def mkDig (n K : Nat) (T U : Int) (F : Fs) : Str × Array Int × Array Int :=
  let N := K * n; let D := K * T; let X := F.xF N K T
  let (m0, S0) := carry n U D fun i => gi X.m0 (K * i)
  let (m1, S1) := carry n U D fun i => gi X.m1 (K * i)
  let i1 := fun i => (i + 1) % n; let i0 := fun i => (i + (n - 1)) % n; let i2 := fun i => (i + 2) % n
  let d0 := fun J => gi F.dl ((J + (N - 1)) % N); let d1 := fun J => gi F.dl ((J + (K - 1)) % N)
  let res := fun (M m S : Array Int) i => iabs (U * gi M (K * i) - D * gi m i - (gi S i - gi S (i0 i)))
  let ec1 := tab n fun i => let J := K * i
    let hi := maxLt (K + 1) (fun t => max (cS N K F.m0 J t) (cS N K F.m1 J t)) 0
    let lo := maxLt (K + 1) (fun t => max (-cS N K F.m0 J t) (-cS N K F.m1 J t)) 0
    (U * (hi - lo) + K * D) / (2 * K * D)
  let eh1 := tab n fun i => let J := K * i
    let c := fun (a : Array Int) t => iabs (U * cS N K a J t - K * D * gi ec1 i) + U * eS N K F X.r J t
    cdiv (maxLt K (fun t => max (max (c F.m0 t) (c F.m1 t)) (max (c F.m0 (t + 1)) (c F.m1 (t + 1))) + U * (K * gi X.v ((J + t) % N))) 0) (K * D)
  let v := tab n fun i => let J := K * i; min (cdiv U 4) (cdiv (U * q40 D (gi X.m0 J) (gi X.m1 J) (gi X.m0 J) (gi X.m1 J) (gi X.e J)) (4 * (D * D)))
  let ec := tab n fun i => if gi v i < gi eh1 i then 0 else gi ec1 i
  let mx := fun (f : Int → Int) i => max (f (gi m0 i)) (f (gi m1 i))
  let (w, wt) := mkForm0 n K T U X
  (⟨m0, m1, tab n fun i => cdiv (U * d1 (K * i) + max (iabs (gi S0 i)) (iabs (gi S1 i))) D,
    tab n fun i => cdiv (U * gi X.r (K * i) + max (res X.m0 m0 S0 i) (res X.m1 m1 S1 i)) D,
    tab n fun i => let J := K * i; min U (cdiv (U * (max (gi X.m0 J) (gi X.m1 J) + gi X.e J)) D),
    tab n fun i => let J := K * i; let J' := (J + K) % N
      min U (cdiv (U * (max (iabs (gi X.m0 J' - gi X.m0 J)) (iabs (gi X.m1 J' - gi X.m1 J)) + d0 J + 2 * d1 J + d1 J' + gi X.r J + gi X.r J')) D),
    ec, tab n fun i => min (gi v i) (gi eh1 i),
    tab n fun i => mx iabs i + max (iabs (gi ec (i1 i) - gi ec i)) (iabs (gi ec i - gi ec (i0 i))),
    tab n fun i => max (iabs (gi m0 (i1 i) - gi m0 i)) (iabs (gi m1 (i1 i) - gi m1 i)) +
      max (iabs (gi ec (i2 i) - 2 * gi ec (i1 i) + gi ec i)) (iabs (gi ec (i1 i) - 2 * gi ec i + gi ec (i0 i))),
    w, wt⟩, S0, S1)
end SigmaFifteen.Pr
