import Solutions.Sigma15.TriP
/-!
# Thin triangles: the program

Boxes in the three sides `x ≥ y ≥ z` and the angle `β` between `x` and `z`, from `t0` to `t1` steps of `pi / 1024`, `t1 ≤ 512`.
The angle `α` between `x` and `y` lies between `w0` and `w1` steps, and the third one is `1024 - β - α`.
-/
set_option autoImplicit false
namespace SigmaFifteen.Tri

/-- a box -/
structure Tb where
  I : Iv
  J : Iv
  K : Iv
  t0 : Nat
  t1 : Nat
deriving Inhabited

/-- sine of `t` steps from below and above, unit `2^-20`, `t ≤ 512` -/
@[inline] def Dat.sL (D : Dat) (t : Nat) : Nat := 1048576 - D.C[512 - t]!
@[inline] def Dat.sH (D : Dat) (t : Nat) : Nat := 1048577 - D.C[512 - t]!
/-- first `w + s` with `a ≤ b sin w` -/
def Dat.wup (D : Dat) (a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 512
  | k + 1, w, s => if Nat.ble a (b * D.sL w) then w else D.wup a b k (min 512 (w + s)) (2 * s)
/-- first `w - s` with `b sin w ≤ a` -/
def Dat.wdn (D : Dat) (a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, w, s => if w = 0 then 0 else if Nat.ble (b * D.sH w) a then w else D.wdn a b k (w - s) (2 * s)
def asn (a b : Nat) : Nat := (Float.asin (min 1 (a.toFloat / (b.toFloat * 1048576 + 1))) * 325.94932345220167).toUInt64.toNat

/-- what is needed of a box: `w0`, `w1`, bounds of `x - y` -/
structure Win where
  w0 : Nat
  w1 : Nat
  d0 : Nat
  d1 : Nat

/-- `none`: there is no triangle in the box -/
def Dat.win (D : Dat) (b : Tb) : Option Win :=
  let x0 := D.pt b.I 0; let x1 := D.pt b.I 1; let y0 := D.pt b.J 0; let y1 := D.pt b.J 1; let z0 := D.pt b.K 0; let z1 := D.pt b.K 1
  let yl := max (max y0 (x0 - z1)) (x0 / 2)
  if y1 < z0 || x1 < y0 || y1 < yl then none else
  let d1 := (z1 * (1048577 - D.C[b.t0]!)) / 1048576 + 1
  let cl := 1048576 - D.C[b.t1]!
  let f := fun z : Nat => (z * cl) / 1048576 - ((z * z) / (2 * x0) + 1)
  let d0 := min (f z0) (f z1)
  if x1 < y0 + d0 || y1 + d1 < x0 then none else
  if (b.t0 != 0 && b.t0 != 1024 && D.loT x0 x1 z0 z1 y1 b.t0) || (b.t1 != 0 && D.upT x0 x1 z0 z1 y0 b.t1) then none else
  let a1 := z1 * D.sH b.t1; let a0 := z0 * D.sL b.t0
  let w1 := D.wup a1 yl 12 (min 512 (asn a1 yl + 1)) 1
  let w0 := D.wdn a0 y1 12 (min 511 (asn a0 y1)) 1
  if w0 < w1 then some ⟨w0, w1, d0, d1⟩ else if w1 = 0 then some ⟨0, 1, d0, d1⟩ else some ⟨w1 - 1, w1, d0, d1⟩

/-- the interpolated row at the vertex `(e, e')` of two parts, angles `t`, `t + 1`, .. -/
def Dat.irow (D : Dat) (I J : Iv) (e e' t n : Nat) : Array Nat :=
  let r0 := D.F[pid I.i J.i]!; let r1 := D.F[pid I.i (J.i + 1)]!; let r2 := D.F[pid (I.i + 1) J.i]!; let r3 := D.F[pid (I.i + 1) (J.i + 1)]!
  let a := I.a e; let b := J.a e'
  let a0 := (4096 - a) * (4096 - b); let a1 := (4096 - a) * b; let a2 := a * (4096 - b); let a3 := a * b
  (Array.range n).map fun s => a0 * r0[t + s]! + a1 * r1[t + s]! + a2 * r2[t + s]! + a3 * r3[t + s]!

/-- largest `A[t] + B[t + s]`, `t < n`, `s ≤ w`: `B` is indexed backwards -/
def conv (A B : Array Nat) (n w : Nat) : Nat → Nat → Nat
  | 0, z => z
  | k + 1, z => conv A B n w k (max z (A[k]! + mx B (w + 1) (n - 1 - k) 0))

/-- the bound of a box, `0` for an empty one -/
def Dat.tbd (D : Dat) (b : Tb) : Nat :=
  match D.win b with
  | none => 0
  | some w =>
    let n := b.t1 - b.t0 + 1; let k := w.w1 - w.w0
    let z := D.Z b.I.i b.I.l b.I.j b.J.i b.J.l b.J.j w.w0 w.w1 + D.Z b.I.i b.I.l b.I.j b.K.i b.K.l b.K.j b.t0 b.t1 +
      D.Z b.J.i b.J.l b.J.j b.K.i b.K.l b.K.j (1024 - b.t1 - w.w1) (1024 - b.t0 - w.w0)
    let A := (Array.range 4).map fun e => D.irow b.I b.K (bit e 1) (bit e 0) b.t0 n
    let B := (Array.range 4).map fun e => D.irow b.J b.K (bit e 1) (bit e 0) (1024 - b.t1 - w.w1) (n + k)
    let V := (Array.range 4).map fun e => mx (D.irow b.I b.J (bit e 1) (bit e 0) w.w0 (k + 1)) (k + 1) 0 0
    let S := D.sid b.I b.J b.K
    let U := (Array.range 8).map fun d => S[d]! + (z <<< 24) + V[d >>> 1]! + conv A[2 * bit d 2 + bit d 0]! B[2 * bit d 1 + bit d 0]! n k n 0 + 216172782113783808
    let v := fun d : Nat => U[d]!
    let r := mx8 v
    if r ≤ D.T then r else
      -- multipliers for `x ≤ y + d1` and `y + d0 ≤ x`
      let l1 := (Array.range 8).map fun d => (D.pt b.I (bit d 2), D.pt b.J (bit d 1) + w.d1)
      let l2 := (Array.range 8).map fun d => (D.pt b.J (bit d 1) + w.d0, D.pt b.I (bit d 2))
      min r (min (mulv D.T l1 v) (mulv D.T l2 v))

structure CandT where
  sc : Nat
  a : Tb
  b : Tb
  u : Nat
  v : Nat
deriving Inhabited
def pickT : List CandT → Option CandT
  | [] => none
  | c :: l => match pickT l with
    | none => some c
    | some d => if d.sc < c.sc then some d else some c
def Dat.candT (D : Dat) (a b : Tb) : CandT := let u := D.tbd a; let v := D.tbd b; ⟨score D.T u v, a, b, u, v⟩

def Dat.goT (D : Dat) : Nat → Tb → Nat → Bool
  | 0, _, s => Nat.ble s D.T
  | n + 1, b, s => if s ≤ D.T then true else
    let w := fun I : Iv => D.pt I 1 - D.pt I 0
    let m := max (w b.I) (max (w b.J) (w b.K))
    let f := fun I : Iv => decide (I.l < 12) && Nat.ble m (20 * w I)
    let l1 := if f b.I then [D.candT { b with I := b.I.kid 0 } { b with I := b.I.kid 1 }] else []
    let l2 := if f b.J then [D.candT { b with J := b.J.kid 0 } { b with J := b.J.kid 1 }] else []
    let l3 := if f b.K then [D.candT { b with K := b.K.kid 0 } { b with K := b.K.kid 1 }] else []
    let t := (b.t0 + b.t1) / 2
    let l4 := if b.t0 < t && t < b.t1 then [D.candT { b with t1 := t } { b with t0 := t }] else []
    match pickT (l1 ++ l2 ++ l3 ++ l4) with
    | none => false
    | some c => D.goT n c.a c.u && D.goT n c.b c.v

/-- all triangles with sides in the cells `i`, `j`, `k` -/
def Dat.cellT (D : Dat) (i j k : Nat) : Bool :=
  Nat.blt (D.X[j + 1]! + D.X[k + 1]!) D.X[i]! || (List.range 16).all fun t =>
    let b : Tb := ⟨⟨i, 0, 0⟩, ⟨j, 0, 0⟩, ⟨k, 0, 0⟩, 32 * t, 32 * t + 32⟩
    D.goT 40 b (D.tbd b)
/-- the largest side in the cells from `i0` to `i1 - 1`, the smallest in a cell below `k0` -/
def Dat.runT (D : Dat) (k0 i0 i1 : Nat) : Bool :=
  let ts := (List.range (i1 - i0)).flatMap fun i => (List.range (i0 + i + 1)).map fun j =>
    Task.spawn fun _ => (List.range (min k0 (j + 1))).all fun k => D.cellT (i0 + i) j k
  ts.all Task.get
end SigmaFifteen.Tri
