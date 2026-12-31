/-!
# Triangles: the program

Every side of a box lies in one cell of the nodes (`i`) and is a dyadic part of it (`l`, `j`: part `j` of `2 ^ l`).
On such a box the majorant is affine in each side separately, so it is largest at one of the eight vertices.
Units: lengths of nodes `2^-28`, of points `2^-40`; values of tables `2^-16`, of sums `2^-40`. No Mathlib here.
-/
set_option autoImplicit false
namespace SigmaFifteen.Tri

/-- the tables -/
structure Dat where
  /-- number of nodes -/
  m : Nat
  /-- nodes -/
  X : Array Nat
  /-- `2^20 (1 - cos (pi t / 1024))`, rounded up -/
  C : Array Nat
  /-- values at pairs of nodes `(i, j)`, `j ≤ i`, and the `1025` angles, plus a constant -/
  F : Array (Array Nat)
  /-- maxima of the rows over blocks of 16 angles -/
  G : Array (Array Nat)
  /-- lines above the one-side function on the dyadic parts of a cell: entries `2 (2^l + j)` and the next -/
  M : Array (Array Nat)
  /-- raise for the parts `(i, l, j)`, `(i', l', j')` and the angle cells from `t0` to `t1` -/
  Z : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  /-- a sum below this is good -/
  T : Nat

/-- a dyadic part of a cell -/
structure Iv where
  i : Nat
  l : Nat
  j : Nat
deriving Inhabited

@[inline] def pid (i j : Nat) : Nat := if j ≤ i then i * (i + 1) / 2 + j else j * (j + 1) / 2 + i
@[inline] def Iv.a (I : Iv) (e : Nat) : Nat := (I.j + e) * 2 ^ (12 - I.l)
/-- end `e` of a part -/
@[inline] def Dat.pt (D : Dat) (I : Iv) (e : Nat) : Nat := D.X[I.i]! * (4096 - I.a e) + D.X[I.i + 1]! * I.a e
@[inline] def dist (a b : Nat) : Nat := (a - b) + (b - a)

/-- the angle between sides of `[p0, p1]`, `[q0, q1]` opposite to a side of at least `w` is at least that of `t` -/
def Dat.upT (D : Dat) (p0 p1 q0 q1 w t : Nat) : Bool :=
  t == 0 || (let c := 2 * D.C[t]!; let W := 1048576 * (w * w)
    let f := fun p q : Nat => Nat.ble (1048576 * (dist p q * dist p q) + c * (p * q)) W
    f p0 q0 && f p0 q1 && f p1 q0 && f p1 q1)
/-- the angle opposite to a side of at most `w` is less than that of `t` -/
def Dat.loT (D : Dat) (p0 p1 q0 q1 w t : Nat) : Bool :=
  t == 1024 || (let c : Int := D.C[t]! - 1; let P : Int := p0 + p1; let Q : Int := q0 + q1; let H : Int := p1 - p0; let K : Int := q1 - q0
    let u := 1048576 * (P - Q)
    decide (0 ≤ c) && decide (4194304 * (w * w : Int) + 2 * (((u + c * Q).natAbs : Int) * H) + 2 * (((c * P - u).natAbs : Int) * K) < (P - Q) * u + 2 * c * (P * Q)))
/-- first `t - s`, `t - 3 s`, .. that passes, else `0` -/
def Dat.dn (D : Dat) (p0 p1 q0 q1 w : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, t, s => if D.upT p0 p1 q0 q1 w t then t else D.dn p0 p1 q0 q1 w k (t - s) (2 * s)
def Dat.up (D : Dat) (p0 p1 q0 q1 w : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1024
  | k + 1, t, s => if D.loT p0 p1 q0 q1 w t then t else D.up p0 p1 q0 q1 w k (min 1024 (t + s)) (2 * s)
/-- the angle in steps, a guess -/
def guess (p q w : Nat) : Float :=
  let x := p.toFloat; let y := q.toFloat; let z := w.toFloat
  Float.acos (max (-1) (min 1 ((x * x + y * y - z * z) / (2 * x * y)))) * 325.94932345220167
/-- angles `t0 < t1` between which the angle lies -/
def Dat.rng (D : Dat) (p0 p1 q0 q1 w0 w1 : Nat) : Nat × Nat :=
  let a := min (min (guess p0 q0 w0) (guess p0 q1 w0)) (min (guess p1 q0 w0) (guess p1 q1 w0))
  let b := max (max (guess p0 q0 w1) (guess p0 q1 w1)) (max (guess p1 q0 w1) (guess p1 q1 w1))
  let t0 := D.dn p0 p1 q0 q1 w0 14 (min 1023 a.toUInt64.toNat) 1
  let t1 := D.up p0 p1 q0 q1 w1 14 (min 1024 (b.ceil.toUInt64.toNat)) 1
  if t0 < t1 then (t0, t1) else if t0 < 1024 then (t0, t0 + 1) else (1023, 1024)

/-- largest entry from `t` on, `k` steps -/
def mx (r : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, z => z
  | k + 1, t, z => mx r k (t + 1) (max z r[t]!)
/-- largest entry from `t0` to `t1`, by blocks -/
def rmax (r g : Array Nat) (t0 t1 : Nat) : Nat :=
  let a := (t0 + 15) / 16; let b := (t1 + 1) / 16
  if a < b then mx r (t1 + 1 - 16 * b) (16 * b) (mx g (b - a) a (mx r (16 * a - t0) t0 0)) else mx r (t1 + 1 - t0) t0 0

/-- largest values of the interpolated row and of the row plus `c` times the cosine table, from `t` on -/
def lp (r0 r1 r2 r3 C : Array Nat) (a0 a1 a2 a3 c : Nat) (s : Bool) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, z, z' => (z, z')
  | k + 1, t, z, z' =>
    let w := a0 * r0[t]! + a1 * r1[t]! + a2 * r2[t]! + a3 * r3[t]!
    lp r0 r1 r2 r3 C a0 a1 a2 a3 c s k (t + 1) (max z w) (max z' (w + c * C[if s then 1024 - t else t]!))

/-- what a corner gives at the eight vertices, without and with a multiplier; plus `2^56` -/
structure Cor where
  u : Array Nat
  v : Array Nat
deriving Inhabited

@[inline] def bit (d k : Nat) : Nat := (d >>> k) &&& 1
def B56 : Nat := 72057594037927936

/-- square of the end `e` of `[w0, w1]`, times `L / 2^81`, above the square of the points between -/
@[inline] def sqU (L w0 w1 e : Nat) : Nat := let x := if e = 0 then w0 else w1; ((L * (x * x)) >>> 81) + 1
/-- the same below -/
@[inline] def sqL (L w0 w1 e : Nat) : Nat := let x := if e = 0 then w0 else w1; if w1 ≤ 3 * w0 then (L * (4 * (x * x) - (w1 - w0) * (w1 - w0))) >>> 83 else 0

/-- The corner between the parts `I`, `J` opposite to `K`, angles from `t0` to `t1`, multiplier `L`; `kI kJ kK` are the places of the sides in the number of a vertex. -/
def Dat.corW (D : Dat) (I J K : Iv) (kI kJ kK t0 t1 L : Nat) (neg : Bool) : Cor :=
  let p0 := D.pt I 0; let p1 := D.pt I 1; let q0 := D.pt J 0; let q1 := D.pt J 1; let w0 := D.pt K 0; let w1 := D.pt K 1
  let r0 := D.F[pid I.i J.i]!; let r1 := D.F[pid I.i (J.i + 1)]!; let r2 := D.F[pid (I.i + 1) J.i]!; let r3 := D.F[pid (I.i + 1) (J.i + 1)]!
  let z := D.Z I.i I.l I.j J.i J.l J.j t0 t1 <<< 24
  let V := (Array.range 4).map fun e => let a := I.a (bit e 1); let b := J.a (bit e 0)
    let c := (L * ((if bit e 1 = 0 then p0 else p1) * (if bit e 0 = 0 then q0 else q1))) >>> 100
    let v := lp r0 r1 r2 r3 D.C ((4096 - a) * (4096 - b)) ((4096 - a) * b) (a * (4096 - b)) (a * b) c neg (t1 + 1 - t0) t0 0 0
    (v.1 + z + B56, v.2 + z + 1048578 + B56, c * 1048574)
  { u := (Array.range 8).map fun d => (V[2 * bit d kI + bit d kJ]!).1
    v := (Array.range 8).map fun d => let v := V[2 * bit d kI + bit d kJ]!
      if neg then v.2.1 + sqU L w0 w1 (bit d kK) - (v.2.2 + (sqL L p0 p1 (bit d kI) + sqL L q0 q1 (bit d kJ)))
      else v.2.1 + (sqU L p0 p1 (bit d kI) + sqU L q0 q1 (bit d kJ)) - (v.2.2 + sqL L w0 w1 (bit d kK)) }
/-- the same with the angles from the sides and a good multiplier -/
def Dat.cor (D : Dat) (I J K : Iv) (kI kJ kK : Nat) : Cor :=
  let p0 := D.pt I 0; let p1 := D.pt I 1; let q0 := D.pt J 0; let q1 := D.pt J 1
  let t := D.rng p0 p1 q0 q1 (D.pt K 0) (D.pt K 1)
  let r0 := D.F[pid I.i J.i]!; let r1 := D.F[pid I.i (J.i + 1)]!; let r2 := D.F[pid (I.i + 1) J.i]!; let r3 := D.F[pid (I.i + 1) (J.i + 1)]!
  let W := fun e t : Nat => let a := I.a (bit e 1); let b := J.a (bit e 0)
    (4096 - a) * (4096 - b) * r0[t]! + (4096 - a) * b * r1[t]! + a * (4096 - b) * r2[t]! + a * b * r3[t]!
  let s0 := W 0 t.1 + W 1 t.1 + W 2 t.1 + W 3 t.1; let s1 := W 0 t.2 + W 1 t.2 + W 2 t.2 + W 3 t.2
  let c := dist s0 s1 / (4 * (D.C[t.2]! - D.C[t.1]!) + 1)
  D.corW I J K kI kJ kK t.1 t.2 (c <<< 102 / ((p0 + p1) * (q0 + q1) + 1)) (Nat.blt s0 s1)

/-- the one-side functions at the vertices: side `x` has bit 2, `y` bit 1, `z` bit 0 -/
def Dat.sid (D : Dat) (I J K : Iv) : Array Nat :=
  let f := fun (I : Iv) (e : Nat) => (D.M[I.i]!)[2 * (2 ^ I.l + I.j) + e]!
  (Array.range 8).map fun d => (f I (bit d 2) + f J (bit d 1) + f K (bit d 0)) <<< 24

/-- lengths at the vertices: `x` and `y + z` -/
def Dat.len (D : Dat) (I J K : Iv) : Array (Nat × Nat) := (Array.range 8).map fun d => (D.pt I (bit d 2), D.pt J (bit d 1) + D.pt K (bit d 0))

/-- largest of eight values -/
@[inline] def mx8 (f : Nat → Nat) : Nat := max (max (max (f 0) (f 1)) (max (f 2) (f 3))) (max (max (f 4) (f 5)) (max (f 6) (f 7)))

/-- with a multiplier `m / 2^20` for `x ≤ y + z` -/
def mulv (T : Nat) (A : Array (Nat × Nat)) (v : Nat → Nat) : Nat :=
  let m := mx8 fun d => let (x, y) := A[d]!; if T < v d ∧ y < x then ((v d - T) <<< 20) / (x - y) + 1 else 0
  mx8 fun d => let (x, y) := A[d]!; v d + ((m * y) >>> 20) + 1 - ((m * x) >>> 20)

/-- the least bound over the choices of multipliers -/
def comb (T : Nat) (deg : Bool) (S : Array Nat) (A : Array (Nat × Nat)) (P Q R : Cor) : Nat → Nat → Nat
  | 0, r => r
  | k + 1, r => if r ≤ T then r else
    let f := if bit k 0 = 0 then P.u else P.v; let g := if bit k 1 = 0 then Q.u else Q.v; let h := if bit k 2 = 0 then R.u else R.v
    let v := fun d : Nat => S[d]! + f[d]! + g[d]! + h[d]!
    let x := mx8 v
    let x := if deg && Nat.blt T x then min x (mulv T A v) else x
    comb T deg S A P Q R k (min r x)

/-- no triangle `z ≤ y ≤ x ≤ y + z` in the box -/
def Dat.emp (D : Dat) (I J K : Iv) : Bool :=
  Nat.blt (D.pt J 1 + D.pt K 1) (D.pt I 0) || Nat.blt (D.pt I 1) (D.pt J 0) || Nat.blt (D.pt J 1) (D.pt K 0)

/-- the bound of a box, `0` for an empty one -/
def Dat.bnd (D : Dat) (I J K : Iv) : Nat :=
  if D.emp I J K then 0 else
    let P := D.cor I J K 2 1 0; let Q := D.cor I K J 2 0 1; let R := D.cor J K I 1 0 2
    comb D.T (Nat.blt (D.pt J 0 + D.pt K 0) (D.pt I 1)) (D.sid I J K) (D.len I J K) P Q R 8 (1 <<< 62)

/-- a whole cell without multipliers, by the block maxima -/
def Dat.quick (D : Dat) (i j k : Nat) : Bool :=
  let c := fun a b w : Nat =>
    let (t0, t1) := D.rng (D.X[a]! <<< 12) (D.X[a + 1]! <<< 12) (D.X[b]! <<< 12) (D.X[b + 1]! <<< 12) (D.X[w]! <<< 12) (D.X[w + 1]! <<< 12)
    let f := fun u v : Nat => rmax D.F[pid u v]! D.G[pid u v]! t0 t1
    (D.Z a 0 0 b 0 0 t0 t1, f a b, f a (b + 1), f (a + 1) b, f (a + 1) (b + 1))
  let (z, p0, p1, p2, p3) := c i j k; let (z', q0, q1, q2, q3) := c i k j; let (z'', r0, r1, r2, r3) := c j k i
  let s := fun a e : Nat => (D.M[a]!)[2 + e]!
  let Z := z + z' + z'' + 12884901888
  Nat.ble ((Z + mx8 fun d => match d with
    | 0 => s i 0 + s j 0 + s k 0 + p0 + q0 + r0
    | 1 => s i 0 + s j 0 + s k 1 + p0 + q1 + r1
    | 2 => s i 0 + s j 1 + s k 0 + p1 + q0 + r2
    | 3 => s i 0 + s j 1 + s k 1 + p1 + q1 + r3
    | 4 => s i 1 + s j 0 + s k 0 + p2 + q2 + r0
    | 5 => s i 1 + s j 0 + s k 1 + p2 + q3 + r1
    | 6 => s i 1 + s j 1 + s k 0 + p3 + q2 + r2
    | _ => s i 1 + s j 1 + s k 1 + p3 + q3 + r3) <<< 24) D.T

@[inline] def Iv.kid (I : Iv) (e : Nat) : Iv := ⟨I.i, I.l + 1, 2 * I.j + e⟩

/-- a way to split, with the bounds of the two halves -/
structure Cand where
  sc : Nat
  a : Iv × Iv × Iv
  b : Iv × Iv × Iv
  u : Nat
  v : Nat
deriving Inhabited
def score (T u v : Nat) : Nat := 10 * max u v + 3 * max (min u v) (T - 3298534883328)
def pick : List Cand → Option Cand
  | [] => none
  | c :: l => match pick l with
    | none => some c
    | some d => if d.sc < c.sc then some d else some c
def Dat.cand (D : Dat) (a b : Iv × Iv × Iv) : Cand :=
  let u := D.bnd a.1 a.2.1 a.2.2; let v := D.bnd b.1 b.2.1 b.2.2; ⟨score D.T u v, a, b, u, v⟩

/-- the tree: `s` is the bound of the box -/
def Dat.go (D : Dat) : Nat → Iv → Iv → Iv → Nat → Bool
  | 0, _, _, _, s => Nat.ble s D.T
  | n + 1, I, J, K, s => if s ≤ D.T then true else
    let w := fun I : Iv => D.pt I 1 - D.pt I 0
    let m := max (w I) (max (w J) (w K))
    let f := fun I : Iv => decide (I.l < 12) && Nat.ble m (20 * w I)
    let l1 := if f I then [D.cand (I.kid 0, J, K) (I.kid 1, J, K)] else []
    let l2 := if f J then [D.cand (I, J.kid 0, K) (I, J.kid 1, K)] else []
    let l3 := if f K then [D.cand (I, J, K.kid 0) (I, J, K.kid 1)] else []
    match pick (l1 ++ l2 ++ l3) with
    | none => false
    | some c => D.go n c.a.1 c.a.2.1 c.a.2.2 c.u && D.go n c.b.1 c.b.2.1 c.b.2.2 c.v

/-- all triangles with sides in the cells `i`, `j`, `k` -/
def Dat.cell (D : Dat) (i j k : Nat) : Bool :=
  Nat.blt (D.X[j + 1]! + D.X[k + 1]!) D.X[i]! || D.quick i j k ||
    D.go 36 ⟨i, 0, 0⟩ ⟨j, 0, 0⟩ ⟨k, 0, 0⟩ (D.bnd ⟨i, 0, 0⟩ ⟨j, 0, 0⟩ ⟨k, 0, 0⟩)
/-- `k0 ≤ k ≤ j` -/
def Dat.rowK (D : Dat) (k0 i j : Nat) : Bool := (List.range (j + 1 - k0)).all fun k => D.cell i j (k0 + k)
/-- the largest side in the cells from `i0` to `i1 - 1`, the smallest in a cell from `k0` on -/
def Dat.run (D : Dat) (k0 i0 i1 : Nat) : Bool :=
  let ts := (List.range (i1 - i0)).flatMap fun i => (List.range (i0 + i + 1)).map fun j => Task.spawn fun _ => D.rowK k0 (i0 + i) j
  ts.all Task.get
end SigmaFifteen.Tri
