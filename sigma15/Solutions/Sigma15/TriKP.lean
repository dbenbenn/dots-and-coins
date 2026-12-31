import Solutions.Sigma15.TriP
/-!
# Triangles: the tables from a certificate (program)

`mkDat` computes the tables `Dat` of the triangle checker from integers: the factor of the kernels at certificate nodes, the pair bound `tv` at its own nodes,
the one-side bound `V` at `4096` points of every cell of the merged nodes `X`, and `chk` tests what the proof needs of the data.
Units: nodes `2^-28`, fine points `2^-40`, factor `2^-16`, products of two entries `2^-32`, angles `pi / 1024`. No Mathlib here.
-/
set_option autoImplicit false
namespace SigmaFifteen.Tri.K

/-! ## Cosines -/
def U60 : Int := 1152921504606846976
def cc1 : Int := 1152916078738702569
def ss1 : Int := 3537113327227485
/-- a rotation by one step -/
def rot (p : Int × Int) : Int × Int := ((p.1 * cc1 - p.2 * ss1) / U60, (p.2 * cc1 + p.1 * ss1) / U60)
/-- `2^60 (cos, sin)` of `t` steps -/
def cs : Nat → Int × Int
  | 0 => (U60, 0)
  | t + 1 => rot (cs t)
/-- entries `t`, `t + 1`, .. of the table, `n` of them -/
def csGo : Nat → Int × Int → Array Int → Array Int
  | 0, _, r => r
  | n + 1, p, r => csGo n (rot p) (r.push p.1)
def cosT : Array Int := csGo 1025 (U60, 0) #[]
/-- `2^20 (1 - cos)`, rounded up; the error of `cosT` is below `2^18` -/
def cEnt (c : Array Int) (t : Nat) : Nat := if t % 512 = 0 then t / 512 * 1048576 else ((U60 - c[t]! + 262144) / 1099511627776 + 1).toNat
def mkC : Array Nat := let c := cosT; (Array.range 1025).map (cEnt c)
/-- `2^26 (1 + cos)` of `s` steps, `s < 2048`, rounded up -/
def dEnt (c : Array Int) (s : Nat) : Nat := ((U60 + c[if s ≤ 1024 then s else 2048 - s]! + 262144) / 17179869184 + 1).toNat
def mkCd : Array Nat := let c := cosT; (Array.range 2048).map (dEnt c)

/-! ## The kernels at certificate nodes -/
/-- certificate -/
structure Cer where
  /-- nodes; the first one is the first positive merged node -/
  N : Array Nat
  /-- modes -/
  NM : Nat
  /-- columns -/
  R : Nat
  /-- `L[m][k][r]`: mode, node, column -/
  L : Array (Array (Array Int))
  /-- constant row -/
  kap : Array Int

def dot (a b : Array Int) : Nat → Int → Int
  | 0, z => z
  | r + 1, z => dot a b r (z + a[r]! * b[r]!)
/-- `2^32` times the matrix of mode `m` at the nodes `k`, `l` -/
def Cer.mat (c : Cer) (m k l : Nat) : Int := dot (c.L[m]!)[k]! (c.L[m]!)[l]! c.R 0
/-- `∑ A m * d[m t + O m]` -/
def ksum (A O d : Array Nat) (t : Nat) : Nat → Nat → Nat
  | 0, z => z
  | m + 1, z => ksum A O d t m (z + A[m]! * d[(m * t + O[m]!) % 2048]!)
/-- `∑ A m * 79 m²` -/
def esum (A : Array Nat) : Nat → Nat → Nat
  | 0, z => z
  | m + 1, z => esum A m (z + A[m]! * (79 * (m * m)))
/-- `∑ (A m - 1)` -/
def asum (A : Array Nat) : Nat → Nat → Nat
  | 0, z => z
  | m + 1, z => asum A m (z + (A[m]! - 1))
/-- the kernel at the nodes `k`, `l` and the angles, with the error of the chords, plus `o` -/
def Cer.krow (c : Cer) (d : Array Nat) (o k l : Nat) : Array Nat :=
  let M := (Array.range c.NM).map fun m => c.mat m k l
  let A := M.map fun x => x.natAbs / 256 + 1
  let O := M.map fun x => if x < 0 then 1024 else 0
  let b := o * 17179869184 + esum A c.NM 0; let s := asum A c.NM 0 * 67108864
  (Array.range 1025).map fun t => (ksum A O d t c.NM b - s) / 17179869184 + 1

/-- arrays over the pairs `j ≤ i < m`, computed by one task for every `i` -/
def tri {α : Type} (m : Nat) (f : Nat → Array α) : Array α :=
  ((List.range m).map fun i => Task.spawn fun _ => f i).foldl (fun a t => a ++ t.get) #[]

def Cer.mkK (c : Cer) (o : Nat) : Array (Array Nat) :=
  let d := mkCd; tri c.N.size fun k => (Array.range (k + 1)).map fun l => c.krow d o k l

/-! ## Interpolation to the merged nodes -/
/-- last cell of the nodes `Y` that begins at or before `x` -/
def locG (Y : Array Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if Y[n + 1]! ≤ x then n + 1 else locG Y x n
def loc (Y : Array Nat) (x : Nat) : Nat := locG Y x (Y.size - 2)
/-- `u` at `0`, `v` at `w`: value at `a`, rounded up -/
@[inline] def iu (w a u v : Nat) : Nat := ((w - a) * u + a * v + (w - 1)) / w
def rowI (w a : Nat) (r s : Array Nat) : Array Nat := if a = 0 then r else (Array.range 1025).map fun t => iu w a r[t]! s[t]!
def rowT (tv : Nat → Nat → Nat → Nat) (w a k l : Nat) : Array Nat :=
  let k' := max k l; let l' := min k l
  if a = 0 then (Array.range 1025).map fun t => tv k' l' t else
  let k'' := max (k + 1) l; let l'' := min (k + 1) l
  (Array.range 1025).map fun t => iu w a (tv k' l' t) (tv k'' l'' t)

/-- merged node, at least the first positive one -/
@[inline] def cl (X : Array Nat) (i : Nat) : Nat := max X[i]! X[1]!

/-- the rows of the merged node `i` -/
def mkRows (N Y X : Array Nat) (lN lT : Array Nat) (K : Array (Array Nat)) (tv : Nat → Nat → Nat → Nat) (i : Nat) : Array (Array Nat) :=
  let x := cl X i; let k := lN[i]!; let w := N[k + 1]! - N[k]!; let a := x - N[k]!
  let RK := (Array.range (k + 2)).map fun l => rowI w a K[pid k l]! K[pid (k + 1) l]!
  let k' := lT[i]!; let w' := Y[k' + 1]! - Y[k']!; let a' := x - Y[k']!
  let RT := (Array.range (k' + 2)).map fun l => rowT tv w' a' k' l
  (Array.range (i + 1)).map fun j =>
    let y := cl X j; let l := lN[j]!; let l' := lT[j]!
    let r := rowI (N[l + 1]! - N[l]!) (y - N[l]!) RK[l]! RK[l + 1]!
    let s := rowI (Y[l' + 1]! - Y[l']!) (y - Y[l']!) RT[l']! RT[l' + 1]!
    (Array.range 1025).map fun t => r[t]! + (s[t]! + 1) / 2

def blk (r : Array Nat) : Array Nat := (Array.range 64).map fun b => mx r 16 (16 * b) 0

/-! ## The sides -/
/-- fine point `g` of the merged nodes -/
@[inline] def zf (X : Array Nat) (g : Nat) : Nat := X[g / 4096]! * (4096 - g % 4096) + X.getD (g / 4096 + 1) 0 * (g % 4096)
/-- `∑ₘ` of the matrices -/
def msum (c : Cer) (k l : Nat) : Nat → Int → Int
  | 0, z => z
  | m + 1, z => msum c k l m (z + c.mat m k l)
def Cer.lin (c : Cer) (k : Nat) : Int := 2 * dot c.kap (c.L[0]!)[k]! c.R 0
/-- `2^16 dg` at the place `a` of `W` of a cell, rounded up -/
def dgU (d0 d1 d2 l0 l1 : Int) (W a : Int) : Int :=
  ((W - a) * (W - a) * d0 + 2 * (a * (W - a)) * d1 + a * a * d2 + W * ((W - a) * l0 + a * l1)) / (65536 * (W * W)) + 1
/-- the majorant of the side function at the fine points of the merged cell `i`, plus `2^26` -/
def mkU (N X lN : Array Nat) (D0 D1 Dl V : Array Int) (i : Nat) : Array Nat :=
  let k := lN[i]!; let W : Int := ((N[k + 1]! - N[k]!) * 4096 : Nat)
  let d0 := D0[k]!; let d1 := D1[k]!; let d2 := D0[k + 1]!; let l0 := Dl[k]!; let l1 := Dl[k + 1]!
  (Array.range 4097).map fun e =>
    let a : Int := (cl X i * (4096 - e) + cl X (i + 1) * e - N[k]! * 4096 : Nat)
    ((V[4096 * i + e]! + dgU d0 d1 d2 l0 l1 W a) / 13 + 67108865).toNat
/-- the largest excess of `u` over the chord from `A` to `B`, rounded up -/
def exc (u : Array Nat) (k0 n A B : Nat) : Nat → Nat → Nat
  | 0, z => z
  | s + 1, z => exc u k0 n A B s (max z ((u[k0 + s]! * n - (A * (n - s) + B * s) + (n - 1)) / n))
def ent (u : Array Nat) (q : Nat) : Nat :=
  let h := q / 2; let l := Nat.log2 h; let j := h - 2 ^ l; let n := 2 ^ (12 - l); let k0 := j * n
  let A := u[k0]!; let B := u[k0 + n]!
  (if q % 2 = 0 then A else B) + exc u k0 n A B n 0
def mkM (c : Cer) (X lN : Array Nat) (V : Array Int) : Array (Array Nat) :=
  let n := c.N.size
  let D0 := (Array.range n).map fun k => msum c k k c.NM 0
  let D1 := (Array.range (n - 1)).map fun k => msum c k (k + 1) c.NM 0
  let Dl := (Array.range n).map fun k => c.lin k
  tri (X.size - 1) fun i => let u := mkU c.N X lN D0 D1 Dl V i; #[(Array.range 16384).map (ent u)]

/-! ## Everything -/
/-- the data -/
structure Inp where
  c : Cer
  /-- merged nodes -/
  X : Array Nat
  /-- nodes of `tv` -/
  Y : Array Nat
  /-- half the constant of `tv` -/
  oT : Nat
  /-- values of `2^16 S` at the fine points -/
  V : Array Int
  /-- `2^32 C0` -/
  c0 : Int

def Inp.lN (I : Inp) : Array Nat := (Array.range I.X.size).map fun i => loc I.c.N (cl I.X i)
def Inp.lT (I : Inp) : Array Nat := (Array.range I.X.size).map fun i => loc I.Y (cl I.X i)
/-- the threshold -/
def Inp.thr (I : Inp) : Int := 222928181554839552 - (3 * 256 * (I.c0 + dot I.c.kap I.c.kap I.c.R 0) / 182 + 2)

def mkDat (I : Inp) (tv : Nat → Nat → Nat → Nat) (raise : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Dat :=
  let lN := I.lN; let lT := I.lT
  let K := I.c.mkK (67108864 - I.oT)
  let F := tri I.X.size (mkRows I.c.N I.Y I.X lN lT K tv)
  { m := I.X.size, X := I.X, C := mkC, F := F
    G := tri I.X.size fun i => (Array.range (i + 1)).map fun j => blk F[pid i j]!
    M := mkM I.c I.X lN I.V, Z := raise, T := I.thr.toNat }

/-- the first `n` entries increase -/
def incr (Y : Array Nat) (n : Nat) : Bool := (List.range (n - 1)).all fun i => Nat.blt Y[i]! Y[i + 1]!
/-- every merged cell lies in the cell `l[i]` of `Y`, and these cells are in order -/
def cells (X Y l : Array Nat) : Bool :=
  Nat.ble 2 Y.size && (List.range (X.size - 1)).all (fun i => let k := l[i]!
    Nat.blt (k + 1) Y.size && Nat.ble Y[k]! (cl X i) && Nat.ble (cl X (i + 1)) Y[k + 1]!) &&
  (List.range X.size).all fun i => let k := l[i]!
    Nat.blt (k + 1) Y.size && Nat.ble Y[k]! (cl X i) && Nat.ble (cl X i) Y[k + 1]! && (List.range (i + 1)).all fun j => Nat.ble l[j]! k
/-- **the check of the data** -/
def Inp.chk (I : Inp) : Bool :=
  Nat.ble 3 I.X.size && Nat.beq I.X[0]! 0 && incr I.X I.X.size && Nat.ble I.X[I.X.size - 1]! 17179869184 && Nat.ble 15032385536 I.X[I.X.size - 1]! &&
  incr I.c.N I.c.N.size && Nat.beq I.c.N[0]! I.X[1]! && incr I.Y I.Y.size && Nat.ble I.oT 67108864 &&
  cells I.X I.c.N I.lN && cells I.X I.Y I.lT && (List.range 4096).all (fun g => decide (I.V[g]! = I.V[4096]!)) && decide (0 < I.thr)

/-! ## The one-side bound from runs of cells -/
/-- a run: half width of the cells, begin, values; unit of lengths and values `2^-25` (as `One.Run`) -/
structure Rn where
  a : Nat
  b : Nat
  s : Array Int
/-- end `i` of the cells, unit `2^-40` -/
@[inline] def Rn.e (R : Rn) (i : Nat) : Nat := (R.b + 2 * R.a * i) * 32768
/-- `10000 √3 a ≤ b` -/
@[inline] def leK (a b : Int) : Bool := decide ((if 0 ≤ a then 17320508076 else 17320508075) * a ≤ 1000000 * b)
/-- at the point `x` of the cell `i` of the run and the fine cell `g` -/
def at1 (X : Array Nat) (V : Array Int) (R : Rn) (i g x : Nat) : Bool :=
  let z0 := zf X g; let w : Int := (zf X (g + 1) - z0 : Nat); let y : Int := (x - z0 : Nat)
  let e := R.e i; let h : Int := (2 * R.a * 32768 : Nat); let u : Int := (x - e : Nat)
  leK (((h - u) * R.s[i]! + u * R.s[i + 1]!) * w) (((w - y) * V[g]! + y * V[g + 1]!) * h * 512)
/-- common points of the cells of the run from `i` on and the fine cells from `g` on; `G` fine cells -/
def walk (X : Array Nat) (V : Array Int) (G : Nat) (R : Rn) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, i, g =>
    let e0 := R.e i; let e1 := R.e (i + 1); let z0 := zf X g; let z1 := zf X (g + 1)
    let lo := max e0 z0; let hi := min e1 z1
    Nat.ble lo hi && at1 X V R i g lo && at1 X V R i g hi &&
      if e1 ≤ z1 then (if i + 2 = R.s.size then true else walk X V G R n (i + 1) g)
      else if g + 1 = G then true else walk X V G R n i (g + 1)
/-- a fine cell at which the walk begins -/
def beg (X : Array Nat) (x : Nat) : Nat :=
  let i := loc X (x / 4096); let z := X[i]! * 4096; let w := X[i + 1]! - X[i]!; min (4096 * i + 4095) (4096 * i + (x - z) / w)
def okS (X : Array Nat) (V : Array Int) (R : Rn) : Bool :=
  let G := 4096 * (X.size - 1); let g := beg X (R.e 0)
  Nat.blt 0 R.a && Nat.ble 2 R.s.size && Nat.blt g G && Nat.ble (zf X g) (R.e 0) && walk X V G R (R.s.size + G + 1) 0 g
def okV (X : Array Nat) (V : Array Int) (l : List Rn) : Bool := (l.map fun R => Task.spawn fun _ => okS X V R).all Task.get

/-- `2^16 * 10000 √3 * v / 2^25`, `v = p / q`, rounded up -/
def upK (p q : Int) : Int := ((if 0 ≤ p then 17320508076 else 17320508075) * p) / (512000000 * q) + 1
/-- values at the fine points: nothing is proved, `okV` tests the result -/
def mkV (X : Array Nat) (l : List Rn) : Array Int := Id.run do
  let G := 4096 * (X.size - 1)
  let mut V : Array Int := Array.replicate (G + 1) (-1000000000)
  for R in l do
    if R.e 0 ≤ zf X G then
      let mut g := beg X (R.e 0)
      let h : Int := (2 * R.a * 32768 : Nat)
      for i in [0:R.s.size - 1] do
        let e0 := R.e i; let e1 := R.e (i + 1); let v0 := R.s[i]!; let v1 := R.s[i + 1]!
        while g ≤ G && zf X g ≤ e1 do
          let z := zf X g
          if e0 ≤ z then
            let u : Int := (z - e0 : Nat); let v := upK ((h - u) * v0 + u * v1) h
            V := V.modify g (max v)
          g := g + 1
        g := g - 1
  for R in l do
    if R.e 0 ≤ zf X G then
      let mut g := beg X (R.e 0)
      for i in [0:R.s.size] do
        let x := R.e i
        while g + 1 < G && zf X (g + 1) ≤ x do g := g + 1
        let z0 := zf X g; let z1 := zf X (g + 1)
        if z0 < x && x < z1 then
          let w : Int := (z1 - z0 : Nat); let y : Int := (x - z0 : Nat)
          let d := upK R.s[i]! 1 - ((w - y) * V[g]! + y * V[g + 1]!) / w
          if 0 < d then V := (V.modify g (· + d)).modify (g + 1) (· + d)
  let t := (Array.range 4097).foldl (fun z g => max z V[g]!) V[4096]!
  for g in [0:4097] do V := V.set! g t
  return V
end SigmaFifteen.Tri.K
