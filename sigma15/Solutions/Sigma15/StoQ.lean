import Solutions.Sigma15.StoP
import Solutions.Sigma15.PrLane
/-!
# The pair table T against the computed rectangles: the program

A rectangle `[R, R + 256 u] x [S, S + 256 v]` (unit `2^-28`) with tables `V` at its corners (`n` angle cells on the circle, lanes of 64 bits, constant `o`) lies
below the table `Q` on the parts `a`, `b` of the cells `c`, `c'`. The parts begin and end at the offsets `X0`, `X1` and `Y0`, `Y1`.
-/
set_option autoImplicit false
namespace SigmaFifteen.Sto

structure Rct where
  c : Nat
  c' : Nat
  a : Nat
  b : Nat
  /-- distances from `0` to the first node, where the table is constant -/
  zp : Bool
  zq : Bool
  R : Nat
  u : Nat
  S : Nat
  v : Nat
  X0 : Nat
  X1 : Nat
  Y0 : Nat
  Y1 : Nat
  n : Nat
  V00 : Nat
  V01 : Nat
  V10 : Nat
  V11 : Nat

/-- end `e` of a side: place `al e / s` in the cell `c`, distance `R + X e` -/
def sideOK (Y : Array Nat) (c a s : Nat) (z : Bool) (R u X0 X1 : Nat) : Bool :=
  Nat.blt 0 u && Nat.ble X0 (256 * u) && Nat.ble X1 (256 * u) &&
  (if z then Nat.beq c 0 && Nat.beq (R + X0) 0 && Nat.beq (R + X1) Y[0]! else
    Nat.beq (s * (R + X0)) (s * Y[c]! + a * (Y[c + 1]! - Y[c]!)) && Nat.beq (s * (R + X1)) (s * Y[c]! + (a + 1) * (Y[c + 1]! - Y[c]!)))
/-- lanes of a packed table -/
def lanes (V n : Nat) : Array Nat := (Array.range (n + 1)).map fun k => (V >>> (64 * (k % n))) % 18446744073709551616
def lanesF (V n : Nat) : Array Nat := if n = 0 then lanes V n else let a := Pr.spl 64 n V (Array.emptyWithCapacity n); (Array.range (n + 1)).map fun k => a.getD (k % n) 0
@[csimp] theorem lanes_eqF : @lanes = @lanesF := by
  funext V n
  unfold lanesF
  split
  · rfl
  · unfold lanes
    dsimp only
    congr 1
    funext k
    rw [Pr.spl_get (Nat.mod_lt _ (by omega))]; rfl
/-- one corner of the parts: `G` is `D` times the table of the rectangle, `tt` is `E` times that of `Q`, `r` the raise -/
def domC (n o ku kd oT : Nat) (G : Array Nat) (D : Nat) (tt : Array Nat) (E : Nat) (r : Array Nat) : Bool :=
  let N := max n 2048; let rv := N / n; let rt := N / 2048
  let c1 := 60000 * ku * 65536; let c2 := 4722366482869645213696 * kd * n; let M := rv * D * (rt * E)
  let l0 := c2 * (2 * oT) * M; let r0 := c1 * o * M; let l1 := c1 * 65536 * (rt * E); let r1 := c2 * (rv * D); let r2 := c2 * 2 * M
  (List.range (N / 2)).all fun m =>
    let k := m / rv; let t := m / rt; let d := m % rv; let e := m % rt
    Nat.ble (l1 * ((rv - d) * G[k]! + d * G[k + 1]!) + l0) (r1 * ((rt - e) * tt[t]! + e * tt[t + 1]!) + r2 * r[t]! + r0) &&
    Nat.ble (l1 * ((rv - (d + 1)) * G[k]! + (d + 1) * G[k + 1]!) + l0) (r1 * ((rt - (e + 1)) * tt[t]! + (e + 1) * tt[t + 1]!) + r2 * r[t]! + r0)
/-- **the check of a rectangle** -/
def Tab.dom (Q : Tab) (o ku kd : Nat) (J : Rct) : Bool :=
  let s := Q.sp J.c J.c'; let U := 256 * J.u; let W := 256 * J.v; let n := J.n
  let L00 := lanes J.V00 n; let L01 := lanes J.V01 n; let L10 := lanes J.V10 n; let L11 := lanes J.V11 n
  let r := (Array.range 1024).map fun t => Q.rz J.c J.c' J.a J.b t
  let tw := fun k l t : Nat => Q.tv (max k l) (min k l) t
  sideOK Q.Y J.c J.a s J.zp J.R J.u J.X0 J.X1 && sideOK Q.Y J.c' J.b s J.zq J.S J.v J.Y0 J.Y1 &&
  Nat.blt 0 n && Nat.beq (max n 2048 % n) 0 && Nat.beq (max n 2048 % 2048) 0 && Nat.blt 0 kd && Nat.blt 0 s &&
  (List.range 2).all fun e => (List.range 2).all fun e' =>
    let x := if e = 0 then J.X0 else J.X1; let y := if e' = 0 then J.Y0 else J.Y1
    let al := if J.zp then 0 else J.a + e; let be := if J.zq then 0 else J.b + e'
    let G := (Array.range (n + 1)).map fun k => (U - x) * (W - y) * L00[k]! + (U - x) * y * L01[k]! + x * (W - y) * L10[k]! + x * y * L11[k]!
    let tt := (Array.range 1025).map fun t => (s - al) * (s - be) * tw J.c J.c' t + (s - al) * be * tw J.c (J.c' + 1) t + al * (s - be) * tw (J.c + 1) J.c' t + al * be * tw (J.c + 1) (J.c' + 1) t
    domC n o ku kd Q.oT G (U * W) tt (s * s) r
/-- the list has a rectangle for these parts -/
def hasB (l : List Rct) (c c' a b : Nat) (zp zq : Bool) : Bool :=
  l.any fun J => Nat.beq J.c c && Nat.beq J.c' c' && Nat.beq J.a a && Nat.beq J.b b && (J.zp == zp) && (J.zq == zq)
/-- the list covers the cell -/
def covB (Q : Tab) (l : List Rct) (c c' : Nat) : Bool :=
  let l := l.filter fun J => Nat.beq J.c c && Nat.beq J.c' c'
  (List.range (Q.sp c c')).all fun a => (List.range (if c = c' then a + 1 else Q.sp c c')).all fun b => hasB l c c' a b false false
/-- the list covers the strip -/
def covZ (Q : Tab) (l : List Rct) (c : Nat) : Bool := (List.range (Q.sp c 0)).all fun a => hasB l c 0 a 0 false true

end SigmaFifteen.Sto
