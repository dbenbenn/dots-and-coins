import SxPCell
import DataF
import DataN
set_option maxRecDepth 1000000
set_option autoImplicit false
open SigmaFifteen SigmaFifteen.Num
def hsF : List BinC := [H8_1_1_4.B0_0,H8_1_1_4.B0_1,H8_1_1_4.B0_2,H8_1_1_4.B3_4,H8_1_1_4.B5_6,H8_1_1_4.B7_7]
def hsN : List BinC := [H8_1_2_2.B0_0,H8_1_2_2.B0_1,H8_1_2_2.B0_2,H8_1_2_2.B3_4,H8_1_2_2.B5_6,H8_1_2_2.B7_7]
def lnF : List Nat := [Fa.N0_0,Fa.N0_1,Fa.N0_2,Fa.N3_4,Fa.N5_6,Fa.N7_7]
def lnN : List Nat := [Nc.N0_0,Nc.N0_1,Nc.N0_2,Nc.N3_4,Nc.N5_6,Nc.N7_7]
def WW : Float := 1.0
def S28T : Float := 268435456.0
/-- digits in units 1/4096 tile times 16: m0 m1 dl rs -/
def fin (n T : Nat) (A : Array Nat) : Array (Float × Float × Float × Float) := Id.run do
  let g (i f : Nat) : Float := (A[12 * (i % n) + f]!).toFloat
  let W := WW; let C := (g n 0)*0 + (A[12*n]!.toFloat - A[12*n+1]!.toFloat)
  let mut r := 0.0; let mut o := Array.replicate n (0.0,0.0,0.0,0.0)
  let q := T.toFloat * W
  for j in [0:n] do
    let i := n - 1 - j
    let f (e : Nat) : Float := (g i e - g i (e+2) + (g (i+n-1) (4+e) - g (i+n-1) (6+e)) - (g i (4+e) - g i (6+e))) / q + (r + C) / W
    o := o.set! i (f 0, f 1, g i 8 / q, g i 9 / q)
    r := r + g i 10 - g i 11
  return o

def deg : Float := 1.0 / S28T
def ev (p : Sx.P6) (u v : Float) : Float := Sx.fl p.a + Sx.fl p.b * u + Sx.fl p.c * v + Sx.fl p.d * u * u + Sx.fl p.e * u * v + Sx.fl p.f * v * v
/-- the arc of a disk at the point `(x, y)`, distance `r`: center and half width as angles, or nothing -/
def arc (lx ly x y r : Float) : Option (Float × Float) :=
  let px := x - lx; let py := y - ly; let R2 := px * px + py * py
  let k := (r * r + R2 - (x * x + y * y)) / (2 * r * R2.sqrt)
  if k ≥ 1 then none else some (Float.atan2 py px, Float.acos (max k (-1)))
def tw : Float := 2 * Sx.pi
/-- angle `a` turned next to `m` -/
def near (a m : Float) : Float := a + tw * ((m - a) / tw).round
instance : Inhabited Sx.Dk := ⟨⟨default, default, default, 0⟩⟩
instance : Inhabited Sx.Di := ⟨⟨default, 0, 0, 0, 0, 0, 0⟩⟩
/-- digits of `N` at one point: covered part of every tile taken away -/
def digs (cd : Sx.Cd) (n : Nat) (x y r w : Float) (D : Array Float) : Array Float := Id.run do
  let mut L : Array (Float × Float) := #[]
  let q := n.toFloat / tw
  for d in cd.ds do
    if let some (f, h) := arc d.lx d.ly x y r then
      let a := (f - h) * q; let b := (f + h) * q
      let t := n.toFloat * (a / n.toFloat).floor; let a := a - t; let b := b - t
      if b ≤ n.toFloat then L := L.push (a, b) else L := (L.push (a, n.toFloat)).push (0, b - n.toFloat)
  L := L.qsort (·.1 < ·.1)
  let mut e := 0.0; let mut D := D
  for (a, b) in L do
    let a := max a e
    if b > a then
      e := b
      let i0 := a.floor.toUInt64.toNat; let i1 := min (n-1) b.floor.toUInt64.toNat
      for i in [i0:i1+1] do
        let c := min b (i.toFloat + 1) - max a i.toFloat
        if c > 0 then D := D.modify i (· - w * c)
  return D
/-- is there `E`, `|E| ≤ dl`, periodic, `d i = E i - E (i-1) + ρ i`, `|ρ| ≤ rs`? largest violation of the propagated intervals (tolerance needed) -/
def feas (d dl rs : Array Float) : Float := Id.run do
  let n := d.size; let mut lo := -dl[n-1]!; let mut hi := dl[n-1]!; let mut x := -9.0
  for k in [0:2*n] do
    let i := k % n
    let l := max (lo + d[i]! - rs[i]!) (-dl[i]!); let h := min (hi + d[i]! + rs[i]!) dl[i]!
    x := max x (l - h)
    if l > h then let m := (l + h) / 2; lo := m; hi := m else lo := l; hi := h
  return x
