import Solutions.Sigma15.SxPTan
import Solutions.Sigma15.SxPGeo
/-!
# A tangent arc from plain coefficients

`Num.tan` reads the coefficients of three polynomials from lanes of a number of 3360 bits. Here they are computed one by one: `U`, `V` in words, `G` in integers (all its terms are multiples of `2 ^ 57`).
-/
set_option autoImplicit false
namespace SigmaFifteen.Sx
open I
open SigmaFifteen.Num (cdiv adist nmax Tan c0 errG)
@[noinline] def K57 : Nat := 2 ^ 57
@[noinline] def K83 : Int := 2 ^ 83
/-- `13 c0` -/
@[noinline] def K13 : Int := 13 * 2 ^ 158
@[noinline] def K13n : Nat := 13 * 2 ^ 158
@[noinline] def K6 : Nat := 6 * 2 ^ 100
@[noinline] def K96 : Nat := 2 ^ 96
@[noinline] def K580 : Nat := 5 * 2 ^ 80
@[noinline] def K40 : Nat := 2 ^ 40
/-- `tanT` from numbers: `X`, `Y`, `vz` the absolute linear coefficients, `s6` six times the mean of `- G` (or `0`), `ab` the sum of the absolute coefficients of degree 1 and 2 -/
def tanT0 (X Y vz s6 ab : Nat) (zn : Bool) (eg gm lc dl w fc df : Nat) (ok : Bool) : Tan :=
  let cm := (gm * (lc + dl)) >>> 28 + (w * w) >>> 39 + 2; let W2 := (w * w * 65) >>> 7 + 1; let M := nmax X Y
  let P0 := (M * lc) >>> 100; let v := (vz * lc) >>> 100; let C2 := (cm * cm) / 22 + 1; let P := nmax P0 (nmax (v / 2) T44)
  let m := (s6 * lc) / K6 + W2 + C2; let m' := m + 2 * v
  ⟨ok && Nat.ble cm T37, fc, df, cond zn m m', cond zn m' m, (K13n * lc) / K6 + v, P, v,
    ((ab - M - vz) * lc) >>> 100 + (eg * (lc + dl)) * 4096 + (gm * dl) * 4096 + W2 + C2 + (P - P0) + cm * 2048 + 8⟩
/-- `tanA` from numbers: `g` bounds `G`; `cU ± rU`, `cV ± rV` twice the ranges of `U`, `V` -/
def tanA0 (b : Num.Box) (C : Num.Cell) (a : Nat) (g : Nat) (cU : Int) (rU : Nat) (cV : Int) (rV : Nat) (T : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Tan) : Tan :=
  let ek := b.eY + C.k0 + 4
  let uc := cU.natAbs >>> 29 + 1; let ur := rU >>> 29 + ek; let vc := cV.natAbs >>> 29; let vr := rV >>> 29 + ek
  let Rlo := uc - ur; let Rh := uc + ur; let eg := errG b C 0 g
  let vs := vc * K40; let x := vs / Rlo
  let w := ((vc + vr) * K40) / Rlo + 1; let gm := g + eg
  let Rhi := Rh + ((Rh * w) >>> 40 * w) >>> 40 + 2
  let l1 := K96 / (C.rl * Rlo) + 1; let l0 := K96 / (C.rp * Rhi); let dl := (l1 - l0) / 2 + 1
  T eg gm (l0 + dl) dl w (cond (decide (cV < 0)) (a * STEP + x) (a * STEP - x)) ((vr * K40) / Rlo + x - vs / Rhi + (w * w * w) / K580 + 160)
    (decide (cU + (2 * (ur * 268435456) : Nat) < 0) && Nat.blt 134217728 Rlo && Nat.ble w T37 && Nat.ble gm 268435456 && Nat.ble x (a * STEP))
@[inline] def co1 (c s : I B28) (a b : I BT) : Int := (add (mul c a) (mul s b)).x.toInt
@[inline] def co0 (c s : I B28) (X J : I BL) (a b : I BY) : Int := (mul c (sub X a)).x.toInt + (mul s (sub J b)).x.toInt
@[inline] def na (x : Int) : Nat := x.natAbs
/-- the tangent arc from the coefficients of `G / 2 ^ 57`, `U`, `V` (those of degree 1 and 2 of `U`, `V` up to the common sign) -/
def tanI (b : Num.Box) (C : Num.Cell) (a : Nat) (gb gx gy gz g1 g2 g3 g4 g5 g6 ub ux uy u1 u2 u3 vb vx vy v1 v2 v3 : Int) : Tan :=
  let X := na gx * K57; let Y := na gy * K57; let Z := na gz * K57
  let q := (na g1 + na g3 + na g6) * K57; let ab := X + Y + Z + q + (na g2 + na g4 + na g5) * K57
  let g := (na (2 * gb + g1 + g3 + g6) * K57 + (2 * ab - q)) >>> 113 + 1
  let s6 := (K13 - (6 * gb + 2 * g1 + 2 * g3 + 3 * g6) * K57).toNat
  let zn := decide (gz < 0)
  tanA0 b C a g (2 * ub - u1 - u3) (2 * (na ux + na uy + na u1 + na u2 + na u3) - (na u1 + na u3)) (2 * vb - v1 - v3) (2 * (na vx + na vy + na v1 + na v2 + na v3) - (na v1 + na v3))
    (fun eg gm lc dl w fc df ok => tanT0 X Y Z s6 ab zn eg gm lc dl w fc df ok)
@[inline] def t1 (X J : I BL) (a b : I BT) : Int := (add (mul X a) (mul J b)).x.toInt * 268435456
@[inline] def t0 (X J : I BL) (a b : I BY) : Int := ((mul X a).x.toInt + (mul J b).x.toInt) * 268435456
@[inline] def iv {A : Nat} (x : I A) : Int := x.x.toInt
/-- the tangent arc at the table angle `a` with the cosine `c`, the sine `s` -/
def tanC (C : Ce) (B : Bx) (D : Dk) (c s : I B28) (a : Nat) : Tan :=
  let n := neg s; let X := D.X; let J := D.J
  let ub := co0 c s X J B.X.a B.Y.a; let ux := co1 c s B.X.b B.Y.b; let uy := co1 c s B.X.c B.Y.c; let u1 := co1 c s B.X.d B.Y.d; let u2 := co1 c s B.X.e B.Y.e; let u3 := co1 c s B.X.f B.Y.f
  let vb := co0 c n J X B.Y.a B.X.a; let vx := co1 c n B.Y.b B.X.b; let vy := co1 c n B.Y.c B.X.c; let v1 := co1 c n B.Y.d B.X.d; let v2 := co1 c n B.Y.e B.X.e; let v3 := co1 c n B.Y.f B.X.f
  let r := iv C.R.a; let h := iv C.R.z
  tanI B.b C.C a (r * r * 134217728 + (D.n : Int) * K83 - t0 X J B.X.a B.Y.a + r * ub) (- t1 X J B.X.b B.Y.b - r * ux) (- t1 X J B.X.c B.Y.c - r * uy) (r * h * 268435456 + h * ub)
    (- t1 X J B.X.d B.Y.d - r * u1) (- t1 X J B.X.e B.Y.e - r * u2) (- t1 X J B.X.f B.Y.f - r * u3) (h * ux) (h * uy) (h * h * 134217728) ub ux uy u1 u2 u3 vb vx vy v1 v2 v3
end SigmaFifteen.Sx
