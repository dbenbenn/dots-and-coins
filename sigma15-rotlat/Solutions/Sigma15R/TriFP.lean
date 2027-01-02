import Solutions.Sigma15.TriKP
import Solutions.Sigma15.TriQ
/-! # Triangles with far sides: the program

One far side: boxes of two near sides, the angle between them from the least step that allows a third side of at least 56, blocks of 32 steps.
Two far sides: parts of the third side. Three far sides: one number.
Units: values `2^-16` (sums `2^-40`) of train units, distances `2^-40`. No Mathlib here. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR
open SigmaFifteen.Tri SigmaFifteen.Tri.K

/-- far data: row `2^16 t` of the certificate beyond 56, and the constants of `FarBounds` -/
structure FarC where
  tf : Array Int
  t1 : Int
  t2 : Int
  t3 : Int
  B : Int
  E : List (Nat × Nat × Int)
  J : List (Nat × Nat × Int)

/-- largest value of cells of the list that cover `[p, b]` (unit `2^-40`), in the order of the list -/
def cov : List (Nat × Nat × Int) → Nat → Nat → Option Int
  | [], _, _ => none
  | c :: l, p, b =>
    if Nat.ble (c.1 * 4096) p && Nat.ble p (c.2.1 * 4096) then
      if Nat.ble b (c.2.1 * 4096) then some c.2.2 else
        match cov l (c.2.1 * 4096) b with
        | none => none
        | some v => some (max c.2.2 v)
    else cov l p b

/-- what is allowed for the far terms of a triangle with one far side, `e` : value of a cell of `E` or nothing -/
def gOne (t1 t3 B : Int) (e : Option Int) : Int := let a := min (t1 + 2 * B) (t3 + B); match e with | none => a | some e => min a (e + B)
/-- the same for two far sides, `j` : value of a cell of `J` -/
def gTwo (t2 t3 B : Int) (e j : Option Int) : Int :=
  let a := min (2 * t3 + B) (2 * t2 + 2 * B)
  let a := match e with | none => a | some e => min a (2 * e + B)
  match j with | none => a | some j => min a j

/-! ## Numbers of the certificate -/
def FarC.pf (C : FarC) (c : Cer) (k : Nat) : Int := dot C.tf (c.L[0]!)[k]! c.R 0
/-- kernel between a far point and the merged nodes, rounded up -/
def FarC.mkPn (C : FarC) (I : Inp) : Array Int :=
  let lN := I.lN
  (Array.range I.X.size).map fun i =>
    let k := lN[i]!; let w : Int := (I.c.N[k + 1]! - I.c.N[k]! : Nat); let a : Int := (cl I.X i - I.c.N[k]! : Nat)
    ((w - a) * C.pf I.c k + a * C.pf I.c (k + 1)) / (65536 * w) + 1
/-- the constants: of a triangle, of a far side, of a pair of far sides, rounded up -/
def FarC.kb (_ : FarC) (I : Inp) : Int := 6 * (I.c0 + dot I.c.kap I.c.kap I.c.R 0) / 11927552 + 1
def FarC.kd (C : FarC) (I : Inp) : Int := 2 * (dot C.tf C.tf I.c.R 0 + 2 * dot I.c.kap C.tf I.c.R 0) / 851968 + 1
def FarC.kf (C : FarC) (I : Inp) : Int := dot C.tf C.tf I.c.R 0 / 65536 + 1

/-! ## One far side -/
/-- `2^40 * 56` -/
def W56 : Nat := 61572651155456
/-- the linear function of the nodes at the end `e` of a part, times `2^24` -/
@[inline] def lnv (P : Array Int) (I : Iv) (e : Nat) : Int := 4096 * ((4096 - I.a e : Nat) * P[I.i]! + (I.a e : Nat) * P[I.i + 1]!)
/-- the largest value of the vertex `(e, e')` over the blocks of angles from `s` on, `n` of them; `zs` : raises of the blocks -/
def cmx (D : Dat) (I J : Iv) (t0 e e' : Nat) (zs : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, z => z
  | n + 1, s, z =>
    let ta := max t0 (32 * s); let k := 32 * s + 33 - ta
    cmx D I J t0 e e' zs n (s + 1) (max z (mx (D.irow I J e e' ta k) k 0 0 + zs[s]! <<< 24))
/-- the entry `e` of the side -/
@[inline] def sde (D : Dat) (I : Iv) (e : Nat) : Nat := (D.M[I.i]!)[2 * (2 ^ I.l + I.j) + e]!
/-- the least step of the angle -/
def ang0 (D : Dat) (I J : Iv) : Nat :=
  let p0 := D.pt I 0; let p1 := D.pt I 1; let q0 := D.pt J 0; let q1 := D.pt J 1
  let g := min (min (guess p0 q0 W56) (guess p0 q1 W56)) (min (guess p1 q0 W56) (guess p1 q1 W56))
  min 1023 (D.dn p0 p1 q0 q1 W56 14 (min 1023 g.toUInt64.toNat) 1)
/-- all triangles with two sides in the box and a far one are good; `K` : constant without the far terms -/
def box1 (D : Dat) (P : Array Int) (C : FarC) (K : Int) (I J : Iv) : Bool :=
  let p0 := D.pt I 0; let p1 := D.pt I 1; let q0 := D.pt J 0; let q1 := D.pt J 1
  Nat.ble (p1 + q1) W56 || Nat.blt p1 q0 ||
    (let t0 := ang0 D I J; let s0 := t0 / 32
     let zs := (Array.range 32).map fun s => if s < s0 then 0 else D.Z I.i I.l I.j J.i J.l J.j (max t0 (32 * s)) (32 * s + 32)
     let G := (K + min (gOne C.t1 C.t3 C.B (cov C.E p0 p1)) (gOne C.t1 C.t3 C.B (cov C.E q0 q1))) * 16777216
     (List.range 2).all fun e => (List.range 2).all fun e' =>
       let v := cmx D I J t0 e e' zs (32 - s0) s0 0 + (sde D I e + sde D J e') <<< 24
       decide (2 * ((v : Int) + lnv P I e + lnv P J e') + G < 0))
def go1 (D : Dat) (P : Array Int) (C : FarC) (K : Int) : Nat → Iv → Iv → Bool
  | 0, _, _ => false
  | n + 1, I, J => box1 D P C K I J ||
    (let w := fun I : Iv => D.pt I 1 - D.pt I 0
     let a := decide (I.l < 12) && Nat.ble (w J) (20 * w I); let b := decide (J.l < 12) && Nat.ble (w I) (20 * w J)
     if a then
       if b then go1 D P C K n (I.kid 0) (J.kid 0) && go1 D P C K n (I.kid 0) (J.kid 1) && go1 D P C K n (I.kid 1) (J.kid 0) && go1 D P C K n (I.kid 1) (J.kid 1)
       else go1 D P C K n (I.kid 0) J && go1 D P C K n (I.kid 1) J
     else if b then go1 D P C K n I (J.kid 0) && go1 D P C K n I (J.kid 1) else false)

/-! ## Two and three far sides -/
def box2 (D : Dat) (P : Array Int) (C : FarC) (K : Int) (J : Iv) : Bool :=
  let q0 := D.pt J 0; let q1 := D.pt J 1
  let G := (K + gTwo C.t2 C.t3 C.B (cov C.E q0 q1) (cov C.J q0 q1)) * 16777216
  (List.range 2).all fun e => decide (2 * ((sde D J e <<< 24 : Nat) : Int) + 4 * lnv P J e + G < 0)
def go2 (D : Dat) (P : Array Int) (C : FarC) (K : Int) : Nat → Iv → Bool
  | 0, _ => false
  | n + 1, J => box2 D P C K J || (decide (J.l < 12) && (go2 D P C K n (J.kid 0) && go2 D P C K n (J.kid 1)))

/-! ## The checks -/
/-- constants without the far terms, offsets of the tables taken off -/
def FarC.k1 (C : FarC) (I : Inp) : Int := C.kb I + C.kd I - 402653184
def FarC.k2 (C : FarC) (I : Inp) : Int := C.kb I + 2 * C.kd I + 2 * C.kf I - 134217728
/-- three far sides, and all triangles with two -/
def far23 (D : Dat) (I : Inp) (C : FarC) : Bool :=
  decide (C.kb I + 3 * C.kd I + 6 * C.kf I + 3 * C.t3 < 0) &&
    (let P := C.mkPn I; let K := C.k2 I; (List.range (D.m - 1)).all fun i => go2 D P C K 13 ⟨i, 0, 0⟩)
/-- one far side, the larger near side in the cells from `i0` to `i1 - 1` -/
def far1 (D : Dat) (I : Inp) (C : FarC) (i0 i1 : Nat) : Bool :=
  let P := C.mkPn I; let K := C.k1 I
  let ts := (List.range (i1 - i0)).map fun i => Task.spawn fun _ => (List.range (i0 + i + 1)).all fun j => go1 D P C K 24 ⟨i0 + i, 0, 0⟩ ⟨j, 0, 0⟩
  ts.all Task.get
end SigmaFifteen.FarR
