import Solutions.Sigma15R.PrF
/-! # Affine forms of `√q`, `arctan y` and `√3 a` (program, no Mathlib)

Units `2^-26`, as in `PrF`. Each result is `C + (x - c) k / 2^30` with the center value `C`, the derivative `k / 2^30` at the center and a bound `E` of the rest (`stp`).
The rest of second order of the root has one sign, and so has the main part of that of the arctangent; the center is shifted by half of it. Soundness: `PrU.lean`. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
namespace U
abbrev T40 : Nat := 1099511627776
abbrev n1 : I64 1 := ⟨1, by decide⟩
/-- `l k / 2^30`, rounded to the nearest -/
@[inline] def rl (l : I64 BB) (k : I64 2147483648) : I64 2147483649 := I64.wk (shr 30 ((l.mul k).add (⟨536870912, by decide⟩ : I64 536870912))) 2147483649
/-- a step of first order: center value `C`, slope `k / 2^30`, rest `E` -/
@[inline] def stp (a : TM) (ok : Bool) (C : I64 T40) (k : I64 2147483648) (E : I64 T40) : TM :=
  TM.mk6 (a.ok && ok) C (rl a.l0 k) (rl a.l1 k) (rl a.l2 k) (rl a.l3 k) (((shr 30 (a.r.mul (ab k))).add E).add (⟨3, by decide⟩ : I64 3))
/-- a value that should be at most `2^30` -/
@[inline] def ft {a : Nat} (x : I64 a) : Bool := TM.fit x.v

/-! ## The square root -/
/-- the integer root, by floating point; tested by `chk` -/
@[inline] def rt (V : Int64) : I64 536870912 := I64.cut 536870912 (Float.sqrt V.toFloat).toInt64 (-536870912) 536870912
abbrev T55 : I64 36028797018963968 := ⟨36028797018963968, by decide⟩
abbrev n2 : I64 2 := ⟨2, by decide⟩
/-- with the root `s` of the center -/
@[inline] def sqrtAt (Q : TM) (s : I64 536870912) : TM :=
  if hs : (16777216 : Int64) ≤ s.v then
    have h1 : (1 : Int64) ≤ s.v := Int64.le_trans (by decide) hs
    let k := I64.cut 2147483648 (dv T55 s h1).v (-2147483648) 2147483648
    let N := (Q.L.mul TM.S1).add (s.mul n2)
    let m := (s.mul n2).sub ((dv N s h1).add n1)
    if hm : (1 : Int64) ≤ m.v then
      let D0 := (dv N m hm).add n1
      let D := TM.cutB D0.v
      let g := shr 2 (dv (D.mul D) s h1)
      let h := TM.cutB g.v
      stp Q (ft D0 && ft g && I64.le (ab ((Q.c.mul TM.S1).sub (s.mul s))) (s.mul n2)) (I64.wk ((s.sub h).sub n1) T40) k (I64.wk (h.add (⟨3, by decide⟩ : I64 3)) T40)
    else TM.bad
  else TM.bad
def sqrtTM (Q : TM) : TM :=
  if (4194304 : Int64) ≤ Q.lo.v ∧ Q.hi.v ≤ (1073741824 : Int64) then sqrtAt Q (rt (Q.c.mul TM.S1).v) else TM.bad

/-! ## The arctangent -/
/-- `arctan (j / 8)`, unit `2^-32`, for `j = -8 … 8` -/
def atT : Array Int64 := #[-3373259426, -3087351340, -2763816217, -2399165791, -1991351318, -1540908296, -1052175346, -534100635, 0,
  534100635, 1052175346, 1540908296, 1991351318, 2399165791, 2763816217, 3087351340, 3373259426]
@[inline] def at8 {a : Nat} (i : I64 a) : I64 4294967296 := I64.cut 4294967296 (atT.getD i.v.toNatClampNeg 0) (-4294967296) 4294967296
abbrev n32 : I64 4294967296 := ⟨4294967296, by decide⟩
/-- `d - d^3/3 + d^5/5`, unit `2^-32` -/
@[inline] def pl (d : I64 536870912) : I64 1073741824 :=
  let d2 := shr 32 (d.mul d)
  let w := (⟨1431655765, by decide⟩ : I64 1431655765).sub (shr 32 (d2.mul (⟨858993459, by decide⟩ : I64 858993459)))
  I64.wk (d.sub (shr 32 ((shr 32 (w.mul d2)).mul d))) 1073741824
/-- the nearest multiple of `1/8` -/
@[inline] def j8 (X : I64 SS) : I64 9 := I64.wk (shr 23 (X.add (⟨4194304, by decide⟩ : I64 4194304))) 9
/-- the arctangent of `X / 2^26`, for `|X| ≤ 2^26` -/
@[inline] def atC (X : I64 SS) : I64 268435456 :=
  let j := j8 X
  let N := I64.cut 33554432 ((X.mul (⟨8, by decide⟩ : I64 8)).sub (j.mul TM.S1)).v (-33554432) 33554432
  let M := (⟨536870912, by decide⟩ : I64 536870912).add (X.mul j)
  if h : (1 : Int64) ≤ M.v then
    let d := I64.cut 536870912 (dv (N.mul n32) M h).v (-536870912) 536870912
    I64.wk (shr 6 (((at8 (j.add (⟨8, by decide⟩ : I64 8))).add (pl d)).add (⟨32, by decide⟩ : I64 32))) 268435456
  else ⟨0, by decide⟩
abbrev T52 : I64 4503599627370496 := ⟨4503599627370496, by decide⟩
abbrev T60 : I64 1152921504606846976 := ⟨1152921504606846976, by decide⟩
abbrev T30 : I64 1073741824 := ⟨1073741824, by decide⟩
abbrev cutS {a : Nat} (x : I64 a) : I64 SS := I64.cut SS x.v (-67108864) 67108864
abbrev M60 : Nat := 1152921504606846976
@[inline] def nT (X : I64 SS) : I64 2147483649 := I64.wk (shr 22 ((X.mul X).add T52)) 2147483649
/-- a lower bound of `1 + x y`, unit `2^-30` -/
@[inline] def mT (X L : I64 SS) : I64 4294967296 := I64.wk (shr 22 (((X.mul X).add T52).sub ((ab X).mul L))) 4294967296
/-- `1 / (1 + x^2)`, unit `2^-30` -/
@[inline] def kT (n : I64 2147483649) (h : (1 : Int64) ≤ n.v) : I64 1073741824 := I64.cut 1073741824 (dv T60 n h).v (-1073741824) 1073741824
/-- half of the part of second order -/
@[inline] def h2T (X L : I64 SS) (k : I64 1073741824) (m : I64 4294967296) (h : (1 : Int64) ≤ m.v) : I64 M60 :=
  let w0 := (shr 22 (L.mul L)).add n1
  let w1 := (shr 26 (w0.mul (ab X))).add n1
  let w2 := (shr 30 (w1.mul (k.add n1))).add n1
  let w3 := (dv (w2.mul T30) m h).add n1
  I64.wk ((shr 5 w3).add n1) M60
/-- a bound of the difference of the arctangents -/
@[inline] def dT0 (L : I64 SS) (m : I64 4294967296) (h : (1 : Int64) ≤ m.v) : I64 M60 := I64.wk ((dv (L.mul T30) m h).add n1) M60
/-- a third of the cube -/
@[inline] def b3T (D : I64 134217728) : I64 1073741824 :=
  let D2 := (shr 26 (D.mul D)).add n1
  let D3 := (shr 26 (D2.mul D)).add n1
  I64.wk ((shr 32 (D3.mul (⟨1431655766, by decide⟩ : I64 1431655766))).add n1) 1073741824
/-- with the center `X` and the half range `L` of `Y` -/
@[inline] def atanAt (Y : TM) (X L : I64 SS) : TM :=
  let n := nT X
  let m := mT X L
  if hm : (1 : Int64) ≤ n.v ∧ (1 : Int64) ≤ m.v then
    let k := kT n hm.1
    let h0 := h2T X L k m hm.2
    let H := TM.cutB h0.v
    let D0 := dT0 L m hm.2
    let b := b3T (I64.cut 134217728 D0.v (-134217728) 134217728)
    stp Y (ft h0 && I64.le D0 (⟨134217728, by decide⟩ : I64 134217728)) (if X.v < 0 then I64.wk ((atC X).add H) T40 else I64.wk ((atC X).sub H) T40) (I64.wk k 2147483648) (I64.wk ((H.add b).add n1) T40)
  else TM.bad
def atanTM (Y : TM) : TM :=
  if (-67108864 : Int64) ≤ Y.lo.v ∧ Y.hi.v ≤ (67108864 : Int64) then atanAt Y (cutS Y.c) (cutS Y.L) else TM.bad

/-! ## Times `√3` -/
abbrev K3 : I64 2147483648 := ⟨1859775393, by decide⟩
def s3TM (a : TM) : TM := stp a true (I64.wk (rl a.c K3) T40) K3 (I64.wk ((shr 30 ((ab a.c).add a.L)).add n1) T40)
end U
export U (sqrtTM atanTM s3TM)
end SigmaFifteen.FarR.Pair
