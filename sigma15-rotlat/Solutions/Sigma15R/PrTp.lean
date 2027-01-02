import Solutions.Sigma15R.PrF
import Solutions.Sigma15R.OneSumC
/-! # Affine forms of an angle and of the point `w = circ z ψ` (program, no Mathlib)

`ψ = π (vc + hv t₂) / 2^32`, `z = (zc + hz t₃) / 2^32`. Units `2^-26`, as in `PrF`. The functions `…I` take machine integers; `psiTM` … `xTM` take integers, test them and call these.
Cosine and sine of the center: from the table of cosines at the nearest `π j / 2^16`, with a step of first order. Soundness: `PrT.lean`. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
open SigmaFifteen.FarR.OneB.Sm (ct)

/-- `π`, unit `2^-30` -/
abbrev PI30 : I64 3373259426 := ⟨3373259426, by decide⟩
abbrev VV : Nat := 1073741824
abbrev HH : Nat := 16777216
abbrev ZZ : Nat := 17179869184
/-- a tested integer -/
@[inline] def rng (N : Nat) (x : Int) : Bool := decide (-(N : Int) ≤ x) && decide (x ≤ (N : Int))
theorem rng_h {N : Nat} {x : Int} (h : rng N x = true) (hN : N < 9223372036854775808) : (Int64.ofInt x).toInt = x ∧ (Int64.ofInt x).toInt.natAbs ≤ N := by
  unfold rng at h; rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
  have k : x.natAbs ≤ N := by omega
  have e := ofInt_ok k hN
  exact ⟨e, by rw [e]; exact k⟩
@[inline] def ofR {N : Nat} (x : Int) (h : rng N x = true) (hN : N < 9223372036854775808 := by decide) : I64 N := ⟨Int64.ofInt x, (rng_h h hN).2⟩
theorem z_ofR {N : Nat} (x : Int) (h : rng N x = true) (hN) : (ofR x h hN).z = x := (rng_h h hN).1

/-! ## The angle -/
def psiI (v : I64 VV) (h : I64 HH) : TM :=
  TM.mk6 true (shr 36 ((v.mul PI30).add (⟨34359738368, by decide⟩ : I64 34359738368))) TM.zz TM.zz
    (shr 36 ((h.mul PI30).add (⟨34359738368, by decide⟩ : I64 34359738368))) TM.zz (⟨2, by decide⟩ : I64 2)

/-! ## Cosine and sine -/
/-- the nearest point of the table -/
@[inline] def jT (v : I64 VV) : I64 16385 := shr 16 (v.add (⟨32768, by decide⟩ : I64 32768))
/-- the step from there, unit `2^-46` -/
@[inline] def dT (v : I64 VV) : I64 1686629714 :=
  shr 16 ((I64.cut 32768 (v.sub ((jT v).mul (⟨65536, by decide⟩ : I64 65536))).v (-32768) 32768).mul PI30)
/-- an entry of the table -/
@[inline] def tab {a : Nat} (i : I64 a) : I64 67108865 := I64.cut 67108865 (ct i.v.toNatClampNeg) (-67108865) 67108865
@[inline] def c0T (v : I64 VV) : I64 67108865 := tab ((⟨131072, by decide⟩ : I64 131072).add (jT v))
@[inline] def s0T (v : I64 VV) : I64 67108865 := tab ((⟨32768, by decide⟩ : I64 32768).sub (jT v))
abbrev h46 : I64 35184372088832 := ⟨35184372088832, by decide⟩
abbrev h40 : I64 549755813888 := ⟨549755813888, by decide⟩
/-- cosine and sine of the center, error below 1.8 -/
@[inline] def cT (v : I64 VV) : I64 67110475 := I64.wk ((c0T v).sub (shr 46 (((dT v).mul (s0T v)).add h46))) 67110475
@[inline] def sT (v : I64 VV) : I64 67110475 := I64.wk ((s0T v).add (shr 46 (((dT v).mul (c0T v)).add h46))) 67110475
/-- `π h / 2^32`, unit `2^-40` -/
@[inline] def hT (h : I64 HH) : I64 13493037705 := shr 22 (h.mul PI30)
/-- `(π h / 2^32)^2 / 2` rounded up, and the rounding -/
@[inline] def rT (h : I64 HH) : I64 5060 :=
  let e := (shr 6 (ab (hT h))).add (⟨2, by decide⟩ : I64 2)
  I64.wk ((shr 43 (e.mul e)).add (⟨4, by decide⟩ : I64 4)) 5060
@[inline] def cosI (v : I64 VV) (h : I64 HH) : TM :=
  TM.mk6 true (cT v) TM.zz TM.zz ((⟨0, by decide⟩ : I64 0).sub (shr 40 (((hT h).mul (sT v)).add h40))) TM.zz (rT h)
@[inline] def sinI (v : I64 VV) (h : I64 HH) : TM :=
  TM.mk6 true (sT v) TM.zz TM.zz (shr 40 (((hT h).mul (cT v)).add h40)) TM.zz (rT h)

/-! ## Coordinates -/
@[inline] def r6 (x : I64 ZZ) : I64 268435457 := shr 6 (x.add (⟨32, by decide⟩ : I64 32))
def xI (k : Fin 4) (c h : I64 ZZ) : TM :=
  let l := r6 h
  let g := fun i : Fin 4 => if k = i then l else (⟨0, by decide⟩ : I64 268435457)
  TM.mk6 true (r6 c) (g 0) (g 1) (g 2) (g 3) (⟨1, by decide⟩ : I64 1)
@[inline] def zI (c h : I64 ZZ) : TM := TM.mk6 true (r6 c) TM.zz TM.zz TM.zz (r6 h) (⟨1, by decide⟩ : I64 1)

/-! ## The point -/
/-- one unit more in the remainder -/
@[inline] def TM.wid (a : TM) : TM := TM.mk6 a.ok a.c a.l0 a.l1 a.l2 a.l3 (a.r.add (⟨1, by decide⟩ : I64 1))
/-- times `1 / √3 = 1239850262 / 2^31 + …` -/
@[inline] def TM.dsq3 (a : TM) : TM := (TM.mulk 31 a (⟨1239850262, by decide⟩ : I64 2147483648)).wid
def wI (v : I64 VV) (h : I64 HH) (zc hz : I64 ZZ) : TM × TM :=
  let Z := zI zc hz
  (Z.mul (cosI v h), (Z.mul (sinI v h)).dsq3)

/-! ## With integers -/
@[inline] def with2 (N M : Nat) (x y : Int) (f : I64 N → I64 M → TM) (hN : N < 9223372036854775808 := by decide) (hM : M < 9223372036854775808 := by decide) : TM :=
  if h : rng N x = true ∧ rng M y = true then f (ofR x h.1 hN) (ofR y h.2 hM) else TM.bad
def psiTM (vc hv : Int) : TM := with2 VV HH vc hv psiI
def cosTM (vc hv : Int) : TM := with2 VV HH vc hv cosI
def sinTM (vc hv : Int) : TM := with2 VV HH vc hv sinI
def zTM (zc hz : Int) : TM := with2 ZZ ZZ zc hz zI
def xTM (k : Fin 4) (c h : Int) : TM := with2 ZZ ZZ c h (xI k)
def wTM (vc hv zc hz : Int) : TM × TM :=
  if h : (rng VV vc = true ∧ rng HH hv = true) ∧ rng ZZ zc = true ∧ rng ZZ hz = true then
    wI (ofR vc h.1.1) (ofR hv h.1.2) (ofR zc h.2.1) (ofR hz h.2.2) else (TM.bad, TM.bad)
end SigmaFifteen.FarR.Pair
