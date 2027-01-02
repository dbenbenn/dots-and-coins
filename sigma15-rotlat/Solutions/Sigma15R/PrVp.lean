import Solutions.Sigma15R.PrOp
import Solutions.Sigma15R.PrQp
import Solutions.Sigma15R.PrUp
/-! # Pairs: boxes of several kinds (program, no Mathlib)

Four coordinates `u₀ … u₃`, each a center and a half width in units `2^-32`. The kinds:
- `cart`: `x = (u₀, u₁)` (PQ), `ψ = π u₂`, `z = u₃` (as `Bx`);
- `xp d q`: `x = d + circ ρ α` with `ρ = u₀`, `α = π (u₁ + q/2)`, `ψ = π u₂`, `z = u₃`; the disc of `d` for `x` is scaled by `1/ρ`;
- `yp d q`: `x = w + d + circ ρ α` (same coordinates); the disc of `d` for `x - w` is scaled; its region bounds `x` itself;
- `wp d q`: `x = (u₀, u₁)`, `w = d + circ ρ α` with `α = π (u₂ + q/2)`, `ρ = u₃`; then `z = √(nsq w)`, `ψ = arctan (√3 w₂ / w₁)`; the disc of `d` for `w` is scaled.
`d` is a lattice point (units `2^-26`), `q` a quarter turn (`|u₁| ≤ 1/4` is what the cosines accept). -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
open TM

inductive Kd where
  | cart
  | xp (d1 d2 : I64 BB) (q : Nat) (a1 b1 a2 b2 : Int)
  | yp (d1 d2 : I64 BB) (q : Nat) (a1 b1 a2 b2 : Int)
  | wp (d1 d2 : I64 BB) (q : Nat) (a1 b1 a2 b2 : Int)
instance : Inhabited Kd := ⟨Kd.cart⟩

structure Bv where
  k : Kd
  c0 : Int
  h0 : Int
  c1 : Int
  h1 : Int
  c2 : Int
  h2 : Int
  c3 : Int
  h3 : Int
deriving Inhabited

/-- exchange the variables 1 and 2 -/
@[inline] def TM.sw12 (T : TM) : TM := ⟨T.c, T.l0, T.l2, T.l1, T.l3, T.r, T.ok⟩
/-- `(cos, sin)` of `α + q π/2` from `(cos α, sin α)` -/
@[inline] def rotQ (q : Nat) (C S : TM) : TM × TM :=
  match q % 4 with
  | 0 => (C, S)
  | 1 => (S.neg, C)
  | 2 => (C.neg, S.neg)
  | _ => (S, C.neg)

/-- the forms of a box: `X1 X2 W1 W2 Z Ψ` and the scaled discs of `x` and of `x - w` -/
structure Fm where
  X1 : TM
  X2 : TM
  W1 : TM
  W2 : TM
  Z : TM
  Ps : TM
  sX : Option Sing
  sW : Option Sing
  sY : Option Sing
  /-- the parameter of the interpolation in `z` -/
  S : TM

/-- the forms of the polar part: `ρ` in variable 0, `α` in variable 1 (computed in variable 2, then exchanged) -/
def polF (b : Bv) (q : Nat) : TM × TM × TM :=
  let R := xTM 0 b.c0 b.h0
  let U := rotQ q (cosTM b.c1 b.h1).sw12 (sinTM b.c1 b.h1).sw12
  (R, U.1, U.2.dsq3)

/-- the number `k / 2^28` -/
def cstQ (k : Int) : TM := if h : rng BB (k / 4) = true then TM.mk6 true (ofR (k / 4) h) TM.zz TM.zz TM.zz TM.zz (⟨1, by decide⟩ : I64 1) else TM.bad

def Bv.fm (z0 z1 : Int) (b : Bv) : Fm :=
  let Ps := psiTM b.c2 b.h2; let W := wTM b.c2 b.h2 b.c3 b.h3; let Z := zTM b.c3 b.h3; let S := sTM b.c3 b.h3 z0 z1
  match b.k with
  | .cart => ⟨xTM 0 b.c0 b.h0, xTM 1 b.c1 b.h1, W.1, W.2, Z, Ps, none, none, none, S⟩
  | .xp d1 d2 q _ _ _ _ => let P := polF b q
      ⟨(P.1.mul P.2.1).addc d1, (P.1.mul P.2.2).addc d2, W.1, W.2, Z, Ps, some ⟨(d1, d2), P.1, P.2.1, P.2.2⟩, none, none, S⟩
  | .yp d1 d2 q _ _ _ _ => let P := polF b q
      ⟨(W.1.add (P.1.mul P.2.1)).addc d1, (W.2.add (P.1.mul P.2.2)).addc d2, W.1, W.2, Z, Ps, none, none, some ⟨(d1, d2), P.1, P.2.1, P.2.2⟩, S⟩
  | .wp d1 d2 q _ _ _ _ =>
      let R := zTM b.c3 b.h3
      let U := rotQ q (cosTM b.c2 b.h2) (sinTM b.c2 b.h2)
      let C1 := U.1; let C2 := U.2.dsq3
      let W1 := (R.mul C1).addc d1; let W2 := (R.mul C2).addc d2
      let Z := sqrtTM (nsqT W1 W2)
      ⟨xTM 0 b.c0 b.h0, xTM 1 b.c1 b.h1, W1, W2, Z, atanTM ((s3TM W2).div W1), none, some ⟨(d1, d2), R, C1, C2⟩, none,
        (Z.sub (cstQ z0)).div (cstQ (z1 - z0))⟩

/-- the two halves in direction `k` -/
def Bv.halves (b : Bv) (k : Nat) : Bv × Bv :=
  match k with
  | 0 => let h := (b.h0 + 1) / 2; ({b with c0 := b.c0 - h, h0 := h}, {b with c0 := b.c0 + h, h0 := h})
  | 1 => let h := (b.h1 + 1) / 2; ({b with c1 := b.c1 - h, h1 := h}, {b with c1 := b.c1 + h, h1 := h})
  | 2 => let h := (b.h2 + 1) / 2; ({b with c2 := b.c2 - h, h2 := h}, {b with c2 := b.c2 + h, h2 := h})
  | _ => let h := (b.h3 + 1) / 2; ({b with c3 := b.c3 - h, h3 := h}, {b with c3 := b.c3 + h, h3 := h})

/-- the polar boxes that cover the disc of radius `R` (units `2^-32`) around `d`: four quarters, each in `2^n` pieces of `α` -/
def polBoxes (kd : Nat → Kd) (R : Int) (n : Nat) (c2 h2 c3 h3 : Int) : List Bv :=
  let m : Nat := 2 ^ n; let h : Int := 2 ^ 30 / (m : Int)
  (List.range 4).flatMap fun q => (List.range m).map fun (j : Nat) => ⟨kd q, (R + 1) / 2, (R + 1) / 2, (2 * (j : Int) + 1) * h - 2 ^ 30, h, c2, h2, c3, h3⟩

/-- the polar boxes around `d` for `w`: `x` kept, `α` in variable 2, `ρ ∈ [0, R]` in variable 3 -/
def polBoxesW (kd : Nat → Kd) (R : Int) (n : Nat) (c0 h0 c1 h1 : Int) : List Bv :=
  let m : Nat := 2 ^ n; let h : Int := 2 ^ 30 / (m : Int)
  (List.range 4).flatMap fun q => (List.range m).map fun (j : Nat) => ⟨kd q, c0, h0, c1, h1, (2 * (j : Int) + 1) * h - 2 ^ 30, h, (R + 1) / 2, (R + 1) / 2⟩

/-- an upper bound of `|p|` (true length, units `2^-32`) for `|p₁| ≤ a`, `|p₂| ≤ b` (PQ, units `2^-32`) -/
def rad (a b : Int) : Int := (Int.ofNat (a * a + 3 * b * b).toNat.sqrt) + 1
/-- the largest `|.|` of a form on the cube, units `2^-32` -/
def amax (T : TM) : Int := 64 * max (T.hi.z) (-(T.lo.z)) + 64

/-- **the cover of a Cartesian box by polar boxes** around the lattice point `d` (for `x`, `yq = false`, or for `x - w`, `yq = true`) -/
def cover (z0 z1 : Int) (b : Bv) (yq : Bool) (d1 d2 : I64 BB) (n : Nat) : Option (List Bv) :=
  match b.k with
  | .cart =>
    let f := b.fm z0 z1
    let P1 := (if yq then f.X1.sub f.W1 else f.X1).addc (nw d1)
    let P2 := (if yq then f.X2.sub f.W2 else f.X2).addc (nw d2)
    if latOK d1 d2 && P1.ok && P2.ok && decide (6 ≤ n) && decide (n ≤ 20) then
      let R := rad (amax P1) (amax P2)
      let a1 := if yq then b.c0 - b.h0 else b.c0 - b.h0 - 64 * d1.z; let b1 := if yq then b.c0 + b.h0 else b.c0 + b.h0 - 64 * d1.z
      let a2 := if yq then b.c1 - b.h1 else b.c1 - b.h1 - 64 * d2.z; let b2 := if yq then b.c1 + b.h1 else b.c1 + b.h1 - 64 * d2.z
      some (polBoxes (fun q => if yq then .yp d1 d2 q a1 b1 a2 b2 else .xp d1 d2 q a1 b1 a2 b2) R n b.c2 b.h2 b.c3 b.h3)
    else none
  | _ => none

/-- **the cover of a Cartesian box by polar boxes** around the lattice point `d` for `w` -/
def coverW (z0 z1 : Int) (b : Bv) (d1 d2 : I64 BB) (n : Nat) : Option (List Bv) :=
  match b.k with
  | .cart =>
    let f := b.fm z0 z1
    let P1 := f.W1.addc (nw d1); let P2 := f.W2.addc (nw d2)
    if latOK d1 d2 && P1.ok && P2.ok && decide (6 ≤ n) && decide (n ≤ 20) then
      let R := rad (amax P1) (amax P2)
      some (polBoxesW (fun q => .wp d1 d2 q (64 * P1.lo.z - 64) (64 * P1.hi.z + 64) (64 * P2.lo.z - 64) (64 * P2.hi.z + 64)) R n b.c0 b.h0 b.c1 b.h1)
    else none
  | _ => none

section
variable (Pf : Array Act → Pos → TM → Prop) (H : ∀ A, Rules A (Pf A)) (h0 : ∀ A, Pf A p0 (TM.cst TM.zz))

/-- the point `p = d + ρ C` (`ρ ≥ 0` the form `S.N`, `C` the forms `S.C1, S.C2`) misses `p - d ∈ [a1, b1] × [a2, b2]` (units `2^-32`) at every point of the cube,
except possibly at `p = d`: by the ranges of `ρ C`, or by the signs of `C` -/
def outS (S : Sing) (a1 b1 a2 b2 : Int) : Bool :=
  let P1 := S.N.mul S.C1; let P2 := S.N.mul S.C2
  (P1.ok && (decide (64 * P1.hi.z < a1) || decide (b1 < 64 * P1.lo.z))) || (P2.ok && (decide (64 * P2.hi.z < a2) || decide (b2 < 64 * P2.lo.z))) ||
  (S.C1.ok && ((decide (S.C1.hi.z < 0) && decide (0 ≤ a1)) || (decide (0 < S.C1.lo.z) && decide (b1 ≤ 0)))) ||
  (S.C2.ok && ((decide (S.C2.hi.z < 0) && decide (0 ≤ a2)) || (decide (0 < S.C2.lo.z) && decide (b2 ≤ 0))))
/-- the forms of `x` miss `x ∈ [a1, b1] × [a2, b2]` (units `2^-32`) at every point of the cube -/
def outX (X1 X2 : TM) (a1 b1 a2 b2 : Int) : Bool :=
  (X1.ok && (decide (64 * X1.hi.z < a1) || decide (b1 < 64 * X1.lo.z))) || (X2.ok && (decide (64 * X2.hi.z < a2) || decide (b2 < 64 * X2.lo.z)))
/-- the box is a polar box outside the part of its Cartesian box (for `yp`: its `x` outside the Cartesian box) -/
def Bv.out (b : Bv) (f : Fm) : Bool :=
  match b.k, f.sX, f.sY with
  | .xp _ _ _ a1 b1 a2 b2, some S, _ => outS S a1 b1 a2 b2
  | .yp _ _ _ a1 b1 a2 b2, _, _ => outX f.X1 f.X2 a1 b1 a2 b2
  | .wp _ _ _ a1 b1 a2 b2, _, _ => match f.sW with
    | some S => outS S a1 b1 a2 b2
    | none => false
  | _, _, _ => false
/-- `π/6 · 2^26`, rounded up -/
def pi6 : Int := 35139299
/-- the box lies outside the domain `z ∈ [z0, z1] / 2^28`, `ψ ∈ [0, π/6]` -/
def outDom (f : Fm) (z0 z1 : Int) : Bool :=
  (f.Z.ok && (decide (4 * f.Z.hi.z < z0) || decide (z1 < 4 * f.Z.lo.z))) || (f.Ps.ok && (decide (f.Ps.hi.z < 0) || decide (pi6 < f.Ps.lo.z)))

/-- **the check of one box** -/
def boxV (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (b : Bv) : Bool :=
  let f := b.fm z0 z1
  b.out f || outDom f z0 z1 || match Pp.tpTM bp0 f.X1 f.X2 f.Ps, Pp.tpTM bp1 f.X1 f.X2 f.Ps with
  | some T0, some T1 =>
    let L := T0.add (f.S.mul (T1.sub T0))
    match cellQ Pf H h0 f.X1 f.X2 f.W1 f.W2 f.Z f.sX f.sW f.sY single tol with
    | some cc => geq L cc.R
    | none => false
  | _, _ => false

/-- **the recursion**: a box passes, or its halves pass, or (a Cartesian box) the polar boxes of a cover pass.
`sp b < 4`: split there; `sp b = 4`: cover around the lattice point `tr b` for `x`, `5`: for `x - w`, `6`: for `w` -/
def chkV (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (sp : Bv → Nat) (tr : Bv → I64 BB × I64 BB) (n : Nat) : Nat → Bv → Bool
  | 0, b => boxV Pf H h0 bp0 bp1 z0 z1 single tol b
  | d + 1, b => boxV Pf H h0 bp0 bp1 z0 z1 single tol b ||
      (let s := sp b
       if s < 4 then (let p := b.halves s; chkV bp0 bp1 z0 z1 single tol sp tr n d p.1 && chkV bp0 bp1 z0 z1 single tol sp tr n d p.2)
       else match (if s == 6 then coverW z0 z1 b (tr b).1 (tr b).2 n else cover z0 z1 b (s == 5) (tr b).1 (tr b).2 n) with
         | some L => L.all (chkV bp0 bp1 z0 z1 single tol sp tr n d)
         | none => false)
end
end SigmaFifteen.FarR.Pair
