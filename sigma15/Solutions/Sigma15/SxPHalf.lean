import Solutions.Sigma15.SxPStr
import Solutions.Sigma15.SxPTanQ
/-!
# Pieces halved inside the string program

The coordinates `x`, `y` of a piece are uniform in the square, so a piece is the mixture of its two halves in `x` (or in `y`), in which `x = (s + x') / 2`, `s = - 1, 1`.
Halving goes on while it seems to help (`estB`, floating point: only a hint); the weights are multiplied by `2 ^ dm` before, so that halves stay integers.
-/
set_option autoImplicit false
namespace SigmaFifteen.Sx
open I
open SigmaFifteen.Num (cdiv adist Tan Rts rts rtsOK tch)
open Pr (tab gi Fs)

/-- how a cell is computed: number `k` of its parts, depth `dm` of the halving, tolerance `tol / 1000` tiles (a hint) -/
structure Opt where
  k : Nat := 1
  dm : Nat := 0
  tol : Nat := 1000

/-! ### The half of a box -/
/-- a polynomial `a + b x + c y + d x² + e x y + f y²` -/
structure H6 where
  (a b c d e f : Int)
/-- `z / k`, rounded -/
@[inline] def rdv (z k : Int) : Int := (2 * z + k) / (2 * k)
/-- `x -> (s + x) / 2` for `d = true`, else `y -> (s + y) / 2`; `s = 1` or `- 1` -/
def hf6 (d s : Bool) (p : P6) : H6 :=
  let a := p.a.v; let b := p.b.v; let c := p.c.v; let dd := p.d.v; let e := p.e.v; let f := p.f.v
  if d then
    (if s then ⟨rdv (4 * a + 2 * b + dd) 4, rdv (b + dd) 2, rdv (2 * c + e) 2, rdv dd 4, rdv e 2, f⟩ else ⟨rdv (4 * a - 2 * b + dd) 4, rdv (b - dd) 2, rdv (2 * c - e) 2, rdv dd 4, rdv e 2, f⟩)
  else
    (if s then ⟨rdv (4 * a + 2 * c + f) 4, rdv (2 * b + e) 2, rdv (c + f) 2, dd, rdv e 2, rdv f 4⟩ else ⟨rdv (4 * a - 2 * c + f) 4, rdv (2 * b - e) 2, rdv (c - f) 2, dd, rdv e 2, rdv f 4⟩)
def H6.neg (p : H6) : H6 := ⟨-p.a, -p.b, -p.c, -p.d, -p.e, -p.f⟩
/-- the packed polynomial -/
def H6.pk (p : H6) : Nat := ((p.a + p.b * 2 ^ 1120 + p.c * 2 ^ 1280 + p.d * 2 ^ 2240 + p.e * 2 ^ 2400 + p.f * 2 ^ 2560) % (Num.PM : Int)).toNat
def H6.s1 (p : H6) : Nat := p.b.natAbs + p.c.natAbs
def H6.s2 (p : H6) : Nat := p.d.natAbs + p.e.natAbs + p.f.natAbs
/-- all coefficients are small -/
def H6.sm (p : H6) : Bool := decide (p.a.natAbs ≤ 536870912) && decide (p.s1 ≤ 536870912) && decide (p.s2 ≤ 536870912)
def half (d s : Bool) (B : Bx) : Option Bx :=
  let X := hf6 d s B.X; let Y := hf6 d s B.Y; let Q := hf6 d s B.Q
  let a1 := X.s1 + Y.s1; let a2 := X.s2 + Y.s2; let q2 := Q.s2; let eY := B.b.eY + 5; let eq := B.b.eq + 3
  if X.sm && Y.sm && Q.sm && decide (a1 ≤ 134217728) && decide (a2 ≤ 67108864) && decide (eY ≤ 16777216) && decide (q2 ≤ 67108864) && decide (eq ≤ 16777216) then
    Bx.of ⟨X.pk, Y.pk, X.neg.pk, Y.neg.pk, a1, a2, eY, Q.pk, q2, eq⟩
  else none

/-! ### Records without the slow search -/
def tanRecQ (t : Tan) : Rc :=
  let r := rts t
  if t.ok = true ∧ rtsOK t r = true ∧ t.df + r.hm + 1 ≤ t.fc then
    Rc.chk ⟨2, t.fc - t.df - r.hm - 1, t.fc + t.df - r.hl, t.fc - t.df + r.hl, t.fc + t.df + r.hm + 1, En.bad, En.bad, t⟩
  else Rc.bad
@[noinline] def e0 : Float := 0
@[noinline] def e1 : Float := 1
@[noinline] def e2 : Float := 2
@[noinline] def e4 : Float := 4
@[noinline] def em2 : Float := -2
@[noinline] def f1_6 : Float := 1.6
@[noinline] def f0_1 : Float := 0.1
@[noinline] def fNear : Float := 0.9999999
@[noinline] def f39 : Float := 549755813888.0
@[noinline] def f1e9 : Float := 1e9
@[noinline] def f0_5 : Float := 0.5
@[noinline] def TU64 : Nat := TU / 64
/-- the record of a tangent arc at the table angle `a` -/
def tanCR (tb : Tb) (C : Ce) (B : Bx) (D : Dk) (a : Nat) : Rc :=
  match tb.c[a % 3072]?, tb.s[a % 3072]? with
  | some c, some s => tanRecQ (tanC C B D c s a)
  | _, _ => Rc.bad
/-- `rec1` without the search of a range: refused there -/
def rec1Q (tb : Tb) (C : Ce) (bd : Bd) (D : Di) (Tq : Nat) : Rc :=
  let B := bd.B; let f := bd.f
  let S := tB B D.D
  if noarc B C S = true then ⟨0, 0, 0, 0, 0, En.bad, En.bad, tan0⟩ else
  let T := S.add (r2P C)
  let px := D.lx - f.x; let py := D.ly - f.y
  let R2 := px * px + py * py; let R := R2.sqrt
  let k := (f.r * f.r + R2 - f.q2) / (e2 * f.r * R)
  let mid := Float.atan2 (-py) (-px)
  let go (_ : Unit) : Rc :=
    let a := ((if mid < f1_6 then mid + pi2 else mid) * aStep).round.toUInt64.toNat
    tanCR tb C B D.D a
  if k ≥ fNear then go () else
  let hw := Float.acos k
  let ea := if mid - hw < f0_1 then 3072 else 0
  let s := mkEnd tb B C f D.D T D.lx D.ly false (mid - hw) ea
  let e := mkEnd tb B C f D.D T D.lx D.ly true (mid + hw) ea
  let Tq := min Tq (hw * f39).toUInt64.toNat
  if s.k = 0 ∨ e.k = 0 ∨ Tq < s.k ∨ Tq < e.k then go () else
  if s.hi ≤ e.lo ∧ e.hi < s.lo + TU then Rc.chk ⟨1, s.lo, s.hi, e.lo, e.hi, s, e, tan0⟩ else go ()
/-- a range from floating point numbers, checked; twice, then the search -/
def crudeH (tab : Nat) (C : Ce) (bd : Bd) (D : Di) : Rc :=
  let f := bd.f; let px := D.lx - f.x; let py := D.ly - f.y; let R2 := px * px + py * py; let q := R2.sqrt
  let k := (f.r * f.r + R2 - f.q2) / (2 * f.r * q)
  let dk := fun (x y : Float) => let a := -2 * (px * x + py * y); let b := 2 * (f.x * x + f.y * y); ((a - b) / (2 * f.r * q) - k * a / (2 * R2)).abs
  let dm := fun (x y : Float) => (px * y - py * x).abs / R2
  let E := nf bd.B.b.eY / S28 * 4 / f.r + nf bd.B.b.a2 / S28 / f.r + 1e-6
  let dd := dk f.xx f.yx + dk f.xy f.yy + f.rho * (1 / q - k / f.r).abs + E; let M := dm f.xx f.yx + dm f.xy f.yy + E
  let mid := Float.atan2 (-py) (-px); let mid := if mid < 1.6 then mid + 2 * pi else mid; let c := 3072 / (2 * pi)
  let ac := fun (x : Float) => if x ≥ 1 then 0 else if x ≤ -1 then pi else x.acos
  let try_ := fun (s : Float) =>
    let ho := ac (k - s * dd) + s * M; let hi := ac (k + s * dd) - s * M
    let il := ((mid - hi) * c).ceil.toUInt64.toNat + 1; let ir := ((mid + hi) * c).floor.toUInt64.toNat - 1
    cruRec tab bd.B.b C.C D.idx (((mid - ho) * c).floor.toUInt64.toNat - 1) il ir (((mid + ho) * c).ceil.toUInt64.toNat + 1) (hi > 0 && il < ir)
  let r := try_ 1.05
  if r.kind = 3 then r else let r := try_ 1.6
  if r.kind = 3 then r else crude tab bd.B.b C.C D.idx (mid * c).round.toUInt64.toNat

/-! ### Halving -/
/-- estimated cost of a record in tiles of `dl`, for the full weight -/
def costR (Tt : Float) (r : Rc) : Float :=
  if r.kind = 0 then e0 else
  if r.kind = 1 then let f := fun (e : En) => nf e.k / Tt * (e1 + nf (e.hi - e.lo) / Tt); f r.s + f r.e
  else if r.kind = 2 then let q := rts r.t; let c := tch r.t.P r.t.v r.t.e q 0
    if r.t.P ≤ r.t.v then e0 else e2 * nf (r.t.df + c) / Tt * (e1 + e2 * nf q.hm / Tt)
  else if r.kind = 9 then f1e9 else nf ((r.sh - r.sl) + (r.eh - r.el)) / Tt * (e1 + nf (r.eh - r.sl) / Tt)
def nbK (cd : Cd) : Nat → Nat → Nat := fun k q => match cd.ds[k]? with | some d => nbr d q | none => cd.ds.size
/-- estimated cost of a box (tiles of `dl`, full weight) that halving can lower, and the shares of the two directions; `k` is the cosine of half the arc -/
def estB (K : Ctx) (f : Fb) (R : Array Rc) : Float × Float × Float :=
  R.size.fold (init := (e0, e0, e0)) fun j _ (s : Float × Float × Float) => match K.cd.ds[j]? with
    | none => s
    | some D => let rc := R.getD j Rc.bad
      if rc.kind == 0 then s else
      let px := D.lx - f.x; let py := D.ly - f.y; let R2 := px * px + py * py; let q := R2.sqrt
      let k := (f.r * f.r + R2 - f.q2) / (e2 * f.r * q)
      let dk := fun (x y : Float) => let a := em2 * (px * x + py * y); let b := e2 * (f.x * x + f.y * y); ((a - b) / (e2 * f.r * q) - k * a / (e2 * R2)).abs
      let kx := dk f.xx f.yx; let ky := dk f.xy f.yy; let kz := f.rho * (e1 / q - k / f.r).abs
      let sn := (e1 - k * k).abs.sqrt; let hw := fun (d : Float) => if d == e0 then e0 else d / (if sn < d.sqrt then d.sqrt else sn)
      let mx := hw kx + (px * f.yx - py * f.xx).abs / R2; let my := hw ky + (px * f.yy - py * f.xy).abs / R2; let mz := hw kz
      let c := if rc.kind == 9 then let W := nf K.n * (min e1 ((kx + ky + kz).sqrt / e2)); W * (e1 + W) else costR (nf K.T) rc
      if mx + my < f0_5 * mz then s else (s.1 + c, s.2.1 + c * mx, s.2.2 + c * my)
/-- records of a part of a piece; `P`: records of the whole (or nothing), disks without an arc there have none here -/
def recsQ (K : Ctx) (bd : Bd) (P : Array Rc) : Array Rc :=
  Array.ofFn fun j : Fin K.cd.ds.size => if (P.getD j.1 Rc.bad).kind = 0 then ⟨0, 0, 0, 0, 0, En.bad, En.bad, tan0⟩ else rec1Q K.tb K.cd.C bd K.cd.ds[j] TU64
/-- the second attempt: the refused records as ranges -/
def recs2 (K : Ctx) (bd : Bd) (R : Array Rc) : Array Rc :=
  if R.any fun r => r.kind == 9 then Array.ofFn fun j : Fin K.cd.ds.size => let r := R.getD j.1 Rc.bad; if r.kind = 9 then crudeH K.tab K.cd.C bd K.cd.ds[j] else r else R
/-- direction of the next halving, if any (nothing is claimed); `W`: the weight of the largest piece -/
def hint (tol : Float) (K : Ctx) (W w : Nat) (B : Bx) (bd : Bd) (R : Array Rc) : Option Bool :=
  let ax := B.X.b.x.toInt.natAbs + B.Y.b.x.toInt.natAbs; let ay := B.X.c.x.toInt.natAbs + B.Y.c.x.toInt.natAbs
  if ax + ay = 0 then none else
  let (co, sx, sy) := estB K bd.f R
  if (co + (if wraps (nbK K.cd) R then nf K.n else 0)) * nf w / nf W > tol then
    some (if ax = 0 then false else if ay = 0 then true else !decide (sx < sy)) else none
@[noinline] def f25 : Float := 25
@[noinline] def fi2pi : Float := 0.15915494309189535
/-- the next halving where an estimate without records already shows that one is needed; a hint, too -/
def pre (tol : Float) (K : Ctx) (W w : Nat) (B : Bx) (bd : Bd) : Option Bool :=
  let ax := B.X.b.x.toInt.natAbs + B.Y.b.x.toInt.natAbs; let ay := B.X.c.x.toInt.natAbs + B.Y.c.x.toInt.natAbs
  if ax + ay = 0 then none else
  let f := bd.f; let un := nf K.n * fi2pi
  let r := K.cd.ds.size.fold (init := (e0, e0, e0)) fun j _ (s : Float × Float × Float) => match K.cd.ds[j]? with
    | none => s
    | some D =>
      let px := D.lx - f.x; let py := D.ly - f.y; let R2 := px * px + py * py; let q := R2.sqrt
      let k := (f.r * f.r + R2 - f.q2) / (e2 * f.r * q)
      let dk := fun (x y : Float) => let a := em2 * (px * x + py * y); let b := e2 * (f.x * x + f.y * y); ((a - b) / (e2 * f.r * q) - k * a / (e2 * R2)).abs
      let kx := dk f.xx f.yx; let ky := dk f.xy f.yy; let kz := f.rho * (e1 / q - k / f.r).abs; let d := kx + ky + kz
      if k.abs > e1 + d then s else
      let sn := (e1 - k * k).abs.sqrt; let sn := if sn < d.sqrt then d.sqrt else sn
      let hw := fun (x : Float) => if x == e0 then e0 else x / (if sn < x.sqrt then x.sqrt else sn)
      let tx := (px * f.yx - py * f.xx).abs / R2; let ty := (px * f.yy - py * f.xy).abs / R2
      let mx := hw kx + tx; let my := hw ky + ty
      if mx + my < f0_5 * hw kz then s else
      let u := e2 * un * (d / sn + tx + ty); let c := u * (e1 + u)
      (s.1 + c, s.2.1 + c * mx, s.2.2 + c * my)
  if r.1 * nf w / nf W > tol * f25 then some (if ax = 0 then false else if ay = 0 then true else !decide (r.2.1 < r.2.2)) else none
/-- the region of a box with the weight `w`, halved up to `fuel` times; `P`: records of a box that contains it (or nothing). Where `pre` sees that it has to be halved, its own are not computed -/
def regA (tol : Float) (K : Ctx) (W : Nat) (sg : Bool) : Nat → Nat → Bx → Array Rc → Array Nat → Array Nat × Bool
  | 0, w, B, P, A => regW K.n K.T w sg (nbK K.cd) (recs2 K (Bd.of B K.C) (recsQ K (Bd.of B K.C) P)) A
  | fuel + 1, w, B, P, A =>
    let bd := Bd.of B K.C
    let two := fun (d : Bool) (R : Array Rc) (el : Unit → Array Nat × Bool) =>
      match half d false B, half d true B with
      | some B0, some B1 =>
        match regA tol K W sg fuel (w / 2) B0 R A with
        | (A, true) => regA tol K W sg fuel (w / 2) B1 R A
        | (A, false) => (A, false)
      | _, _ => el ()
    let own := fun (_ : Unit) =>
      let R := recsQ K bd P
      let leaf := fun (_ : Unit) => regW K.n K.T w sg (nbK K.cd) (recs2 K bd R) A
      if w % 2 = 0 then
        match hint tol K W w B bd R with
        | none => leaf ()
        | some d => two d R leaf
      else leaf ()
    if w % 2 = 0 then
      match pre tol K W w B bd with
      | none => own ()
      | some d => two d P own
    else own ()
end SigmaFifteen.Sx
