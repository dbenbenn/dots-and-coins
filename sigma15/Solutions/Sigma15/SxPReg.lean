import Solutions.Sigma15.SxPGeo
import Solutions.Sigma15.SxPTan
/-!
# Strings of one region with machine integers and arrays
-/
set_option autoImplicit false
namespace SigmaFifteen.Sx
open I
open SigmaFifteen.Num (cdiv adist law seg segB Tan Rts rts rtsOK tw0 tw1 tch)
def NA : Nat := 3072
@[noinline] def TU : Nat := 6908435300352

/-- a linear end: table angle, `θ`, and the numbers of the units; `k = 0`: refused -/
structure En where
  a : Nat
  t : L4 BT
  (x0 x1 v P m lo hi k : Nat)
def En.bad : En := ⟨0, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0⟩
instance : Inhabited En := ⟨En.bad⟩
/-- the end at the table angle `a` plus `θ = t` with the allowance `k` -/
@[inline] def mkEn (a : Nat) (t : L4 BT) (k : Nat) : En :=
  let p := 4096 * t.x.abs; let q := 4096 * t.y.abs; let v := 4096 * t.z.abs
  let r := p + q + v + k
  let z := a * STEP
  -- `a STEP + 4096 t.a`
  let c := if t.a.x < 0 then z - 4096 * t.a.abs else z + 4096 * t.a.abs
  if k = 0 ∨ 8192 ≤ a ∨ c < r then En.bad else
  if t.z.x < 0 then ⟨a, t, c + v, c - v, v, max (max p q) 1, min p q, c - r, c + r, k⟩
  else ⟨a, t, c - v, c + v, v, max (max p q) 1, min p q, c - r, c + r, k⟩

/-! ### Deposits -/
@[inline] def bump (A : Array Nat) (i x : Nat) : Array Nat := let y := A[i]! + x; A.set! i y
/-- fields of a tile: 0, 1 first tails, 2, 3 the same negative, 4 to 7 tails inside, 8 dl, 9 rs, 10, 11 runs -/
@[inline] def first (n w : Nat) (sg : Bool) (i t0 t1 k : Nat) (A : Array Nat) : Array Nat :=
  let b := 12 * (i % n); let o := if sg then 0 else 2
  bump (bump (bump A (b + o) (w * t0)) (b + o + 1) (w * t1)) (b + 9) (w * k)
@[inline] def run (n w : Nat) (sg : Bool) (i : Nat) (A : Array Nat) : Array Nat :=
  let b := 12 * (i % n) + (if sg then 10 else 11)
  let A := bump A b w
  -- full turns before the first tile
  bump A (12 * n + if sg then 0 else 1) (w * (i / n))
@[inline] def inner (n w : Nat) (sg : Bool) (i t0 t1 h k : Nat) (A : Array Nat) : Array Nat :=
  let b := 12 * (i % n) + 4; let o := if sg then 0 else 2; let o' := 2 - o; let wh := w * h
  let A := bump (bump A (b + o) (w * t0)) (b + o + 1) (w * t1)
  let A := if wh = 0 then A else bump (bump A (b + o') wh) (b + o' + 1) wh
  bump A (b + 4) (w * k)
@[inline] def turn (n w : Nat) (sg : Bool) (c : Nat) (A : Array Nat) : Array Nat := bump A (12 * n + if sg then 0 else 1) (w * c)
def endIn (n T w : Nat) (sg : Bool) (x0 x1 P c h k : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, A => A
  | fuel + 1, i, A => endIn n T w sg x0 x1 P c h k fuel (i + 1) (inner n w sg i (law x0 (T * (i + 1)) P + c) (law x1 (T * (i + 1)) P + c) h k A)
def uend (n T w : Nat) (sg : Bool) (e : En) (A : Array Nat) : Array Nat :=
  let c := min (cdiv e.m 2) (cdiv (e.m * e.m) (12 * e.P))
  let x := min (cdiv e.v 2) (cdiv (e.v * e.v) (4 * e.P)) + c
  let i0 := e.lo / T
  endIn n T w sg e.x0 e.x1 e.P c (x / 2) (e.k + x - x / 2 + 2) (e.hi / T - i0) i0 (run n w sg i0 (first n w sg i0 (e.x0 - i0 * T) (e.x1 - i0 * T) e.k A))
def crudeIn (n T w : Nat) (sg : Bool) (sl sh el eh t : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, A => A
  | fuel + 1, i, A => crudeIn n T w sg sl sh el eh t fuel (i + 1)
      (let g := T * (i + 1); let U := seg sl eh g; let L := seg sh el g; let s := (U + L) / 2
       inner n w sg i s s 0 (max (U - s) (max (segB sl eh g - (t - s)) ((t - s) - segB sh el g))) A)
def ucrude (n T w : Nat) (sg : Bool) (sl sh el eh : Nat) (A : Array Nat) : Array Nat :=
  let U := eh - sl; let L := el - sh; let t := (U + L) / 2; let i0 := sl / T
  crudeIn n T w sg sl sh el eh t (eh / T - i0) i0 (first n w sg i0 t t (U - t) A)
def gapIn (n w : Nat) (sg : Bool) (s0 s1 k : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, A => A
  | fuel + 1, i, A => gapIn n w sg s0 s1 k fuel (i + 1) (inner n w sg i s0 s1 0 k A)
def ugap (n T w : Nat) (sg : Bool) (a b : En) (ta tb : Nat) (A : Array Nat) : Array Nat :=
  let al := a.lo + ta; let ah := a.hi + ta; let bh := b.hi + tb
  if bh ≤ al then A else
  let p := 4096 * (sub b.t.x a.t.x).abs; let q := 4096 * (sub b.t.y a.t.y).abs; let v := 4096 * (sub b.t.z a.t.z).abs
  let P := max (max p q) 1; let m := min p q
  let c := min (cdiv m 2) (cdiv (m * m) (12 * P)); let x := min (cdiv v 2) (cdiv (v * v) (4 * P)) + c
  let l0 := law (b.x0 + tb) (a.x0 + ta) P + c; let l1 := law (b.x1 + tb) (a.x1 + ta) P + c
  let t0 := l0 - x / 2; let t1 := l1 - x / 2; let k := a.k + b.k + x - x / 2 + (x / 2 - min l0 l1) + 2
  let i0 := al / T
  gapIn n w sg (t0 / 2) (t1 / 2) (max t0 t1 / 2 + k + 1) (max ah bh / T - i0) i0 (first n w sg i0 t0 t1 k A)
def tanIn (n T w : Nat) (sg : Bool) (t : Tan) (r : Rts) (L0 L1 kk : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, A => A
  | fuel + 1, i, A => tanIn n T w sg t r L0 L1 kk fuel (i + 1)
      (let g := T * (i + 1); let d := adist g t.fc; let x0 := tw0 t.P r d; let x1 := tw1 t.P r d; let c := tch t.P t.v t.e r d
       if t.fc ≤ g then inner n w sg i x0 x1 0 (t.df + c) A else inner n w sg i (L0 - x0) (L1 - x1) 0 (kk + c) A)
def utanA (n T w : Nat) (sg : Bool) (t : Tan) (r : Rts) (A : Array Nat) : Array Nat :=
  if 1 <<< 44 ≤ t.P && t.v ≤ 4 * t.P && t.e ≤ 16 * t.P then
    let L0 := 2 * tw0 t.P r 0; let L1 := 2 * tw1 t.P r 0; let c := 2 * tch t.P t.v t.e r 0; let i0 := (t.fc - t.df - r.hm - 1) / T
    tanIn n T w sg t r L0 L1 (t.df + c) ((t.fc + t.df + r.hm + 1) / T - i0) i0 (first n w sg i0 L0 L1 c A)
  else ucrude n T w sg (t.fc - t.df - r.hm - 1) (t.fc + t.df) (t.fc - t.df) (t.fc + t.df + r.hm + 1) A

def utanAF (n T w : Nat) (sg : Bool) (t : Tan) (r : Rts) (A : Array Nat) : Array Nat :=
  if T44 ≤ t.P && t.v ≤ 4 * t.P && t.e ≤ 16 * t.P then
    let L0 := 2 * tw0 t.P r 0; let L1 := 2 * tw1 t.P r 0; let c := 2 * tch t.P t.v t.e r 0; let i0 := (t.fc - t.df - r.hm - 1) / T
    tanIn n T w sg t r L0 L1 (t.df + c) ((t.fc + t.df + r.hm + 1) / T - i0) i0 (first n w sg i0 L0 L1 c A)
  else ucrude n T w sg (t.fc - t.df - r.hm - 1) (t.fc + t.df) (t.fc - t.df) (t.fc + t.df + r.hm + 1) A
@[csimp] theorem utanA_eqF : @utanA = @utanAF := rfl

/-! ### Records -/
/-- floating point data of a box and a cell for the hints -/
structure Fb where
  (x xx xy y yx yy r rho q2 : Float)
@[inline] def f2i (z : Float) : I BT := cut BT (z.round).toInt64
@[noinline] def pi : Float := 3.141592653589793
@[noinline] def pi2 : Float := 2 * pi
@[noinline] def S28 : Float := 268435456.0
@[noinline] def f1 : Float := 1.0
@[noinline] def f4 : Float := 4.0
@[noinline] def f3072 : Float := 3072.0
@[noinline] def f8192 : Float := 8192.0
@[noinline] def aStep : Float := 3072.0 / (2 * pi)
@[noinline] def aStepI : Float := 2 * pi / 3072.0
/-- everything about a box -/
structure Bd where
  B : Bx
  f : Fb
/-- a disk of a cell: the point, its floating point coordinates, its index, positions of the three neighbors (or the number of disks) -/
structure Di where
  D : Dk
  (lx ly : Float)
  (idx n0 n1 n2 : Nat)
/-- everything about a cell -/
structure Cd where
  C : Ce
  ds : Array Di
/-- an end from floating point data; its allowance is computed, `k = 0` if refused -/
@[inline] def mkEnd (tb : Tb) (B : Bx) (C : Ce) (f : Fb) (D : Dk) (T : P10 (4 * BN)) (lx ly : Float) (sg : Bool) (al : Float) (ea : Nat) : En :=
  let e := Float.cos al; let s := Float.sin al
  let px := lx - f.x; let py := ly - f.y
  let U := e * px + s * py; let V := e * py - s * px
  let i := f1 / (f.r * V)
  let gx := (lx * f.xx + ly * f.yx + f.r * (e * f.xx + s * f.yx)) * i
  let gy := (lx * f.xy + ly * f.yy + f.r * (e * f.xy + s * f.yy)) * i
  let gz := -(f.r + U) * f.rho * i
  let an := (al * aStep).round
  let t := al - an * aStepI
  let a := (an + nf ea).toUInt64.toNat
  let tx := f2i (gx * S28); let ty := f2i (gy * S28); let tz := f2i (gz * S28); let t0 := f2i (t * S28)
  match tb.c[a % 3072]?, tb.s[a % 3072]? with
  | some c, some sn =>
    let UU := uP B D c sn; let VV := vP B D c sn
    let G := gP C T UU VV ⟨t0, tx, ty, tz⟩
    let cG := add (add (add G.a G.a) G.xx) (add G.yy G.zz)
    let t0 := f2i (t * S28 - cG.x.toFloat / f8192 / (f4 * f.r * V))
    let th : L4 BT := ⟨t0, tx, ty, tz⟩
    mkEn a th (endK B C D.n T UU VV sg th)
  | _, _ => En.bad

/-- record: kind 0 no arc, 1 two linear ends, 2 a range with a tangent arc, 3 a range, 9 refused -/
structure Rc where
  (kind sl sh el eh : Nat)
  (s e : En)
  t : Tan
def tan0 : Tan := ⟨false, 0, 0, 0, 0, 0, 0, 0, 0⟩
def Rc.bad : Rc := ⟨9, 0, 0, 0, 0, En.bad, En.bad, tan0⟩
instance : Inhabited Rc := ⟨Rc.bad⟩
/-- a record is refused if its ranges are out of order -/
@[inline] def Rc.chk (r : Rc) : Rc :=
  if r.sl ≤ r.sh ∧ r.el ≤ r.eh ∧ r.sh ≤ r.eh ∧ r.sl ≤ r.el ∧ r.sl < r.eh ∧ r.eh < r.sl + TU ∧ r.eh < 17592186044416 then r else Rc.bad
@[inline] def Rc.chkF (r : Rc) : Rc :=
  if r.sl ≤ r.sh ∧ r.el ≤ r.eh ∧ r.sh ≤ r.eh ∧ r.sl ≤ r.el ∧ r.sl < r.eh ∧ r.eh < r.sl + TU ∧ r.eh < T44 then r else Rc.bad
@[csimp] theorem Rc.chk_eqF : @Rc.chk = @Rc.chkF := rfl
/-- a range from tests at table angles: outside `ol`, `ir'`, inside `il`, `ir` (if `inn`) -/
def cruRec (tab : Nat) (b : Num.Box) (C : Num.Cell) (idx ol il ir or' : Nat) (inn : Bool) : Rc :=
  if ol < or' ∧ Num.outside tab b C idx ol = true ∧ Num.sideOK tab b C idx 0 ol = true ∧ Num.outside tab b C idx or' = true ∧ Num.sideOK tab b C idx 1 or' = true ∧
    (inn = true → Num.inside tab b C idx il = true ∧ Num.inside tab b C idx ir = true)
  then Rc.chk ⟨3, ol * STEP, (if inn then il else or') * STEP, (if inn then ir else ol) * STEP, or' * STEP, En.bad, En.bad, tan0⟩ else Rc.bad
/-- search of a range near the table angle `a0`; slow, rare; nothing is claimed about the result -/
def crudeS (tab : Nat) (b : Num.Box) (C : Num.Cell) (idx : Nat) (a0 : Nat) : Option (Nat × Nat × Nat × Nat × Bool) := Id.run do
  let srch (up : Bool) : Option Nat := Id.run do
    let tst (k : Nat) : Bool := let a := if up then a0 + k else a0 - k; Num.outside tab b C idx a && Num.sideOK tab b C idx (if up then 1 else 0) a
    let mut i := 1
    for _ in [0:11] do
      if i < 1400 && !tst i then i := min (i * 2) 1400
    if i = 1400 && !tst i then return none
    let mut lo := i / 2; let mut hi := i
    for _ in [0:11] do
      if hi - lo > 1 then
        let q := (lo + hi) / 2
        if tst q then hi := q else lo := q
    return some hi
  match srch false, srch true with
  | some x, some y =>
    let o0 := a0 - x; let o1 := a0 + y
    let mut il := 0; let mut ir := 0; let mut any := false
    let st := max 1 ((o1 - o0) / 24)
    for k in [0:26] do
      let a := o0 + st * k
      if a ≤ o1 && Num.inside tab b C idx a then
        if !any then il := a; any := true
        ir := a
    return some (o0, il, ir, o1, any)
  | _, _ => return none
/-- the range that a search has found, checked -/
def crudeOf (tab : Nat) (b : Num.Box) (C : Num.Cell) (idx : Nat) (x : Option (Nat × Nat × Nat × Nat × Bool)) : Rc :=
  match x with
  | some (ol, il, ir, or', inn) => cruRec tab b C idx ol il ir or' inn
  | none => Rc.bad
def crude (tab : Nat) (b : Num.Box) (C : Num.Cell) (idx : Nat) (a0 : Nat) : Rc := crudeOf tab b C idx (crudeS tab b C idx a0)
/-- a range with a tangent arc, else a search -/
def tanRec (tab : Nat) (b : Num.Box) (C : Num.Cell) (idx a : Nat) (t : Tan) : Rc :=
  let r := rts t
  if t.ok = true ∧ rtsOK t r = true ∧ t.df + r.hm + 1 ≤ t.fc then
    Rc.chk ⟨2, t.fc - t.df - r.hm - 1, t.fc + t.df - r.hl, t.fc - t.df + r.hl, t.fc + t.df + r.hm + 1, En.bad, En.bad, t⟩
  else crude tab b C idx a
/-- the record of a disk; allowances above `Tq` are refused -/
def rec1 (tab : Nat) (tb : Tb) (C : Ce) (bd : Bd) (D : Di) (Tq : Nat) : Rc :=
  let B := bd.B; let f := bd.f
  let S := tB B D.D
  if noarc B C S = true then ⟨0, 0, 0, 0, 0, En.bad, En.bad, tan0⟩ else
  let T := S.add (r2P C)
  let px := D.lx - f.x; let py := D.ly - f.y
  let R2 := px * px + py * py; let R := R2.sqrt
  let k := (f.r * f.r + R2 - f.q2) / (2 * f.r * R)
  let mid := Float.atan2 (-py) (-px)
  let go (_ : Unit) : Rc :=
    let a := ((if mid < 1.6 then mid + 2 * pi else mid) * (3072 / (2 * pi))).round.toUInt64.toNat
    tanRec tab B.b C.C D.idx a (tan tab B.b C.C D.idx a)
  if k ≥ 0.9999999 then go () else
  let hw := Float.acos k
  let ea := if mid - hw < 0.1 then 3072 else 0
  let s := mkEnd tb B C f D.D T D.lx D.ly false (mid - hw) ea
  let e := mkEnd tb B C f D.D T D.lx D.ly true (mid + hw) ea
  let Tq := min Tq (hw * 549755813888.0).toUInt64.toNat
  if s.k = 0 ∨ e.k = 0 ∨ Tq < s.k ∨ Tq < e.k then go () else
  if s.hi ≤ e.lo ∧ e.hi < s.lo + TU then Rc.chk ⟨1, s.lo, s.hi, e.lo, e.hi, s, e, tan0⟩ else go ()

/-! ### One region -/
structure Pst where
  /-- canceled ends: `2 k` the end of `k`, `2 k + 1` the start of `k` -/
  c : Array Bool
  A : Array Nat
  ok : Bool
@[inline] def free (c : Array Bool) (i j : Nat) : Bool := !c[i]! && !c[j]!
@[inline] def mark (c : Array Bool) (i j : Nat) : Array Bool := (c.set! i true).set! j true
@[inline] def tr (n w : Nat) (sg : Bool) (ua ub : Nat) (A : Array Nat) : Array Nat :=
  if ub ≠ 0 then turn n w (!sg) 1 A else if ua ≠ 0 then turn n w sg 1 A else A
/-- the common part of two neighbors, the first turned by `ua`, the second by `ub` -/
@[inline] def pairU (n T w : Nat) (sg : Bool) (ka kb : Nat) (a b : Rc) (ua ub : Nat) (c : Array Bool) (A : Array Nat) (ok : Bool) : Pst :=
  let sla := a.sl + ua; let sha := a.sh + ua; let ela := a.el + ua; let eha := a.eh + ua
  let slb := b.sl + ub; let shb := b.sh + ub; let elb := b.el + ub; let ehb := b.eh + ub
  if sla + TU ≤ ehb ∨ slb + TU ≤ eha then ⟨c, A, false⟩ else
  if eha ≤ slb ∨ ehb ≤ sla then ⟨c, A, ok⟩ else
  if a.kind = 1 ∧ b.kind = 1 ∧ sha ≤ slb ∧ eha ≤ elb then
    if (shb ≤ ela ∨ slb + shb < ela + eha) ∧ free c (2 * ka) (2 * kb + 1) = true then
      ⟨mark c (2 * ka) (2 * kb + 1), if shb ≤ ela then tr n w sg ua ub A else ugap n T w sg a.e b.s ua ub (tr n w sg ua ub A), ok⟩
    else ⟨c, ugap n T w sg b.s a.e ub ua A, ok⟩
  else if a.kind = 1 ∧ b.kind = 1 ∧ shb ≤ sla ∧ ehb ≤ ela then
    if (sha ≤ elb ∨ sla + sha < elb + ehb) ∧ free c (2 * kb) (2 * ka + 1) = true then
      ⟨mark c (2 * kb) (2 * ka + 1), if sha ≤ elb then tr n w sg ub ua A else ugap n T w sg b.e a.s ub ua (tr n w sg ub ua A), ok⟩
    else ⟨c, ugap n T w sg a.s b.e ua ub A, ok⟩
  else if shb ≤ sla ∧ eha ≤ elb ∧ free c (2 * ka) (2 * ka + 1) = true then ⟨mark c (2 * ka) (2 * ka + 1), A, ok⟩
  else if sha ≤ slb ∧ ehb ≤ ela ∧ free c (2 * kb) (2 * kb + 1) = true then ⟨mark c (2 * kb) (2 * kb + 1), A, ok⟩
  else ⟨c, ucrude n T w sg (max sla slb) (max sha shb) (min ela elb) (min eha ehb) A, ok⟩
/-- one pair of neighbors -/
@[inline] def pair (n T w : Nat) (sg : Bool) (R : Array Rc) (ka kb : Nat) (s : Pst) : Pst :=
  match s with
  | ⟨c, A, ok⟩ =>
  if kb < R.size then
    let b := R[kb]!
    if b.kind = 0 then ⟨c, A, ok⟩ else
    let a := R[ka]!
    let ca := a.sl + a.eh; let cb := b.sl + b.eh
    if cb + TU < ca then pairU n T w sg ka kb a b 0 TU c A ok
    else if ca + TU < cb then pairU n T w sg ka kb a b TU 0 c A ok
    else pairU n T w sg ka kb a b 0 0 c A ok
  else ⟨c, A, ok⟩
def nbr (d : Di) (q : Nat) : Nat := if q = 0 then d.n0 else if q = 1 then d.n1 else d.n2
def pairs (n T w : Nat) (sg : Bool) (nb : Nat → Nat → Nat) (R : Array Rc) : Nat → Nat → Pst → Pst
  | 0, _, s => s
  | fuel + 1, k, s => pairs n T w sg nb R fuel (k + 1)
      (if R[k]!.kind = 0 then s else pair n T w sg R k (nb k 2) (pair n T w sg R k (nb k 1) (pair n T w sg R k (nb k 0) s)))
/-- the ends of the disk `k` that no pair has canceled -/
@[inline] def fin1 (n T w : Nat) (sg : Bool) (R : Array Rc) (c : Array Bool) (k : Nat) (s : Array Nat × Bool) : Array Nat × Bool :=
  match s with
  | (A, ok) =>
  let a := R[k]!; let ce := c[2 * k]!; let cs := c[2 * k + 1]!
  if a.kind = 0 then (A, ok) else
  if a.kind = 1 then
    let A := if cs = true then A else uend n T w sg a.s A
    (if ce = true then A else uend n T w (!sg) a.e A, ok)
  else if ce = true ∧ cs = true then (A, ok)
  else if ce = false ∧ cs = false then
    if a.kind = 2 then (utanA n T w (!sg) a.t (rts a.t) A, ok) else
    if a.kind = 3 then (ucrude n T w (!sg) a.sl a.sh a.el a.eh A, ok) else (A, false)
  else (A, false)
def fins (n T w : Nat) (sg : Bool) (R : Array Rc) (c : Array Bool) : Nat → Nat → Array Nat × Bool → Array Nat × Bool
  | 0, _, s => s
  | fuel + 1, k, s => fins n T w sg R c fuel (k + 1) (fin1 n T w sg R c k s)
/-- the region with weight `w`, `sg = true`: added, else subtracted -/
def region (n T w : Nat) (sg : Bool) (nb : Nat → Nat → Nat) (R : Array Rc) (A : Array Nat) : Array Nat × Bool :=
  let K := R.size
  match pairs n T w sg nb R K 0 ⟨Array.replicate (2 * K) false, turn n w sg 1 A, R.all fun r => decide (r.kind ≤ 3)⟩ with
  | ⟨c, A, ok⟩ => fins n T w sg R c K 0 (A, ok)
end SigmaFifteen.Sx
