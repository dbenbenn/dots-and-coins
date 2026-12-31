"""mk3.py NAME TIGHT : program of mk2.py with the tolerance and the depth as arguments (tol, dm) of fineM; LG = 8"""
import re,sys,subprocess; nm,tg=sys.argv[1:3]
subprocess.run([sys.executable,'mk2.py',nm,tg,'0.03','8','10'],check=True); s=open(nm+'.lean').read()
s=s.replace('def regA (K : Ctx)','def regA (tol : Float) (K : Ctx)').replace('regA K sg fuel','regA tol K sg fuel').replace('> 0.03','> tol')
s=s.replace('def regP (K : Ctx)','def regP (tol : Float) (dm : Nat) (K : Ctx)').replace('regA K sg (8 + 1)','regA tol K sg (dm + 1)')
s=s.replace('def strB (K : Ctx)','def strB (tol : Float) (dm : Nat) (K : Ctx)').replace('regP K','regP tol dm K').replace('def strBs (K : Ctx)','def strBs (tol : Float) (dm : Nat) (K : Ctx)').replace('match strB K','match strB tol dm K').replace('match strBs K','match strBs tol dm K')
s=s.replace('def strC (tab','def strC (tol : Float) (dm : Nat) (tab').replace('(strBs ⟨','(strBs tol dm ⟨').replace('def fineS (tab','def fineS (tol : Float) (dm : Nat) (tab').replace('none => strC tab','none => strC tol dm tab').replace('def fineM (tab','def fineM (tol : Float) (dm : Nat) (tab').replace('fineS tab tb N B ⟨','fineS tol dm tab tb N B ⟨')
s=s.replace('def regA (tol','''/-- which halving helps more: movement of the ends in the two directions, weighted by the cost of the records -/
def dirS (K : Ctx) (f : Fb) (R : Array Rc) : Bool :=
  let (a, b) := (List.range R.size).foldl (fun (s : Float × Float) k => match K.cd.ds[k]? with
    | none => s
    | some D => let c := costR K.T.toFloat (R.getD k Rc.bad)
      if c == 0 then s else
      let ux := D.lx - f.x; let uy := D.ly - f.y; let q := (ux * ux + uy * uy).sqrt; let ux := ux / q; let uy := uy / q
      let m := fun (x y : Float) => (x * ux + y * uy).abs / f.r + (x * uy - y * ux).abs / q
      (s.1 + c * m f.xx f.yx, s.2 + c * m f.xy f.yy)) (0, 0)
  decide (a < b)
def regA (tol''').replace('let d := decide (ax < ay)','let d := if ax = 0 then true else if ay = 0 then false else dirS K bd.f R')
i=s.index('/-- the record of a disk; allowances above'); j=s.index('@[inline] def tcm')
r1=s[i:j]; r1=r1.replace('def rec1 (tab','''def tanRecQ (tab : Nat) (b : Num.Box) (C : Num.Cell) (idx a : Nat) (t : Tan) : Rc :=
  let r := rts t
  if t.ok = true ∧ rtsOK t r = true ∧ t.df + r.hm + 1 ≤ t.fc then
    Rc.chk ⟨2, t.fc - t.df - r.hm - 1, t.fc + t.df - r.hl, t.fc - t.df + r.hl, t.fc + t.df + r.hm + 1, En.bad, En.bad, t⟩
  else Rc.bad
/-- without the search of a range: refused there -/
def rec1Q (tab''').replace('tanRec tab B.b','tanRecQ tab B.b'); assert 'tanRecQ tab B.b' in r1
r1=r1[r1.index('def tanRecQ'):]
k=s.index('/-- records of a region -/'); s=s[:k]+r1+s[k:]
a='''    let R := recs K.tab K.tb K.cd bd (TU / 64)
'''
assert s.count(a)==1
s=s.replace(a,'''    let ax := B.X.b.x.toInt.natAbs + B.Y.b.x.toInt.natAbs; let ay := B.X.c.x.toInt.natAbs + B.Y.c.x.toInt.natAbs
    let can : Bool := decide (fuel > 0 ∧ 0 < ax + ay ∧ w % 2 = 0)
    let R := if can then K.cd.ds.map fun D => rec1Q K.tab K.tb K.cd.C bd D (TU / 64) else recs K.tab K.tb K.cd bd (TU / 64)
    let R := if can && (R.any fun r => r.kind == 9) && !(65536.0 * 2 ^ 10 * tol > w.toFloat * K.n.toFloat) then R else if can && (R.any fun r => r.kind == 9) then recs K.tab K.tb K.cd bd (TU / 64) else R
''')
b='''    let ax := B.X.b.x.toInt.natAbs + B.Y.b.x.toInt.natAbs; let ay := B.X.c.x.toInt.natAbs + B.Y.c.x.toInt.natAbs
    if fuel'''
assert b in s
s=s.replace(b,'    if fuel').replace("else ((r.sh - r.sl) + (r.eh - r.el)).toFloat / Tt * (1 +","else if r.kind = 9 then 1e9 else ((r.sh - r.sl) + (r.eh - r.el)).toFloat / Tt * (1 +")
i=s.index('/-- which halving helps more'); j=s.index('def regP (tol')
s=s[:i]+'''/-- estimated cost of a box (tiles of dl, full weight) that halving can lower, and the shares of the two directions; `k` is the cosine of half the arc -/
def estB (K : Ctx) (f : Fb) (R : Array Rc) : Float × Float × Float :=
  (List.range R.size).foldl (fun (s : Float × Float × Float) j => match K.cd.ds[j]? with
    | none => s
    | some D => let rc := R.getD j Rc.bad
      if rc.kind == 0 then s else
      let px := D.lx - f.x; let py := D.ly - f.y; let R2 := px * px + py * py; let q := R2.sqrt
      let k := (f.r * f.r + R2 - f.q2) / (2 * f.r * q)
      let dk := fun (x y : Float) => let a := -2 * (px * x + py * y); let b := 2 * (f.x * x + f.y * y); ((a - b) / (2 * f.r * q) - k * a / (2 * R2)).abs
      let kx := dk f.xx f.yx; let ky := dk f.xy f.yy; let kz := f.rho * (1 / q - k / f.r).abs
      let sn := (1 - k * k).abs.sqrt; let hw := fun (d : Float) => if d == 0 then 0 else d / (if sn < d.sqrt then d.sqrt else sn)
      let mx := hw kx + (px * f.yx - py * f.xx).abs / R2; let my := hw ky + (px * f.yy - py * f.xy).abs / R2; let mz := hw kz
      let c := if rc.kind == 9 then let W := K.n.toFloat * (min 1 ((kx + ky + kz).sqrt / 2)); W * (1 + W) else costR K.T.toFloat rc
      if mx + my < 0.5 * mz then s else (s.1 + c, s.2.1 + c * mx, s.2.2 + c * my)) (0, 0, 0)
def regA (tol : Float) (K : Ctx) (sg : Bool) : Nat → Nat → Bx → Array Nat → Array Nat × Bool
  | 0, _, _, A => (A, false)
  | fuel + 1, w, B, A =>
    let bd := Bd.of B K.C
    let R := K.cd.ds.map fun D => rec1Q K.tab K.tb K.cd.C bd D (TU / 64)
    let wr := wraps (nbK K) R
    let ax := B.X.b.x.toInt.natAbs + B.Y.b.x.toInt.natAbs; let ay := B.X.c.x.toInt.natAbs + B.Y.c.x.toInt.natAbs
    let (co, sx, sy) := estB K bd.f R
    if fuel > 0 ∧ 0 < ax + ay ∧ w % 2 = 0 ∧ (co + (if wr then K.n.toFloat else 0)) * w.toFloat / (65536.0 * 2 ^ 10) > tol then
      let d := if ax = 0 then true else if ay = 0 then false else decide (sx < sy)
      match half d (-1) B, half d 1 B with
      | some B0, some B1 =>
        match regA tol K sg fuel (w / 2) B0 A with
        | (A, true) => regA tol K sg fuel (w / 2) B1 A
        | r => r
      | _, _ => (A, false)
    else
      let R := if R.any fun r => r.kind == 9 then recs K.tab K.tb K.cd bd (TU / 64) else R
      if wraps (nbK K) R then (halfs K.n K.T w sg K.n 0 A, true) else region K.n K.T w sg (nbK K) R A
'''+s[j:]
i=s.index('/-- records of a region -/')
s=s[:i]+'''/-- a range from floating point numbers, checked; twice, then the search -/
def crudeH (tab : Nat) (C : Ce) (bd : Bd) (D : Di) : Rc :=
  let f := bd.f; let px := D.lx - f.x; let py := D.ly - f.y; let R2 := px * px + py * py; let q := R2.sqrt
  let k := (f.r * f.r + R2 - f.q2) / (2 * f.r * q)
  let dk := fun (x y : Float) => let a := -2 * (px * x + py * y); let b := 2 * (f.x * x + f.y * y); ((a - b) / (2 * f.r * q) - k * a / (2 * R2)).abs
  let dm := fun (x y : Float) => (px * y - py * x).abs / R2
  let E := bd.B.b.eY.toFloat / S28 * 4 / f.r + bd.B.b.a2.toFloat / S28 / f.r + 1e-6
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
/-- the second attempt: the refused records as ranges -/
def recs2 (tab : Nat) (C : Ce) (ds : Array Di) (bd : Bd) (R : Array Rc) : Array Rc :=
  (Array.range R.size).map fun j => let r := R.getD j Rc.bad
    if r.kind = 9 then match ds[j]? with
      | some D => crudeH tab C bd D
      | none => r
    else r
'''+s[i:]
s=s.replace('let R := if R.any fun r => r.kind == 9 then recs K.tab K.tb K.cd bd (TU / 64) else R','let R := if R.any fun r => r.kind == 9 then recs2 K.tab K.cd.C K.cd.ds bd R else R')
if len(sys.argv)>3 and sys.argv[3]=='nocap': s=s.replace('min (SigmaFifteen.Num.tch P v e r d) (r.hm + 1 - d)','(SigmaFifteen.Num.tch P v e r d)')
open(nm+'.lean','w').write(s)
