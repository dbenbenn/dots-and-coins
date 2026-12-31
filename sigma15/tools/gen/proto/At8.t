import Solutions.Sigma15.SxF3
import Solutions.Sigma15.Ex.QRule
import Si
open SigmaFifteen SigmaFifteen.Num SigmaFifteen.Sx SigmaFifteen.Pr
def nums (s : String) : Array Nat := ((s.splitOn " ").filterMap String.toNat?).toArray
def rdB (f : String) : IO (Array Bb) := do
  let L ← IO.FS.lines f
  let bx (a : Array Nat) (o : Nat) : Box := ⟨a[o]!, a[o+1]!, a[o+2]!, a[o+3]!, a[o+4]!, a[o+5]!, a[o+6]!, a[o+7]!, a[o+8]!, a[o+9]!⟩
  return (L.extract 2 L.size).map fun s =>
    let a := nums s
    (⟨(a[0]!, a[1]!), (List.range ((a.size - 4) / 21)).map fun i => ⟨bx a (4 + 21*i), bx a (14 + 21*i), a[24 + 21*i]!⟩, a[2]!, a[3]!⟩ : Bb)
abbrev St := Array Float
def sumF (n f : Nat) (A : Array Nat) : Float := ((List.range n).foldl (fun s i => s + A.getD (12*i+f) 0) 0).toFloat
partial def walk (K : Ctx) (Z : Array Nat) (tol : Float) (dm : Nat) (dp w : Nat) (B : Bx) (S : IO.Ref St) (E : IO.Ref (Array String)) : IO Unit := do
  let bd := Bd.of B K.C
  let R := K.cd.ds.map fun D => SigmaFifteen.Si.rec1Q K.tab K.tb K.cd.C bd D (Sx.TU / 64)
  let wr := wraps (SigmaFifteen.Si.nbK K) R
  let (co, sx, sy) := SigmaFifteen.Si.estB K bd.f R
  let ax := B.X.b.x.toInt.natAbs + B.Y.b.x.toInt.natAbs; let ay := B.X.c.x.toInt.natAbs + B.Y.c.x.toInt.natAbs
  let add := fun (i : Nat) (x : Float) => S.modify fun s => s.modify i (· + x)
  if dp < dm ∧ 0 < ax + ay ∧ (co + (if wr then K.n.toFloat else 0)) * w.toFloat / (65536.0 * 1024) > tol then
    let d := if ax = 0 then true else if ay = 0 then false else decide (sx < sy)
    match SigmaFifteen.Si.half d (-1) B, SigmaFifteen.Si.half d 1 B with
    | some B0, some B1 => walk K Z tol dm (dp+1) (w/2) B0 S E; walk K Z tol dm (dp+1) (w/2) B1 S E
    | _, _ => add 7 1
  else
    let has := fun (k : Nat) => R.any fun r => r.kind == k
    let R := if has 9 then SigmaFifteen.Si.recs2 K.tab K.cd.C K.cd.ds bd R else R
    let wr := wraps (SigmaFifteen.Si.nbK K) R
    let A := if wr then (halfs K.n K.T w true K.n 0 Z) else (SigmaFifteen.Si.region K.n K.T w true (SigmaFifteen.Si.nbK K) R Z).1
    let c := (if ax + ay = 0 then 0 else if wr then 1 else if has 3 then 2 else if has 2 then 3 else 4) + (if dp = dm then 5 else 0)
    add (3 * c) (sumF K.n 8 A / K.T.toFloat / (65536.0 * 1024 * 16)); add (3 * c + 1) (w.toFloat / (65536.0 * 1024)); add (3 * c + 2) 1
    if sumF K.n 8 A / K.T.toFloat / (65536.0 * 1024 * 16) > 1 && (← E.get).size < 30 then
      let f := bd.f
      for j in [0:R.size] do if (R.getD j Rc.bad).kind == 3 then
        match K.cd.ds[j]? with
        | none => pure ()
        | some D =>
          let r := R.getD j Rc.bad
          let px := D.lx - f.x; let py := D.ly - f.y; let R2 := px * px + py * py; let q := R2.sqrt
          let k := (f.r * f.r + R2 - f.q2) / (2 * f.r * q)
          let dk := fun (x y : Float) => let a := -2 * (px * x + py * y); let b := 2 * (f.x * x + f.y * y); ((a - b) / (2 * f.r * q) - k * a / (2 * R2)).abs
          let mid := Float.atan2 (-py) (-px); let hw := Float.acos (if k > 0.999 then 0.999 else k)
          let tt := fun (al : Float) (sg : Bool) => Id.run do
            let e := Float.cos al; let s := Float.sin al; let U := e * px + s * py; let V := e * py - s * px; let i := 1.0 / (f.r * V)
            let gx := (D.lx * f.xx + D.ly * f.yx + f.r * (e * f.xx + s * f.yx)) * i
            let gy := (D.lx * f.xy + D.ly * f.yy + f.r * (e * f.xy + s * f.yy)) * i
            let gz := -(f.r + U) * f.rho * i
            let an := (al * (3072.0 / (2 * pi))).round; let t := al - an * (2 * pi / 3072.0)
            let a := (an + 3072).toUInt64.toNat
            let T := (tB B D.D).add (r2P K.cd.C)
            let f28 := fun (z : Float) => f2i (z * S28)
            match K.tb.c[a % 3072]?, K.tb.s[a % 3072]? with
            | some c, some sn =>
              let UU := uP B D.D c sn; let VV := vP B D.D c sn; let th : L4 BT := ⟨f28 t, f28 gx, f28 gy, f28 gz⟩
              let g := absG (gP K.cd.C T UU VV th)
              let m := fun (x : Nat) => x.toFloat / S28
              return s!"V {V} g {gx} {gy} {gz} t {t}; G {m g} errA {m (Sx.errA B.b K.cd.C.C (thT th))} kT {m (SigmaFifteen.Si.kT K.cd.C D.D c sn (thT th))} endK {(SigmaFifteen.Si.endK B K.cd.C D.D.n T UU VV (SigmaFifteen.Si.kT K.cd.C D.D c sn (thT th)) sg th).toFloat / 1099511627776.0}"
            | _, _ => return ""
          E.modify (·.push s!"dp {dp} dl {sumF K.n 8 A / K.T.toFloat / (65536.0 * 1024 * 16)} w {w.toFloat/67108864} k {k} kx {dk f.xx f.yx} ky {dk f.xy f.yy} kz {f.rho * (1 / q - k / f.r).abs} hw {hw} a2 {B.b.a2.toFloat/S28/f.r} eY {B.b.eY.toFloat/S28/f.r} | widths {((r.sh - r.sl) + (r.eh - r.el)).toFloat / 1099511627776.0} {(r.eh - r.sl).toFloat/ 1099511627776.0} | {tt (mid + hw) true}")
def job (s : String) : IO Unit := do
  let w := (s.splitOn " ").toArray
  let b ← rdB w[0]!; let n := w[1]!.toNat!; let tol := w[4]!.toNat!.toFloat / 1000; let dm := w[5]!.toNat!
  let tb := Tb.of tabV; let C := mkCell w[2]!.toNat! w[3]!.toNat!; let T := Sx.TU / n
  match Cd.of C with
  | none => IO.println "no cell"
  | some cd =>
    let K : Ctx := ⟨tabV, tb, C, cd, n, T⟩
    let E ← IO.mkRef (#[] : Array String)
    let S ← IO.mkRef (Array.replicate 32 (0:Float))
    let Z := Array.replicate (12 * n + 2) 0; let mut o := ""; let mut pp := 0
    for (x, i) in b.toList.zipIdx do if x.k.1 == 0 ∧ i % 8 == 3 then for P in x.P do
      pp := pp + 1
      match Bx.of P.b with
      | none => pure ()
      | some X => walk K Z tol dm 0 (P.w * 1024) X S E
    let s ← S.get; let g := fun i => (s.getD i 0)
    IO.println s!"{w[0]!.drop 27} n {n} r {C.rl.toFloat / 2^28}: pieces {pp} (dl sum, weight, number): blob {g 0} {g 1} {g 2}, wrap {g 3} {g 4} {g 5}, crude {g 6} {g 7} {g 8}, tangent {g 9} {g 10} {g 11}, linear {g 12} {g 13} {g 14} | at greatest depth: wrap {g 18} {g 19} {g 20}, crude {g 21} {g 22} {g 23}, tangent {g 24} {g 25} {g 26}, linear {g 27} {g 28} {g 29}"
    for e in (← E.get) do IO.println e
def mainE : IO Unit := do
  for s in (← IO.FS.lines (← IO.getEnv "JOBS").get!) do job s
#eval mainE
