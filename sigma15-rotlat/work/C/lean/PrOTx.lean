import Solutions.Sigma15R.PrVp
open SigmaFifteen.FarR.Pair SigmaFifteen.Bes
def rd (s : String) : IO (List WD) := do
  let t ← IO.FS.readFile s
  let mut l : Array WD := #[]
  for ln in t.splitOn "\n" do
    let w := (ln.splitOn " ").filter (· ≠ "") |>.map String.toInt!
    if w.length == 5 then l := l.push ⟨w[0]!, w[1]!, w[2]!.toNat, w[3]!, w[4]!⟩
  return l.toList
def dl (p1 p2 : Float) : Float := Id.run do
  let j0 := p2.round; let mut b := 1e9
  for dj in [0:3] do
    let j := j0 + dj.toFloat - 1
    let i0 := ((p1 - j) / 2).round
    for di in [0:3] do
      let i := i0 + di.toFloat - 1
      let d := (p1 - 2*i - j)^2 + 3*(p2 - j)^2
      if d < b then b := d
  return b.sqrt
def sc : Float := 2.3283064365386963e-10
def spF (zwt pw : Float) (single : Bool) (b : Bx) : Nat := Id.run do
  let x1 := Float.ofInt b.x1 * sc; let x2 := Float.ofInt b.x2 * sc; let v := Float.ofInt b.v * sc * 3.141592653589793; let z := Float.ofInt b.z * sc
  let s0 := Float.ofInt b.h1 * sc; let s1 := Float.ofInt b.h2 * sc * 1.7320508075688772; let s2 := Float.ofInt b.hv * sc * 3.141592653589793 * z; let s3 := Float.ofInt b.hz * sc
  let e := s0 + s1 + s2 + s3
  let w1 := z * v.cos; let w2 := z * v.sin / 1.7320508075688772
  let f := fun d : Float => (1 / (if d < 0.5 * e then 0.5 * e else d)) ^ pw
  let rx := f (dl x1 x2); let rw := f (dl w1 w2); let ry := if single then 0 else f (dl (x1 - w1) (x2 - w2))
  let a := #[s0 * (rx + ry), s1 * (rx + ry), s2 * (rw + ry), s3 * (rw + ry) * zwt]
  let mut k := 0
  for i in [1:4] do
    if a[i]! > a[k]! then k := i
  return k
def nearL (p1 p2 : Float) : Float × Float := Id.run do
  let j0 := p2.round; let mut b := 1e9; let mut best := (0.0, 0.0)
  for dj in [0:3] do
    let j := j0 + dj.toFloat - 1
    let i0 := ((p1 - j) / 2).round
    for di in [0:3] do
      let i := i0 + di.toFloat - 1
      let d := (p1 - 2*i - j)^2 + 3*(p2 - j)^2
      if d < b then b := d; best := (2*i + j, j)
  return best
def spV (zwt pw cf : Float) (single : Bool) (b : Bv) (aw fl : Float := 0.01) : Nat × (SigmaFifteen.FarR.OneB.I64 SigmaFifteen.FarR.Pair.BB × SigmaFifteen.FarR.OneB.I64 SigmaFifteen.FarR.Pair.BB) :=
  match b.k with
  | .cart =>
    let bx : Bx := ⟨b.c0, b.h0, b.c1, b.h1, b.c2, b.h2, b.c3, b.h3⟩
    let x1 := Float.ofInt b.c0 * sc; let x2 := Float.ofInt b.c1 * sc; let v := Float.ofInt b.c2 * sc * 3.141592653589793; let z := Float.ofInt b.c3 * sc
    let e := (Float.ofInt b.h0 + Float.ofInt b.h1 * 1.7320508075688772 + Float.ofInt b.h2 * 3.141592653589793 * z + Float.ofInt b.h3) * sc
    let w1 := z * v.cos; let w2 := z * v.sin / 1.7320508075688772
    let dx := dl x1 x2; let dy := dl (x1 - w1) (x2 - w2)
    let toI := fun (f : Float) => cl30 (f * 67108864).round.toInt64
    let dw := dl w1 w2
    let ex := (Float.ofInt b.h0 + Float.ofInt b.h1 * 1.7320508075688772) * sc
    let ew := (Float.ofInt b.h2 * 3.141592653589793 * z + Float.ofInt b.h3) * sc
    if dx < cf * ex then (4, let l := nearL x1 x2; (toI l.1, toI l.2))
    else if dw < cf * ew then (6, let l := nearL w1 w2; (toI l.1, toI l.2))
    else if !single && dy < cf * e && ew > ex then (if Float.ofInt b.h2 * 3.141592653589793 * z > Float.ofInt b.h3 then 2 else 3, default)
    else if !single && dy < cf * e then (5, let l := nearL (x1 - w1) (x2 - w2); (toI l.1, toI l.2))
    else (spF zwt pw single bx, default)
  | .wp .. =>
    let a := #[Float.ofInt b.h0 * sc, Float.ofInt b.h1 * sc * 1.7320508075688772, Float.ofInt b.h2 * sc * 3.141592653589793 * (max (Float.ofInt (b.c3 + b.h3) * sc) 0.05), Float.ofInt b.h3 * sc]
    Id.run do
      let mut k := 0
      for i in [1:4] do
        if a[i]! > a[k]! then k := i
      return (k, default)
  | _ =>
    let z := Float.ofInt b.c3 * sc
    let a := #[Float.ofInt b.h0 * sc, Float.ofInt b.h1 * sc * 3.141592653589793 * (max (Float.ofInt (b.c0 + b.h0) * sc) fl) * aw, Float.ofInt b.h2 * sc * 3.141592653589793 * z, Float.ofInt b.h3 * sc]
    Id.run do
      let mut k := 0
      for i in [1:4] do
        if a[i]! > a[k]! then k := i
      return (k, default)
def diagBox (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (b : Bv) : String :=
  let f := b.fm z0 z1
  s!"out {b.out f} outDom {outDom f z0 z1} " ++
  match Pp.tpTM bp0 f.X1 f.X2 f.Ps, Pp.tpTM bp1 f.X1 f.X2 f.Ps with
  | some T0, some T1 =>
    let L := T0.add (f.S.mul (T1.sub T0))
    match cellQ (fun _ _ _ => True) rulesT (fun _ => trivial) f.X1 f.X2 f.W1 f.W2 f.Z f.sX f.sW f.sY single 0.01 with
    | some cc => s!"gap {gapK L cc.R} Lok {L.ok} Rok {cc.R.ok} Rr {cc.R.r.z} Pc {Float.ofInt (aK * L.c.z) / 1536.0e6 / 67108864.0} Hc {Float.ofInt (kLo * cc.R.c.z) / 1536.0e6 / 67108864.0} Pr {Float.ofInt (aK * L.r.z) / 1536.0e6 / 67108864.0} abc {Float.ofInt (kLo * cc.a.c.z) / 1536.0e6 / 67108864.0} {Float.ofInt (kLo * cc.b.c.z) / 1536.0e6 / 67108864.0} {Float.ofInt (kLo * cc.c.c.z) / 1536.0e6 / 67108864.0} r {cc.a.r.z} {cc.b.r.z} {cc.c.r.z} Pl {(L.l0.z, L.l1.z, L.l2.z, L.l3.z)} Hl {(cc.R.l0.z, cc.R.l1.z, cc.R.l2.z, cc.R.l3.z)}"
    | none => "cellQ none"
  | none, _ => "tp0 none"
  | _, none => "tp1 none"
def gapB (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (b : Bv) : Float :=
  let f := b.fm z0 z1
  if b.out f || outDom f z0 z1 then 1e9 else
  match Pp.tpTM bp0 f.X1 f.X2 f.Ps, Pp.tpTM bp1 f.X1 f.X2 f.Ps with
  | some T0, some T1 =>
    let L := T0.add (f.S.mul (T1.sub T0))
    match cellQ (fun _ _ _ => True) rulesT (fun _ => trivial) f.X1 f.X2 f.W1 f.W2 f.Z f.sX f.sW f.sY single tol with
    | some cc => if cc.R.ok && L.ok then gapK L cc.R else -1e9
    | none => -1e9
  | _, _ => -1e9
def probe (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (b : Bv) (kh : Nat) : Nat :=
  if kh == 3 then 3 else
  let g := fun k => let p := b.halves k; min (gapB bp0 bp1 z0 z1 single tol p.1) (gapB bp0 bp1 z0 z1 single tol p.2)
  let gp := gapB bp0 bp1 z0 z1 single tol b
  let gz := g 3; let gk := g kh
  if gp > -1e8 && gz > -1e8 && gz - gp > 0.02 && gz - gp > 2 * (gk - gp) then 3 else kh
/-- the spread of the interpolation in z over the box, units of H (TP) -/
def zspread (bp0 bp1 : Pp.BP) (z0 z1 : Int) (b : Bv) : Float :=
  let f := b.fm z0 z1
  match Pp.tpTM bp0 f.X1 f.X2 f.Ps, Pp.tpTM bp1 f.X1 f.X2 f.Ps with
  | some T0, some T1 => (Float.ofInt (T1.c.z - T0.c.z)).abs * 32 / 67108864 * Float.ofInt (2 * b.h3) / Float.ofInt (16 * (z1 - z0))
  | _, _ => 0
structure St where
  n : Nat := 0
  fail : Nat := 0
  dmax : Nat := 0
  worst : Float := 1e9
  cap : Nat := 1000000000
  deep : Array Bv := #[]
  rb : Int × Int × Int × Int := (0, 0, 0, 0)
  skip : Nat := 0
  xs : Bool := false
  dd : Nat := 18
  zsp : Float := 0.05
  awm : Float := 1
partial def rec (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol zwt zwf pw cf : Float) (n : Nat) (d dm : Nat) (b : Bv) (s : St) : Bool × St :=
  let s := {s with n := s.n + 1, dmax := max s.dmax d}
  if s.n > s.cap then (false, s) else
  let xo : Bool := match b.k with
    | .yp .. =>
      let f := b.fm z0 z1
      let (a1, b1, a2, b2) := s.rb
      f.X1.ok && f.X2.ok && (decide (f.X1.hi.z < a1) || decide (b1 < f.X1.lo.z) || decide (f.X2.hi.z < a2) || decide (b2 < f.X2.lo.z))
    | _ => false
  if xo && s.xs then (true, {s with skip := s.skip + 1}) else
  let ok := boxV (fun _ _ _ => True) rulesT (fun _ => trivial) bp0 bp1 z0 z1 single tol b
  if ok then (true, s) else
  let s := if d == s.dd && s.deep.size < 400 then {s with deep := s.deep.push b} else s
  if d ≥ dm then (false, {s with fail := s.fail + 1}) else
  let (aw, fl) : Float × Float := match b.k with
    | .cart => (1, 0.01)
    | .wp .. => (1, 0.01)
    | _ => let f := b.fm z0 z1; if (Pp.tpTM bp0 f.X1 f.X2 f.Ps).isSome then (s.awm, 0.01) else (1, 0)
  let (k, l) := spV (if zwt == 0 then zwf else zwt) pw cf single b aw fl
  let k := if zwt == 0 && k < 4 && (match b.k with | .cart => true | _ => false) && ((b.c3 - 8589934592).natAbs < 12884902 || zspread bp0 bp1 z0 z1 b > s.zsp) then probe bp0 bp1 z0 z1 single tol b k else k
  if k < 4 then
    let p := b.halves k
    let (a1, s) := rec bp0 bp1 z0 z1 single tol zwt zwf pw cf n (d+1) dm p.1 s
    let (a2, s) := rec bp0 bp1 z0 z1 single tol zwt zwf pw cf n (d+1) dm p.2 s
    (a1 && a2, s)
  else match (if k == 6 then coverW z0 z1 b l.1 l.2 n else cover z0 z1 b (k == 5) l.1 l.2 n) with
    | none => (false, {s with fail := s.fail + 1000000})
    | some L => L.foldl (fun (acc : Bool × St) c => let (a, s) := rec bp0 bp1 z0 z1 single tol zwt zwf pw cf n (d+1) dm c acc.2; (acc.1 && a, s)) (true, s)
def main (args : List String) : IO Unit := do
  let a := args.toArray
  let l0 ← rd a[0]!; let l1 ← rd a[1]!
  let hs := a[2]!.toNat!; let z0 := a[3]!.toInt!; let z1 := a[4]!.toInt!
  let zl := a[5]!.toInt!; let zh := a[6]!.toInt!   -- test range of z, units 2^-32
  let n := a[7]!.toNat!; let dm := a[8]!.toNat!; let single := a[9]! == "1"; let tol := (a[10]!.toInt!).toNat.toFloat / 1000; let pw := 0.5; let cf := 2.0
  let seed := a[11]!.toNat!
  let cap := ((← IO.getEnv "CAP").getD "1000000000").toNat!
  let zwt : Float := ((← IO.getEnv "ZW").getD "1").toNat!.toFloat
  let xs := (← IO.getEnv "XSKIP").isSome
  let zwf : Float := ((← IO.getEnv "ZWF").getD "1000").toNat!.toFloat / 1000
  let hd := fun (fn : String) => do
    let t ← IO.FS.readFile fn
    pure (((t.splitOn "\n").headD "").trim.toInt!)
  let (P0, P1) : Int × Int ← if a[12]! == "f" then do pure ((← hd a[0]!), (← hd a[1]!)) else pure (a[12]!.toInt! * 2 ^ 30 / 1000, a[12]!.toInt! * 2 ^ 30 / 1000)
  let t0 ← IO.monoMsNow
  let some nd0 := Pp.prep hs P0 l0 | IO.println "prep0 none"
  let some nd1 := Pp.prep hs P1 l1 | IO.println "prep1 none"
  IO.println s!"prep {(← IO.monoMsNow) - t0} ms"
  let mut g := mkStdGen seed
  let mut tot : St := {}
  let mut nf := 0
  let mut tm := 0
  let jstep := 2 ^ (15 - hs)
  let rl : Array (Nat × Int × Int) ← match (← IO.getEnv "ROOTS") with
    | some fn => do
        let t ← IO.FS.readFile fn
        pure ((t.splitOn "\n").filterMap fun ln => match (ln.splitOn " ").filter (· ≠ "") with
          | [a, b, c] => some (a.toNat! * jstep, b.toInt!, c.toInt!)
          | _ => none).toArray
    | none => pure #[]
  let n := if rl.size > 0 then rl.size else n
  for ir in [0:n] do
    let (r1, g1) := randNat g 0 (44 * 256 * 256 - 1); g := g1
    let fx := a.size > 15
    let J := if rl.size > 0 then rl[ir]!.1 else if fx then a[13]!.toNat! else (r1 / 65536) * jstep
    let i2 : Int := if rl.size > 0 then rl[ir]!.2.1 else if fx then a[14]!.toInt! else (r1 / 256) % 256
    let i1 : Int := if rl.size > 0 then rl[ir]!.2.2 else if fx then a[15]!.toInt! else r1 % 256
    let some sl0 := Pp.slice nd0 J | IO.println "slice none"
    let some sl1 := Pp.slice nd1 J | IO.println "slice none"
    let some rw0 := Pp.row sl0 i2 | IO.println s!"row none {i2}"
    let some rw1 := Pp.row sl1 i2 | IO.println "row none"
    let some bp0 := Pp.base rw0 i1 | IO.println s!"base none {i1}"
    let some bp1 := Pp.base rw1 i1 | IO.println "base none"
    let b : Bv := ⟨.cart, (2 * i1 + 1) * 2 ^ 24, 2 ^ 24, (2 * i2 + 1) * 2 ^ 23, 2 ^ 23, J * 65536, 2 ^ (30 - hs), (zl + zh) / 2, (zh - zl + 1) / 2⟩
    let t1 ← IO.monoNanosNow
    let (ok, s) := rec bp0 bp1 z0 z1 single tol zwt zwf pw cf 6 0 dm b {cap := cap, xs := xs, zsp := ((← IO.getEnv "ZSP").getD "50").toNat!.toFloat / 1000, dd := ((← IO.getEnv "DD").getD "18").toNat!, awm := ((← IO.getEnv "AWM").getD "1").toNat!.toFloat, rb := ((b.c0 - b.h0) / 64, (b.c0 + b.h0) / 64, (b.c1 - b.h1) / 64, (b.c1 + b.h1) / 64)}
    let t2 ← IO.monoNanosNow
    tm := tm + (t2 - t1)
    if !ok then nf := nf + 1
    tot := {n := tot.n + s.n, fail := tot.fail + s.fail, dmax := max tot.dmax s.dmax, worst := min tot.worst s.worst}
    let xx1 := (2 * i1.toNat.toFloat + 1) / 256; let xx2 := (2 * i2.toNat.toFloat + 1) / 512; let ps := 3.141592653589793 * J.toFloat / 65536; let zc := Float.ofInt ((zl + zh) / 2) * sc
    let ww1 := zc * ps.cos; let ww2 := zc * ps.sin / 1.7320508075688772
    if (← IO.getEnv "DEEP").isSome then
      for b in s.deep do
        IO.println s!"deep {match b.k with | .cart => 0 | .xp .. => 1 | .yp .. => 2 | .wp .. => 3} {Float.ofInt b.c0 * sc} {Float.ofInt b.c1 * sc} {Float.ofInt b.c2 * sc} {Float.ofInt b.c3 * sc} h {b.h0} {b.h1} {b.h2} {b.h3} {diagBox bp0 bp1 z0 z1 single b}"
    IO.println s!"J {J} i2 {i2} i1 {i1} dX {dl xx1 xx2} dY {dl (xx1 - ww1) (xx2 - ww2)} dW {dl ww1 ww2}: ok {ok} boxes {s.n} failed leaves {s.fail} skip {s.skip} depth {s.dmax} worst {s.worst} ms {(t2 - t1) / 1000000}"
  IO.println s!"TOTAL n {n} failing roots {nf} boxes {tot.n} mean {tot.n.toFloat / n.toFloat} us/box {tm.toFloat / 1000 / tot.n.toFloat} failed leaves {tot.fail} worst {tot.worst}"
