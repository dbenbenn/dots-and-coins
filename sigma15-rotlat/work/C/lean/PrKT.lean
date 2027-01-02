import Solutions.Sigma15R.PrK
open SigmaFifteen.FarR.Pair
def parseF (s : String) : Float := Float.ofInt s.toInt! / 1e15
def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut n := 0
  repeat
    let l ← stdin.getLine
    if l.isEmpty then break
    let w := (l.trim.splitOn " ").filter (· ≠ "") |>.map parseF
    if w.length < 7 then continue
    let x := w[0]!; let y := w[1]!; let a := w[2]!; let z := w[3]!; let h := w[4]!; let sg := w[5]! > 0.5; let tol := w[6]!
    if w[5]! > 1.5 then
      let s3 := 1.7320508075688772
      let c := Float.cos a; let s := Float.sin a; let hz := h; let ha := h / z
      let rho := 0.5 * (z + hz) * ha * ha + ha * hz
      let X1 := tmF x h 0 0 0 0; let X2 := tmF (y / s3) 0 (h / s3) 0 0 0
      let W1 := tmF (z * c) 0 0 (-z * s * ha) (c * hz) rho; let W2 := tmF (z * s / s3) 0 0 (z * c * ha / s3) (s * hz / s3) (rho / s3)
      let ZZ := (tmF z 0 0 0 hz 0).sqr
      let PX := (par X1 X2 false ZZ).getD #[]; let PW := (par W1 W2 true ZZ).getD #[]
      let PM := (par W1.neg W2.neg true ZZ).getD #[]; let PY := (par (X1.sub W1) (X2.sub W2) false ZZ).getD #[]
      if w[6]! > 0.5 then
        for d in acts PX PW 1 do
          IO.println s!"act pt {d.pt} N {d.Nf} a {d.af} b {d.bf} cut {d.cut} lo {d.lo} hi {d.hi} Nhi {toF d.N.hi}"
        continue
      for cn in [0:3] do
        for k in [0:12] do
          let (A, B) := if cn == 0 then (PX, PW) else if cn == 1 then (PY, PM) else (PX, PY)
          match chartT A B k tol with
          | none => IO.println s!"{cn} {k} none"
          | some R => IO.println s!"{cn} {k} {(toF R.c + toF R.r) * 2886.751345948129 / 256}"
      continue
    match cellF x y a z h h (h / z) h sg tol with
    | none => IO.println "none"
    | some R => IO.println s!"{toF R.c} {toF R.l0} {toF R.l1} {toF R.l2} {toF R.l3} {toF R.r} {R.ok}"
    n := n + 1
