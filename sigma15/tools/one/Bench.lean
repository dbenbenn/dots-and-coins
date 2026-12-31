import Solutions.Sigma15.OneCell
open SigmaFifteen.One
/-- `bench lev s levS levM r1,r2,.. a:tauN:tauL:tauM ...` (`r` in 10^-6; tolerances in units of 10^12, divided by the integer part of `r`): cells of half width `a·2^-25`; `r = 0`: the cell from 0 -/
def main (args : List String) : IO Unit := do
  let v := (args.take 4).map String.toNat!
  let t0 ← IO.monoMsNow
  let E := mkEnv v[0]! v[1]! v[2]! v[3]!
  IO.println s!"W0 {E.W0} cc {E.cc} setup {(← IO.monoMsNow) - t0} ms"
  if args[4]! = "cells" then   -- `a:tN:tL:tM:rc,rc,..` one cell after the other, with times
    for set in args.drop 5 do
      let p := set.splitOn ":"
      let q := (p.take 4).map String.toNat!
      for rc in (p[4]!.splitOn ",").map String.toNat! do
        let k := max 1 (rc / 2 ^ 25)
        let s ← IO.monoMsNow
        match E.cell ⟨q[1]! * 10 ^ 12 / k, q[2]! * 10 ^ 12 / k, q[3]! * 10 ^ 12 / k⟩ rc q[0]! with
        | none => IO.println s!"cell {rc} nan 0 0"
        | some (A, B) =>
          let g (x : Int) : Float := Float.ofInt x / 2.0 ^ 57.0 * 1.0e4 * Float.sqrt 3.0
          IO.println s!"cell {rc} {g A} {g B} {(← IO.monoMsNow) - s}"
    return
  let rs := (args[4]!.splitOn ",").map String.toNat!
  let f (x : Int) : Float := Float.ofInt x / 2.0 ^ 57.0 * 1.0e4 * Float.sqrt 3.0
  let ts := (args.drop 5).map fun set => Task.spawn fun _ => Id.run do
    let p := (set.splitOn ":").map String.toNat!
    let a := p[0]!
    let mut out := s!"{set}: "
    for r in rs do
      let rr := r * 2 ^ 25 / 1000000
      let rc := rr / (2 * a) * (2 * a) + a
      let k := max 1 (rr / 2 ^ 25)
      match E.cell ⟨p[1]! * 10 ^ 12 / k, p[2]! * 10 ^ 12 / k, p[3]! * 10 ^ 12 / k⟩ rc a with
      | none => out := out ++ s!" r={r} none"
      | some (A, B) =>
        let e := (Float.ofNat rr - Float.ofNat rc) / Float.ofNat a
        out := out ++ s!" | r={r} S {f A + f B * e} ±{Float.abs (f B)}"
    return out
  for t in ts do
    IO.println t.get
