import Solutions.Sigma15.OneCell
open SigmaFifteen.One
/-- `gen lev s levS levM a b n tauN tauL tauM OUT` (tolerances in units of 10^12): the values at `b + 2 a i`, `i ≤ n` (unit of lengths `2^-25`), as small as the bound allows, one per line -/
def main (args : List String) : IO Unit := do
  let v := (args.take 10).map String.toNat!
  let t0 ← IO.monoMsNow
  let E := mkEnv v[0]! v[1]! v[2]! v[3]!
  let _ ← IO.println s!"W0 {E.W0} cc {E.cc} setup {(← IO.monoMsNow) - t0} ms"
  let a := v[4]!; let b := v[5]!; let n := v[6]!
  let ts := (Array.range n).map fun i => Task.spawn fun _ =>
    let rc := b + 2 * a * i + a
    let k := max 1 (rc / 33554432)
    E.cell ⟨v[7]! * 10 ^ 12 / k, v[8]! * 10 ^ 12 / k, v[9]! * 10 ^ 12 / k⟩ rc a
  let up (x : Int) : Int := -((-x) / sU)
  let mut s : Array Int := Array.replicate (n + 1) (-1000000000)
  for i in [0:n] do
    match ts[i]!.get with
    | none => IO.println s!"no value for cell {i}"
    | some (A, B) =>
      s := s.set! i (max s[i]! (up (A - B)))
      s := s.set! (i + 1) (max s[i + 1]! (up (A + B)))
  IO.FS.writeFile args[10]! ("\n".intercalate (s.toList.map toString) ++ "\n")
  IO.println s!"{n} cells, {(← IO.monoMsNow) - t0} ms"
