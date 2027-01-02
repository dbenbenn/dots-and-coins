import DatK
import Solutions.Sigma15R.BesN
open SigmaFifteen.Bes
/-- a frequency of the shell N = 3 a^2 + b^2 -/
def fr (N : Nat) : Int × Int := Id.run do
  for a in List.range 60 do
    if 3 * a * a ≤ N then
      let b := Nat.sqrt (N - 3 * a * a)
      if b * b + 3 * a * a = N then return (a, b)
  return (0, 0)
/-- five waves for every shell and mode, with remainders below 2^-24, and some of frequency 0 -/
def waves : List WD := Id.run do
  let M := DK.NM + 1; let mut l := [⟨0, 0, 3, 12345, 6⟩]
  for s in List.range DK.Ns.length do
    let f := fr (DK.Ns.getD s 0)
    for m in List.range M do
      let c := 64 * DK.A0[s * M + m]! + ((s * 7 + m) % 64 : Nat)
      l := ⟨f.1, f.2, m, c - 1000, 5⟩ :: ⟨-f.1, f.2, m, 300, 5⟩ :: ⟨f.1, -f.2, m, 300, 0⟩ :: ⟨-f.1, -f.2, m, 200, 1⟩ :: ⟨f.1, f.2, m, 200, 2⟩ :: l
  return l
def tm (s : String) (f : Unit → Bool) : IO Unit := do
  let t ← IO.monoMsNow; let b := f (); IO.println s!"{s}: {b}  {(← IO.monoMsNow) - t} ms"
#eval waves.length
#eval tm "true wanted (p raised by 2^-24 * 1300)" fun _ => wdOK DK.NM DK.Ns (64 * DK.p[0]!) waves (DK.p[0]! + 1300) DK.A0
#eval tm "false wanted (p not raised)" fun _ => wdOK DK.NM DK.Ns (64 * DK.p[0]!) waves DK.p[0]! DK.A0
#eval tm "false wanted (frequency 0, mode 0)" fun _ => wdOK DK.NM DK.Ns (64 * DK.p[0]!) (⟨0, 0, 0, 1, 0⟩ :: waves) (DK.p[0]! + 1300) DK.A0
#eval tm "false wanted (one coefficient changed)" fun _ => wdOK DK.NM DK.Ns (64 * DK.p[0]!) (⟨1, 1, 5, 100000000, 0⟩ :: waves) (DK.p[0]! + 1300) DK.A0
#print axioms two_cell
#print axioms one_cell
