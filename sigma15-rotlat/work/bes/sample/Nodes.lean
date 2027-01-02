import DatN
import DatM
open SigmaFifteen.Bes
def T (x : Float) : Int := (x * 65536).toInt64.toInt
def OS := mkOn (rnd0 8 DN.cS DN.lS) (rnd 8 DN.lS)
def tm (s : String) (n : Nat) (f : Unit → Bool) : IO Unit := do
  let t ← IO.monoMsNow; let b := f (); if b then IO.print s!"{s}: ok" else IO.print s!"{s}: FAILS"
  IO.println s!"  {((← IO.monoMsNow) - t).toFloat / n.toFloat} ms per distance"
#eval prOK DN.NM DN.Ns DN.p DN.A && prOK DM.NM DM.Ns DM.p DM.A
#eval tm "J 20 nodes separate" 256 fun _ => blkP DN.P OS 248 (T 6.52) (List.replicate 20 (T 10.9)) 7 (150*128) 256
#eval tm "E 23 nodes" 256 fun _ => blkP DM.P OS 0 0 (List.replicate 23 (T 6.5464)) 7 (100*128) 256
def cl : List (Nat × Nat × Nat × Int) := (List.range 19).map fun i => (i, 536870912 + i * 134217, 536870912 + (i + 1) * 134217, T 10.9)
#eval tm "J joint 19 cells r 67" 256 fun _ => blkJ DN.P OS cl 8 8 9 (67*256) 256
#eval tm "J joint 19 cells r 60" 256 fun _ => blkJ DN.P OS cl 8 8 9 (60*256) 256
