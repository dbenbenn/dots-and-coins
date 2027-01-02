import DatJ
open SigmaFifteen.Bes
def OS := mkOn (rnd0 8 DJ.cS DJ.lS) (rnd 8 DJ.lS)
def T (x : Float) : Int := (x * 65536).toInt64.toInt
def tm (s : String) (f : Unit → Bool) : IO Unit := do
  let t ← IO.monoMsNow; let b := f (); if b then IO.print s!"{s}: ok" else IO.print s!"{s}: FAILS"
  IO.println s!"  {(← IO.monoMsNow) - t} ms"
#eval prOK DJ.NM DJ.Ns DJ.p DJ.A
/-- a cell of width .001 and one of .01 -/
def c2 (t : Float) : List (Nat × Nat × Nat × Int) := [(0, 536870912, 539555267, T t)]
#eval tm "J 10.9 [67,67.25] 2^-9 table 2^-9" fun _ => blkJ DJ.P OS (c2 10.9) 9 8 9 (67*512) 128
#eval tm "J 10.9 [67.25,67.5] 2^-10 table 2^-9" fun _ => blkJ DJ.P OS (c2 10.9) 10 8 9 (67*1024+256) 256
#eval tm "J 10.9 [67.25,67.5] 2^-10 table 2^-10" fun _ => blkJ DJ.P OS (c2 10.9) 10 8 10 (67*1024+256) 256
#eval tm "J 10.6 (must fail) [67.25,67.5] 2^-10" fun _ => blkJ DJ.P OS (c2 10.6) 10 8 10 (67*1024+256) 256
def ts : List Int := [T 10.9, T 12.66]
#eval tm "J separate sb 6.70 [90,91] 2^-9" fun _ => blkP DJ.P OS 248 (T 6.70) ts 9 (90*512) 512
#eval tm "J separate sb 6.70 [100,101] 2^-8" fun _ => blkP DJ.P OS 248 (T 6.70) ts 8 (100*256) 256
#eval tm "J separate sb 6.40 [200,202] 2^-7" fun _ => blkP DJ.P OS 248 (T 6.40) ts 7 (200*128) 256
#eval tm "J tail 5800" fun _ => tailP DJ.P OS 2 ts 0 5800
