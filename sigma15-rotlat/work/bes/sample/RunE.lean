import DatE
open SigmaFifteen.Bes
def OS := mkOn (rnd0 8 DE.cS DE.lS) (rnd 8 DE.lS)
def OB := mkOn (rnd0 8 DE.cB DE.lB) (rnd 8 DE.lB)
def T (x : Float) : Int := (x * 65536).toInt64.toInt
def tm (s : String) (f : Unit → Bool) : IO Unit := do
  let t ← IO.monoMsNow; let b := f (); if b then IO.print s!"{s}: ok" else IO.print s!"{s}: FAILS"
  IO.println s!"  {(← IO.monoMsNow) - t} ms"
#eval prOK DE.NM DE.Ns DE.p DE.A && shsOK (DE.lS.map fun t => mkSh t.1)
#eval DE.lS.length
#eval tm "t1 6.91 [59,60] 2^-8" fun _ => blkO OS (T 6.91) 8 (59*256) 256
#eval tm "t1 6.80 [59,60] 2^-9" fun _ => blkO OS (T 6.80) 9 (59*512) 512
#eval tm "B .77 [64,65] 2^-9" fun _ => blkO OB (T 0.77) 9 (64*512) 512
#eval tm "B .77 [64,65] 2^-10" fun _ => blkO OB (T 0.77) 10 (64*1024) 1024
#eval tm "t1 [400,410] 2^-6" fun _ => blkO OS (T 6.91) 6 (400*64) 640
#eval tm "tail t1 500" fun _ => tailO OS (T 6.91) 0 1000
def ts : List Int := [T 6.5464, T 6.6432]
#eval tm "E [59,60] 2^-8" fun _ => blkP DE.P OS 0 0 ts 8 (59*256) 256
#eval tm "E [59,60] 2^-9" fun _ => blkP DE.P OS 0 0 ts 9 (59*512) 512
#eval tm "E [100,101] 2^-7" fun _ => blkP DE.P OS 0 0 ts 7 (100*128) 128
#eval tm "E [200,204] 2^-6" fun _ => blkP DE.P OS 0 0 ts 6 (200*64) 256
#eval tm "E tail 2000" fun _ => tailP DE.P OS 1 ts 0 2000
#eval tm "E tail 1900 (must fail)" fun _ => tailP DE.P OS 1 ts 0 1900
