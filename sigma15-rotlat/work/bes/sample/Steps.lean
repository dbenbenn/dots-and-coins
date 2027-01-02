import DatE
import DatJ
import DatK
open SigmaFifteen.Bes
def T (x : Float) : Int := (x * 65536).toInt64.toInt
def OS := mkOn (rnd0 8 DE.cS DE.lS) (rnd 8 DE.lS)
def OB := mkOn (rnd0 8 DE.cB DE.lB) (rnd 8 DE.lB)
def O3 := let l := List.zipWith (fun s t => (s.1, s.2 + t.2)) DE.lS DE.lB; mkOn (rnd0 8 (DE.cS + DE.cB) l) (rnd 8 l)
def O2 := let l := List.zipWith (fun s t => (s.1, 2 * s.2 + t.2)) DE.lS DE.lB; mkOn (rnd0 9 (2 * DE.cS + DE.cB) l) (rnd 9 l)
def try1 (f : Nat → Nat → Nat → Bool) (R w : Nat) : IO String := do
  for e in [3, 4,5,6,7,8,9,10,11,12] do
    let t ← IO.monoMsNow
    if f e (R * 2 ^ e) (w * 2 ^ e) then return s!"r {R}: 2^-{e} {((← IO.monoMsNow) - t).toFloat / (w * 2 ^ e).toFloat} ms;  "
  return s!"r {R}: NONE;  "
def rows (n : String) (f : Nat → Nat → Nat → Nat → Bool) (l : List (Nat × Nat)) : IO Unit := do
  let mut s := n ++ "  "
  for (R, w) in l do s := s ++ (← try1 (f R) R w)
  IO.println s
def L1 := [(56,14),(70,10),(100,4),(150,4),(300,8),(600,8)]
#eval rows "t1" (fun _ => blkO OS (T 6.91)) L1
#eval rows "t2" (fun _ => blkO O2 (T 7.22)) L1
#eval rows "t3" (fun _ => blkO O3 (T 7.53)) L1
#eval rows "B" (fun _ => blkO OB (T 0.77)) L1
#eval ([1000, 1200, 1500, 2000].map fun R => (tailO OS (T 6.91) 0 R, tailO O2 (T 7.22) 0 R, tailO O3 (T 7.53) 0 R, tailO OB (T 0.77) 0 R))
#eval rows "E" (fun _ => blkP DE.P OS 0 0 [T 6.5464, T 6.6432]) [(56,2),(58,2),(64,2),(80,2),(100,2),(150,4),(300,4),(600,4),(1200,4)]
#eval [2000,2050,2100,2150,2200,2300].map fun R => tailP DE.P OS 1 [T 6.5464, T 6.6432] 0 R
def sb (R : Nat) : Int := T (if R < 100 then 6.70 else if R < 150 then 6.63 else if R < 200 then 6.52 else if R < 300 then 6.36 else if R < 500 then 6.25 else if R < 1000 then 6.10 else 5.95)
#eval rows "J 2.0 separate" (fun R => blkP DJ.P OS 248 (sb R) [T 10.9, T 12.66]) [(86,1),(90,1),(95,1),(100,1),(120,1),(150,1),(200,1),(300,2),(500,2),(1000,2),(2000,2),(4000,2)]
#eval [5700,5800,5900,6000,6200].map fun R => tailP DJ.P OS 2 [T 10.9, T 12.66] 0 R
#eval rows "J .42 separate" (fun R => blkP DK.P OS 248 (sb R) [T 12.118, T 12.2]) [(56,1),(60,1),(62,1),(65,1),(67,1),(70,1),(90,1),(120,1),(200,1),(500,2),(1000,2)]
#eval [2000,2100,2200,2300].map fun R => tailP DK.P OS 2 [T 12.118, T 12.2] 0 R
def cJ (t : Float) : List (Nat × Nat × Nat × Int) := [(0, 536870912, 539555267, T t)]
#eval rows "J 2.0 joint" (fun R e j n => blkJ DJ.P OS (cJ 10.9) e 8 9 j n) [(56,1),(62,1),(66,1),(67,1),(68,1),(75,1),(85,1)]
