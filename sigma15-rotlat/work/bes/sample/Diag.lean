import DatK
open SigmaFifteen.Bes
def OS := mkOn (rnd0 8 DK.cS DK.lS) (rnd 8 DK.lS)
def ts : List Int := [794165, 799539]
/-- on [a, b], pieces of width w: the pieces that fail with step 2^-e -/
def bad (sb : Int) (e a b w : Nat) : IO Unit := do
  let t ← IO.monoMsNow; let mut l := []
  for i in List.range ((b - a) / w) do
    if !(blkP DK.P OS 248 sb ts e ((a + i * w) * 2 ^ e) (w * 2 ^ e)) then l := (a + i * w) :: l
  IO.println s!"sb {sb} 2^-{e} [{a},{b}]: {l.length} of {(b - a) / w} pieces fail, {l.reverse.take 40}  {(← IO.monoMsNow) - t} ms"
#eval bad 439092 8 60 81 1
#eval bad 439092 9 60 81 1
#eval bad 439092 10 76 79 1
def cl : List (Nat × Nat × Nat × Int) := [(0, 112742892, 115427246, 799539)]
#eval [62,64,70,76,78].map fun r => (r, blkJ DK.P OS cl 8 8 9 (r * 256) 256)
