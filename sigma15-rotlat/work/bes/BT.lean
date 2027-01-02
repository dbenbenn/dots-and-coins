import Solutions.Sigma15R.BesC
open SigmaFifteen.Bes
def dir := "/home/claude/claude/disk42-search/fifteen/rotlat/bes/data/"
def rd (f : String) : IO (Array (Array Int)) := do return ((← IO.FS.lines (dir ++ f)).map fun l => ((l.splitOn " ").map String.toInt!).toArray)
def rdOn (f : String) : IO On := do let a ← rd f; return mkOn (a[0]!)[1]! ((a.toList.drop 1).map fun t => (t[0]!.toNat, t[1]!))
def rdPr (fs : List String) : IO Pr := do
  let as ← fs.mapM rd; let a := as.head!; let NM := (a.back!)[1]!.toNat; let nS := (a.size - 1) / (NM + 1)
  let Ns := (List.range nS).map fun i => (a[1 + i]!)[0]!.toNat
  return mkPr NM Ns (as.map fun a => (a[0]!)[2]!) (as.map fun a => ((List.range nS).toArray.flatMap fun i => (Array.range (NM + 1)).map fun m => (a[1 + m * nS + i]!)[2]!)).toArray
def tm {α} (s : String) (x : Unit → α) (f : α → String) : IO Unit := do let t ← IO.monoMsNow; let r := x (); IO.println s!"{s}: {f r}"; IO.println s!"   {(← IO.monoMsNow) - t} ms"
def fl (x : Int) : Float := Float.ofInt x / 1073741824
def main : IO Unit := do
  let O ← rdOn "one-s.txt"; let P ← rdPr ["pair-2.000000.txt", "pair-2.005000.txt"]
  IO.println s!"dd S {O.dd} er {O.er}; P {P.dd} {P.er} shells {P.sh.length}"
  let tb := tab
  tm "S(56), S(59.164..)" (fun _ => (valO tb O 0 56, valO tb O 10 60584)) (fun x => s!"{fl x.1} {fl x.2}")
  tm "100 values" (fun _ => scanO tb O 10 (2^60) 100 60000) toString
  let X := mkPre P 248
  tm "pre" (fun _ => X.C.length) toString
  tm "vals at 58.7" (fun _ => valsP P X 10 60109) (fun v => match v with | some v => toString (v.map fun l => (l.map fl).foldl max (-99)) | none => "none")
  tm "100 nodes" (fun _ => scanP P X (fun _ => 0) 10 [2^60, 2^60] 100 60000) toString
  tm "S table" (fun _ => (mkS tb O 10 57000 3000 (loss O.dd 149000000000 10)).mx) (fun x => toString (fl x))
def go := main
#eval main
