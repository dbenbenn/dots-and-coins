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
  let X := mkPre P 248; let tb := X.tb
  let w0 := 2^40 * 1000 / 7450   -- 1/sqrt(55.75)
  for (e, t, a, b) in [(8, 10.8, 56, 57), (9, 10.6, 56, 57), (9, 10.55,58,59), (9,10.55,66,68), (10,10.45,67,68), (10,10.4,67,68), (10,10.35,67,68)] do
    let S := mkS tb O 11 (55*2048) ((b+4-55)*2048) (loss O.dd w0 11)
    let lr := 2 * loss O.dd w0 e + loss (P.dd.foldl max 0) w0 e
    let T : Int := (Float.toUInt64 (t * 1073741824)).toNat
    let sj := fun j => valO tb O e j
    tm s!"S table" (fun _ => S.mx) (fun x => toString (fl x))
    let bad := fun (_ : Unit) => ((List.range ((b-a)*2^e)).filter fun i => !(scanJ P X S sj e 5 [⟨0, 2*2^40, 2748779069, T - lr⟩] 0 (a*2^e + i))).length
    tm s!"e {e} T {t} [{a},{b}] loss r {fl lr} loss S {fl (loss O.dd w0 11)}: bad" bad toString
#eval main
