import SxPCell
import DataF
import DataN
set_option maxRecDepth 1000000
set_option autoImplicit false
open SigmaFifteen SigmaFifteen.Num
def hsF : List BinC := [H8_1_1_4.B0_0,H8_1_1_4.B0_1,H8_1_1_4.B0_2,H8_1_1_4.B3_4,H8_1_1_4.B5_6,H8_1_1_4.B7_7]
def hsN : List BinC := [H8_1_2_2.B0_0,H8_1_2_2.B0_1,H8_1_2_2.B0_2,H8_1_2_2.B3_4,H8_1_2_2.B5_6,H8_1_2_2.B7_7]
def lnF : List Nat := [Fa.N0_0,Fa.N0_1,Fa.N0_2,Fa.N3_4,Fa.N5_6,Fa.N7_7]
def lnN : List Nat := [Nc.N0_0,Nc.N0_1,Nc.N0_2,Nc.N3_4,Nc.N5_6,Nc.N7_7]
/-- digits in units 1/4096 tile times 16: m0 m1 dl rs -/
def fin (n T : Nat) (A : Array Nat) : Array (Float × Float × Float × Float) := Id.run do
  let g (i f : Nat) : Float := (A[12 * (i % n) + f]!).toFloat
  let W := 65536.0; let C := (g n 0)*0 + (A[12*n]!.toFloat - A[12*n+1]!.toFloat)
  let mut r := 0.0; let mut o := Array.replicate n (0.0,0.0,0.0,0.0)
  let q := T.toFloat * W
  for j in [0:n] do
    let i := n - 1 - j
    let f (e : Nat) : Float := (g i e - g i (e+2) + (g (i+n-1) (4+e) - g (i+n-1) (6+e)) - (g i (4+e) - g i (6+e))) / q + (r + C) / W
    o := o.set! i (f 0, f 1, g i 8 / q, g i 9 / q)
    r := r + g i 10 - g i 11
  return o
def cmpS (n : Nat) (o : Array (Float × Float × Float × Float)) (L : Nat) : IO Unit := do
  let S := S4.load (mkFmtS n 64) L
  let mut d := 0.0; let mut e1 := 0.0; let mut e2 := 0.0; let mut r1 := 0.0; let mut r2 := 0.0; let mut mn := 0.0; let mut mx := 0.0
  let mut cum := 0.0; let mut cx := 0.0
  for i in [0:n] do
    let v (x : Nat) : Float := (lnS (mkFmtS n 64) x i).toFloat / 4096
    let (a,b,l,r) := o[i]!; let l' := o[(i+n-1)%n]!.2.2.1; let vp := (lnS (mkFmtS n 64) S.dl ((i+n-1)%n)).toFloat / 4096
    d := max d (max (v S.m0 - a).abs (v S.m1 - b).abs - l - l' - r - v S.dl - vp - v S.rs); cum := cum + v S.m0 - a; cx := max cx cum.abs
    e1 := e1 + l; r1 := r1 + r; e2 := e2 + v S.dl; r2 := r2 + v S.rs; mn := min mn (min a b); mx := max mx (max a b)
  IO.println s!"    excess {d} cum {cx} dl {e1} (old {e2}) rs {r1} (old {r2}) range {mn} {mx}"
def go (s : String) (C : Num.Cell) (AN : Nat) (L : List BinC) (LN : List Nat) (n : Nat) : IO Unit := do
  let T := Sx.TU / n
  let some cd := Sx.Cd.of C | IO.println "cell refused"
  let tb := Sx.Tb.of tabV
  let bs := (L.map fun b => (b.P.filterMap fun p => (Sx.Bx.of p.b).map fun B => (Sx.Bd.of B C, p.w)).toArray).toArray
  IO.println s!"boxes {bs.map (·.size)} of {L.map (·.P.length)}"
  let mut st : Array Nat := #[0,0,0,0,0,0,0,0,0,0]
  for b in bs do for (bd,_) in b do for r in Sx.recs tabV tb cd bd (Sx.TU/64) do st := st.modify r.kind (·+1)
  IO.println s!"{s} n {n} disks {cd.ds.size} kinds {st}"
  let na := st[1]!+st[2]!+st[3]!
  let t0 ← IO.monoNanosNow
  let mut z := 0
  for _ in [0:4] do for b in bs do for (bd,_) in b do z := z + (Sx.recs tabV tb cd bd (Sx.TU/64)).size
  let t1 ← IO.monoNanosNow
  let mut out : Array (Array Nat × Bool) := #[]
  for b in bs do
    let mut A := Array.replicate (12*n+2) 0; let mut ok := true
    for (bd,w) in b do
      let (A',o) := Sx.reg tabV tb cd bd n T w true (Sx.TU/64) A
      A := A'; ok := ok && o
    out := out.push (A,ok)
  let t2 ← IO.monoNanosNow
  IO.println s!"  records {(t1-t0)/(4*na)} ns per arc; all {(t2-t1)/na} ns per arc ({z})"
  for (A,ok) in out, L in LN do
    IO.println s!"   ok {ok} C {A[12*n]!} {A[12*n+1]!}"
    if n = 512 then cmpS n (fin n T A) L
    else let o := fin n T A; IO.println s!"    dl {o.foldl (fun x y => x + y.2.2.1) 0} rs {o.foldl (fun x y => x + y.2.2.2) 0} min {o.foldl (fun x y => min x y.1) 0} max {o.foldl (fun x y => max x y.1) 0}"
def main : IO Unit := do
  go "Fa" Fa.C Fa.AN hsF lnF 512; go "Nc" Nc.C Nc.AN hsN lnN 512
  go "Fa" Fa.C Fa.AN hsF lnF 16384; go "Nc" Nc.C Nc.AN hsN lnN 16384
