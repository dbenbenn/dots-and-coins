import QT
import SxPStr
import DataD
set_option maxRecDepth 1000000
set_option autoImplicit false
open SigmaFifteen SigmaFifteen.Num
deriving instance Inhabited for SigmaFifteen.Num.BinC
deriving instance Inhabited for SigmaFifteen.Pr.Fs
/-! The strings of whole bins (`SxPStr`): time, and test of the claims against digits by brute force: `N` and `D` each by itself, at three distances. -/
def bb (b : BinC) : Sx.Bb := ⟨(b.l, b.j), b.P.map fun p => ⟨p.b, p.bM, p.w⟩, b.ew, b.et⟩
/-- digits of `M` (`m`) or `N` of the bin at the distance `r`, `G ^ 2` points in every piece -/
def bru (cd : Sx.Cd) (b : Sx.Bb) (m : Bool) (n G : Nat) (r : Float) : Array Float := Id.run do
  let mut D := Array.replicate n 1.0
  for p in b.P do
    let some B := Sx.Bx.of (if m then p.bM else p.b) | return #[]
    let w := p.w.toFloat / 65536 / (G * G).toFloat
    for i in [0:G] do for j in [0:G] do
      let u := (2 * i + 1).toFloat / G.toFloat - 1; let v := (2 * j + 1).toFloat / G.toFloat - 1
      D := digs cd n (min 1 (ev B.X u v)) (ev B.Y u v) r w D
  return D
def fl (z : Int) : Float := Float.ofInt z
def sumF (a : Array Float) : Float := a.foldl (· + ·) 0
def go (s : String) (C : Num.Cell) (L : List BinC) (n G : Nat) (old : List (Nat × Nat)) : IO Unit := do
  let tb := Sx.Tb.of tabV
  let L' := L.map fun b => (bb b, true)
  if tb.c.size + (Sx.strC tabV tb 512 C L').elim 0 (·.size) = 1 then IO.println "?"
  let some cd := Sx.Cd.of C | return
  let K : Sx.Ctx := ⟨tabV, tb, C, cd, n, Sx.TU / n⟩
  let f0 ← IO.monoNanosNow
  let mut z := 0
  for i in [0:20] do z := z + (Sx.fin n K.T (i % 2 = 0) i i (Array.replicate (12 * n + 2) i)).1.m0.size
  let f1 ← IO.monoNanosNow
  IO.println s!"  finishing step {(f1-f0)/20000} us ({z})"
  let t0 ← IO.monoNanosNow
  let F := Sx.strC tabV tb n C L'
  if let some F := F then if F.size = 99 then IO.println "?"
  let t1 ← IO.monoNanosNow
  let F' := Sx.strC tabV tb n C (L.map fun b => (bb b, false))
  if let some F := F' then if F.size = 99 then IO.println "?"
  let t2 ← IO.monoNanosNow
  let some F := F | IO.println s!"{s} n {n}: refused"
  IO.println s!"{s} n {n}: {L.length} bins, {(L.map (·.P.length)).sum} pieces; {(t1-t0)/1000} us for N and D, {(t2-t1)/1000} us for N alone"
  let r0 := C.rl.toFloat / 268435456; let r1 := C.rp.toFloat / 268435456
  for i in [0:L.length] do
    let b := bb (L[i]!)
    for m in [false, true] do
      let f := F[2 * i + (if m then 1 else 0)]!
      let s := sumF (f.dl.map fl); let rs := sumF (f.rs.map fl); let tot := sumF (f.m0.map fl)
      let mut ol := ""
      if n = 512 then if let some (LN, LD) := old[i]? then
        let S := S4.load (mkFmtS n 64) (if m then LD else LN)
        let v (x : Nat) : Float := (Array.range n).foldl (fun a i => a + (lnS (mkFmtS n 64) x i).toFloat) 0
        ol := s!" (stored: dl {v S.dl} rs {v S.rs} digits {v S.m0})"
      let mut line := s!"   bin {b.k} {if m then "D" else "N"}: dl {s} rs {rs} digits {tot}{ol}"
      if G > 0 then
        for c in [1.0, 0.5] do
          let mut x := -9.0
          for pp in [0.0, 0.3, 1.0] do
            let r := r0 + pp * (r1 - r0)
            let d := bru cd b false n G r
            let d : Array Float := if m then let e := bru cd b true n G r; (Array.range n).map fun i => e[i]! - d[i]! else d
            let d := (Array.range n).map fun i => (4096.0 : Float) * (d[i]! : Float) - ((1.0 - pp) * fl (f.m0[i]!) + pp * fl (f.m1[i]!))
            x := max x (feas d (f.dl.map fun z => c * fl z) (f.rs.map fun z => c * fl z))
          line := line ++ s!" | x{c}: gap {x}"
      IO.println line
def main (a : List String) : IO Unit := do
  let G := (a.getD 0 "16").toNat!; let n := (a.getD 1 "512").toNat!
  go "Fa" Fa.C hsF n G []
  go "Nc" Nc.C hsN n G [(Nc.N0_0, DNc.D0_0), (Nc.N0_1, DNc.D0_1), (Nc.N0_2, DNc.D0_2)]
