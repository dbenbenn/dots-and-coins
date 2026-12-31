import Solutions.Sigma15.Ex.QRule
import Solutions.Sigma15.SxF3
open SigmaFifteen SigmaFifteen.Num SigmaFifteen.Sx SigmaFifteen.Pr
def nums (s : String) : Array Nat := ((s.splitOn " ").filterMap String.toNat?).toArray
def rdB (f : String) : IO (Array Bb) := do
  let L ← IO.FS.lines f
  let bx (a : Array Nat) (o : Nat) : Box := ⟨a[o]!, a[o+1]!, a[o+2]!, a[o+3]!, a[o+4]!, a[o+5]!, a[o+6]!, a[o+7]!, a[o+8]!, a[o+9]!⟩
  return (L.extract 2 L.size).map fun s =>
    let a := nums s
    (⟨(a[0]!, a[1]!), (List.range ((a.size - 4) / 21)).map fun i => ⟨bx a (4 + 21*i), bx a (14 + 21*i), a[24 + 21*i]!⟩, a[2]!, a[3]!⟩ : Bb)
-- parts of the allowance of the linear ends: second order g, errA, 7 eY, and 2 |l - r e| eY instead
def dk (f : String) (n rc rho : Nat) : IO Unit := do
  let B ← rdB f
  let C := mkCell rc rho; let tb := Tb.of tabV
  match Cd.of C with
  | none => IO.println "no cell"
  | some cd =>
    let mut a0 := 0.0; let mut a1 := 0.0; let mut a2 := 0.0; let mut a3 := 0.0; let mut a4 := 0.0; let mut a5 := 0.0; let mut tot := 0.0; let mut cr := 0.0; let mut cw := 0.0
    let T := (Sx.TU / n).toFloat
    for b in B do
      for P in b.P do
        match Bx.of P.b with
        | none => pure ()
        | some X =>
          let R := recs tabV tb cd (Bd.of X C) (Sx.TU / 64)
          let w := P.w.toFloat / 65536 / B.size.toFloat
          for kk in [0:cd.ds.size] do
            match cd.ds[kk]? with
            | none => pure ()
            | some dd =>
            let r := R[kk]!; let D := dd.D
            if r.kind == 1 then
              for e in [r.s, r.e] do
                match tb.c[e.a % 3072]?, tb.s[e.a % 3072]? with
                | some c, some s =>
                  let UU := uP X D c s; let VV := vP X D c s
                  let p := gP cd.C ((tB X D).add (r2P cd.C)) UU VV e.t
                  let th := thT e.t; let g := absG p; let ea := Sx.errA P.b C th
                  let sl := VV.a.abs.toFloat / 2^40
                  let rf := rc.toFloat / 2^28
                  let q := w * 4096 / (2 * rf * sl) / T
                  let cc := c.x.toFloat / 2^28; let ss := s.x.toFloat / 2^28
                  let lx := D.X.x.toFloat / 2^28; let ly := D.J.x.toFloat / 2^28
                  let ds := Float.sqrt ((lx + rf*cc)^2 + (ly + rf*ss)^2)
                  a0 := a0 + q * g.toFloat; a1 := a1 + q * ea.toFloat; a2 := a2 + q * 7 * P.b.eY.toFloat; a3 := a3 + q * 2 * ds * P.b.eY.toFloat
                  a4 := a4 + q * 7 * (if P.b.a1 + P.b.a2 == 0 then P.b.eY.toFloat else 0); a5 := a5 + q * 2 * ds * (if P.b.a1 + P.b.a2 == 0 then P.b.eY.toFloat else 0)
                  tot := tot + w * e.k.toFloat / T
                | _, _ => pure ()
            else if r.kind == 3 then cr := cr + w * ((r.sh - r.sl) + (r.eh - r.el)).toFloat / T; cw := cw + w
    IO.println s!"{f.drop 27} r {rc.toFloat / 2^28} h {rho.toFloat / 2^28} n {n}: total {tot}; second order {a0}, errA {a1}, eY {a2} (blobs {a4}); tight eY {a3} (blobs {a5}); crude only widths {cr} weight {cw}"
def job (s : String) : IO Unit := do
  let w := (s.splitOn " ").toArray
  dk w[0]! w[1]!.toNat! w[2]!.toNat! w[3]!.toNat!
def mm : IO Unit := do
  let f := (← IO.getEnv "JOBS").get!
  for s in (← IO.FS.lines f) do job s
#eval mm
