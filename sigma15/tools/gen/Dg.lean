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
/-- allowances by kind of arc, mean over the bins, in tiles of n: linear ends; crude and tangent: counts and widths -/
def dg (f : String) (n rc rho : Nat) : IO Unit := do
  let B ← rdB f
  let C := mkCell rc rho; let tb := Tb.of tabV
  match Cd.of C with
  | none => IO.println "no cell"
  | some cd =>
    let mut lin := 0.0; let mut cr := 0.0; let mut tn := 0.0; let mut nl := 0; let mut nc := 0; let mut nt := 0; let mut n0 := 0; let mut nb := 0; let mut wr := 0; let mut pcs := 0; let mut gz := 0.0; let mut wm := 0.0; let mut wW := 0.0
    let T := (Sx.TU / n).toFloat
    for b in B do
      for P in b.P do
        pcs := pcs + 1
        match Bx.of P.b with
        | none => pure ()
        | some X =>
          let R := recs tabV tb cd (Bd.of X C) (Sx.TU / 64)
          let w := P.w.toFloat / 65536 / B.size.toFloat
          if wraps (fun k q => match cd.ds[k]? with | some d => nbr d q | none => cd.ds.size) R then wr := wr + 1; wW := wW + w
          for r in R do
            if r.kind == 0 then n0 := n0 + 1
            else if r.kind == 1 then nl := nl + 1; lin := lin + w * (r.s.k + r.e.k).toFloat / T; gz := gz + w * (Num.cdiv (r.s.v * r.s.v) (4 * r.s.P)).toFloat / T; wm := wm + w * (r.s.v + r.e.v).toFloat / T
            else if r.kind == 2 then nt := nt + 1; tn := tn + w * (r.t.df + 0).toFloat / T
            else if r.kind == 3 then nc := nc + 1; cr := cr + w * ((r.sh - r.sl) + (r.eh - r.el)).toFloat / T
            else nb := nb + 1
    IO.println s!"{f.drop 27} r {rc.toFloat / 2^28} rho/2^28 {rho.toFloat / 2^28}: disks {cd.ds.size} pieces {pcs}; none {n0}; linear {nl}: allowance {lin}, moves with distance {wm}; tangent {nt}: {tn}; crude {nc}: {cr}; bad {nb}; wraps {wr} weight {wW}"
