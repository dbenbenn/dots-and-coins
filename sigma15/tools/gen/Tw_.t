import Solutions.Sigma15.Ex.QRule
import Solutions.Sigma15.SxPRun
import Solutions.Sigma15.SxPMrg
open SigmaFifteen SigmaFifteen.Num SigmaFifteen.Sx SigmaFifteen.Pr
instance : Inhabited Di := ⟨⟨⟨0,0,0,0⟩,0,0,0,0,0,0⟩⟩
structure BF where
  nu : Nat
  ns : Nat
  V : Array Nat
  B : Array Bb
def nums (s : String) : Array Nat := ((s.splitOn " ").filterMap String.toNat?).toArray
def rdB (f : String) : IO BF := do
  let L ← IO.FS.lines f
  let h := nums L[0]!
  let V := nums L[1]!
  let bx (a : Array Nat) (o : Nat) : Box := ⟨a[o]!, a[o+1]!, a[o+2]!, a[o+3]!, a[o+4]!, a[o+5]!, a[o+6]!, a[o+7]!, a[o+8]!, a[o+9]!⟩
  let B := (L.extract 2 L.size).map fun s =>
    let a := nums s
    (⟨(a[0]!, a[1]!), (List.range ((a.size - 4) / 21)).map fun i => ⟨bx a (4 + 21*i), bx a (14 + 21*i), a[24 + 21*i]!⟩, a[2]!, a[3]!⟩ : Bb)
  return ⟨h[0]!, h[1]!, V, B⟩
def fl' (a : Int) : Float := Float.ofInt a / 268435456
def sh6 (p : P6) : String := s!"[{fl' p.a.v} {fl' p.b.v} {fl' p.c.v} {fl' p.d.v} {fl' p.e.v} {fl' p.f.v}]"
partial def walk (K : Ctx) (tol : Float) (fuel w : Nat) (B : Bx) (P : Array Rc) (dep : Nat) : IO Unit := do
  let bd := Bd.of B K.C; let R := recsQ K bd P
  let h := if fuel = 0 ∨ w % 2 = 1 then none else hint tol K (65536 * 262144) w B bd R
  let R2 := recs2 K bd R
  let sm := (List.range R.size).filterMap fun i => if (R.getD i Rc.bad).kind == 0 then none else let r := R2.getD i Rc.bad; some s!"{(K.cd.ds.getD i default).idx % 128},{(K.cd.ds.getD i default).idx / 128}:k{(R.getD i Rc.bad).kind}>{r.kind} cost {costR K.T.toFloat r} arc {(r.eh.toFloat - r.sl.toFloat)/K.T.toFloat}"
  if (← IO.getEnv "ALL").isSome || dep = 0 || h.isNone && !sm.isEmpty then IO.println s!"{String.ofList (List.replicate dep ' ')}w {w} hint {h} X {sh6 B.X} Y {sh6 B.Y} eY {B.b.eY} {sm} wr {wraps (nbK K.cd) R}"
  match h with
  | none => pure ()
  | some d => match half d false B, half d true B with
    | some B0, some B1 => walk K tol (fuel - 1) (w / 2) B0 R (dep + 1); walk K tol (fuel - 1) (w / 2) B1 R (dep + 1)
    | _, _ => pure ()
def main1 : IO Unit := do
  for s in (← IO.FS.lines (← IO.getEnv "JOBS").get!) do
    let w := (s.splitOn " ").toArray; let bx ← rdB w[0]!; let n (i : Nat) := w[i]!.toNat!
    let tb := Tb.of tabV
    for b in bx.B do
      if b.k == (n 7, n 8) then
        match Cd.of (mkCell (n 2) (n 3)) with
        | none => pure ()
        | some cd =>
          IO.println s!"bin {b.k} pieces {b.P.length} disks {cd.ds.size}"
          let K : Ctx := ⟨tabV, tb, mkCell (n 2) (n 3), cd, n 1, Sx.TU / n 1⟩
          for P in b.P do
            match Bx.of P.b with
            | some B => walk K ((n 4).toFloat / 1000) (n 6) (P.w * 262144) B #[] 0
            | none => pure ()
#eval main1
