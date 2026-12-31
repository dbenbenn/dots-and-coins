import Solutions.Sigma15.Ex.QRule
import Solutions.Sigma15.SxPRun
import NAME
open SigmaFifteen SigmaFifteen.Num SigmaFifteen.Sx SigmaFifteen.Pr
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
def KtA : Array (Array Int) := #[#[149772, 81521, 81521, -172], #[149054, 83193, 83193, -1733], #[129379, 76848, 76848, -23820], #[0,0,0,-147858], #[0,0,0,-104858], #[0,0,0,-104858], #[0,0,0,-69905], #[0,0,0,-69905], #[0,0,0,-53356], #[0,0,0,-49932], #[0,0,0,-37449], #[0,0,0,-37449]]
def KnA (l : Nat) (a b : Fin 2) : Int := (KtA[l]!)[2 * a.1 + b.1]!
def modF (v : Nat) (F : Array Fs) : Array Fs := F.map fun f =>
  let z := fun (a : Array Int) => a.map fun _ => (0 : Int)
  let h := fun (a : Array Int) => a.map fun x => (x + 1) / 2
  match v with
  | 1 => {f with dl := z f.dl}
  | 2 => {f with rs := z f.rs}
  | 3 => {f with dl := z f.dl, rs := z f.rs}
  | 4 => {f with dl := h f.dl}
  | _ => f
def cX (F? : Option (Array Fs)) (Z : Setup) (E : Env) : Option (XCell × Int × Int) :=
  let n := 2 ^ Z.P.k
  match F? with
  | none => none
  | some F => match cellF n E.K Z.U (keysB E.B) F E.R with
    | none => none
    | some S => some (Z.x S, capS E.n1 E.n2 E.ns Z.ku E.V1 E.Kn n E.K Z.U F (keysB E.B) false, capS E.n1 E.n2 E.ns Z.ku E.V1 E.Kn n E.K Z.U F (keysB E.B) true)
def cY (F? : Option (Array Fs)) (Z : Setup) (E : Env) : Option YCell :=
  let n := 2 ^ Z.P.k
  match F? with
  | none => none
  | some F => match cellF n E.K Z.U (keysB E.B') F E.R' with
    | none => none
    | some S => some (Z.y S)
def ms (a b : Nat) : Nat := (b - a) / 1000
/-- job: id fileX fileY form k K U ku rcX rhoX rcY rhoY -/
def job (s : String) (h : IO.FS.Handle) : IO Unit := do
  let w := (s.splitOn " ").toArray
  let vr := if w.size > 12 then w[12]!.toNat! else 0
  let bx ← rdB w[1]!; let byy ← rdB w[2]!
  let form := w[3]! == "1"; let n (i : Nat) := w[i]!.toNat!
  let k := n 4; let K := n 5; let U := n 6; let ku := n 7
  let mk (b : BF) : List (Bb × Bool) := b.B.toList.map fun x => (x, form && decide (x.k.1 < 3 * b.ns))
  let B := mk bx; let B' := mk byy
  let V0 (i : Nat × Nat) := bx.V[2 * (i.1 * bx.nu + i.2)]!
  let V1 (i : Nat × Nat) := bx.V[2 * (i.1 * bx.nu + i.2) + 1]!
  let (Z, R) := mkSetup k U ku (12 * bx.ns) bx.nu bx.ns V0 V1 KnA (keysB B) form
  let E : Env := ⟨tabV, 12 * bx.ns, bx.nu, bx.ns, V1, KnA, K, B, B', R, R, {}, {}⟩
  let tb := Tb.of tabV
  let t0 ← IO.monoNanosNow
  let stat (F : Option (Array Fs)) : String := match F with
    | some F => let m (g : Fs → Array Int) := (F.foldl (fun s f => s + (g f).foldl (· + ·) 0) (0 : Int)).toNat.toFloat / (F.size * K * 2 ^ k).toFloat / 4096.0
      s!"dl {m Fs.dl} rs {m Fs.rs}"
    | none => "refused"
  let sb := n 13; let dm := n 14; let tol := (n 15).toFloat / 1000
  let FX := (if sb = 0 then fineS E.tab tb (K * 2 ^ k) B ⟨mkCell (n 8) (n 9), none⟩ else SigmaFifteen.NAME.fineM tol dm E.tab tb (K * 2 ^ k) B (n 8 - n 9) (n 8 + n 9) sb).map (modF vr)
  if FX.isNone then h.putStrLn s!"{w[0]!} refused X strings"; return
  let t1 ← IO.monoNanosNow
  let FY := (if sb = 0 then fineS E.tab tb (K * 2 ^ k) B' ⟨mkCell (n 10) (n 11), none⟩ else SigmaFifteen.NAME.fineM tol dm E.tab tb (K * 2 ^ k) B' (n 10 - n 11) (n 10 + n 11) (if w.size > 16 then n 16 else sb)).map (modF vr)
  if FY.isNone then h.putStrLn s!"{w[0]!} refused Y strings"; return
  let t2 ← IO.monoNanosNow
  match cX FX Z E, cY FY Z E with
  | some (X, c0, c1), some Y =>
    let t3 ← IO.monoNanosNow
    let T := Z.t X Y; let ro := Pr.rangeOK Z.P X Y
    let q := (T.1.size + T.2.1.size + T.2.2.1.size + T.2.2.2.size)
    if q == 0 then IO.println "?"
    let t4 ← IO.monoNanosNow
    h.putStrLn s!"{w[0]!} ok {ro} {ms t0 t1} {ms t1 t2} {ms t2 t3} {ms t3 t4} {R.length} {c0} {c1} {stat FX} {stat FY}"
    for a in [T.1, T.2.1, T.2.2.1, T.2.2.2] do h.putStrLn (" ".intercalate (a.toList.map toString))
  | _, _ => h.putStrLn s!"{w[0]!} refused bound"
def mainE : IO Unit := do
  let f := (← IO.getEnv "JOBS").get!
  let h ← IO.FS.Handle.mk (f ++ ".out") .write
  for s in (← IO.FS.lines f) do job s h; h.flush
#eval mainE
