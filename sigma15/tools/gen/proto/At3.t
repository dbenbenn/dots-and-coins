import Solutions.Sigma15.SxF3
import Solutions.Sigma15.Ex.QRule
import Sc
open SigmaFifteen SigmaFifteen.Num SigmaFifteen.Sx SigmaFifteen.Pr
def nums (s : String) : Array Nat := ((s.splitOn " ").filterMap String.toNat?).toArray
def rdB (f : String) : IO (Nat × Array Bb) := do
  let L ← IO.FS.lines f
  let bx (a : Array Nat) (o : Nat) : Box := ⟨a[o]!, a[o+1]!, a[o+2]!, a[o+3]!, a[o+4]!, a[o+5]!, a[o+6]!, a[o+7]!, a[o+8]!, a[o+9]!⟩
  return ((nums L[0]!)[1]!, (L.extract 2 L.size).map fun s =>
    let a := nums s
    (⟨(a[0]!, a[1]!), (List.range ((a.size - 4) / 21)).map fun i => ⟨bx a (4 + 21*i), bx a (14 + 21*i), a[24 + 21*i]!⟩, a[2]!, a[3]!⟩ : Bb))
def sumF (n f : Nat) (A : Array Nat) : Float := ((List.range n).foldl (fun s i => s + A.getD (12*i+f) 0) 0).toFloat

def leaves (K : Ctx) : Nat → Nat → Float → Bx → List (Nat × Float × Bx × Array Rc × Bool)
  | 0, _, _, _ => []
  | fuel + 1, dp, w, B =>
    let R := recs K.tab K.tb K.cd (Bd.of B K.C) (Sx.TU / 64)
    let wr := wraps (Sc.nbK K) R
    let co := (R.foldl (fun s r => s + Sc.costR K.T.toFloat r) 0) + (if wr then K.n.toFloat else 0)
    let ax := B.X.b.x.toInt.natAbs + B.Y.b.x.toInt.natAbs; let ay := B.X.c.x.toInt.natAbs + B.Y.c.x.toInt.natAbs
    if fuel > 0 ∧ 0 < ax + ay ∧ co * w > 0.03 then
      let d := decide (ax < ay)
      match Sc.half d (-1) B, Sc.half d 1 B with
      | some B0, some B1 => leaves K fuel (dp + 1) (w / 2) B0 ++ leaves K fuel (dp + 1) (w / 2) B1
      | _, _ => []
    else [(dp, w, B, R, wr)]
def job (s : String) : IO Unit := do
  let w := (s.splitOn " ").toArray
  let (_, b) ← rdB w[0]!; let n := w[1]!.toNat!; let M := (← IO.getEnv "DD").isSome
  let tb := Tb.of tabV; let C := mkCell w[2]!.toNat! w[3]!.toNat!; let T := Sx.TU / n
  match Cd.of C with
  | none => IO.println "no cell"
  | some cd =>
    let K : Ctx := ⟨tabV, tb, C, cd, n, T⟩
    let nb := Sc.nbK K
    let mut S : Array (Float × Float × Float × Nat) := Array.replicate 32 (0, 0, 0, 0)
    let mut Z : Array Float := Array.replicate 7 0; let mut c1 := 0; let mut ex := ""
    let mut ND : Array Nat := Array.replicate 12 0
    for x in (b.toList.zipIdx.filter (fun q => q.2 % 6 == 3)).map (·.1) do for P in x.P do
      match Bx.of (if M then P.bM else P.b) with
      | none => pure ()
      | some X =>
        let t := if P.b.a1 + P.b.a2 == 0 then 0 else if P.b.eY < 100 then 1 else 2
        for (dp, w, _, R, wr) in leaves K 9 0 (P.w.toFloat / 65536) X do
          ND := ND.modify dp (· + 1)
          let z := Array.replicate (12 * n + 2) 0
          let sc := w / (16 * T).toFloat / (b.size.toFloat / 6) / 4096.0 * 65536
          let ad := fun (i : Nat) (A : Array Nat) (S : Array (Float × Float × Float × Nat)) => S.modify i fun (u, v, a, c) => (u + sumF n 8 A * sc, v + sumF n 9 A * sc, a + w / (b.size.toFloat / 6), c + 1)
          if wr then S := ad (8*t + 6) (halfs n T 1 true n 0 z) S
          else
            let ⟨c, A, _⟩ := pairs n T 1 true nb R R.size 0 ⟨Array.replicate (2 * R.size) false, turn n 1 true 1 z, true⟩
            S := ad (8*t) A S
            for k in [0:R.size] do
              let kd := (R.getD k Rc.bad).kind
              if kd = 2 then
                let r := R.getD k Rc.bad; let t := r.t; let q := rts t; let f := fun (x : Nat) => x.toFloat / T.toFloat
                let hh := f q.hm; let a := fun (x : Float) => w / b.size.toFloat * x * 2 * hh
                let v1 := f (Num.cdiv (t.v * max (max q.a0 q.a1 + 1 - min q.a0 q.a1) (max q.b0 q.b1 + 1 - min q.b0 q.b1)) (4 * t.P)); let e1 := f (Num.cdiv (t.e * (q.hm + 1 - q.hl)) (2 * t.P)); let g1 := f (Num.cdiv (2 * (q.hm + 1) * (q.hm + 1)) t.P)
                Z := Z.zipWith (· + ·) #[a (f t.df), a v1, a e1, a g1, a (f (tch t.P t.v t.e q 0)), if t.P ≤ t.v then w / b.size.toFloat else 0, if t.P ≤ t.v then 0 else w / b.size.toFloat]
                if c1 < 12 then c1 := c1 + 1; ex := ex ++ s!" [d{dp} w {w} t {k}: half {hh} df {f t.df} v/P {t.v.toFloat / t.P.toFloat} chord {v1} e {e1} rnd {g1}]"
              if kd ≠ 0 then
                let (A, _) := fin1 n T 1 true R c k (z, true)
                S := ad (8*t + kd + 1) A S
    let mut o := ""
    for t in [0,1,2] do for (k, nm) in [(0, "pairs"), (2, "linear"), (3, "tangent"), (4, "crude"), (6, "wrap")] do
      let (u, v, a, c) := S.getD (8*t+k) (0,0,0,0); if u + v > 0.02 then o := o ++ s!"; {["blob","full","edge"].getD t ""} {nm} {u} rs {v} (w {a} n {c})"
    IO.println s!"{w[0]!.drop 27} n {n} r {C.rl.toFloat / 2^28}: leaves by depth {ND}{o}; tangents, k x range: df, chord, e, rounding, all, weight P<=v, else {Z}{ex}"
def mainE : IO Unit := do
  let f := (← IO.getEnv "JOBS").get!
  for s in (← IO.FS.lines f) do job s
#eval mainE
