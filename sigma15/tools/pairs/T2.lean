import PrRun
open SigmaFifteen
@[noinline] def timed {α : Type} [Inhabited α] (rep : Nat) (f : Nat → α) : IO (α × Nat) := do
  let t ← IO.monoNanosNow
  let mut r := f 0
  for i in [1:rep] do r := f i
  let u ← IO.monoNanosNow
  return (r, (u - t) / 1000 / rep)
instance : Inhabited Pr.Fs := ⟨⟨#[], #[], #[], #[]⟩⟩
instance : Inhabited Pr.XCell := ⟨⟨[], 0⟩⟩
instance : Inhabited Pr.YCell := ⟨⟨[], 0⟩⟩
instance : Inhabited Pr.Plan := ⟨Pr.mkPlan 1⟩
/-- a string like those of a cell: a step function with slacks -/
def fs (N s : Nat) : Pr.Fs :=
  let r := fun (j m a : Nat) => ((((j * 2654435761 + s * 40503 + a * 97) % 4294967296) >>> 16) % m : Nat)
  ⟨Pr.tab N fun j => if (j * 16 / N + s) % 5 = 0 then 4000 - r j 200 1 else 100 + r j 200 2, Pr.tab N fun j => if (j * 16 / N + s) % 5 = 0 then 4000 - r j 200 3 else 100 + r j 200 4,
    Pr.tab N fun j => r j 60 5, Pr.tab N fun j => r j 30 6⟩
def main : IO Unit := do
  let m := 40; let K := 4
  for k in [9, 10, 11, 12] do
    let n := 2 ^ k; let N := K * n
    let F := (List.range m).map fun i => fs N i
    let kf : List ((Nat × Nat) × Fin 2) := (List.range m).map fun i => ((i, 0), 1)
    let (S, a) ← timed 1 fun d => (F.map fun f => (Pr.mkDig (n + d - d) K 4096 2048 f)).toArray
    let (ok, b) ← timed 1 fun d => (F.zip S.toList).map fun (f, g) => Pr.digOK (n + d - d) K 4096 2048 f g.2.1 g.2.2 g.1
    let S := S.map (·.1)
    let B : List Pr.Bin := (List.range m).map fun i => ⟨(i, 0), 0, 0, 0, -((i : Int) + 1) * 2000, 0, 0, i, i, i, i, i, i⟩
    let J := Pr.jobs B
    let (P, c0) ← timed 1 fun d => Pr.mkPlan (k + d - d)
    let (x, c) ← timed 2 fun d => Pr.xcell P J (if d = 9 then #[] else S)
    let (y, e) ← timed 2 fun d => Pr.ycell P J (if d = 9 then #[] else S)
    let (T1, t1) ← timed 20 fun d => Pr.pairT P Pr.cvA d x y
    let x2 : Pr.XCell := ⟨x.s ++ x.s, x.b⟩; let y2 : Pr.YCell := ⟨y.s ++ y.s, 2 * y.b⟩
    let (T2, t2) ← timed 20 fun d => Pr.pairT P Pr.cvA d x2 y2
    IO.println s!"tiles {n}, fine {N}, {J.length} jobs: hints {a / m}, check {b / m} per string; plan {c0}; transforms {c / m} + {e / m} per string; pair {t1} = {(t2 - t1) / m} per job + {2 * t1 - t2} (microseconds; {ok.all id} {P.ok} {Pr.rangeOK P x y} {T1.1.size} {T2.1.size} {kf.length})"
