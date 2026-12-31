import StoreCert
open SigmaFifteen SigmaFifteen.Sto Data SigmaFifteen.Tri SigmaFifteen.Tri.K
/-- leaves above `D.T` -/
partial def leaves (cap : Nat) (D : Dat) (n : Nat) (I J K : Iv) (s : Nat) : Array (Nat × Iv × Iv × Iv) := if s ≤ D.T then #[] else Id.run do
    let w := fun I : Iv => D.pt I 1 - D.pt I 0
    let m := max (w I) (max (w J) (w K))
    let f := fun I : Iv => decide (I.l < 12) && Nat.ble m (20 * w I)
    let l1 := if f I then [D.cand (I.kid 0, J, K) (I.kid 1, J, K)] else []
    let l2 := if f J then [D.cand (I, J.kid 0, K) (I, J.kid 1, K)] else []
    let l3 := if f K then [D.cand (I, J, K.kid 0) (I, J, K.kid 1)] else []
    match if n = 0 then none else pick (l1 ++ l2 ++ l3) with
    | none => #[(s, I, J, K)]
    | some c =>
      let b := if c.u < c.v then (c.b, c.v, c.a, c.u) else (c.a, c.u, c.b, c.v)      -- the higher half first
      let x := leaves cap D (n-1) b.1.1 b.1.2.1 b.1.2.2 b.2.1
      if x.size ≥ cap then x else x ++ leaves (cap - x.size) D (n-1) b.2.2.1.1 b.2.2.1.2.1 b.2.2.1.2.2 b.2.2.2
@[noinline] def goM (D0 D : Dat) (n k0 : Nat) : IO Unit := do
  let h ← IO.FS.Handle.mk "OUT" .write
  for i in (List.range (n - 2)).map (· + 1) do
    let ts := (List.range (i + 1)).map fun j => Task.spawn fun _ => ((List.range (j + 1)).filter fun k => k0 ≤ k && !(Nat.blt (D.X[j + 1]! + D.X[k + 1]!) D.X[i]! || D.quick i j k)).foldl (fun a k =>
      let x := leaves CAP D 36 ⟨i, 0, 0⟩ ⟨j, 0, 0⟩ ⟨k, 0, 0⟩ (D.bnd ⟨i, 0, 0⟩ ⟨j, 0, 0⟩ ⟨k, 0, 0⟩)
      if x.size = 0 then a else a.push ((i, j, k), x)) (#[] : Array ((Nat × Nat × Nat) × Array (Nat × Iv × Iv × Iv)))
    h.putStrLn s!"I {i} {← IO.monoMsNow}"; h.flush
    let tt := (List.range (i + 1)).map fun j => Task.spawn fun _ => (List.range (min k0 (j + 1))).filter fun k => !(D0.cellT i j k)
    let mut j := 0
    for t in tt do
      for k in t.get do h.putStrLn s!"T {i} {j} {k}"
      j := j + 1
    for t in ts do for (q, r) in t.get do
      for x in r do h.putStrLn s!"L {(x.1 : Int) - D0.T} {D.pt x.2.1 0} {D.pt x.2.1 1} {D.pt x.2.2.1 0} {D.pt x.2.2.1 1} {D.pt x.2.2.2 0} {D.pt x.2.2.2 1}"
      h.putStrLn s!"M {q.1} {q.2.1} {q.2.2} {r.size} {(r.foldl (fun a x => max a (x.1 : Int)) 0) - D0.T}"
  h.putStrLn "MEND"
#eval do
  let D0 ← IO.lazyPure fun _ => dat raw.tab cert
  let D ← IO.lazyPure fun _ => ({ D0 with T := D0.T - MARGIN } : Dat)
  goM D0 D cert.X.size 10
