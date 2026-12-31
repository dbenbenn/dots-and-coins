import StoreCert
open SigmaFifteen SigmaFifteen.Sto Data SigmaFifteen.Tri SigmaFifteen.Tri.K
partial def leaves (D : Dat) (n : Nat) (I J K : Iv) (s : Nat) : Array (Nat × Iv × Iv × Iv × Nat) := if s ≤ D.T then #[] else Id.run do
    let w := fun I : Iv => D.pt I 1 - D.pt I 0
    let m := max (w I) (max (w J) (w K))
    let f := fun I : Iv => decide (I.l < 12) && Nat.ble m (20 * w I)
    let l1 := if f I then [D.cand (I.kid 0, J, K) (I.kid 1, J, K)] else []
    let l2 := if f J then [D.cand (I, J.kid 0, K) (I, J.kid 1, K)] else []
    let l3 := if f K then [D.cand (I, J, K.kid 0) (I, J, K.kid 1)] else []
    match if n = 0 then none else pick (l1 ++ l2 ++ l3) with
    | none => #[(s, I, J, K, n)]
    | some c => let x := leaves D (n-1) c.a.1 c.a.2.1 c.a.2.2 c.u; if x.size > 200 then x else x ++ leaves D (n-1) c.b.1 c.b.2.1 c.b.2.2 c.v
@[noinline] def goW (D : Dat) : IO Unit := do
  let q : Float := 268435456.0
  let e := fun (I : Iv) => s!"{(D.pt I 0).toFloat / q / 1.0} {(D.pt I 1).toFloat / q}"
  for (i, j, k) in LIST do
    let r := leaves D 36 ⟨i, 0, 0⟩ ⟨j, 0, 0⟩ ⟨k, 0, 0⟩ (D.bnd ⟨i, 0, 0⟩ ⟨j, 0, 0⟩ ⟨k, 0, 0⟩)
    let b := r.foldl (fun a x => if a.1 < x.1 then x else a) (0, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, 0)
    for x in r do IO.println s!"L {x.1 - D.T} {D.pt x.2.1 0} {D.pt x.2.1 1} {D.pt x.2.2.1 0} {D.pt x.2.2.1 1} {D.pt x.2.2.2.1 0} {D.pt x.2.2.2.1 1}"
    IO.println s!"W {(i,j,k)} n {r.size} over {((b.1 : Int) - D.T) } depth {b.2.2.2.2} lev {b.2.1.l} {b.2.2.1.l} {b.2.2.2.1.l} box {e b.2.1} | {e b.2.2.1} | {e b.2.2.2.1}"
#eval do
  let D ← IO.lazyPure fun _ => dat raw.tab cert
  goW D
