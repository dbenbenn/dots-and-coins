import StoreCert
open SigmaFifteen SigmaFifteen.Sto Data SigmaFifteen.Tri SigmaFifteen.Tri.K
/-- failing leaves of the thin program -/
partial def lvT (cap : Nat) (D : Dat) (n : Nat) (b : Tb) (s : Nat) : Array (Nat × Tb) := if s ≤ D.T then #[] else Id.run do
    let w := fun I : Iv => D.pt I 1 - D.pt I 0
    let m := max (w b.I) (max (w b.J) (w b.K))
    let f := fun I : Iv => decide (I.l < 12) && Nat.ble m (20 * w I)
    let l1 := if f b.I then [D.candT { b with I := b.I.kid 0 } { b with I := b.I.kid 1 }] else []
    let l2 := if f b.J then [D.candT { b with J := b.J.kid 0 } { b with J := b.J.kid 1 }] else []
    let l3 := if f b.K then [D.candT { b with K := b.K.kid 0 } { b with K := b.K.kid 1 }] else []
    let t := (b.t0 + b.t1) / 2
    let l4 := if b.t0 < t && t < b.t1 then [D.candT { b with t1 := t } { b with t0 := t }] else []
    match if n = 0 then none else pickT (l1 ++ l2 ++ l3 ++ l4) with
    | none => #[(s, b)]
    | some c => let x := lvT cap D (n-1) c.a c.u; if x.size ≥ cap then x else x ++ lvT (cap - x.size) D (n-1) c.b c.v
@[noinline] def goT (D : Dat) : IO Unit := do
  for (i, j, k) in LIST do for t in List.range 16 do
    let b : Tb := ⟨⟨i, 0, 0⟩, ⟨j, 0, 0⟩, ⟨k, 0, 0⟩, 32 * t, 32 * t + 32⟩
    let r := lvT 400 D 40 b (D.tbd b)
    if r.size > 0 then IO.println s!"P {(i,j,k)} piece {t} leaves {r.size}"
    for x in r.toList.take 400 do let b := x.2; IO.println s!"L {(x.1 : Int) - D.T} {D.pt b.I 0} {D.pt b.I 1} {D.pt b.J 0} {D.pt b.J 1} {D.pt b.K 0} {D.pt b.K 1} {b.t0} {b.t1}"
#eval do goT (← IO.lazyPure fun _ => dat raw.tab cert)
