/-- allowances of the linear ends by the error eY of the box of the piece (units 2^-28) -/
def dh (f : String) (n rc rho : Nat) : IO Unit := do
  let B ← rdB f
  let C := mkCell rc rho; let tb := Tb.of tabV
  match Cd.of C with
  | none => IO.println "no cell"
  | some cd =>
    let mut S : Array (Float × Float × Nat × Nat) := Array.replicate 8 (0, 0, 0, 0)
    let mut big := 0.0; let mut H : Array Float := Array.replicate 12 0
    let T := (Sx.TU / n).toFloat
    for b in B do
      for P in b.P do
        match Bx.of P.b with
        | none => pure ()
        | some X =>
          let R := recs tabV tb cd (Bd.of X C) (Sx.TU / 64)
          let w := P.w.toFloat / 65536 / B.size.toFloat
          let e := P.b.eY; let i := if e < 100 then 0 else if e < 1000 then 1 else if e < 10000 then 2 else if e < 80000 then 3 else if e < 300000 then 4 else if e < 1000000 then 5 else 6
          let mut a := 0.0; let mut m := 0
          for r in R do if r.kind == 1 then
            a := a + w * (r.s.k + r.e.k).toFloat / T; m := m + 2
            for k in [r.s.k, r.e.k] do
              let q := k.toFloat / T; let j := (Float.log2 (q * 4096)).floor.toUInt64.toNat
              H := H.modify (min j 11) (· + w * q)
          S := S.modify i fun (x, y, z, u) => (x + a, y + w, z + m, u + 1)
    IO.println s!"{f.drop 27} r {rc.toFloat / 2^28} rho {rho.toFloat / 2^28}: by eY <100,<1e3,<1e4,<8e4,<3e5,<1e6,more (allowance, weight, ends, pieces) {S}; by size of the allowance (log2 of 4096ths of a tile) {H}"
