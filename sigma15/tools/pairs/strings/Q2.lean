import QT
set_option maxRecDepth 1000000
set_option autoImplicit false
open SigmaFifteen SigmaFifteen.Num
structure St where
  (n0 n1 n2 n9 : Nat := 0)
  (e0 : Float := 0)  -- kind 0 with an arc: largest half width
  (e1 : Float := -9.0)  -- (error of a linear end) / allowance
  (e2 : Float := -9.0e9)  -- excess of the range of a linear end, units
  (e3 : Float := -9.0e9)  -- excess of the range of the kinds 2, 3, units
  (e4 : Float := 0)  -- least length of a kind-1 arc that is missing
def u40 : Float := (Sx.TU.toFloat) / tw
/-- test of the records of a box at random points -/
def tRec (cd : Sx.Cd) (bd : Sx.Bd) (R : Array Sx.Rc) (r0 r1 : Float) (s : St) (g : StdGen) (m : Nat) : St × StdGen := Id.run do
  let mut bad := 0
  let mut s := s; let mut g := g
  let rnd (g : StdGen) : Float × StdGen := let (k, g) := randNat g 0 8; if k = 0 then (-1.0, g) else if k = 1 then (1.0, g) else let (a, g) := randNat g 0 2000000; (a.toFloat / 1000000 - 1, g)
  for _ in [0:m] do
    let (u, g1) := rnd g; let (v, g2) := rnd g1; let (z, g3) := rnd g2; g := g3
    let x := min 1 (ev bd.B.X u v); let y := ev bd.B.Y u v; let r := (r0 + r1) / 2 + z * (r1 - r0) / 2
    for k in [0:R.size] do
      let c := R[k]!; let d := cd.ds[k]!
      let a := arc d.lx d.ly x y r
      if c.kind = 0 then
        s := { s with n0 := s.n0 + 1, e0 := max s.e0 (match a with | some (_, h) => h | none => 0) }
      else if c.kind > 3 then bad := bad + 1
      else if c.kind = 1 then
        s := { s with n1 := s.n1 + 1 }
        match a with
        | none => s := { s with e4 := s.e4 + 1 }
        | some (f, h) =>
          let pos (e : Sx.En) : Float := e.a.toFloat * Sx.STEP.toFloat + 4096 * (e.t.a.x.toFloat + e.t.x.x.toFloat * u + e.t.y.x.toFloat * v + e.t.z.x.toFloat * z)
          let f := near f ((c.sl + c.eh).toFloat / 2 / u40)
          for (e, q, lo, hi) in [(c.s, (f - h) * u40, c.sl, c.sh), (c.e, (f + h) * u40, c.el, c.eh)] do
            s := { s with e1 := max s.e1 ((pos e - q).abs / e.k.toFloat), e2 := max s.e2 (max (lo.toFloat - q) (q - hi.toFloat)) }
      else
        s := { s with n2 := s.n2 + 1 }
        let m := (c.sl + c.eh).toFloat / 2 / u40
        let (f, h) := match a with | some (f, h) => (near f m, h) | none => (near (Float.atan2 (y - d.ly) (x - d.lx)) m, 0)
        let q0 := (f - h) * u40; let q1 := (f + h) * u40
        s := { s with e3 := max s.e3 (max (max (c.sl.toFloat - q0) (q0 - c.sh.toFloat)) (max (c.el.toFloat - q1) (q1 - c.eh.toFloat))) }
  return ({ s with n9 := s.n9 + bad / m }, g)
def go (s : String) (C : Num.Cell) (L : List BinC) (n G : Nat) (corrupt : Float) : IO Unit := do
  let T := Sx.TU / n
  let some cd := Sx.Cd.of C | IO.println "cell refused"
  let tb := Sx.Tb.of tabV
  let r0 := C.rl.toFloat / 268435456; let r1 := C.rp.toFloat / 268435456
  let mut st : St := {}; let mut g := mkStdGen 5; let mut ref := 0; let mut worst := -9.0; let mut hist : Array Float := #[]
  for b in L do for p in b.P do
    let some B := Sx.Bx.of p.b | IO.println "box refused"
    let bd := Sx.Bd.of B C
    let R := Sx.recs tabV tb cd bd (Sx.TU/64)
    let (s', g') := tRec cd bd R r0 r1 st g 60; st := s'; g := g'
    if G > 0 then
      let (A, ok) := Sx.reg tabV tb cd bd n T 1 true (Sx.TU/64) (Array.replicate (12*n+2) 0)
      if !ok then ref := ref + 1; continue
      let o := fin n T A; let mut x := -9.0
      for pp in [0.0, 0.3, 1.0] do
        let mut D := Array.replicate n 1.0; let w := 1.0 / (G * G).toFloat
        for i in [0:G] do for j in [0:G] do
          let u := (2 * i + 1).toFloat / G.toFloat - 1; let v := (2 * j + 1).toFloat / G.toFloat - 1
          D := digs cd n (min 1 (ev B.X u v)) (ev B.Y u v) (r0 + pp * (r1 - r0)) w D
        let d := (Array.range n).map fun i => let (a, b, _, _) := o[i]!; D[i]! - ((1 - pp) * a + pp * b)
        x := max x (feas d (o.map (·.2.2.1 * corrupt)) (o.map (·.2.2.2 * corrupt)))
      hist := hist.push x; worst := max worst x
  IO.println s!"{s} n {n}: kind 0 {st.n0} widest arc {st.e0}; kind 1 {st.n1} error/allowance {st.e1}, range excess {st.e2}, no arc {st.e4}; kinds 2,3 {st.n2} range excess {st.e3}"
  if G > 0 then IO.println s!"   strings (scale of dl, rs {corrupt}): regions {hist.size}, refused {ref}, records refused {st.n9}, worst gap {worst} tiles, above 1e-4: {(hist.filter (· > 1e-4)).size}"
def main (a : List String) : IO Unit := do
  let G := (a.getD 0 "16").toNat!; let n := (a.getD 1 "512").toNat!
  if a.length ≤ 2 then
    for c in [1.0, 0.5, 0.1] do
      go "Fa" Fa.C hsF n G c; go "Nc" Nc.C hsN n G c
  else
    -- other cells: center and half width in thousandths
    for (r, h) in [(10, 9), (30, 10), (40, 39), (100, 60), (300, 20), (1000, 10), (1950, 5), (2005, 5), (3464, 8), (7000, 4), (20000, 2), (55000, 1)] do
      let C := Num.mkCell (r * 268435456 / 1000) (h * 268435456 / 1000)
      go s!"r {r} +- {h}, boxes Fa" C hsF n G 1.0
      go s!"r {r} +- {h}, boxes Nc" C hsN n G 1.0
