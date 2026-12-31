#!/usr/bin/env bash
# dg.sh DIR NAME SET : why the first rectangle of a file is refused
D=$1; N=$2; S=$3
cat > $D/src/Dg$N.lean <<L
import Str$N
set_option maxRecDepth 1000000
open SigmaFifteen SigmaFifteen.Sto SigmaFifteen.Sto.Data Sx
namespace SigmaFifteen.Sto.One$N
#eval do
  let E := Set$S.E; let Z := Set$S.Z; let tb := Tb.of E.tab; let XS := ((L.map fun (c : Chunk) => c.V).flatten : List Side); let YS : List Side := K; let kd := 1048576; let o := Set$S.o
  let w := payOf Z E XS YS; let o' := o + w.c' + w.c; let F := Num.mkFmtS (2 ^ Z.P.k) 64
  let X := XS.headD default; let Y := YS.headD default; let r := rct T o Z.ku kd Z.P.k X Y
  let x := sideC (Sx.cellX Z E tb) (X.cells nodesY); let y := sideC (Sx.cellY Z E tb) (Y.cells nodesY)
  IO.println s!"strings {x.isSome} {y.isSome}, tabP {(tabP F r.V00, tabP F r.V01, tabP F r.V10, tabP F r.V11)}, dom without raise {T.dom o Z.ku kd r}, kb {w.kb} c {w.c} c' {w.c'}"
  let x := x.getD []; let y := y.getD []; let P := StoPairs Z x y
  IO.println s!"range {x.all fun c => y.all fun d => Pr.rangeOK Z.P c.2.1 d.2}"
  let nd := needT Z o' kd r P; IO.println s!"need min {nd.foldl min (nd.getD 0 0)} max {nd.foldl max 0} of 268435456"
  let b := encRow (ByteArray.emptyWithCapacity 1092) nd; let Q := withRow T b; let r := rct Q o Z.ku kd Z.P.k X Y
  IO.println s!"with raise: tabP {(tabP F r.V00, tabP F r.V01, tabP F r.V10, tabP F r.V11)}, dom {Q.dom o Z.ku kd r}, rect {rectT Z o' P r.V00 r.V01 r.V10 r.V11}"
  for V in [r.V00, r.V01, r.V10, r.V11] do IO.println s!"largest lane / 2^46: {(((List.range (2 ^ Z.P.k)).foldl (fun m i => max m ((V >>> (64 * i)) % 2 ^ 64)) 0).toFloat) / 2.0 ^ 46.0}"
#eval do
  let E := Set$S.E; let Z := Set$S.Z; let tb := Tb.of E.tab; let XS := ((L.map fun (c : Chunk) => c.V).flatten : List Side); let YS : List Side := K; let kd := 1048576; let o := Set$S.o
  let w := payOf Z E XS YS; let o' := o + w.c' + w.c
  let X := XS.headD default; let Y := YS.headD default; let r := rct T o Z.ku kd Z.P.k X Y
  let x := (sideC (Sx.cellX Z E tb) (X.cells nodesY)).getD []; let y := (sideC (Sx.cellY Z E tb) (Y.cells nodesY)).getD []; let P := SigmaFifteen.Sto.prods Z x y; let nd := needT Z o' kd r P
  let b := encRow (ByteArray.emptyWithCapacity 1092) nd; let r2 := rct (withRow T b) o Z.ku kd Z.P.k X Y; let n : Nat := 2 ^ Z.P.k
  let un := fun (x : Int) => x * 60000 * Z.ku * 65536 / (72057594037927936 * kd * n) / 2
  for k in ([0, 1, 2, 3, 100, 1000, 1500, 2047, 2048, 3000, 4095] : List Nat) do
    let l : Nat → Nat := fun V => (V >>> (64 * k)) % 2 ^ 64; let t : Nat := (min k (n - 1 - k)) / (n / 2048)
    IO.println s!"{k}: lanes {l r.V00} -> {l r2.V00}, difference in the unit of the raise {un (Int.ofNat (l r2.V00) - Int.ofNat (l r.V00))}, raise {rowV b t}, need {nd.getD t 0}, o/65536 {o' / 65536}"
end SigmaFifteen.Sto.One$N
L
sed -i 's/StoPairs/SigmaFifteen.Sto.prods/' $D/src/Dg$N.lean
cd ~/claude/prove2me_workspace; P=$(lake env printenv LEAN_PATH); LEAN_PRIORITY=8 LEAN_PATH=$P:$D/lib lean -j4 --root=$D/src --load-dynlib=$D/libsto.so --load-dynlib=$D/so/$S.so --load-dynlib=$D/so/Str$N.so $D/src/Dg$N.lean
