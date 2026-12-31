#!/usr/bin/env bash
# refm.sh DIR NAME SET NX NY : first NX cells of the first X side, NY of the first Y side: which are refused, bound of the entries, memory
D=$1; N=$2; S=$3
cat > $D/src/Rem$N.lean <<L
import Solutions.Sigma15.StoU
import StoreB
import Set$S
$(grep -h '^set_option' $D/src/Str$N.lean | head -0)
set_option maxRecDepth 1000000
open SigmaFifteen SigmaFifteen.Sto SigmaFifteen.Sto.Data Sx
namespace SigmaFifteen.Sto.Rem$N
$(grep -E '^def (XS|YS) ' $D/src/Str$N.lean)
def mem (s : String) : IO Unit := do
  let t ← IO.FS.readFile "/proc/self/status"
  IO.println s!"{s} {(← IO.monoMsNow)} {(t.splitOn "\n").filter fun l => l.startsWith "RssAnon" || l.startsWith "VmHWM"}"
def why (y : Bool) (c : Cl) : String := let E := Set$S.E; let Z := Set$S.Z; let tb := Tb.of E.tab; let n := 2 ^ Z.P.k
  match fineS E.tab tb (E.K * n) (if y then E.B' else E.B) c (if y then E.oY else E.oX) with
  | none => "fine"
  | some F => match cellF n E.K Z.U (keysB (if y then E.B' else E.B)) F (if y then E.R' else E.R) with
    | none => "bound"
    | some _ => "ok"
def go (nx ny : Nat) : IO Unit := do
  let E := Set$S.E; let Z := Set$S.Z; let tb := Tb.of E.tab
  mem s!"jobs {(Pr.jobs Z.B).length} keys {(keysB E.B).length}"
  let mut X := #[]; let mut Y := #[]
  for c in ((XS.headD default).cells nodesY).take nx do
    let t0 ← IO.monoMsNow
    match Sx.cellX Z E tb c.c with
    | some x => X := X.push x
    | none => IO.println s!"X {c.a} {c.b} refused {why false c.c}"
    mem s!"X {c.a} {c.b} {(← IO.monoMsNow) - t0} ms"
  for c in ((YS.headD default).cells nodesY).take ny do
    let t0 ← IO.monoMsNow
    match Sx.cellY Z E tb c.c with
    | some x => Y := Y.push x
    | none => IO.println s!"Y {c.a} {c.b} refused {why true c.c}"
    mem s!"Y {c.a} {c.b} {(← IO.monoMsNow) - t0} ms"
  IO.println s!"range {X.map fun x => Y.map fun y => (Pr.rangeOK Z.P x.1 y, (2 * 2 ^ Z.P.k * (x.1.b * y.b)) * 1000 / 11240984676627644417)}"
#eval go $4 $5
end SigmaFifteen.Sto.Rem$N
L
cd ~/claude/prove2me_workspace; P=$(lake env printenv LEAN_PATH); [ -d $D/olean ] && P=$D/olean:$P; export LEAN_PRIORITY=8
LEAN_PATH=$P:$D/lib lean -j2 --root=$D/src --load-dynlib=$D/libsto.so --load-dynlib=$D/so/$S.so $D/src/Rem$N.lean
