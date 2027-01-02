import sys
g,a,b,tag=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]
open('/tmp/x/m/%s%s.lean'%(g,tag),'w').write('''import BkCom
import BkDat_%s
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SigmaFifteen.Bes.Bk.%s
def X : Pre := mkPre P 0
def fl (x : Int) : Float := Float.ofInt x / 1073741824.0
/-- room at each node -/
def room (e j : Nat) (v : List (List Int)) : List Int := let s := valO X.tb OSc e j
  (List.zip v ts).map fun a => a.2 * 2 ^ 14 - s - a.1.foldl max (-(2 ^ 60))
#eval show IO Unit from do
  let mut all : List (Int × Nat) := ts.map fun _ => (2 ^ 40, 0)
  for R in [%d : %d] do
    let mut w : List (Int × Nat) := ts.map fun _ => (2 ^ 40, 0)
    for i in [0 : 128] do
      let j := (R * 128 + i) * 8
      match valsP P X 10 j with
      | some v => w := (List.zip w (room 10 j v)).map fun a => if a.2 < a.1.1 then (a.2, j) else a.1
      | none => IO.println s!"none {j}"
    let m := w.foldl (fun a b => if b.1 < a.1 then b else a) (2 ^ 40, 0)
    if m.1 < 161061273 then
      for i in [0 : 33] do
        let j := m.2 * 8 + 4 * i - 64
        match valsP P X 13 j with
        | some v => w := (List.zip w (room 13 j v)).map fun a => if a.2 < a.1.1 then (a.2, j / 8) else a.1
        | none => pure ()
    all := (List.zip all w).map fun a => if a.2.1 < a.1.1 then a.2 else a.1
  for i in [0 : ts.length] do let a := all.getD i (0, 0); IO.println s!"node {i} room {fl a.1} r {Float.ofNat a.2 / 1024.0}"
end SigmaFifteen.Bes.Bk.%s
'''%(g,g,a,b,g))
