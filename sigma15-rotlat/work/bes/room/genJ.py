import sys
g,a,b,n=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); tag=sys.argv[5] if len(sys.argv)>5 else ''
open('/tmp/x/m/%s%s.lean'%(g,tag),'w').write('''import BkSb
import BkDat_%s
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SigmaFifteen.Bes.Bk.%s
def X : Pre := mkPre P 248
def zc (c : Nat × Nat × Nat × Int) : Zc := ⟨c.1, c.2.1 * 2 ^ 12, (c.2.2.1 - c.2.1) * 2 ^ 11, c.2.2.2 * 2 ^ 14⟩
def tb0 (R : Nat) : STab := let k0 := (4 * R - 1) * 256; mkS X.tb OSc 10 k0 (6 * 1024) (Int.ofNat (loss OSc.dd (wf k0 10) 10))
def room (S : STab) (e j f : Nat) (v : List (List Int)) (c : Zc) : Int := Id.run do
  let ok := fun (d : Int) => cells X S (j <<< (40 - e)) f (valO X.tb OSc e j + d) v [c]
  let mut lo : Int := -(2 ^ 29); let mut hi : Int := 2 ^ 27
  for _ in [0 : 16] do
    let m := (lo + hi) / 2
    if ok m then lo := m else hi := m
  return lo
def fl (x : Int) : Float := Float.ofInt x / 1073741824.0
def ds (c : Nat × Nat × Nat × Int) : Nat := 2 * OSc.dd + max (P.dd.getD c.1 0) (P.dd.getD (c.1 + 1) 0)
#eval show IO Unit from do
  let c := cl.head!
  IO.println s!"loss at 67: {(List.range 7).map fun i => (i + 6, fl (Int.ofNat (loss (ds c) (wf (4 * 67 * 2 ^ (i + 6)) (i + 8)) (i + 6))))}"
  for R in [%d : %d] do
    let S := tb0 R
    let mut w : List (Int × Nat × Nat) := (List.range cl.length).map fun i => (2 ^ 27, i, 0)
    for i in [0 : %d] do
      let j := (R * %d + i) * (1024 / %d)
      match valsP P X 10 j with
      | some v =>
        if !(cells X S (j <<< 30) 8 (valO X.tb OSc 10 j + 128849018) v (cl.map zc)) then
          w := w.map fun a => let r := room S 10 j 8 v (zc (cl.getD a.2.1 (0, 0, 0, 0))); if r < a.1 then (r, a.2.1, j) else a
      | none => IO.println s!"none {j}"
    for a in w do if a.1 < 128849018 then
      -- refined place, step 2^-13, and with more divisions of the angle
      let c := zc (cl.getD a.2.1 (0, 0, 0, 0)); let mut b := (a.1, a.2.2 * 8)
      for i in [0 : 17] do
        let j := a.2.2 * 8 + 4 * i - 32
        match valsP P X 13 j with
        | some v => let r := room S 13 j 8 v c; if r < b.1 then b := (r, j)
        | none => pure ()
      let f := match valsP P X 13 b.2 with | some v => room S 13 b.2 14 v c | none => 0
      if b.1 < 64424509 then IO.println s!"R {R} cell {a.2.1} z {Float.ofNat c.z / 1099511627776.0} r {Float.ofNat b.2 / 8192.0} room {fl b.1} with f=14 {fl f}"
end SigmaFifteen.Bes.Bk.%s
'''%(g,g,a,b,n,n,n,g))
