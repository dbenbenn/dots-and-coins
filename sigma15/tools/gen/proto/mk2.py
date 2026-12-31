"""mk2.py NAME TIGHT TOL DM LG : prototype with adaptive halving of the pieces inside the program (no proof). TOL: split while the estimated share of dl of a piece (tiles) is above TOL; DM: greatest depth; weights are scaled by 2^LG"""
import re,sys; nm,tg,TOL,DM,LG=sys.argv[1],int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),int(sys.argv[5]); import subprocess
subprocess.run([sys.executable,'mk.py',str(tg),nm],check=True); s=open(nm+'.lean').read(); W='/home/claude/claude/prove2me_workspace/Solutions/Sigma15/'
i=s.index('/-- the region of a piece, with its weight; `M`'); j=s.index('/-- **The strings of a bin**'); t=open(W+'SxPStr.lean').read(); f=t[t.index('/-- the digits of the tiles at the distance'):t.index('/-- a piece: its box, the box of its directions')]
f=f.replace('def digs (n T : Nat)','def digs (n T M : Nat)').replace('131072 * T','131072 * T * M').replace('def fin (n T : Nat)','def fin (n T M : Nat)').replace('S := 16 * T','S := 16 * T * M').replace('8 * T)','8 * T * M)').replace('digs n T sg','digs n T M sg')
new=f+'''
/-- the polynomial with x -> (sg + x) / 2 (d = false) or y -> (sg + y) / 2 -/
def hf6 (d : Bool) (sg : Int) (p : Array Int) : Array Int :=
  let r := fun (x k : Int) => (2 * x + k) / (2 * k)
  let g := fun i => p.getD i 0
  let (b, c, dd, f) := if d then (g 2, g 1, g 5, g 3) else (g 1, g 2, g 3, g 5); let e := g 4; let a := g 0
  let a' := r (4 * a + 2 * sg * b + dd) 4; let b' := r (b + sg * dd) 2; let c' := r (2 * c + sg * e) 2; let d' := r dd 4; let e' := r e 2
  if d then #[a', c', b', f, e', d'] else #[a', b', c', d', e', f]
def ofP (p : P6) : Array Int := #[p.a.x.toInt, p.b.x.toInt, p.c.x.toInt, p.d.x.toInt, p.e.x.toInt, p.f.x.toInt]
def pk (p : Array Int) : Nat := (((p.getD 0 0) + (p.getD 1 0) * 2 ^ 1120 + (p.getD 2 0) * 2 ^ 1280 + (p.getD 3 0) * 2 ^ 2240 + (p.getD 4 0) * 2 ^ 2400 + (p.getD 5 0) * 2 ^ 2560) % (2 ^ 3360 : Int)).toNat
def half (d : Bool) (sg : Int) (B : Bx) : Option Bx :=
  let X := hf6 d sg (ofP B.X); let Y := hf6 d sg (ofP B.Y); let Q := hf6 d sg (ofP B.Q)
  let ab := fun (p : Array Int) i => (p.getD i 0).natAbs
  let q2 := ab Q 3 + ab Q 4 + ab Q 5
  Bx.of ⟨pk X, pk Y, pk (X.map (- ·)), pk (Y.map (- ·)), ab X 1 + ab X 2 + ab Y 1 + ab Y 2, ab X 3 + ab X 4 + ab X 5 + ab Y 3 + ab Y 4 + ab Y 5, B.b.eY + 5, pk Q, q2, B.b.eq + 3⟩
/-- estimated cost of a record in tiles of dl, for the full weight 65536 -/
def costR (Tt : Float) (r : Rc) : Float :=
  if r.kind = 0 then 0 else
  if r.kind = 1 then let f := fun (e : En) => e.k.toFloat / Tt * (1 + (e.hi - e.lo).toFloat / Tt); f r.s + f r.e
  else if r.kind = 2 then let q := rts r.t; let c := tcm r.t.P r.t.v r.t.e q 0
    if r.t.P ≤ r.t.v then 0 else 2 * (r.t.df + c).toFloat / Tt * (1 + 2 * q.hm.toFloat / Tt)
  else ((r.sh - r.sl) + (r.eh - r.el)).toFloat / Tt * (1 + (r.eh - r.sl).toFloat / Tt)
def nbK (K : Ctx) : Nat → Nat → Nat := fun k q => match K.cd.ds[k]? with | some d => nbr d q | none => K.cd.ds.size
def regA (K : Ctx) (sg : Bool) : Nat → Nat → Bx → Array Nat → Array Nat × Bool
  | 0, _, _, A => (A, false)
  | fuel + 1, w, B, A =>
    let bd := Bd.of B K.C
    let R := recs K.tab K.tb K.cd bd (TU / 64)
    let wr := wraps (nbK K) R
    let co := (R.foldl (fun s r => s + costR K.T.toFloat r) 0) + (if wr then K.n.toFloat else 0)
    let ax := B.X.b.x.toInt.natAbs + B.Y.b.x.toInt.natAbs; let ay := B.X.c.x.toInt.natAbs + B.Y.c.x.toInt.natAbs
    if fuel > 0 ∧ 0 < ax + ay ∧ w % 2 = 0 ∧ co * w.toFloat / (65536.0 * 2 ^ LG_) > TOL_ then
      let d := decide (ax < ay)
      match half d (-1) B, half d 1 B with
      | some B0, some B1 =>
        match regA K sg fuel (w / 2) B0 A with
        | (A, true) => regA K sg fuel (w / 2) B1 A
        | r => r
      | _, _ => (A, false)
    else if wr then (halfs K.n K.T w sg K.n 0 A, true) else region K.n K.T w sg (nbK K) R A
def regP (K : Ctx) (M sg : Bool) (P : Pb) (A : Array Nat) : Array Nat × Bool :=
  onB (Bx.of (if M then P.bM else P.b)) A fun B => regA K sg (DM_ + 1) (P.w * 2 ^ LG_) B A
'''.replace('LG_',str(LG)).replace('TOL_',TOL).replace('DM_',str(DM))
s=s[:i]+new+s[j:]
W2=open(W+'SxPReg.lean').read(); a=W2.index('def tanIn'); b=W2.index('/-! ### Records -/'); T=W2[a:b].replace('tch t.P','tcm t.P'); c=W2.index('@[inline] def tr '); e=W2.index('def pairs (n T w'); f2=W2.index('/-- the ends of the disk'); 
T='@[inline] def tcm (P v e : Nat) (r : Rts) (d : Nat) : Nat := min (SigmaFifteen.Num.tch P v e r d) (r.hm + 1 - d)\n'+T+W2[f2:W2.rindex('end SigmaFifteen')]
k=s.index('/-- records of a region -/'); s=s[:k]+T+s[k:]; s=s.replace('(fin K.n K.T true',f'(fin K.n K.T {2**LG} true').replace('(fin K.n K.T false',f'(fin K.n K.T {2**LG} false'); s=s.replace('end SigmaFifteen.'+nm,'''
/-- the strings of a cell from those of its parts, one after the other: chord between the outer ends, partial sums of the deviations at the nodes in dl, centered; what is left after a turn goes to rs at tile 0 -/
def mergeF (n : Nat) (F : Array Fs) : Fs := Id.run do
  let k := F.size
  if k = 1 then return F.getD 0 ⟨#[], #[], #[], #[]⟩
  let g := fun (a : Array Int) (i : Nat) => a.getD i 0
  let nd := fun (j : Nat) => if j < k then (F.getD j ⟨#[], #[], #[], #[]⟩).m0 else (F.getD (k - 1) ⟨#[], #[], #[], #[]⟩).m1
  let M := (Array.range (k + 1)).map nd
  let A := nd 0; let B := nd k; let K : Int := k
  -- sums times k; node j seen from the part before it and from the part after it (the rounded values differ)
  -- a tile is clean if all nodes agree and nothing is uncertain there
  let cl := (Array.range n).map fun i => F.all fun f => g f.dl i == 0 && g f.rs i == 0 && g f.m0 i == g A i && g f.m1 i == g A i
  let st := ((List.range n).find? fun i => cl.getD i false && cl.getD ((i + 1) % n) false).getD (n - 1)
  let mut S : Array Int := Array.replicate (2 * k) 0
  let mut ex : Array Int := Array.replicate n 0
  let mut dl : Array Int := Array.replicate n 0; let mut sh : Array Int := Array.replicate n 0
  for i0 in [0:n] do
    let i := (st + 1 + i0) % n
    let mut lo : Int := 0; let mut hi : Int := 0; let mut d : Int := 0
    for j in [0:k] do
      let f := F.getD j ⟨#[], #[], #[], #[]⟩
      let ch := fun (q : Int) => (K - q) * g A i + q * g B i
      let u := S.getD (2 * j) 0 + K * g f.m0 i - ch j; let v := S.getD (2 * j + 1) 0 + K * g f.m1 i - ch (j + 1)
      S := (S.set! (2 * j) u).set! (2 * j + 1) v
      let e := K * g f.dl i
      lo := min lo (min u v - e); hi := max hi (max u v + e); d := d
    if cl.getD i false && cl.getD ((i + 1) % n) false || i0 + 1 == n then
      let tot := S.foldl (fun m x => max m x.natAbs) 0
      ex := ex.set! i ((tot + k - 1) / k : Nat); S := Array.replicate (2 * k) 0
      dl := dl.set! i (F.foldl (fun m f => max m (g f.dl i)) 0)
    else
      let c := (lo + hi) / (2 * K)
      sh := sh.set! i c; dl := dl.set! i ((max (hi - K * c) (K * c - lo) + K - 1) / K + d)
  let mut rs : Array Int := Array.emptyWithCapacity n
  for i in [0:n] do
    let r := F.foldl (fun m f => max m (g f.rs i)) 0
    rs := rs.push (r + g ex i)
  let p := fun (m : Array Int) => (Array.range n).map fun i => g m i + g sh i - g sh ((i + (n - 1)) % n)
  return ⟨p A, p B, dl, rs⟩
/-- all strings of a cell cut into k parts -/
def fineM (tab : Nat) (tb : Tb) (N : Nat) (B : List (Bb × Bool)) (a b k : Nat) : Option (Array Fs) := do
  let P ← (List.range k).mapM fun j => let x := a + (b - a) * j / k; let y := a + (b - a) * (j + 1) / k; let r := (y - x + 1) / 2; fineS tab tb N B ⟨SigmaFifteen.Num.mkCell (x + r) r, none⟩
  let P := P.toArray
  return (Array.range (P.getD 0 #[]).size).map fun i => mergeF N (P.map fun F => F.getD i ⟨#[], #[], #[], #[]⟩)
end SigmaFifteen.'''+nm)
open(nm+'.lean','w').write(s)
