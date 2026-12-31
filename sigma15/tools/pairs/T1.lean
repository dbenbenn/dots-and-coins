import PrHint
import DataF
import DataN
import DataP
set_option maxRecDepth 1000000
open SigmaFifteen.Num SigmaFifteen
@[noinline] def timed {α : Type} [Inhabited α] (s : String) (rep : Nat) (f : Nat → α) : IO α := do
  let t ← IO.monoNanosNow
  let mut r := f 0
  for i in [1:rep] do r := f i
  let u ← IO.monoNanosNow
  IO.println s!"  {s}: {(u - t) / 1000 / rep} microseconds"
  return r
instance : Inhabited Pr.Fs := ⟨⟨#[], #[], #[], #[]⟩⟩
instance : Inhabited Pr.Str := ⟨Pr.Str.zero⟩
instance : Inhabited Pr.XCell := ⟨⟨[], 0⟩⟩
instance : Inhabited Pr.YCell := ⟨⟨[], 0⟩⟩
def Coef.c (c : Coef) : Int := if c.neg then c.dn else -c.up
/-- bins from the products of a present file; `form`: diagonal form with `A = c_DD` -/
def bins (Cs : List PairE) (form : Bool) (nf : Nat) : List Pr.Bin × List (Nat × Nat × Nat) := Id.run do
  let is := (Cs.map (·.1.1)).foldl (fun l i => if l.contains i then l else l ++ [i]) []
  let mut out := []; let mut fs := []; let mut q := nf
  for i in is do
    let e := Cs.filter (·.1.1 == i)
    let get := fun (a a' : Fin 2) => (e.find? fun x => x.1.2.1 == a && x.1.2.2 == a').map (·.2)
    let c := fun a a' => ((get a a').map fun x => Coef.c x.1).getD 0
    let sD := (((get 0 0).map (·.2.1)) <|> ((get 0 1).map (·.2.1))).getD 0
    let sN := (((get 1 0).map (·.2.1)) <|> ((get 1 1).map (·.2.1))).getD 0
    let cDD := c 0 0; let cDN := c 0 1
    let A := if form && cDD > 0 then cDD.toNat else 0
    let tn := if A = 0 then 0 else ((2 * 1024 * cDN + cDD) / (2 * cDD)).toNat
    if A > 0 then fs := fs ++ [(sD, sN, tn)]
    out := out ++ [⟨i, cDD, cDN, c 1 0, c 1 1, A, tn, sD, sN, if A > 0 then q else 0, sD, sN, if A > 0 then q else 0⟩]
    if A > 0 then q := q + 1
  return (out, fs)
def lanesN (n a : Nat) : Array Nat := (Array.range n).map fun i => (a >>> (64 * i)) % 2 ^ 64
def cell (N n K U : Nat) (SX : List Nat) (fs : List (Nat × Nat × Nat)) : IO (Array Pr.Str) := do
  let F ← timed "load" 2 fun d => (SX.map fun L => Pr.Fs.ofNat N (L + d - d)).toArray
  let G ← timed "hints" 2 fun d => F.map fun f => Pr.mkDig (n + d - d) K 4096 U f
  let ok ← timed "check" 2 fun d => (List.range F.size).map fun i => let g := G.getD i default; Pr.digOK (n + d - d) K 4096 U (F.getD i default) g.2.1 g.2.2 g.1
  let E := fs.map fun (a, b, tn) => let (w, wt) := Pr.mkForm n K 4096 U ((F.getD a default).x N K 4096) ((F.getD b default).x N K 4096) tn; { Pr.Str.zero with w := w, wt := wt }
  let ok2 := (fs.zip E).map fun ((a, b, tn), e) => Pr.formOK n K 4096 U (F.getD a default) (F.getD b default) tn e
  IO.println s!"  strings {F.size} {ok.all id}, forms {ok2.length} {ok2.all id}"
  let mean := fun (f : Pr.Str → Array Int) => (Float.ofInt (G.foldl (fun t g => t + (f g.1).foldl (· + ·) 0) 0)) / Float.ofNat (n * F.size * U)
  IO.println s!"  means: dl {mean (·.dl)} rs {mean (·.rs)} up {mean (·.up)} st {mean (·.st)} eh {mean (·.eh)} u {mean (·.u)} g {mean (·.g)} w {mean (·.w)} wt {mean (·.wt)}"
  return (G.map (·.1)) ++ E.toArray
def test (s : String) (k K : Nat) (form : Bool) (Cs : List PairE) (SX SY : List Nat) (t : List Nat) (o : Nat) : IO Unit := do
  let n := 2 ^ k; let N := K * n; let U := 2048
  let (B, fs) := bins Cs form SX.length
  let J := Pr.jobs B
  IO.println s!"{s}: n {n}, K {K}, bins {B.length}, jobs {J.length}, forms {fs.length}"
  let X ← cell N n K U SX fs
  let Y ← cell N n K U SY fs
  let P := Pr.mkPlan k
  IO.println s!"  plan {P.ok}"
  let xc ← timed "transforms of the first cell" 2 fun d => Pr.xcell P J (if d = 9 then #[] else X)
  let yc ← timed "transforms of the second cell" 2 fun d => Pr.ycell P J (if d = 9 then #[] else Y)
  let T ← timed "tables of a pair" 20 fun d => Pr.pairT P Pr.cvA d xc yc
  IO.println s!"  range {Pr.rangeOK P xc yc}, {xc.b}, {yc.b}"
  let u := Float.ofNat (n * U * U)
  let me := fun (a : Array Int) => Float.ofInt (a.foldl (· + ·) 0) / Float.ofNat a.size / u
  let mx := fun (a : Array Int) => Float.ofInt (a.foldl max (-10^30)) / u
  let old := t.map fun a => ((lanesN N a).map fun x => (Int.ofNat x - Int.ofNat o))
  let u' := Float.ofNat (256 * N * 4096 * 4096)
  IO.println s!"  mean new {[me T.1, me T.2.1, me T.2.2.1, me T.2.2.2]} max {mx T.1}"
  IO.println s!"  mean old {old.map fun a => Float.ofInt (a.foldl (· + ·) 0) / Float.ofNat N / u'} max {(old.map fun a => Float.ofInt (a.foldl max (-10^30)) / u')}"
  let xc0 := Pr.xcell P J (X.map fun s => { s with dl := #[], rs := #[], st := #[], up := #[], w := #[] })
  let T0 := Pr.pairT P Pr.cvA 0 xc0 yc
  IO.println s!"  without losses {[me T0.1, me T0.2.1, me T0.2.2.1, me T0.2.2.2]}, sum of the coefficients {(Cs.map fun x => x.2.1.up).foldl (· + ·) 0}"
def main : IO Unit := do
  for (k, K) in [(9, 1), (8, 2), (7, 4)] do
    test "far pair FP" k K false FS.Cs Fa.S Fb.S [FP.t_Fa_Fb_0, FP.t_Fa_Fb_1, FP.t_Fa_Fb_2, FP.t_Fa_Fb_3] FS.o
    test "near pair NP" k K false NS.Cs Nc.S Nd.S [NP.t_Nc_Nd_0, NP.t_Nc_Nd_1, NP.t_Nc_Nd_2, NP.t_Nc_Nd_3] NS.o
    test "near pair NP, form" k K true NS.Cs Nc.S Nd.S [NP.t_Nc_Nd_0, NP.t_Nc_Nd_1, NP.t_Nc_Nd_2, NP.t_Nc_Nd_3] NS.o
