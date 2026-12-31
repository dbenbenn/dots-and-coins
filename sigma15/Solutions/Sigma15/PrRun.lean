import Solutions.Sigma15.PrHint
/-!
# The compiled checker for pairs: cells of distances (no Mathlib)
-/
set_option autoImplicit false
namespace SigmaFifteen.Pr

/-- a string of a cell with its source: `fd` the place of the stored string (of `D` for `D + t N`), `fn` the place of the stored string of `N` for `D + t N` -/
structure Src where
  k : PKey
  fd : Nat
  fn : Nat
/-- strings of a cell for the bound, from the stored strings on `K n` tiles -/
def mkS (n K U : Nat) (F : Array Fs) (r : Src) : Str × Array Int × Array Int :=
  let F0 := F.getD r.fd ⟨#[], #[], #[], #[]⟩
  if r.k.kind = 2 then
    let F1 := F.getD r.fn ⟨#[], #[], #[], #[]⟩
    let (w, wt) := mkForm n K 4096 U (F0.xF (K * n) K 4096) (F1.xF (K * n) K 4096) r.k.tn
    ({ Str.zero with w := w, wt := wt }, #[], #[])
  else mkDig n K 4096 U F0
def srcOK (n K U : Nat) (F : Array Fs) (kf : List ((Nat × Nat) × Fin 2)) (L : List Nat) (r : Src) (s : Str × Array Int × Array Int) : Bool :=
  let F0 := F.getD r.fd ⟨#[], #[], #[], #[]⟩
  let ok := fun (j : Nat) (a : Fin 2) => decide (kf[j]? = some (r.k.i, a)) && decide (j < L.length) && decide (L.getD j 0 < 2 ^ (64 * (K * n)))
  if r.k.kind = 2 then ok r.fd 0 && ok r.fn 1 && formOK n K 4096 U F0 (F.getD r.fn ⟨#[], #[], #[], #[]⟩) r.k.tn s.1
  else (decide (r.k.kind = 0) && ok r.fd 0 || decide (r.k.kind = 1) && ok r.fd 1) && digOK n K 4096 U F0 s.2.1 s.2.2 s.1
/-- the strings of a cell, if all of them are accepted -/
def cellS (n K U : Nat) (kf : List ((Nat × Nat) × Fin 2)) (L : List Nat) (R : List Src) : Option (Array Str) :=
  let F := (L.map (Fs.ofNat (K * n))).toArray
  let S := R.map fun r => (r, mkS n K U F r)
  if decide (0 < n) && decide (0 < K) && decide (0 < U) && S.all fun x => srcOK n K U F kf L x.1 x.2 then some (S.map fun x => x.2.1).toArray else none
/-! ### Pairs -/
/-- what a pair needs that does not depend on the cells -/
structure Setup where
  P : Plan
  U : Nat
  ku : Nat
  o' : Int
  kx : List PKey
  ky : List PKey
  B : List Bin
def Setup.ok (Z : Setup) (n1 n2 ns : Nat) (V0 V1 : Nat × Nat → Nat) (Kn : Nat → Fin 2 → Fin 2 → Int) : Bool :=
  Z.P.ok && decide (0 < Z.U) && binsOK n1 n2 ns Z.ku (2 ^ Z.P.k) Z.U V0 V1 Kn Z.kx Z.ky Z.B Z.o'
def Setup.x (Z : Setup) (S : Array Str) : XCell := xcell Z.P (jobs Z.B) S
def Setup.y (Z : Setup) (S : Array Str) : YCell := ycell Z.P (jobs Z.B) S
abbrev Tabs := Array Int × Array Int × Array Int × Array Int
def Setup.t (Z : Setup) (X : XCell) (Y : YCell) : Tabs := pairT Z.P cvA Z.o' X Y
/-- the table `t` with lanes of 64 bits, in units `1 / (2 ^ 8 n 4096 ^ 2)` from `o` on, is at least the table `T`, in units `1 / (n U ^ 2)` -/
def leT (n U : Nat) (o : Nat) (T : Array Int) (t : Nat) : Bool :=
  allLt n fun k => decide (gi T k * 4294967296 ≤ (((t >>> (64 * k) % 2 ^ 64 : Nat) : Int) - o) * (U * U))
def le4 (n U o : Nat) (T : Tabs) (t00 t01 t10 t11 : Nat) : Bool := leT n U o T.1 t00 && leT n U o T.2.1 t01 && leT n U o T.2.2.1 t10 && leT n U o T.2.2.2 t11
/-- a table in lanes of 64 bits -/
def packT (n U o : Nat) (T : Array Int) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, k => (o + cdiv (gi T k * 4294967296) (U * U)).toNat % 2 ^ 64
    | f + 1, k => go f k + go f (k + 2 ^ f) <<< (64 * 2 ^ f)
  go (Nat.log2 n) 0
/-- **All pairs of two lists of cells**: `X`, `Y` the stored strings -/
def runPair (Z : Setup) (K : Nat) (kf kf' : List ((Nat × Nat) × Fin 2)) (R R' : List Src) (o : Nat) (L L' : List Nat) (t00 t01 t10 t11 : Nat) : Bool :=
  decide (R.map Src.k = Z.kx) && decide (R'.map Src.k = Z.ky) &&
  match cellS (2 ^ Z.P.k) K Z.U kf L R, cellS (2 ^ Z.P.k) K Z.U kf' L' R' with
  | some S, some S' => let X := Z.x S; let Y := Z.y S'; rangeOK Z.P X Y && le4 (2 ^ Z.P.k) Z.U o (Z.t X Y) t00 t01 t10 t11
  | _, _ => false
/-- the packed tables of a pair (nothing is claimed) -/
def tabsOf (Z : Setup) (K : Nat) (kf kf' : List ((Nat × Nat) × Fin 2)) (R R' : List Src) (o : Nat) (L L' : List Nat) : Nat × Nat × Nat × Nat :=
  match cellS (2 ^ Z.P.k) K Z.U kf L R, cellS (2 ^ Z.P.k) K Z.U kf' L' R' with
  | some S, some S' => let T := Z.t (Z.x S) (Z.y S'); let f := packT (2 ^ Z.P.k) Z.U o; (f T.1, f T.2.1, f T.2.2.1, f T.2.2.2)
  | _, _ => (0, 0, 0, 0)
/-- coefficients rounded down for the strings `kf` (both cells), diagonal form where `D` is there and its coefficient is positive (nothing is claimed) -/
def mkSetup (k U ku n1 n2 ns : Nat) (V0 V1 : Nat × Nat → Nat) (Kn : Nat → Fin 2 → Fin 2 → Int) (kf : List ((Nat × Nat) × Fin 2)) (form : Bool) : Setup × List Src :=
  let at' := fun (i : Nat × Nat) (a : Fin 2) => kf.findIdx fun x => x.1 == i && x.2 == a
  let is := kf.foldl (fun l x => if l.contains x.1 then l else l ++ [x.1]) []
  let (B, R) := is.foldl (fun (B, R) i =>
    let d := at' i 0; let e := at' i 1; let hd := decide (d < kf.length); let he := decide (e < kf.length)
    let c := fun (h : Bool) (z : Int) => if h then (if 0 ≤ z then z * V0 i / ku else z * V1 i / ku) else 0
    let K := Kn (i.1 / ns)
    let cDD := c hd (K 0 0); let cDN := c (hd && he) (K 0 1); let cND := c (hd && he) (K 1 0); let cNN := c he (K 1 1)
    let f := form && hd && he && decide (0 < cDD) && decide (0 ≤ cDN)
    let tn := if f then ((2 * 1024 * cDN + cDD) / (2 * cDD)).toNat else 0
    let d := if hd then d else e; let e := if he then e else d
    (B ++ [⟨i, cDD, cDN, cND, cNN, if f then cDD.toNat else 0, tn, d, e, R.length, d, e, R.length⟩], if f then R ++ [⟨⟨i, 2, tn⟩, d, e⟩] else R))
    ([], (List.range kf.length).map fun j => let x := kf.getD j ((0, 0), 0); ⟨⟨x.1, x.2.val, 0⟩, j, j⟩)
  let r := rest n1 n2 ns ku V0 V1 Kn B
  let ks := R.map Src.k
  (⟨mkPlan k, U, ku, cdiv (2 * r * ((2 ^ k : Nat) * (U * U))) ku, ks, ks, B⟩, R)
/-- `((256 - a) x + a y)`, lanes of 64 bits -/
def ip (a x y : Nat) : Nat := (256 - a) * x + a * y
/-- a cell of a side of a rectangle: from `a / 256` to `b / 256`; stored strings -/
structure Side where
  a : Nat
  b : Nat
  L : List Nat
/-- the transforms of the cells of a side, if their strings are accepted -/
def sideS (Z : Setup) (K : Nat) (kf : List ((Nat × Nat) × Fin 2)) (R : List Src) {α : Type} (f : Array Str → α) : List Side → Option (List (Side × α))
  | [] => some []
  | c :: X => match cellS (2 ^ Z.P.k) K Z.U kf c.L R, sideS Z K kf R f X with
    | some S, some T => some ((c, f S) :: T)
    | _, _ => none
/-- **All pairs of cells of a rectangle** against the table `V` at the corners -/
def runBlock (Z : Setup) (K : Nat) (kf kf' : List ((Nat × Nat) × Fin 2)) (R R' : List Src) (o : Nat) (X Y : List Side) (V00 V01 V10 V11 : Nat) : Bool :=
  decide (R.map Src.k = Z.kx) && decide (R'.map Src.k = Z.ky) &&
  match sideS Z K kf R Z.x X, sideS Z K kf' R' Z.y Y with
  | some X, some Y => X.all fun c => Y.all fun d => rangeOK Z.P c.2 d.2 &&
      let l0 := ip c.1.a V00 V10; let l1 := ip c.1.a V01 V11; let h0 := ip c.1.b V00 V10; let h1 := ip c.1.b V01 V11
      le4 (2 ^ Z.P.k) Z.U o (Z.t c.2 d.2) (ip d.1.a l0 l1) (ip d.1.b l0 l1) (ip d.1.a h0 h1) (ip d.1.b h0 h1)
  | _, _ => false
end SigmaFifteen.Pr
