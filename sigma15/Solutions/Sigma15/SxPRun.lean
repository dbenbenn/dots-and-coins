import Solutions.Sigma15.SxPMrg
import Solutions.Sigma15.PrRun
import Solutions.Sigma15.PrLane
/-!
# The compiled checker for pairs with computed strings, and the cap (no Mathlib)

A cell of distances is given by itself (its strings are computed, `SxPStr`) or with stored strings (`Pr.Fs.ofNat`; needed next to the distance `0`).
-/
set_option autoImplicit false
namespace SigmaFifteen.Sx
open Pr (tab gi Fs Str Src Setup PKey cdiv sumLt allLt digOK formOK mkS XCell YCell Tabs ip)
/-- a cell with its stored strings, if any -/
structure Cl where
  C : Num.Cell
  st : Option (List Nat)
/-- strings on `N` tiles in the order of `keysB B`; by default the program `strC` without halved pieces -/
def fineS (tab : Nat) (tb : Tb) (N : Nat) (B : List (Bb × Bool)) (c : Cl) (o : Opt := {}) : Option (Array Fs) :=
  match c.st with
  | some L => if L.all fun x => decide (x < 2 ^ (64 * N)) then some (L.map (Fs.ofNat N)).toArray else none
  | none => if o.k = 1 ∧ o.dm = 0 then strC tab tb N c.C B else strCK o tab tb N c.C B
def srcF (n K U : Nat) (F : Array Fs) (kf : List ((Nat × Nat) × Fin 2)) (r : Src) (s : Str × Array Int × Array Int) : Bool :=
  let F0 := F.getD r.fd ⟨#[], #[], #[], #[]⟩
  let ok := fun (j : Nat) (a : Fin 2) => decide (kf[j]? = some (r.k.i, a))
  if r.k.kind = 2 then ok r.fd 0 && ok r.fn 1 && formOK n K 4096 U F0 (F.getD r.fn ⟨#[], #[], #[], #[]⟩) r.k.tn s.1
  else (decide (r.k.kind = 0) && ok r.fd 0 || decide (r.k.kind = 1) && ok r.fd 1) && digOK n K 4096 U F0 s.2.1 s.2.2 s.1
/-- the strings of the bound from the fine strings `F`, if all of them are accepted -/
def cellF (n K U : Nat) (kf : List ((Nat × Nat) × Fin 2)) (F : Array Fs) (R : List Src) : Option (Array Str) :=
  let S := R.map fun r => (r, mkS n K U F r)
  if decide (0 < n) && decide (0 < K) && decide (0 < U) && S.all fun x => srcF n K U F kf x.1 x.2 then some (S.map fun x => x.2.1).toArray else none

/-! ### The cap -/
/-- bound of the sum of the digits at the end `e` of the cell, units `1 / 4096`; without a string all of them are `1` -/
def sumS (N : Nat) (F : Array Fs) (kf : List ((Nat × Nat) × Fin 2)) (e : Bool) (i : Nat × Nat) (a : Fin 2) : Int :=
  match F[kf.findIdx fun x => x.1 == i && x.2 == a]? with
  | some f => sumLt N fun j => gi (if e then f.m1 else f.m0) j + gi f.rs j
  | none => 4096 * N
/-- twice the negative coefficients of the string `a` of the first partner -/
def negK (Kn : Nat → Fin 2 → Fin 2 → Int) (l : Nat) (a : Fin 2) : Int := 2 * (max (-(Kn l a 0)) 0 + max (-(Kn l a 1)) 0)
/-- the cap at the end `e` of the cell of the first partner, in units of the tables -/
def capS (n1 n2 ns ku : Nat) (V1 : Nat × Nat → Nat) (Kn : Nat → Fin 2 → Fin 2 → Int) (n K U : Nat) (F : Array Fs) (kf : List ((Nat × Nat) × Fin 2)) (e : Bool) : Int :=
  let t := sumLt n1 fun l => sumLt n2 fun j => V1 (l, j) * (sumLt 2 fun a => let a := Fin.ofNat 2 a
    let w := negK Kn (l / ns) a; if w = 0 then 0 else w * sumS (K * n) F kf e (l, j) a)
  cdiv (t * (U * U)) (ku * (4096 * K))
/-- entry `k` of a packed table is at least `x`, units as in `Pr.leT` -/
@[inline] def geT (U o : Nat) (t k : Nat) (x : Int) : Bool := decide (x * 4294967296 ≤ (((t >>> (64 * k) % 2 ^ 64 : Nat) : Int) - o) * (U * U))
/-- **the four packed tables are above the bound**: between any two neighboring angles above the tables `T`, or above the caps `c0`, `c1` -/
def leC (n U o : Nat) (T : Tabs) (c0 c1 : Int) (t00 t01 t10 t11 : Nat) : Bool :=
  let A := tab n fun k => geT U o t00 k (gi T.1 k) && geT U o t01 k (gi T.2.1 k) && geT U o t10 k (gi T.2.2.1 k) && geT U o t11 k (gi T.2.2.2 k)
  let B := tab n fun k => geT U o t00 k c0 && geT U o t01 k c0 && geT U o t10 k c1 && geT U o t11 k c1
  allLt n fun k => A.getD k false && A.getD ((k + 1) % n) false || B.getD k false && B.getD ((k + 1) % n) false

/-! faster code for `leC`: lanes split once, the caps only where the products fail -/
theorem tabGo_congr {α : Type} {f g : Nat → α} : ∀ (k i : Nat) (a : Array α), (∀ j, i ≤ j → j < i + k → f j = g j) → Pr.tabGo f k i a = Pr.tabGo g k i a
  | 0, _, _, _ => rfl
  | k + 1, i, a, h => by
    unfold Pr.tabGo
    rw [h i (Nat.le_refl i) (by omega)]
    exact tabGo_congr k (i + 1) _ fun j h1 h2 => h j (by omega) (by omega)
theorem tab_congr {α : Type} {n : Nat} {f g : Nat → α} (h : ∀ j, j < n → f j = g j) : tab n f = tab n g := tabGo_congr n 0 _ fun j _ h2 => h j (by omega)
theorem allGo_congr {f g : Nat → Bool} : ∀ (k i : Nat), (∀ j, i ≤ j → j < i + k → f j = g j) → Pr.allGo f k i = Pr.allGo g k i
  | 0, _, _ => rfl
  | k + 1, i, h => by
    unfold Pr.allGo
    rw [h i (Nat.le_refl i) (by omega), allGo_congr k (i + 1) fun j h1 h2 => h j (by omega) (by omega)]
theorem tabGo_get {α : Type} (f : Nat → α) (d : α) : ∀ (k i : Nat) (a : Array α) (j : Nat), a.size = i → j < i + k → (∀ m, m < i → a.getD m d = f m) → (Pr.tabGo f k i a).getD j d = f j
  | 0, i, a, j, _, h2, h3 => h3 j (by omega)
  | k + 1, i, a, j, h1, h2, h3 => by
    unfold Pr.tabGo
    refine tabGo_get f d k (i + 1) _ j (by simp [h1]) (by omega) fun m hm => ?_
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
    split
    · rename_i e; subst e; simp [h1]
    · rw [← Array.getD_eq_getD_getElem?]; exact h3 m (by omega)
theorem tab_get {α : Type} {n : Nat} (f : Nat → α) (d : α) {j : Nat} (h : j < n) : (tab n f).getD j d = f j :=
  tabGo_get f d n 0 _ j rfl (by omega) fun m hm => by omega
@[inline] def geL (U o x0 : Nat) (x : Int) : Bool := decide (x * 4294967296 ≤ ((x0 : Int) - o) * (U * U))
def leCF (n U o : Nat) (T : Tabs) (c0 c1 : Int) (t00 t01 t10 t11 : Nat) : Bool :=
  let s := fun t => Pr.spl 64 n t (Array.emptyWithCapacity n); let s00 := s t00; let s01 := s t01; let s10 := s t10; let s11 := s t11
  let A := tab n fun k => geL U o (s00.getD k 0) (gi T.1 k) && geL U o (s01.getD k 0) (gi T.2.1 k) && geL U o (s10.getD k 0) (gi T.2.2.1 k) && geL U o (s11.getD k 0) (gi T.2.2.2 k)
  let b := fun k => geL U o (s00.getD k 0) c0 && geL U o (s01.getD k 0) c0 && geL U o (s10.getD k 0) c1 && geL U o (s11.getD k 0) c1
  allLt n fun k => A.getD k false && A.getD ((k + 1) % n) false || b k && b ((k + 1) % n)
@[csimp] theorem leC_eqF : @leC = @leCF := by
  funext n U o T c0 c1 t00 t01 t10 t11
  have g : ∀ t k x, k < n → geT U o t k x = geL U o ((Pr.spl 64 n t (Array.emptyWithCapacity n)).getD k 0) x := fun t k x h => by rw [Pr.spl_get h]; rfl
  unfold leC leCF
  refine allGo_congr n 0 fun k _ hk => ?_
  have hk : k < n := by omega
  have hk' : (k + 1) % n < n := Nat.mod_lt _ (by omega)
  dsimp only
  rw [tab_get _ _ hk, tab_get _ _ hk', tab_get _ _ hk, tab_get _ _ hk', tab_get _ _ hk, tab_get _ _ hk']
  simp only [g _ _ _ hk, g _ _ _ hk']

/-! ### Pairs and rectangles -/
/-- what a run needs besides the setup: table of angles, grid, bins with their pieces for both partners, sources of the strings, how the strings are computed for both partners -/
structure Env where
  tab : Nat
  n1 : Nat
  n2 : Nat
  ns : Nat
  V1 : Nat × Nat → Nat
  Kn : Nat → Fin 2 → Fin 2 → Int
  K : Nat
  B : List (Bb × Bool)
  B' : List (Bb × Bool)
  R : List Src
  R' : List Src
  oX : Opt := {}
  oY : Opt := {}
def cellX (Z : Setup) (E : Env) (tb : Tb) (c : Cl) : Option (XCell × Int × Int) :=
  let n := 2 ^ Z.P.k
  match fineS E.tab tb (E.K * n) E.B c E.oX with
  | none => none
  | some F => match cellF n E.K Z.U (keysB E.B) F E.R with
    | none => none
    | some S => some (Z.x S, capS E.n1 E.n2 E.ns Z.ku E.V1 E.Kn n E.K Z.U F (keysB E.B) false, capS E.n1 E.n2 E.ns Z.ku E.V1 E.Kn n E.K Z.U F (keysB E.B) true)
def cellY (Z : Setup) (E : Env) (tb : Tb) (c : Cl) : Option YCell :=
  let n := 2 ^ Z.P.k
  match fineS E.tab tb (E.K * n) E.B' c E.oY with
  | none => none
  | some F => match cellF n E.K Z.U (keysB E.B') F E.R' with
    | none => none
    | some S => some (Z.y S)
def envOK (Z : Setup) (E : Env) : Bool := decide (E.R.map Src.k = Z.kx) && decide (E.R'.map Src.k = Z.ky)
/-- **One pair of cells** against its tables at the corners -/
def runPairC (Z : Setup) (E : Env) (o : Nat) (c c' : Cl) (t00 t01 t10 t11 : Nat) : Bool :=
  let tb := Tb.of E.tab
  envOK Z E && match cellX Z E tb c, cellY Z E tb c' with
  | some (X, c0, c1), some Y => Pr.rangeOK Z.P X Y && leC (2 ^ Z.P.k) Z.U o (Z.t X Y) c0 c1 t00 t01 t10 t11
  | _, _ => false
/-- packed tables of a pair (nothing is claimed) -/
def tabsC (Z : Setup) (E : Env) (o : Nat) (c c' : Cl) : Nat × Nat × Nat × Nat :=
  let tb := Tb.of E.tab
  match cellX Z E tb c, cellY Z E tb c' with
  | some (X, _, _), some Y => let T := Z.t X Y; let f := Pr.packT (2 ^ Z.P.k) Z.U o; (f T.1, f T.2.1, f T.2.2.1, f T.2.2.2)
  | _, _ => (0, 0, 0, 0)
/-- a cell of a side of a rectangle, from `a / 256` to `b / 256` -/
structure SideC where
  a : Nat
  b : Nat
  c : Cl
def sideC {α : Type} (f : Cl → Option α) : List SideC → Option (List (SideC × α))
  | [] => some []
  | s :: X => match f s.c with
    | none => none
    | some x => match sideC f X with
      | none => none
      | some T => some ((s, x) :: T)
/-- all pairs of the computed cells of two sides against the table `V` at the corners -/
def rectOK (Z : Setup) (o : Nat) (X : List (SideC × XCell × Int × Int)) (Y : List (SideC × YCell)) (V00 V01 V10 V11 : Nat) : Bool :=
  X.all fun c => Y.all fun d => Pr.rangeOK Z.P c.2.1 d.2 &&
    let l0 := ip c.1.a V00 V10; let l1 := ip c.1.a V01 V11; let h0 := ip c.1.b V00 V10; let h1 := ip c.1.b V01 V11
    leC (2 ^ Z.P.k) Z.U o (Z.t c.2.1 d.2) c.2.2.1 c.2.2.2 (ip d.1.a l0 l1) (ip d.1.b l0 l1) (ip d.1.a h0 h1) (ip d.1.b h0 h1)
/-- **All pairs of cells of a rectangle** against the table `V` at the corners; every cell is computed once -/
def runBlockC (Z : Setup) (E : Env) (o : Nat) (X Y : List SideC) (V00 V01 V10 V11 : Nat) : Bool :=
  let tb := Tb.of E.tab
  envOK Z E && match sideC (cellX Z E tb) X, sideC (cellY Z E tb) Y with
  | some X, some Y => rectOK Z o X Y V00 V01 V10 V11
  | _, _ => false
def sidesC {α : Type} (f : Cl → Option α) : List (List SideC) → Option (List (List (SideC × α)))
  | [] => some []
  | s :: X => match sideC f s with
    | none => none
    | some x => match sidesC f X with
      | none => none
      | some T => some (x :: T)
/-- a rectangle: numbers of its sides, table at the corners -/
structure RectC where
  i : Nat
  j : Nat
  V00 : Nat
  V01 : Nat
  V10 : Nat
  V11 : Nat
/-- **Many rectangles**: the cells of every side are computed once for all rectangles -/
def runManyC (Z : Setup) (E : Env) (o : Nat) (XS YS : List (List SideC)) (J : List RectC) : Bool :=
  let tb := Tb.of E.tab
  envOK Z E && match sidesC (cellX Z E tb) XS, sidesC (cellY Z E tb) YS with
  | some A, some B =>
    let A := A.toArray; let B := B.toArray
    J.all fun r => match A[r.i]?, B[r.j]? with
    | some X, some Y => rectOK Z o X Y r.V00 r.V01 r.V10 r.V11
    | _, _ => false
  | _, _ => false
end SigmaFifteen.Sx
