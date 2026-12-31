import Solutions.Sigma15.OneWt
import Solutions.Sigma15.OneLns
/-! # Sums over the trees, one cell of distances (compiled, no Mathlib) -/
set_option autoImplicit false
namespace SigmaFifteen.One
/-- sums: value and change at `ε = a`, both signs -/
structure Acc where
  A : Nat
  p : Nat
  m : Nat
  cnt : Nat
deriving Inhabited
@[inline] def Acc.add (S : Acc) (W v : Nat) (neg : Bool) (d : Nat) : Acc :=
  -- slope of the arc is `-sigma * xr`
  if neg then ⟨S.A + (W * v / 16777216 + 1) + 1, S.p + W * d / 16777216, S.m, S.cnt + 1⟩ else ⟨S.A + (W * v / 16777216 + 1) + 1, S.p, S.m + W * d / 16777216, S.cnt + 1⟩
@[inline] def Acc.sub (S : Acc) (W v : Nat) (neg : Bool) (d : Nat) : Acc :=
  if neg then ⟨S.A + (W * v / 16777216 - 1), S.p + W * d / 16777216, S.m, S.cnt + 1⟩ else ⟨S.A + (W * v / 16777216 - 1), S.p, S.m + W * d / 16777216, S.cnt + 1⟩

/-! ### Trees -/
structure Par where
  T : Tab
  /-- the tree of the strip for `l ≠ 0` (`stripOK`) or of everything -/
  t : Tree
  C : Cel
  tau : Nat
  tauL : Nat
  lev : Nat

/-- disks of `N`: upper bounds. -/
def recN (P : Par) (L1 L2 nl : Nat) : Nat → Nat → Nat → Nat → Nat → Acc → Acc
  | 0, _, _, _, _, S => S
  | fuel + 1, k, m, i, j, S =>
    let n := P.t.node k m i j
    if n.W = 0 then S else
    let N := dist2 n L1 L2 nl
    let R := isq N
    if empt P.C R n.rho n.mh then ⟨S.A, S.p, S.m, S.cnt + 1⟩ else
    let M := model P.C n L1 L2 N R
    if 1073741824 + M.V + M.Q ≤ M.X then ⟨S.A, S.p, S.m, S.cnt + 1⟩ else
    let v := upLine P.T M n.dc
    if fuel = 0 then S.add n.W v.1 M.neg v.2 else
    let h := acosEst M.X
    let x := M.X.toUInt64.toFloat / f1073741824_0
    let q := max f0_001 (f1_0 - x * x)
    let vv := M.V.toUInt64.toFloat / f1073741824_0
    let vf := v.1.toUInt64.toFloat
    let e := vf - h.toUInt64.toFloat + min vf (vv * vv / f6_0 / (q * Float.sqrt q) * f4101417503_0)
    if n.W.toUInt64.toFloat * e ≤ P.tau.toUInt64.toFloat then S.add n.W v.1 M.neg v.2 else
    recN P L1 L2 nl fuel (k + 1) (2 * m) (2 * i + 1) (2 * j + 1) (recN P L1 L2 nl fuel (k + 1) (2 * m) (2 * i + 1) (2 * j)
      (recN P L1 L2 nl fuel (k + 1) (2 * m) (2 * i) (2 * j + 1) (recN P L1 L2 nl fuel (k + 1) (2 * m) (2 * i) (2 * j) S)))

structure ParM where
  T : Tab
  t : Array (Array MNode)
  C : Cel
  tau : Nat

def recM (P : ParM) (L1 L2 nl : Nat) : Nat → Nat → Nat → Acc → Acc
  | 0, _, _, S => S
  | fuel + 1, k, i, S =>
    let n := (P.t[k]!)[i]!
    if n.W = 0 then S else
    let R := isq (distM n L1 L2 nl)
    if empt P.C R n.rho (33554432) then ⟨S.A, S.p, S.m, S.cnt + 1⟩ else
    let M := modelM P.C n L1 L2 (distM n L1 L2 nl) R
    if 1073741824 + M.V + M.Q ≤ M.X then ⟨S.A, S.p, S.m, S.cnt + 1⟩ else
    let v := loLine P.T M n.dc
    if fuel = 0 then S.sub n.W v.1 M.neg v.2 else
    let h := acosEst (if v.1 = 0 then M.X - M.V - M.Q else M.X)
    if n.W * (h - v.1) ≤ P.tau then S.sub n.W v.1 M.neg v.2 else
    recM P L1 L2 nl fuel (k + 1) (2 * i + 1) (recM P L1 L2 nl fuel (k + 1) (2 * i) S)

/-- overlaps of the arcs of `l` and `l' = l + δ`: lower bounds of twice the measure -/
def recL (P : Par) (L1 L2 nl L1' L2' nl' d1p d1m d2 : Nat) : Nat → Nat → Nat → Nat → Nat → Acc → Acc
  | 0, _, _, _, _, S => S
  | fuel + 1, k, m, i, j, S =>
    let n := P.t.node k m i j
    if n.W = 0 then S else
    let N := dist2 n L1 L2 nl
    let R := isq N
    let S1 : Acc := ⟨S.A, S.p, S.m, S.cnt + 1⟩
    if empt P.C R n.rho n.mh then S1 else
    let N' := dist2 n L1' L2' nl'
    let R' := isq N'
    if empt P.C R' n.rho n.mh then S1 else
    let M := model P.C n L1 L2 N R
    if 1073741824 + M.V + M.Q ≤ M.X then S1 else
    let M' := model P.C n L1' L2' N' R'
    if 1073741824 + M'.V + M'.Q ≤ M'.X then S1 else
    let r := lens P.T n L1 L2 d1p d1m d2 N N' R R' M M'
    if r.hi = 0 then S1 else
    if fuel = 0 || (n.W * (r.est - r.v) ≤ P.tauL) then S.sub (n.W - 1) r.v r.neg r.d else
    recL P L1 L2 nl L1' L2' nl' d1p d1m d2 fuel (k + 1) (2 * m) (2 * i + 1) (2 * j + 1) (recL P L1 L2 nl L1' L2' nl' d1p d1m d2 fuel (k + 1) (2 * m) (2 * i + 1) (2 * j)
      (recL P L1 L2 nl L1' L2' nl' d1p d1m d2 fuel (k + 1) (2 * m) (2 * i) (2 * j + 1) (recL P L1 L2 nl L1' L2' nl' d1p d1m d2 fuel (k + 1) (2 * m) (2 * i) (2 * j) S)))

/-- The cell that begins at 0: `r ≤ rc + a`, every arc of `N` at most one half -/
def recZ (P : Par) (L1 L2 nl : Nat) : Nat → Nat → Nat → Nat → Nat → Acc → Acc
  | 0, _, _, _, _, S => S
  | fuel + 1, k, m, i, j, S =>
    let n := P.t.node k m i j
    if n.W = 0 then S else
    let N := dist2 n L1 L2 nl
    let R := isq N
    if empt P.C R n.rho n.mh || (nl ≠ 0 && (77500000 + (P.C.rc + P.C.a)) * (P.C.rc + P.C.a) + 67108864 * (n.lam + n.el) ≤ 2 * p50) then ⟨S.A, S.p, S.m, S.cnt + 1⟩ else
    if fuel = 0 || nl = 0 then S.add n.W cHalf false 0 else
    recZ P L1 L2 nl fuel (k + 1) (2 * m) (2 * i + 1) (2 * j + 1) (recZ P L1 L2 nl fuel (k + 1) (2 * m) (2 * i + 1) (2 * j)
      (recZ P L1 L2 nl fuel (k + 1) (2 * m) (2 * i) (2 * j + 1) (recZ P L1 L2 nl fuel (k + 1) (2 * m) (2 * i) (2 * j) S)))

/-! ### One cell of distances -/
def roots (f : Nat → Nat → Acc → Acc) (S : Acc) : Acc := (List.range 16).foldl (fun S i => (List.range 4).foldl (fun S j => f i j S) S) S
/-- `|l|^2` for `l = (L1 - 256, L2 - 256)` -/
@[inline] def nsqL (L1 L2 : Nat) : Nat := dist L1 256 * dist L1 256 + 3 * (dist L2 256 * dist L2 256)
/-- distance so large or so small that no arc is possible: `|y| ≤ 1.1548` -/
@[inline] def far (C : Cel) (nl : Nat) : Bool :=
  (C.rc + C.a + 77500000) * (C.rc + C.a + 77500000) ≤ nl * p50 || (77500000 + C.a ≤ C.rc && nl * p50 ≤ (C.rc - C.a - 77500000) * (C.rc - C.a - 77500000))
def Jm : Nat := 36
/-- lattice point number `(i, j)`, `i, j < 2 Jm + 1` -/
@[inline] def lat (i j : Nat) : Nat × Nat := (2 * i + j + 256 - 3 * Jm, j + 256 - Jm)
def overL (f : Nat → Nat → Acc → Acc) (S : Acc) : Acc := (List.range (2 * Jm + 1)).foldl (fun S i => (List.range (2 * Jm + 1)).foldl (fun S j => f i j S) S) S

/-- `l ≠ 0` has no arc for `λ ≤ 1 - δ`, `δ = (9/64)/2^s`: `4 δ ≥ 2 |y| r + r^2`, `|y| ≤ 1.1548` -/
def stripOK (C : Cel) (s : Nat) : Bool := s = 0 || ((77500000 + C.rc + C.a) * (C.rc + C.a) * 2 ^ s ≤ 633318697598976)
/-- `N`: `P0` for `l = 0`, `P` for the others -/
def cellNsum (P0 P : Par) : Acc := overL (fun i j S =>
  let l := lat i j; let nl := nsqL l.1 l.2
  if far P.C nl then S else
  if nl = 0 then roots (fun a b S => recN P0 l.1 l.2 nl (P0.lev + 1) 0 4 a b S) S else
  roots (fun a b S => recN P l.1 l.2 nl (P.lev + 1) 0 4 a b S) S) ⟨0, 0, 0, 0⟩
/-- `l = 0` in `M`: `x = r/2` for all directions -/
def zeroM (T : Tab) (C : Cel) : Nat × Nat :=
  let M : Mdl := ⟨C.rc * 16, C.a * 16, 0, false, C.a * 16, 0, 0, 0⟩
  if 33554432 < C.rc + C.a then (0, 0) else loLine T M 0
/-- `W0`: the sum of the weights of the roots -/
def cellMsum (P : ParM) (levM W0 : Nat) : Acc := overL (fun i j S =>
  let l := lat i j; let nl := nsqL l.1 l.2
  if far P.C nl then S else
  if nl = 0 && (zeroM P.T P.C).1 ≠ 0 then let v := zeroM P.T P.C; S.sub W0 v.1 false v.2 else
  (List.range 16).foldl (fun S a => recM P l.1 l.2 nl (levM + 1) 0 a S) S) ⟨0, 0, 0, 0⟩
def cellLsum (P : Par) : Acc := overL (fun i j S =>
  let l := lat i j; let nl := nsqL l.1 l.2
  if far P.C nl then S else
  let g := fun (d1p d1m d2 : Nat) (S : Acc) =>
    let l' := (l.1 + d1p - d1m, l.2 + d2); let nl' := nsqL l'.1 l'.2
    if far P.C nl' then S else roots (fun a b S => recL P l.1 l.2 nl l'.1 l'.2 nl' d1p d1m d2 (P.lev + 1) 0 4 a b S) S
  g 0 1 1 (g 1 0 1 (g 2 0 0 S))) ⟨0, 0, 0, 0⟩
/-- everything that does not depend on the cell -/
structure Env where
  T : Tab
  /-- the tree of all boxes, its depth -/
  t : Tree
  lev : Nat
  /-- the tree of the strip, its number, its depth -/
  ts : Tree
  s : Nat
  levS : Nat
  /-- the tree of `M`, its depth, the sum of its weights -/
  tm : Array (Array MNode)
  levM : Nat
  W0 : Nat
  /-- the constant, `2^-40` -/
  cc : Nat
/-- tolerances of `N`, `L`, `M`; no influence on soundness -/
structure Tol where
  n : Nat
  l : Nat
  m : Nat
/-- **The bound**: `-Sterm(r) ≤ (A + B (r - rc)/a) / 2^57` for `|r - rc| ≤ a`, given `A, B`; nothing if the strip is too narrow.  Units: arcs `1/(3·2^32)`, sums of weights `2^-26`; `L` counts twice. -/
def Env.cell (E : Env) (τ : Tol) (rc a : Nat) : Option (Int × Int) :=
  let C := mkCel rc a
  if !stripOK C E.s || a = 0 || 16777216 < a || rc < a || 2013265920 < rc + a then none else
  let P0 : Par := ⟨E.T, E.t, C, τ.n, τ.l, E.lev⟩
  let P : Par := ⟨E.T, E.ts, C, τ.n, τ.l, E.levS⟩
  if rc = a then
    let N := overL (fun i j S =>
      let l := lat i j; let nl := nsqL l.1 l.2
      let Q := if nl = 0 then P0 else P
      if far C nl then S else roots (fun a b S => recZ Q l.1 l.2 nl (Q.lev + 1) 0 4 a b S) S) ⟨0, 0, 0, 0⟩
    let v := zeroM E.T C
    let M := E.W0 * (v.1 - v.2) / 16777216 - 1
    some (2 * (N.A : Int) - 2 * (M : Int) - 1572864 * (E.cc : Int), 0)
  else if rc < 8 * a then none else
  let N := cellNsum P0 P
  let L := cellLsum P
  let M := cellMsum ⟨E.T, E.tm, C, τ.m⟩ E.levM E.W0
  some (2 * (N.A : Int) - L.A - 2 * (M.A : Int) - 1572864 * (E.cc : Int),
    2 * ((N.p : Int) - N.m) - ((L.p : Int) - L.m) - 2 * ((M.p : Int) - M.m))
def mkEnv (lev s levS levM : Nat) : Env :=
  let t := Task.spawn fun _ => mkTree 0 lev
  let u := Task.spawn fun _ => if s = 0 then #[] else mkTree s levS
  let m := Task.spawn fun _ => (levelsM levM (leavesM levM) #[]).reverse
  let c := mkC 1
  { T := mkTab, t := t.get, lev := lev, ts := if s = 0 then t.get else u.get, s := s, levS := if s = 0 then lev else levS,
    tm := m.get, levM := levM, W0 := m.get[0]!.foldl (fun s n => s + n.W) 0, cc := c }

/-! ### Runs of cells -/
/-- unit of the stored values: `S = s / 2^25 · κ` -/
def sU : Int := 4294967296
/-- the values `s0, s1` at the ends of the cell are high enough, for one of the tolerances (tried in order; divided by the whole part of `r`) -/
def Env.okC (E : Env) (τs : List Tol) (rc a : Nat) (s0 s1 : Int) : Bool :=
  let k := max 1 (rc / 33554432)
  τs.any fun τ => match E.cell ⟨τ.n / k, τ.l / k, τ.m / k⟩ rc a with
    | none => false
    | some (A, B) => A - B ≤ s0 * sU && A + B ≤ s1 * sU
/-- cells `[b + 2 a i, b + 2 a (i + 1)]` against the values `s` at their ends, in parallel -/
def Env.okRun (E : Env) (τs : List Tol) (a b : Nat) (s : Array Int) : Bool :=
  let ts := (List.range (s.size - 1)).map fun i => Task.spawn fun _ => E.okC τs (b + 2 * a * i + a) a s[i]! s[i + 1]!
  ts.all fun t => t.get

end SigmaFifteen.One
