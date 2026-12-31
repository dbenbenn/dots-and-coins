import Solutions.Sigma15.OneInt
import Solutions.Sigma15.OneCell
/-!
# The one-partner bound by arcs: what the parts of the program have to satisfy
The program is `OneLine, OneMod, OneLns, OneWt, OneCell` (no Mathlib). Each part has its proofs in a file of its own against the predicates here;
`OneCellP` puts them together.  `sc = 2^30`, `sq = 2^25`; arcs `h/π` are counted in units `1/ha`.
-/
set_option autoImplicit false
open MeasureTheory SigmaFourteen Finset
namespace SigmaFifteen.One
open SigmaFifteen SigmaFifteen.OneArc
noncomputable section
/-- unit of arcs -/
def ha : ℝ := 3 * 2 ^ 32
/-- angle number `k` of the table -/
def th (k : ℕ) : ℝ := Real.pi * k / (2 * NT)
/-- `2^14 ha / (2^30 π sin θ_k)`: the slope of the tangent in the units of the program -/
def tsl (k : ℕ) : ℝ := 12 * 2 ^ 14 / (Real.pi * Real.sin (th k))

/-- the table is right (part A: `mkTab_ok : TabOK mkTab`) -/
structure TabOK (T : Tab) : Prop where
  cl : ∀ k ≤ NT, (T.cl[k]! : ℝ) ≤ 2 ^ 30 * Real.cos (th k)
  cu : ∀ k ≤ NT, 2 ^ 30 * Real.cos (th k) ≤ T.cu[k]!
  gap : ∀ k ≤ NT, T.cu[k]! ≤ T.cl[k]! + 2
  sg_lo : ∀ k ≤ NT, 0 < k → tsl k ≤ T.sg[k]!
  sg_hi : ∀ k ≤ NT, 0 < k → (T.sg[k]! : ℝ) ≤ tsl k * (1 + 1 / 2 ^ 30) + 2
  z : ∀ k < NT, 0 < k → (T.z[k]! : ℝ) ≤ 2 ^ 30 * (Real.cos (th k) + th k * Real.sin (th k))

/-- `F ε p ≤` an affine function on `[-1, 1] × S` whose value at each point near `c` (each coordinate up to `dc 2^-25`) is at most `v + d ε`.
`p` is a point `y` of a box, or `(w, 0)` for a box of directions; `c` the point used by the program, the centroid is near to it. -/
def AffUp (S : Set PQ) (c : PQ) (dc : ℕ) (F : ℝ → PQ → ℝ) (v d : ℝ) : Prop :=
  ∃ k t g₁ g₂ : ℝ, (∀ ε ∈ Set.Icc (-1 : ℝ) 1, ∀ p ∈ S, F ε p ≤ k + t * ε + g₁ * (p.1 - c.1) + g₂ * (p.2 - c.2)) ∧
    ∀ e₁ e₂ : ℝ, |e₁| ≤ (dc : ℝ) / 2 ^ 25 → |e₂| ≤ (dc : ℝ) / 2 ^ 25 → k + |t - d| + g₁ * e₁ + g₂ * e₂ ≤ v
/-- the same from below -/
def AffLo (S : Set PQ) (c : PQ) (dc : ℕ) (F : ℝ → PQ → ℝ) (v d : ℝ) : Prop :=
  ∃ k t g₁ g₂ : ℝ, (∀ ε ∈ Set.Icc (-1 : ℝ) 1, ∀ p ∈ S, k + t * ε + g₁ * (p.1 - c.1) + g₂ * (p.2 - c.2) ≤ F ε p) ∧
    ∀ e₁ e₂ : ℝ, |e₁| ≤ (dc : ℝ) / 2 ^ 25 → |e₂| ≤ (dc : ℝ) / 2 ^ 25 → v ≤ k - |t - d| + g₁ * e₁ + g₂ * e₂
/-- a change with its sign: the arc falls when `x` rises -/
def sgn (neg : Bool) (d : ℕ) : ℝ := if neg then d else -d

/-- `x ε p` (a cosine) follows the affine model `M` on `[-1, 1] × S` -/
structure MdlOK (M : Mdl) (S : Set PQ) (c : PQ) (x : ℝ → PQ → ℝ) : Prop where
  ex : ∃ t G₁ G₂ : ℝ, |t + sgn M.neg M.sl| ≤ 1 ∧ |G₁| + |G₂| ≤ (M.gb : ℝ) / 2 ^ 25 ∧
    ∀ ε ∈ Set.Icc (-1 : ℝ) 1, ∀ p ∈ S, |t * ε + 2 ^ 30 * (G₁ * (p.1 - c.1) + G₂ * (p.2 - c.2))| ≤ (M.V : ℝ) ∧
      |2 ^ 30 * x ε p - (M.X + (t * ε + 2 ^ 30 * (G₁ * (p.1 - c.1) + G₂ * (p.2 - c.2))))| ≤ (M.Q : ℝ)
/-- the arc of a cosine in the units of the program -/
def arcU (x : ℝ) : ℝ := ha * (Real.arccos x / Real.pi)

/-! ## Statements of part A (`OneLineP`)
`mkTab_ok : TabOK mkTab` (the table is found by the kernel-free recursion; bound its error by `UV.table`; no evaluation needed)
`upLine_ok : TabOK T → MdlOK M S c x → (∀ ε p, 0 ≤ x ε p on the domain) → AffUp S c dc (fun ε p => arcU (x ε p)) (upLine T M dc).1 (sgn M.neg (upLine T M dc).2)`
`loLine_ok : ... → (loLine T M dc).1 ≠ 0 → AffLo S c dc (fun ε p => arcU (x ε p)) (loLine T M dc).1 (sgn M.neg (loLine T M dc).2) ∧ (loLine T M dc).2 ≤ (loLine T M dc).1`
`idxUp_ok`, `idxLo_ok`: `x ≤ X`-forms for part C; `isq_ok : isq n = Nat.sqrt n`. -/

/-- The center `ŷ` used by the program. -/
def Node.cen (n : Node) : PQ := (n.lam / 2 ^ 25, n.lam * n.wv / 2 ^ 50)
/-- the parallelogram of a node -/
def Node.box (n : Node) : Set PQ := {y | |y.1 - n.cen.1| ≤ (n.el : ℝ) / 2 ^ 25 ∧ |y.2 - n.cen.2 - n.wv / 2 ^ 25 * (y.1 - n.cen.1)| ≤ (n.f : ℝ) / 2 ^ 25}
/-- sizes of a node: what part B may use and part D has to provide (for nodes with `W ≠ 0`) -/
structure NodeOK (n : Node) : Prop where
  lam_le : n.lam ≤ 2 ^ 25
  lam_ge : 55 * 2 ^ 19 ≤ n.lam
  wv_le : 3 * n.wv ≤ 2 ^ 25
  rho : ∀ y ∈ n.box, √(nsq (y - n.cen)) ≤ (n.rho : ℝ) / 2 ^ 25
  rho_le : n.rho ≤ 2 ^ 22
  mh : ∀ y ∈ n.box, √(nsq y) ≤ (n.mh : ℝ) / 2 ^ 25
  m2_le : (n.m2 : ℝ) / 2 ^ 50 ≤ nsq n.cen
  m2_ge : nsq n.cen ≤ (n.m2 + 4 : ℝ) / 2 ^ 50
  mu_le : (n.mu : ℝ) / 2 ^ 25 ≤ n.cen.1 * (1 + 3 * (n.wv / 2 ^ 25) ^ 2)
  mu_ge : n.cen.1 * (1 + 3 * (n.wv / 2 ^ 25) ^ 2) ≤ (n.mu + 4 : ℝ) / 2 ^ 25
  dc : n.dc = 3
/-- a direction `(1, w)/√(1+3w²)` -/
def dirw (w : ℝ) : PQ := ((√(1 + 3 * w ^ 2))⁻¹, w * (√(1 + 3 * w ^ 2))⁻¹)
/-- the points `(w, 0)` of a box of directions -/
def MNode.box (n : MNode) : Set PQ := {p | p.2 = 0 ∧ |p.1 - n.wv / 2 ^ 25| ≤ (n.el : ℝ) / 2 ^ 25 ∧ 0 ≤ p.1 ∧ p.1 ≤ 1 / 3}
def MNode.cen (n : MNode) : PQ := (n.wv / 2 ^ 25, 0)
/-- sizes of a box of directions -/
structure MNodeOK (n : MNode) : Prop where
  wv_le : 3 * n.wv ≤ 2 ^ 25
  el_le : n.el ≤ 2 ^ 21
  rho_le : n.rho ≤ 2 ^ 22
  U1 : |(n.U1 : ℝ) / 2 ^ 50 - (dirw (n.wv / 2 ^ 25)).1| ≤ 2 / 2 ^ 50
  U2 : |(n.U2 : ℝ) / 2 ^ 50 - (dirw (n.wv / 2 ^ 25)).2| ≤ 2 / 2 ^ 50
  ze_pos : 1 ≤ n.ze
  ze : 7 * (n.el / 2 ^ 25 : ℝ) ^ 2 ≤ (n.ze : ℝ) / 2 ^ 34
  rho : √3 * (n.el / 2 ^ 25) + 2 * (n.ze / 2 ^ 35 : ℝ) ≤ (n.rho : ℝ) / 2 ^ 25
  dc : n.dc = 2
/-- a cell as made by `mkCel rc a` with `0 < a`, `8 a ≤ rc ≤ 2^31` -/
def rOf (rc a : ℕ) (ε : ℝ) : ℝ := (rc + a * ε) / 2 ^ 25
/-- the lattice point `(L1 - 256, L2 - 256)` -/
def lOf (L1 L2 : ℕ) : PQ := ((L1 : ℝ) - 256, (L2 : ℝ) - 256)

/-! ## Statements of part B (`OneModP`), `C = mkCel rc a`, `0 < a`, `8 a ≤ rc ≤ 2^31`, `L1, L2 ≤ 512`, `nl = nsqL L1 L2`
`model_ok : NodeOK n → (box ⊆ points with 1 ≤ nsq y?, only if needed) → MdlOK (model C n L1 L2 N R) S n.cen (fun ε y => xf (rOf rc a ε) (lOf L1 L2) y)` for `S = n.box ∩ {y | Pt y}`, `N = dist2 n L1 L2 nl`, `R = isq N`
`modelM_ok : MNodeOK n → MdlOK (modelM ..) n.box n.cen (fun ε p => xf (rOf rc a ε) (lOf L1 L2) (dirw p.1))`
`empt_ok : NodeOK n → empt C R n.rho n.mh → for y in S: R(y) - |y| ≥ r or R(y) + |y| ≤ r` for all `r = rOf rc a ε` (also for `rc = a`), i.e. `1 ≤ xf r l y`; and `emptM_ok` for directions
`gone_ok`: `2^30 + M.V + M.Q ≤ M.X` and `MdlOK` give `1 ≤ x`
All only for `R - rho > 0` resp. positive distances; where the program does not check something the proof needs, add the check to the program. -/

/-- index of the box: `i < 16·2^k`, `j < 4·2^k` of the tree `s` -/
def bx (s k i j : ℕ) : Set PQ :=
  LW ((bA + 9 * colJ s k j : ℕ) / 2 ^ (8 + Dm)) ((bA + 9 * colJ s k (j + 1) : ℕ) / 2 ^ (8 + Dm)) (i / (48 * 2 ^ k)) ((i + 1) / (48 * 2 ^ k))
/-- the directions of the boxes of `M` -/
def bxM (k i : ℕ) : Set PQ := LW (1 - 9 / 64) 1 (i / (48 * 2 ^ k)) ((i + 1) / (48 * 2 ^ k))

/-- **What the assembly uses of a tree** `t` (depth `lev`, strip `s`) for the density `u`. -/
structure TreeOK (t : Tree) (s lev : ℕ) (u : PQ → ℝ) : Prop where
  ok : ∀ k ≤ lev, ∀ i < 16 * 2 ^ k, ∀ j < 4 * 2 ^ k, let n := t.node k (4 * 2 ^ k) i j
    (n.W = 0 → ∫ y in bx s k i j, u y = 0) ∧
    (n.W ≠ 0 → 0 < (∫ y in bx s k i j, u y) ∧ NodeOK n ∧ bx s k i j ⊆ n.box ∧ ∫ y in bx s k i j, u y ≤ (n.W : ℝ) / 2 ^ 50 ∧ ((n.W : ℝ) - 1) / 2 ^ 50 ≤ ∫ y in bx s k i j, u y ∧
      |∫ y in bx s k i j, u y * (y.1 - n.cen.1)| ≤ (n.dc : ℝ) / 2 ^ 25 * ∫ y in bx s k i j, u y ∧
      |∫ y in bx s k i j, u y * (y.2 - n.cen.2)| ≤ (n.dc : ℝ) / 2 ^ 25 * ∫ y in bx s k i j, u y)
/-- the same for `M`; the density `v` -/
structure TreeMOK (t : Array (Array MNode)) (lev : ℕ) (v : PQ → ℝ) : Prop where
  ok : ∀ k ≤ lev, ∀ i < 16 * 2 ^ k, let n := (t[k]!)[i]!
    n.W ≠ 0 → MNodeOK n ∧ (∀ y ∈ bxM k i, (y.2 / y.1, (0 : ℝ)) ∈ n.box) ∧ (n.W : ℝ) / 2 ^ 50 ≤ ∫ y in bxM k i, v y ∧
      |∫ y in bxM k i, v y * (y.2 / y.1 - n.cen.1)| ≤ (n.dc : ℝ) / 2 ^ 25 * ∫ y in bxM k i, v y

/-- coefficients of the quadratics in units `2^-20`, band by band (the `rule()` of `files.py`) -/
def dA (k : ℕ) : ℝ := (cA.getD k 0 : ℕ) / 2 ^ 20
def dU (k : ℕ) : ℝ := (cU.getD k 0 : ℕ) / 2 ^ 20
/-- the band of a point, `36 nsq y` rounded down, minus 36 -/
def bn (y : PQ) : ℕ := ⌊36 * nsq y⌋₊ - 36
/-- a density with the right side conditions -/
structure Dens (f : PQ → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ y, 0 ≤ f y
  le : ∀ y, f y ≤ 1

/-! ## Statements of part D (`OneWtP`): there are fixed functions `uD, vD, tD : PQ → ℝ`, `Dens`, with (almost everywhere, or everywhere on `Hs`)
`dU (bn y) ≤ uD y`, `vD y ≤ dA (bn y)`, `tD y ≤ dU (bn y) - dA (bn y)` on `Hs`, `vD = uD = 0` where `nsq y < 1` may be demanded of `vD, tD` only (`uD` may be positive there; the assembly restricts to `Hs`, so say what holds: the arcs are only bounded for `Pt y`) and
`mkTree_ok : s + lev + 5 ≤ Dm → TreeOK (mkTree s lev) s lev uD`, `mkTreeM_ok : lev ≤ Dm → TreeMOK (levelsM lev (leavesM lev) #[]).reverse lev vD`, `mkC_ok : e ≤ Dm → mkC e / 2^40 ≤ ∫ y in Hs, tD y`. -/

/-- twice the overlap in the units of the program -/
def ovU (r : ℝ) (a b : ℤ × ℤ) (y : PQ) : ℝ := 2 * ha * ov r a b y
/-! ## Statement of part C (`OneLnsP`)
`lens_ok : TabOK T → NodeOK n → MdlOK M S n.cen (x of a) → MdlOK M' S n.cen (x of b) → b = a + δ (δ one of the three) → AffLo S n.cen n.dc (fun ε y => ovU (rOf rc a ε) a b y) L.v (sgn L.neg L.d) ∧ L.d ≤ L.v` for `L = lens ..`, `S = n.box ∩ {y | Pt y}`; and nothing is claimed of `L.hi`, `L.est`. -/
end
end SigmaFifteen.One
