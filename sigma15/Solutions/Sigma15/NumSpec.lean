import Solutions.Sigma15.NumLane
import Solutions.Sigma15.Cell
import Solutions.Sigma15.Area
import Solutions.Sigma15.Tables
import Solutions.Sigma15.Trig
/-!
# The integer checker: what the integers mean

Definitions shared by the parts of the soundness proof (`NumGood`: deposits, `NumDer`: derived strings and products, `NumGeo`: tests on a box,
`NumTab`: tables and boxes, `NumReg`: one region, `NumMain`: the bound).
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs

/-- positions to radians -/
def rad (x : ℝ) : ℝ := 2 * Real.pi * x / TU
/-- `+ 1` or `- 1` -/
def sgn (sg : Bool) : ℝ := if sg then 1 else -1

/-! ### Polynomials -/
/-- a polynomial of degree 2 in `x, y, z` with integer coefficients -/
structure Pol where
  (b x y z xx xy yy xz yz zz : ℤ)
namespace Pol
/-- its value -/
def ev (P : Pol) (x y z : ℝ) : ℝ := P.b + P.x * x + P.y * y + P.z * z + P.xx * x ^ 2 + P.xy * (x * y) + P.yy * y ^ 2 + P.xz * (x * z) + P.yz * (y * z) + P.zz * z ^ 2
/-- the packed form: lanes of 160 bits, `x, y, z` in the lanes 7, 8, 10 -/
def enc (P : Pol) : ℤ := P.b + P.x * 2 ^ 1120 + P.y * 2 ^ 1280 + P.z * 2 ^ 1600 + P.xx * 2 ^ 2240 + P.xy * 2 ^ 2400 + P.yy * 2 ^ 2560 + P.xz * 2 ^ 2720 + P.yz * 2 ^ 2880 + P.zz * 2 ^ 3200
/-- all coefficients are at most `M` -/
def Bd (P : Pol) (M : ℤ) : Prop := |P.b| ≤ M ∧ |P.x| ≤ M ∧ |P.y| ≤ M ∧ |P.z| ≤ M ∧ |P.xx| ≤ M ∧ |P.xy| ≤ M ∧ |P.yy| ≤ M ∧ |P.xz| ≤ M ∧ |P.yz| ≤ M ∧ |P.zz| ≤ M
/-- sums of the absolute linear and quadratic coefficients -/
def s1 (P : Pol) : ℤ := |P.x| + |P.y| + |P.z|
def s2 (P : Pol) : ℤ := |P.xx| + |P.xy| + |P.yy| + |P.xz| + |P.yz| + |P.zz|
instance : Neg Pol := ⟨fun P => ⟨-P.b, -P.x, -P.y, -P.z, -P.xx, -P.xy, -P.yy, -P.xz, -P.yz, -P.zz⟩⟩
end Pol
/-- `a` is the residue of the packed polynomial `P` -/
def Rep (a : ℕ) (P : Pol) : Prop := a < PM ∧ (a : ℤ) ≡ P.enc [ZMOD PM]

/-! ### Tables, cells, boxes -/
/-- the table of cosines and sines: every entry is within one unit of `2 ^ (- 28)` -/
def TabOK (tab : ℕ) : Prop := ∀ a < NA, entry tab a % 1073741824 ≤ 536870912 ∧ entry tab a / 1073741824 ≤ 536870912 ∧
  |((entry tab a % 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.cos (2 * Real.pi * a / NA)| ≤ 1 ∧
  |((entry tab a / 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.sin (2 * Real.pi * a / NA)| ≤ 1

/-- a cell of distances as made by `mkCell`: `2 ^ (- 28) ≤ r ≤ 60` -/
structure Cell.OK (C : Cell) : Prop where
  is : ∃ rc rho, 1 ≤ rho ∧ rho ≤ 2 ^ 27 ∧ rho + 1 ≤ rc ∧ rc + rho ≤ 60 * 2 ^ 28 ∧ C = mkCell rc rho
/-- the distances of the cell, `p ∈ [0, 1]` -/
def Cell.r0 (C : Cell) : ℝ := C.rl / 2 ^ 28
def Cell.r1 (C : Cell) : ℝ := C.rp / 2 ^ 28
def Cell.rr (C : Cell) (p : ℝ) : ℝ := (1 - p) * C.r0 + p * C.r1

/-- a full piece of a band: directions `[u₀, u₁]`, squared distances `[lo, hi]` -/
structure Reg where
  (u₀ u₁ lo hi : ℝ)
/-- inside the sector and inside the hexagon -/
structure Reg.OK (G : Reg) : Prop where
  h0 : 0 ≤ G.u₀
  h01 : G.u₀ < G.u₁
  h1 : G.u₁ ≤ Real.pi / 6
  lo : 1 ≤ G.lo
  lohi : G.lo < G.hi
  hi : G.hi < 4 / 3
  full : G.hi * Real.cos G.u₀ ^ 2 ≤ 1
/-- the set of its points -/
def Reg.R (G : Reg) : Set PQ := Bin G.u₀ G.u₁ G.lo G.hi
/-- the point with the coordinates `x, y ∈ [-1, 1]` -/
def Reg.pt (G : Reg) (x y : ℝ) : PQ := circ √((G.lo + G.hi) / 2 + (G.hi - G.lo) / 2 * y) ((G.u₀ + G.u₁) / 2 + (G.u₁ - G.u₀) / 2 * x)

/-- the numbers `b` describe the box: polynomials for the point (Cartesian coordinates `x₁`, `x₂`) and for its distance, scale `2 ^ 28` -/
structure Box.OK (b : Box) (G : Reg) : Prop where
  pol : ∃ Px Py Pq : Pol, Rep b.Yx Px ∧ Rep b.Yy Py ∧ Rep b.NYx (-Px) ∧ Rep b.NYy (-Py) ∧ Rep b.Q Pq ∧
    Px.Bd (2 ^ 29) ∧ Py.Bd (2 ^ 29) ∧ Pq.Bd (2 ^ 29) ∧
    Px.s1 + Py.s1 ≤ b.a1 ∧ Px.s2 + Py.s2 ≤ b.a2 ∧ Pq.s2 ≤ b.q2 ∧
    ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      ((G.pt x y).1 - Px.ev x y z / 2 ^ 28) ^ 2 + (√3 * (G.pt x y).2 - Py.ev x y z / 2 ^ 28) ^ 2 ≤ ((b.eY : ℝ) / 2 ^ 28) ^ 2 ∧
      |√(nsq (G.pt x y)) - Pq.ev x y z / 2 ^ 28| ≤ (b.eq : ℝ) / 2 ^ 28
  small : b.a1 ≤ 2 ^ 27 ∧ b.a2 ≤ 2 ^ 26 ∧ b.eY ≤ 2 ^ 24 ∧ b.q2 ≤ 2 ^ 26 ∧ b.eq ≤ 2 ^ 24

/-! ### Lattice points and tests -/
/-- the lattice point of an index, as a pair -/
def ptI (idx : ℕ) : ℤ × ℤ := (((idx % 128 : ℕ) : ℤ) - 64, ((idx / 128 : ℕ) : ℤ) - 64)
def ptL (idx : ℕ) : PQ := latPt (ptI idx).1 (ptI idx).2
/-- `|X + l - y|² - |y|²`, `X = r e(α)` -/
def GG (r α : ℝ) (l y : PQ) : ℝ := nsq (circ r α + l - y) - nsq y
/-- `cross (e(α), l - y)`: positive at the end of an arc -/
def VV (α : ℝ) (l y : PQ) : ℝ := √3 * ((circ 1 α).1 * (l - y).2 - (circ 1 α).2 * (l - y).1)
/-- the table angle `a` -/
def tang (a : ℕ) : ℝ := 2 * Real.pi * a / NA
/-- the position (in units) of the end described by the hint `h` at the point `x, y` and the distance `p` -/
def posE (h : ℕ) (x y p : ℝ) : ℝ :=
  ((h % 8192 : ℕ) : ℝ) * STEP + 4096 * (((fld h 13 : ℝ) - h0) + ((fld h 41 : ℝ) - h0) * x + ((fld h 69 : ℝ) - h0) * y + ((fld h 97 : ℝ) - h0) * (2 * p - 1))

/-! ### Strings -/
/-- the real string of a packed one: lane `i mod n`, in tiles -/
def lan (F : Fmt) (a : ℕ) (i : ℤ) : ℝ := ((a / 2 ^ (F.w * (i % F.n).toNat) % 2 ^ F.w : ℕ) : ℝ) / F.T
/-- packed strings with lanes at most `M` -/
def LaneBd (F : Fmt) (a M : ℕ) : Prop := ∃ f : ℕ → ℕ, a = val F.w F.n f ∧ ∀ i < F.n, f i ≤ M
/-- What the four strings of a region say about the digits `a p`, `p ∈ [0, 1]`. -/
structure S4.Spec (F : Fmt) (s : S4) (a : ℝ → ℤ → ℝ) : Prop where
  m0 : LaneBd F s.m0 F.T
  m1 : LaneBd F s.m1 F.T
  dl : LaneBd F s.dl (2 ^ 48)
  rs : LaneBd F s.rs (2 ^ 48)
  dec : ∀ p ∈ Set.Icc (0 : ℝ) 1, Dec F.n (a p) (fun i => (1 - p) * lan F s.m0 i + p * lan F s.m1 i) (lan F s.dl) (lan F s.rs)
/-- half the number of windows: positions lie in `[0, (M - 1) n]` -/
def MW : ℕ := 5
/-- the string of an end `z`, without the constant part `MW` of its full tiles -/
def dg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) (z : Ω → ℝ) (i : ℤ) : ℝ := turns n MW (dgt μ z) i - MW
/-- the theory's strings from the packed ones; `w3 = 1` is not used -/
def Der.str (F : Fmt) (d : Der) : Str where
  m0 := lan F d.m0
  m1 := lan F d.m1
  dl := lan F d.dl
  rs := lan F d.rs
  up := lan F d.up
  gr := lan F d.gr
  gr0 := lan F d.gr0
  va := fun i => lan F d.dv i / 64 - lan F d.dl i
  w := fun i => lan F d.w i / 256
  w3 := fun _ => 1
  wt := fun i => lan F d.wt i / 256
  w3t := fun _ => 1

end SigmaFifteen.Num
