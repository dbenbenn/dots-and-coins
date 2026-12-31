import Solutions.Sigma15.SxPCell
import Solutions.Sigma15.SxRh3
import Solutions.Sigma15.SxRg10
import Solutions.Sigma15.SxGeoS
import Solutions.Sigma15.SxTan
/-!
# The string program for up to 16384 tiles: what its parts have to prove
`SxPNum`, `SxPGeo`, `SxPTan`, `SxPReg`, `SxPCell` are the program (`Sx`), `SxDef` to `SxRh3` the mathematics (`NF`). The statements `Spec…` are proved in files of their own.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num hiding Fmt posE endP endOK
open SigmaFifteen.NF.Rg
open SigmaFifteen.Num.Rg (Yof Pts nb)
open MeasureTheory SigmaFourteen Arcs
open SigmaFifteen.NF (Fmt posE endP endOK)

/-! ### Part A: arrays and accumulators -/
/-- entry `k` of the tile `i mod n` -/
def ent (n : ℕ) (X : Array ℕ) (i : ℤ) (k : ℕ) : ℤ := X[12 * (i % n).toNat + k]!
/-- the array `X` describes the accumulators `A` -/
structure Eqv (n : ℕ) (X : Array ℕ) (A : NF.Acc) : Prop where
  size : X.size = 12 * n + 2
  u0 : ∀ i, A.U0 i = ent n X i 0 - ent n X i 2
  u1 : ∀ i, A.U1 i = ent n X i 1 - ent n X i 3
  v0 : ∀ i, A.V0 i = ent n X i 4 - ent n X i 6
  v1 : ∀ i, A.V1 i = ent n X i 5 - ent n X i 7
  dl : ∀ i, A.DL i = ent n X i 8
  rs : ∀ i, A.RS i = ent n X i 9
  r : ∀ i : ℤ, A.R i + A.C = (∑ t ∈ Finset.Ioo (i % n).toNat n, ((X[12 * t + 10]! : ℤ) - X[12 * t + 11]!)) + (X[12 * n]! - X[12 * n + 1]!)
/-- the array `X` describes the strings `a p` -/
def GX (F : Fmt) (X : Array ℕ) (a : ℝ → ℤ → ℝ) : Prop := ∃ A N, Eqv F.n X A ∧ NF.Good F N A a
/-- the end `e` of the program is that of the hint `h` with the allowance `k` -/
structure EnOK (e : En) (h k : ℕ) : Prop where
  ok : endOK h k = true
  lt : h < 2 ^ 125
  ek : e.k = k
  eq : (⟨e.x0, e.x1, e.v, e.P, e.m, e.lo, e.hi⟩ : EndP) = endP h k
  tx : e.t.x.v = (fld h 41 : ℤ) - h0
  ty : e.t.y.v = (fld h 69 : ℤ) - h0
  tz : e.t.z.v = (fld h 97 : ℤ) - h0
/-- `f'` on arrays (weight `w`, sign `τ`) does what `f` does on accumulators (sign `s`), if the accumulators enter with the weight `w` and the sign `σ` -/
def Hom (F : Fmt) (w : ℕ) (σ : Bool) (f' : Array ℕ → Array ℕ) (f : NF.Acc → NF.Acc) : Prop :=
  ∀ (X : Array ℕ) (A B : NF.Acc), Eqv F.n X (A.add (B.smul w σ)) → Eqv F.n (f' X) (A.add ((f B).smul w σ))
/-- the sign in the array -/
def sx (s σ : Bool) : Bool := if s then σ else !σ
def SpecArr : Prop := ∀ (F : Fmt), F.OK → ∀ (w : ℕ) (σ s : Bool),
  Hom F w σ (turn F.n w (sx s σ) 1) (fun A => A.turn s) ∧
  (∀ e h k, EnOK e h k → Hom F w σ (uend F.n F.T w (sx s σ) e) (NF.uend F s h k)) ∧
  (∀ sl sh el eh, Hom F w σ (ucrude F.n F.T w (sx s σ) sl sh el eh) (NF.ucrude F s sl sh el eh)) ∧
  (∀ t, Hom F w σ (utanA F.n F.T w (sx s σ) t (rts t)) (NF.utan F s t (rts t))) ∧
  (∀ a b ha hb ka kb ta tb, EnOK a ha ka → EnOK b hb kb →
    Hom F w σ (ugap F.n F.T w (sx s σ) a b ta tb) (NF.ugap F s ha hb (a.lo + ta) (a.hi + ta) (b.lo + tb) (b.hi + tb) ta tb))
/-- the empty array -/
def SpecZero : Prop := ∀ F : Fmt, F.OK → GX F (Array.replicate (12 * F.n + 2) 0) fun _ _ => 0

/-! ### Part B: tests with machine integers -/
def SpecNoarc : Prop := ∀ (b : Box) (B : Bx) (C : Cell) (c : Ce) (S : Set (PQ × ℝ × ℝ)) (idx : ℕ) (D : Dk),
  b.OKS S → Bx.of b = some B → C.OK → Ce.of C = some c → idx < 16384 → annIn C idx = true → Dk.of idx = some D → noarc B c (tB B D) = true →
  ∀ η ∈ Yof S, ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ α, 0 < GG (C.rr p) α (ptL idx) η
/-- the hint of an end: table angle and `θ` -/
structure HintOf (a : ℕ) (t : L4 BT) (h : ℕ) : Prop where
  ha : h % 8192 = a
  lt : h < 2 ^ 125
  t0 : t.a.v = (fld h 13 : ℤ) - h0
  tx : t.x.v = (fld h 41 : ℤ) - h0
  ty : t.y.v = (fld h 69 : ℤ) - h0
  tz : t.z.v = (fld h 97 : ℤ) - h0
def SpecEnd : Prop := ∀ (tab : ℕ) (b : Box) (B : Bx) (C : Cell) (c : Ce) (S : Set (PQ × ℝ × ℝ)) (idx : ℕ) (D : Dk),
  TabOK tab → b.OKS S → Bx.of b = some B → C.OK → Ce.of C = some c → idx < 16384 → annIn C idx = true → Dk.of idx = some D →
  ∀ (a h : ℕ) (t : L4 BT) (sg : Bool) (co si : I B28) (k : ℕ), a < 8192 → HintOf a t h → (Tb.of tab).c[a % 3072]? = some co → (Tb.of tab).s[a % 3072]? = some si →
  k = endK B c D.n ((tB B D).add (r2P c)) (uP B D co si) (vP B D co si) sg t → 1 ≤ k →
  ∀ η x y, (η, x, y) ∈ S → ∀ p ∈ Set.Icc (0 : ℝ) 1, ∃ α, |α - NF.rad (posE h x y p)| ≤ NF.rad k ∧ GG (C.rr p) α (ptL idx) η = 0 ∧
    (sg = true → 0 < VV α (ptL idx) η) ∧ (sg = false → VV α (ptL idx) η < 0)

/-! ### Part C: records -/
structure RcOK (F : Fmt) (C : Cell) (S : Set (PQ × ℝ × ℝ)) (idx : ℕ) (r : Rc) : Prop where
  zero : r.kind = 0 → ∀ η ∈ Yof S, ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ α, 0 < GG (C.rr p) α (ptL idx) η
  ord : r.kind ≠ 0 → r.sl ≤ r.sh ∧ r.el ≤ r.eh ∧ r.sh ≤ r.eh ∧ r.sl ≤ r.el ∧ r.sl < r.eh ∧ r.eh < r.sl + NF.TU ∧ r.eh < 2 ^ 44
  rng : r.kind ≠ 0 → InR F C (Yof S) idx r.sl r.sh r.el r.eh
  lin : r.kind = 1 → ∃ hs ks he ke, EnOK r.s hs ks ∧ EnOK r.e he ke ∧ r.sl = r.s.lo ∧ r.sh = r.s.hi ∧ r.el = r.e.lo ∧ r.eh = r.e.hi ∧
    ∀ y u v, (y, u, v) ∈ S → ∀ p ∈ Set.Icc (0 : ℝ) 1, |zs F C idx r.sl r.eh p y - posE hs u v p / F.T| ≤ ks / F.T ∧ |ze F C idx r.sl r.eh p y - posE he u v p / F.T| ≤ ke / F.T
  tan : r.kind = 2 → rtsOK r.t (rts r.t) = true ∧ 1 ≤ r.t.P ∧ r.t.df + (rts r.t).hm + 1 ≤ r.t.fc ∧ r.sl = r.t.fc - r.t.df - (rts r.t).hm - 1 ∧ r.eh = r.t.fc + r.t.df + (rts r.t).hm + 1 ∧
    adist r.t.m0 r.t.m1 = 2 * r.t.v ∧ ∃ u, IsCoord u ∧ ∀ y x z, (y, x, z) ∈ S → ∀ p ∈ Set.Icc (0 : ℝ) 1, ∃ c τ : ℝ, |c - r.t.fc| ≤ r.t.df ∧
      |τ - ((1 - p) * r.t.m0 + p * r.t.m1 - r.t.o + r.t.P * u x z)| ≤ r.t.e ∧
      ((τ ≤ 0 ∧ zs F C idx r.sl r.eh p y = c / F.T ∧ ze F C idx r.sl r.eh p y = c / F.T) ∨ (0 ≤ τ ∧ zs F C idx r.sl r.eh p y = (c - √τ) / F.T ∧ ze F C idx r.sl r.eh p y = (c + √τ) / F.T))
/-- Every record of the program is right, or refused (`kind = 9`). From `SpecNoarc`, `SpecEnd`, and `NF.tan_sound'`, `outside_sound'`, `inside_sound'`, `side_sound'`. -/
def SpecRec : Prop := ∀ (F : Fmt), F.OK → ∀ (tab : ℕ) (b : Box) (B : Bx) (C : Cell) (c : Ce) (S : Set (PQ × ℝ × ℝ)) (idx : ℕ) (L : List ℕ) (d : Di) (bd : Bd) (Tq : ℕ),
  TabOK tab → b.OKS S → Bx.of b = some B → bd.B = B → C.OK → Ce.of C = some c → idx < 16384 → annIn C idx = true → mkDi L idx = some d →
  let r := rec1 tab (Tb.of tab) c bd d Tq; r.kind = 9 ∨ RcOK F C S idx r

/-! ### Part D: the loops over pairs and disks -/
/-- the disks `L` are those of the cell, `nx k q` the position of the neighbor `q` of the disk `k` -/
structure CellOK (C : Cell) (L : List ℕ) (nx : ℕ → ℕ → ℕ) : Prop where
  nodup : L.Nodup
  mem : ∀ i ∈ L, i < 16384 ∧ annIn C i = true
  all : ∀ i < 16384, annIn C i = true → i ∉ L → annLo C i = true
  nx : ∀ k (h : k < L.length), ∀ q < 3, (∀ h' : nx k q < L.length, L[nx k q] = nb q L[k]) ∧ (L.length ≤ nx k q → nb q L[k] ∉ L)
def SpecCell : Prop := ∀ (C : Cell) (cd : Cd), Cd.of C = some cd →
  Ce.of C = some cd.C ∧ cd.ds.size = (disks C).length ∧ (∀ (k : ℕ) (d : Di), cd.ds[k]? = some d → ∃ idx, (disks C)[k]? = some idx ∧ mkDi (disks C) idx = some d) ∧
  CellOK C (disks C) fun k q => match cd.ds[k]? with | some d => nbr d q | none => cd.ds.size
universe u
def SpecRegion : Prop := ∀ (F : Fmt), F.OK → ∀ (b : Box) (C : Cell) (S : Set (PQ × ℝ × ℝ)) (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (E : Ω → PQ) (φ : Ω → ℝ × ℝ)
  (L : List ℕ) (nx : ℕ → ℕ → ℕ) (R : Array Rc) (X : Array ℕ) (a : ℝ → ℤ → ℝ) (w : ℕ) (σ : Bool),
  b.OKS S → Law μ S E φ → C.OK → CellOK C L nx → R.size = L.length → (∀ k (h : k < L.length), R[k]!.kind = 9 ∨ RcOK F C S L[k] R[k]!) →
  GX F X a → (region F.n F.T w σ nx R X).2 = true → GX F (region F.n F.T w σ nx R X).1 fun p i => a p i + sgn σ * w * dN μ F.n E (C.rr p) i
end SigmaFifteen.Sx
