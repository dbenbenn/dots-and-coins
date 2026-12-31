import Solutions.Sigma15.SxRg7
/-!
# Up to 16384 tiles: The integer checker, better units: disks of which only ranges are kept, the mark of regular disks
Copy of `NumRh1.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF.Rg
open SigmaFifteen.Num hiding sq
open SigmaFifteen.Num.Rg SigmaFifteen.NF
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs
attribute [local irreducible] STEP TU H0 h0 PM endK noarc outside inside sideOK endP uend ucrude
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {S : Set (PQ × ℝ × ℝ)} {φ : Ω → ℝ × ℝ}
variable {tab : ℕ} {b : Box} {C : Cell} {F : Fmt} {Y : Set PQ}

/-- start and end of an arc in ranges -/
def InR (F : Fmt) (C : Cell) (Y : Set PQ) (i sl sh el eh : ℕ) : Prop :=
  ∀ y ∈ Y, ∀ p ∈ Set.Icc (0 : ℝ) 1, (sl : ℝ) / F.T ≤ zs F C i sl eh p y ∧ zs F C i sl eh p y ≤ (sh : ℝ) / F.T ∧ (el : ℝ) / F.T ≤ ze F C i sl eh p y ∧ ze F C i sl eh p y ≤ (eh : ℝ) / F.T ∧
    zs F C i sl eh p y ≤ ze F C i sl eh p y
/-- the deposit of an arc -/
def Dep (F : Fmt) (C : Cell) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → PQ) (i sl eh : ℕ) (A A' : Acc) : Prop :=
  ∀ N a, Good F N A a → Good F (N + 2 * (F.n + 2)) A' fun p j => a p j + sgn false * (dg μ F.n (fun ω => ze F C i sl eh p (E ω)) j - dg μ F.n (fun ω => zs F C i sl eh p (E ω)) j)



/-- deposit from ranges -/
theorem dep_crude (hR : Pts μ E Y) (hF : F.OK) {i sl sh el eh : ℕ} (H : InR F C Y i sl sh el eh) (b1 : sl ≤ sh) (b2 : el ≤ eh) (b3 : sl < eh) (c1 : eh < 17592186044416) (c2 : eh < sl + TU) (A : Acc) :
    Dep F C μ E i sl eh A (ucrude F false sl sh el eh A) := fun N a hN => by
  have T0 := hF.rT_pos
  have tu : (17592186044416 : ℕ) ≤ 4 * TU := by norm_num [TU, NA, STEP]
  refine (hN.ucrude hF (μ := μ) false b1 b2 b3 (by omega) (by omega) (s := fun p ω => zs F C i sl eh p (E ω)) (e := fun p ω => ze F C i sl eh p (E ω))
    (fun p => (measurable_zs _ _ _ _ _ _).comp hR.meas) (fun p => (measurable_ze _ _ _ _ _ _).comp hR.meas) fun p hp => hR.mem.mono fun ω hy => ?_).mono (by omega)
  obtain ⟨r1, r2, r3, r4, r5⟩ := H _ hy p hp
  refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) T0.le) r1, r4.trans ?_, r5, Or.inr ⟨r1, r2, r3, r4⟩⟩
  rw [div_le_iff₀ T0, mul_assoc, mul_comm (F.n : ℝ), hF.rTnR]
  exact_mod_cast (by omega : eh ≤ 4 * TU)



/-! ### The mark of a regular disk -/






end SigmaFifteen.NF.Rg
