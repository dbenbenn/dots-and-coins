import Solutions.Sigma15R.PrJa
import Solutions.Sigma15R.PrJb
import Solutions.Sigma15R.PrJc
import Solutions.Sigma15R.PrL
/-! # Pairs: the rules of the planner hold; the integral of a chart

`AOK A t …`: the acts `A` hold discs of the two partners, and every disc of a partner either never cuts on `[0, 1]` or is in `A` and marked as cutting.
`Pgen A`: the invariant for all points of the cube and all partners with such discs. `rules_gen`: the instance of `Rules`. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Pair
open MeasureTheory TM SigmaFourteen Finset SigmaFifteen SigmaFifteen.One
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64

/-- the acts hold discs of the partners, and cover all discs that may cut -/
structure AOK (A : Array Act) (t : Fin 4 → ℝ) (NX aX bX NY aY bY : ℕ → ℝ) : Prop where
  mem : ∀ i < A.size, (A[i]!.pt = 0 ∧ ∃ j < 13, ActM A[i]! t (NX j) (aX j) (bX j)) ∨ (A[i]!.pt = 1 ∧ ∃ j < 13, ActM A[i]! t (NY j) (aY j) (bY j))
  covX : ∀ j < 13, (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ FF (NX j) (aX j) (bX j) u) ∨ ∃ i < A.size, A[i]!.cut = true ∧ ActM A[i]! t (NX j) (aX j) (bX j)
  covY : ∀ j < 13, (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ FF (NY j) (aY j) (bY j) u) ∨ ∃ i < A.size, A[i]!.cut = true ∧ ActM A[i]! t (NY j) (aY j) (bY j)

/-- the invariant of a chart, for every point and all partners whose discs the acts hold -/
def Pgen (A : Array Act) (pos : Pos) (R : TM) : Prop :=
  ∀ t : Fin 4 → ℝ, Cube t → ∀ (X Y : PQ) (NX aX bX NY aY bY : ℕ → ℝ), Pd X NX aX bX → Pd Y NY aY bY → AOK A t NX aX bX NY aY bY → PI (Jd X Y) t pos R

theorem ell_le (l : ℕ) (u : ℝ) : ell l u 1 ≤ 1 / 36 := by
  unfold ell b15
  have w := ww_pos u; have w1 : 1 ≤ ww u := by unfold ww; nlinarith [sq_nonneg u]
  refine max_le (by norm_num) ?_
  have : min (min ((1 + ((l + 1 : ℕ) : ℝ) / 36) / ww u) 1) 1 ≤ (1 + ((l + 1 : ℕ) : ℝ) / 36) / ww u := (min_le_left _ _).trans (min_le_left _ _)
  have e : (1 + ((l + 1 : ℕ) : ℝ) / 36) / ww u - (1 + (l : ℝ) / 36) / ww u = 1 / 36 / ww u := by push_cast; field_simp; ring
  have : 1 / 36 / ww u ≤ 1 / 36 := div_le_self (by norm_num) w1
  linarith
theorem Jd_cap (x y : PQ) (u : ℝ) : Jd x y u ≤ 45734 / 2 ^ 26 / 2 := by
  refine (Jd_le_V2 x y u).trans ?_
  have h : V2 u ≤ 25725 / 1048576 / 36 := by
    unfold V2
    obtain ⟨-, -, a0, -, -, a1, -, -, a2⟩ := k_vals
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, a0, a1, a2]
    have e0 := ell_le 0 u; have e1 := ell_le 1 u; have e2 := ell_le 2 u
    have n0 : 0 ≤ ell 0 u 1 := le_max_left _ _
    have n1 : 0 ≤ ell 1 u 1 := le_max_left _ _
    have n2 : 0 ≤ ell 2 u 1 := le_max_left _ _
    nlinarith
  linarith

section
variable {A : Array Act} {t : Fin 4 → ℝ} {X Y : PQ} {NX aX bX NY aY bY : ℕ → ℝ}

theorem AOK.zero (hX : Pd X NX aX bX) (hY : Pd Y NY aY bY) (hA : AOK A t NX aX bX NY aY bY) {i : ℕ} (hi : i < A.size) :
    ∃ N a b, ActM A[i]! t N a b ∧ ∀ u, FF N a b u < 0 → Jd X Y u = 0 := by
  rcases hA.mem i hi with ⟨-, j, hj, hm⟩ | ⟨-, j, hj, hm⟩
  · exact ⟨_, _, _, hm, fun u hu => Jd_bad fun s hs => Or.inl (hX.bad j hj u hu s hs)⟩
  · exact ⟨_, _, _, hm, fun u hu => Jd_bad fun s hs => Or.inr (hY.bad j hj u hu s hs)⟩

theorem AOK.vx (ht : Cube t) (hA : AOK A t NX aX bX NY aY bY) {p q : Pos} {ux : Bool} {x0 x1 : TM} (hv : Vx A 0 ux p q x0 x1) :
    ux = true → ∃ j < 13, Mem x0 t (SQ (NX j) (aX j) (bX j) (uR p)) ∧ Mem x1 t (SQ (NX j) (aX j) (bX j) (uR q)) ∧ 0 < aX j + uR p * bX j ∧ 0 < aX j + uR q * bX j := by
  intro hu
  obtain ⟨i, hi, hpt, e0, e1, o0, o1⟩ := hv hu
  rcases hA.mem i hi with ⟨-, j, hj, hm⟩ | ⟨h1, -⟩
  · rw [e0] at o0 ⊢; rw [e1] at o1 ⊢
    obtain ⟨m0, s0⟩ := satV_spec ht hm o0
    obtain ⟨m1, s1⟩ := satV_spec ht hm o1
    exact ⟨j, hj, m0, m1, s0, s1⟩
  · rw [hpt] at h1; cases h1
theorem AOK.vy (ht : Cube t) (hA : AOK A t NX aX bX NY aY bY) {p q : Pos} {uy : Bool} {y0 y1 : TM} (hv : Vx A 1 uy p q y0 y1) :
    uy = true → ∃ j < 13, Mem y0 t (SQ (NY j) (aY j) (bY j) (uR p)) ∧ Mem y1 t (SQ (NY j) (aY j) (bY j) (uR q)) ∧ 0 < aY j + uR p * bY j ∧ 0 < aY j + uR q * bY j := by
  intro hu
  obtain ⟨i, hi, hpt, e0, e1, o0, o1⟩ := hv hu
  rcases hA.mem i hi with ⟨h1, -⟩ | ⟨-, j, hj, hm⟩
  · rw [hpt] at h1; cases h1
  · rw [e0] at o0 ⊢; rw [e1] at o1 ⊢
    obtain ⟨m0, s0⟩ := satV_spec ht hm o0
    obtain ⟨m1, s1⟩ := satV_spec ht hm o1
    exact ⟨j, hj, m0, m1, s0, s1⟩

/-- every disc is good between the ends, if the tests of the ends pass -/
theorem AOK.good (ht : Cube t) (hA : AOK A t NX aX bX NY aY bY) {Ta Tb : TM} {m : Float} (ha : (sideAll A Ta true m A.size).ok = true)
    (hb : (sideAll A Tb false m A.size).ok = true) {τa τb : ℝ} (hTa : Mem Ta t τa) (hTb : Mem Tb t τb) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (h1 : τa < u) (h2 : u < τb) : (∀ j < 13, 0 ≤ FF (NX j) (aX j) (bX j) u) ∧ (∀ j < 13, 0 ≤ FF (NY j) (aY j) (bY j) u) := by
  have key : ∀ {N a b : ℝ} {i : ℕ}, i < A.size → A[i]!.cut = true → ActM A[i]! t N a b → 0 ≤ FF N a b u := fun {N a b i} hi hc hm => by
    cases hl : lefty A[i]! m
    · exact (side_spec ht hm hTb (sideAll_spec hb hi hc hl) u).2 rfl h2.le
    · exact (side_spec ht hm hTa (sideAll_spec ha hi hc hl) u).1 rfl h1.le
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rcases hA.covX j hj with h | ⟨i, hi, hc, hm⟩
    · exact h u hu
    · exact key hi hc hm
  · rcases hA.covY j hj with h | ⟨i, hi, hc, hm⟩
    · exact h u hu
    · exact key hi hc hm
end

theorem Icc_sub {p q : Pos} (h0 : 0 ≤ uR p) {u : ℝ} (hu : u ∈ Set.Icc (uR p) (uR q)) : u ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.trans hu.1, hu.2.trans (uR_le_one q)⟩

/-- **the rules hold** -/
theorem rules_gen (A : Array Act) : Rules A (Pgen A) where
  cap p R q h hpq t ht X Y NX aX bX NY aY bY hX hY hA :=
    capV_spec ht (Gh_eq X Y).1 (h t ht X Y _ _ _ _ _ _ hX hY hA) hpq fun u _ => Jd_cap X Y u
  zero p R i q h hpq hi hp hq t ht X Y NX aX bX NY aY bY hX hY hA := by
    obtain ⟨N, a, b, hm, hz⟩ := hA.zero hX hY hi
    exact zero_rule ht (Gh_eq X Y).1 hm hz (h t ht X Y _ _ _ _ _ _ hX hY hA) hpq hp hq
  pos p R q ux uy x0 x1 y0 y1 h hpq hx hy hc t ht X Y NX aX bX NY aY bY hX hY hA := by
    have h0 := h t ht X Y _ _ _ _ _ _ hX hY hA
    obtain ⟨ℓ0, ℓ1, m0, m1, hu⟩ := chord_spec ht hX hY h0.1 hpq (hA.vx ht hx) (hA.vy ht hy) hc
    exact posV_spec ht (Gh_eq X Y).1 h0 hpq m0 m1 fun u hu' => (hu u hu').1
  trap p R q ux uy x0 x1 y0 y1 ma mb Ta Tb m h hpq hx hy hc ha hb t ht X Y NX aX bX NY aY bY hX hY hA := by
    have h0 := h t ht X Y _ _ _ _ _ _ hX hY hA
    obtain ⟨ℓ0, ℓ1, m0, m1, hu⟩ := chord_spec ht hX hY h0.1 hpq (hA.vx ht hx) (hA.vy ht hy) hc
    refine trapV_spec ht (Gh_eq X Y).1 h0 hpq m0 m1 (fun u hu' => (hu u hu').1) (fun τa τb ma' mb' u hu' h1 h2 => ?_) ma mb
    obtain ⟨g1, g2⟩ := hA.good ht ha hb ma' mb' (Icc_sub h0.1 hu') h1 h2
    exact (hu u hu').2 g1 g2

theorem p0_gen (A : Array Act) : Pgen A p0 (TM.cst TM.zz) := fun t _ X Y _ _ _ _ _ _ _ _ _ => by
  refine ⟨by unfold uR; simp [I64.z], fun _ => ?_⟩
  have : uR p0 = 0 := by unfold uR; simp [I64.z]
  rw [this, intervalIntegral.integral_same]
  unfold TM.up ev; simp [TM.cst, TM.zz, I64.z]

/-- **a chart**: the planner run with the invariant `Pgen` -/
def chartG (A : Array Act) (tol : Float) : Option {R : TM // Pgen A p1 R} := chart (rules_gen A) (p0_gen A) tol

theorem chartG_spec {A : Array Act} {tol : Float} {R : TM} {h : Pgen A p1 R} (_ : chartG A tol = some ⟨R, h⟩) {t : Fin 4 → ℝ} (ht : Cube t) {X Y : PQ}
    {NX aX bX NY aY bY : ℕ → ℝ} (hX : Pd X NX aX bX) (hY : Pd Y NY aY bY) (hA : AOK A t NX aX bX NY aY bY) (hR : R.ok = true) :
    2 * ∫ u in (0 : ℝ)..1, Jd X Y u ≤ R.up t / 2 ^ 8 := by
  have := (h t ht X Y _ _ _ _ _ _ hX hY hA).2 hR
  have e : uR p1 = 1 := by unfold uR; simp [I64.z]; norm_num
  rwa [e] at this
end SigmaFifteen.FarR.Pair
