import Solutions.Sigma15.NumRg2
/-!
# The integer checker: one pair of neighboring disks
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num.Rg
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs

/-! ### Digits of ends -/
section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem arcStr_dg (n : ℕ) (s e : Ω → ℝ) (i : ℤ) : arcStr μ n MW s e i = dg μ n e i - dg μ n s i := by
  simp only [arcStr, dg, turns, sum_sub_distrib]; ring
omit [IsProbabilityMeasure μ] in
theorem dg_congr {n : ℕ} {z z' : Ω → ℝ} (h : ∀ᵐ ω ∂μ, z ω = z' ω) (i : ℤ) : dg μ n z i = dg μ n z' i := by
  have e : dgt μ z = dgt μ z' := by
    funext j; unfold dgt; exact integral_congr_ae (h.mono fun ω h => by beta_reduce; rw [h])
  unfold dg; rw [e]
/-- a whole turn of an end adds one to all digits -/
theorem dg_shift {n : ℕ} (hn : 0 < n) {z : Ω → ℝ} (h : ∀ᵐ ω ∂μ, 0 ≤ z ω ∧ z ω ≤ 4 * n) {t : ℕ} (ht : t ≤ 1) (i : ℤ) : dg μ n (fun ω => z ω + n * t) i = dg μ n z i + t := by
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have i0 : (0 : ℝ) ≤ ((i % n : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg i (by exact_mod_cast hn.ne')
  have i1 : ((i % n : ℤ) : ℝ) + 1 ≤ n := by exact_mod_cast Int.emod_lt_of_pos i (by exact_mod_cast hn)
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℝ, f = fun m => dgt μ z (i % n + m * n) := ⟨_, rfl⟩
  have e1 : ∀ m : ℤ, dgt μ (fun ω => z ω + n * (1 : ℕ)) (i % n + m * n) = f (m - 1) := by
    intro m; rw [hf]; unfold dgt; congr 1; funext ω; congr 1; push_cast; ring
  have e2 : f (-6) = 1 := by
    rw [hf]; unfold dgt; beta_reduce
    have : ∀ᵐ ω ∂μ, H (z ω - ((i % n + -6 * n : ℤ) : ℝ)) = 1 := h.mono fun ω h => by
      unfold H; push_cast; rw [min_eq_left (by nlinarith [h.1]), max_eq_right zero_le_one]
    rw [integral_congr_ae this]; simp
  have e3 : f 5 = 0 := by
    rw [hf]; unfold dgt; beta_reduce
    have : ∀ᵐ ω ∂μ, H (z ω - ((i % n + 5 * n : ℤ) : ℝ)) = 0 := h.mono fun ω h => by
      unfold H; push_cast; exact max_eq_left ((min_le_right _ _).trans (by nlinarith [h.2]))
    rw [integral_congr_ae this]; simp
  have e4 : ∀ m : ℤ, dgt μ z (i % n + m * n) = f m := fun m => by rw [hf]
  have ic : Icc (-((MW : ℕ) : ℤ)) (MW : ℕ) = {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5} := by decide
  unfold dg turns
  simp only [e1, e4]
  rw [ic]
  simp only [sum_insert, mem_insert, mem_singleton, sum_singleton, not_false_eq_true, reduceCtorEq, Int.reduceNeg, Int.reduceSub, Int.reduceEq, or_self]
  rw [e2, e3]; push_cast; ring
end

attribute [local irreducible] TU STEP ucrude uend endP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → PQ} {Y : Set PQ} {C : Cell} {F : Fmt}
theorem nmax_eq (a b : ℕ) : nmax a b = max a b := by simp only [nmax, add', sub']; omega
theorem nmin_eq (a b : ℕ) : nmin a b = min a b := by simp only [nmin, sub']; omega

/-- shifted ends -/
def gs' (F : Fmt) (C : Cell) (g t : ℕ) (p : ℝ) (y : PQ) : ℝ := gzs F C g p y + F.n * t
def ge' (F : Fmt) (C : Cell) (g t : ℕ) (p : ℝ) (y : PQ) : ℝ := gze F C g p y + F.n * t
/-- the string of the lens of two disks, turned by `t`, `t'` whole turns -/
def LS (F : Fmt) (C : Cell) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → PQ) (ea eb t t' : ℕ) (p : ℝ) (i : ℤ) : ℝ :=
  arcStr μ F.n MW (fun ω => lst (gs' F C ea t p) (gs' F C eb t' p) (E ω)) (fun ω => len (gs' F C ea t p) (ge' F C ea t p) (gs' F C eb t' p) (ge' F C eb t' p) (E ω)) i

theorem geh_lt (g : ℕ) : geh g < 17592186044416 := rf_lt g 132 44
theorem tu44 : (17592186044416 : ℕ) ≤ 3 * TU := by norm_num [TU, NA, STEP]

theorem GR.shift (hF : F.OK) {g : ℕ} (h : GR F C Y g) (t : ℕ) {y : PQ} (hy : y ∈ Y) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ((gsl g + t * TU : ℕ) : ℝ) / F.T ≤ gs' F C g t p y ∧ gs' F C g t p y ≤ ((gsh g + t * TU : ℕ) : ℝ) / F.T ∧ ((gel g + t * TU : ℕ) : ℝ) / F.T ≤ ge' F C g t p y ∧
      ge' F C g t p y ≤ ((geh g + t * TU : ℕ) : ℝ) / F.T ∧ gs' F C g t p y ≤ ge' F C g t p y := by
  have T0 := hF.rT_pos
  have e : ∀ a : ℕ, ((a + t * TU : ℕ) : ℝ) / F.T = a / F.T + F.n * t := by
    intro a; push_cast; rw [← hF.rTnR]; field_simp
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.rng y hy p hp
  simp only [e, gs', ge']
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem GR.pos (hF : F.OK) {g : ℕ} (h : GR F C Y g) {y : PQ} (hy : y ∈ Y) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (0 ≤ gzs F C g p y ∧ gzs F C g p y ≤ 4 * F.n) ∧ 0 ≤ gze F C g p y ∧ gze F C g p y ≤ 4 * F.n := by
  have T0 := hF.rT_pos
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.rng y hy p hp
  have a0 : (0 : ℝ) ≤ (gsl g : ℝ) / F.T := div_nonneg (Nat.cast_nonneg _) T0.le
  have a1 : ((geh g : ℕ) : ℝ) / F.T ≤ 4 * F.n := by
    rw [div_le_iff₀ T0, mul_assoc, mul_comm (F.n : ℝ), hF.rTnR]
    have := geh_lt g; have := tu44
    exact_mod_cast (by omega : geh g ≤ 4 * TU)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem GR.arc_mem (hF : F.OK) {g : ℕ} (h : GR F C Y g) {y : PQ} (hy : y ∈ Y) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    rad (gsl g) ≤ cen (gi g) (gsl g) (geh g) y - Disks.hw (nsq y) (Rn (ptI (gi g)) y) (C.rr p) ∧ cen (gi g) (gsl g) (geh g) y + Disks.hw (nsq y) (Rn (ptI (gi g)) y) (C.rr p) ≤ rad (geh g) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.rng y hy p hp
  exact ⟨(cell_mono hF).1.2 h1, (cell_mono hF).2.2 h4⟩
theorem GR.cen_mem (hF : F.OK) {g : ℕ} (h : GR F C Y g) {y : PQ} (hy : y ∈ Y) : rad (gsl g) ≤ cen (gi g) (gsl g) (geh g) y ∧ cen (gi g) (gsl g) (geh g) y ≤ rad (geh g) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.rng y hy 0 (by simp)
  have hn := hF.rn_pos; have hp := Real.pi_pos
  have h0 : 0 ≤ Disks.hw (nsq y) (Rn (ptI (gi g)) y) (C.rr 0) := Real.arccos_nonneg _
  constructor
  · refine (cell_mono hF).1.2 (h1.trans ?_)
    unfold gzs zs st; gcongr; linarith
  · refine (cell_mono hF).2.2 (le_trans ?_ h4)
    unfold gze ze en; gcongr; linarith

/-- type of a pair in the direction `d`, from the flags: `1` end of `a` and start of `b` cancel, `2` end of `b` and start of `a`, `3` both ends of `a` (its arc is swallowed),
`4` both ends of `b`, `0` none -/
def ct (d ea eb : ℕ) : ℕ :=
  if gfE ea = d + 1 ∧ gfS eb = d + 4 then 1 else if gfE eb = d + 4 ∧ gfS ea = d + 1 then 2 else if gfE ea = d + 1 ∧ gfS ea = d + 1 then 3 else if gfE eb = d + 4 ∧ gfS eb = d + 4 then 4 else 0
/-- the record whose end cancels, and the one whose start cancels -/
def eE (d ea eb : ℕ) : ℕ := if gfE ea = d + 1 then ea else eb
def eS (d ea eb : ℕ) : ℕ := if gfS ea = d + 1 then ea else eb
/-- the ends that cancel -/
def CC (F : Fmt) (C : Cell) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → PQ) (d ea eb : ℕ) (p : ℝ) (i : ℤ) : ℝ :=
  if ct d ea eb = 0 then 0 else dE F C μ E (eE d ea eb) p i - dB F C μ E (eS d ea eb) p i

/-- the turns of a pair are fine -/
structure PairF (C : Cell) (Y : Set PQ) (ea eb t t' : ℕ) : Prop where
  tt : t ≤ 1 ∧ t' ≤ 1
  near : ∀ y ∈ Y, ∀ p ∈ Set.Icc (0 : ℝ) 1, |(cen (gi ea) (gsl ea) (geh ea) y + 2 * Real.pi * t) - (cen (gi eb) (gsl eb) (geh eb) y + 2 * Real.pi * t')| +
    Disks.hw (nsq y) (Rn (ptI (gi ea)) y) (C.rr p) + Disks.hw (nsq y) (Rn (ptI (gi eb)) y) (C.rr p) < 2 * Real.pi
/-- what a successful step for a pair says: `v` is deposited for the lens and the ends left out in the first pass -/
structure PairOK (F : Fmt) (C : Cell) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → PQ) (Y : Set PQ) (d ea eb t t' : ℕ) (s s' : PS) : Prop where
  ok : s.ok = true
  f : PairF C Y ea eb t t'
  nc : s'.nc = s.nc + if ct d ea eb = 0 then 0 else 1
  good : ∃ v : ℝ → ℤ → ℝ, (∀ N a, Good F N s.A a → Good F (N + 2 * (F.n + 2)) s'.A fun p i => a p i + v p i) ∧
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i, v p i = LS F C μ E ea eb t t' p i - CC F C μ E d ea eb p i

section
variable [IsProbabilityMeasure μ] {d ea eb t t' : ℕ} {p : ℝ}
/-- the lens is `[start of b, end of a]` -/
theorem LS_can (hR : Pts μ E Y) (hF : F.OK) (ga : GR F C Y ea) (gb : GR F C Y eb) (ht : t ≤ 1) (ht' : t' ≤ 1)
    (h1 : gsh ea + t * TU ≤ gsl eb + t' * TU) (h2 : gsh eb + t' * TU ≤ gel ea + t * TU) (h3 : geh ea + t * TU ≤ gel eb + t' * TU) (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) :
    LS F C μ E ea eb t t' p i = dE F C μ E ea p i + t - (dB F C μ E eb p i + t') := by
  have T0 := hF.rT_pos
  have hn : 0 < F.n := by have := hF.n64; omega
  have m : ∀ {u v : ℕ}, u ≤ v → (u : ℝ) / F.T ≤ (v : ℝ) / F.T := fun h => div_le_div_of_nonneg_right (by exact_mod_cast h) T0.le
  have m1 := m h1; have m2 := m h2; have m3 := m h3
  have ey : ∀ y ∈ Y, lst (gs' F C ea t p) (gs' F C eb t' p) y = gs' F C eb t' p y ∧
      len (gs' F C ea t p) (ge' F C ea t p) (gs' F C eb t' p) (ge' F C eb t' p) y = ge' F C ea t p y := by
    intro y hy
    obtain ⟨a1, a2, a3, a4, a5⟩ := ga.shift hF t hy hp
    obtain ⟨b1, b2, b3, b4, b5⟩ := gb.shift hF t' hy hp
    have l1 : lst (gs' F C ea t p) (gs' F C eb t' p) y = gs' F C eb t' p y := max_eq_right (by linarith)
    refine ⟨l1, ?_⟩
    unfold len; rw [l1, min_eq_left (by linarith), max_eq_right (by linarith)]
  unfold LS
  rw [arcStr_dg, dg_congr (hR.mem.mono fun ω hy => (ey _ hy).1), dg_congr (hR.mem.mono fun ω hy => (ey _ hy).2)]
  unfold gs' ge' dE dB
  rw [dg_shift hn (hR.mem.mono fun ω hy => (ga.pos hF hy hp).2) ht, dg_shift hn (hR.mem.mono fun ω hy => (gb.pos hF hy hp).1) ht']

/-- the lens is `[start of a, end of b]` -/
theorem LS_can' (hR : Pts μ E Y) (hF : F.OK) (ga : GR F C Y ea) (gb : GR F C Y eb) (ht : t ≤ 1) (ht' : t' ≤ 1)
    (h1 : gsh eb + t' * TU ≤ gsl ea + t * TU) (h2 : gsh ea + t * TU ≤ gel eb + t' * TU) (h3 : geh eb + t' * TU ≤ gel ea + t * TU) (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) :
    LS F C μ E ea eb t t' p i = dE F C μ E eb p i + t' - (dB F C μ E ea p i + t) := by
  rw [← LS_can hR hF gb ga ht' ht h1 h2 h3 hp i]
  have e1 : ∀ u v : PQ → ℝ, lst u v = lst v u := fun u v => by funext y; exact max_comm _ _
  have e2 : ∀ s e s' e' : PQ → ℝ, len s e s' e' = len s' e' s e := fun s e s' e' => by funext y; unfold len; rw [e1 s s', min_comm]
  unfold LS; rw [e1 (gs' F C ea t p), e2 (gs' F C ea t p)]

omit [IsProbabilityMeasure μ] in
/-- empty lens -/
theorem LS_empty (hR : Pts μ E Y) (hF : F.OK) (ga : GR F C Y ea) (gb : GR F C Y eb)
    (h : geh ea + t * TU ≤ gsl eb + t' * TU ∨ geh eb + t' * TU ≤ gsl ea + t * TU) (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) : LS F C μ E ea eb t t' p i = 0 := by
  have T0 := hF.rT_pos
  have m : ∀ {u v : ℕ}, u ≤ v → (u : ℝ) / F.T ≤ (v : ℝ) / F.T := fun h => div_le_div_of_nonneg_right (by exact_mod_cast h) T0.le
  unfold LS
  rw [arcStr_dg, sub_eq_zero]
  refine dg_congr (hR.mem.mono fun ω hy => ?_) i
  generalize E ω = y at hy ⊢
  obtain ⟨a1, a2, a3, a4, a5⟩ := ga.shift hF t hy hp
  obtain ⟨b1, b2, b3, b4, b5⟩ := gb.shift hF t' hy hp
  unfold len
  refine max_eq_left ?_
  unfold lst
  rcases h with h | h
  · have := m h; exact (min_le_left _ _).trans (le_trans (by linarith) (le_max_right _ _))
  · have := m h; exact (min_le_right _ _).trans (le_trans (by linarith) (le_max_left _ _))

/-- two intervals of which only ranges are known, in numbers -/
theorem crude_aux (hR : Pts μ E Y) (hF : F.OK) {sa sa' ea ea' sb sb' eb eb' : ℕ} {S K S' K' : ℝ → PQ → ℝ} (mS : ∀ p, Measurable (S p)) (mE : ∀ p, Measurable (K p))
    (mS' : ∀ p, Measurable (S' p)) (mE' : ∀ p, Measurable (K' p))
    (ha : ∀ y ∈ Y, ∀ p ∈ Set.Icc (0 : ℝ) 1, (sa : ℝ) / F.T ≤ S p y ∧ S p y ≤ (sa' : ℝ) / F.T ∧ (ea : ℝ) / F.T ≤ K p y ∧ K p y ≤ (ea' : ℝ) / F.T ∧ S p y ≤ K p y)
    (hb : ∀ y ∈ Y, ∀ p ∈ Set.Icc (0 : ℝ) 1, (sb : ℝ) / F.T ≤ S' p y ∧ S' p y ≤ (sb' : ℝ) / F.T ∧ (eb : ℝ) / F.T ≤ K' p y ∧ K' p y ≤ (eb' : ℝ) / F.T ∧ S' p y ≤ K' p y)
    (h1 : max sa sb ≤ max sa' sb') (h2 : min ea eb ≤ min ea' eb') (h3 : max sa sb < min ea' eb') (h4 : ea' ≤ 4 * TU) (h5 : eb' ≤ 4 * TU) (h6 : min ea' eb' ≤ max sa sb + TU)
    {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (hN : Good F N A a) :
    Good F (N + (F.n + 2)) (ucrude F true (max sa sb) (max sa' sb') (min ea eb) (min ea' eb') A)
      fun p i => a p i + sgn true * (dg μ F.n (fun ω => len (S p) (K p) (S' p) (K' p) (E ω)) i - dg μ F.n (fun ω => lst (S p) (S' p) (E ω)) i) := by
  have T0 := hF.rT_pos
  have m : ∀ {u v : ℕ}, u ≤ v → (u : ℝ) / F.T ≤ (v : ℝ) / F.T := fun h => div_le_div_of_nonneg_right (by exact_mod_cast h) T0.le
  have m' : ∀ {u v : ℕ}, (u : ℝ) / F.T ≤ (v : ℝ) / F.T → u ≤ v := fun h => by exact_mod_cast (div_le_div_iff_of_pos_right T0).1 h
  have z1 : ∀ u : ℕ, u ≤ 4 * TU → (u : ℝ) / F.T ≤ 4 * F.n := fun u hu => by
    rw [div_le_iff₀ T0, mul_assoc, mul_comm (F.n : ℝ), hF.rTnR]; exact_mod_cast hu
  have z2 := z1 _ h4
  have z3 := z1 _ h5
  refine hN.ucrude hF (μ := μ) true h1 h2 h3 ((min_le_left _ _).trans h4) h6 (s := fun p ω => lst (S p) (S' p) (E ω)) (e := fun p ω => len (S p) (K p) (S' p) (K' p) (E ω))
    (fun p => ((mS _).max (mS' _)).comp hR.meas) (fun p => (((mS _).max (mS' _)).max ((mE _).min (mE' _))).comp hR.meas) fun p hp => hR.mem.mono fun ω hy => ?_
  generalize E ω = y at hy ⊢
  obtain ⟨a1, a2, a3, a4, a5⟩ := ha y hy p hp
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb y hy p hp
  have z0 : 0 ≤ S p y := le_trans (div_nonneg (Nat.cast_nonneg _) T0.le) a1
  have L1 : ((max sa sb : ℕ) : ℝ) / F.T ≤ lst (S p) (S' p) y := by
    rcases max_choice sa sb with e | e <;> rw [e]
    · exact a1.trans (le_max_left _ _)
    · exact b1.trans (le_max_right _ _)
  have L2 : lst (S p) (S' p) y ≤ ((max sa' sb' : ℕ) : ℝ) / F.T := max_le (a2.trans (m (le_max_left _ _))) (b2.trans (m (le_max_right _ _)))
  have L3 : ((min ea eb : ℕ) : ℝ) / F.T ≤ min (K p y) (K' p y) := le_min ((m (min_le_left _ _)).trans a3) ((m (min_le_right _ _)).trans b3)
  have L4 : min (K p y) (K' p y) ≤ ((min ea' eb' : ℕ) : ℝ) / F.T := by
    rcases min_choice ea' eb' with e | e <;> rw [e]
    · exact (min_le_left _ _).trans a4
    · exact (min_le_right _ _).trans b4
  have L0 : 0 ≤ lst (S p) (S' p) y := z0.trans (le_max_left _ _)
  have L5 : lst (S p) (S' p) y ≤ 4 * F.n := max_le (by linarith) (by linarith)
  refine ⟨L0, max_le L5 ((min_le_left _ _).trans (by linarith)), le_max_left _ _, ?_⟩
  rcases le_total (min (K p y) (K' p y)) (lst (S p) (S' p) y) with h | h
  · exact Or.inl ⟨(max_eq_left h).symm, m' (L3.trans (h.trans L2))⟩
  · have e : len (S p) (K p) (S' p) (K' p) y = min (K p y) (K' p y) := max_eq_right h
    rw [e]; exact Or.inr ⟨L1, L2, L3, L4⟩

theorem crude_num {T M u v sa sa' ea ea' sb sb' eb eb' : ℕ} (g1 : ea' < M) (g2 : eb' < M) (g3 : M ≤ 3 * T) (u1 : u ≤ T) (u2 : v ≤ T) (a1 : sa ≤ sa') (a2 : ea ≤ ea') (a3 : sa < ea') (a4 : ea' < sa + T)
    (b1 : sb ≤ sb') (b2 : eb ≤ eb') (b3 : sb < eb') (h1 : sb + v < ea' + u) (h2 : sa + u < eb' + v) :
    max (sa + u) (sb + v) ≤ max (sa' + u) (sb' + v) ∧ min (ea + u) (eb + v) ≤ min (ea' + u) (eb' + v) ∧ max (sa + u) (sb + v) < min (ea' + u) (eb' + v) ∧ ea' + u ≤ 4 * T ∧ eb' + v ≤ 4 * T ∧
      min (ea' + u) (eb' + v) ≤ max (sa + u) (sb + v) + T := by omega

theorem LS_crude (hR : Pts μ E Y) (hF : F.OK) (ga : GR F C Y ea) (gb : GR F C Y eb) (ht : t ≤ 1) (ht' : t' ≤ 1)
    (h1 : gsl eb + t' * TU < geh ea + t * TU) (h2 : gsl ea + t * TU < geh eb + t' * TU) {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (hN : Good F N A a) :
    Good F (N + (F.n + 2)) (ucrude F true (max (gsl ea + t * TU) (gsl eb + t' * TU)) (max (gsh ea + t * TU) (gsh eb + t' * TU))
      (min (gel ea + t * TU) (gel eb + t' * TU)) (min (geh ea + t * TU) (geh eb + t' * TU)) A) fun p i => a p i + LS F C μ E ea eb t t' p i := by
  have u1 : t * TU ≤ TU := (Nat.mul_le_mul_right TU ht).trans (Nat.one_mul TU).le
  have u2 : t' * TU ≤ TU := (Nat.mul_le_mul_right TU ht').trans (Nat.one_mul TU).le
  have mS : ∀ g t p, Measurable (gs' F C g t p) := fun g t p => (measurable_zs F C _ _ _ p).add_const _
  have mE : ∀ g t p, Measurable (ge' F C g t p) := fun g t p => (measurable_ze F C _ _ _ p).add_const _
  have e : (fun p i => a p i + LS F C μ E ea eb t t' p i) = fun p i => a p i + sgn true * (dg μ F.n (fun ω => len (gs' F C ea t p) (ge' F C ea t p) (gs' F C eb t' p) (ge' F C eb t' p) (E ω)) i -
      dg μ F.n (fun ω => lst (gs' F C ea t p) (gs' F C eb t' p) (E ω)) i) := by
    funext p i; unfold LS; rw [arcStr_dg]; simp only [sgn, if_true, one_mul]
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := crude_num (geh_lt ea) (geh_lt eb) tu44 u1 u2 ga.hs ga.he ga.lt ga.turn gb.hs gb.he gb.lt h1 h2
  rw [e]
  exact crude_aux hR hF (mS _ _) (mE _ _) (mS _ _) (mE _ _) (fun y hy p hp => ga.shift hF t hy hp) (fun y hy p hp => gb.shift hF t' hy hp)
    n1 n2 n3 n4 n5 n6 hN
end
end SigmaFifteen.Num.Rg
