import Solutions.Sigma15.SxRh2
import Solutions.Sigma15.SxRg10
/-!
# Up to 16384 tiles: The integer checker, better units: one step of the second pass
Copy of `NumRh3.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF.Rg
open SigmaFifteen.Num hiding sq
open SigmaFifteen.Num.Rg SigmaFifteen.NF
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs
attribute [local irreducible] STEP TU ucrude uend endP NF.utan NF.ugap endOK
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {S : Set (PQ × ℝ × ℝ)} {φ : Ω → ℝ × ℝ}
variable {C : Cell} {F : Fmt} {Y : Set PQ}

/-! ### Tests -/








/-! ### Lenses -/
omit [IsProbabilityMeasure μ] in
theorem LS_symm (ea eb t t' : ℕ) (p : ℝ) (i : ℤ) : LS F C μ E ea eb t t' p i = LS F C μ E eb ea t' t p i := by
  have e1 : ∀ u v : PQ → ℝ, lst u v = lst v u := fun u v => by funext y; exact max_comm _ _
  have e2 : ∀ s e s' e' : PQ → ℝ, len s e s' e' = len s' e' s e := fun s e s' e' => by funext y; unfold len; rw [e1 s s', min_comm]
  unfold LS; rw [e1 (gs' F C ea t p), e2 (gs' F C ea t p)]

section
variable {ea eb t t' : ℕ} {p : ℝ}
/-- a swallowed arc: the lens is the arc of `a` -/
theorem LS_sw (hR : Pts μ E Y) (hF : F.OK) (ga : GR F C Y ea) (gb : GR F C Y eb) (ht : t ≤ 1)
    (h1 : gsh eb + t' * TU ≤ gsl ea + t * TU) (h3 : geh ea + t * TU ≤ gel eb + t' * TU) (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) :
    LS F C μ E ea eb t t' p i = dE F C μ E ea p i - dB F C μ E ea p i := by
  have T0 := hF.rT_pos
  have hn : 0 < F.n := by have := hF.n64; omega
  have m : ∀ {u v : ℕ}, u ≤ v → (u : ℝ) / F.T ≤ (v : ℝ) / F.T := fun h => div_le_div_of_nonneg_right (by exact_mod_cast h) T0.le
  have m1 := m h1; have m3 := m h3
  have ey : ∀ y ∈ Y, lst (gs' F C ea t p) (gs' F C eb t' p) y = gs' F C ea t p y ∧ len (gs' F C ea t p) (ge' F C ea t p) (gs' F C eb t' p) (ge' F C eb t' p) y = ge' F C ea t p y := by
    intro y hy
    obtain ⟨a1, a2, a3, a4, a5⟩ := ga.shift hF t hy hp
    obtain ⟨b1, b2, b3, b4, b5⟩ := gb.shift hF t' hy hp
    have l1 : lst (gs' F C ea t p) (gs' F C eb t' p) y = gs' F C ea t p y := max_eq_left (by linarith)
    refine ⟨l1, ?_⟩
    unfold len; rw [l1, min_eq_left (by linarith), max_eq_right (by linarith)]
  unfold LS
  rw [arcStr_dg, dg_congr (hR.mem.mono fun ω hy => (ey _ hy).1), dg_congr (hR.mem.mono fun ω hy => (ey _ hy).2)]
  unfold gs' ge' dE dB
  rw [dg_shift hn (hR.mem.mono fun ω hy => (ga.pos hF hy hp).2) ht, dg_shift hn (hR.mem.mono fun ω hy => (ga.pos hF hy hp).1) ht]; ring

omit [IsProbabilityMeasure μ] in
/-- the lens is `[start of b, max (start of b, end of a)]` -/
theorem LS_max (hR : Pts μ E Y) (hF : F.OK) (ga : GR F C Y ea) (gb : GR F C Y eb)
    (h1 : gsh ea + t * TU ≤ gsl eb + t' * TU) (h3 : geh ea + t * TU ≤ gel eb + t' * TU) (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) :
    LS F C μ E ea eb t t' p i = dg μ F.n (fun ω => max (gs' F C eb t' p (E ω)) (ge' F C ea t p (E ω))) i - dg μ F.n (fun ω => gs' F C eb t' p (E ω)) i := by
  have T0 := hF.rT_pos
  have m : ∀ {u v : ℕ}, u ≤ v → (u : ℝ) / F.T ≤ (v : ℝ) / F.T := fun h => div_le_div_of_nonneg_right (by exact_mod_cast h) T0.le
  have m1 := m h1; have m3 := m h3
  have ey : ∀ y ∈ Y, lst (gs' F C ea t p) (gs' F C eb t' p) y = gs' F C eb t' p y ∧
      len (gs' F C ea t p) (ge' F C ea t p) (gs' F C eb t' p) (ge' F C eb t' p) y = max (gs' F C eb t' p y) (ge' F C ea t p y) := by
    intro y hy
    obtain ⟨a1, a2, a3, a4, a5⟩ := ga.shift hF t hy hp
    obtain ⟨b1, b2, b3, b4, b5⟩ := gb.shift hF t' hy hp
    have l1 : lst (gs' F C ea t p) (gs' F C eb t' p) y = gs' F C eb t' p y := max_eq_right (by linarith)
    refine ⟨l1, ?_⟩
    unfold len; rw [l1, min_eq_left (by linarith)]
  unfold LS
  rw [arcStr_dg, dg_congr (hR.mem.mono fun ω hy => (ey _ hy).1), dg_congr (hR.mem.mono fun ω hy => (ey _ hy).2)]
end

/-! ### Gaps -/
/-- a linear end with the hint `h` and the range `[lo, hi]` -/
def Lin (F : Fmt) (S : Set (PQ × ℝ × ℝ)) (z : ℝ → PQ → ℝ) (h lo hi : ℕ) : Prop :=
  ∃ k, endOK h k = true ∧ lo = (endP h k).lo ∧ hi = (endP h k).hi ∧ ∀ y u v, (y, u, v) ∈ S → ∀ p ∈ Set.Icc (0 : ℝ) 1, |z p y - posE h u v p / F.T| ≤ k / F.T
/-- both ends of the record `g` are linear, with the hints of the disk record `h` -/
def LR (F : Fmt) (C : Cell) (S : Set (PQ × ℝ × ℝ)) (g h : ℕ) : Prop :=
  ∃ ks ke, endOK (rf h 49 125) ks = true ∧ endOK (rf h 174 125) ke = true ∧ gsl g = (endP (rf h 49 125) ks).lo ∧ gsh g = (endP (rf h 49 125) ks).hi ∧
    gel g = (endP (rf h 174 125) ke).lo ∧ geh g = (endP (rf h 174 125) ke).hi ∧
    ∀ y u v, (y, u, v) ∈ S → ∀ p ∈ Set.Icc (0 : ℝ) 1, |gzs F C g p y - posE (rf h 49 125) u v p / F.T| ≤ ks / F.T ∧ |gze F C g p y - posE (rf h 174 125) u v p / F.T| ≤ ke / F.T

theorem LR.start {g h : ℕ} (H : LR F C S g h) : Lin F S (gzs F C g) (rf h 49 125) (gsl g) (gsh g) := by
  obtain ⟨ks, ke, h1, h2, h3, h4, h5, h6, h7⟩ := H; exact ⟨ks, h1, h3, h4, fun y u v hS p hp => (h7 y u v hS p hp).1⟩
theorem LR.stop {g h : ℕ} (H : LR F C S g h) : Lin F S (gze F C g) (rf h 174 125) (gel g) (geh g) := by
  obtain ⟨ks, ke, h1, h2, h3, h4, h5, h6, h7⟩ := H; exact ⟨ke, h2, h5, h6, fun y u v hS p hp => (h7 y u v hS p hp).2⟩

theorem gap_good (hL : Law μ S E φ) (hF : F.OK) {za zb : ℝ → PQ → ℝ} {ha la la' hb lb lb' t t' : ℕ} (Ha : Lin F S za ha la la') (Hb : Lin F S zb hb lb lb') (ma : ∀ p, Measurable (za p))
    (mb : ∀ p, Measurable (zb p)) (ht : t ≤ 1) (ht' : t' ≤ 1) (n1 : la' + t * TU ≤ 4 * TU) (n2 : lb' + t' * TU ≤ 4 * TU) (n3 : max (la' + t * TU) (lb' + t' * TU) ≤ la + t * TU + TU)
    {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (hN : Good F N A a) :
    Good F (N + (F.n + 2)) (NF.ugap F true ha hb (la + t * TU) (la' + t * TU) (lb + t' * TU) (lb' + t' * TU) (t * TU) (t' * TU) A)
      fun p i => a p i + sgn true * (dg μ F.n (fun ω => max (za p (E ω) + F.n * t) (zb p (E ω) + F.n * t')) i - dg μ F.n (fun ω => za p (E ω) + F.n * t) i) := by
  obtain ⟨ka, a1, rfl, rfl, a2⟩ := Ha
  obtain ⟨kb, b1, rfl, rfl, b2⟩ := Hb
  have T0 := hF.rT_pos
  have tt : ∀ {t : ℕ}, t ≤ 1 → t * TU = 0 ∨ t * TU = TU := fun {t} h => by
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · exact Or.inl (Nat.zero_mul _)
    · exact Or.inr (Nat.one_mul _)
  have e : ∀ (z P : ℝ) (t : ℕ), z + F.n * t - (P + ((t * TU : ℕ) : ℝ)) / F.T = z - P / F.T := fun z P t => by
    push_cast; rw [← hF.rTnR]; field_simp; ring
  exact hN.ugap hF (μ := μ) true a1 b1 (tt ht) (tt ht') ⟨n1, n2⟩ n3 hL.law (za := fun p ω => za p (E ω) + F.n * t) (zb := fun p ω => zb p (E ω) + F.n * t')
    (fun p => ((ma p).comp hL.meas).add_const _) (fun p => ((mb p).comp hL.meas).add_const _)
    (fun p hp => hL.mem.mono fun ω h => by rw [e]; exact a2 _ _ _ h p hp) (fun p hp => hL.mem.mono fun ω h => by rw [e]; exact b2 _ _ _ h p hp)

theorem gap_num {T M u v sa sa' ea ea' sb sb' eb' : ℕ} (g1 : ea' < M) (g2 : eb' < M) (g3 : M ≤ 3 * T) (u1 : u ≤ T) (u2 : v ≤ T) (a1 : sa ≤ sa') (a3 : sa' ≤ ea') (a4 : sa ≤ ea) (a5 : ea' < sa + T)
    (b3 : sb' ≤ eb') (b5 : eb' < sb + T) (h1 : eb' + v < sa + u + T) (h2 : ea' + u < sb + v + T) :
    ea' + u ≤ 4 * T ∧ sb' + v ≤ 4 * T ∧ max (ea' + u) (sb' + v) ≤ ea + u + T ∧ max (sb' + v) (ea' + u) ≤ sb + v + T := by omega

/-- the two gaps of the end of `a` and the start of `b` -/
theorem two_gaps (hL : Law μ S E φ) (hF : F.OK) {ea eb ha hb t t' : ℕ} (ga : GR F C Y ea) (gb : GR F C Y eb) (La : LR F C S ea ha) (Lb : LR F C S eb hb) (ht : t ≤ 1) (ht' : t' ≤ 1)
    (n1 : geh eb + t' * TU < gsl ea + t * TU + TU) (n2 : geh ea + t * TU < gsl eb + t' * TU + TU) {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (hN : Good F N A a) :
    Good F (N + (F.n + 2)) (NF.ugap F true (rf ha 174 125) (rf hb 49 125) (gel ea + t * TU) (geh ea + t * TU) (gsl eb + t' * TU) (gsh eb + t' * TU) (t * TU) (t' * TU) A)
      (fun p i => a p i + (dg μ F.n (fun ω => max (gs' F C eb t' p (E ω)) (ge' F C ea t p (E ω))) i - dg μ F.n (fun ω => ge' F C ea t p (E ω)) i)) ∧
    Good F (N + (F.n + 2)) (NF.ugap F true (rf hb 49 125) (rf ha 174 125) (gsl eb + t' * TU) (gsh eb + t' * TU) (gel ea + t * TU) (geh ea + t * TU) (t' * TU) (t * TU) A)
      (fun p i => a p i + (dg μ F.n (fun ω => max (gs' F C eb t' p (E ω)) (ge' F C ea t p (E ω))) i - dg μ F.n (fun ω => gs' F C eb t' p (E ω)) i)) := by
  have u1 : t * TU ≤ TU := (Nat.mul_le_mul_right TU ht).trans (Nat.one_mul TU).le
  have u2 : t' * TU ≤ TU := (Nat.mul_le_mul_right TU ht').trans (Nat.one_mul TU).le
  obtain ⟨m1, m2, m3, m4⟩ := gap_num (geh_lt ea) (geh_lt eb) tu44 u1 u2 ga.hs ga.sh ga.sl ga.turn gb.sh gb.turn n1 n2
  have me : ∀ g p, Measurable (gze F C g p) := fun g p => measurable_ze F C _ _ _ p
  have ms : ∀ g p, Measurable (gzs F C g p) := fun g p => measurable_zs F C _ _ _ p
  have G1 := gap_good hL hF La.stop Lb.start (me ea) (ms eb) ht ht' m1 m2 m3 hN
  have G2 := gap_good hL hF Lb.start La.stop (ms eb) (me ea) ht' ht m2 m1 m4 hN
  have s1 : ∀ x : ℝ, sgn true * x = x := fun x => by simp [sgn]
  simp only [s1] at G1 G2
  have c : ∀ p ω, max (gze F C ea p (E ω) + F.n * t) (gzs F C eb p (E ω) + F.n * t') = max (gzs F C eb p (E ω) + F.n * t') (gze F C ea p (E ω) + F.n * t) := fun p ω => max_comm _ _
  simp only [c] at G1
  exact ⟨G1, G2⟩

/-! ### One pair -/

end SigmaFifteen.NF.Rg
