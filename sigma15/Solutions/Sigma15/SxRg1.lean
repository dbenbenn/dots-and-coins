import Solutions.Sigma15.SxGeo6
/-!
# Up to 16384 tiles: the arc of one disk from signs at two angles
Copy of `NumRg1.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF.Rg
open SigmaFifteen.Num hiding sq
open SigmaFifteen.Num.Rg SigmaFifteen.NF
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Disks Model

/-- the polar angle of the center of the disk, near `m` -/
theorem center_spec (m : ℝ) (l y : PQ) : y - l = circ √(nsq (y - l)) (lift m (y - l)) := lift_spec m _

theorem GG_eq {r α R φ : ℝ} {l y : PQ} (h : y - l = circ R φ) : GG r α l y = r ^ 2 + R ^ 2 - 2 * r * R * Real.cos (α - φ) - nsq y := by
  unfold GG; rw [show circ r α + l - y = circ r α - (y - l) by abel, h, nsq_circ_sub]

theorem VV_eq {α R φ : ℝ} {l y : PQ} (h : y - l = circ R φ) : VV α l y = R * Real.sin (α - φ) := by
  have h0 : √3 ≠ 0 := by positivity
  have e : l - y = -(circ R φ) := by rw [← h]; abel
  unfold VV; rw [e, Real.sin_sub]
  simp only [circ, Prod.fst_neg, Prod.snd_neg]
  field_simp; ring

/-- an angle between two signs of the sine -/
theorem between {φ a b : ℝ} (h0 : a ≤ b) (sa : Real.sin (a - φ) < 0) (sb : 0 < Real.sin (b - φ)) :
    ∃ m : ℤ, a < φ + m * (2 * Real.pi) ∧ φ + m * (2 * Real.pi) < b := by
  obtain ⟨m, hm⟩ := exists_turn (φ - a)
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  have s1 : 0 < Real.sin (φ - a + m * (2 * Real.pi)) := by
    rw [Real.sin_add_int_mul_two_pi, ← neg_sub a φ, Real.sin_neg]; linarith
  have t0 : 0 < φ - a + m * (2 * Real.pi) := by
    by_contra hc; exact absurd s1 (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hc) m1))
  refine ⟨m, by linarith, ?_⟩
  by_contra hc
  have s2 : 0 < Real.sin (b - φ + (-m : ℤ) * (2 * Real.pi)) := by rw [Real.sin_add_int_mul_two_pi]; exact sb
  push_cast at s2
  exact absurd s2 (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)))

theorem lt_pi_of_sin {x : ℝ} (h : x < 2 * Real.pi) (hs : 0 < Real.sin x) : x < Real.pi := by
  by_contra hc; push Not at hc
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := x - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at this; linarith
/-- the lifted angle itself lies between the signs, at most a half turn from both -/
theorem lift_between {a b s e : ℝ} {l y : PQ} (hR : 0 < nsq (y - l)) (has : a ≤ s) (hse : s ≤ e) (heb : e ≤ b) (hab : b - a < 2 * Real.pi)
    (hs : VV s l y < 0) (he : 0 < VV e l y) : s < lift ((a + b) / 2) (y - l) ∧ lift ((a + b) / 2) (y - l) < e ∧
      lift ((a + b) / 2) (y - l) - s < Real.pi ∧ e - lift ((a + b) / 2) (y - l) < Real.pi := by
  have hc := center_spec ((a + b) / 2) l y
  have hr := abs_le.1 (lift_range ((a + b) / 2) (y - l))
  have hR' := Real.sqrt_pos.2 hR
  rw [VV_eq hc] at hs he
  have hs := neg_of_mul_neg_right hs hR'.le
  have he := pos_of_mul_pos_right he hR'.le
  obtain ⟨m, h1, h2⟩ := between hse hs he
  have hp := Real.pi_pos
  have m0 : m = 0 := by
    have a1 : (m : ℝ) < 1 := by by_contra h; push Not at h; nlinarith
    have a2 : (-1 : ℝ) < m := by by_contra h; push Not at h; nlinarith
    have a3 : m < 1 := by exact_mod_cast a1
    have a4 : -1 < m := by exact_mod_cast a2
    omega
  simp only [m0, Int.cast_zero, zero_mul, add_zero] at h1 h2
  refine ⟨h1, h2, lt_pi_of_sin (by linarith) ?_, lt_pi_of_sin (by linarith) he⟩
  rw [← neg_sub, Real.sin_neg]; linarith

theorem GG_cos {r α R φ : ℝ} {l y : PQ} (hr : 0 < r) (hR : 0 < R) (h : y - l = circ R φ) :
    GG r α l y = 2 * r * R * (gc (nsq y) R r - Real.cos (α - φ)) := by
  rw [GG_eq h]; unfold gc; field_simp; ring

/-- outside the disk, at most a half turn from the center: beyond the end -/
theorem hw_le_of_GG {r α R φ : ℝ} {l y : PQ} (hr : 0 < r) (hR : 0 < R) (h : y - l = circ R φ) (hα : |α - φ| ≤ Real.pi) (hG : 0 ≤ GG r α l y) : hw (nsq y) R r ≤ |α - φ| := by
  rw [GG_cos hr hR h] at hG
  have := nonneg_of_mul_nonneg_right hG (by positivity)
  unfold hw
  rw [← Real.arccos_cos (abs_nonneg _) hα, Real.cos_abs]
  exact Real.arccos_le_arccos (by linarith)
theorem le_hw_of_GG {r α R φ : ℝ} {l y : PQ} (hr : 0 < r) (hR : 0 < R) (h : y - l = circ R φ) (hα : |α - φ| ≤ Real.pi) (hG : GG r α l y ≤ 0) : |α - φ| ≤ hw (nsq y) R r := by
  rw [GG_cos hr hR h] at hG
  have : gc (nsq y) R r - Real.cos (α - φ) ≤ 0 := by by_contra hc; push Not at hc; have : 0 < 2 * r * R * (gc (nsq y) R r - Real.cos (α - φ)) := by positivity
                                                     linarith
  unfold hw
  rw [← Real.arccos_cos (abs_nonneg _) hα, Real.cos_abs]
  exact Real.arccos_le_arccos (by linarith)

/-! ### Positions -/
theorem TU_pos : (0 : ℝ) < TU := by norm_num [TU, NA, STEP]
theorem _root_.SigmaFifteen.NF.Fmt.OK.rT_pos {F : Fmt} (hF : F.OK) : (0 : ℝ) < F.T := by
  have h : 0 < F.T := by
    rcases Nat.eq_zero_or_pos F.T with h | h
    · have := hF.dvd; rw [h, zero_mul] at this; have := TU_pos; rw [← ‹0 = TU›] at this; simp at this
    · exact h
  exact_mod_cast h
theorem _root_.SigmaFifteen.NF.Fmt.OK.rTnR {F : Fmt} (hF : F.OK) : (F.T : ℝ) * F.n = TU := by exact_mod_cast hF.dvd
theorem _root_.SigmaFifteen.NF.Fmt.OK.rn_pos {F : Fmt} (hF : F.OK) : (0 : ℝ) < F.n := by have := hF.n64; exact_mod_cast (by omega : 0 < F.n)
theorem rad_cell {F : Fmt} (hF : F.OK) (u : ℝ) : F.n * rad u / (2 * Real.pi) = u / F.T := by
  have h1 := hF.rT_pos; have h2 := hF.rn_pos; have h3 := hF.rTnR; have hp := Real.pi_pos
  unfold rad; rw [← h3]; field_simp
theorem rad_le {u v : ℝ} : rad u ≤ rad v ↔ u ≤ v := by
  have h := TU_pos; have hp := Real.pi_pos
  unfold rad; rw [div_le_div_iff_of_pos_right h]; exact mul_le_mul_iff_right₀ (by positivity)
theorem rad_lt {u v : ℝ} : rad u < rad v ↔ u < v := lt_iff_lt_of_le_iff_le rad_le
theorem rad_sub (u v : ℝ) : rad (u - v) = rad u - rad v := by unfold rad; ring
theorem rad_add (u v : ℝ) : rad (u + v) = rad u + rad v := by unfold rad; ring
theorem rad_half (u v : ℝ) : rad ((u + v) / 2) = (rad u + rad v) / 2 := by unfold rad; ring
theorem rad_TU : rad TU = 2 * Real.pi := by have h := TU_pos; unfold rad; field_simp
theorem tang_rad (a : ℕ) : tang a = rad ((a * STEP : ℕ) : ℝ) := by
  have h := TU_pos
  have h1 : (TU : ℝ) = NA * STEP := by unfold TU; push_cast [mul']; rfl
  have h2 : (0 : ℝ) < NA := by norm_num [NA]
  have h3 : (0 : ℝ) < STEP := by norm_num [STEP]
  unfold tang rad; rw [h1]; push_cast; field_simp
/-- angles to cells -/
theorem cell_mono {F : Fmt} (hF : F.OK) {u x : ℝ} : (rad u ≤ x ↔ u / F.T ≤ F.n * x / (2 * Real.pi)) ∧ (x ≤ rad u ↔ F.n * x / (2 * Real.pi) ≤ u / F.T) := by
  have h2 := hF.rn_pos; have hp := Real.pi_pos
  constructor <;> rw [← rad_cell hF, div_le_div_iff_of_pos_right (by positivity), mul_le_mul_iff_right₀ h2]

/-! ### The two ends of a disk in cells -/
/-- polar angle of the center of the disk of index `i`, near the middle of the range `[sl, eh]` -/
def cen (i sl eh : ℕ) (y : PQ) : ℝ := lift (rad (((sl : ℝ) + eh) / 2)) (y - ptL i)
def zs (F : Fmt) (C : Cell) (i sl eh : ℕ) (p : ℝ) (y : PQ) : ℝ := st F.n (nsq y) (Rn (ptI i) y) (cen i sl eh y) (C.rr p)
def ze (F : Fmt) (C : Cell) (i sl eh : ℕ) (p : ℝ) (y : PQ) : ℝ := en F.n (nsq y) (Rn (ptI i) y) (cen i sl eh y) (C.rr p)

theorem measurable_nsq : Measurable nsq := by unfold nsq; fun_prop
theorem measurable_cen (i sl eh : ℕ) : Measurable (cen i sl eh) := (measurable_lift _).comp (measurable_id.sub_const _)
theorem measurable_zs (F : Fmt) (C : Cell) (i sl eh : ℕ) (p : ℝ) : Measurable (zs F C i sl eh p) :=
  (measurable_st F.n (C.rr p) measurable_nsq (measurable_Rn _) (measurable_cen i sl eh)).1
theorem measurable_ze (F : Fmt) (C : Cell) (i sl eh : ℕ) (p : ℝ) : Measurable (ze F C i sl eh p) :=
  (measurable_st F.n (C.rr p) measurable_nsq (measurable_Rn _) (measurable_cen i sl eh)).2

theorem cen_spec (i sl eh : ℕ) (y : PQ) : y - latPt (ptI i).1 (ptI i).2 = circ (Rn (ptI i) y) (cen i sl eh y) := center_spec _ _ _

theorem _root_.SigmaFifteen.NF.Cell.OK.rr0_pos {C : Cell} (hC : C.OK) : 0 < C.r0 := by
  obtain ⟨rc, rho, h1, h2, h3, h4, rfl⟩ := hC.is
  unfold Cell.r0; simp only [mkCell, sub']
  have : 0 < rc - rho := by omega
  have : (0 : ℝ) < ((rc - rho : ℕ) : ℝ) := by exact_mod_cast this
  positivity
theorem _root_.SigmaFifteen.NF.Cell.OK.rr01 {C : Cell} (hC : C.OK) : C.r0 ≤ C.r1 ∧ C.r1 ≤ 60 := by
  obtain ⟨rc, rho, h1, h2, h3, h4, rfl⟩ := hC.is
  unfold Cell.r0 Cell.r1; simp only [mkCell, sub', add']
  constructor
  · gcongr; omega
  · rw [div_le_iff₀ (by positivity)]; exact_mod_cast h4
theorem _root_.SigmaFifteen.NF.Cell.OK.rrr_mem {C : Cell} (hC : C.OK) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : C.r0 ≤ C.rr p ∧ C.rr p ≤ C.r1 ∧ 0 < C.rr p := by
  have h0 := hC.rr0_pos; have h1 := hC.rr01.1; obtain ⟨p0, p1⟩ := hp
  have a : C.r0 ≤ C.rr p := by unfold Cell.rr; nlinarith [mul_nonneg p0 (sub_nonneg.2 h1)]
  refine ⟨a, ?_, by linarith⟩
  unfold Cell.rr; nlinarith [mul_nonneg (sub_nonneg.2 p1) (sub_nonneg.2 h1)]

section
variable {F : Fmt} {C : Cell} {i sl eh : ℕ} {y : PQ} {p : ℝ}
theorem Rn_sq (a : ℤ × ℤ) (y : PQ) : Rn a y ^ 2 = nsq (y - latPt a.1 a.2) := Real.sq_sqrt (PartA1.nsq_nonneg _)
theorem Rn_pos (hy : y ∈ Hex) (h1 : 1 ≤ nsq y) (a : ℤ × ℤ) : 0 < Rn a y ∧ nsq y ≤ Rn a y ^ 2 := by
  have h := center_far hy a
  exact ⟨Real.sqrt_pos.2 (by linarith), by rw [Rn_sq]; exact h⟩

/-- the angle of the center, from signs at two angles `s ≤ e` within the range -/
theorem cen_between (hy : y ∈ Hex) (h1 : 1 ≤ nsq y) (h2 : eh < sl + TU) {s e : ℝ} (has : rad sl ≤ s) (hse : s ≤ e) (heb : e ≤ rad eh)
    (hs : VV s (ptL i) y < 0) (he : 0 < VV e (ptL i) y) : s < cen i sl eh y ∧ cen i sl eh y < e ∧ cen i sl eh y - s < Real.pi ∧ e - cen i sl eh y < Real.pi := by
  have hab : rad eh - rad sl < 2 * Real.pi := by
    have h3 : (eh : ℝ) < sl + TU := by exact_mod_cast h2
    have h4 : rad (eh - sl) < rad TU := rad_lt.2 (by linarith)
    rwa [rad_sub, rad_TU] at h4
  have hR := (Rn_pos hy h1 (ptI i))
  rw [Rn_sq] at hR
  have := lift_between (l := ptL i) (by unfold ptL; linarith) has hse heb hab hs he
  unfold cen; rw [rad_half]
  exact this

/-- **Regular disk**: both ends are crossings. -/
theorem ends_reg (hC : C.OK) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Hex) (h1 : 1 ≤ nsq y) (h2 : eh < sl + TU) {s e : ℝ} (has : rad sl ≤ s) (hse : s ≤ e)
    (heb : e ≤ rad eh) (hs : VV s (ptL i) y < 0) (he : 0 < VV e (ptL i) y) (gs : GG (C.rr p) s (ptL i) y = 0) (ge : GG (C.rr p) e (ptL i) y = 0) :
    zs F C i sl eh p y = F.n * s / (2 * Real.pi) ∧ ze F C i sl eh p y = F.n * e / (2 * Real.pi) := by
  obtain ⟨b1, b2, b3, b4⟩ := cen_between hy h1 h2 has hse heb hs he
  have hR := Rn_pos hy h1 (ptI i)
  have hr := (hC.rrr_mem hp).2.2
  have hc := cen_spec i sl eh y
  have key : ∀ α, |α - cen i sl eh y| ≤ Real.pi → GG (C.rr p) α (ptL i) y = 0 → hw (nsq y) (Rn (ptI i) y) (C.rr p) = |α - cen i sl eh y| := fun α h g =>
    le_antisymm (hw_le_of_GG hr hR.1 hc h g.ge) (le_hw_of_GG hr hR.1 hc h g.le)
  have k1 := key s (by rw [abs_le]; constructor <;> linarith) gs
  have k2 := key e (by rw [abs_le]; constructor <;> linarith) ge
  rw [abs_of_neg (by linarith)] at k1
  rw [abs_of_pos (by linarith)] at k2
  constructor
  · unfold zs st; rw [k1]; ring
  · unfold ze en; rw [k2]; ring

/-- **Crude disk**: the arc lies between two angles outside the disk. -/
theorem ends_cru (hF : F.OK) (hC : C.OK) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Hex) (h1 : 1 ≤ nsq y) (h0 : sl ≤ eh) (h2 : eh < sl + TU)
    (hs : VV (rad sl) (ptL i) y < 0) (he : 0 < VV (rad eh) (ptL i) y) (gs : 0 < GG (C.rr p) (rad sl) (ptL i) y) (ge : 0 < GG (C.rr p) (rad eh) (ptL i) y) :
    (sl : ℝ) / F.T ≤ zs F C i sl eh p y ∧ zs F C i sl eh p y ≤ ze F C i sl eh p y ∧ ze F C i sl eh p y ≤ (eh : ℝ) / F.T ∧
      ∀ j : ℕ, sl ≤ j → j ≤ eh → GG (C.rr p) (rad j) (ptL i) y ≤ 0 → zs F C i sl eh p y ≤ (j : ℝ) / F.T ∧ (j : ℝ) / F.T ≤ ze F C i sl eh p y := by
  obtain ⟨b1, b2, b3, b4⟩ := cen_between hy h1 h2 le_rfl (rad_le.2 (by exact_mod_cast h0)) le_rfl hs he
  have hR := Rn_pos hy h1 (ptI i)
  have hr := (hC.rrr_mem hp).2.2
  have hc := cen_spec i sl eh y
  have k1 := hw_le_of_GG hr hR.1 hc (by rw [abs_le]; constructor <;> linarith) gs.le
  have k2 := hw_le_of_GG hr hR.1 hc (by rw [abs_le]; constructor <;> linarith) ge.le
  rw [abs_of_neg (by linarith)] at k1
  rw [abs_of_pos (by linarith)] at k2
  have h00 : 0 ≤ hw (nsq y) (Rn (ptI i) y) (C.rr p) := Real.arccos_nonneg _
  have hn := hF.rn_pos; have hpi := Real.pi_pos
  refine ⟨(cell_mono hF).1.1 (by linarith), ?_, (cell_mono hF).2.1 (by linarith), fun j j1 j2 hj => ?_⟩
  · unfold zs ze st en; gcongr; linarith
  · have a1 : rad sl ≤ rad j := rad_le.2 (by exact_mod_cast j1)
    have a2 : rad j ≤ rad eh := rad_le.2 (by exact_mod_cast j2)
    have k3 := abs_le.1 (le_hw_of_GG hr hR.1 hc (by rw [abs_le]; constructor <;> linarith) hj)
    exact ⟨(cell_mono hF).2.1 (by linarith), (cell_mono hF).1.1 (by linarith)⟩
end
end SigmaFifteen.NF.Rg
