import Solutions.Sigma15.OneArc
import Solutions.Sigma15.Arcs
import Solutions.Sigma15.Sector
/-!
# Arcs and overlaps of the disks; `1 - N` and `1 - M` as sums over lattice points
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen
open MeasureTheory SigmaFourteen Finset

/-- the points `y` that occur: in the hexagon, outside the open unit disk, not a vertex -/
def Pt (y : PQ) : Prop := y ∈ Hex ∧ 0 < nsq y ∧ nsq y < 4 / 3
/-- the same outside of the open unit disk -/
def Pt1 (y : PQ) : Prop := y ∈ Hex ∧ 1 ≤ nsq y ∧ nsq y < 4 / 3
theorem Pt1.pt {y : PQ} (h : Pt1 y) : Pt y := ⟨h.1, zero_lt_one.trans_le h.2.1, h.2.2⟩

namespace OneArc
open Disks

theorem Pt.ne {y : PQ} (h : Pt y) : y ≠ 0 := by
  rintro rfl; have := h.2.1; norm_num [nsq] at this

theorem cen {y : PQ} (h : Pt y) (a : ℤ × ℤ) : 0 < √(nsq (y - lp a)) ∧ nsq y ≤ √(nsq (y - lp a)) ^ 2 := by
  have := center_far h.1 a
  rw [Real.sq_sqrt (PartA1.nsq_nonneg _)]
  exact ⟨Real.sqrt_pos.2 (by linarith [h.2.1]), this⟩

theorem cenM {y : PQ} (h : Pt1 y) (a : ℤ × ℤ) : 0 < √(nsq (dir y - lp a)) ∧ (1 : ℝ) ≤ √(nsq (dir y - lp a)) ^ 2 := by
  have := center_far_dir h.1 h.2.1 a
  rw [Real.sq_sqrt (PartA1.nsq_nonneg _)]
  exact ⟨Real.sqrt_pos.2 (by linarith), this⟩

theorem xf_pos {y : PQ} (h : Pt y) {r : ℝ} (hr : 0 < r) (a : ℤ × ℤ) : 0 < xf r (lp a) y := by
  rw [xf_eq_gc]; exact (hw_lt hr (cen h a).1 (cen h a).2).1
theorem xf_dir {y : PQ} (h : Pt y) (r : ℝ) (a : ℤ × ℤ) : xf r (lp a) (dir y) = gc 1 √(nsq (dir y - lp a)) r := by
  rw [xf_eq_gc, nsq_dir (Pt.ne h)]
theorem xf_dir_pos {y : PQ} (h : Pt1 y) {r : ℝ} (hr : 0 < r) (a : ℤ × ℤ) : 0 < xf r (lp a) (dir y) := by
  rw [xf_dir h.pt]; exact (hw_lt hr (cenM h a).1 (cenM h a).2).1

/-- the disk of `a` in terms of the polar angle of its center -/
theorem dN_cos {y : PQ} (h : Pt y) {r : ℝ} (hr : 0 < r) (a : ℤ × ℤ) {φ : ℝ} (hφ : y - lp a = circ √(nsq (y - lp a)) φ) (s : ℝ) :
    dN (circ r s) y a = {s | xf r (lp a) y ≤ Real.cos (s - φ)}.indicator (fun _ => (1 : ℝ)) s := by
  classical
  have e : circ r s + latPt a.1 a.2 - y = circ r s - circ √(nsq (y - lp a)) φ := by rw [← hφ]; simp only [lp]; abel
  rw [dN, e, Set.indicator]
  refine if_congr ?_ rfl rfl
  rw [le_iff_cos hr (cen h a).1, xf_eq_gc]; rfl
theorem dM_cos {y : PQ} (h : Pt1 y) {r : ℝ} (hr : 0 < r) (a : ℤ × ℤ) {φ : ℝ} (hφ : dir y - lp a = circ √(nsq (dir y - lp a)) φ) (s : ℝ) :
    dM (circ r s) y a = {s | xf r (lp a) (dir y) < Real.cos (s - φ)}.indicator (fun _ => (1 : ℝ)) s := by
  classical
  have e : circ r s + latPt a.1 a.2 - dir y = circ r s - circ √(nsq (dir y - lp a)) φ := by rw [← hφ]; simp only [lp]; abel
  rw [dM, e, Set.indicator]
  refine if_congr ?_ rfl rfl
  rw [lt_iff_cos hr (cenM h a).1, xf_dir h.pt]; rfl

/-- **Arc of `a` for `N`** -/
theorem int_dN {y : PQ} (h : Pt y) {r : ℝ} (hr : 0 < r) (a : ℤ × ℤ) :
    ∫ t in (0 : ℝ)..1, dN (circ r (2 * Real.pi * t)) y a = hf r (lp a) y := by
  classical
  obtain ⟨φ, hφ⟩ := exists_circ (y - lp a)
  simp only [dN_cos h hr a hφ]
  exact int_arc_le (by linarith [xf_pos h hr a]) φ
/-- **Arc of `a` for `M`** -/
theorem int_dM {y : PQ} (h : Pt1 y) {r : ℝ} (hr : 0 < r) (a : ℤ × ℤ) :
    ∫ t in (0 : ℝ)..1, dM (circ r (2 * Real.pi * t)) y a = hf r (lp a) (dir y) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_circ (dir y - lp a)
  simp only [dM_cos h hr a hφ]
  exact int_arc_lt (by linarith [xf_dir_pos h hr a]) φ

theorem ip_circ (R R' φ φ' : ℝ) : ip (circ R φ) (circ R' φ') = R * R' * Real.cos (φ - φ') := by
  have h := nsq_circ_sub R R' φ φ'
  have a : nsq (circ R φ - circ R' φ') = nsq (circ R φ) - 2 * ip (circ R φ) (circ R' φ') + nsq (circ R' φ') := by
    simp only [nsq, ip, Prod.fst_sub, Prod.snd_sub]; ring
  rw [a, SectorAux.nsq_circ, SectorAux.nsq_circ] at h
  linarith

/-- the two polar angles can be taken at distance `ang2` -/
theorem ang2_eq {l l' z : PQ} (h : 0 < nsq (z - l)) (h' : 0 < nsq (z - l')) :
    ∃ φ φ', z - l = circ √(nsq (z - l)) φ ∧ z - l' = circ √(nsq (z - l')) φ' ∧ |φ - φ'| = ang2 l l' z ∧ |φ - φ'| ≤ Real.pi := by
  obtain ⟨φ, hφ⟩ := exists_circ (z - l)
  obtain ⟨φ', hφ'⟩ := exists_circ (z - l')
  obtain ⟨m, hm⟩ := exists_turn (φ - φ')
  have hc : circ √(nsq (z - l)) (φ + m * (2 * Real.pi)) = circ √(nsq (z - l)) φ := by
    simp only [circ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hm' : |φ + m * (2 * Real.pi) - φ'| ≤ Real.pi := by rwa [show φ + m * (2 * Real.pi) - φ' = φ - φ' + m * (2 * Real.pi) by ring]
  refine ⟨φ + m * (2 * Real.pi), φ', by rw [hc]; exact hφ, hφ', ?_, hm'⟩
  have p := Real.sqrt_pos.2 h
  have p' := Real.sqrt_pos.2 h'
  have e : ip (l - z) (l' - z) = ip (z - l) (z - l') := by simp only [ip, Prod.fst_sub, Prod.snd_sub]; ring
  have e2 : ip (z - l) (z - l') = √(nsq (z - l)) * √(nsq (z - l')) * Real.cos (φ + m * (2 * Real.pi) - φ') := by
    rw [← ip_circ, hc, ← hφ, ← hφ']
  rw [ang2, e, nsq_sub_comm l, nsq_sub_comm l', e2, mul_div_cancel_left₀ _ (by positivity), ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) hm']

/-- **Overlap of two arcs, from below.** -/
theorem ov_ge {y : PQ} (h : Pt y) {r : ℝ} (hr : 0 < r) (a b : ℤ × ℤ) {LB : ℝ} (h1 : LB ≤ 2 * Real.arccos (xf r (lp a) y))
    (h2 : LB ≤ 2 * Real.arccos (xf r (lp b) y)) (h3 : LB ≤ Real.arccos (xf r (lp a) y) + Real.arccos (xf r (lp b) y) - ang2 (lp a) (lp b) y) :
    LB / (2 * Real.pi) ≤ ov r a b y := by
  obtain ⟨φ, φ', e, e', ha, hp⟩ := ang2_eq (Real.sqrt_pos.1 (cen h a).1) (Real.sqrt_pos.1 (cen h b).1)
  rw [← ha] at h3
  refine (int_two (by linarith [xf_pos h hr a]) (by linarith [xf_pos h hr b]) hp h1 h2 h3).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, ov, int_turn (F := fun s => dN (circ r s) y a * dN (circ r s) y b)
    (fun s => by simp only [PartA2.circ_periodic r s]) φ]
  simp only [dN_cos h hr a e, dN_cos h hr b e']

theorem dN_mem (x y : PQ) (a : ℤ × ℤ) : 0 ≤ dN x y a ∧ dN x y a ≤ 1 := by unfold dN; split_ifs <;> norm_num
theorem dM_mem (x y : PQ) (a : ℤ × ℤ) : 0 ≤ dM x y a ∧ dM x y a ≤ 1 := by unfold dM; split_ifs <;> norm_num

theorem ov_nonneg (r : ℝ) (a b : ℤ × ℤ) (y : PQ) : 0 ≤ ov r a b y :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => mul_nonneg (dN_mem _ _ _).1 (dN_mem _ _ _).1

theorem ip_sq_add_crs (l l' z : PQ) : ip (l - z) (l' - z) ^ 2 + 3 * crs l l' z ^ 2 = nsq (l - z) * nsq (l' - z) := by
  simp only [ip, nsq, crs, Prod.fst_sub, Prod.snd_sub]; ring

theorem sin_ang2 {l l' z : PQ} (h : 0 < nsq (l - z)) (h' : 0 < nsq (l' - z)) :
    √(1 - (ip (l - z) (l' - z) / (√(nsq (l - z)) * √(nsq (l' - z)))) ^ 2) = √3 * |crs l l' z| / (√(nsq (l - z)) * √(nsq (l' - z))) := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h4 : (√(nsq (l - z)) * √(nsq (l' - z))) ^ 2 = nsq (l - z) * nsq (l' - z) := by rw [mul_pow, Real.sq_sqrt h.le, Real.sq_sqrt h'.le]
  have q : 0 ≤ √3 * |crs l l' z| / (√(nsq (l - z)) * √(nsq (l' - z))) := by positivity
  rw [← Real.sqrt_sq q]
  congr 1
  rw [div_pow, div_pow, h4, mul_pow, h3, sq_abs, eq_div_iff (mul_pos h h').ne', sub_mul, div_mul_cancel₀ _ (mul_pos h h').ne']
  linarith [ip_sq_add_crs l l' z]

/-- The angle by the cross product, which is affine in `z`. -/
theorem ang2_arcsin {l l' z : PQ} (h : 0 < nsq (l - z)) (h' : 0 < nsq (l' - z)) (hip : 0 ≤ ip (l - z) (l' - z)) :
    ang2 l l' z = Real.arcsin (√3 * |crs l l' z| / (√(nsq (l - z)) * √(nsq (l' - z)))) := by
  rw [ang2, Real.arccos_eq_arcsin (by positivity), sin_ang2 h h']
/-- the same for an obtuse angle -/
theorem ang2_obtuse {l l' z : PQ} (h : 0 < nsq (l - z)) (h' : 0 < nsq (l' - z)) (hip : ip (l - z) (l' - z) ≤ 0) :
    ang2 l l' z = Real.pi - Real.arcsin (√3 * |crs l l' z| / (√(nsq (l - z)) * √(nsq (l' - z)))) := by
  have k := Real.arccos_neg (ip (l - z) (l' - z) / (√(nsq (l - z)) * √(nsq (l' - z))))
  rw [Real.arccos_eq_arcsin (x := -_) (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg hip (by positivity))), neg_sq, sin_ang2 h h'] at k
  rw [ang2]; linarith

/-! ### The means of `1 - N` and `1 - M` -/

/-- sums over unordered pairs, each listed once -/
theorem pairs_le {ι : Type*} [DecidableEq ι] (F : Finset ι) (G : Finset (ι × ι)) (g : ι → ι → ℝ) (hg : ∀ a b, g a b = g b a) (h0 : ∀ a b, 0 ≤ g a b)
    (hG : ∀ q ∈ G, q.1 ∈ F ∧ q.2 ∈ F ∧ q.1 ≠ q.2 ∧ (q.2, q.1) ∉ G) :
    ∑ q ∈ G, g q.1 q.2 ≤ (∑ a ∈ F, ∑ b ∈ F.erase a, g a b) / 2 := by
  have h1 : ∑ q ∈ F.offDiag, g q.1 q.2 = ∑ a ∈ F, ∑ b ∈ F.erase a, g a b :=
    Finset.sum_finset_product' _ _ _ fun q => by simp only [Finset.mem_offDiag, Finset.mem_erase, ne_eq]; tauto
  have h3 : Disjoint G (G.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro q hq h
    obtain ⟨q', h', rfl⟩ := Finset.mem_image.1 h
    exact (hG q' h').2.2.2 hq
  have h2 : ∑ q ∈ G ∪ G.image Prod.swap, g q.1 q.2 ≤ ∑ q ∈ F.offDiag, g q.1 q.2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun _ _ _ => h0 _ _
    rw [Finset.mem_offDiag]
    rcases Finset.mem_union.1 hq with h | h
    · exact ⟨(hG q h).1, (hG q h).2.1, (hG q h).2.2.1⟩
    · obtain ⟨q', h', rfl⟩ := Finset.mem_image.1 h
      exact ⟨(hG q' h').2.1, (hG q' h').1, (hG q' h').2.2.1.symm⟩
  rw [Finset.sum_union h3, Finset.sum_image Prod.swap_injective.injOn, h1] at h2
  have h4 : ∑ q ∈ G, g q.swap.1 q.swap.2 = ∑ q ∈ G, g q.1 q.2 := Finset.sum_congr rfl fun q _ => hg _ _
  rw [h4] at h2; linarith

theorem ii_of {f : ℝ → ℝ} (hf : Measurable f) (h : ∀ t, |f t| ≤ 1) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by simpa using h x)

theorem circT_meas (r : ℝ) : Measurable fun t : ℝ => circ r (2 * Real.pi * t) :=
  (PartA2.continuous_circ r).measurable.comp (measurable_const.mul measurable_id)
/-- jointly measurable disks -/
theorem meas_dN2 (a : ℤ × ℤ) : Measurable fun z : PQ × PQ => dN z.1 z.2 a := by
  classical
  unfold dN
  have h1 : Measurable fun z : PQ × PQ => nsq (z.1 + latPt a.1 a.2 - z.2) :=
    PartA2.measurable_nsq.comp ((measurable_fst.add_const _).sub measurable_snd)
  exact Measurable.ite (measurableSet_le h1 (PartA2.measurable_nsq.comp measurable_snd)) measurable_const measurable_const
theorem meas_dN (y : PQ) (a : ℤ × ℤ) : Measurable fun x => dN x y a := by
  classical
  unfold dN
  exact Measurable.ite (measurableSet_le (by unfold nsq; fun_prop) measurable_const) measurable_const measurable_const
theorem meas_dM (y : PQ) (a : ℤ × ℤ) : Measurable fun x => dM x y a := by
  classical
  unfold dM
  exact Measurable.ite (measurableSet_lt (by unfold nsq; fun_prop) measurable_const) measurable_const measurable_const

theorem ii_dN (r : ℝ) (y : PQ) (a : ℤ × ℤ) : IntervalIntegrable (fun t : ℝ => dN (circ r (2 * Real.pi * t)) y a) volume 0 1 :=
  ii_of (f := fun t : ℝ => dN (circ r (2 * Real.pi * t)) y a) ((meas_dN y a).comp (circT_meas r))
    (fun t => abs_le.2 ⟨by linarith [(dN_mem (circ r (2 * Real.pi * t)) y a).1], (dN_mem _ _ _).2⟩) _ _
theorem ii_dM (r : ℝ) (y : PQ) (a : ℤ × ℤ) : IntervalIntegrable (fun t : ℝ => dM (circ r (2 * Real.pi * t)) y a) volume 0 1 :=
  ii_of (f := fun t : ℝ => dM (circ r (2 * Real.pi * t)) y a) ((meas_dM y a).comp (circT_meas r))
    (fun t => abs_le.2 ⟨by linarith [(dM_mem (circ r (2 * Real.pi * t)) y a).1], (dM_mem _ _ _).2⟩) _ _
theorem ii_ov (r : ℝ) (y : PQ) (a b : ℤ × ℤ) :
    IntervalIntegrable (fun t : ℝ => dN (circ r (2 * Real.pi * t)) y a * dN (circ r (2 * Real.pi * t)) y b) volume 0 1 :=
  ii_of (f := fun t : ℝ => dN (circ r (2 * Real.pi * t)) y a * dN (circ r (2 * Real.pi * t)) y b)
    (((meas_dN y a).comp (circT_meas r)).mul ((meas_dN y b).comp (circT_meas r))) (fun t => by
      have h1 := dN_mem (circ r (2 * Real.pi * t)) y a
      have h2 := dN_mem (circ r (2 * Real.pi * t)) y b
      rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]; exact mul_le_one₀ h1.2 h2.1 h2.2) _ _
theorem ii_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} (h : ∀ i ∈ S, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i ∈ S, f i t) volume 0 1 := by
  have := IntervalIntegrable.sum S h
  rwa [show (∑ i ∈ S, f i) = fun t => ∑ i ∈ S, f i t by ext; simp] at this
theorem ii_one_sub {f : PQ → PQ → ℝ} (hf : Good f) (r : ℝ) (y : PQ) : IntervalIntegrable (fun t : ℝ => 1 - f (circ r (2 * Real.pi * t)) y) volume 0 1 :=
  intervalIntegrable_const.sub (ii_of (f := fun t : ℝ => f (circ r (2 * Real.pi * t)) y)
    ((hf.meas.comp (measurable_id.prodMk measurable_const)).comp (circT_meas r)) (fun t => hf.bd _ _) _ _)

/-- the arc of `a` is empty at `y`, on the circle of radius `r` -/
def NoArc (r : ℝ) (y : PQ) (a : ℤ × ℤ) : Prop := ∀ α, ¬ nsq (circ r α + lp a - y) ≤ nsq y

/-- **`1 - N`**: `F` contains every lattice point whose arc is not empty, `G` lists pairs of points of `F`, each at most once. -/
theorem PN_le {y : PQ} (h : Pt y) {r : ℝ} (hr : 0 < r) (F : Finset (ℤ × ℤ)) (hF : ∀ a, a ∉ F → NoArc r y a) (G : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hG : ∀ q ∈ G, q.1 ∈ F ∧ q.2 ∈ F ∧ q.1 ≠ q.2 ∧ (q.2, q.1) ∉ G) :
    PN r y ≤ ∑ a ∈ F, hf r (lp a) y - ∑ q ∈ G, ov r q.1 q.2 y := by
  have i1 := fun a (_ : a ∈ F) => ii_dN r y a
  have i2 := fun (q : (ℤ × ℤ) × (ℤ × ℤ)) (_ : q ∈ G) => ii_ov r y q.1 q.2
  simp only [ov, ← int_dN h hr]
  rw [← intervalIntegral.integral_finsetSum i1, ← intervalIntegral.integral_finsetSum i2, PN,
    ← intervalIntegral.integral_sub (ii_sum _ i1) (ii_sum _ i2)]
  refine intervalIntegral.integral_mono_on zero_le_one (ii_one_sub good_fN r y) ((ii_sum _ i1).sub (ii_sum _ i2)) fun t _ => ?_
  · rw [fN_eq h.2.2 F fun a ha => by by_contra hn; exact hF a hn _ ha]
    have := pairs_le F G (fun a b => dN (circ r (2 * Real.pi * t)) y a * dN (circ r (2 * Real.pi * t)) y b) (fun _ _ => mul_comm _ _)
      (fun _ _ => mul_nonneg (dN_mem _ _ _).1 (dN_mem _ _ _).1) hG
    linarith

/-- **`1 - M`**: any finite set of lattice points -/
theorem PM_ge {y : PQ} (h : Pt1 y) {r : ℝ} (hr : 0 < r) (F : Finset (ℤ × ℤ)) : ∑ a ∈ F, hf r (lp a) (dir y) ≤ PM r y := by
  classical
  have i1 := fun a (_ : a ∈ F) => ii_dM r y a
  simp only [← int_dM h hr]
  rw [← intervalIntegral.integral_finsetSum i1, PM]
  refine intervalIntegral.integral_mono_on zero_le_one (ii_sum _ i1) (ii_one_sub good_fM r y) fun t _ => ?_
  set x := circ r (2 * Real.pi * t)
  have mono : ∀ F' : Finset (ℤ × ℤ), F ⊆ F' → (∀ a, nsq (x + latPt a.1 a.2 - dir y) < 1 → a ∈ F') → ∑ a ∈ F, dM x y a ≤ 1 - fM x y := fun F' h1 h2 => by
    rw [fM_eq (Pt.ne h.pt) F' h2]
    have := Finset.sum_le_sum_of_subset_of_nonneg h1 fun a _ _ => (dM_mem x y a).1
    linarith
  by_cases hx : ∃ a : ℤ × ℤ, nsq (x + latPt a.1 a.2 - dir y) < 1
  · obtain ⟨a, ha⟩ := hx
    refine mono (insert a F) (Finset.subset_insert _ _) fun b hb => ?_
    by_contra hn
    rw [Finset.mem_insert, not_or] at hn
    have e : ∀ a : ℤ × ℤ, x - dir y + latPt a.1 a.2 = x + latPt a.1 a.2 - dir y := fun a => by abel
    exact two_disks (x - dir y) hn.1 (by rw [e]; exact hb) (by rw [e]; exact ha)
  · exact mono F subset_rfl fun a ha => absurd ⟨a, ha⟩ hx

/-! ### Tests for an empty arc -/

theorem noArc_of_one_lt {y : PQ} (h : Pt y) {r : ℝ} (hr : 0 < r) {a : ℤ × ℤ} (hx : 1 < xf r (lp a) y) : NoArc r y a := fun α hα => by
  obtain ⟨φ, hφ⟩ := exists_circ (y - lp a)
  rw [show circ r α + lp a - y = circ r α - (y - lp a) by abel, hφ] at hα
  rw [xf_eq_gc] at hx
  exact no_arc hr (cen h a).1 hx α φ hα

/-- `xf` is above `1` iff the circle misses the disk. -/
theorem one_lt_xf_iff {r : ℝ} (hr : 0 < r) {l z : PQ} (h : 0 < nsq (l - z)) :
    1 < xf r l z ↔ nsq z < (√(nsq (l - z)) - r) ^ 2 := by
  have p := Real.sqrt_pos.2 h
  rw [xf_eq_gc, nsq_sub_comm z l, gc, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith
theorem one_le_xf_iff {r : ℝ} (hr : 0 < r) {l z : PQ} (h : 0 < nsq (l - z)) :
    1 ≤ xf r l z ↔ nsq z ≤ (√(nsq (l - z)) - r) ^ 2 := by
  have p := Real.sqrt_pos.2 h
  rw [xf_eq_gc, nsq_sub_comm z l, gc, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith
theorem one_lt_xf_of_far {r : ℝ} (hr : 0 < r) {l z : PQ} (h : 0 < nsq (l - z)) (hh : r + √(nsq z) < √(nsq (l - z)) ∨ √(nsq (l - z)) + √(nsq z) < r) :
    1 < xf r l z := by
  rw [one_lt_xf_iff hr h]
  have q := Real.sqrt_nonneg (nsq z)
  have q2 := Real.sq_sqrt (PartA1.nsq_nonneg z)
  rcases hh with h | h <;> nlinarith
theorem hf_zero_of_far {r : ℝ} (hr : 0 < r) {l z : PQ} (h : 0 < nsq (l - z)) (hh : r + √(nsq z) ≤ √(nsq (l - z)) ∨ √(nsq (l - z)) + √(nsq z) ≤ r) :
    hf r l z = 0 := by
  have : 1 ≤ xf r l z := by
    rw [one_le_xf_iff hr h]
    have q := Real.sqrt_nonneg (nsq z)
    have q2 := Real.sq_sqrt (PartA1.nsq_nonneg z)
    rcases hh with h | h <;> nlinarith
  rw [hf, Real.arccos_of_one_le this, zero_div]

theorem sqrt_nsq_add_le (u v : PQ) : √(nsq (u + v)) ≤ √(nsq u) + √(nsq v) := by
  rw [← PartB.norm_toC, ← PartB.norm_toC, ← PartB.norm_toC]
  refine (congrArg _ ?_).trans_le (norm_add_le _ _)
  apply Complex.ext <;> simp [PartB.toC, mul_add]

/-- far lattice points, and points well inside the circle, by their norm alone (`√(4/3) < 1.1548`) -/
theorem noArc_of_norm {y : PQ} (h : Pt y) {r : ℝ} (hr : 0 < r) {a : ℤ × ℤ}
    (hh : r + 2.3096 ≤ √(nsq (lp a)) ∨ √(nsq (lp a)) + 2.3096 ≤ r) : NoArc r y a := by
  have hm : √(nsq y) < 1.1548 := by
    rw [Real.sqrt_lt' (by norm_num)]; exact h.2.2.trans (by norm_num)
  have h0 : 0 < nsq (lp a - y) := by rw [nsq_sub_comm]; exact Real.sqrt_pos.1 (cen h a).1
  have t1 := sqrt_nsq_add_le (lp a - y) y
  have t2 := sqrt_nsq_add_le (lp a) (-y)
  rw [sub_add_cancel] at t1
  rw [← sub_eq_add_neg, show nsq (-y) = nsq y by simp [nsq]] at t2
  refine noArc_of_one_lt h hr (one_lt_xf_of_far hr h0 ?_)
  rcases hh with h | h
  · left; linarith
  · right; linarith

end OneArc
end SigmaFifteen
