import Solutions.Sigma15.NumZ2
import Solutions.Sigma15.Avg
import Solutions.Sigma15.Disks
/-!
# Next to the distance 0

The pair term changes by at most `4 ε max Σ |K|` when a distance `≤ ε` is replaced by another one: only points near an edge of the hexagon and the points of a strip through the center notice it.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sto
open MeasureTheory SigmaFourteen Finset Num Tile

/-- the component of `y` in the direction `β` -/
def comp (β : ℝ) (y : PQ) : ℝ := Real.cos β * y.1 + √3 * Real.sin β * y.2
theorem ip_circ (y : PQ) (s β : ℝ) : ip y (circ s β) = s * comp β y := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h30 : √3 ≠ (0 : ℝ) := by positivity
  unfold ip circ comp; field_simp; linear_combination (-(s * y.2 * Real.sin β)) * h3
theorem nsq_circ' (s β : ℝ) : nsq (circ s β) = s ^ 2 := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h30 : √3 ≠ (0 : ℝ) := by positivity
  unfold nsq circ; field_simp; rw [h3]; linear_combination (3 * s ^ 2) * Real.cos_sq_add_sin_sq β

theorem near_dir {C : Cell} (h1 : C.r1 ≤ 1 / 16) {y : PQ} (hy : 1 ≤ nsq y) (h : Near C (Disks.dir y)) : Near C y := by
  obtain ⟨idx, hi, h⟩ := h
  refine ⟨idx, hi, ?_⟩
  have hs : 1 ≤ √(nsq y) := Real.one_le_sqrt.2 hy
  have s0 : 0 < √(nsq y) := by linarith
  set t := (ptL idx).1 * y.1 + 3 * (ptL idx).2 * y.2
  have e : (ptL idx).1 * (Disks.dir y).1 + 3 * (ptL idx).2 * (Disks.dir y).2 = (√(nsq y))⁻¹ * t := by
    simp only [Disks.dir, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, t]; ring
  rw [e] at h
  have h0 : 0 < (√(nsq y))⁻¹ * t := by linarith
  have t0 : 0 < t := by
    by_contra k
    linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 s0.le) (not_lt.1 k)]
  have : (√(nsq y))⁻¹ * t ≤ 1 * t := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hs) t0.le
  linarith

/-- away from the edges only the disk at the origin counts -/
theorem mem_W_iff {C : Cell} (h1 : C.r1 ≤ 1 / 16) {s β : ℝ} (hs : 0 < s) (hs1 : s ≤ C.r1) {y : PQ} (hy : nsq y < 4 / 3) (hn : ¬ Near C y) :
    y ∈ W (circ s β) ↔ 2 * comp β y < s := by
  have o : (2 * ip y (circ s β + latPt 0 0) < nsq (circ s β + latPt 0 0)) ↔ 2 * comp β y < s := by
    have : latPt 0 0 = 0 := by simp [latPt]
    rw [this, add_zero, ip_circ, nsq_circ', show 2 * (s * comp β y) = s * (2 * comp β y) by ring, pow_two, mul_lt_mul_iff_right₀ hs]
  simp only [W, Set.mem_ofPred_eq]
  refine ⟨fun h => o.1 (h 0 0), fun h i j => ?_⟩
  by_cases hl : (i, j) = ((0, 0) : ℤ × ℤ)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl; exact o.2 h
  · by_contra k
    refine hn (near_of_arc h1 hs hs1 hy (l := (i, j)) hl (α := β) ?_)
    rw [PartA1.nsq_sub, Disks.ip_comm]; linarith [not_lt.1 k]
theorem mem_WM_iff {C : Cell} (h1 : C.r1 ≤ 1 / 16) {s β : ℝ} (hs : 0 < s) (hs1 : s ≤ C.r1) {y : PQ} (hy : 1 ≤ nsq y) (hn : ¬ Near C y) :
    y ∈ WM (circ s β) ↔ 2 * comp β y ≤ √(nsq y) * s := by
  have hy0 : y ≠ 0 := by rintro rfl; norm_num [nsq] at hy
  have q0 : 0 < √(nsq y) := Real.sqrt_pos.2 (by linarith)
  have o : (2 * ip y (circ s β + latPt 0 0) ≤ √(nsq y) * nsq (circ s β + latPt 0 0)) ↔ 2 * comp β y ≤ √(nsq y) * s := by
    have : latPt 0 0 = 0 := by simp [latPt]
    rw [this, add_zero, ip_circ, nsq_circ', show 2 * (s * comp β y) = s * (2 * comp β y) by ring, show √(nsq y) * s ^ 2 = s * (√(nsq y) * s) by ring, mul_le_mul_iff_right₀ hs]
  simp only [WM, Set.mem_ofPred_eq]
  refine ⟨fun h => o.1 (h 0 0), fun h i j => ?_⟩
  by_cases hl : (i, j) = ((0, 0) : ℤ × ℤ)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl; exact o.2 h
  · by_contra k
    refine hn (near_dir h1 hy (near_of_arc h1 hs hs1 (by rw [Disks.nsq_dir hy0]; norm_num) (l := (i, j)) hl (α := β) ?_))
    have e : ip (circ s β + latPt i j) (Disks.dir y) = (√(nsq y))⁻¹ * ip y (circ s β + latPt i j) := by
      simp only [ip, Disks.dir, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    dsimp only
    rw [PartA1.nsq_sub, Disks.nsq_dir hy0, e]
    have := mul_lt_mul_of_pos_left (not_le.1 k) (inv_pos.2 q0)
    rw [inv_mul_cancel_left₀ q0.ne'] at this
    linarith

/-- the points that may notice the change of a distance below `C.r1` in the direction `β` -/
def Bad (C : Cell) (β : ℝ) : Set PQ := {y | y ∈ Hex ∧ 1 ≤ nsq y ∧ (Near C y ∨ nsq y < 4 / 3 ∧ comp β y ∈ Set.Icc 0 (0.58 * C.r1))}
theorem same {C : Cell} (h1 : C.r1 ≤ 1 / 16) {s s' β : ℝ} (hs : 0 < s) (hs1 : s ≤ C.r1) (hs' : 0 < s') (hs1' : s' ≤ C.r1) {y : PQ} (hH : y ∈ Hex) (hy : 1 ≤ nsq y) (hy' : nsq y < 4 / 3)
    (hn : y ∉ Bad C β) (i : Fin 2) : fDN i (circ s β) y = fDN i (circ s' β) y := by
  have hn : ¬ Near C y ∧ ¬ comp β y ∈ Set.Icc 0 (0.58 * C.r1) := by
    rw [← not_or]; exact fun h => hn ⟨hH, hy, h.imp_right fun k => ⟨hy', k⟩⟩
  have q1 : 1 ≤ √(nsq y) := Real.one_le_sqrt.2 hy
  have q2 : √(nsq y) ≤ 1.16 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have big : comp β y < 0 ∨ 0.58 * C.r1 < comp β y := by
    by_contra k; exact hn.2 ⟨not_lt.1 fun h => k (Or.inl h), not_lt.1 fun h => k (Or.inr h)⟩
  have c1 : ∀ t, 0 < t → t ≤ C.r1 → ((2 * comp β y < t) ↔ comp β y < 0) ∧ ((2 * comp β y ≤ √(nsq y) * t) ↔ comp β y < 0) := fun t t0 t1 => by
    have a1 : t ≤ √(nsq y) * t := by nlinarith
    have a2 : √(nsq y) * t ≤ 1.16 * C.r1 := by nlinarith
    rcases big with b | b
    · exact ⟨⟨fun _ => b, fun _ => by linarith⟩, ⟨fun _ => b, fun _ => by linarith⟩⟩
    · exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  have eN : fN (circ s β) y = fN (circ s' β) y := by
    unfold fN; simp only [mem_W_iff h1 hs hs1 hy' hn.1, mem_W_iff h1 hs' hs1' hy' hn.1, (c1 s hs hs1).1, (c1 s' hs' hs1').1]
  have eM : fM (circ s β) y = fM (circ s' β) y := by
    unfold fM; simp only [mem_WM_iff h1 hs hs1 hy hn.1, mem_WM_iff h1 hs' hs1' hy hn.1, (c1 s hs hs1).2, (c1 s' hs' hs1').2]
  unfold fDN; rw [eN, eM]

/-! ### Volumes -/
/-- a set over `[a, b]` whose fibers lie in intervals of length `w` -/
theorem fib_fst {T : Set PQ} (mT : MeasurableSet T) {a b w : ℝ} (hw : 0 ≤ w) (f : ℝ → ℝ) (h : ∀ y ∈ T, y.1 ∈ Set.Icc a b ∧ y.2 ∈ Set.Icc (f y.1) (f y.1 + w)) :
    volume T ≤ ENNReal.ofReal ((b - a) * w) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply mT]
  calc _ ≤ ∫⁻ x, (Set.Icc a b).indicator (fun _ => ENNReal.ofReal w) x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ Set.Icc a b
        · rw [Set.indicator_of_mem hx]
          refine (measure_mono (t := Set.Icc (f x) (f x + w)) fun z hz => (h (x, z) hz).2).trans ?_
          rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
        · rw [Set.indicator_of_notMem hx, show Prod.mk x ⁻¹' T = ∅ from Set.eq_empty_iff_forall_notMem.2 fun z hz => hx (h (x, z) hz).1, measure_empty]
    _ = _ := by
        rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, ← ENNReal.ofReal_mul hw]
        congr 1; ring
theorem fib_snd {T : Set PQ} (mT : MeasurableSet T) {a b w : ℝ} (hw : 0 ≤ w) (f : ℝ → ℝ) (h : ∀ y ∈ T, y.2 ∈ Set.Icc a b ∧ y.1 ∈ Set.Icc (f y.2) (f y.2 + w)) :
    volume T ≤ ENNReal.ofReal ((b - a) * w) := by
  have e : volume T = volume (Prod.swap ⁻¹' T : Set PQ) := by
    rw [Measure.volume_eq_prod]; exact (Measure.measurePreserving_swap.measure_preimage mT.nullMeasurableSet).symm
  rw [e]
  exact fib_fst (measurable_swap mT) hw f fun y hy => h y.swap hy

theorem comp_meas (β : ℝ) : Measurable (comp β) := by unfold comp; fun_prop
/-- the strip through the center -/
theorem center_vol {β w : ℝ} (hw : 0 ≤ w) : volume {y : PQ | nsq y < 4 / 3 ∧ comp β y ∈ Set.Icc 0 w} ≤ ENNReal.ofReal (1.9 * w) := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have s3 : (1.732 : ℝ) < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have mT : MeasurableSet {y : PQ | nsq y < 4 / 3 ∧ comp β y ∈ Set.Icc 0 w} := (measurableSet_lt PartA2.measurable_nsq measurable_const).inter (comp_meas β measurableSet_Icc)
  have cs := Real.cos_sq_add_sin_sq β
  set c := Real.cos β; set s := Real.sin β
  rcases le_total (1 / 2) (c ^ 2) with h | h
  · -- fibers in the first coordinate
    have c0 : c ≠ 0 := by rintro h0; rw [h0] at h; norm_num at h
    have ca : (0.7071 : ℝ) ≤ |c| := by rw [← Real.sqrt_sq_eq_abs]; exact Real.le_sqrt_of_sq_le (by linarith)
    have c1 : 0 < |c| := by linarith
    refine (fib_snd mT (a := -0.6667) (b := 0.6667) (w := w / |c|) (by positivity) (fun z => if 0 < c then -(√3 * s * z) / c else (w - √3 * s * z) / c) fun y hy => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · obtain ⟨n, a, b⟩ := hy
      unfold nsq at n; unfold comp at a b
      refine ⟨⟨by nlinarith [sq_nonneg y.1], by nlinarith [sq_nonneg y.1]⟩, ?_⟩
      split_ifs with k
      · rw [abs_of_pos k, ← add_div, Set.mem_Icc, div_le_iff₀ k, le_div_iff₀ k]; constructor <;> linarith
      · have k : c < 0 := lt_of_le_of_ne (not_lt.1 k) c0
        rw [abs_of_neg k, div_neg, ← sub_eq_add_neg, ← sub_div, Set.mem_Icc, div_le_iff_of_neg k, le_div_iff_of_neg k]; constructor <;> linarith
    · have : w / |c| ≤ w / 0.7071 := div_le_div_of_nonneg_left hw (by norm_num) ca
      have e : w / 0.7071 = w * (1 / 0.7071) := by ring
      rw [e] at this; norm_num at this ⊢; linarith
  · have hs : 1 / 2 ≤ s ^ 2 := by linarith
    have s0 : s ≠ 0 := by rintro h0; rw [h0] at hs; norm_num at hs
    have sa : (0.7071 : ℝ) ≤ |s| := by rw [← Real.sqrt_sq_eq_abs]; exact Real.le_sqrt_of_sq_le (by linarith)
    have s1 : 0 < |s| := by linarith
    have r0 : 0 < √3 := by linarith
    have d1 : (1.224 : ℝ) ≤ √3 * |s| := by nlinarith
    refine (fib_fst mT (a := -1.1548) (b := 1.1548) (w := w / (√3 * |s|)) (by positivity) (fun z => if 0 < s then -(c * z) / (√3 * s) else (w - c * z) / (√3 * s)) fun y hy => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · obtain ⟨n, a, b⟩ := hy
      unfold nsq at n; unfold comp at a b
      refine ⟨⟨by nlinarith [sq_nonneg y.2], by nlinarith [sq_nonneg y.2]⟩, ?_⟩
      split_ifs with k
      · have k' : 0 < √3 * s := by positivity
        rw [abs_of_pos k, ← add_div, Set.mem_Icc, div_le_iff₀ k', le_div_iff₀ k']; constructor <;> linarith
      · have k : s < 0 := lt_of_le_of_ne (not_lt.1 k) s0
        have k' : √3 * s < 0 := mul_neg_of_pos_of_neg r0 k
        rw [abs_of_neg k, mul_neg, div_neg, ← sub_eq_add_neg, ← sub_div, Set.mem_Icc, div_le_iff_of_neg k', le_div_iff_of_neg k']; constructor <;> linarith
    · have : w / (√3 * |s|) ≤ w / 1.224 := div_le_div_of_nonneg_left hw (by norm_num) d1
      have e : w / 1.224 = w * (1 / 1.224) := by ring
      rw [e] at this; norm_num at this ⊢; linarith

theorem hex6 {y : PQ} (hy : y ∈ Hex) : y.1 ≤ 1 ∧ -1 ≤ y.1 ∧ y.1 + 3 * y.2 ≤ 2 ∧ -2 ≤ y.1 + 3 * y.2 ∧ y.1 - 3 * y.2 ≤ 2 ∧ -2 ≤ y.1 - 3 * y.2 := by
  have h := fun i j : ℤ => (PartA1.mem_Hex_iff y).1 hy i j
  simp only [nsq, latPt, Prod.fst_sub, Prod.snd_sub] at h
  have a := h 1 0; have b := h (-1) 0; have c := h 0 1; have d := h 0 (-1); have e := h (-1) 1; have f := h 1 (-1)
  norm_num at a b c d e f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
/-- the strip along one edge -/
theorem edge_vol {δ : ℝ} (h0 : 0 ≤ δ) {idx : ℕ} (hi : idx ∈ nbI) : volume {y : PQ | y ∈ Hex ∧ 2 - 2 * δ ≤ (ptL idx).1 * y.1 + 3 * (ptL idx).2 * y.2} ≤ ENNReal.ofReal (2 / 3 * δ * (1 + δ)) := by
  have mf : Measurable fun y : PQ => (ptL idx).1 * y.1 + 3 * (ptL idx).2 * y.2 := by fun_prop
  have mT : MeasurableSet {y : PQ | y ∈ Hex ∧ 2 - 2 * δ ≤ (ptL idx).1 * y.1 + 3 * (ptL idx).2 * y.2} := PartA2.measurableSet_Hex.inter (measurableSet_le measurable_const mf)
  simp only [nbI, List.mem_cons, List.not_mem_nil, or_false] at hi
  have A : ∀ (a : ℝ) (f : ℝ → ℝ), (∀ y ∈ {y : PQ | y ∈ Hex ∧ 2 - 2 * δ ≤ (ptL idx).1 * y.1 + 3 * (ptL idx).2 * y.2}, y.1 ∈ Set.Icc a (a + (1 + δ)) ∧ y.2 ∈ Set.Icc (f y.1) (f y.1 + 2 / 3 * δ)) →
      volume {y : PQ | y ∈ Hex ∧ 2 - 2 * δ ≤ (ptL idx).1 * y.1 + 3 * (ptL idx).2 * y.2} ≤ ENNReal.ofReal (2 / 3 * δ * (1 + δ)) := fun a f h =>
    (fib_fst mT (by positivity) f h).trans (ENNReal.ofReal_le_ofReal (by apply le_of_eq; ring))
  have B : ∀ (a : ℝ), (∀ y ∈ {y : PQ | y ∈ Hex ∧ 2 - 2 * δ ≤ (ptL idx).1 * y.1 + 3 * (ptL idx).2 * y.2}, y.2 ∈ Set.Icc (-(1 + δ) / 3) ((1 + δ) / 3) ∧ y.1 ∈ Set.Icc a (a + δ)) →
      volume {y : PQ | y ∈ Hex ∧ 2 - 2 * δ ≤ (ptL idx).1 * y.1 + 3 * (ptL idx).2 * y.2} ≤ ENNReal.ofReal (2 / 3 * δ * (1 + δ)) := fun a h =>
    (fib_snd mT h0 (fun _ => a) h).trans (ENNReal.ofReal_le_ofReal (by apply le_of_eq; ring))
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · refine B (1 - δ) fun y hy => ?_
    obtain ⟨h1, h2⟩ := hy; have := hex6 h1; norm_num [ptL, ptI, latPt] at h2; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · refine B (-1) fun y hy => ?_
    obtain ⟨h1, h2⟩ := hy; have := hex6 h1; norm_num [ptL, ptI, latPt] at h2; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · refine A (-δ) (fun x => (2 - 2 * δ - x) / 3) fun y hy => ?_
    obtain ⟨h1, h2⟩ := hy; have := hex6 h1; norm_num [ptL, ptI, latPt] at h2; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · refine A (-1) (fun x => (-2 - x) / 3) fun y hy => ?_
    obtain ⟨h1, h2⟩ := hy; have := hex6 h1; norm_num [ptL, ptI, latPt] at h2; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · refine A (-1) (fun x => (2 - 2 * δ + x) / 3) fun y hy => ?_
    obtain ⟨h1, h2⟩ := hy; have := hex6 h1; norm_num [ptL, ptI, latPt] at h2; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · refine A (-δ) (fun x => (x - 2) / 3) fun y hy => ?_
    obtain ⟨h1, h2⟩ := hy; have := hex6 h1; norm_num [ptL, ptI, latPt] at h2; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem Bad_meas (C : Cell) (β : ℝ) : MeasurableSet (Bad C β) := by
  have mN : MeasurableSet {y | Near C y} := by
    have : {y | Near C y} = ⋃ idx ∈ nbI, {y : PQ | 4 - 2 * ((ptL idx).1 * y.1 + 3 * (ptL idx).2 * y.2) ≤ 2.7 * C.r1} := by ext y; simp [Near]
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun idx _ => measurableSet_le (by fun_prop) measurable_const
  exact PartA2.measurableSet_Hex.inter ((measurableSet_le measurable_const PartA2.measurable_nsq).inter
    (mN.union ((measurableSet_lt PartA2.measurable_nsq measurable_const).inter (comp_meas β measurableSet_Icc))))
theorem Bad_vol {C : Cell} (h1 : C.r1 ≤ 1 / 16) (β : ℝ) : volume.real (Bad C β) ≤ 4 * C.r1 := by
  have r0 : 0 ≤ C.r1 := Cell.OK0.r1_nonneg
  set δ := 0.675 * C.r1 with hδ
  have d0 : 0 ≤ δ := by positivity
  have sub : Bad C β ⊆ {y : PQ | nsq y < 4 / 3 ∧ comp β y ∈ Set.Icc 0 (0.58 * C.r1)} ∪ ⋃ idx ∈ nbI.toFinset, {y : PQ | y ∈ Hex ∧ 2 - 2 * δ ≤ (ptL idx).1 * y.1 + 3 * (ptL idx).2 * y.2} := by
    rintro y ⟨hH, -, h | h⟩
    · obtain ⟨idx, hi, h⟩ := h
      exact Or.inr (Set.mem_iUnion₂.2 ⟨idx, List.mem_toFinset.2 hi, hH, by rw [hδ]; linarith⟩)
    · exact Or.inl h
  have v : volume (Bad C β) ≤ ENNReal.ofReal (1.9 * (0.58 * C.r1)) + ∑ idx ∈ nbI.toFinset, ENNReal.ofReal (2 / 3 * δ * (1 + δ)) :=
    (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add (center_vol (by positivity)) ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun idx hi => edge_vol d0 (List.mem_toFinset.1 hi)))))
  rw [Finset.sum_const, show nbI.toFinset.card = 6 from rfl, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at v
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) v).trans ?_
  have : δ ≤ 0.043 := by rw [hδ]; linarith
  have : δ * δ ≤ 0.043 * δ := mul_le_mul_of_nonneg_right this d0
  push_cast
  nlinarith

theorem Bad_lt {C : Cell} {y : PQ} (hy : y ∈ Hex) {β : ℝ} (hn : y ∉ Bad C β) (h1 : 1 ≤ nsq y) : nsq y < 4 / 3 := by
  by_contra k
  have r0 : 0 ≤ C.r1 := Cell.OK0.r1_nonneg
  have H := hex6 hy
  have nr : ∀ idx ∈ nbI, (ptL idx).1 * y.1 + 3 * (ptL idx).2 * y.2 < 2 := fun idx hi => by
    by_contra j; exact hn ⟨hy, h1, Or.inl ⟨idx, hi, by linarith⟩⟩
  have a1 := nr 8257 (by decide); have a2 := nr 8255 (by decide); have a3 := nr 8384 (by decide); have a4 := nr 8128 (by decide); have a5 := nr 8383 (by decide); have a6 := nr 8129 (by decide)
  norm_num [ptL, ptI, latPt] at a1 a2 a3 a4 a5 a6
  unfold nsq at k
  obtain ⟨b, hb⟩ : ∃ b, b = y.1 + 3 * y.2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = y.1 - 3 * y.2 := ⟨_, rfl⟩
  have e1 : y.1 = (b + c) / 2 := by linarith
  have e2 : y.2 = (b - c) / 6 := by linarith
  simp only [e1, e2] at a1 a2 a3 a4 a5 a6 k
  have B : b ^ 2 < 4 := by nlinarith
  have D : c ^ 2 < 4 := by nlinarith
  have A : (b + c) ^ 2 < 4 := by nlinarith
  have K : 4 ≤ b ^ 2 + c ^ 2 + b * c := by nlinarith [not_lt.1 k]
  rcases le_total 0 (b * c) with s | s
  · nlinarith
  · rcases le_total (b ^ 2) (c ^ 2) with u | u
    · have : b ^ 2 + b * c ≤ 0 := by
        have h := mul_le_mul_of_nonneg_left (sq_le_sq.1 u) (abs_nonneg b)
        rw [abs_mul_abs_self, ← abs_mul, abs_of_nonpos s] at h
        linarith
      linarith
    · have : c ^ 2 + b * c ≤ 0 := by
        have h := mul_le_mul_of_nonneg_left (sq_le_sq.1 u) (abs_nonneg c)
        rw [abs_mul_abs_self, ← abs_mul, abs_of_nonpos (by rw [mul_comm]; exact s)] at h
        linarith
      linarith
/-! ### The pair term -/
variable {L : ℕ} {b : ℕ → ℝ} {q : ℕ → Quad}
/-- the pair term at one position -/
def Vat (L : ℕ) (b : ℕ → ℝ) (q : ℕ → Quad) (x x' : PQ) : ℝ := ∑ l ∈ range L, ∑ i, ∑ j, (q l).K i j * Pr (fDN i) (fDN j) (Band b l) x x'
theorem hasAvg_V (r s θ : ℝ) : HasAvg (fun α => Vat L b q (circ r (α + 0)) (circ s (α + θ))) (Vterm L b q r s θ) := by
  unfold Vat Vterm
  refine HasAvg.sum _ fun l _ => HasAvg.sum _ fun i _ => HasAvg.sum _ fun j _ => HasAvg.mul _ ?_
  simpa only [sub_zero] using hasAvg_Pr (good_fDN i) (good_fDN j) (Band_subset b l) r s 0 θ

/-- two pairs of positions that agree outside a small set -/
theorem Vat_near (hb : 1 ≤ b 0) (hm : Monotone b) {κ : ℝ} (hκ : ∀ l < L, ∑ i, ∑ j, |(q l).K i j| ≤ κ) (k0 : 0 ≤ κ) {x x' z z' : PQ} {B : Set PQ} (mB : MeasurableSet B) (hB : B ⊆ Hex)
    (h : ∀ y ∈ Hex, 1 ≤ nsq y → y ∉ B → ∀ i, fDN i x y = fDN i z y ∧ fDN i x' y = fDN i z' y) : Vat L b q x x' - Vat L b q z z' ≤ κ * volume.real B := by
  have e : ∀ l < L, (∑ i, ∑ j, (q l).K i j * Pr (fDN i) (fDN j) (Band b l) x x') - ∑ i, ∑ j, (q l).K i j * Pr (fDN i) (fDN j) (Band b l) z z' ≤ κ * volume.real (Band b l ∩ B) := fun l hl => by
    have one : ∀ i j, |Pr (fDN i) (fDN j) (Band b l) x x' - Pr (fDN i) (fDN j) (Band b l) z z'| ≤ volume.real (Band b l ∩ B) := fun i j => by
      unfold Pr
      rw [← integral_sub ((good_fDN i).integrableOn_mul (good_fDN j) (Band_subset b l) x x') ((good_fDN i).integrableOn_mul (good_fDN j) (Band_subset b l) z z')]
      have : ∫ y in Band b l, (fDN i x y * fDN j x' y - fDN i z y * fDN j z' y) = ∫ y in Band b l ∩ B, (fDN i x y * fDN j x' y - fDN i z y * fDN j z' y) := by
        rw [← setIntegral_indicator mB]
        refine setIntegral_congr_fun (measurableSet_Band b l) fun y hy => ?_
        by_cases hyB : y ∈ B
        · rw [Set.indicator_of_mem hyB]
        · have h1 : 1 ≤ nsq y := hb.trans ((hm (Nat.zero_le l)).trans hy.2.1)
          have := h y hy.1 h1 hyB
          rw [Set.indicator_of_notMem hyB, (this i).1, (this j).2, sub_self]
      rw [this, ← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (C := 1) (PartA2.ne_top_of_subset (Set.inter_subset_right.trans hB)).lt_top fun y hy => ?_).trans (by rw [one_mul])
      have h1 : 1 ≤ nsq y := hb.trans ((hm (Nat.zero_le l)).trans hy.1.2.1)
      have m := fun (i : Fin 2) (x : PQ) => fDN_mem (a := i) (x := x) h1
      have p := fun (x x' : PQ) => And.intro (mul_nonneg (m i x).1 (m j x').1) (mul_le_one₀ (m i x).2 (m j x').1 (m j x').2)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(p x x').1, (p x x').2, (p z z').1, (p z z').2]
    rw [← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ((le_abs_self _).trans (abs_mul _ _).le).trans (mul_le_mul_of_nonneg_left (one i j) (abs_nonneg _))) ?_
    simp only [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hκ l hl) measureReal_nonneg
  unfold Vat
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun l hl => e l (Finset.mem_range.1 hl)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ k0
  have fin : volume B ≠ ⊤ := PartA2.ne_top_of_subset hB
  rw [← measureReal_biUnion_finset (fun l _ l' _ hll => ?_) (fun l _ => (measurableSet_Band b l).inter mB) (fun l _ => (measure_mono Set.inter_subset_right).trans_lt fin.lt_top |>.ne)]
  · exact measureReal_mono (Set.iUnion₂_subset fun l _ => Set.inter_subset_right) fin
  · refine Set.disjoint_left.2 fun y h1 h2 => ?_
    rcases lt_or_gt_of_ne hll with k | k
    · have := hm (Nat.succ_le_of_lt k); linarith [h1.1.2.2, h2.1.2.1]
    · have := hm (Nat.succ_le_of_lt k); linarith [h2.1.2.2, h1.1.2.1]

/-- **the second distance may be replaced** -/
theorem V_snd (hb : 1 ≤ b 0) (hm : Monotone b) {κ : ℝ} (hκ : ∀ l < L, ∑ i, ∑ j, |(q l).K i j| ≤ κ) (k0 : 0 ≤ κ) {C : Cell} (h1 : C.r1 ≤ 1 / 16)
    {s s' : ℝ} (hs : 0 < s) (hs1 : s ≤ C.r1) (hs' : 0 < s') (hs1' : s' ≤ C.r1) (r θ : ℝ) : Vterm L b q r s' θ - Vterm L b q r s θ ≤ κ * (4 * C.r1) := by
  have h := (hasAvg_V (L := L) (b := b) (q := q) r s' θ).add ((hasAvg_V (L := L) (b := b) (q := q) r s θ).mul (-1))
  have := h.le (c := κ * (4 * C.r1)) fun α => by
    have := Vat_near hb hm hκ k0 (x := circ r (α + 0)) (z := circ r (α + 0)) (x' := circ s' (α + θ)) (z' := circ s (α + θ)) (Bad_meas C (α + θ)) (fun y h => h.1) fun y hH hy hn i =>
      ⟨rfl, same h1 hs' hs1' hs hs1 hH hy (Bad_lt hH hn hy) hn i⟩
    linarith [mul_le_mul_of_nonneg_left (Bad_vol h1 (α + θ)) k0]
  linarith
/-- **the first distance may be replaced** -/
theorem V_fst (hb : 1 ≤ b 0) (hm : Monotone b) {κ : ℝ} (hκ : ∀ l < L, ∑ i, ∑ j, |(q l).K i j| ≤ κ) (k0 : 0 ≤ κ) {C : Cell} (h1 : C.r1 ≤ 1 / 16)
    {r r' : ℝ} (hr : 0 < r) (hr1 : r ≤ C.r1) (hr' : 0 < r') (hr1' : r' ≤ C.r1) (s θ : ℝ) : Vterm L b q r' s θ - Vterm L b q r s θ ≤ κ * (4 * C.r1) := by
  have h := (hasAvg_V (L := L) (b := b) (q := q) r' s θ).add ((hasAvg_V (L := L) (b := b) (q := q) r s θ).mul (-1))
  have := h.le (c := κ * (4 * C.r1)) fun α => by
    have := Vat_near hb hm hκ k0 (x := circ r' (α + 0)) (z := circ r (α + 0)) (x' := circ s (α + θ)) (z' := circ s (α + θ)) (Bad_meas C (α + 0)) (fun y h => h.1) fun y hH hy hn i =>
      ⟨same h1 hr' hr1' hr hr1 hH hy (Bad_lt hH hn hy) hn i, rfl⟩
    linarith [mul_le_mul_of_nonneg_left (Bad_vol h1 (α + 0)) k0]
  linarith
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.V_snd
#print axioms SigmaFifteen.Sto.V_fst
