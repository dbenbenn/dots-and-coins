import Solutions.Sigma15.Boxes
import Solutions.Sigma15.Cell
/-!
# The area measure on a box of directions and levels, regions cut into boxes, and ends from a model
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Rule
open MeasureTheory Finset Tile Ends Arcs SigmaFourteen

/-- width of the band `[lo, hi)` in the direction `u` inside the hexagon -/
def wid (lo hi u : ℝ) : ℝ := max lo (min hi (Real.cos u ^ 2)⁻¹) - lo

/-- the point with direction `u` and level `lo + v wid` -/
def pt (lo hi u v : ℝ) : PQ := circ √(lo + wid lo hi u * v) u

/-- The box: directions `[u₀, u₁)`, relative levels `[v₀, v₁)` of the band. -/
def Box (lo hi u₀ u₁ v₀ v₁ : ℝ) : Set PQ :=
  Bin u₀ u₁ lo hi ∩ {y | lo + wid lo hi (SectorAux.dir y) * v₀ ≤ nsq y ∧ nsq y < lo + wid lo hi (SectorAux.dir y) * v₁}

theorem wid_nonneg (lo hi u : ℝ) : 0 ≤ wid lo hi u := sub_nonneg.2 (le_max_left _ _)
theorem wid_le {lo hi : ℝ} (h : lo ≤ hi) (u : ℝ) : wid lo hi u ≤ hi - lo := sub_le_sub_right (max_le h (min_le_left _ _)) _
theorem measurable_wid (lo hi : ℝ) : Measurable (wid lo hi) :=
  (measurable_const.max (measurable_const.min (Real.measurable_cos.pow_const 2).inv)).sub_const _
theorem measurable_pt (lo hi : ℝ) : Measurable fun z : ℝ × ℝ => pt lo hi z.1 z.2 := by
  have h : Measurable fun z : ℝ × ℝ => √(lo + wid lo hi z.1 * z.2) :=
    (((measurable_wid lo hi).comp measurable_fst).mul measurable_snd |>.const_add lo).sqrt
  unfold pt circ
  exact (h.mul (Real.measurable_cos.comp measurable_fst)).prodMk ((h.mul (Real.measurable_sin.comp measurable_fst)).div_const _)

theorem measurableSet_Box {lo hi u₀ u₁ : ℝ} (v₀ v₁ : ℝ) (h0 : 0 ≤ u₀) (h1 : u₁ ≤ Real.pi / 6) : MeasurableSet (Box lo hi u₀ u₁ v₀ v₁) := by
  have hw := (measurable_wid lo hi).comp SectorAux.measurable_dir
  exact (SigmaFifteen.measurableSet_Bin u₀ u₁ lo hi h0 h1).inter
    ((measurableSet_le ((hw.mul_const v₀).const_add lo) PartA2.measurable_nsq).inter
      (measurableSet_lt PartA2.measurable_nsq ((hw.mul_const v₁).const_add lo)))

theorem Box_subset (lo hi u₀ u₁ v₀ v₁ : ℝ) : Box lo hi u₀ u₁ v₀ v₁ ⊆ Bin u₀ u₁ lo hi := Set.inter_subset_left

theorem measurable_mul_comp {W : ℝ → ℝ} {F : PQ → ℝ} {f g : ℝ × ℝ → ℝ} {P : ℝ × ℝ → PQ} (hW : Measurable W) (hF : Measurable F) (hf : Measurable f)
    (hg : Measurable g) (hP : Measurable P) : Measurable fun z => W (f z) * F (P (f z, g z)) :=
  (hW.comp hf).mul (hF.comp (hP.comp (hf.prodMk hg)))

theorem measurable_boxF (lo hi c a d e : ℝ) {F : PQ → ℝ} (hF : Measurable F) :
    Measurable fun z : ℝ × ℝ => wid lo hi (c + a * z.1) * F (pt lo hi (c + a * z.1) (d + e * z.2)) :=
  measurable_mul_comp (f := fun z => c + a * z.1) (g := fun z => d + e * z.2) (P := fun z => pt lo hi z.1 z.2) (measurable_wid lo hi) hF
    ((measurable_fst.const_mul a).const_add c) ((measurable_snd.const_mul e).const_add d) (measurable_pt lo hi)

/-- **Integrals over a box** in its coordinates `u = c + a x`, `v = d + e y`. -/
theorem integral_Box {lo hi c a d e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (h0 : 0 ≤ c - a) (h1 : c + a ≤ Real.pi / 6) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hv0 : 0 ≤ d - e) (hv1 : d + e ≤ 1) (F : PQ → ℝ) (hF : Measurable F) {C : ℝ} (hC : ∀ y, |F y| ≤ C) :
    ∫ y in Box lo hi (c - a) (c + a) (d - e) (d + e), F y =
      (2 * √3)⁻¹ * (4 * a * e) * ∫ z, wid lo hi (c + a * z.1) * F (pt lo hi (c + a * z.1) (d + e * z.2)) ∂U := by
  classical
  have hpi := Real.pi_pos
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hBm := measurableSet_Box (lo := lo) (hi := hi) (d - e) (d + e) h0 h1
  have hBin := SigmaFifteen.measurableSet_Bin (c - a) (c + a) lo hi h0 h1
  set S : Set PQ := {y | lo + wid lo hi (SectorAux.dir y) * (d - e) ≤ nsq y ∧ nsq y < lo + wid lo hi (SectorAux.dir y) * (d + e)} with hS
  have hw := (measurable_wid lo hi).comp SectorAux.measurable_dir
  have hSm : MeasurableSet S := (measurableSet_le ((hw.mul_const (d - e)).const_add lo) PartA2.measurable_nsq).inter
      (measurableSet_lt PartA2.measurable_nsq ((hw.mul_const (d + e)).const_add lo))
  have s1 : ∫ y in Box lo hi (c - a) (c + a) (d - e) (d + e), F y = ∫ y in Bin (c - a) (c + a) lo hi, S.indicator F y := by
    rw [setIntegral_indicator hSm]; rfl
  rw [s1, integral_Bin h0 (by linarith) h1 hlo hlh (S.indicator F) (hF.indicator hSm) (C := C) fun y => by
    by_cases h : y ∈ S
    · rw [Set.indicator_of_mem h]; exact hC y
    · rw [Set.indicator_of_notMem h, abs_zero]; exact hC0]
  -- the inner integral
  have inner : ∀ u ∈ Set.uIcc (c - a) (c + a), ∫ σ in lo..(max lo (min hi (Real.cos u ^ 2)⁻¹)), S.indicator F (circ √σ u) =
      e * ∫ y in (-1 : ℝ)..1, wid lo hi u * F (pt lo hi u (d + e * y)) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    obtain ⟨W, hW⟩ : ∃ W, W = wid lo hi u := ⟨_, rfl⟩
    have W0 : 0 ≤ W := hW ▸ wid_nonneg lo hi u
    have top : max lo (min hi (Real.cos u ^ 2)⁻¹) = lo + W := by rw [hW, wid]; ring
    have o1 : lo ≤ lo + W * (d - e) := le_add_of_nonneg_right (mul_nonneg W0 hv0)
    have o2 : lo + W * (d - e) ≤ lo + W * (d + e) := by linarith [mul_le_mul_of_nonneg_left (show d - e ≤ d + e by linarith) W0]
    have o3 : lo + W * (d + e) ≤ lo + W := by linarith [mul_le_of_le_one_right W0 hv1]
    have ptS : ∀ σ, lo ≤ σ → (circ √σ u ∈ S ↔ lo + W * (d - e) ≤ σ ∧ σ < lo + W * (d + e)) := fun σ hσ => by
      have hσ0 : 0 < σ := hlo.trans_le hσ
      have hd := (SectorAux.dir_circ (ρ := √σ) (u := u) (Real.sqrt_pos.2 hσ0) (by linarith [hu.1]) (by linarith [hu.2])).2
      rw [hS, Set.mem_ofPred_eq, hd, SectorAux.nsq_circ, Real.sq_sqrt hσ0.le, ← hW]
    have e1 : ∫ σ in lo..(lo + W), S.indicator F (circ √σ u) = ∫ σ in (lo + W * (d - e))..(lo + W * (d + e)), F (circ √σ u) := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le o2, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      have n1 : ∀ᵐ σ : ℝ, σ ≠ lo + W * (d - e) := by simp [ae_iff]
      have n2 : ∀ᵐ σ : ℝ, σ ≠ lo + W * (d + e) := by simp [ae_iff]
      refine integral_congr_ae ?_
      filter_upwards [n1, n2] with σ g1 g2
      by_cases h : lo + W * (d - e) < σ ∧ σ < lo + W * (d + e)
      · have hσ : lo ≤ σ := by linarith [h.1]
        rw [Set.indicator_of_mem (show σ ∈ Set.Ioc lo (lo + W) from ⟨by linarith [h.1], by linarith [h.2]⟩),
          Set.indicator_of_mem ((ptS σ hσ).2 ⟨h.1.le, h.2⟩), Set.indicator_of_mem (show σ ∈ Set.Ioc _ _ from ⟨h.1, h.2.le⟩)]
      · rw [Set.indicator_of_notMem (s := Set.Ioc (lo + W * (d - e)) (lo + W * (d + e))) (fun h' => h ⟨h'.1, lt_of_le_of_ne h'.2 g2⟩)]
        by_cases h3 : σ ∈ Set.Ioc lo (lo + W)
        · rw [Set.indicator_of_mem h3, Set.indicator_of_notMem fun h' => h ?_]
          have := (ptS σ h3.1.le).1 h'
          exact ⟨lt_of_le_of_ne this.1 (Ne.symm g1), this.2⟩
        · rw [Set.indicator_of_notMem h3]
    rw [top, e1]
    have e2 := intervalIntegral.mul_integral_comp_add_mul (a := d - e) (b := d + e) (f := fun σ => F (circ √σ u)) W lo
    have e3 := intervalIntegral.mul_integral_comp_add_mul (a := -1) (b := 1) (f := fun v => F (circ √(lo + W * v) u)) e d
    rw [← e2, show d - e = d + e * (-1) by ring, show d + e = d + e * 1 by ring, ← e3, intervalIntegral.integral_const_mul]
    unfold pt; rw [← hW]; ring
  rw [intervalIntegral.integral_congr inner, intervalIntegral.integral_const_mul]
  have e4 := intervalIntegral.mul_integral_comp_add_mul (a := -1) (b := 1)
    (f := fun u => ∫ y in (-1 : ℝ)..1, wid lo hi u * F (pt lo hi u (d + e * y))) a c
  rw [show c - a = c + a * (-1) by ring, show c + a = c + a * 1 by ring, ← e4]
  have mm := measurable_boxF lo hi c a d e hF
  rw [integral_U (intU (C := (hi - lo) * C) mm fun z _ _ => by
    rw [abs_mul, abs_of_nonneg (wid_nonneg _ _ _)]
    exact mul_le_mul (wid_le hlh _) (hC _) (abs_nonneg _) (by linarith))]
  ring

/-- **The law of a box**: its normalized area is the density `wid / mean` on the uniform square. -/
theorem box_law {lo hi c a d e : ℝ} (ha : 0 < a) (he : 0 < e) (h0 : 0 ≤ c - a) (h1 : c + a ≤ Real.pi / 6) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hv0 : 0 ≤ d - e) (hv1 : d + e ≤ 1) {W : ℝ} (hW : W = ∫ z, wid lo hi (c + a * z.1) ∂U) (hW0 : 0 < W)
    {k et : ℝ} (hk : ∀ x, |x| ≤ 1 → |wid lo hi (c + a * x) / W - (1 + k * x)| ≤ et) :
    volume.real (Box lo hi (c - a) (c + a) (d - e) (d + e)) = 2 * a * e / √3 * W ∧
    Dens (fun x => wid lo hi (c + a * x) / W) k et ∧
    ∀ F : PQ → ℝ, Measurable F → ∀ C : ℝ, (∀ y, |F y| ≤ C) →
      ∫ y, F y ∂nu (Box lo hi (c - a) (c + a) (d - e) (d + e)) = ∫ z, F (pt lo hi (c + a * z.1) (d + e * z.2)) ∂lam fun x => wid lo hi (c + a * x) / W := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hm : Measurable fun x : ℝ => wid lo hi (c + a * x) := (measurable_wid lo hi).comp (by fun_prop)
  have vol : volume.real (Box lo hi (c - a) (c + a) (d - e) (d + e)) = 2 * a * e / √3 * W := by
    have := integral_Box ha.le he.le h0 h1 hlo hlh hv0 hv1 (fun _ => 1) measurable_const (C := 1) (by simp)
    simp only [setIntegral_const, smul_eq_mul, mul_one] at this
    rw [this, hW]; field_simp; ring
  have D : Dens (fun x => wid lo hi (c + a * x) / W) k et :=
    ⟨hm.div_const _, fun x => div_nonneg (wid_nonneg _ _ _) hW0.le, hk, by rw [integral_div, ← hW, div_self hW0.ne']⟩
  refine ⟨vol, D, fun F hF C hC => ?_⟩
  have hR := measurableSet_Box (lo := lo) (hi := hi) (d - e) (d + e) h0 h1
  rw [nu, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  change (volume.real _)⁻¹ * _ = _
  rw [vol, integral_Box ha.le he.le h0 h1 hlo hlh hv0 hv1 F hF hC, D.integral]
  have : ∀ z : ℝ × ℝ, wid lo hi (c + a * z.1) / W * F (pt lo hi (c + a * z.1) (d + e * z.2)) =
      W⁻¹ * (wid lo hi (c + a * z.1) * F (pt lo hi (c + a * z.1) (d + e * z.2))) := fun z => by ring
  simp only [this]
  rw [integral_const_mul]; field_simp; ring

/-- **A region cut into pieces**: means over the region are weighted means over the pieces; in particular digits (`F = H (z - i)`). -/
theorem nu_split {ι : Type*} (B : Finset ι) {S : Set PQ} {Q : ι → Set PQ} (hS : MeasurableSet S) (hQ : ∀ b ∈ B, MeasurableSet (Q b)) (hfin : volume S ≠ ⊤)
    (hQf : ∀ b ∈ B, volume (Q b) ≠ ⊤) (hc : ∀ᵐ y : PQ, S.indicator (fun _ => (1 : ℝ)) y = ∑ b ∈ B, (Q b).indicator (fun _ => (1 : ℝ)) y)
    {F : PQ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ y, |F y| ≤ C) :
    ∫ y, F y ∂nu S = ∑ b ∈ B, volume.real (Q b) / volume.real S * ∫ y, F y ∂nu (Q b) := by
  have mean : ∀ {R : Set PQ}, volume R ≠ ⊤ → ∫ y in R, F y = volume.real R * ∫ y, F y ∂nu R := fun {R} hR => by
    rw [nu, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← mul_assoc]
    change _ = volume.real R * (volume.real R)⁻¹ * _
    by_cases h0 : volume R = 0
    · rw [Measure.restrict_eq_zero.2 h0]; simp
    · rw [mul_inv_cancel₀ (by simp [Measure.real, ENNReal.toReal_eq_zero_iff, h0, hR]), one_mul]
  have ii : ∀ b ∈ B, Integrable ((Q b).indicator F) := fun b hb => (integrable_indicator_iff (hQ b hb)).2
    (Measure.integrableOn_of_bounded (M := C) (hQf b hb) hF.aestronglyMeasurable (Filter.Eventually.of_forall hC))
  have s : ∫ y in S, F y = ∑ b ∈ B, ∫ y in Q b, F y := by
    rw [← integral_indicator hS, sum_congr rfl fun b hb => (integral_indicator (f := F) (hQ b hb)).symm, ← integral_finsetSum _ ii]
    refine integral_congr_ae (hc.mono fun y hy => ?_)
    have e : ∀ T : Set PQ, T.indicator F y = T.indicator (fun _ => (1 : ℝ)) y * F y := fun T => by by_cases h : y ∈ T <;> simp [h]
    simp only [e]
    rw [hy, sum_mul]
  by_cases h0 : volume S = 0
  · have : volume.real S = 0 := by simp [Measure.real, h0]
    simp only [this, div_zero, zero_mul, sum_const_zero]
    rw [nu, ProbabilityTheory.cond, Measure.restrict_eq_zero.2 h0]; simp
  · have hv : volume.real S ≠ 0 := by simp [Measure.real, ENNReal.toReal_eq_zero_iff, h0, hfin]
    have h1 := mean hfin
    rw [s, sum_congr rfl fun b hb => mean (hQf b hb)] at h1
    have : ∫ y, F y ∂nu S = (volume.real S)⁻¹ * ∑ b ∈ B, volume.real (Q b) * ∫ y, F y ∂nu (Q b) := by rw [h1]; field_simp
    rw [this, mul_sum]
    exact sum_congr rfl fun b _ => by ring

/-! ### The end of an arc from a model -/

/-- **`del`**: a model `m` of the end (`+`) of an arc with center at distance `R` and direction `φ`. `g` is `|x(β)|² - 2 x(β)·c + |c|² - σ`; if its slope is at least
`γ` around the model and `|g| ≤ γ δ` there, the end is within `δ`. The start of the arc is the mirror image (`φ - β`). -/
theorem end_near {σ R r φ m γ δ : ℝ} (hr : 0 < r) (hR : 0 < R) (hδ : 0 ≤ δ) (h0 : 0 ≤ m - δ) (h1 : m + δ ≤ Real.pi)
    (hg : |r ^ 2 + R ^ 2 - 2 * r * R * Real.cos m - σ| ≤ γ * δ) (hs : ∀ x ∈ Set.Icc (m - δ) (m + δ), γ ≤ 2 * r * R * Real.sin x) :
    |Disks.hw σ R r - m| ≤ δ ∧ nsq (circ r (φ + Disks.hw σ R r) - circ R φ) = σ ∧ nsq (circ r (φ - Disks.hw σ R r) - circ R φ) = σ := by
  obtain ⟨x, hx, e⟩ := root_near (g := fun x => r ^ 2 + R ^ 2 - 2 * r * R * Real.cos x - σ) (g' := fun x => 2 * r * R * Real.sin x) hδ
    (fun x _ => by
      have := (((Real.hasDerivAt_cos x).const_mul (2 * r * R)).const_sub (r ^ 2 + R ^ 2)).sub_const σ
      exact this.congr_deriv (by ring)) hs hg
  have e' : Real.cos x = Disks.gc σ R r := by
    unfold Disks.gc; rw [eq_div_iff (by positivity)]; beta_reduce at e; linarith
  have e2 : Disks.hw σ R r = x := by
    rw [Disks.hw, ← e']; exact Real.arccos_cos (by linarith [hx.1]) (by linarith [hx.2])
  refine ⟨by rw [e2, abs_le]; constructor <;> linarith [hx.1, hx.2], ?_, ?_⟩
  · rw [Disks.nsq_circ_sub, e2, add_sub_cancel_left]; beta_reduce at e; linarith
  · rw [Disks.nsq_circ_sub, e2, show φ - x - φ = -x by ring, Real.cos_neg]; beta_reduce at e; linarith

/-- The area of the unit disk in these coordinates. -/
theorem volume_Disk : volume.real Disk = Real.pi / √3 := by
  have hD : MeasurableSet Disk := measurableSet_lt PartA2.measurable_nsq measurable_const
  have h := SectorAux.integral_eq_polar (G := Disk.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hD)
  rw [integral_indicator hD] at h
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h]
  have hT : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have e : ∫ p in polarCoord.target, p.1 * Disk.indicator (fun _ => (1 : ℝ)) (circ p.1 p.2) =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 * 1 := by
    rw [← integral_indicator hT, ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    beta_reduce
    by_cases hp : p ∈ polarCoord.target
    · have hp' : 0 < p.1 ∧ p.2 ∈ Set.Ioo (-Real.pi) Real.pi := hp
      have hi : circ p.1 p.2 ∈ Disk ↔ p.1 < 1 := by
        change nsq (circ p.1 p.2) < 1 ↔ _
        rw [SectorAux.nsq_circ, sq_lt_one_iff₀ hp'.1.le]
      rw [Set.indicator_of_mem hp]
      by_cases h1 : p.1 < 1
      · rw [Set.indicator_of_mem (hi.2 h1), Set.indicator_of_mem (show p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi from ⟨⟨hp'.1, h1⟩, hp'.2⟩)]
      · rw [Set.indicator_of_notMem (fun h => h1 (hi.1 h)), Set.indicator_of_notMem (fun h => h1 h.1.2), mul_zero]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem fun h => hp ⟨h.1.1, h.2⟩]
  rw [e, Measure.volume_eq_prod, setIntegral_prod_mul (fun x : ℝ => x) (fun _ : ℝ => (1 : ℝ)), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo]
  rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  field_simp; ring

end SigmaFifteen.Rule
