import Definitions.Def_SigmaFourteen
import Solutions.Sigma14.Rot
import Solutions.Sigma14.PartA1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-! The first-order bound for a configuration that leaves no hole, and its average over rotations. -/
namespace SigmaFourteen.PartA2
open MeasureTheory Filter Topology

/-! ### Measurability and bounds of `K` and `E` -/

theorem measurable_nsq : Measurable nsq := by unfold nsq; fun_prop

theorem measurableSet_Hex : MeasurableSet Hex := by
  have : Hex = ⋂ i : ℤ, ⋂ j : ℤ, {y : PQ | 2 * ip y (latPt i j) ≤ nsq (latPt i j)} := by
    ext y; simp [Hex]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_le ?_ measurable_const
  unfold ip; fun_prop

theorem measurableSet_Core : MeasurableSet Core :=
  measurableSet_Hex.inter (measurableSet_le measurable_nsq measurable_const)

theorem measurableSet_W_prod : MeasurableSet {z : PQ × PQ | z.2 ∈ W z.1} := by
  have : {z : PQ × PQ | z.2 ∈ W z.1} = ⋂ i : ℤ, ⋂ j : ℤ,
      {z : PQ × PQ | 2 * ip z.2 (z.1 + latPt i j) < nsq (z.1 + latPt i j)} := by
    ext z; simp [W]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_lt ?_ ?_
  · unfold ip; fun_prop
  · unfold nsq; fun_prop

theorem measurableSet_K_prod : MeasurableSet {z : PQ × PQ | z.2 ∈ KSet z.1} := by
  have h3 : MeasurableSet {z : PQ × PQ | ∀ i j : ℤ,
      2 * ip z.2 (z.1 + latPt i j) ≤ √(nsq z.2) * nsq (z.1 + latPt i j)} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_le ?_ ?_
    · unfold ip; fun_prop
    · unfold nsq; fun_prop
  exact (measurable_snd measurableSet_Core).inter
    ((measurableSet_le measurable_const (measurable_nsq.comp measurable_snd)).inter
      (h3.inter measurableSet_W_prod.compl))

theorem measurableSet_E_prod : MeasurableSet {z : PQ × PQ | z.2 ∈ ESet z.1} :=
  (measurable_snd measurableSet_Hex).inter
    ((measurableSet_lt measurable_const (measurable_nsq.comp measurable_snd)).inter
      measurableSet_W_prod)

theorem measurableSet_W (x : PQ) : MeasurableSet (W x) :=
  measurable_prodMk_left (x := x) measurableSet_W_prod
theorem measurableSet_KSet (x : PQ) : MeasurableSet (KSet x) :=
  measurable_prodMk_left (x := x) measurableSet_K_prod
theorem measurableSet_ESet (x : PQ) : MeasurableSet (ESet x) :=
  measurable_prodMk_left (x := x) measurableSet_E_prod

theorem measurable_K : Measurable K :=
  (measurable_measure_prodMk_left (ν := (volume : Measure PQ)) measurableSet_K_prod).ennreal_toReal
theorem measurable_E : Measurable E :=
  (measurable_measure_prodMk_left (ν := (volume : Measure PQ)) measurableSet_E_prod).ennreal_toReal

theorem volume_Hex_ne_top : volume Hex ≠ ⊤ := by
  rw [PartA1.volume_Hex]; exact ENNReal.ofNat_ne_top

theorem volume_real_Hex : volume.real Hex = 2 := by simp [Measure.real, PartA1.volume_Hex]

theorem ne_top_of_subset {s : Set PQ} (h : s ⊆ Hex) : volume s ≠ ⊤ :=
  measure_ne_top_of_subset h volume_Hex_ne_top

theorem le_two_of_subset {s : Set PQ} (h : s ⊆ Hex) : volume.real s ≤ 2 :=
  volume_real_Hex ▸ measureReal_mono h volume_Hex_ne_top

theorem Core_subset : Core ⊆ Hex := fun _ h => h.1
theorem KSet_subset (x : PQ) : KSet x ⊆ Hex := fun _ h => h.1.1
theorem ESet_subset (x : PQ) : ESet x ⊆ Hex := fun _ h => h.1

theorem K_nonneg (x : PQ) : 0 ≤ K x := measureReal_nonneg
theorem E_nonneg (x : PQ) : 0 ≤ E x := measureReal_nonneg
theorem K_le_two (x : PQ) : K x ≤ 2 := le_two_of_subset (KSet_subset x)
theorem E_le_two (x : PQ) : E x ≤ 2 := le_two_of_subset (ESet_subset x)

/-! ### The first-order bound -/

theorem nsq_sub (v c : PQ) : nsq (v - c) = nsq v - 2 * ip v c + nsq c := by
  simp only [nsq, ip, Prod.fst_sub, Prod.snd_sub]; ring

theorem nsq_smul (t : ℝ) (v : PQ) : nsq (t • v) = t ^ 2 * nsq v := by
  simp only [nsq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem ip_smul (t : ℝ) (v c : PQ) : ip (t • v) c = t * ip v c := by
  simp only [ip, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem latPt_zero : latPt 0 0 = 0 := by ext <;> simp [latPt]

/-- Inside the open unit disk about `q k`, every point is nearer to `q k` than to some whole class. -/
theorem exists_mem_W {n : ℕ} {q : Fin n → PQ}
    (hcov : ∀ y : PQ, ∃ k, ∀ i j : ℤ, 1 ≤ nsq (y - q k - latPt i j)) (k : Fin n) {v : PQ}
    (hv : nsq v < 1) : ∃ m, m ≠ k ∧ v ∈ W (q m - q k) := by
  obtain ⟨m, hm⟩ := hcov (q k + v)
  refine ⟨m, ?_, fun i j => ?_⟩
  · rintro rfl
    have := hm 0 0
    rw [latPt_zero, add_sub_cancel_left, sub_zero] at this
    linarith
  · have h := hm i j
    rw [show q k + v - q m - latPt i j = v - (q m - q k + latPt i j) by abel, nsq_sub] at h
    linarith

theorem exists_mem_KSet {n : ℕ} {q : Fin n → PQ}
    (hcov : ∀ y : PQ, ∃ k, ∀ i j : ℤ, 1 ≤ nsq (y - q k - latPt i j)) (k : Fin n) {y : PQ}
    (hy : y ∈ Core) (hS : ∀ j, j ≠ k → y ∉ W (q j - q k)) :
    ∃ m, m ≠ k ∧ y ∈ KSet (q m - q k) := by
  have h1 : 1 ≤ nsq y := by
    by_contra h
    obtain ⟨m, hm, hW⟩ := exists_mem_W hcov k (not_le.1 h)
    exact hS m hm hW
  set r := √(nsq y) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = nsq y := Real.sq_sqrt (by linarith)
  have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, ∃ m, m ≠ k ∧ (t / r) • y ∈ W (q m - q k) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    refine exists_mem_W hcov k ?_
    rw [nsq_smul, ← hr2, div_pow, div_mul_cancel₀ _ (by positivity)]
    nlinarith [ht.1, ht.2]
  obtain ⟨m, hm⟩ : ∃ m, ∃ᶠ t : ℝ in 𝓝[<] 1, m ≠ k ∧ (t / r) • y ∈ W (q m - q k) := by
    by_contra hcon
    simp only [not_exists, not_frequently] at hcon
    obtain ⟨t, ⟨m, h⟩, ht⟩ := (hev.and (eventually_all.2 hcon)).exists
    exact ht m h
  have hmk : m ≠ k := hm.exists.choose_spec.1
  refine ⟨m, hmk, hy, h1, fun i j => ?_, hS m hmk⟩
  set c := q m - q k + latPt i j
  have ht : Tendsto (fun t : ℝ => t * (2 * ip y c)) (𝓝[<] 1) (𝓝 (1 * (2 * ip y c))) :=
    ((continuous_id.mul continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_frequently ht (b := r * nsq c) (hm.mono fun t h => by
    have h' := h.2 i j
    rw [ip_smul] at h'
    have h2 := mul_lt_mul_of_pos_left h' hr0
    have h3 : r * (2 * (t / r * ip y c)) = t * (2 * ip y c) := by field_simp
    exact (h3 ▸ h2).le)
  linarith

theorem first_order {n : ℕ} (q : Fin n → PQ)
    (hcov : ∀ y : PQ, ∃ k, ∀ i j : ℤ, 1 ≤ nsq (y - q k - latPt i j)) (k : Fin n) (i : Option (Fin n))
    (hi : ∀ j ∈ i, j ≠ k) :
    volume.real Core + (i.elim 0 fun j => E (q j - q k)) ≤
      2 - volume.real {y | y ∈ Hex ∧ ∀ j, j ≠ k → y ∉ W (q j - q k)} +
        ∑ j ∈ Finset.univ.erase k, K (q j - q k) := by
  set M : Set PQ := {y | y ∈ Hex ∧ ∀ j, j ≠ k → y ∉ W (q j - q k)} with hM
  have hMH : M ⊆ Hex := fun _ h => h.1
  have hMm : MeasurableSet M := by
    have : M = Hex ∩ ⋂ j, ⋂ (_ : j ≠ k), (W (q j - q k))ᶜ := by ext y; simp [hM]
    rw [this]
    exact measurableSet_Hex.inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (measurableSet_W _).compl)
  have hS : volume.real (Hex \ M) = 2 - volume.real M := by
    rw [measureReal_sdiff hMH hMm volume_Hex_ne_top, volume_real_Hex]
  have hcore : volume.real Core ≤ volume.real ((Hex \ M) ∩ Core) +
      ∑ j ∈ Finset.univ.erase k, K (q j - q k) := by
    have hsub : Core ⊆ ((Hex \ M) ∩ Core) ∪ ⋃ j ∈ Finset.univ.erase k, KSet (q j - q k) := by
      intro y hy
      by_cases h : y ∈ M
      · obtain ⟨m, hm, hK⟩ := exists_mem_KSet hcov k hy h.2
        exact Or.inr (Set.mem_iUnion₂.2 ⟨m, by simp [hm], hK⟩)
      · exact Or.inl ⟨⟨hy.1, h⟩, hy⟩
    have hU : (⋃ j ∈ Finset.univ.erase k, KSet (q j - q k)) ⊆ Hex :=
      Set.iUnion₂_subset fun j _ => KSet_subset _
    calc volume.real Core ≤ _ := measureReal_mono hsub
          (ne_top_of_subset (Set.union_subset (fun y h => h.2.1) hU))
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := by gcongr; exact measureReal_biUnion_finset_le _ _
  have hE : volume.real ((Hex \ M) ∩ Core) + (i.elim 0 fun j => E (q j - q k)) ≤
      volume.real (Hex \ M) := by
    have hfin : volume (Hex \ M) ≠ ⊤ := ne_top_of_subset Set.sdiff_subset
    cases i with
    | none => simpa using measureReal_mono Set.inter_subset_left hfin
    | some j =>
      have hj : j ≠ k := hi j rfl
      have hdis : Disjoint ((Hex \ M) ∩ Core) (ESet (q j - q k)) :=
        Set.disjoint_left.2 fun y h h' => absurd h.2.2 (not_le.2 h'.2.1)
      change _ + volume.real (ESet (q j - q k)) ≤ _
      rw [← measureReal_union hdis (measurableSet_ESet _)
        (ne_top_of_subset fun y h => h.2.1) (ne_top_of_subset (ESet_subset _))]
      refine measureReal_mono (Set.union_subset Set.inter_subset_left fun y h => ?_) hfin
      exact ⟨h.1, fun h' => h'.2 j hj h.2.2⟩
  linarith

/-! ### Averages over rotations -/

theorem continuous_circ (r : ℝ) : Continuous (circ r) := by unfold circ; fun_prop

theorem intervalIntegrable_of_bdd {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x)
    (h2 : ∀ x, g x ≤ 2) (a b : ℝ) : IntervalIntegrable g volume a b :=
  (intervalIntegrable_const (c := (2 : ℝ))).mono_fun hg.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (h0 x)] using h2 x)

theorem intervalIntegrable_K_circ (r a b : ℝ) :
    IntervalIntegrable (fun α => K (circ r α)) volume a b :=
  intervalIntegrable_of_bdd (measurable_K.comp (continuous_circ r).measurable)
    (fun _ => K_nonneg _) (fun _ => K_le_two _) a b

theorem intervalIntegrable_E_circ (r a b : ℝ) :
    IntervalIntegrable (fun α => E (circ r α)) volume a b :=
  intervalIntegrable_of_bdd (measurable_E.comp (continuous_circ r).measurable)
    (fun _ => E_nonneg _) (fun _ => E_le_two _) a b

theorem circ_periodic (r : ℝ) : Function.Periodic (circ r) (2 * Real.pi) := fun α => by
  simp [circ]

theorem integral_circ_add (f : PQ → ℝ) (r β : ℝ) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), f (circ r (α + β)) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), f (circ r α) := by
  rw [intervalIntegral.integral_comp_add_right (fun α => f (circ r α)) β]
  have hp : Function.Periodic (fun α => f (circ r α)) (2 * Real.pi) := fun α =>
    congrArg f (circ_periodic r α)
  have := hp.intervalIntegral_add_eq β 0
  rw [zero_add] at this ⊢
  rwa [add_comm (2 * Real.pi) β]

theorem exists_rot_eq_circ (d : PQ) : ∃ β, ∀ α, rot α d = circ √(nsq d) (α + β) := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h30 : √3 ≠ (0 : ℝ) := by positivity
  let z : ℂ := ⟨d.1, √3 * d.2⟩
  have hz : ‖z‖ = √(nsq d) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [z, nsq]
    linear_combination d.2 ^ 2 * h3
  have hc : √(nsq d) * Real.cos z.arg = d.1 := by rw [← hz]; exact Complex.norm_mul_cos_arg z
  have hs : √(nsq d) * Real.sin z.arg = √3 * d.2 := by rw [← hz]; exact Complex.norm_mul_sin_arg z
  refine ⟨z.arg, fun α => ?_⟩
  ext
  · simp only [rot, circ, Real.cos_add]
    linear_combination (-Real.cos α) * hc + Real.sin α * hs
  · simp only [rot, circ, Real.sin_add]
    field_simp
    linear_combination (-Real.sin α) * hc - Real.cos α * hs

theorem intervalIntegrable_K_rot (d : PQ) (a b : ℝ) :
    IntervalIntegrable (fun α => K (rot α d)) volume a b :=
  intervalIntegrable_of_bdd (measurable_K.comp (by unfold rot; fun_prop))
    (fun _ => K_nonneg _) (fun _ => K_le_two _) a b

theorem intervalIntegrable_E_rot (d : PQ) (a b : ℝ) :
    IntervalIntegrable (fun α => E (rot α d)) volume a b :=
  intervalIntegrable_of_bdd (measurable_E.comp (by unfold rot; fun_prop))
    (fun _ => E_nonneg _) (fun _ => E_le_two _) a b

theorem integral_K_rot (d : PQ) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), K (rot α d) = 2 * Real.pi * Kbar √(nsq d) := by
  obtain ⟨β, hβ⟩ := exists_rot_eq_circ d
  simp only [hβ, integral_circ_add K, Kbar]
  rw [mul_inv_cancel_left₀ (by positivity)]

theorem integral_E_rot (d : PQ) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), E (rot α d) = 2 * Real.pi * Ebar √(nsq d) := by
  obtain ⟨β, hβ⟩ := exists_rot_eq_circ d
  simp only [hβ, integral_circ_add E, Ebar]
  rw [mul_inv_cancel_left₀ (by positivity)]

theorem rot_sub (α : ℝ) (x y : PQ) : rot α (x - y) = rot α x - rot α y := by
  ext <;> simp only [rot, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem nsq_neg (x : PQ) : nsq (-x) = nsq x := by simp [nsq]

theorem latPt_neg (i j : ℤ) : latPt (-i) (-j) = -latPt i j := by
  ext <;> simp [latPt]; ring

theorem intervalIntegrable_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum s h

theorem averaged {n : ℕ} (hn : 0 < n) (p : Fin n → PQ)
    (hno : ¬ ∃ (α : ℝ) (u : PQ), ∀ k, ∃ i j : ℤ, nsq (rot α (p k) - u - latPt i j) < 1)
    (i : Fin n → Option (Fin n)) (hi : ∀ k, ∀ j ∈ i k, j ≠ k) :
    n * volume.real Core + ∑ k, ((i k).elim 0 fun j => Ebar √(nsq (p j - p k))) ≤
      2 * n - 2 + ∑ k, ∑ j ∈ Finset.univ.erase k, Kbar √(nsq (p j - p k)) := by
  have hpt : ∀ α : ℝ, n * volume.real Core +
      ∑ k, ((i k).elim 0 fun j => E (rot α (p j - p k))) ≤
      2 * n - 2 + ∑ k, ∑ j ∈ Finset.univ.erase k, K (rot α (p j - p k)) := by
    intro α
    have hcov : ∀ y : PQ, ∃ k, ∀ i j : ℤ, 1 ≤ nsq (y - rot α (p k) - latPt i j) := by
      intro y
      by_contra hcon
      push Not at hcon
      refine hno ⟨α, y, fun k => ?_⟩
      obtain ⟨a, b, hab⟩ := hcon k
      refine ⟨-a, -b, ?_⟩
      rw [latPt_neg, ← nsq_neg, show -(rot α (p k) - y - -latPt a b) = y - rot α (p k) - latPt a b by abel]
      exact hab
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      first_order (fun k => rot α (p k)) hcov k (i k) (hi k)
    have h2 := PartA1.two_le_sum_missed hn (fun k => rot α (p k))
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    simp only [rot_sub]
    linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hEi : ∀ k ∈ Finset.univ, IntervalIntegrable
      (fun α => (i k).elim 0 fun j => E (rot α (p j - p k))) volume 0 (2 * Real.pi) := by
    intro k _
    cases i k with
    | none => exact intervalIntegrable_const
    | some j => exact intervalIntegrable_E_rot _ _ _
  have hKi : ∀ k ∈ Finset.univ, IntervalIntegrable
      (fun α => ∑ j ∈ Finset.univ.erase k, K (rot α (p j - p k))) volume 0 (2 * Real.pi) :=
    fun k _ => intervalIntegrable_sum _ fun j _ => intervalIntegrable_K_rot _ _ _
  have hEs := intervalIntegrable_sum _ hEi
  have hKs := intervalIntegrable_sum _ hKi
  have hint := intervalIntegral.integral_mono hpi.le
    ((intervalIntegrable_const (c := n * volume.real Core)).add hEs)
    ((intervalIntegrable_const (c := (2 * n - 2 : ℝ))).add hKs)
    (fun α => by simpa using hpt α)
  have hE1 : ∀ k, ∫ α in (0 : ℝ)..(2 * Real.pi), ((i k).elim 0 fun j => E (rot α (p j - p k))) =
      2 * Real.pi * ((i k).elim 0 fun j => Ebar √(nsq (p j - p k))) := by
    intro k
    cases i k with
    | none => simp
    | some j => exact integral_E_rot _
  have hK1 : ∀ k, ∫ α in (0 : ℝ)..(2 * Real.pi),
      (∑ j ∈ Finset.univ.erase k, K (rot α (p j - p k))) =
      2 * Real.pi * ∑ j ∈ Finset.univ.erase k, Kbar √(nsq (p j - p k)) := by
    intro k
    rw [intervalIntegral.integral_finsetSum fun j _ => intervalIntegrable_K_rot _ _ _,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => integral_K_rot _
  rw [intervalIntegral.integral_add intervalIntegrable_const hEs,
    intervalIntegral.integral_add intervalIntegrable_const hKs,
    intervalIntegral.integral_finsetSum hEi, intervalIntegral.integral_finsetSum hKi] at hint
  simp only [hE1, hK1, ← Finset.mul_sum, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    ← mul_add] at hint
  exact le_of_mul_le_mul_left hint hpi

end SigmaFourteen.PartA2
