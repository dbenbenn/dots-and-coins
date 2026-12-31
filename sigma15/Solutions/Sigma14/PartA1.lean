import Definitions.Def_SigmaFourteen
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The hexagon is a fundamental domain of the triangular lattice, and the averaging over translations
-/

set_option autoImplicit false

noncomputable section

namespace SigmaFourteen.PartA1

open MeasureTheory Set Filter Pointwise

/-! ### Measurability -/

@[fun_prop] lemma continuous_nsq : Continuous nsq := by unfold nsq; fun_prop

lemma continuous_ip (c : PQ) : Continuous fun y => ip y c := by unfold ip; fun_prop

lemma measurableSet_Hex : MeasurableSet Hex := by
  have : Hex = ⋂ (i : ℤ) (j : ℤ), {y | 2 * ip y (latPt i j) ≤ nsq (latPt i j)} := by
    ext y; simp [Hex]
  rw [this]
  exact .iInter fun i => .iInter fun j =>
    measurableSet_le ((continuous_ip _).measurable.const_mul 2) measurable_const

lemma measurableSet_W (x : PQ) : MeasurableSet (W x) := by
  have : W x = ⋂ (i : ℤ) (j : ℤ), {y | 2 * ip y (x + latPt i j) < nsq (x + latPt i j)} := by
    ext y; simp [W]
  rw [this]
  exact .iInter fun i => .iInter fun j =>
    measurableSet_lt ((continuous_ip _).measurable.const_mul 2) measurable_const

lemma measurableSet_Core : MeasurableSet Core :=
  measurableSet_Hex.inter (measurableSet_le continuous_nsq.measurable measurable_const)

lemma measurableSet_KSet (x : PQ) : MeasurableSet (KSet x) := by
  have h : MeasurableSet
      {y | ∀ i j : ℤ, 2 * ip y (x + latPt i j) ≤ √(nsq y) * nsq (x + latPt i j)} := by
    simp only [ofPred_forall]
    exact .iInter fun i => .iInter fun j =>
      measurableSet_le ((continuous_ip _).measurable.const_mul 2)
        (continuous_nsq.sqrt.measurable.mul_const _)
  exact measurableSet_Core.inter
    ((measurableSet_le measurable_const continuous_nsq.measurable).inter
      (h.inter (measurableSet_W x).compl))

lemma measurableSet_ESet (x : PQ) : MeasurableSet (ESet x) :=
  measurableSet_Hex.inter
    ((measurableSet_lt measurable_const continuous_nsq.measurable).inter (measurableSet_W x))

/-! ### The hexagon -/

lemma nsq_nonneg (y : PQ) : 0 ≤ nsq y := by unfold nsq; positivity

lemma nsq_le_of_mem_Hex {y : PQ} (hy : y ∈ Hex) : nsq y ≤ 4 / 3 := by
  have h1 := hy 1 0
  have h2 := hy (-1) 0
  have h3 := hy 0 1
  have h4 := hy 0 (-1)
  have h5 := hy (-1) 1
  have h6 := hy 1 (-1)
  simp only [ip, latPt, nsq] at *
  push_cast at *
  have hp : |y.1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hq : |3 * y.2| ≤ 2 - |y.1| := by
    rcases abs_cases y.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have h0 := abs_nonneg y.1
  have hs : |3 * y.2| ^ 2 ≤ (2 - |y.1|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hq 2
  rw [sq_abs] at hs
  have := sq_abs y.1
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hp)]

/-- `nsq` of a difference. -/
lemma nsq_sub (y c : PQ) : nsq (y - c) = nsq y - 2 * ip y c + nsq c := by
  simp only [nsq, ip, Prod.fst_sub, Prod.snd_sub]; ring

lemma mem_Hex_iff (y : PQ) : y ∈ Hex ↔ ∀ i j : ℤ, nsq y ≤ nsq (y - latPt i j) := by
  simp only [Hex, mem_ofPred_eq, nsq_sub]
  exact forall₂_congr fun i j => ⟨fun h => by linarith, fun h => by linarith⟩

lemma notMem_W_iff (x y : PQ) : y ∉ W x ↔ ∃ i j : ℤ, nsq (y - x - latPt i j) ≤ nsq y := by
  simp only [W, mem_ofPred_eq, not_forall, not_lt, sub_sub, nsq_sub]
  exact exists₂_congr fun i j => ⟨fun h => by linarith, fun h => by linarith⟩

/-! ### The lattice -/

lemma latPt_add (i j k l : ℤ) : latPt i j + latPt k l = latPt (i + k) (j + l) := by
  ext <;> simp [latPt]; ring

lemma latPt_neg (i j : ℤ) : -latPt i j = latPt (-i) (-j) := by
  ext <;> simp [latPt]; ring

lemma latPt_zero : latPt 0 0 = 0 := by ext <;> simp [latPt]

/-- The triangular lattice. -/
def Lam : AddSubgroup PQ where
  carrier := range fun a : ℤ × ℤ => latPt a.1 a.2
  zero_mem' := ⟨(0, 0), latPt_zero⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨(a.1 + b.1, a.2 + b.2), (latPt_add _ _ _ _).symm⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨(-a.1, -a.2), (latPt_neg _ _).symm⟩

lemma latPt_mem (i j : ℤ) : latPt i j ∈ Lam := ⟨(i, j), rfl⟩

instance : Countable Lam := (countable_range fun a : ℤ × ℤ => latPt a.1 a.2).to_subtype

/-- Every point has a nearest lattice point. -/
lemma exists_nearest (z : PQ) :
    ∃ a b : ℤ, ∀ c d : ℤ, nsq (z - latPt a b) ≤ nsq (z - latPt c d) := by
  have key : Tendsto (fun a : ℤ × ℤ => nsq (z - latPt a.1 a.2)) cofinite atTop := by
    refine tendsto_atTop.2 fun B => ?_
    rw [eventually_cofinite]
    set N : ℤ := ⌈|z.1| + |z.2| + 2 * |B| + 2⌉ with hN
    have hN' : |z.1| + |z.2| + 2 * |B| + 2 ≤ (N : ℝ) := Int.le_ceil _
    refine ((finite_Icc (-N) N).prod (finite_Icc (-N) N)).subset ?_
    rintro ⟨i, j⟩ h
    simp only [mem_ofPred_eq, not_le, nsq, latPt, Prod.fst_sub, Prod.snd_sub] at h
    have hB := le_abs_self B
    have hB0 := abs_nonneg B
    have aux : ∀ t : ℝ, t ^ 2 ≤ |B| → |t| ≤ |B| + 1 := fun t ht =>
      abs_le_of_sq_le_sq (by nlinarith) (by linarith)
    have h1 := abs_le.1 (aux (z.1 - (2 * i + j)) (by nlinarith [sq_nonneg (z.2 - j)]))
    have h2 := abs_le.1 (aux (z.2 - j) (by
      nlinarith [sq_nonneg (z.2 - j), sq_nonneg (z.1 - (2 * i + j))]))
    have p1 := le_abs_self z.1
    have p2 := neg_abs_le z.1
    have p3 := le_abs_self z.2
    have p4 := neg_abs_le z.2
    have p5 := abs_nonneg z.1
    refine mk_mem_prod ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> (rify; linarith)
  obtain ⟨a, ha⟩ := key.exists_forall_le
  exact ⟨a.1, a.2, fun c d => ha (c, d)⟩

/-! ### Two fundamental domains -/

instance : (volume : Measure PQ).IsAddLeftInvariant :=
  inferInstanceAs ((volume : Measure ℝ).prod volume).IsAddLeftInvariant

instance : VAddInvariantMeasure Lam PQ volume :=
  ⟨fun c _ _ => measure_preimage_add volume (c : PQ) _⟩

/-- The box `[0, 2) × [0, 1)`. -/
def Box : Set PQ := Ico 0 2 ×ˢ Ico 0 1

lemma volume_Box : volume Box = 2 := by
  rw [Box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp

lemma box_fd : IsAddFundamentalDomain Lam Box volume := by
  refine .mk' (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet fun x => ?_
  refine ⟨⟨latPt (-⌊(x.1 - ⌊x.2⌋) / 2⌋) (-⌊x.2⌋), latPt_mem _ _⟩, ?_, ?_⟩
  · have h1 := Int.floor_le ((x.1 - ⌊x.2⌋) / 2)
    have h2 := Int.lt_floor_add_one ((x.1 - ⌊x.2⌋) / 2)
    have h3 := Int.floor_le x.2
    have h4 := Int.lt_floor_add_one x.2
    simp only [AddSubgroup.vadd_def, vadd_eq_add, Box, mem_prod, mem_Ico, latPt, Prod.fst_add,
      Prod.snd_add]
    push_cast
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨_, ⟨i, j⟩, rfl⟩ h
    simp only [AddSubgroup.vadd_def, vadd_eq_add, Box, mem_prod, mem_Ico, latPt, Prod.fst_add,
      Prod.snd_add] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have e1 : ⌊x.2⌋ = -j := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    have e2 : ⌊(x.1 - ⌊x.2⌋) / 2⌋ = -i := by
      rw [e1, Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    apply Subtype.ext
    simp only [e2]
    rw [e1, neg_neg, neg_neg]

lemma volume_line {l : PQ} (hl : l ≠ 0) (c : ℝ) : volume {y : PQ | 2 * ip y l = c} = 0 := by
  have hm : MeasurableSet {y : PQ | 2 * ip y l = c} :=
    measurableSet_eq_fun ((continuous_ip _).measurable.const_mul 2) measurable_const
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
  have : ∀ᵐ p : ℝ, p ≠ c / (2 * l.1) := by simp [ae_iff]
  filter_upwards [this] with p hp
  refine Set.Subsingleton.measure_zero (fun a ha b hb => ?_) _
  simp only [mem_preimage, mem_ofPred_eq, ip] at ha hb
  by_cases h2 : l.2 = 0
  · have h1 : l.1 ≠ 0 := fun h1 => hl (Prod.ext h1 h2)
    exact absurd (by rw [h2] at ha; field_simp; linarith) hp
  · exact mul_right_cancel₀ h2 (by linarith)

lemma hex_fd : IsAddFundamentalDomain Lam Hex volume := by
  refine .mk'' measurableSet_Hex.nullMeasurableSet (.of_forall fun x => ?_) ?_
    fun g => (measurePreserving_vadd g volume).quasiMeasurePreserving
  · obtain ⟨a, b, h⟩ := exists_nearest x
    refine ⟨⟨latPt (-a) (-b), latPt_mem _ _⟩, ?_⟩
    rw [AddSubgroup.vadd_def, vadd_eq_add, mem_Hex_iff]
    intro i j
    have := h (a + i) (b + j)
    rw [← latPt_add] at this
    simp only [← latPt_neg]
    convert this using 2 <;> abel
  · rintro ⟨_, ⟨i, j⟩, rfl⟩ hg
    have hl : latPt i j ≠ 0 := fun h => hg (Subtype.ext h)
    refine measure_mono_null ?_ (volume_line hl (nsq (latPt i j)))
    rintro y ⟨⟨u, hu, rfl⟩, hy⟩
    have h1 := hy i j
    have h2 := hu (-i) (-j)
    rw [← latPt_neg] at h2
    simp only [AddSubgroup.vadd_def, vadd_eq_add, mem_ofPred_eq] at h1 ⊢
    refine le_antisymm h1 ?_
    simp only [ip, nsq, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at h2 ⊢
    nlinarith

theorem volume_Hex : volume Hex = 2 := (hex_fd.measure_eq box_fd).trans volume_Box

/-! ### Averaging over translations -/

/-- The points at least as far from `q k + Λ` as from every `q j + Λ`. -/
def Far {n : ℕ} (q : Fin n → PQ) (k : Fin n) : Set PQ :=
  {z | ∀ j, ∃ a b : ℤ, ∀ c d : ℤ, nsq (z - q j - latPt a b) ≤ nsq (z - q k - latPt c d)}

lemma measurableSet_Far {n : ℕ} (q : Fin n → PQ) (k : Fin n) : MeasurableSet (Far q k) := by
  simp only [Far, ofPred_forall, ofPred_exists]
  refine .iInter fun j => .iUnion fun a => .iUnion fun b => .iInter fun c => .iInter fun d => ?_
  exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet

lemma vadd_mem_Far {n : ℕ} (q : Fin n → PQ) (k : Fin n) (i j : ℤ) {z : PQ} (hz : z ∈ Far q k) :
    latPt i j + z ∈ Far q k := by
  intro m
  obtain ⟨a, b, h⟩ := hz m
  refine ⟨a + i, b + j, fun c d => ?_⟩
  have := h (c + -i) (d + -j)
  rw [← latPt_add, ← latPt_neg] at this
  rw [← latPt_add]
  convert this using 2 <;> abel

lemma Far_invariant {n : ℕ} (q : Fin n → PQ) (k : Fin n) (g : Lam) :
    (fun x => g +ᵥ x) ⁻¹' Far q k = Far q k := by
  obtain ⟨_, ⟨i, j⟩, rfl⟩ := g
  ext z
  simp only [mem_preimage, AddSubgroup.vadd_def, vadd_eq_add]
  refine ⟨fun h => ?_, vadd_mem_Far q k i j⟩
  have := vadd_mem_Far q k (-i) (-j) h
  rwa [← latPt_neg, neg_add_cancel_left] at this

lemma iUnion_Far {n : ℕ} (hn : 0 < n) (q : Fin n → PQ) : ⋃ k, Far q k = univ := by
  refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
  choose a b h using fun j => exists_nearest (z - q j)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨k, hk⟩ := Finite.exists_max fun j => nsq (z - q j - latPt (a j) (b j))
  exact ⟨k, fun j => ⟨a j, b j, fun c d => (hk j).trans (h k c d)⟩⟩

lemma missed_eq {n : ℕ} (q : Fin n → PQ) (k : Fin n) :
    {y | y ∈ Hex ∧ ∀ j, j ≠ k → y ∉ W (q j - q k)} = (fun y => q k + y) ⁻¹' Far q k ∩ Hex := by
  ext y
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, and_comm (a := y ∈ Hex)]
  refine and_congr_left fun hy => ?_
  rw [mem_Hex_iff] at hy
  simp only [Far, mem_ofPred_eq, notMem_W_iff, add_sub_cancel_left]
  have e : ∀ j, q k + y - q j = y - (q j - q k) := fun j => by abel
  simp only [e]
  constructor
  · intro h j
    by_cases hj : j = k
    · subst hj
      exact ⟨0, 0, fun c d => by simpa [latPt_zero] using hy c d⟩
    · obtain ⟨a, b, hab⟩ := h j hj
      exact ⟨a, b, fun c d => hab.trans (hy c d)⟩
  · intro h j _
    obtain ⟨a, b, hab⟩ := h j
    exact ⟨a, b, by simpa [latPt_zero] using hab 0 0⟩

lemma volume_missed {n : ℕ} (q : Fin n → PQ) (k : Fin n) :
    volume {y | y ∈ Hex ∧ ∀ j, j ≠ k → y ∉ W (q j - q k)} = volume (Far q k ∩ Hex) := by
  have h2 : IsAddFundamentalDomain Lam (q k +ᵥ Hex) volume := hex_fd.vadd_of_comm (q k)
  rw [missed_eq, hex_fd.measure_set_eq h2 (measurableSet_Far q k) (Far_invariant q k),
    ← measure_preimage_add volume (q k) (Far q k ∩ (q k +ᵥ Hex))]
  congr 1
  ext y
  simp [mem_vadd_set]

theorem two_le_sum_missed {n : ℕ} (hn : 0 < n) (q : Fin n → PQ) :
    2 ≤ ∑ k, volume.real {y | y ∈ Hex ∧ ∀ j, j ≠ k → y ∉ W (q j - q k)} := by
  have hfin : ∀ k, volume (Far q k ∩ Hex) ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top (by rw [volume_Hex]; simp) (measure_mono inter_subset_right)
  have h : (2 : ENNReal) ≤ ∑ k, volume (Far q k ∩ Hex) := by
    rw [← volume_Hex]
    calc volume Hex = volume (⋃ k, Far q k ∩ Hex) := by
          rw [← iUnion_inter, iUnion_Far hn, univ_inter]
      _ ≤ _ := measure_iUnion_fintype_le _ _
  simp only [Measure.real, volume_missed]
  rw [← ENNReal.toReal_sum fun k _ => hfin k]
  simpa using ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun k _ => hfin k) h

end SigmaFourteen.PartA1
