import Solutions.Sigma14.CertDefs
import Solutions.Sigma14.PartA1
import Solutions.Sigma14.PartA2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
/-! Symmetries of the shortfall and the excess, their twelve sectors, and bounds of the circle means by cells. -/
namespace SigmaFourteen.PartC1
open MeasureTheory

/-! ### Symmetries -/

theorem nsq_eq_ip (y : PQ) : nsq y = ip y y := by simp only [nsq, ip]; ring

/-- the linear isometries of the plane that preserve the lattice -/
structure Sym (g : PQ → PQ) : Prop where
  ip : ∀ y z, ip (g y) (g z) = ip y z
  add : ∀ y z, g (y + z) = g y + g z
  lat : ∀ i j, ∃ a b, g (latPt i j) = latPt a b
  surj : ∀ i j, ∃ a b, latPt i j = g (latPt a b)
  mp : MeasurePreserving g volume volume

theorem Sym.nsq {g : PQ → PQ} (h : Sym g) (y : PQ) : nsq (g y) = nsq y := by
  rw [nsq_eq_ip, nsq_eq_ip, h.ip]

theorem Sym.forall_iff {g : PQ → PQ} (h : Sym g) (x : PQ) (P : PQ → Prop) :
    (∀ i j, P (g x + latPt i j)) ↔ ∀ i j, P (g (x + latPt i j)) := by
  constructor
  · intro H i j
    obtain ⟨a, b, e⟩ := h.lat i j
    rw [h.add, e]; exact H a b
  · intro H i j
    obtain ⟨a, b, e⟩ := h.surj i j
    rw [e, ← h.add]; exact H a b

theorem Sym.mem_Hex {g : PQ → PQ} (h : Sym g) (y : PQ) : g y ∈ Hex ↔ y ∈ Hex := by
  simp only [Hex, Set.mem_ofPred_eq]
  constructor
  · intro H i j
    obtain ⟨a, b, e⟩ := h.lat i j
    rw [← h.ip, ← h.nsq (latPt i j), e]; exact H a b
  · intro H i j
    obtain ⟨a, b, e⟩ := h.surj i j
    rw [e, h.ip, h.nsq]; exact H a b

theorem Sym.mem_W {g : PQ → PQ} (h : Sym g) (x y : PQ) : g y ∈ W (g x) ↔ y ∈ W x := by
  simp only [W, Set.mem_ofPred_eq]
  rw [h.forall_iff x (fun z => 2 * SigmaFourteen.ip (g y) z < SigmaFourteen.nsq z)]
  simp only [h.ip, h.nsq]

theorem Sym.mem_KSet {g : PQ → PQ} (h : Sym g) (x y : PQ) : g y ∈ KSet (g x) ↔ y ∈ KSet x := by
  simp only [KSet, Core, Set.mem_ofPred_eq]
  rw [h.forall_iff x (fun z => 2 * SigmaFourteen.ip (g y) z ≤ √(SigmaFourteen.nsq (g y)) * SigmaFourteen.nsq z)]
  simp only [h.ip, h.nsq, h.mem_Hex, h.mem_W]

theorem Sym.mem_ESet {g : PQ → PQ} (h : Sym g) (x y : PQ) : g y ∈ ESet (g x) ↔ y ∈ ESet x := by
  simp only [ESet, Set.mem_ofPred_eq, h.nsq, h.mem_Hex, h.mem_W]

theorem Sym.K {g : PQ → PQ} (h : Sym g) (x : PQ) : K (g x) = K x := by
  unfold SigmaFourteen.K Measure.real
  rw [← h.mp.measure_preimage (PartA2.measurableSet_KSet _).nullMeasurableSet]
  congr 2
  ext y; exact h.mem_KSet x y

theorem Sym.E {g : PQ → PQ} (h : Sym g) (x : PQ) : E (g x) = E x := by
  unfold SigmaFourteen.E Measure.real
  rw [← h.mp.measure_preimage (PartA2.measurableSet_ESet _).nullMeasurableSet]
  congr 2
  ext y; exact h.mem_ESet x y

theorem Sym.id : Sym id where
  ip _ _ := rfl
  add _ _ := rfl
  lat i j := ⟨i, j, rfl⟩
  surj i j := ⟨i, j, rfl⟩
  mp := .id _

theorem Sym.comp {f g : PQ → PQ} (hf : Sym f) (hg : Sym g) : Sym (f ∘ g) where
  ip y z := by simp only [Function.comp, hf.ip, hg.ip]
  add y z := by simp only [Function.comp, hf.add, hg.add]
  lat i j := by
    obtain ⟨a, b, e⟩ := hg.lat i j
    simpa only [Function.comp, e] using hf.lat a b
  surj i j := by
    obtain ⟨a, b, e⟩ := hf.surj i j
    obtain ⟨c, d, e'⟩ := hg.surj a b
    exact ⟨c, d, by rw [e, e']; rfl⟩
  mp := hf.mp.comp hg.mp

theorem Sym.iterate {g : PQ → PQ} (h : Sym g) : ∀ k : ℕ, Sym g^[k]
  | 0 => .id
  | k + 1 => (h.iterate k).comp h

instance : (volume : Measure PQ).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod volume).IsAddHaarMeasure

/-- a linear map of finite order preserves areas -/
theorem mp_of_pow (f : PQ →ₗ[ℝ] PQ) {n : ℕ} (hn : n ≠ 0) (h : f ^ n = 1) :
    MeasurePreserving f volume volume := by
  have hd : LinearMap.det f ^ n = 1 := by rw [← map_pow, h, map_one]
  have h1 : |LinearMap.det f| = 1 := by
    refine (pow_eq_one_iff_of_nonneg (abs_nonneg _) hn).1 ?_
    rw [← abs_pow, hd, abs_one]
  have h0 : LinearMap.det f ≠ 0 := by
    intro h0; simp [h0] at h1
  refine ⟨(LinearMap.continuous_of_finiteDimensional f).measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ h0, abs_inv, h1]
  simp

noncomputable def rotLin : PQ →ₗ[ℝ] PQ where
  toFun := rotL
  map_add' x y := by ext <;> simp only [rotL, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c x := by
    ext <;> simp only [rotL, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

def refLin : PQ →ₗ[ℝ] PQ where
  toFun := refL
  map_add' x y := by ext <;> simp only [refL, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c x := by
    ext <;> simp only [refL, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

theorem mp_rotL : MeasurePreserving rotL volume volume := by
  refine mp_of_pow rotLin (n := 6) (by norm_num) (LinearMap.ext fun x => ?_)
  rw [Module.End.pow_apply]
  change rotL (rotL (rotL (rotL (rotL (rotL x))))) = x
  ext <;> simp only [rotL] <;> ring

theorem mp_refL : MeasurePreserving refL volume volume := by
  refine mp_of_pow refLin (n := 2) (by norm_num) (LinearMap.ext fun x => ?_)
  rw [Module.End.pow_apply]
  change refL (refL x) = x
  ext <;> simp only [refL]
  ring

theorem sym_rotL : Sym rotL where
  ip y z := by simp only [rotL, SigmaFourteen.ip]; ring
  add := rotLin.map_add
  lat i j := ⟨i + j, -i, by ext <;> simp only [rotL, latPt] <;> push_cast <;> ring⟩
  surj i j := ⟨-j, i + j, by ext <;> simp only [rotL, latPt] <;> push_cast <;> ring⟩
  mp := mp_rotL

theorem sym_refL : Sym refL where
  ip y z := by simp only [refL, SigmaFourteen.ip]; ring
  add := refLin.map_add
  lat i j := ⟨i + j, -j, by ext <;> simp only [refL, latPt] <;> push_cast <;> ring⟩
  surj i j := ⟨i + j, -j, by ext <;> simp only [refL, latPt] <;> push_cast <;> ring⟩
  mp := mp_refL

theorem K_rotL (x : PQ) : K (rotL x) = K x := sym_rotL.K x
theorem K_refL (x : PQ) : K (refL x) = K x := sym_refL.K x
theorem E_rotL (x : PQ) : E (rotL x) = E x := sym_rotL.E x
theorem E_refL (x : PQ) : E (refL x) = E x := sym_refL.E x

theorem forall_add_lat (x : PQ) (i j : ℤ) (P : PQ → Prop) :
    (∀ a b, P (x + latPt i j + latPt a b)) ↔ ∀ a b, P (x + latPt a b) := by
  simp only [add_assoc, PartA1.latPt_add]
  exact ⟨fun H a b => by simpa using H (a - i) (b - j), fun H a b => H _ _⟩

theorem W_add_lat (x : PQ) (i j : ℤ) : W (x + latPt i j) = W x := by
  ext y
  exact forall_add_lat x i j fun z => 2 * ip y z < nsq z

theorem KSet_add_lat (x : PQ) (i j : ℤ) : KSet (x + latPt i j) = KSet x := by
  ext y
  simp only [KSet, W_add_lat, Set.mem_ofPred_eq]
  rw [forall_add_lat x i j fun z => 2 * ip y z ≤ √(nsq y) * nsq z]

theorem K_add_lat (x : PQ) (i j : ℤ) : K (x + latPt i j) = K x := by
  unfold K; rw [KSet_add_lat]

theorem E_add_lat (x : PQ) (i j : ℤ) : E (x + latPt i j) = E x := by
  unfold E ESet; rw [W_add_lat]

/-! ### Sectors -/

theorem measurableSet_Sec : MeasurableSet Sec := by
  unfold Sec Cone
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le (by fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop)))

theorem mem_Sec (y : PQ) : y ∈ Sec ↔ 0 < y.1 ∧ 0 ≤ y.2 ∧ 3 * y.2 ≤ y.1 := by
  simp only [Sec, Cone, Set.mem_ofPred_eq, zero_mul]
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, b, by linarith⟩

/-- the open sector of 60 degrees about the first axis -/
def Six : Set PQ := {y | 3 * y.2 < y.1 ∧ -(3 * y.2) < y.1}

theorem measurableSet_Six : MeasurableSet Six :=
  (measurableSet_lt (by fun_prop) measurable_fst).inter (measurableSet_lt (by fun_prop) measurable_fst)

theorem rot_iter (y : PQ) :
    rotL^[0] y = y ∧ rotL^[1] y = ((y.1 + 3 * y.2) / 2, (y.2 - y.1) / 2) ∧
    rotL^[2] y = ((3 * y.2 - y.1) / 2, (-y.1 - y.2) / 2) ∧ rotL^[3] y = (-y.1, -y.2) ∧
    rotL^[4] y = (-(y.1 + 3 * y.2) / 2, (y.1 - y.2) / 2) ∧
    rotL^[5] y = ((y.1 - 3 * y.2) / 2, (y.1 + y.2) / 2) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [Function.iterate_succ, Function.iterate_zero,
    Function.comp, id, rotL] <;> ext <;> dsimp only <;> ring

theorem exists_sector {y : PQ} (hy : 1 ≤ nsq y) :
    ∃ k ∈ Finset.range 6, rotL^[k] y ∈ Sec ∨ refL (rotL^[k] y) ∈ Sec := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := rot_iter y
  have key : ∀ z : PQ, nsq z = nsq y → 3 * z.2 ≤ z.1 → -(3 * z.2) ≤ z.1 → z ∈ Sec ∨ refL z ∈ Sec := by
    intro z hz a b
    have hp : 0 < z.1 := by
      by_contra hp
      have e1 : z.1 = 0 := by linarith
      have e2 : z.2 = 0 := by linarith
      rw [← hz, nsq, e1, e2] at hy
      norm_num at hy
    rw [mem_Sec, mem_Sec]
    rcases le_total 0 z.2 with c | c
    · exact Or.inl ⟨hp, c, a⟩
    · exact Or.inr ⟨hp, by simpa [refL] using c, by simpa [refL] using b⟩
  have n : ∀ k, nsq (rotL^[k] y) = nsq y := fun k => (sym_rotL.iterate k).nsq y
  rcases le_total (3 * y.2) y.1 with a | a <;> rcases le_total (-(3 * y.2)) y.1 with b | b <;>
    rcases le_total 0 y.1 with c | c
  · exact ⟨0, by simp, key _ (n 0) (by rw [h0]; linarith) (by rw [h0]; linarith)⟩
  · exact ⟨0, by simp, key _ (n 0) (by rw [h0]; linarith) (by rw [h0]; linarith)⟩
  · exact ⟨5, by simp, key _ (n 5) (by rw [h5]; dsimp only; linarith) (by rw [h5]; dsimp only; linarith)⟩
  · exact ⟨4, by simp, key _ (n 4) (by rw [h4]; dsimp only; linarith) (by rw [h4]; dsimp only; linarith)⟩
  · exact ⟨1, by simp, key _ (n 1) (by rw [h1]; dsimp only; linarith) (by rw [h1]; dsimp only; linarith)⟩
  · exact ⟨2, by simp, key _ (n 2) (by rw [h2]; dsimp only; linarith) (by rw [h2]; dsimp only; linarith)⟩
  · exact ⟨3, by simp, key _ (n 3) (by rw [h3]; dsimp only; linarith) (by rw [h3]; dsimp only; linarith)⟩
  · exact ⟨3, by simp, key _ (n 3) (by rw [h3]; dsimp only; linarith) (by rw [h3]; dsimp only; linarith)⟩

theorem disjoint_Six {a b : ℕ} (ha : a < 6) (hb : b < 6) (hab : a ≠ b) (y : PQ)
    (h1 : rotL^[a] y ∈ Six) (h2 : rotL^[b] y ∈ Six) : False := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := rot_iter y
  interval_cases a <;> interval_cases b <;>
    first
    | exact hab rfl
    | (simp only [e0, e1, e2, e3, e4, e5, Six, Set.mem_ofPred_eq] at h1 h2
       linarith [h1.1, h1.2, h2.1, h2.2])

theorem K_le_sectors (x : PQ) : K x ≤ ∑ k ∈ Finset.range 6,
    (volume.real (KSet (rotL^[k] x) ∩ Sec) + volume.real (KSet (refL (rotL^[k] x)) ∩ Sec)) := by
  have e : ∀ {g : PQ → PQ}, Sym g →
      volume.real (KSet (g x) ∩ Sec) = volume.real (KSet x ∩ g ⁻¹' Sec) := by
    intro g h
    unfold Measure.real
    rw [← h.mp.measure_preimage ((PartA2.measurableSet_KSet _).inter measurableSet_Sec).nullMeasurableSet]
    congr 2
    ext y; exact and_congr_left fun _ => h.mem_KSet x y
  have hs : KSet x ⊆ ⋃ k ∈ Finset.range 6,
      ((KSet x ∩ rotL^[k] ⁻¹' Sec) ∪ (KSet x ∩ (refL ∘ rotL^[k]) ⁻¹' Sec)) := by
    intro y hy
    obtain ⟨k, hk, h⟩ := exists_sector hy.2.1
    exact Set.mem_iUnion₂.2 ⟨k, hk, h.imp (fun h => ⟨hy, h⟩) fun h => ⟨hy, h⟩⟩
  have hsub : (⋃ k ∈ Finset.range 6,
      ((KSet x ∩ rotL^[k] ⁻¹' Sec) ∪ (KSet x ∩ (refL ∘ rotL^[k]) ⁻¹' Sec))) ⊆ Hex :=
    Set.iUnion₂_subset fun k _ => Set.union_subset (fun y h => PartA2.KSet_subset x h.1)
      fun y h => PartA2.KSet_subset x h.1
  calc K x ≤ _ := measureReal_mono hs (PartA2.ne_top_of_subset hsub)
    _ ≤ _ := measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun k _ => by
      rw [e (sym_rotL.iterate k), show refL (rotL^[k] x) = (refL ∘ rotL^[k]) x from rfl,
        e (sym_refL.comp (sym_rotL.iterate k))]
      exact measureReal_union_le _ _

theorem two_sectors_le (z : PQ) :
    volume.real (ESet z ∩ Sec) + volume.real (ESet (refL z) ∩ Sec) ≤ volume.real (ESet z ∩ Six) := by
  have e : volume.real (ESet (refL z) ∩ Sec) = volume.real (ESet z ∩ refL ⁻¹' Sec) := by
    unfold Measure.real
    rw [← sym_refL.mp.measure_preimage
      ((PartA2.measurableSet_ESet _).inter measurableSet_Sec).nullMeasurableSet]
    congr 2
    ext y; exact and_congr_left fun _ => sym_refL.mem_ESet z y
  have hS := measurableSet_Sec
  have fin : ∀ s : Set PQ, volume (ESet z ∩ s) ≠ ⊤ := fun s =>
    PartA2.ne_top_of_subset fun y h => h.1.1
  have l1 : volume {y : PQ | y.2 = 0} = 0 := by
    refine measure_mono_null ?_ (PartA1.volume_line (l := (0, 1)) (by simp) 0)
    intro y hy
    simp only [Set.mem_ofPred_eq, ip] at hy ⊢
    rw [hy]; ring
  have l2 : volume {y : PQ | y.1 = 3 * y.2} = 0 := by
    refine measure_mono_null ?_ (PartA1.volume_line (l := (1, -1)) (by simp) 0)
    intro y hy
    simp only [Set.mem_ofPred_eq, ip] at hy ⊢
    rw [hy]; ring
  have l3 : volume {y : PQ | y.1 = -(3 * y.2)} = 0 := by
    refine measure_mono_null ?_ (PartA1.volume_line (l := (1, 1)) (by simp) 0)
    intro y hy
    simp only [Set.mem_ofPred_eq, ip] at hy ⊢
    rw [hy]; ring
  have hd : AEDisjoint volume (ESet z ∩ Sec) (ESet z ∩ refL ⁻¹' Sec) := by
    refine measure_mono_null ?_ l1
    rintro y ⟨⟨_, h1⟩, _, h2⟩
    rw [Set.mem_preimage] at h2
    rw [mem_Sec] at h1 h2
    simp only [refL] at h2
    exact le_antisymm (by linarith [h2.2.1]) h1.2.1
  rw [e, ← measureReal_union₀
    ((PartA2.measurableSet_ESet _).inter (sym_refL.mp.measurable hS)).nullMeasurableSet hd (fin _) (fin _)]
  have hsub : (ESet z ∩ Sec ∪ ESet z ∩ refL ⁻¹' Sec) ⊆
      (ESet z ∩ Six) ∪ ({y : PQ | y.1 = 3 * y.2} ∪ {y : PQ | y.1 = -(3 * y.2)}) := by
    rintro y h
    have h' : y ∈ ESet z ∧ 3 * y.2 ≤ y.1 ∧ -(3 * y.2) ≤ y.1 := by
      rcases h with ⟨h0, h⟩ | ⟨h0, h⟩
      · rw [mem_Sec] at h
        exact ⟨h0, h.2.2, by linarith [h.1, h.2.1]⟩
      · rw [Set.mem_preimage, mem_Sec] at h
        simp only [refL] at h
        exact ⟨h0, by linarith [h.1, h.2.1], by linarith [h.2.2]⟩
    rcases h'.2.1.eq_or_lt with a | a
    · exact Or.inr (Or.inl a.symm)
    rcases h'.2.2.eq_or_lt with b | b
    · exact Or.inr (Or.inr b.symm)
    exact Or.inl ⟨h'.1, a, b⟩
  have h0 : volume ({y : PQ | y.1 = 3 * y.2} ∪ {y : PQ | y.1 = -(3 * y.2)}) = 0 :=
    measure_union_null l2 l3
  refine ENNReal.toReal_mono (fin _) ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_))
  rw [h0, add_zero]

theorem sectors_le_E (x : PQ) : ∑ k ∈ Finset.range 6,
    (volume.real (ESet (rotL^[k] x) ∩ Sec) + volume.real (ESet (refL (rotL^[k] x)) ∩ Sec)) ≤ E x := by
  have e : ∀ k, volume.real (ESet (rotL^[k] x) ∩ Six) = volume.real (ESet x ∩ rotL^[k] ⁻¹' Six) := by
    intro k
    have h := sym_rotL.iterate k
    unfold Measure.real
    rw [← h.mp.measure_preimage ((PartA2.measurableSet_ESet _).inter measurableSet_Six).nullMeasurableSet]
    congr 2
    ext y; exact and_congr_left fun _ => h.mem_ESet x y
  calc _ ≤ ∑ k ∈ Finset.range 6, volume.real (ESet x ∩ rotL^[k] ⁻¹' Six) :=
        Finset.sum_le_sum fun k _ => (two_sectors_le _).trans (e k).le
    _ = volume.real (⋃ k ∈ Finset.range 6, ESet x ∩ rotL^[k] ⁻¹' Six) := by
        refine (measureReal_biUnion_finset ?_ (fun k _ => ?_) fun k _ => ?_).symm
        · intro a ha b hb hab
          simp only [Finset.coe_range, Set.mem_Iio] at ha hb
          exact Set.disjoint_left.2 fun y h1 h2 => disjoint_Six ha hb hab y h1.2 h2.2
        · exact (PartA2.measurableSet_ESet _).inter ((sym_rotL.iterate k).mp.measurable measurableSet_Six)
        · exact PartA2.ne_top_of_subset fun y h => h.1.1
    _ ≤ E x := measureReal_mono (Set.iUnion₂_subset fun k _ => Set.inter_subset_left)
        (PartA2.ne_top_of_subset (PartA2.ESet_subset x))

/-! ### Circle means as integrals over 30 degrees -/

theorem rotL_circ (r α : ℝ) : rotL (circ r α) = circ r (α - Real.pi / 3) := by
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h30 : √3 ≠ (0 : ℝ) := by positivity
  ext
  · simp only [rotL, circ, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    field_simp
    linear_combination (-r * Real.sin α) * h3
  · simp only [rotL, circ, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    field_simp

theorem refL_circ (r α : ℝ) : refL (circ r α) = circ r (-α) := by
  ext <;> simp only [refL, circ, Real.cos_neg, Real.sin_neg]
  ring

theorem mean_eq {f : ℝ → ℝ} (hp : ∀ α, f (α - Real.pi / 3) = f α) (he : ∀ α, f (-α) = f α)
    (hi : ∀ a b, IntervalIntegrable f volume a b) :
    (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), f α =
      6 / Real.pi * ∫ α in (0 : ℝ)..(Real.pi / 6), f α := by
  have hper : Function.Periodic f (Real.pi / 3) := fun α => by
    rw [← hp (α + Real.pi / 3), add_sub_cancel_right]
  have h1 := hper.intervalIntegral_add_zsmul_eq 6 0 hi
  have h2 := hper.intervalIntegral_add_eq 0 (-(Real.pi / 6))
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hi (-(Real.pi / 6)) 0) (hi 0 (Real.pi / 6))
  have h4 := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := Real.pi / 6)
  simp only [he, neg_zero] at h4
  rw [show (0 : ℝ) + (6 : ℤ) • (Real.pi / 3) = 2 * Real.pi by rw [zsmul_eq_mul]; push_cast; ring] at h1
  rw [show -(Real.pi / 6) + Real.pi / 3 = Real.pi / 6 by ring] at h2
  rw [h1, h2, ← h3, ← h4, zsmul_eq_mul]
  have := Real.pi_ne_zero
  push_cast
  field_simp
  ring

theorem Kbar_eq (r : ℝ) : Kbar r = 6 / Real.pi * ∫ α in (0 : ℝ)..(Real.pi / 6), K (circ r α) :=
  mean_eq (fun α => by rw [← rotL_circ, K_rotL]) (fun α => by rw [← refL_circ, K_refL])
    (PartA2.intervalIntegrable_K_circ r)

theorem Ebar_eq (r : ℝ) : Ebar r = 6 / Real.pi * ∫ α in (0 : ℝ)..(Real.pi / 6), E (circ r α) :=
  mean_eq (fun α => by rw [← rotL_circ, E_rotL]) (fun α => by rw [← refL_circ, E_refL])
    (PartA2.intervalIntegrable_E_circ r)

/-! ### Cells of directions -/

/-- the direction `α` in the coordinate `υ = tan α / √3` -/
theorem circ_tan (r : ℝ) {α : ℝ} (hc : 0 < Real.cos α) :
    circ r α = (r / √(1 + 3 * (Real.tan α / √3) ^ 2),
      r * (Real.tan α / √3) / √(1 + 3 * (Real.tan α / √3) ^ 2)) := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h30 : √3 ≠ (0 : ℝ) := by positivity
  have hs : √(1 + 3 * (Real.tan α / √3) ^ 2) = (Real.cos α)⁻¹ := by
    rw [div_pow, h3, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), ← Real.inv_sqrt_one_add_tan_sq hc, inv_inv]
  rw [hs, Real.tan_eq_sin_div_cos]
  ext
  · simp only [circ]; field_simp
  · simp only [circ]; field_simp

/-- the end of the cells of directions -/
noncomputable def ang (Ms a : ℕ) : ℝ := Real.arctan (√3 * a / Ms)

theorem ang_zero (Ms : ℕ) : ang Ms 0 = 0 := by simp [ang]

theorem ang_mono (Ms : ℕ) : Monotone (ang Ms) := fun a b h => by
  refine Real.arctan_strictMono.monotone ?_
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  gcongr

theorem ang_diff {Ms : ℕ} (hMs : 0 < Ms) (a : ℕ) :
    √3 * Ms / (Ms ^ 2 + 3 * (a + 1) ^ 2) ≤ ang Ms (a + 1) - ang Ms a ∧
    ang Ms (a + 1) - ang Ms a ≤ √3 * Ms / (Ms ^ 2 + 3 * a ^ 2) := by
  have hM : (0 : ℝ) < Ms := by exact_mod_cast hMs
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  set x : ℝ := √3 * a / Ms with hx
  set y : ℝ := √3 * (a + 1 : ℕ) / Ms with hy
  have hx0 : 0 ≤ x := by positivity
  have hxy : x ≤ y := by
    rw [hx, hy]; push_cast; gcongr; linarith
  have hd : y - x = √3 / Ms := by rw [hx, hy]; push_cast; ring
  have h1 : ∀ z : ℝ, √3 * Ms / (Ms ^ 2 + 3 * z ^ 2) = 1 / (1 + (√3 * z / Ms) ^ 2) * (y - x) := by
    intro z
    rw [hd, div_pow, mul_pow, h3]
    field_simp
  have hc : ContinuousOn Real.arctan (Set.Icc x y) := Real.continuous_arctan.continuousOn
  have hdf : DifferentiableOn ℝ Real.arctan (interior (Set.Icc x y)) :=
    Real.differentiable_arctan.differentiableOn
  constructor
  · have := (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv hc hdf (C := 1 / (1 + y ^ 2)) (by
      intro t ht
      rw [interior_Icc] at ht
      rw [Real.deriv_arctan]
      have : 0 < t := hx0.trans_lt ht.1
      have := ht.2.le
      dsimp only
      gcongr) x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
    rw [h1]
    rw [hy] at this ⊢
    push_cast at this ⊢
    simpa [ang] using this
  · have := (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le hc hdf (C := 1 / (1 + x ^ 2)) (by
      intro t ht
      rw [interior_Icc] at ht
      rw [Real.deriv_arctan]
      have := ht.1.le
      dsimp only
      gcongr) x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
    rw [h1]
    exact this

theorem arctan_third : Real.arctan (√3 / 3) = Real.pi / 6 := by
  rw [show √3 / 3 = 1 / √3 by
    have : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
    field_simp; linarith]
  rw [← Real.tan_pi_div_six]
  exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem le_ang {Ms n : ℕ} (hMs : 0 < Ms) (hn : Ms ≤ 3 * n) : Real.pi / 6 ≤ ang Ms n := by
  rw [← arctan_third]
  refine Real.arctan_strictMono.monotone ?_
  have hM : (0 : ℝ) < Ms := by exact_mod_cast hMs
  have hn' : (Ms : ℝ) ≤ 3 * n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by norm_num) hM, mul_assoc]
  gcongr; linarith

theorem ang_le {Ms n : ℕ} (hMs : 0 < Ms) (hn : 3 * n ≤ Ms) : ang Ms n ≤ Real.pi / 6 := by
  rw [← arctan_third]
  refine Real.arctan_strictMono.monotone ?_
  have hM : (0 : ℝ) < Ms := by exact_mod_cast hMs
  have hn' : 3 * (n : ℝ) ≤ Ms := by exact_mod_cast hn
  rw [div_le_div_iff₀ hM (by norm_num), mul_assoc]
  gcongr; linarith

/-- a direction of the cell `a` -/
theorem cell_dir {Ms a : ℕ} {α : ℝ} (h1 : ang Ms a ≤ α) (h2 : α ≤ ang Ms (a + 1)) :
    0 < Real.cos α ∧ (a : ℝ) / Ms ≤ Real.tan α / √3 ∧ Real.tan α / √3 ≤ ((a : ℝ) + 1) / Ms := by
  have l : -(Real.pi / 2) < α := (Real.neg_pi_div_two_lt_arctan _).trans_le h1
  have u : α < Real.pi / 2 := h2.trans_lt (Real.arctan_lt_pi_div_two _)
  have s : (0 : ℝ) < √3 := by positivity
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨l, u⟩, ?_, ?_⟩
  · have := Real.strictMonoOn_tan.monotoneOn (Real.arctan_mem_Ioo _) ⟨l, u⟩ h1
    rw [Real.tan_arctan] at this
    rw [le_div_iff₀ s]
    calc _ = √3 * a / Ms := by ring
      _ ≤ _ := this
  · have := Real.strictMonoOn_tan.monotoneOn ⟨l, u⟩ (Real.arctan_mem_Ioo _) h2
    rw [Real.tan_arctan] at this
    push_cast at this
    rw [div_le_iff₀ s]
    calc _ ≤ _ := this
      _ = _ := by ring

theorem Kbar_le_polar (r : ℝ) (Ms n : ℕ) (hMs : 0 < Ms) (hn : Ms ≤ 3 * n) (k : ℕ → ℝ)
    (h : ∀ a < n, ∀ υ : ℝ, (a : ℝ) / Ms ≤ υ → υ ≤ ((a : ℝ) + 1) / Ms →
      K (r / √(1 + 3 * υ ^ 2), r * υ / √(1 + 3 * υ ^ 2)) ≤ k a) :
    Kbar r ≤ 6 * √3 / Real.pi * ∑ a ∈ Finset.range n, k a * Ms / (Ms ^ 2 + 3 * a ^ 2) := by
  have hi := PartA2.intervalIntegrable_K_circ r
  have hpi := Real.pi_pos
  have hk : ∀ a < n, 0 ≤ k a := fun a ha =>
    (PartA2.K_nonneg _).trans (h a ha (a / Ms) le_rfl (by gcongr; linarith))
  have h1 : ∫ α in (0 : ℝ)..(Real.pi / 6), K (circ r α) ≤ ∫ α in (0 : ℝ)..(ang Ms n), K (circ r α) :=
    intervalIntegral.integral_mono_interval le_rfl (by positivity) (le_ang hMs hn)
      (Filter.Eventually.of_forall fun α => PartA2.K_nonneg _) (hi _ _)
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (a := ang Ms) (n := n) fun a _ => hi _ _
  rw [ang_zero] at h2
  have h3 : ∀ a ∈ Finset.range n, ∫ α in (ang Ms a)..(ang Ms (a + 1)), K (circ r α) ≤
      √3 * (k a * Ms / (Ms ^ 2 + 3 * a ^ 2)) := by
    intro a ha
    have ha := Finset.mem_range.1 ha
    calc _ ≤ ∫ α in (ang Ms a)..(ang Ms (a + 1)), k a := by
          refine intervalIntegral.integral_mono_on (ang_mono Ms a.le_succ) (hi _ _)
            intervalIntegrable_const fun α hα => ?_
          obtain ⟨c, u, v⟩ := cell_dir hα.1 hα.2
          rw [circ_tan r c]
          exact h a ha _ u v
      _ = (ang Ms (a + 1) - ang Ms a) * k a := by simp
      _ ≤ √3 * Ms / (Ms ^ 2 + 3 * a ^ 2) * k a :=
          mul_le_mul_of_nonneg_right (ang_diff hMs a).2 (hk a ha)
      _ = _ := by ring
  rw [Kbar_eq]
  calc _ ≤ 6 / Real.pi * ∑ a ∈ Finset.range n, √3 * (k a * Ms / (Ms ^ 2 + 3 * a ^ 2)) := by
        gcongr
        exact h1.trans (h2.symm.le.trans (Finset.sum_le_sum h3))
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem polar_le_Ebar (r : ℝ) (Ms n : ℕ) (hMs : 0 < Ms) (hn : 3 * n ≤ Ms) (k : ℕ → ℝ) (hk : ∀ a, 0 ≤ k a)
    (h : ∀ a < n, ∀ υ : ℝ, (a : ℝ) / Ms ≤ υ → υ ≤ ((a : ℝ) + 1) / Ms →
      k a ≤ E (r / √(1 + 3 * υ ^ 2), r * υ / √(1 + 3 * υ ^ 2))) :
    6 * √3 / Real.pi * ∑ a ∈ Finset.range n, k a * Ms / (Ms ^ 2 + 3 * (a + 1) ^ 2) ≤ Ebar r := by
  have hi := PartA2.intervalIntegrable_E_circ r
  have hpi := Real.pi_pos
  have h1 : ∫ α in (0 : ℝ)..(ang Ms n), E (circ r α) ≤ ∫ α in (0 : ℝ)..(Real.pi / 6), E (circ r α) :=
    intervalIntegral.integral_mono_interval le_rfl
      (by simpa only [ang_zero] using ang_mono Ms (Nat.zero_le n)) (ang_le hMs hn)
      (Filter.Eventually.of_forall fun α => PartA2.E_nonneg _) (hi _ _)
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (a := ang Ms) (n := n) fun a _ => hi _ _
  rw [ang_zero] at h2
  have h3 : ∀ a ∈ Finset.range n, √3 * (k a * Ms / (Ms ^ 2 + 3 * (a + 1) ^ 2)) ≤
      ∫ α in (ang Ms a)..(ang Ms (a + 1)), E (circ r α) := by
    intro a ha
    have ha := Finset.mem_range.1 ha
    calc _ = √3 * Ms / (Ms ^ 2 + 3 * (a + 1) ^ 2) * k a := by ring
      _ ≤ (ang Ms (a + 1) - ang Ms a) * k a :=
          mul_le_mul_of_nonneg_right (ang_diff hMs a).1 (hk a)
      _ = ∫ α in (ang Ms a)..(ang Ms (a + 1)), k a := by simp
      _ ≤ _ := by
          refine intervalIntegral.integral_mono_on (ang_mono Ms a.le_succ)
            intervalIntegrable_const (hi _ _) fun α hα => ?_
          obtain ⟨c, u, v⟩ := cell_dir hα.1 hα.2
          rw [circ_tan r c]
          exact h a ha _ u v
  rw [Ebar_eq]
  calc _ = 6 / Real.pi * ∑ a ∈ Finset.range n, √3 * (k a * Ms / (Ms ^ 2 + 3 * (a + 1) ^ 2)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ _ := by
        gcongr
        exact (Finset.sum_le_sum h3).trans (h2.le.trans h1)

/-! ### Rows -/

/-- the end of the rows on the arc of 30 degrees -/
noncomputable def row (r : ℝ) (nq j : ℕ) : ℝ := min (Real.pi / 6) (Real.arcsin (√3 * j / (nq * r)))

theorem row_mono {r : ℝ} (hr : 0 < r) (nq : ℕ) : Monotone (row r nq) := fun a b h => by
  refine min_le_min le_rfl (Real.monotone_arcsin ?_)
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  gcongr

/-- Bound of a mean by the rows; `0 ≤ k j` is needed since a row that misses the arc puts no condition on `k j`. -/
theorem Kbar_le_rows_of_nonneg (r : ℝ) (hr : 0 < r) (nq J : ℕ) (hnq : 0 < nq) (hJ : r ^ 2 * nq ^ 2 ≤ 12 * J ^ 2)
    (k lo : ℕ → ℝ) (hk : ∀ j < J, 0 ≤ k j) (hlo : ∀ j < J, 0 < lo j)
    (h : ∀ j < J, ∀ p q : ℝ, 0 < p → nsq (p, q) = r ^ 2 → 3 * q ≤ p → (j : ℝ) / nq ≤ q → q ≤ ((j : ℝ) + 1) / nq →
      lo j ≤ p ∧ K (p, q) ≤ k j) :
    Kbar r ≤ 6 * √3 / Real.pi * ∑ j ∈ Finset.range J, k j / (nq * lo j) := by
  have hi := PartA2.intervalIntegrable_K_circ r
  have hpi := Real.pi_pos
  have hN : (0 : ℝ) < nq := by exact_mod_cast hnq
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have s3 : (0 : ℝ) < √3 := by positivity
  have r0 : row r nq 0 = 0 := by simp [row]; positivity
  have rJ : row r nq J = Real.pi / 6 := by
    refine min_eq_left ?_
    rw [Real.le_arcsin_iff_sin_le' ⟨by linarith, by linarith⟩, Real.sin_pi_div_six,
      le_div_iff₀ (by positivity)]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, mul_pow, h3]
    linarith
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (a := row r nq) (n := J) fun a _ => hi _ _
  rw [r0, rJ] at h2
  have hc : ∀ j ∈ Finset.range J, ∫ α in (row r nq j)..(row r nq (j + 1)), K (circ r α) ≤
      √3 * (k j / (nq * lo j)) := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    have hl := hlo j hj
    have hk := hk j hj
    rcases (row_mono hr nq j.le_succ).eq_or_lt with he | hlt
    · rw [he, intervalIntegral.integral_same]; positivity
    have u6 : row r nq (j + 1) ≤ Real.pi / 6 := min_le_left _ _
    have l0 : 0 ≤ row r nq j := by rw [← r0]; exact row_mono hr nq (Nat.zero_le j)
    have ej : row r nq j = Real.arcsin (√3 * j / (nq * r)) := by
      rcases min_choice (Real.pi / 6) (Real.arcsin (√3 * j / (nq * r))) with e | e
      · exact absurd (hlt.trans_le u6) (by rw [row, e]; exact lt_irrefl _)
      · exact e
    have t0 : 0 ≤ √3 * j / (nq * r) := by positivity
    have t1 : √3 * j / (nq * r) ≤ 1 := by
      by_contra hcon
      have := Real.arcsin_of_one_le (not_le.1 hcon).le
      rw [← ej] at this
      linarith
    have sj : Real.sin (row r nq j) = √3 * j / (nq * r) := by
      rw [ej, Real.sin_arcsin (by linarith) t1]
    have sj' : Real.sin (row r nq (j + 1)) ≤ √3 * (j + 1) / (nq * r) := by
      have := (Real.le_arcsin_iff_sin_le' (x := row r nq (j + 1)) ⟨by linarith, by linarith⟩).1
        (min_le_right _ _)
      push_cast at this
      exact this
    -- the points of the cell
    have pt : ∀ α, row r nq j ≤ α → α ≤ row r nq (j + 1) →
        lo j ≤ r * Real.cos α ∧ K (circ r α) ≤ k j := by
      intro α a1 a2
      have m1 : Real.sin (row r nq j) ≤ Real.sin α :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) a1
      have m2 : Real.sin α ≤ Real.sin (row r nq (j + 1)) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) a2
      have m3 : Real.sin α ≤ 1 / 2 := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (a2.trans u6)
      have m4 : √3 / 2 ≤ Real.cos α := by
        rw [← Real.cos_pi_div_six]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (l0.trans a1) (by linarith) (a2.trans u6)
      have c0 : 0 < Real.cos α := lt_of_lt_of_le (by positivity) m4
      have e3 : 3 / √3 = √3 := by field_simp; linarith
      refine h j hj (r * Real.cos α) (r * Real.sin α / √3) (by positivity) ?_ ?_ ?_ ?_
      · simp only [nsq]
        rw [div_pow, h3]
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq α
      · calc 3 * (r * Real.sin α / √3) = r * Real.sin α * (3 / √3) := by ring
          _ = r * (Real.sin α * √3) := by rw [e3]; ring
          _ ≤ r * (1 / 2 * √3) := by gcongr
          _ ≤ r * Real.cos α := by gcongr; linarith
      · rw [sj] at m1
        calc (j : ℝ) / nq = r * (√3 * j / (nq * r)) / √3 := by field_simp
          _ ≤ _ := by gcongr
      · calc r * Real.sin α / √3 ≤ r * (√3 * (j + 1) / (nq * r)) / √3 := by
              gcongr; exact m2.trans sj'
          _ = _ := by field_simp
    have w := (convex_Icc (row r nq j) (row r nq (j + 1))).mul_sub_le_image_sub_of_le_deriv
      Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn (C := lo j / r) (by
        intro t ht
        rw [interior_Icc] at ht
        rw [Real.deriv_sin, div_le_iff₀ hr, mul_comm]
        exact (pt t ht.1.le ht.2.le).1) _ ⟨le_rfl, hlt.le⟩ _ ⟨hlt.le, le_rfl⟩ hlt.le
    have wd : row r nq (j + 1) - row r nq j ≤ √3 / (nq * lo j) := by
      have : lo j / r * (row r nq (j + 1) - row r nq j) ≤ √3 / (nq * r) := by
        refine w.trans ?_
        rw [sj]
        calc _ ≤ √3 * (j + 1) / (nq * r) - √3 * j / (nq * r) := by gcongr
          _ = _ := by ring
      calc _ = r / lo j * (lo j / r * (row r nq (j + 1) - row r nq j)) := by field_simp
        _ ≤ r / lo j * (√3 / (nq * r)) := by gcongr
        _ = _ := by field_simp
    calc _ ≤ ∫ α in (row r nq j)..(row r nq (j + 1)), k j :=
          intervalIntegral.integral_mono_on hlt.le (hi _ _) intervalIntegrable_const
            fun α hα => (pt α hα.1 hα.2).2
      _ = (row r nq (j + 1) - row r nq j) * k j := by simp
      _ ≤ √3 / (nq * lo j) * k j := by gcongr
      _ = _ := by ring
  rw [Kbar_eq]
  calc _ ≤ 6 / Real.pi * ∑ j ∈ Finset.range J, √3 * (k j / (nq * lo j)) := by
        gcongr
        exact h2.symm.le.trans (Finset.sum_le_sum hc)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Without `0 ≤ k j` the bound by rows is false: here the row `1` misses the arc. -/
theorem Kbar_le_rows_needs_nonneg : ¬ ∀ (r : ℝ) (_ : 0 < r) (nq J : ℕ) (_ : 0 < nq)
    (_ : r ^ 2 * nq ^ 2 ≤ 12 * J ^ 2) (k lo : ℕ → ℝ) (_ : ∀ j < J, 0 < lo j)
    (_ : ∀ j < J, ∀ p q : ℝ, 0 < p → nsq (p, q) = r ^ 2 → 3 * q ≤ p → (j : ℝ) / nq ≤ q →
      q ≤ ((j : ℝ) + 1) / nq → lo j ≤ p ∧ K (p, q) ≤ k j),
    Kbar r ≤ 6 * √3 / Real.pi * ∑ j ∈ Finset.range J, k j / (nq * lo j) := by
  intro H
  have h := H 1 one_pos 1 2 one_pos (by norm_num) (fun j => if j = 0 then 2 else -10)
    (fun j => 1 / 2) (fun j _ => by norm_num) (by
      intro j hj p q hp hn h3 hq1 hq2
      simp only [nsq] at hn
      interval_cases j
      · norm_num at hq1
        exact ⟨by nlinarith, by simpa using PartA2.K_le_two _⟩
      · norm_num at hq1
        nlinarith)
  have h0 : 0 ≤ Kbar 1 := by
    rw [Kbar_eq]
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by positivity) fun _ _ => PartA2.K_nonneg _)
  have : 0 < 6 * √3 / Real.pi := by positivity
  norm_num [Finset.sum_range_succ] at h
  nlinarith
end SigmaFourteen.PartC1
