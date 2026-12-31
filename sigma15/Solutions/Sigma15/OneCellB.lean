import Solutions.Sigma15.OneCellA
/-! # The one-partner bound by arcs: the recursions over the trees -/
set_option autoImplicit false
open MeasureTheory SigmaFourteen Finset
namespace SigmaFifteen.One
open SigmaFifteen SigmaFifteen.OneArc
noncomputable section

theorem mHB : MeasurableSet HB := measurableSet_LW _ _ _ _
theorem int_bdd {u g : PQ → ℝ} {B : Set PQ} (mB : MeasurableSet B) (iu : IntegrableOn u B) (mg : Measurable g) {C : ℝ} (h : ∀ y ∈ B, |g y| ≤ C) :
    IntegrableOn (fun y => u y * g y) B := by
  refine Integrable.mono' (iu.norm.const_mul C) (iu.aestronglyMeasurable.mul mg.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' mB).2 (Filter.Eventually.of_forall fun y hy => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (h y hy) (abs_nonneg _)

/-- a bounded measurable function for every `ε` -/
structure Bd (F : ℝ → PQ → ℝ) : Prop where
  meas : ∀ ε, Measurable (F ε)
  nn : ∀ ε y, 0 ≤ F ε y
  le : ∃ C, ∀ ε y, F ε y ≤ C
theorem Bd.int {F : ℝ → PQ → ℝ} (h : Bd F) {u : PQ → ℝ} {B : Set PQ} (mB : MeasurableSet B) (iu : IntegrableOn u B) (ε : ℝ) :
    IntegrableOn (fun y => u y * F ε y) B := by
  obtain ⟨C, hC⟩ := h.le
  exact int_bdd mB iu (h.meas ε) (C := C) fun y _ => by rw [abs_of_nonneg (h.nn ε y)]; exact hC ε y
theorem Bd.int_nn {F : ℝ → PQ → ℝ} (h : Bd F) {u : PQ → ℝ} (hu : ∀ y, 0 ≤ u y) (B : Set PQ) (ε : ℝ) : 0 ≤ ∫ y in B, u y * F ε y :=
  integral_nonneg fun y => mul_nonneg (hu y) (h.nn ε y)
theorem Bd.int_z {F : ℝ → PQ → ℝ} (h : Bd F) {u : PQ → ℝ} (hu : ∀ y, 0 ≤ u y) {B : Set PQ} (mB : MeasurableSet B) (iu : IntegrableOn u B)
    (h0 : ∫ y in B, u y = 0) (ε : ℝ) : ∫ y in B, u y * F ε y = 0 := by
  obtain ⟨C, hC⟩ := h.le
  refine le_antisymm ?_ (h.int_nn hu B ε)
  have := setIntegral_mono_on (h.int mB iu ε) (iu.mul_const C) mB fun y _ => mul_le_mul_of_nonneg_left (hC ε y) (hu y)
  rwa [integral_mul_const, h0, zero_mul] at this
theorem int_zero_on {u f : PQ → ℝ} {B : Set PQ} (_ : MeasurableSet B) (h : ∀ y ∈ B, f y = 0) : ∫ y in B, u y * f y = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun y hy => by rw [h y hy, mul_zero]

theorem HB_bd {y : PQ} (h : y ∈ HB) : |y.1| ≤ 1 ∧ |y.2| ≤ 1 := by
  obtain ⟨⟨p0, p1⟩, p2, p3⟩ := h
  rw [mul_zero] at p2
  exact ⟨abs_le.2 ⟨by linarith, p1.le⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

abbrev I1 : Set ℝ := Set.Icc (-1) 1

section N
variable {t : Tree} {s lev : ℕ} {u : PQ → ℝ} (hT : TreeOK t s lev u) (hs : s + lev ≤ Dm) (hu : ∀ y, 0 ≤ u y) (iu : IntegrableOn u HB)
include hT hs hu iu

/-- one box, from above -/
theorem leaf_up {F : ℝ → PQ → ℝ} (hF : Bd F) {k i j : ℕ} (hk : k ≤ lev) (hi : i < 16 * 2 ^ k) (hj : j < 4 * 2 ^ k)
    (hW : (t.node k (4 * 2 ^ k) i j).W ≠ 0) {v d : ℕ} {neg : Bool}
    (h : AffUp ((t.node k (4 * 2 ^ k) i j).box ∩ {y | Pt y}) (t.node k (4 * 2 ^ k) i j).cen (t.node k (4 * 2 ^ k) i j).dc F v (sgn neg d)) (S : Acc) {ε : ℝ} (hε : ε ∈ I1) :
    S.val ε + 2 ^ 26 * (∫ y in bx s k i j, u y * F ε y) ≤ (S.add (t.node k (4 * 2 ^ k) i j).W v neg d).val ε := by
  obtain ⟨hm, -, hb, hle, -, m1, m2⟩ := (hT.ok k hk i hi j hj).2 hW
  set n := t.node k (4 * 2 ^ k) i j
  have sub := bx_sub_HB (s := s) (k := k) (by omega) hi hj
  have mB : MeasurableSet (bx s k i j) := measurableSet_LW _ _ _ _
  have ib := iu.mono_set sub
  have j1 := int_bdd mB ib (measurable_fst.sub_const n.cen.1) (C := 1 + |n.cen.1|) fun y hy => (abs_sub _ _).trans (add_le_add_left (HB_bd (sub hy)).1 _)
  have j2 := int_bdd mB ib (measurable_snd.sub_const n.cen.2) (C := 1 + |n.cen.2|) fun y hy => (abs_sub _ _).trans (add_le_add_left (HB_bd (sub hy)).2 _)
  have := affUp_int (φ := id) mB (S := n.box ∩ {y | Pt y}) (fun y hy => (⟨hb hy, HB_Pt (sub hy)⟩ : y ∈ n.box ∩ {y | Pt y})) (fun y _ => hu y) ib j1 j2 hm m1 m2 h hε (hF.int mB ib ε)
  have h0 := (hF.int_nn hu (bx s k i j) ε).trans this
  have hv : 0 ≤ v + sgn neg d * ε := nonneg_of_mul_nonneg_right h0 hm
  have h1 := mul_le_mul_of_nonneg_right hle hv
  have h2 := S.val_add n.W v neg d hε
  simp only [id] at this
  have h3 : (2 : ℝ) ^ 26 * (n.W / 2 ^ 50 * (v + sgn neg d * ε)) = n.W * (v + sgn neg d * ε) / 2 ^ 24 := by ring
  linarith [mul_le_mul_of_nonneg_left (this.trans h1) (show (0 : ℝ) ≤ 2 ^ 26 by positivity)]

/-- one box, from below -/
theorem leaf_lo {F : ℝ → PQ → ℝ} (hF : Bd F) {k i j : ℕ} (hk : k ≤ lev) (hi : i < 16 * 2 ^ k) (hj : j < 4 * 2 ^ k)
    (hW : (t.node k (4 * 2 ^ k) i j).W ≠ 0) {v d : ℕ} {neg : Bool} (hd : d ≤ v)
    (h : AffLo ((t.node k (4 * 2 ^ k) i j).box ∩ {y | Pt y}) (t.node k (4 * 2 ^ k) i j).cen (t.node k (4 * 2 ^ k) i j).dc F v (sgn neg d)) (S : Acc) {ε : ℝ} (hε : ε ∈ I1) :
    (S.sub ((t.node k (4 * 2 ^ k) i j).W - 1) v neg d).val ε ≤ S.val ε + 2 ^ 26 * (∫ y in bx s k i j, u y * F ε y) := by
  obtain ⟨hm, -, hb, -, hge, m1, m2⟩ := (hT.ok k hk i hi j hj).2 hW
  set n := t.node k (4 * 2 ^ k) i j
  have sub := bx_sub_HB (s := s) (k := k) (by omega) hi hj
  have mB : MeasurableSet (bx s k i j) := measurableSet_LW _ _ _ _
  have ib := iu.mono_set sub
  have j1 := int_bdd mB ib (measurable_fst.sub_const n.cen.1) (C := 1 + |n.cen.1|) fun y hy => (abs_sub _ _).trans (add_le_add_left (HB_bd (sub hy)).1 _)
  have j2 := int_bdd mB ib (measurable_snd.sub_const n.cen.2) (C := 1 + |n.cen.2|) fun y hy => (abs_sub _ _).trans (add_le_add_left (HB_bd (sub hy)).2 _)
  have := affLo_int (φ := id) mB (S := n.box ∩ {y | Pt y}) (fun y hy => (⟨hb hy, HB_Pt (sub hy)⟩ : y ∈ n.box ∩ {y | Pt y})) (fun y _ => hu y) ib j1 j2 hm m1 m2 h hε (hF.int mB ib ε)
  have hd' : (d : ℝ) ≤ v := by exact_mod_cast hd
  have hv : 0 ≤ v + sgn neg d * ε := by
    have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    cases neg <;> simp only [sgn, if_true, if_false, Bool.false_eq_true] <;> nlinarith [hε.1, hε.2]
  have h1 := mul_le_mul_of_nonneg_right hge hv
  have h2 := S.val_sub (n.W - 1) v neg d hd hε
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hW), Nat.cast_one] at h2
  simp only [id] at this
  have h3 : (2 : ℝ) ^ 26 * ((n.W - 1) / 2 ^ 50 * (v + sgn neg d * ε)) = (n.W - 1) * (v + sgn neg d * ε) / 2 ^ 24 := by ring
  linarith [mul_le_mul_of_nonneg_left (h1.trans this) (show (0 : ℝ) ≤ 2 ^ 26 by positivity)]

theorem split_bx {F : ℝ → PQ → ℝ} (hF : Bd F) {k i j : ℕ} (hk : k + 1 ≤ lev) (hi : i < 16 * 2 ^ k) (hj : j < 4 * 2 ^ k) (ε : ℝ) :
    ∫ y in bx s k i j, u y * F ε y = (∫ y in bx s (k + 1) (2 * i) (2 * j), u y * F ε y) + (∫ y in bx s (k + 1) (2 * i) (2 * j + 1), u y * F ε y) +
      (∫ y in bx s (k + 1) (2 * i + 1) (2 * j), u y * F ε y) + ∫ y in bx s (k + 1) (2 * i + 1) (2 * j + 1), u y * F ε y :=
  bx_split (by omega) i j ((hF.int mHB iu ε).mono_set (bx_sub_HB (by omega) hi hj))

theorem box_z {F : ℝ → PQ → ℝ} (hF : Bd F) {k i j : ℕ} (hk : k ≤ lev) (hi : i < 16 * 2 ^ k) (hj : j < 4 * 2 ^ k) (hW : (t.node k (4 * 2 ^ k) i j).W = 0) (ε : ℝ) :
    ∫ y in bx s k i j, u y * F ε y = 0 :=
  hF.int_z hu (measurableSet_LW _ _ _ _) (iu.mono_set (bx_sub_HB (by omega) hi hj)) ((hT.ok k hk i hi j hj).1 hW) ε
theorem box_e {F : ℝ → PQ → ℝ} {k i j : ℕ} (hk : k ≤ lev) (hi : i < 16 * 2 ^ k) (hj : j < 4 * 2 ^ k) (hW : (t.node k (4 * 2 ^ k) i j).W ≠ 0) {ε : ℝ}
    (h : ∀ y ∈ (t.node k (4 * 2 ^ k) i j).box, y ∈ HB → F ε y = 0) : ∫ y in bx s k i j, u y * F ε y = 0 :=
  int_zero_on (measurableSet_LW _ _ _ _) fun y hy => h y (((hT.ok k hk i hi j hj).2 hW).2.2.1 hy) (bx_sub_HB (by omega) hi hj hy)

end N

/-- what the recursion for `N` needs of the box model -/
structure HypN (P : Par) (L1 L2 nl : ℕ) (F : ℝ → PQ → ℝ) : Prop where
  bd : Bd F
  empt : ∀ n, NodeOK n → empt P.C (isq (dist2 n L1 L2 nl)) n.rho n.mh = true → ∀ ε ∈ I1, ∀ y ∈ n.box, Pt y → F ε y = 0
  gone : ∀ n, NodeOK n → ¬ (One.empt P.C (isq (dist2 n L1 L2 nl)) n.rho n.mh = true) →
    let M := model P.C n L1 L2 (dist2 n L1 L2 nl) (isq (dist2 n L1 L2 nl)); 1073741824 + M.V + M.Q ≤ M.X → ∀ ε ∈ I1, ∀ y ∈ n.box, Pt y → F ε y = 0
  up : ∀ n, NodeOK n → ¬ (One.empt P.C (isq (dist2 n L1 L2 nl)) n.rho n.mh = true) →
    let M := model P.C n L1 L2 (dist2 n L1 L2 nl) (isq (dist2 n L1 L2 nl)); let v := upLine P.T M n.dc
    AffUp (n.box ∩ {y | Pt y}) n.cen n.dc F v.1 (sgn M.neg v.2)

theorem recN_ok {P : Par} {s : ℕ} {u : PQ → ℝ} (hT : TreeOK P.t s P.lev u) (hs : s + P.lev ≤ Dm) (hu : ∀ y, 0 ≤ u y) (iu : IntegrableOn u HB)
    {L1 L2 nl : ℕ} {F : ℝ → PQ → ℝ} (H : HypN P L1 L2 nl F) {ε : ℝ} (hε : ε ∈ I1) :
    ∀ (fuel k i j : ℕ) (S : Acc), fuel + k = P.lev + 1 → 0 < fuel → i < 16 * 2 ^ k → j < 4 * 2 ^ k →
      S.val ε + 2 ^ 26 * (∫ y in bx s k i j, u y * F ε y) ≤ (recN P L1 L2 nl fuel k (4 * 2 ^ k) i j S).val ε := by
  intro fuel
  induction fuel with
  | zero => intro k i j S _ h; exact absurd h (lt_irrefl _)
  | succ fuel ih =>
    intro k i j S hk _ hi hj
    have hk' : k ≤ P.lev := by omega
    rw [recN]; dsimp only
    split_ifs with hW h1 h2 h3 h4
    · rw [box_z hT hs hu iu H.bd hk' hi hj hW]; simp
    · rw [box_e hT hs hu iu hk' hi hj hW (fun y hy h => H.empt _ ((hT.ok k hk' i hi j hj).2 hW).2.1 h1 ε hε y hy (HB_Pt h))]; simp [Acc.val]
    · rw [box_e hT hs hu iu hk' hi hj hW (fun y hy h => H.gone _ ((hT.ok k hk' i hi j hj).2 hW).2.1 h1 h2 ε hε y hy (HB_Pt h))]; simp [Acc.val]
    · exact leaf_up hT hs hu iu H.bd hk' hi hj hW (H.up _ ((hT.ok k hk' i hi j hj).2 hW).2.1 h1) S hε
    · exact leaf_up hT hs hu iu H.bd hk' hi hj hW (H.up _ ((hT.ok k hk' i hi j hj).2 hW).2.1 h1) S hε
    · have e : 2 * (4 * 2 ^ k) = 4 * 2 ^ (k + 1) := by ring
      have p : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [e, split_bx hT hs hu iu H.bd (by omega) hi hj]
      have a := fun i' j' S (h : i' < 16 * 2 ^ (k + 1)) (h' : j' < 4 * 2 ^ (k + 1)) => ih (k + 1) i' j' S (by omega) (by omega) h h'
      have a1 := a (2 * i) (2 * j) S (by omega) (by omega)
      have a2 := a (2 * i) (2 * j + 1) (recN P L1 L2 nl fuel (k + 1) (4 * 2 ^ (k + 1)) (2 * i) (2 * j) S) (by omega) (by omega)
      have a3 := a (2 * i + 1) (2 * j) (recN P L1 L2 nl fuel (k + 1) (4 * 2 ^ (k + 1)) (2 * i) (2 * j + 1) (recN P L1 L2 nl fuel (k + 1) (4 * 2 ^ (k + 1)) (2 * i) (2 * j) S)) (by omega) (by omega)
      have a4 := a (2 * i + 1) (2 * j + 1) (recN P L1 L2 nl fuel (k + 1) (4 * 2 ^ (k + 1)) (2 * i + 1) (2 * j) (recN P L1 L2 nl fuel (k + 1) (4 * 2 ^ (k + 1)) (2 * i) (2 * j + 1) (recN P L1 L2 nl fuel (k + 1) (4 * 2 ^ (k + 1)) (2 * i) (2 * j) S))) (by omega) (by omega)
      linarith

/-- what the recursion of the first cell needs -/
structure HypZ (P : Par) (L1 L2 nl : ℕ) (F : ℝ → PQ → ℝ) : Prop where
  bd : Bd F
  half : ∀ ε ∈ I1, ∀ y, Pt y → F ε y ≤ ha / 2
  empt : ∀ n, NodeOK n → (One.empt P.C (isq (dist2 n L1 L2 nl)) n.rho n.mh || (nl ≠ 0 && (77500000 + (P.C.rc + P.C.a)) * (P.C.rc + P.C.a) + 67108864 * (n.lam + n.el) ≤ 2 * p50)) = true →
    ∀ ε ∈ I1, ∀ y ∈ n.box, y ∈ HB → F ε y = 0

theorem recZ_ok {P : Par} {s : ℕ} {u : PQ → ℝ} (hT : TreeOK P.t s P.lev u) (hs : s + P.lev ≤ Dm) (hu : ∀ y, 0 ≤ u y) (iu : IntegrableOn u HB)
    {L1 L2 nl : ℕ} {F : ℝ → PQ → ℝ} (H : HypZ P L1 L2 nl F) {ε : ℝ} (hε : ε ∈ I1) :
    ∀ (fuel k i j : ℕ) (S : Acc), fuel + k = P.lev + 1 → 0 < fuel → i < 16 * 2 ^ k → j < 4 * 2 ^ k →
      S.val ε + 2 ^ 26 * (∫ y in bx s k i j, u y * F ε y) ≤ (recZ P L1 L2 nl fuel k (4 * 2 ^ k) i j S).val ε := by
  intro fuel
  induction fuel with
  | zero => intro k i j S _ h; exact absurd h (lt_irrefl _)
  | succ fuel ih =>
    intro k i j S hk _ hi hj
    have hk' : k ≤ P.lev := by omega
    rw [recZ]; dsimp only
    split_ifs with hW h1 h2
    · rw [box_z hT hs hu iu H.bd hk' hi hj hW]; simp
    · rw [box_e hT hs hu iu hk' hi hj hW (H.empt _ ((hT.ok k hk' i hi j hj).2 hW).2.1 h1 ε hε)]; simp [Acc.val]
    · refine leaf_up hT hs hu iu H.bd hk' hi hj hW ⟨ha / 2, 0, 0, 0, fun ε hε y hy => ?_, fun _ _ _ _ => ?_⟩ S hε
      · linarith [H.half ε hε y hy.2]
      · simp [sgn, ha, cHalf]; norm_num
    · have e : 2 * (4 * 2 ^ k) = 4 * 2 ^ (k + 1) := by ring
      have p : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hf : 0 < fuel := by by_contra h; exact h2 (by simp; left; omega)
      rw [e, split_bx hT hs hu iu H.bd (by omega) hi hj]
      have a := fun i' j' S (h : i' < 16 * 2 ^ (k + 1)) (h' : j' < 4 * 2 ^ (k + 1)) => ih (k + 1) i' j' S (by omega) (by omega) h h'
      have a1 := a (2 * i) (2 * j) S (by omega) (by omega)
      have a2 := a (2 * i) (2 * j + 1) (recZ P L1 L2 nl fuel (k + 1) (4 * 2 ^ (k + 1)) (2 * i) (2 * j) S) (by omega) (by omega)
      have a3 := a (2 * i + 1) (2 * j) (recZ P L1 L2 nl fuel (k + 1) (4 * 2 ^ (k + 1)) (2 * i) (2 * j + 1) (recZ P L1 L2 nl fuel (k + 1) (4 * 2 ^ (k + 1)) (2 * i) (2 * j) S)) (by omega) (by omega)
      have a4 := a (2 * i + 1) (2 * j + 1) (recZ P L1 L2 nl fuel (k + 1) (4 * 2 ^ (k + 1)) (2 * i + 1) (2 * j) (recZ P L1 L2 nl fuel (k + 1) (4 * 2 ^ (k + 1)) (2 * i) (2 * j + 1) (recZ P L1 L2 nl fuel (k + 1) (4 * 2 ^ (k + 1)) (2 * i) (2 * j) S))) (by omega) (by omega)
      linarith

/-- what the recursion for the overlaps needs -/
structure HypL (P : Par) (L1 L2 nl L1' L2' nl' d1p d1m d2 : ℕ) (F : ℝ → PQ → ℝ) : Prop where
  bd : Bd F
  lo : ∀ n, NodeOK n → ¬ (One.empt P.C (isq (dist2 n L1 L2 nl)) n.rho n.mh = true) → ¬ (One.empt P.C (isq (dist2 n L1' L2' nl')) n.rho n.mh = true) →
    let N := dist2 n L1 L2 nl; let N' := dist2 n L1' L2' nl'
    let L := lens P.T n L1 L2 d1p d1m d2 N N' (isq N) (isq N') (model P.C n L1 L2 N (isq N)) (model P.C n L1' L2' N' (isq N'))
    AffLo (n.box ∩ {y | Pt y}) n.cen n.dc F L.v (sgn L.neg L.d) ∧ L.d ≤ L.v

theorem recL_ok {P : Par} {s : ℕ} {u : PQ → ℝ} (hT : TreeOK P.t s P.lev u) (hs : s + P.lev ≤ Dm) (hu : ∀ y, 0 ≤ u y) (iu : IntegrableOn u HB)
    {L1 L2 nl L1' L2' nl' d1p d1m d2 : ℕ} {F : ℝ → PQ → ℝ} (H : HypL P L1 L2 nl L1' L2' nl' d1p d1m d2 F) {ε : ℝ} (hε : ε ∈ I1) :
    ∀ (fuel k i j : ℕ) (S : Acc), fuel + k = P.lev + 1 → 0 < fuel → i < 16 * 2 ^ k → j < 4 * 2 ^ k →
      (recL P L1 L2 nl L1' L2' nl' d1p d1m d2 fuel k (4 * 2 ^ k) i j S).val ε ≤ S.val ε + 2 ^ 26 * (∫ y in bx s k i j, u y * F ε y) := by
  intro fuel
  induction fuel with
  | zero => intro k i j S _ h; exact absurd h (lt_irrefl _)
  | succ fuel ih =>
    intro k i j S hk _ hi hj
    have hk' : k ≤ P.lev := by omega
    have nn : 0 ≤ (2 : ℝ) ^ 26 * (∫ y in bx s k i j, u y * F ε y) := mul_nonneg (by positivity) (H.bd.int_nn hu _ ε)
    rw [recL]; dsimp only
    split_ifs with hW h1 h2 h3 h4 h5 h6
    · linarith
    · exact le_add_of_nonneg_right nn
    · exact le_add_of_nonneg_right nn
    · exact le_add_of_nonneg_right nn
    · exact le_add_of_nonneg_right nn
    · exact le_add_of_nonneg_right nn
    · have := H.lo _ ((hT.ok k hk' i hi j hj).2 hW).2.1 h1 h2
      exact leaf_lo hT hs hu iu H.bd hk' hi hj hW this.2 this.1 S hε
    · have e : 2 * (4 * 2 ^ k) = 4 * 2 ^ (k + 1) := by ring
      have p : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hf : 0 < fuel := by by_contra h; exact h6 (by simp; left; omega)
      rw [e, split_bx hT hs hu iu H.bd (by omega) hi hj]
      have a := fun i' j' S (h : i' < 16 * 2 ^ (k + 1)) (h' : j' < 4 * 2 ^ (k + 1)) => ih (k + 1) i' j' S (by omega) (by omega) h h'
      refine (a (2 * i + 1) (2 * j + 1) _ (by omega) (by omega)).trans ?_
      have a3 := a (2 * i + 1) (2 * j) (recL P L1 L2 nl L1' L2' nl' d1p d1m d2 fuel (k + 1) (4 * 2 ^ (k + 1)) (2 * i) (2 * j + 1) (recL P L1 L2 nl L1' L2' nl' d1p d1m d2 fuel (k + 1) (4 * 2 ^ (k + 1)) (2 * i) (2 * j) S)) (by omega) (by omega)
      have a2 := a (2 * i) (2 * j + 1) (recL P L1 L2 nl L1' L2' nl' d1p d1m d2 fuel (k + 1) (4 * 2 ^ (k + 1)) (2 * i) (2 * j) S) (by omega) (by omega)
      have a1 := a (2 * i) (2 * j) S (by omega) (by omega)
      linarith

/-! ### `M` -/
/-- what the recursion for `M` needs; `F ε (w, 0)` -/
structure HypM (P : ParM) (L1 L2 nl : ℕ) (F : ℝ → PQ → ℝ) : Prop where
  bd : Bd fun ε y => F ε (y.2 / y.1, 0)
  lo : ∀ n, MNodeOK n → ¬ (One.empt P.C (isq (distM n L1 L2 nl)) n.rho 33554432 = true) →
    let N := distM n L1 L2 nl; let M := modelM P.C n L1 L2 N (isq N); let v := loLine P.T M n.dc
    AffLo n.box n.cen n.dc F v.1 (sgn M.neg v.2) ∧ v.2 ≤ v.1

theorem recM_ok {P : ParM} {lev : ℕ} {u : PQ → ℝ} (hT : TreeMOK P.t lev u) (hu : ∀ y, 0 ≤ u y) (iu : IntegrableOn u HB)
    {L1 L2 nl : ℕ} {F : ℝ → PQ → ℝ} (H : HypM P L1 L2 nl F) {ε : ℝ} (hε : ε ∈ I1) :
    ∀ (fuel k i : ℕ) (S : Acc), fuel + k = lev + 1 → 0 < fuel → i < 16 * 2 ^ k →
      (recM P L1 L2 nl fuel k i S).val ε ≤ S.val ε + 2 ^ 26 * (∫ y in bxM k i, u y * F ε (y.2 / y.1, 0)) := by
  intro fuel
  induction fuel with
  | zero => intro k i S _ h; exact absurd h (lt_irrefl _)
  | succ fuel ih =>
    intro k i S hk _ hi
    have hk' : k ≤ lev := by omega
    have nn : 0 ≤ (2 : ℝ) ^ 26 * (∫ y in bxM k i, u y * F ε (y.2 / y.1, 0)) := mul_nonneg (by positivity) (H.bd.int_nn hu _ ε)
    have leaf : ((P.t[k]!)[i]!).W ≠ 0 → ¬ (One.empt P.C (isq (distM ((P.t[k]!)[i]!) L1 L2 nl)) ((P.t[k]!)[i]!).rho 33554432 = true) →
        (let n := (P.t[k]!)[i]!; let N := distM n L1 L2 nl; let M := modelM P.C n L1 L2 N (isq N); let v := loLine P.T M n.dc
        (S.sub n.W v.1 M.neg v.2).val ε) ≤ S.val ε + 2 ^ 26 * (∫ y in bxM k i, u y * F ε (y.2 / y.1, 0)) := fun hW h1 => by
      obtain ⟨hn, hb, hge, m1⟩ := hT.ok k hk' i hi hW
      obtain ⟨ha, hd⟩ := H.lo _ hn h1
      set n := (P.t[k]!)[i]!
      dsimp only at ha hd ⊢
      set v := loLine P.T (modelM P.C n L1 L2 (distM n L1 L2 nl) (isq (distM n L1 L2 nl))) n.dc
      set neg := (modelM P.C n L1 L2 (distM n L1 L2 nl) (isq (distM n L1 L2 nl))).neg
      have sub := bxM_sub_HB hi
      have mB : MeasurableSet (bxM k i) := measurableSet_LW _ _ _ _
      have ib := iu.mono_set sub
      have hm : 0 < ∫ y in bxM k i, u y := lt_of_lt_of_le (by have : (0 : ℝ) < n.W := by exact_mod_cast Nat.pos_of_ne_zero hW
                                                              positivity) hge
      have j1 := int_bdd mB ib ((measurable_snd.div measurable_fst).sub_const n.cen.1) (C := n.el / 2 ^ 25) fun y hy => (hb y hy).2.1
      have := affLo_int (φ := fun y => (y.2 / y.1, 0)) mB hb (fun y _ => hu y) ib j1 (by simp [MNode.cen]) hm m1
        (by simp only [MNode.cen, sub_zero, mul_zero, integral_zero, abs_zero]; positivity) ha hε (H.bd.int mB ib ε)
      have hd' : (v.2 : ℝ) ≤ v.1 := by exact_mod_cast hd
      have hv : 0 ≤ v.1 + sgn neg v.2 * ε := by
        have d0 : (0 : ℝ) ≤ v.2 := Nat.cast_nonneg _
        cases neg <;> simp only [sgn, if_true, if_false, Bool.false_eq_true] <;> nlinarith [hε.1, hε.2]
      have h2 := S.val_sub n.W v.1 neg v.2 hd hε
      have h3 : (2 : ℝ) ^ 26 * (n.W / 2 ^ 50 * (v.1 + sgn neg v.2 * ε)) = n.W * (v.1 + sgn neg v.2 * ε) / 2 ^ 24 := by ring
      linarith [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hge hv).trans this) (show (0 : ℝ) ≤ 2 ^ 26 by positivity)]
    have step : fuel ≠ 0 → (recM P L1 L2 nl fuel (k + 1) (2 * i + 1) (recM P L1 L2 nl fuel (k + 1) (2 * i) S)).val ε ≤
        S.val ε + 2 ^ 26 * (∫ y in bxM k i, u y * F ε (y.2 / y.1, 0)) := fun h3 => by
      have p : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [bxM_split k i ((H.bd.int mHB iu ε).mono_set (bxM_sub_HB hi))]
      have a1 := ih (k + 1) (2 * i) S (by omega) (by omega) (by omega)
      have a2 := ih (k + 1) (2 * i + 1) (recM P L1 L2 nl fuel (k + 1) (2 * i) S) (by omega) (by omega) (by omega)
      linarith
    rw [recM]; dsimp only
    split_ifs with hW h1 h2 h3 <;> first
      | linarith
      | exact le_add_of_nonneg_right nn
      | exact leaf hW h1
      | exact step h3
end
end SigmaFifteen.One
