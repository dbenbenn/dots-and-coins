import Solutions.Sigma15.Main
/-! # Far partners counted in the first bands only

`averaged` of `Sigma15` for a rule in which a partner at distance more than `R0` counts only in the bands `l < L0`.
In the bands `l ≥ L0` the quadratic has to be valid for every subset of the partners (`Quad.Low`). -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen
open MeasureTheory SigmaFourteen Finset

/-- `q(M, N) ≤ [N ≥ 1]` also for `M = 0`: valid for the counts of every subset of the partners -/
def Quad.Low (n : ℕ) (q : Quad) : Prop := ∀ M ∈ range n, ∀ N ∈ range (M + 1), q.eval M N ≤ if N = 0 then 0 else 1
instance (n : ℕ) (q : Quad) : Decidable (q.Low n) := by unfold Quad.Low; infer_instance

theorem Quad.Low.valid {n : ℕ} {q : Quad} (h : q.Low n) (hn : 0 < n) : q.Valid n := fun M hM => h M (by rw [mem_Icc] at hM; rw [mem_range]; omega)

theorem pointwise_sub {n : ℕ} {q : Fin n → PQ}
    (hcov : ∀ y : PQ, ∃ k, ∀ i j : ℤ, 1 ≤ nsq (y - q k - latPt i j)) (k : Fin n) (c : Quad) (hc : c.Valid n)
    {J : Finset (Fin n)} (hJ : J ⊆ univ.erase k) (hL : J = univ.erase k ∨ c.Low n) {y : PQ} (hy : 1 ≤ nsq y) :
    (c.c0 : ℝ) + ∑ j ∈ J, (((c.cM + c.cMM : ℝ)) * fM (q j - q k) y +
        ((c.cN + c.cMN + c.cNN : ℝ)) * fN (q j - q k) y) +
      (∑ j ∈ J, ∑ l ∈ J.erase j, ∑ a, ∑ b,
        c.K a b * (fDN a (q j - q k) y * fDN b (q l - q k) y)) / 2 ≤
    Set.indicator {y | ∃ j, j ≠ k ∧ y ∈ W (q j - q k)} (fun _ => (1 : ℝ)) y := by
  classical
  rcases hL with rfl | hL
  · exact pointwise hcov k c hc hy
  rw [expand c J (fun j => q j - q k) hy]
  set M := (J.filter fun j => y ∈ WM (q j - q k)).card with hM
  set N := (J.filter fun j => y ∈ W (q j - q k)).card with hN
  have eM : ∑ j ∈ J, fM (q j - q k) y = (M : ℝ) := by simp only [fM, sum_boole, hM]
  have eN : ∑ j ∈ J, fN (q j - q k) y = (N : ℝ) := by simp only [fN, sum_boole, hN]
  have hNM : N ≤ M := card_le_card fun j hj => by
    rw [mem_filter] at hj ⊢; exact ⟨hj.1, W_subset_WM hy hj.2⟩
  have hMn : M < n := by
    have h1 : M ≤ (univ.erase k).card := (card_filter_le _ _).trans (card_le_card hJ)
    rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin] at h1
    have := k.pos; omega
  have h := hL M (mem_range.2 hMn) N (mem_range.2 (by omega))
  have h' : ((c.eval M N : ℚ) : ℝ) ≤ ((if N = 0 then 0 else 1 : ℚ) : ℝ) := by exact_mod_cast h
  rw [eM, eN]
  have e : ((c.eval M N : ℚ) : ℝ) = c.c0 + c.cM * (M : ℝ) + c.cN * (N : ℝ) + c.cMM * (M : ℝ) ^ 2 +
      c.cMN * ((M : ℝ) * N) + c.cNN * (N : ℝ) ^ 2 := by simp only [Quad.eval]; push_cast; ring
  rw [← e]
  refine h'.trans ?_
  by_cases h0 : N = 0
  · simp only [h0, if_true, Rat.cast_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · obtain ⟨j, hj⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
    rw [mem_filter] at hj
    rw [Set.indicator_of_mem (show y ∈ {y | ∃ j, j ≠ k ∧ y ∈ W (q j - q k)} from ⟨j, ne_of_mem_erase (hJ hj.1), hj.2⟩)]
    simp [h0]

/-- the same with weights `0` and `1` -/
theorem pointwise_w {n : ℕ} {q : Fin n → PQ}
    (hcov : ∀ y : PQ, ∃ k, ∀ i j : ℤ, 1 ≤ nsq (y - q k - latPt i j)) (k : Fin n) (c : Quad) (hc : c.Valid n)
    {w : Fin n → ℝ} (hw : ∀ j, w j = 0 ∨ w j = 1) (hL : (∀ j, j ≠ k → w j = 1) ∨ c.Low n) {y : PQ} (hy : 1 ≤ nsq y) :
    (c.c0 : ℝ) + ∑ j ∈ univ.erase k, (w j * (c.cM + c.cMM : ℝ) * fM (q j - q k) y +
        w j * (c.cN + c.cMN + c.cNN : ℝ) * fN (q j - q k) y) +
      (∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j, ∑ a, ∑ b,
        w j * w l * c.K a b * (fDN a (q j - q k) y * fDN b (q l - q k) y)) / 2 ≤
    Set.indicator {y | ∃ j, j ≠ k ∧ y ∈ W (q j - q k)} (fun _ => (1 : ℝ)) y := by
  classical
  have h := pointwise_sub hcov k c hc (J := (univ.erase k).filter fun j => w j = 1) (filter_subset _ _)
    (hL.imp (fun h => filter_true_of_mem fun j hj => h j (ne_of_mem_erase hj)) id) hy
  refine (le_of_eq ?_).trans h
  congr 1
  · congr 1
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rcases hw j with e | e <;> simp [e]
  · congr 1
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rcases hw j with e | e
    · simp [e]
    · rw [if_pos e, ← filter_erase, sum_filter]
      refine sum_congr rfl fun l _ => ?_
      rcases hw l with e' | e' <;> simp [e, e']

/-- The bound for one point `k` in one position. -/
theorem one_position_w {n : ℕ} {p : Fin n → PQ}
    (hcov : ∀ y : PQ, ∃ k, ∀ i j : ℤ, 1 ≤ nsq (y - p k - latPt i j)) (k : Fin n)
    (L : ℕ) (b : ℕ → ℝ) (q : ℕ → Quad) (hb0 : 1 ≤ b 0) (hb : Monotone b) (hq : ∀ l < L, (q l).Valid n)
    {w : ℕ → Fin n → ℝ} (hw : ∀ l j, w l j = 0 ∨ w l j = 1) (hL : ∀ l < L, (∀ j, j ≠ k → w l j = 1) ∨ (q l).Low n) :
    Cterm L b q + ∑ j ∈ univ.erase k, ∑ l ∈ range L,
        (w l j * ((q l).cM + (q l).cMM : ℝ) * (∫ y in Band b l, fM (p j - p k) y) +
          w l j * ((q l).cN + (q l).cMN + (q l).cNN : ℝ) * ∫ y in Band b l, fN (p j - p k) y) +
      (∑ j ∈ univ.erase k, ∑ m ∈ (univ.erase k).erase j, ∑ l ∈ range L, ∑ i, ∑ i',
        w l j * w l m * (q l).K i i' * Pr (fDN i) (fDN i') (Band b l) (p j - p k) (p m - p k)) / 2 ≤
    2 - volume.real {y | y ∈ Hex ∧ ∀ j, j ≠ k → y ∉ W (p j - p k)} := by
  set U : Set PQ := {y | ∃ j, j ≠ k ∧ y ∈ W (p j - p k)} with hU
  have hUm : MeasurableSet U := by
    have : U = ⋃ j, ⋃ (_ : j ≠ k), W (p j - p k) := by ext y; simp [hU]
    rw [this]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => PartA2.measurableSet_W _
  have hmiss : {y | y ∈ Hex ∧ ∀ j, j ≠ k → y ∉ W (p j - p k)} = Hex \ (Hex ∩ U) := by
    ext y; simp [hU]
  rw [hmiss, measureReal_sdiff Set.inter_subset_left (PartA2.measurableSet_Hex.inter hUm)
    PartA2.volume_Hex_ne_top, PartA2.volume_real_Hex, sub_sub_cancel]
  have hge : ∀ l, ∀ y ∈ Band b l, 1 ≤ nsq y := fun l y hy => hb0.trans ((hb (Nat.zero_le l)).trans hy.2.1)
  have hband : ∀ l ∈ range L,
      ((q l).c0 : ℝ) * volume.real (Band b l) + ∑ j ∈ univ.erase k,
        (w l j * ((q l).cM + (q l).cMM : ℝ) * (∫ y in Band b l, fM (p j - p k) y) +
          w l j * ((q l).cN + (q l).cMN + (q l).cNN : ℝ) * ∫ y in Band b l, fN (p j - p k) y) +
      (∑ j ∈ univ.erase k, ∑ m ∈ (univ.erase k).erase j, ∑ i, ∑ i',
        w l j * w l m * (q l).K i i' * Pr (fDN i) (fDN i') (Band b l) (p j - p k) (p m - p k)) / 2 ≤
      volume.real (Band b l ∩ U) := by
    intro l hl
    have hR := Band_subset b l
    have H := ((HasI.const hR ((q l).c0 : ℝ)).add (HasI.sum (univ.erase k) fun j _ =>
        (HasI.mul (w l j * ((q l).cM + (q l).cMM : ℝ)) ⟨good_fM.integrableOn hR (p j - p k), rfl⟩).add
          (HasI.mul (w l j * ((q l).cN + (q l).cMN + (q l).cNN : ℝ)) ⟨good_fN.integrableOn hR (p j - p k), rfl⟩))).add
      (HasI.div 2 (HasI.sum (univ.erase k) fun j _ => HasI.sum ((univ.erase k).erase j) fun m _ =>
        HasI.sum univ fun i _ => HasI.sum univ fun i' _ => HasI.mul (w l j * w l m * (q l).K i i')
          ⟨(good_fDN i).integrableOn_mul (good_fDN i') hR (p j - p k) (p m - p k), rfl⟩))
    unfold Pr
    rw [← H.2]
    have hi : IntegrableOn (U.indicator fun _ => (1 : ℝ)) (Band b l) :=
      IntegrableOn.indicator (integrableOn_const (PartA2.ne_top_of_subset hR)) hUm
    refine (setIntegral_mono_on H.1 hi (measurableSet_Band b l) fun y hy =>
      pointwise_w hcov k (q l) (hq l (mem_range.1 hl)) (hw l) (hL l (mem_range.1 hl)) (hge l y hy)).trans ?_
    rw [setIntegral_indicator hUm, setIntegral_const, smul_eq_mul, mul_one]
  have hvol : volume.real Disk + ∑ l ∈ range L, volume.real (Band b l ∩ U) ≤ volume.real (Hex ∩ U) := by
    have hdis : Set.PairwiseDisjoint (↑(range L)) fun l => Band b l ∩ U := by
      have key : ∀ l m, l < m → Disjoint (Band b l ∩ U) (Band b m ∩ U) := fun l m hlm =>
        Set.disjoint_left.2 fun y h h' => absurd (h.1.2.2.trans_le (hb hlm)) (not_lt.2 h'.1.2.1)
      intro l _ m _ hlm
      rcases lt_or_gt_of_ne hlm with h | h
      · exact key l m h
      · exact (key m l h).symm
    have hsub : (⋃ l ∈ range L, Band b l ∩ U) ⊆ Hex ∩ U :=
      Set.iUnion₂_subset fun l _ y h => ⟨h.1.1, h.2⟩
    have hDU : Disk ⊆ Hex ∩ U := fun y hy => ⟨Disk_subset_Hex hy, PartA2.exists_mem_W hcov k hy⟩
    have hfin : volume (Hex ∩ U) ≠ ⊤ := PartA2.ne_top_of_subset Set.inter_subset_left
    have hm : ∀ l ∈ range L, MeasurableSet (Band b l ∩ U) := fun l _ => (measurableSet_Band b l).inter hUm
    rw [← measureReal_biUnion_finset hdis hm fun l _ =>
        PartA2.ne_top_of_subset (Set.inter_subset_left.trans (Band_subset b l)),
      ← measureReal_union _ (Finset.measurableSet_biUnion _ hm) (measure_ne_top_of_subset hDU hfin)
        (measure_ne_top_of_subset hsub hfin)]
    · exact measureReal_mono (Set.union_subset hDU hsub) hfin
    · refine Set.disjoint_left.2 fun y h h' => ?_
      obtain ⟨l, _, h2⟩ := Set.mem_iUnion₂.1 h'
      exact absurd (show nsq y < 1 from h) (not_lt.2 (hge l y h2.1))
  have hs := sum_le_sum hband
  rw [sum_add_distrib, sum_add_distrib, ← sum_div] at hs
  have e1 : ∑ j ∈ univ.erase k, ∑ m ∈ (univ.erase k).erase j, ∑ l ∈ range L, ∑ i, ∑ i',
        w l j * w l m * (q l).K i i' * Pr (fDN i) (fDN i') (Band b l) (p j - p k) (p m - p k) =
      ∑ l ∈ range L, ∑ j ∈ univ.erase k, ∑ m ∈ (univ.erase k).erase j, ∑ i, ∑ i',
        w l j * w l m * (q l).K i i' * Pr (fDN i) (fDN i') (Band b l) (p j - p k) (p m - p k) := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  rw [e1, sum_comm (s := univ.erase k) (t := range L), Cterm]
  linarith

/-- number of bands in which a partner at distance `r` counts -/
def Lof (R0 : ℝ) (L L0 : ℕ) (r : ℝ) : ℕ := open Classical in if r ≤ R0 then L else L0

open Classical in
/-- the weight of a partner at distance `r` in the band `l` -/
def wt (R0 : ℝ) (L0 : ℕ) (l : ℕ) (r : ℝ) : ℝ := if l < L0 ∨ r ≤ R0 then 1 else 0

theorem wt_or (R0 : ℝ) (L0 l : ℕ) (r : ℝ) : wt R0 L0 l r = 0 ∨ wt R0 L0 l r = 1 := by unfold wt; split_ifs <;> simp

theorem sum_wt {R0 : ℝ} {L L0 : ℕ} (h : L0 ≤ L) (r : ℝ) (f : ℕ → ℝ) :
    ∑ l ∈ range L, wt R0 L0 l r * f l = ∑ l ∈ range (Lof R0 L L0 r), f l := by
  by_cases hr : r ≤ R0
  · simp [wt, Lof, hr]
  · simp only [wt, Lof, hr, or_false, if_false, ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    congr 1; ext l; simp only [mem_filter, mem_range]; omega

theorem sum_wt2 {R0 : ℝ} {L L0 : ℕ} (h : L0 ≤ L) (r s : ℝ) (f : ℕ → ℝ) :
    ∑ l ∈ range L, wt R0 L0 l r * wt R0 L0 l s * f l = ∑ l ∈ range (Lof R0 L L0 (max r s)), f l := by
  rw [← sum_wt h]
  refine sum_congr rfl fun l _ => ?_
  congr 1
  unfold wt
  by_cases h0 : l < L0
  · simp [h0]
  · by_cases h1 : r ≤ R0 <;> by_cases h2 : s ≤ R0 <;> simp [h0, h1, h2]

/-- **The averaged inequality** in which a partner beyond `R0` counts in the bands `l < L0` only. -/
theorem averaged_far {n : ℕ} (hn : 2 ≤ n) (p : Fin n → PQ) (R0 : ℝ) (L L0 : ℕ) (hL0 : L0 ≤ L) (b : ℕ → ℝ) (q : ℕ → Quad)
    (hb0 : 1 ≤ b 0) (hb : Monotone b) (hq : ∀ l < L, (q l).Valid n) (hlow : ∀ l < L, L0 ≤ l → (q l).Low n)
    (φ : Fin n → Fin n → ℝ) (hφ : ∀ k j, p j - p k = circ √(nsq (p j - p k)) (φ k j))
    (hno : ¬ ∃ (α : ℝ) (u : PQ), ∀ k, ∃ i j : ℤ, nsq (rot α (p k) - u - latPt i j) < 1) :
    ∑ k, (Cterm L b q + ∑ j ∈ univ.erase k, Sterm (Lof R0 L L0 √(nsq (p j - p k))) b q √(nsq (p j - p k)) +
      (∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j,
        Vterm (Lof R0 L L0 (max √(nsq (p j - p k)) √(nsq (p l - p k)))) b q √(nsq (p j - p k)) √(nsq (p l - p k))
          (φ k l - φ k j)) / 2) ≤ 2 * (n - 1) := by
  set w : Fin n → ℕ → Fin n → ℝ := fun k l j => wt R0 L0 l √(nsq (p j - p k)) with hw
  have H := HasAvg.sum univ fun k (_ : k ∈ univ) =>
    ((HasAvg.const (Cterm L b q)).add (HasAvg.sum (univ.erase k) fun j _ => HasAvg.sum (range L) fun l _ =>
        (HasAvg.mul (w k l j * ((q l).cM + (q l).cMM : ℝ))
          (hasAvg_one good_fM (Band_subset b l) √(nsq (p j - p k)) (φ k j))).add
        (HasAvg.mul (w k l j * ((q l).cN + (q l).cMN + (q l).cNN : ℝ))
          (hasAvg_one good_fN (Band_subset b l) √(nsq (p j - p k)) (φ k j))))).add
      (HasAvg.div 2 (HasAvg.sum (univ.erase k) fun j _ => HasAvg.sum ((univ.erase k).erase j) fun m _ =>
        HasAvg.sum (range L) fun l _ => HasAvg.sum univ fun i _ => HasAvg.sum univ fun i' _ =>
          HasAvg.mul (w k l j * w k l m * (q l).K i i') (hasAvg_Pr (good_fDN i) (good_fDN i') (Band_subset b l)
            √(nsq (p j - p k)) √(nsq (p m - p k)) (φ k j) (φ k m))))
  refine le_of_eq_of_le ?_ (H.le fun α => ?_)
  · refine sum_congr rfl fun k _ => ?_
    congr 1
    · congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [Sterm, ← sum_wt hL0]
      refine sum_congr rfl fun l _ => ?_
      rw [mul_add, ← mul_assoc, ← mul_assoc]
    · congr 1
      refine sum_congr rfl fun j _ => sum_congr rfl fun m _ => ?_
      rw [Vterm, ← sum_wt2 hL0]
      refine sum_congr rfl fun l _ => ?_
      simp only [mul_sum, ← mul_assoc, hw]
  have hcov : ∀ y : PQ, ∃ k, ∀ i j : ℤ, 1 ≤ nsq (y - rot α (p k) - latPt i j) := by
    intro y
    by_contra hcon
    push Not at hcon
    refine hno ⟨α, y, fun k => ?_⟩
    obtain ⟨a, b, hab⟩ := hcon k
    refine ⟨-a, -b, ?_⟩
    rw [PartA2.latPt_neg, ← PartA2.nsq_neg,
      show -(rot α (p k) - y - -latPt a b) = y - rot α (p k) - latPt a b by abel]
    exact hab
  have hrot : ∀ k j, rot α (p j) - rot α (p k) = circ √(nsq (p j - p k)) (α + φ k j) := fun k j => by
    rw [← PartA2.rot_sub, ← rot_circ, ← hφ]
  have h1 := sum_le_sum fun k (_ : k ∈ univ) =>
    one_position_w (p := fun k => rot α (p k)) hcov k L b q hb0 hb hq (w := w k) (fun l j => wt_or _ _ _ _)
      (fun l hl => (lt_or_ge l L0).imp (fun h j _ => by simp [hw, wt, h]) (hlow l hl))
  have h2 := PartA1.two_le_sum_missed (by omega : 0 < n) (fun k => rot α (p k))
  simp only [hrot] at h1 h2
  refine h1.trans ?_
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

end SigmaFifteen
