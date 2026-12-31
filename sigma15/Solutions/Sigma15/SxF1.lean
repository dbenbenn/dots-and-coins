import Solutions.Sigma15.SxPRun
import Solutions.Sigma15.PrRunP
/-!
# The cap of the first partner, soundness
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open MeasureTheory SigmaFourteen Finset Tile Num
open SigmaFifteen.Pr (gi Fs sumLt sumLt_fin FineOK Fine zi pl pl_lt lp Str Src Setup Tabs tbR)

theorem cdiv_ge (a : ℤ) {b : ℤ} (hb : 0 < b) : (a : ℝ) / b ≤ Pr.cdiv a b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h : a ≤ Pr.cdiv a b * b := by
    have := Int.ediv_mul_le (-a) hb.ne'
    unfold Pr.cdiv; linarith
  rw [div_le_iff₀ hb']; exact_mod_cast h
theorem zi_nat {N j : ℕ} (h : j < N) (a : Array ℤ) : zi N a (j : ℤ) = gi a j := by
  have : pl N j = j := by unfold pl; rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
  unfold zi; rw [this]

/-- the sum of the digits of a string -/
theorem sum_dig {Ω : Type*} [MeasurableSpace Ω] {J : Set ℝ} {μ : Measure Ω} {N : ℕ} {f : ℝ → ℝ → Ω → ℝ} {F : Fs} (H : FineOK J μ N 4096 f F) {p : ℝ} (hp : p ∈ J) :
    4096 * ∑ j ∈ range N, dig μ N (f p) (j : ℕ) ≤ (1 - p) * (sumLt N fun j => gi F.m0 j + gi F.rs j : ℤ) + p * (sumLt N fun j => gi F.m1 j + gi F.rs j : ℤ) := by
  obtain ⟨E, ρ, h⟩ := H p hp
  have t : ∑ j ∈ range N, (E (j : ℕ) - E ((j : ℕ) - 1)) = 0 := by
    have := sum_range_sub (fun j : ℕ => E ((j : ℤ) - 1)) N
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at this
    rw [this]
    have := h.per (-1)
    rw [show (-1 : ℤ) + N = (N : ℤ) - 1 by ring] at this
    rw [this]; simp
  rw [mul_sum, sumLt_fin, sumLt_fin]
  push_cast
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  calc _ ≤ ∑ j ∈ range N, (((1 - p) * ((gi F.m0 j : ℝ) + gi F.rs j) + p * ((gi F.m1 j : ℝ) + gi F.rs j)) + (E (j : ℕ) - E ((j : ℕ) - 1))) := by
        refine sum_le_sum fun j hj => ?_
        have hj := mem_range.1 hj
        have e := h.eq j
        have r := (abs_le.1 (h.bρ j)).2
        rw [zi_nat hj] at r
        rw [zi_nat hj, zi_nat hj] at e
        unfold lp at e
        push_cast at e
        linarith
    _ = _ := by rw [sum_add_distrib, t, add_zero]

theorem dig_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ} {f : ℝ → Ω → ℝ} (hf : ∀ t y, 0 ≤ f t y) (x : ℝ) : 0 ≤ dig μ N f x :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => integral_nonneg fun _ => hf _ _

/-- the string for `(i, a)`, if there is one -/
theorem find_ok {α β : Type*} {P : α → β → Prop} {kf : List α} {F : Array β} (H : List.Forall₂ P kf F.toList) (c : α → Bool) {f : β} (h : F[kf.findIdx c]? = some f) : ∃ k, c k = true ∧ P k f := by
  rw [← Array.getElem?_toList] at h
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
  have h3 : kf.findIdx c < kf.length := by rw [H.length_eq]; exact h1
  refine ⟨kf[kf.findIdx c], List.findIdx_getElem, ?_⟩
  have h4 := (List.forall₂_iff_get.1 H).2 _ h3 h1
  simp only [List.get_eq_getElem] at h4
  rwa [h2] at h4

section
variable {g : GridD} {C : Cell} {N : ℕ} {kf : List Key} {F : Array Fs}
/-- the fine strings of a cell are right -/
def FineC (g : GridD) (C : Cell) (N : ℕ) (kf : List Key) (F : Array Fs) : Prop :=
  List.Forall₂ (fun k f => FineOK (pos C.r0 C.r1) (nu (g.R k.1)) N 4096 (fun p => fam (g.R k.1) k.2 (C.rr p)) f) kf F.toList

theorem sumS_ge (H : FineC g C N kf F) (hf : ∀ i ∈ g.I, ∀ a r t y, 0 ≤ fam (g.R i) a r t y) {p : ℝ} (hp : p ∈ pos C.r0 C.r1) {i : ℕ × ℕ} (hi : i ∈ g.I) (a : Fin 2) :
    0 ≤ (1 - p) * (sumS N F kf false i a : ℝ) + p * (sumS N F kf true i a : ℝ) := by
  unfold sumS
  split
  · next f h =>
    obtain ⟨k, hk, h'⟩ := find_ok H _ h
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    refine le_trans ?_ (sum_dig h' hp)
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => dig_nonneg _ (hf _ hi _ _) _)
  · have : (0 : ℝ) ≤ 4096 * N := by positivity
    push_cast; linarith
theorem sumS_ok (H : FineC g C N kf F) (hN : 0 < N) {p : ℝ} (hp : p ∈ pos C.r0 C.r1) {i : ℕ × ℕ} (a : Fin 2) [IsProbabilityMeasure (nu (g.R i))] (hI : Ind (fam (g.R i) a (C.rr p))) :
    4096 * N * (∫ t in (0 : ℝ)..1, ∫ y, fam (g.R i) a (C.rr p) t y ∂nu (g.R i)) ≤ (1 - p) * (sumS N F kf false i a : ℝ) + p * (sumS N F kf true i a : ℝ) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mean_eq (nu (g.R i)) hN hI, mul_assoc, mul_div_cancel₀ _ N0.ne']
  unfold sumS
  split
  · next f h =>
    obtain ⟨k, hk, h'⟩ := find_ok H _ h
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact sum_dig h' hp
  · have : ∑ j ∈ range N, dig (nu (g.R i)) N (fam (g.R i) a (C.rr p)) (j : ℕ) ≤ N := by
      refine (sum_le_sum fun j _ => (dig_mem (nu (g.R i)) hI _).2).trans ?_
      simp
    push_cast; linarith

/-- **The cap**: no products of strings -/
theorem cap_ok (hg : g.VolOK) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → Fin 2 → ℤ} {kd : ℕ} (hq : RuleIs g q Kn kd) {n K U ku : ℕ} (hn : 0 < n) (hK : 0 < K) (hU : 0 < U) (hku : 0 < ku)
    (H : FineC g C (K * n) kf F) {p : ℝ} (hp : p ∈ pos C.r0 C.r1) (s θ : ℝ) :
    -Vterm g.L g.bd q (C.rr p) s (2 * Real.pi * θ) ≤ unitK 1 ku kd * (((1 - p) * (capS (g.L * g.ns) g.A g.ns ku g.V1 Kn n K U F kf false : ℝ) + p * (capS (g.L * g.ns) g.A g.ns ku g.V1 Kn n K U F kf true : ℝ)) / (n * U ^ 2)) := by
  have HB := grid_bins' hg
  have hI : ∀ i ∈ g.I, ∀ a r, Ind (fam (g.R i) a r) := fun i hi a r => ind_fam (HB.meas i hi) (HB.lo i hi) a r
  have kd0 : (0 : ℝ) < kd := by exact_mod_cast hq.1
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have U0 : (0 : ℝ) < U := by exact_mod_cast hU
  have u0 : (0 : ℝ) < ku := by exact_mod_cast hku
  have s0 : (0 : ℝ) < √3 := by positivity
  -- the sum of a side
  let t : Bool → ℤ := fun e => ∑ i ∈ g.I, (g.V1 i : ℤ) * ∑ a : Fin 2, negK Kn (i.1 / g.ns) a * sumS (K * n) F kf e i a
  have ht : ∀ e, (t e * (U * U) : ℝ) / (ku * (4096 * K)) ≤ capS (g.L * g.ns) g.A g.ns ku g.V1 Kn n K U F kf e := fun e => by
    have := cdiv_ge (t e * (U * U)) (b := ku * (4096 * K)) (by positivity)
    push_cast at this
    refine this.trans (le_of_eq ?_)
    unfold capS
    simp only [sumLt_fin]
    congr 3
    simp only [t, GridD.I, sum_product]
    refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
    congr 1
    rw [sum_range_succ, sum_range_one, Fin.sum_univ_two]
    have z : ∀ x y : ℤ, x * y = if x = 0 then 0 else x * y := fun x y => by split_ifs with h <;> simp [h]
    exact congrArg₂ (· + ·) (z _ _) (z _ _)
  have h1 := pair_cap HB GridD.bd_pos q (C.rr p) s θ
  refine h1.trans ?_
  have key : ∑ i ∈ g.I with volume (g.R i) ≠ 0, 6 * volume.real (g.R i) * ∑ a, ∑ a', 2 * (max (-(q (i.1 / g.ns)).K a a') 0 * ∫ t in (0 : ℝ)..1, ∫ y, fam (g.R i) a (C.rr p) t y ∂nu (g.R i)) ≤
      6 / (2 ^ 40 * √3 * kd * (4096 * (K * n))) * ((1 - p) * t false + p * t true) := by
    have e : (1 - p) * (t false : ℝ) + p * t true = ∑ i ∈ g.I, (g.V1 i : ℝ) * ∑ a : Fin 2, (negK Kn (i.1 / g.ns) a : ℝ) * ((1 - p) * (sumS (K * n) F kf false i a : ℝ) + p * (sumS (K * n) F kf true i a : ℝ)) := by
      simp only [t]; push_cast
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Fin.sum_univ_two]; ring
    have nk : ∀ l a, (0 : ℝ) ≤ negK Kn l a := fun l a => by
      have : (0 : ℤ) ≤ negK Kn l a := mul_nonneg (by norm_num) (add_nonneg (le_max_right _ _) (le_max_right _ _))
      exact_mod_cast this
    rw [e, mul_sum]
    have po : ∀ i ∈ g.I, 0 ≤ ∑ a : Fin 2, (negK Kn (i.1 / g.ns) a : ℝ) * ((1 - p) * (sumS (K * n) F kf false i a : ℝ) + p * (sumS (K * n) F kf true i a : ℝ)) := fun i hi =>
      sum_nonneg fun a _ => mul_nonneg (nk _ _) (sumS_ge H (fun i hi a r => (hI i hi a r).nonneg) hp hi a)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => volume (g.R i) ≠ 0) g.I) fun i hi _ => mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (po i hi)))
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hi, hv⟩ := mem_filter.1 hi
    have : IsProbabilityMeasure (nu (g.R i)) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hv (HB.fin hi)
    have m : ∀ a, ∑ a', 2 * (max (-(q (i.1 / g.ns)).K a a') 0 * ∫ t in (0 : ℝ)..1, ∫ y, fam (g.R i) a (C.rr p) t y ∂nu (g.R i)) ≤
        1 / (kd * (4096 * (K * n))) * ((negK Kn (i.1 / g.ns) a : ℝ) * ((1 - p) * (sumS (K * n) F kf false i a : ℝ) + p * (sumS (K * n) F kf true i a : ℝ))) := fun a => by
      have h := sumS_ok H (Nat.mul_pos hK hn) hp a (hI i hi a _)
      have en : (negK Kn (i.1 / g.ns) a : ℝ) = kd * ∑ a', 2 * max (-(q (i.1 / g.ns)).K a a') 0 := by
        have h3 : ∀ a', kd * max (-(q (i.1 / g.ns)).K a a') 0 = max (-(Kn (i.1 / g.ns) a a' : ℝ)) 0 := fun a' => by
          rw [hq.2 _ (HB.band _ hi), mul_max_of_nonneg _ _ kd0.le, mul_zero, mul_neg, mul_div_cancel₀ _ kd0.ne']
        unfold negK
        push_cast
        rw [Fin.sum_univ_two, mul_add, ← h3, ← h3]; ring
      rw [en]
      push_cast at h
      have := mul_le_mul_of_nonneg_left h (sum_nonneg fun a' _ => mul_nonneg zero_le_two (le_max_right (-(q (i.1 / g.ns)).K a a') 0) : 0 ≤ ∑ a', 2 * max (-(q (i.1 / g.ns)).K a a') 0)
      rw [show ∀ X Y : ℝ, 1 / (kd * (4096 * (K * n))) * (kd * X * Y) = X * Y / (4096 * (K * n)) from fun X Y => by field_simp, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) this
      simp only [Fin.sum_univ_two]; ring
    have v := hg.up i hi
    have v' : volume.real (g.R i) ≤ g.V1 i / (2 ^ 40 * √3) := by rw [le_div_iff₀ (by positivity)]; linarith
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => m a) (by positivity)).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v' (by norm_num : (0 : ℝ) ≤ 6)) (mul_nonneg (by positivity) (po i hi))).trans (le_of_eq ?_)
    field_simp
  refine key.trans ?_
  have p0 := hp.1.1; have p1 := sub_nonneg.2 hp.1.2
  have T := add_le_add (mul_le_mul_of_nonneg_left (ht false) p1) (mul_le_mul_of_nonneg_left (ht true) p0)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right T (by positivity : (0 : ℝ) ≤ n * U ^ 2)) (by unfold unitK; positivity : 0 ≤ unitK 1 ku kd))
  unfold unitK
  field_simp
end
end SigmaFifteen.Sx
