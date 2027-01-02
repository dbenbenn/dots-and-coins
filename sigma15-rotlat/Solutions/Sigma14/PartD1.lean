import Solutions.Sigma14.PartC1
import Solutions.Sigma14.PartC2
/-!
# The mean shortfall as an integral over rotations of one sector

`Kbar r` is at most `6 / π` times the integral over the full circle of the shortfall of the sector `0 ≤ υ ≤ 1/3`; `Q r a b v1 v2` is
the integral over the rotations `[a, b]` and the cone of the directions `[v1, v2]`.
-/
set_option autoImplicit false
namespace SigmaFourteen.PartD
open MeasureTheory Set PartA2 PartC1 PartC2

noncomputable section

/-- shortfall in a cone -/
def SK (v1 v2 : ℝ) (x : PQ) : ℝ := volume.real (KSet x ∩ Cone v1 v2)

lemma measurable_SK (v1 v2 : ℝ) : Measurable (SK v1 v2) := by
  have h : MeasurableSet {z : PQ × PQ | z.2 ∈ KSet z.1 ∩ Cone v1 v2} :=
    measurableSet_K_prod.inter (measurable_snd (measurableSet_Cone v1 v2))
  exact (measurable_measure_prodMk_left (ν := (volume : Measure PQ)) h).ennreal_toReal

lemma volume_KSet_ne (x : PQ) : volume (KSet x) ≠ ⊤ :=
  ne_top_of_le_ne_top volume_Hex_ne (measure_mono fun _ h => h.1.1)

lemma SK_nonneg (v1 v2 : ℝ) (x : PQ) : 0 ≤ SK v1 v2 x := measureReal_nonneg

lemma SK_le_two (v1 v2 : ℝ) (x : PQ) : SK v1 v2 x ≤ 2 := by
  have h1 : SK v1 v2 x ≤ volume.real Hex :=
    measureReal_mono (fun _ h => h.1.1.1) volume_Hex_ne
  have h2 : volume.real Hex ≤ 2 := by rw [Measure.real, PartA1.volume_Hex]; simp
  exact h1.trans h2

lemma intble_SK (r v1 v2 a b : ℝ) : IntervalIntegrable (fun α => SK v1 v2 (circ r α)) volume a b :=
  intervalIntegrable_of_bdd ((measurable_SK v1 v2).comp (continuous_circ r).measurable)
    (fun _ => SK_nonneg _ _ _) (fun _ => SK_le_two _ _ _) a b

/-- the shortfall of the cone integrated over the rotations `[a, b]` -/
def Q (r a b v1 v2 : ℝ) : ℝ := ∫ α in a..b, SK v1 v2 (circ r α)

lemma Q_add (r a b c v1 v2 : ℝ) : Q r a b v1 v2 + Q r b c v1 v2 = Q r a c v1 v2 :=
  intervalIntegral.integral_add_adjacent_intervals (intble_SK _ _ _ _ _) (intble_SK _ _ _ _ _)

lemma Q_split (r a b v1 v v2 : ℝ) (hab : a ≤ b) : Q r a b v1 v2 ≤ Q r a b v1 v + Q r a b v v2 := by
  unfold Q
  rw [← intervalIntegral.integral_add (intble_SK _ _ _ _ _) (intble_SK _ _ _ _ _)]
  exact intervalIntegral.integral_mono_on hab (intble_SK _ _ _ _ _)
    ((intble_SK _ _ _ _ _).add (intble_SK _ _ _ _ _)) fun α _ => split_le _ (volume_KSet_ne _)

lemma rotL_iter_circ (r α : ℝ) (k : ℕ) : rotL^[k] (circ r α) = circ r (α + -(k * (Real.pi / 3))) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, rotL_circ]; congr 1; push_cast; ring

lemma Kbar_le_Q (r : ℝ) : Kbar r ≤ 6 / Real.pi * Q r 0 (2 * Real.pi) 0 (1 / 3) := by
  have hpi := Real.pi_pos
  have hm : Measurable fun x => SK 0 (1 / 3) x := measurable_SK _ _
  have ib : ∀ (g : ℝ → PQ), Continuous g → ∀ a b, IntervalIntegrable (fun α => SK 0 (1 / 3) (g α)) volume a b :=
    fun g hg a b => intervalIntegrable_of_bdd (hm.comp hg.measurable) (fun _ => SK_nonneg _ _ _) (fun _ => SK_le_two _ _ _) a b
  have e1 : ∀ k : ℕ, ∫ α in (0 : ℝ)..(2 * Real.pi), SK 0 (1 / 3) (rotL^[k] (circ r α)) = Q r 0 (2 * Real.pi) 0 (1 / 3) := by
    intro k
    simp only [rotL_iter_circ]
    exact integral_circ_add (SK 0 (1 / 3)) r _
  have e2 : ∀ k : ℕ, ∫ α in (0 : ℝ)..(2 * Real.pi), SK 0 (1 / 3) (refL (rotL^[k] (circ r α))) = Q r 0 (2 * Real.pi) 0 (1 / 3) := by
    intro k
    simp only [rotL_iter_circ, refL_circ]
    have h0 := integral_circ_add (fun x => SK 0 (1 / 3) (refL x)) r (-(k * (Real.pi / 3)))
    simp only [refL_circ] at h0
    rw [h0]
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := 2 * Real.pi) fun α => SK 0 (1 / 3) (circ r α)
    rw [h, neg_zero]
    have h2 := integral_circ_add (SK 0 (1 / 3)) r (-(2 * Real.pi))
    rw [intervalIntegral.integral_comp_add_right (fun α => SK 0 (1 / 3) (circ r α)) (-(2 * Real.pi))] at h2
    simpa [Q] using h2
  have hc : ∀ k : ℕ, Continuous fun α => rotL^[k] (circ r α) := by
    intro k; simp only [rotL_iter_circ]; exact (continuous_circ r).comp (by fun_prop)
  have hr : Continuous refL := by unfold refL; fun_prop
  have i2 : ∀ k : ℕ, IntervalIntegrable (fun α => SK 0 (1 / 3) (refL (rotL^[k] (circ r α)))) volume 0 (2 * Real.pi) :=
    fun k => ib _ (hr.comp (hc k)) _ _
  have ii : ∀ k : ℕ, IntervalIntegrable (fun α => SK 0 (1 / 3) (rotL^[k] (circ r α)) +
      SK 0 (1 / 3) (refL (rotL^[k] (circ r α)))) volume 0 (2 * Real.pi) := fun k => (ib _ (hc k) _ _).add (i2 k)
  have h : ∫ α in (0 : ℝ)..(2 * Real.pi), K (circ r α) ≤ 12 * Q r 0 (2 * Real.pi) 0 (1 / 3) := by
    calc ∫ α in (0 : ℝ)..(2 * Real.pi), K (circ r α)
        ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), ∑ k ∈ Finset.range 6,
            (SK 0 (1 / 3) (rotL^[k] (circ r α)) + SK 0 (1 / 3) (refL (rotL^[k] (circ r α)))) := by
          refine intervalIntegral.integral_mono_on (by positivity) (intervalIntegrable_K_circ r _ _) ?_ fun α _ => K_le_sectors _
          have := IntervalIntegrable.sum (Finset.range 6) fun k _ => ii k
          simpa only [Finset.sum_fn] using this
      _ = 12 * Q r 0 (2 * Real.pi) 0 (1 / 3) := by
          rw [intervalIntegral.integral_finsetSum fun k _ => ii k]
          simp only [intervalIntegral.integral_add (ib _ (hc _) _ _) (i2 _), e1, e2]
          rw [Finset.sum_const, Finset.card_range]; ring
  unfold Kbar
  calc (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), K (circ r α)
      ≤ (2 * Real.pi)⁻¹ * (12 * Q r 0 (2 * Real.pi) 0 (1 / 3)) := by gcongr
    _ = _ := by field_simp; ring

/-- the full circle in six frames of 60 degrees -/
lemma Kbar_le_frames (r : ℝ) : Kbar r ≤ 6 / Real.pi *
    ∑ f ∈ Finset.range 6, Q r (f * (Real.pi / 3) - Real.pi / 6) (f * (Real.pi / 3) + Real.pi / 6) 0 (1 / 3) := by
  refine (Kbar_le_Q r).trans_eq ?_
  congr 1
  have h : ∀ n : ℕ, ∑ f ∈ Finset.range n, Q r (f * (Real.pi / 3) - Real.pi / 6) (f * (Real.pi / 3) + Real.pi / 6) 0 (1 / 3) =
      Q r (-(Real.pi / 6)) (n * (Real.pi / 3) - Real.pi / 6) 0 (1 / 3) := by
    intro n
    induction n with
    | zero => simp [Q]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Q_add]
      congr 1; push_cast; ring
  rw [h 6]
  unfold Q
  have hp : Function.Periodic (fun α => SK 0 (1 / 3) (circ r α)) (2 * Real.pi) := fun α => by
    simp only [circ_periodic r α]
  have := hp.intervalIntegral_add_eq 0 (-(Real.pi / 6))
  rw [zero_add] at this
  rw [this]; congr 1; push_cast; ring

end
end SigmaFourteen.PartD
