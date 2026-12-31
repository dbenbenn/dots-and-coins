import Solutions.Sigma15.NumEdge5
import Solutions.Sigma15.Main
/-!
# Directions alone: points of the unit circle; the table; areas
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

/-- the point of the unit circle in the direction of `y` -/
def unitPt (y : PQ) : PQ := circ 1 (SectorAux.dir y)

theorem unitPt_nsq (y : PQ) : nsq (unitPt y) = 1 := by rw [unitPt, SectorAux.nsq_circ]; norm_num
theorem mem_WM_iff {y : PQ} (hy : 0 < y.1) (x : PQ) : y ∈ WM x ↔ ∀ i j : ℤ, 2 * ip (unitPt y) (x + latPt i j) ≤ nsq (x + latPt i j) := by
  have hn : 0 < √(nsq y) := Real.sqrt_pos.2 (by unfold nsq; positivity)
  have e := SectorAux.circ_dir hy
  have e1 : y.1 = √(nsq y) * (unitPt y).1 := by conv_lhs => rw [e]
                                                simp [unitPt, circ]
  have e2 : y.2 = √(nsq y) * (unitPt y).2 := by conv_lhs => rw [e]
                                                simp [unitPt, circ]; ring
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have : 2 * ip y (x + latPt i j) = √(nsq y) * (2 * ip (unitPt y) (x + latPt i j)) := by
    simp only [ip]
    linear_combination 2 * (x + latPt i j).1 * e1 + 6 * (x + latPt i j).2 * e2
  rw [this]; exact mul_le_mul_iff_right₀ hn

theorem countable_cos (k φ : ℝ) : {α : ℝ | Real.cos (α - φ) = k}.Countable := by
  by_cases h : ∃ a, Real.cos (a - φ) = k
  · obtain ⟨a, ha⟩ := h
    refine ((Set.countable_range fun m : ℤ => 2 * m * Real.pi + (a - φ) + φ).union (Set.countable_range fun m : ℤ => 2 * m * Real.pi - (a - φ) + φ)).mono fun b hb => ?_
    rw [Set.mem_ofPred_eq, ← ha] at hb
    obtain ⟨m, h | h⟩ := Real.cos_eq_cos_iff.1 hb.symm
    · exact Or.inl ⟨m, by beta_reduce; linarith⟩
    · exact Or.inr ⟨m, by beta_reduce; linarith⟩
  · convert Set.countable_empty using 1
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact fun ha => h ⟨a, ha⟩

/-- **`M` is `N` for the point of the unit circle**, except for countably many directions of the partner (there a boundary point counts for `M` only). -/
theorem fM_unit_ae {y : PQ} (hy : 0 < y.1) {r : ℝ} (hr : 0 < r) : {α : ℝ | fM (circ r α) y ≠ fN (circ r α) (unitPt y)}.Countable := by
  have cc : ∀ a : ℤ × ℤ, {α : ℝ | 2 * ip (unitPt y) (circ r α + latPt a.1 a.2) = nsq (circ r α + latPt a.1 a.2)}.Countable := fun a => by
    obtain ⟨v, hv⟩ : ∃ v, v = unitPt y - latPt a.1 a.2 := ⟨_, rfl⟩
    have n1 := unitPt_nsq y
    have v0 : v ≠ 0 := fun h => by
      rw [h] at hv
      rw [sub_eq_zero.1 hv.symm] at n1
      have e : nsq (latPt a.1 a.2) = ((4 * (a.1 ^ 2 + a.1 * a.2 + a.2 ^ 2) : ℤ) : ℝ) := by simp only [nsq, latPt]; push_cast; ring
      rw [e] at n1
      have : (4 * (a.1 ^ 2 + a.1 * a.2 + a.2 ^ 2) : ℤ) = 1 := by exact_mod_cast n1
      omega
    have vp : 0 < √(nsq v) := Real.sqrt_pos.2 (Disks.nsq_pos v0)
    refine (countable_cos ((r ^ 2 + √(nsq v) ^ 2 - 1) / (2 * r * √(nsq v))) (PartB.toC v).arg).mono fun α hα => ?_
    rw [Set.mem_ofPred_eq] at hα ⊢
    have h1 := PartA1.nsq_sub (circ r α + latPt a.1 a.2) (unitPt y)
    have h2 : circ r α + latPt a.1 a.2 - unitPt y = circ r α - circ √(nsq v) (PartB.toC v).arg := by rw [← exists_polar v, hv]; abel
    have h3 : ip (circ r α + latPt a.1 a.2) (unitPt y) = ip (unitPt y) (circ r α + latPt a.1 a.2) := by simp only [ip]; ring
    rw [h2, Disks.nsq_circ_sub, h3, n1] at h1
    rw [eq_div_iff (by positivity)]; linarith
  refine (Set.countable_iUnion cc).mono fun α hα => ?_
  by_contra hh
  rw [Set.mem_iUnion, not_exists] at hh
  apply hα
  have : y ∈ WM (circ r α) ↔ unitPt y ∈ W (circ r α) := by
    rw [mem_WM_iff hy]
    exact forall_congr' fun i => forall_congr' fun j => ⟨fun h => lt_of_le_of_ne h (hh (i, j)), le_of_lt⟩
  unfold fM fN
  by_cases h : y ∈ WM (circ r α)
  · rw [if_pos h, if_pos (this.1 h)]
  · rw [if_neg h, if_neg (mt this.2 h)]

theorem measurable_unitPt' : Measurable unitPt := by
  unfold unitPt circ
  exact (((Real.measurable_cos.comp SectorAux.measurable_dir).const_mul 1)).prodMk (((Real.measurable_sin.comp SectorAux.measurable_dir).const_mul 1).div_const _)
theorem measurable_two {Ω : Type*} [MeasurableSpace Ω] {f : PQ → PQ → ℝ} (hf : Measurable fun z : PQ × PQ => f z.1 z.2) {g h : Ω → PQ} (hg : Measurable g) (hh : Measurable h) :
    Measurable fun z => f (g z) (h z) := hf.comp (hg.prodMk hh)
/-- the digits of `M` -/
theorem dM_unit {R : Set PQ} (hR : Region R) (hp : ∀ y ∈ R, 0 < y.1) {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (i : ℤ) :
    dig (nu R) n (fun t y => fM (circ r (2 * Real.pi * t)) y) i = dN (nu R) n unitPt r i := by
  have := hR.isProbabilityMeasure
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have mc : Measurable fun z : ℝ × PQ => circ r (2 * Real.pi * ((i + z.1) / n)) := by
    unfold circ
    have m : Measurable fun z : ℝ × PQ => 2 * Real.pi * (((i : ℝ) + z.1) / n) := ((measurable_fst.const_add _).div_const _).const_mul _
    exact ((Real.measurable_cos.comp m).const_mul r).prodMk (((Real.measurable_sin.comp m).const_mul r).div_const _)
  have m1 : Measurable fun z : ℝ × PQ => fM (circ r (2 * Real.pi * ((i + z.1) / n))) z.2 := measurable_two SectorAux.measurable_fM mc measurable_snd
  have m2 : Measurable fun z : ℝ × PQ => fN (circ r (2 * Real.pi * ((i + z.1) / n))) (unitPt z.2) := measurable_two SectorAux.measurable_fN mc (measurable_unitPt'.comp measurable_snd)
  have ms : MeasurableSet {z : ℝ × PQ | fM (circ r (2 * Real.pi * ((i + z.1) / n))) z.2 = fN (circ r (2 * Real.pi * ((i + z.1) / n))) (unitPt z.2)} :=
    measurableSet_eq_fun m1 m2
  have h : ∀ᵐ y ∂nu R, ∀ᵐ τ : ℝ, fM (circ r (2 * Real.pi * ((i + τ) / n))) y = fN (circ r (2 * Real.pi * ((i + τ) / n))) (unitPt y) := by
    filter_upwards [ProbabilityTheory.ae_cond_mem hR.meas] with y hy
    have c := (fM_unit_ae (hp y hy) hr).preimage_of_injOn (f := fun τ : ℝ => 2 * Real.pi * ((i + τ) / n)) (fun a _ b _ hab => by
      have h1 := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hab
      have h2 := (div_left_inj' n0.ne').1 h1
      linarith)
    rw [ae_iff]
    exact c.measure_zero _
  have h2 := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := nu R) ms).2 h
  unfold dN dig
  refine intervalIntegral.integral_congr_ae (h2.mono fun τ hτ _ => integral_congr_ae hτ)

/-! ### The table -/
theorem center_ok {α : ℝ} {C S T : ℕ} (hT : T = (S <<' 40) /' C) (hC : 1 ≤ C) (hC2 : C ≤ 2 ^ 29) (h3 : 3 * T ≤ 2 * U40) (hc : |(C : ℝ) - 2 ^ 28 * Real.cos α| ≤ 1) (hs : |(S : ℝ) - 2 ^ 28 * Real.sin α| ≤ 1)
    (h0 : 0 ≤ α) (h1 : α ≤ Real.pi / 6) : |Real.arctan (T / 2 ^ 40) - α| ≤ 8192 / 2 ^ 40 := by
  have hp := Real.pi_pos
  have cl : 86 / 100 ≤ Real.cos α := by
    have a := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
    rw [Real.cos_pi_div_six] at a
    have : (1.72 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have c0 : 0 < Real.cos α := by linarith
  have C0 : (0 : ℝ) < C := by exact_mod_cast hC
  rw [div', shl'] at hT
  have t1 : (T : ℝ) * C ≤ S * 2 ^ 40 := by exact_mod_cast hT ▸ Nat.div_mul_le_self _ _
  have t2 : (S : ℝ) * 2 ^ 40 ≤ C * (T + 1) := by have := (Nat.lt_mul_div_succ (S * 2 ^ 40) hC).le; rw [← hT] at this; exact_mod_cast this
  have t3 : 3 * (T : ℝ) ≤ 2 * 2 ^ 40 := by rw [← U40_cast]; exact_mod_cast h3
  have C2 : (C : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hC2
  obtain ⟨t, ht⟩ : ∃ t, t = (T : ℝ) / 2 ^ 40 := ⟨_, rfl⟩
  have T1 : (T : ℝ) = 2 ^ 40 * t := by rw [ht]; ring
  have t0 : 0 ≤ t := by rw [ht]; positivity
  rw [T1] at t1 t2 t3
  rw [← ht]
  have a1 : |t * C - S| ≤ 1 / 1000 := by rw [abs_le]; constructor <;> linarith
  have a2 : |t * (C - 2 ^ 28 * Real.cos α)| ≤ 2 / 3 := by rw [abs_mul, abs_of_nonneg t0]; exact (mul_le_of_le_one_right t0 hc).trans (by linarith)
  have a3 : |t - Real.tan α| ≤ 8192 / 2 ^ 40 := by
    rw [Real.tan_eq_sin_div_cos, show t - Real.sin α / Real.cos α = (t * Real.cos α - Real.sin α) / Real.cos α by field_simp, abs_div, abs_of_pos c0, div_le_iff₀ c0]
    have a1 := abs_le.1 a1; have a2 := abs_le.1 a2; have hs := abs_le.1 hs
    rw [abs_le]; constructor <;> linarith
  have := (arctan_lip t (Real.tan α)).trans a3
  rwa [Real.arctan_tan (by linarith) (by linarith)] at this

/-- the tangent from the table -/
theorem tn_ok {e : ℕ} {u : ℝ} (h : 268435458 ≤ e % 1073741824) (hc : |((e % 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.cos u| ≤ 1) (hs : |((e / 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.sin u| ≤ 1)
    (s0 : 0 ≤ Real.sin u) : (tnD e : ℝ) ≤ 2 ^ 39 * Real.tan u ∧ 2 ^ 39 * Real.tan u ≤ tnU e := by
  unfold tnD tnU
  simp only [add', sub', shl', div', mod']
  generalize e % 1073741824 = C at h hc ⊢
  generalize e / 1073741824 = S at hs ⊢
  have hc := abs_le.1 hc; have hs := abs_le.1 hs
  have h' : (268435458 : ℝ) ≤ C := by exact_mod_cast h
  have c0 : 0 < Real.cos u := by linarith
  have e1 : ((C - 268435457 : ℕ) : ℝ) = C - 268435457 := by rw [Nat.cast_sub (by omega)]; norm_num
  have e2 : ((C - 268435456 + 1 : ℕ) : ℝ) = C - 268435455 := by rw [Nat.cast_add, Nat.cast_sub (by omega)]; norm_num; ring
  rw [Real.tan_eq_sin_div_cos, mul_div_assoc']
  constructor
  · refine Nat.cast_div_le.trans ?_
    rw [e2]
    have a : ((S - 268435457 : ℕ) : ℝ) ≤ 2 ^ 28 * Real.sin u := by
      rcases le_total S 268435457 with g | g
      · rw [Nat.sub_eq_zero_of_le g, Nat.cast_zero]; positivity
      · rw [Nat.cast_sub g]; norm_num at hs ⊢; linarith
    rw [div_le_div_iff₀ (by linarith) c0]
    push_cast
    have := mul_le_mul a (show 2 ^ 28 * Real.cos u ≤ C - 268435455 by linarith) (by positivity) (by positivity)
    linarith
  · have a : 2 ^ 28 * Real.sin u ≤ ((S - 268435456 + 1 : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).2 (le_tsub_add (b := S) (a := 268435456))
      rw [Nat.cast_add, Nat.cast_ofNat] at this
      push_cast; linarith
    have c1 : (0 : ℝ) < C - 268435457 := by linarith
    have k := mul_le_mul a (show (C : ℝ) - 268435457 ≤ 2 ^ 28 * Real.cos u by linarith) c1.le (Nat.cast_nonneg _)
    have d := div_up (a := (((S - 268435456 + 1) * 2 ^ 39 : ℕ) : ℝ)) (d := C - 268435457) (by omega) le_rfl
    rw [e1] at d
    rw [Nat.cast_add _ 1, Nat.cast_one]
    refine le_trans ?_ d
    rw [div_le_div_iff₀ c0 c1, Nat.cast_mul]
    generalize ((S - 268435456 + 1 : ℕ) : ℝ) = z at k ⊢
    push_cast
    linarith

/-- **The area** -/
theorem arChk_ok {e0 e1 uh la ld v0 v1 : ℕ} {u0 u1 : ℝ} (h : arChk e0 e1 uh la ld v0 v1 = true) (hd : 0 < ld) (hu : u1 - u0 = 2 * (2 * Real.pi * uh / NA))
    (hc0 : |((e0 % 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.cos u0| ≤ 1) (hs0 : |((e0 / 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.sin u0| ≤ 1) (s0 : 0 ≤ Real.sin u0)
    (hc1 : |((e1 % 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.cos u1| ≤ 1) (hs1 : |((e1 / 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.sin u1| ≤ 1) (s1 : 0 ≤ Real.sin u1) :
    (v0 : ℝ) ≤ 2 ^ 39 * (FF (la / ld) u1 - FF (la / ld) u0) ∧ 2 ^ 39 * (FF (la / ld) u1 - FF (la / ld) u0) ≤ v1 := by
  simp only [arChk, Bool.and_eq_true, Nat.ble_eq, add', mul', sub', mod'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨a0, b0⟩ := tn_ok h1 hc0 hs0 s0
  obtain ⟨a1, b1⟩ := tn_ok h2 hc1 hs1 s1
  have d0 : (0 : ℝ) < ld := by exact_mod_cast hd
  have h3 := (Nat.cast_le (α := ℝ)).2 h3; have h4 := (Nat.cast_le (α := ℝ)).2 h4
  push_cast [Nat.cast_sub (show 1 ≤ STEP by norm_num [STEP])] at h3 h4
  have st := abs_le.1 step_near
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * Real.pi / NA := ⟨_, rfl⟩
  rw [← hw] at st
  have e : ld * (2 ^ 39 * (FF (la / ld) u1 - FF (la / ld) u0)) = ld * (2 ^ 39 * Real.tan u1) - ld * (2 ^ 39 * Real.tan u0) - la * uh * (2 ^ 40 * w) := by
    have : u1 = u0 + 2 * (w * uh) := by rw [show w * uh = 2 * Real.pi * uh / NA by rw [hw]; ring]; linarith
    unfold FF; rw [show (la : ℝ) / ld * u1 = la / ld * (u0 + 2 * (w * uh)) by rw [← this]]; field_simp; ring
  have lu : (0 : ℝ) ≤ la * uh := by positivity
  have k1 := mul_le_mul_of_nonneg_left st.1 lu; have k2 := mul_le_mul_of_nonneg_left st.2 lu
  have m0 := mul_le_mul_of_nonneg_left a0 d0.le; have m1 := mul_le_mul_of_nonneg_left b0 d0.le
  have m2 := mul_le_mul_of_nonneg_left a1 d0.le; have m3 := mul_le_mul_of_nonneg_left b1 d0.le
  constructor <;> refine le_of_mul_le_mul_left ?_ d0 <;> rw [e] <;> linarith

/-! ### The box of the directions of a full region -/
theorem adist_mul (k a b : ℕ) : adist (k * a) (k * b) = k * adist a b := by simp only [adist, add', sub', ← Nat.mul_sub, ← Nat.mul_add]
theorem unitP_box {c s th eY x0 x1 x3 y0 y1 y3 : ℕ} (h : unitP c s th eY x0 x1 x3 y0 y1 y3 = true) :
    boxP 268435456 0 0 c s th 0 eY x0 x1 0 x3 0 0 y0 y1 0 y3 0 0 = true := by
  simp only [unitP, Bool.and_eq_true, Nat.ble_eq] at h
  simp only [boxP, Bool.and_eq_true, Nat.ble_eq]
  have dv : ∀ c d L M z0 z1 z3 : ℕ, devS 268435456 0 0 c d L M z0 z1 0 z3 0 0 = 268435456 * devU c d L M z0 z1 z3 := fun c d L M z0 z1 z3 => by
    simp only [devS, devU, add', mul', D57, D85, zero_mul, mul_zero, add_zero]
    have z : adist 0 0 = 0 := rfl
    rw [show 268435456 * c * 144115188075855872 = 268435456 * (c * 144115188075855872) by ring, show 38685626227668133590597632 * z0 = 268435456 * (144115188075855872 * z0) by ring,
      show 268435456 * d * L = 268435456 * (d * L) by ring, show 38685626227668133590597632 * z1 = 268435456 * (144115188075855872 * z1) by ring,
      show 268435456 * c * M = 268435456 * (c * M) by ring, show 38685626227668133590597632 * z3 = 268435456 * (144115188075855872 * z3) by ring, adist_mul, adist_mul, adist_mul, z]
    ring
  rw [dv, dv]
  generalize devU c s _ _ x0 x1 x3 = R at h ⊢
  generalize devU s c _ _ y0 y1 y3 = I at h ⊢
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 3 *' 144115188075855872 +' ((th *' th) *' th /' 3 +' 1) +' ((th *' th) *' (th *' th) /' 2147483648 +' 1) := ⟨_, rfl⟩
  have e : D85 *' 0 +' (268435456 +' 0) *' Z = 268435456 * Z := by simp only [add', mul']; ring
  have e2 : D85 *' eY = 268435456 * (144115188075855872 * eY) := by simp only [mul', D85]; ring
  rw [show D57 = 144115188075855872 from rfl, ← hZ, e, e2]
  rw [← hZ] at h
  obtain ⟨h1, h2⟩ := h
  change Z ≤ 144115188075855872 * eY at h1
  change R * R + I * I ≤ (144115188075855872 * eY - Z) * (144115188075855872 * eY - Z) at h2
  refine ⟨Nat.mul_le_mul_left _ h1, ?_⟩
  simp only [add', mul', sub', ← Nat.mul_sub]
  have := Nat.mul_le_mul_left (268435456 * 268435456) h2
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
end SigmaFifteen.Num
