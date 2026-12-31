import Solutions.Sigma15.NumUnit2
import Solutions.Sigma15.NumUnit5
/-!
# The integer checker: the deposit of a tangent arc
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

theorem tanIn_loop (F : Fmt) (sg : Bool) (t : Tan) (r : Rts) (L0 L1 kk m i : ℕ) (A : Acc) : tanIn F sg t r L0 L1 kk m i A =
    Acc.loop F sg (fun x => cond (Nat.ble t.fc (F.T * x)) (tw0 t.P r (adist (F.T * x) t.fc)) (L0 - tw0 t.P r (adist (F.T * x) t.fc)))
      (fun x => cond (Nat.ble t.fc (F.T * x)) (tw1 t.P r (adist (F.T * x) t.fc)) (L1 - tw1 t.P r (adist (F.T * x) t.fc))) (fun _ => 0)
      (fun x => cond (Nat.ble t.fc (F.T * x)) t.df kk + tch t.P t.v t.e r (adist (F.T * x) t.fc)) m i A := by
  induction m generalizing i A with
  | zero => rfl
  | succ m ih =>
    rw [tanIn, Acc.loop, ih]
    simp only [add', mul', sub']
    cases Nat.ble t.fc (F.T * (i + 1)) <;> rfl

/-- the roots of a record -/
theorem rtsOK_spec {t : Tan} {r : Rts} (h : rtsOK t r = true) :
    (((r.a0 : ℝ) ≤ √((t.m0 : ℝ) - t.o + t.P) ∧ √((t.m0 : ℝ) - t.o + t.P) ≤ r.a0 + 1) ∧ ((r.b0 : ℝ) ≤ √((t.m0 : ℝ) - t.o - t.P) ∧ √((t.m0 : ℝ) - t.o - t.P) ≤ r.b0 + 1) ∧
      ((r.a1 : ℝ) ≤ √((t.m1 : ℝ) - t.o + t.P) ∧ √((t.m1 : ℝ) - t.o + t.P) ≤ r.a1 + 1) ∧ ((r.b1 : ℝ) ≤ √((t.m1 : ℝ) - t.o - t.P) ∧ √((t.m1 : ℝ) - t.o - t.P) ≤ r.b1 + 1) ∧
      √(max (t.m0 : ℝ) t.m1 - t.o + t.P + t.e) ≤ r.hm + 1 ∧ (r.hl : ℝ) ≤ √(min (t.m0 : ℝ) t.m1 - t.o - t.P - t.e)) ∧
    (r.b0 ≤ r.a0 ∧ r.b1 ≤ r.a1 ∧ r.a0 ≤ r.hm ∧ r.a1 ≤ r.hm) ∧
    (2 * r.hm + 1 ≤ t.P → ∀ d, tw0 t.P r d ≤ 3 * r.a0 ∧ tw1 t.P r d ≤ 3 * r.a1) := by
  unfold rtsOK at h
  simp only [Bool.and_eq_true, nmax_eq, nmin_eq, add', sub', Nat.sub_sub] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have nat : ∀ {x r : ℕ}, sqOK x r = true → r * r ≤ x ∧ x < (r + 1) * (r + 1) := fun h => by
    unfold sqOK at h
    rw [Bool.and_eq_true] at h
    exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩
  have le : ∀ {x y r s : ℕ}, x ≤ y → r * r ≤ x ∧ x < (r + 1) * (r + 1) → s * s ≤ y ∧ y < (s + 1) * (s + 1) → r ≤ s := fun hxy h h' => by
    by_contra hc
    have := Nat.mul_le_mul (not_le.1 hc) (not_le.1 hc)
    simp only [Nat.succ_eq_add_one] at this
    omega
  have n1 := nat h1; have n2 := nat h2; have n3 := nat h3; have n4 := nat h4; have n5 := nat h5
  have k1 := le (by omega) n2 n1
  have k2 := le (by omega) n4 n3
  have k3 := le (by omega) n1 n5
  have k4 := le (by omega) n3 n5
  have s1 := sqOK_spec h1; have s2 := sqOK_spec h2; have s3 := sqOK_spec h3; have s4 := sqOK_spec h4; have s5 := sqOK_spec h5; have s6 := sqOK_spec h6
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨k1, k2, k3, k4⟩, fun hP d => ⟨?_, ?_⟩⟩
  · push_cast at s1; rwa [show (t.m0 : ℝ) - t.o + t.P = t.m0 + t.P - t.o by ring]
  · push_cast at s2; rwa [show (t.m0 : ℝ) - t.o - t.P = t.m0 - (t.P + t.o) by ring]
  · push_cast at s3; rwa [show (t.m1 : ℝ) - t.o + t.P = t.m1 + t.P - t.o by ring]
  · push_cast at s4; rwa [show (t.m1 : ℝ) - t.o - t.P = t.m1 - (t.P + t.o) by ring]
  · push_cast at s5; rw [show max (t.m0 : ℝ) t.m1 - t.o + t.P + t.e = max (t.m0 : ℝ) t.m1 + t.P + t.e - t.o by ring]; exact s5.2
  · push_cast at s6; rw [show min (t.m0 : ℝ) t.m1 - t.o - t.P - t.e = min (t.m0 : ℝ) t.m1 - (t.P + (t.e + t.o)) by ring]
    first | exact s6.1 | (convert s6.1 using 2; ring)
  · exact fd_bd (by omega) k1 n1.1 n2.2 (by omega) (by omega)
  · exact fd_bd (by omega) k2 n3.1 n4.2 (by omega) (by omega)

set_option maxHeartbeats 1000000 in
/-- **The mean of `(√τ - d)₊`** against the interpolated nodes -/
theorem tan_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {t : Tan} {r : Rts} (hr : rtsOK t r = true) (hP : 0 < t.P) (hv : adist t.m0 t.m1 = 2 * t.v)
    {φ : Ω → ℝ × ℝ} (hφ : MeasurePreserving φ μ U) {u : ℝ → ℝ → ℝ} (hu : IsCoord u) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {ρ : Ω → ℝ} (hρ : Integrable ρ μ)
    (hτ : ∀ᵐ ω ∂μ, ∃ τ : ℝ, ρ ω = √τ ∧ |τ - ((1 - p) * t.m0 + p * t.m1 - t.o + t.P * u (φ ω).1 (φ ω).2)| ≤ t.e) (d : ℕ) :
    |∫ ω, pp (ρ ω - d) ∂μ - ((1 - p) * tw0 t.P r d + p * tw1 t.P r d)| ≤ tch t.P t.v t.e r d := by
  obtain ⟨⟨a0, b0, a1, b1, hm, hl⟩, ⟨k1, k2, k3, k4⟩, -⟩ := rtsOK_spec hr
  have hP' : (0 : ℝ) < t.P := by exact_mod_cast hP
  have he : (0 : ℝ) ≤ t.e := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hvR : |((t.m1 : ℝ) - t.o) - ((t.m0 : ℝ) - t.o)| = 2 * t.v := by
    rw [show ((t.m1 : ℝ) - t.o) - ((t.m0 : ℝ) - t.o) = t.m1 - t.m0 by ring, abs_sub_comm, ← adist_abs, hv]; push_cast; ring
  set S0 : ℝ := (t.m0 : ℝ) - t.o with hS0
  set S1 : ℝ := (t.m1 : ℝ) - t.o with hS1
  set S : ℝ := (1 - p) * S0 + p * S1 with hS
  have q0 : 0 ≤ 1 - p := by linarith [hp.2]
  -- the largest and the least value
  set X : ℝ := pp ((r.hm : ℝ) + 1 - d) with hX
  set Y : ℝ := pp ((r.hl : ℝ) - d) with hY
  have M0 : S0 ≤ max (t.m0 : ℝ) t.m1 - t.o := by rw [hS0]; linarith [le_max_left (t.m0 : ℝ) t.m1]
  have M1 : S1 ≤ max (t.m0 : ℝ) t.m1 - t.o := by rw [hS1]; linarith [le_max_right (t.m0 : ℝ) t.m1]
  have N0 : min (t.m0 : ℝ) t.m1 - t.o ≤ S0 := by rw [hS0]; linarith [min_le_left (t.m0 : ℝ) t.m1]
  have N1 : min (t.m0 : ℝ) t.m1 - t.o ≤ S1 := by rw [hS1]; linarith [min_le_right (t.m0 : ℝ) t.m1]
  have M2 : S ≤ max (t.m0 : ℝ) t.m1 - t.o := by linarith [mul_le_mul_of_nonneg_left M0 q0, mul_le_mul_of_nonneg_left M1 hp.1]
  have N2 : min (t.m0 : ℝ) t.m1 - t.o ≤ S := by linarith [mul_le_mul_of_nonneg_left N0 q0, mul_le_mul_of_nonneg_left N1 hp.1]
  have top : fT d (S + t.P + t.e) ≤ X := pp_mono (by linarith [Real.sqrt_le_sqrt (by linarith : S + t.P + t.e ≤ max (t.m0 : ℝ) t.m1 - t.o + t.P + t.e)])
  have bot : Y ≤ fT d (S - t.P - t.e) := pp_mono (by linarith [Real.sqrt_le_sqrt (by linarith : min (t.m0 : ℝ) t.m1 - t.o - t.P - t.e ≤ S - t.P - t.e)])
  -- the error of `t`
  obtain ⟨e1, e2⟩ := mT_err hd hP' he top bot
  have iu : ∀ s : ℝ, Integrable (fun ω => fT d (s + t.P * u (φ ω).1 (φ ω).2)) μ := fun s => by
    have hc : Continuous fun y : ℝ × ℝ => fT d (s + t.P * u y.1 y.2) := by
      rcases hu with rfl | rfl | rfl | rfl <;> exact (fT_cont d).comp (by fun_prop)
    refine hφ.integrable_comp_of_integrable (g := fun y : ℝ × ℝ => fT d (s + t.P * u y.1 y.2)) (intU hc.measurable (C := fT d (s + t.P)) fun z h1 h2 => ?_)
    rw [abs_of_nonneg (fT_nonneg _ _)]
    refine fT_mono d ?_
    have : u z.1 z.2 ≤ 1 := by
      have h1 := abs_le.1 h1; have h2 := abs_le.1 h2
      rcases hu with rfl | rfl | rfl | rfl <;> dsimp only <;> linarith
    nlinarith
  have im : ∀ s : ℝ, ∫ ω, fT d (s + t.P * u (φ ω).1 (φ ω).2) ∂μ = mT d t.P s := fun s => by
    rw [coord_int hφ hu (f := fun x => fT d (s + t.P * x)) ((fT_cont d).comp (by fun_prop)), mean_u1 hd hP']
  have iρ : Integrable (fun ω => pp (ρ ω - d)) μ := integrable_pp μ hρ d
  have E : (1 - p) * (t.m0 : ℝ) + p * t.m1 - t.o = S := by rw [hS, hS0, hS1]; ring
  rw [E] at hτ
  have i1 : ∫ ω, pp (ρ ω - d) ∂μ ≤ mT d t.P (S + t.e) := by
    rw [← im]
    refine integral_mono_ae iρ (iu _) (hτ.mono fun ω ⟨τ, h1, h2⟩ => ?_)
    beta_reduce; rw [h1]; exact fT_mono d (by linarith [(abs_le.1 h2).2])
  have i2 : mT d t.P (S - t.e) ≤ ∫ ω, pp (ρ ω - d) ∂μ := by
    rw [← im]
    refine integral_mono_ae (iu _) iρ (hτ.mono fun ω ⟨τ, h1, h2⟩ => ?_)
    beta_reduce; rw [h1]; exact fT_mono d (by linarith [(abs_le.1 h2).1])
  -- the chord
  obtain ⟨D, hD⟩ : ∃ D, D = max (max r.a0 r.a1 + 1 - d - (min r.a0 r.a1 - d)) (max r.b0 r.b1 + 1 - d - (min r.b0 r.b1 - d)) := ⟨_, rfl⟩
  have dd : ∀ {x y : ℝ} {m n : ℕ}, ((m : ℝ) ≤ √x ∧ √x ≤ m + 1) → ((n : ℝ) ≤ √y ∧ √y ≤ n + 1) → max m n + 1 - d - (min m n - d) ≤ D → |fT d y - fT d x| ≤ D := by
    intro x y m n h1 h2 h
    have l1 : (m : ℝ) ≤ max (m : ℝ) n := le_max_left _ _
    have l2 : (n : ℝ) ≤ max (m : ℝ) n := le_max_right _ _
    have l3 : min (m : ℝ) n ≤ m := min_le_left _ _
    have l4 : min (m : ℝ) n ≤ n := min_le_right _ _
    have h3 : pp (max (m : ℝ) n + 1 - d) - pp (min (m : ℝ) n - d) ≤ D := by
      refine le_trans ?_ (Nat.cast_le.2 h)
      rw [cast_tsub, cast_tsub, cast_tsub]; push_cast; exact le_pp _
    have x1 : fT d x ≤ pp (max (m : ℝ) n + 1 - d) := pp_mono (by linarith)
    have x2 : fT d y ≤ pp (max (m : ℝ) n + 1 - d) := pp_mono (by linarith)
    have x3 : pp (min (m : ℝ) n - d) ≤ fT d x := pp_mono (by linarith)
    have x4 : pp (min (m : ℝ) n - d) ≤ fT d y := pp_mono (by linarith)
    rw [abs_le]; constructor <;> linarith
  have ch := mT_chord hd hP' hp hvR (dd a0 a1 (hD ▸ le_max_left _ _)) (dd b0 b1 (hD ▸ le_max_right _ _))
  rw [← hS] at ch
  -- the nodes
  have sq0 : √(S0 - t.P) ≤ √(S0 + t.P) := Real.sqrt_le_sqrt (by linarith)
  have sq1 : √(S1 - t.P) ≤ √(S1 + t.P) := Real.sqrt_le_sqrt (by linarith)
  have hH0 : √(S0 + t.P) ≤ (r.hm : ℝ) + 1 := (Real.sqrt_le_sqrt (by linarith)).trans hm
  have hH1 : √(S1 + t.P) ≤ (r.hm : ℝ) + 1 := (Real.sqrt_le_sqrt (by linarith)).trans hm
  have w0 : |(tw0 t.P r d : ℝ) - mT d t.P S0| ≤ ((r.hm : ℝ) + 1) * X / t.P + 1 := by
    have h := node_err (d := d) hP a0 b0 sq0 hH0 k1
    have e : (rT d √(S0 + t.P) - rT d √(S0 - t.P)) / (6 * t.P) = mT d t.P S0 := by unfold mT gT'; field_simp; ring
    rw [e] at h; exact h
  have w1 : |(tw1 t.P r d : ℝ) - mT d t.P S1| ≤ ((r.hm : ℝ) + 1) * X / t.P + 1 := by
    have h := node_err (d := d) hP a1 b1 sq1 hH1 k2
    have e : (rT d √(S1 + t.P) - rT d √(S1 - t.P)) / (6 * t.P) = mT d t.P S1 := by unfold mT gT'; field_simp; ring
    rw [e] at h; exact h
  -- the sum
  have hc : (t.v : ℝ) * D / (4 * t.P) + t.e * (X - Y) / (2 * t.P) + 2 * (((r.hm : ℝ) + 1) * X / t.P) + 4 ≤ tch t.P t.v t.e r d := by
    simp only [tch, nmax_eq, nmin_eq, add', sub', mul']
    rw [← hD]
    have c1 := le_cdiv (t.v * D) (b := 4 * t.P) (by omega)
    have c2 := le_cdiv (t.e * (r.hm + 1 - d - (r.hl - d))) (b := 2 * t.P) (by omega)
    have c3 := le_cdiv (2 * (r.hm + 1) * (r.hm + 1 - d)) (b := t.P) hP
    have c4 : X - Y ≤ ((r.hm + 1 - d - (r.hl - d) : ℕ) : ℝ) := by rw [cast_tsub, cast_tsub, cast_tsub]; push_cast; exact le_pp _
    have c5 : (t.e : ℝ) * (X - Y) / (2 * t.P) ≤ t.e * ((r.hm + 1 - d - (r.hl - d) : ℕ) : ℝ) / (2 * t.P) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c4 he) (by positivity)
    have c6 : ((r.hm + 1 - d : ℕ) : ℝ) = X := by rw [cast_tsub]; push_cast; rfl
    rw [Nat.cast_mul, Nat.cast_mul] at c1 c2
    rw [Nat.cast_mul, Nat.cast_mul, c6] at c3
    have c7 : 2 * (((r.hm : ℝ) + 1) * X / t.P) = ((2 : ℕ) : ℝ) * ((r.hm + 1 : ℕ) : ℝ) * X / t.P := by push_cast; ring
    rw [c7]
    push_cast at c1 c2 c3 c5 ⊢
    linarith
  have w0 := abs_le.1 w0; have w1 := abs_le.1 w1; have ch := abs_le.1 ch
  have z1 := mul_le_mul_of_nonneg_left w0.1 q0
  have z2 := mul_le_mul_of_nonneg_left w0.2 q0
  have z3 := mul_le_mul_of_nonneg_left w1.1 hp.1
  have z4 := mul_le_mul_of_nonneg_left w1.2 hp.1
  have z5 : 0 ≤ ((r.hm : ℝ) + 1) * X / t.P := by have := pp_nonneg ((r.hm : ℝ) + 1 - d); positivity
  generalize ((r.hm : ℝ) + 1) * X / t.P = R at *
  rw [abs_le]; constructor <;> linarith
end SigmaFifteen.Num
