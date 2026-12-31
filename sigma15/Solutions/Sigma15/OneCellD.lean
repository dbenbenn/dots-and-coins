import Solutions.Sigma15.OneCellC
/-! # The one-partner bound by arcs: the program's answer for a cell bounds the one-partner term (from the statements of the parts) -/
set_option autoImplicit false
open MeasureTheory SigmaFourteen Finset
namespace SigmaFifteen.One
open SigmaFifteen SigmaFifteen.OneArc
noncomputable section

/-- **Densities that fit to bands `b` and quadratics `q`** -/
structure DensOK (L : ℕ) (b : ℕ → ℝ) (q : ℕ → Quad) (u v t : PQ → ℝ) : Prop where
  b0 : b 0 = 1
  mono : Monotone b
  last : 4 / 3 ≤ b L
  iu : IntegrableOn u HB
  iv : IntegrableOn v HB
  it : IntegrableOn t Hs
  hu : ∀ l < L, ∀ᵐ y, y ∈ HalfBand b l → (q l).aN ≤ u y
  hv : ∀ l < L, ∀ᵐ y, y ∈ HalfBand b l → v y ≤ (q l).aM
  ht : ∀ l < L, ∀ᵐ y, y ∈ HalfBand b l → t y ≤ (q l).cc
  u0 : ∀ y, 0 ≤ u y
  v0 : ∀ y, 0 ≤ v y
  v1 : ∀ y ∈ HB, nsq y < 1 → v y = 0

/-- parts B and C for a cell that does not begin at 0 -/
structure CellH (E : Env) (rc a : ℕ) : Prop where
  strip : StripZ E.s (rOf rc a)
  far : FarZ (mkCel rc a) (rOf rc a)
  N : ∀ (P : Par), P.T = E.T → P.C = mkCel rc a → ∀ i < 73, ∀ j < 73, let l := lat i j; One.far P.C (nsqL l.1 l.2) = false →
    HypN P l.1 l.2 (nsqL l.1 l.2) fun ε y => FN (rOf rc a ε) (ix i j) y
  L : ∀ (P : Par), P.T = E.T → P.C = mkCel rc a → ∀ i < 73, ∀ j < 73, ∀ p m q dd, ((p, m, q), dd) ∈ dN3 → One.far P.C (nsqL (lat i j).1 (lat i j).2) = false →
      One.far P.C (nsqL ((lat i j).1 + p - m) ((lat i j).2 + q)) = false →
      HypL P (lat i j).1 (lat i j).2 (nsqL (lat i j).1 (lat i j).2) ((lat i j).1 + p - m) ((lat i j).2 + q) (nsqL ((lat i j).1 + p - m) ((lat i j).2 + q)) p m q
        fun ε y => ovU (rOf rc a ε) (ix i j) (ix i j + dd) y
  M : ∀ (P : ParM), P.T = E.T → P.C = mkCel rc a → ∀ i < 73, ∀ j < 73, let l := lat i j; One.far P.C (nsqL l.1 l.2) = false →
    HypM P l.1 l.2 (nsqL l.1 l.2) fun ε p => ha * hf (rOf rc a ε) (lp (ix i j)) (dirw p.1)

theorem rOf_pos {rc a : ℕ} (h : 8 * a ≤ rc) (h0 : 0 < a) {ε : ℝ} (hε : ε ∈ I1) : 0 < rOf rc a ε := by
  have h1 : (8 : ℝ) * a ≤ rc := by exact_mod_cast h
  have h2 : (0 : ℝ) < a := by exact_mod_cast h0
  unfold rOf; have := hε.1; apply div_pos _ (by positivity); nlinarith
theorem rOf_le {rc a : ℕ} (h : rc + a ≤ 2013265920) {ε : ℝ} (hε : ε ∈ I1) : rOf rc a ε ≤ 60 := by
  have h1 : (rc : ℝ) + a ≤ 2013265920 := by exact_mod_cast h
  have h2 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  unfold rOf; have := hε.2; rw [div_le_iff₀ (by positivity)]; norm_num; nlinarith

/-- the arc of `0` in `M` -/
theorem zeroArc_ok {T : Tab} (hL : ∀ (M : Mdl) (S : Set PQ) (c : PQ) (x : ℝ → PQ → ℝ), MdlOK M S c x → ∀ dc, (loLine T M dc).1 ≠ 0 →
      AffLo S c dc (fun ε p => arcU (x ε p)) (loLine T M dc).1 (sgn M.neg (loLine T M dc).2) ∧ (loLine T M dc).2 ≤ (loLine T M dc).1)
    {rc a : ℕ} (h : (zeroM T (mkCel rc a)).1 ≠ 0) :
    (zeroM T (mkCel rc a)).2 ≤ (zeroM T (mkCel rc a)).1 ∧ ∀ ε ∈ I1, (zeroM T (mkCel rc a)).1 + sgn false (zeroM T (mkCel rc a)).2 * ε ≤ arcU (rOf rc a ε / 2) := by
  by_cases h1 : 33554432 < rc + a
  · have e : zeroM T (mkCel rc a) = (0, 0) := if_pos h1
    rw [e] at h; exact absurd rfl h
  have e : zeroM T (mkCel rc a) = loLine T ⟨rc * 16, a * 16, 0, false, a * 16, 0, 0, 0⟩ 0 := if_neg h1
  rw [e] at h ⊢
  have m : MdlOK ⟨rc * 16, a * 16, 0, false, a * 16, 0, 0, 0⟩ {(0 : PQ)} 0 (fun ε _ => rOf rc a ε / 2) := by
    refine ⟨(a * 16 : ℕ), 0, 0, by simp [sgn], by simp, fun ε hε p hp => ⟨?_, ?_⟩⟩
    · simp only [zero_mul, add_zero, mul_zero, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_le.2 hε)
    · unfold rOf; push_cast
      rw [show (2 : ℝ) ^ 30 * ((rc + a * ε) / 2 ^ 25 / 2) - (rc * 16 + (a * 16 * ε + 2 ^ 30 * (0 * (p.1 - (0 : PQ).1) + 0 * (p.2 - (0 : PQ).2)))) = 0 by ring]
      simp
  obtain ⟨⟨k, t, g₁, g₂, k1, k2⟩, k3⟩ := hL _ _ _ _ m 0 h
  refine ⟨k3, fun ε hε => ?_⟩
  have b1 := k1 ε hε 0 rfl
  have b2 := k2 0 0 (by simp) (by simp)
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, mul_zero, add_zero] at b1 b2
  have := (neg_abs_le ((t - sgn false (loLine T ⟨rc * 16, a * 16, 0, false, a * 16, 0, 0, 0⟩ 0).2) * ε))
  rw [abs_mul] at this
  have := mul_le_of_le_one_right (abs_nonneg (t - sgn false (loLine T ⟨rc * 16, a * 16, 0, false, a * 16, 0, 0, 0⟩ 0).2)) (abs_le.2 hε)
  linarith

variable {E : Env} {u v t : PQ → ℝ} {L : ℕ} {b : ℕ → ℝ} {q : ℕ → Quad}

/-- **A cell that does not begin at 0.** -/
theorem cell_pos (hE : EnvOK E u v t) (hD : DensOK L b q u v t) {rc a : ℕ} (h0 : 0 < a) (h8 : 8 * a ≤ rc) (h60 : rc + a ≤ 2013265920) (H : CellH E rc a)
    (hL : ∀ (M : Mdl) (S : Set PQ) (c : PQ) (x : ℝ → PQ → ℝ), MdlOK M S c x → ∀ dc, (loLine E.T M dc).1 ≠ 0 →
      AffLo S c dc (fun ε p => arcU (x ε p)) (loLine E.T M dc).1 (sgn M.neg (loLine E.T M dc).2) ∧ (loLine E.T M dc).2 ≤ (loLine E.T M dc).1)
    {τ : Tol} {A B : ℤ} (h : E.cell τ rc a = some (A, B)) {ε : ℝ} (hε : ε ∈ I1) :
    -(Sterm L b q (rOf rc a ε)) ≤ (A + B * ε) / 2 ^ 57 := by
  unfold Env.cell at h
  dsimp only at h
  have g : ¬ rc = a := by omega
  rw [if_neg g] at h
  split_ifs at h with g1 g2
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  set P0 : Par := ⟨E.T, E.t, mkCel rc a, τ.n, τ.l, E.lev⟩
  set P : Par := ⟨E.T, E.ts, mkCel rc a, τ.n, τ.l, E.levS⟩
  set PM : ParM := ⟨E.T, E.tm, mkCel rc a, τ.m⟩
  have n := N_ok hE hD.u0 hD.iu (ρ := rOf rc a) P0 P ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ H.strip H.far (H.N P0 rfl rfl) (H.N P rfl rfl) hε
  have l := L_ok hE hD.u0 hD.iu (ρ := rOf rc a) P ⟨rfl, rfl⟩ (H.L P rfl rfl) hε
  have m := M_ok hE hD.v0 hD.iv (ρ := rOf rc a) PM rfl (H.M PM rfl rfl) (fun ε hε => rOf_pos h8 h0 hε) (zeroArc_ok hL) hε
  have := total hD.b0 hD.mono hD.last q hD.iu hD.iv hD.it hD.hu hD.hv hD.ht hD.u0 hD.v0 hD.v1 (rOf_pos h8 h0 hε) (rOf_le h60 hε) n l m hE.cc
  refine this.trans (le_of_eq ?_)
  rw [← h.1, ← h.2]
  unfold Acc.val
  push_cast
  ring

/-- parts B and C for the cell from 0; the distance is fixed -/
structure CellZ (E : Env) (rc : ℕ) (r : ℝ) : Prop where
  strip : StripZ E.s fun _ => r
  far : FarZ (mkCel rc rc) fun _ => r
  Z : ∀ (P : Par), P.T = E.T → P.C = mkCel rc rc → ∀ i < 73, ∀ j < 73, let l := lat i j; One.far P.C (nsqL l.1 l.2) = false →
    HypZ P l.1 l.2 (nsqL l.1 l.2) fun _ y => FN r (ix i j) y

theorem z00 : ((0, 0) : ℤ × ℤ) ∈ F0 := by rw [mem_F0]; norm_num

/-- **The cell from 0.** -/
theorem cell_zero (hE : EnvOK E u v t) (hD : DensOK L b q u v t) {rc : ℕ} (h60 : rc + rc ≤ 2013265920) {ε : ℝ} (hε : ε ∈ I1) (hr : 0 < rOf rc rc ε)
    (H : CellZ E rc (rOf rc rc ε))
    (hL : ∀ (M : Mdl) (S : Set PQ) (c : PQ) (x : ℝ → PQ → ℝ), MdlOK M S c x → ∀ dc, (loLine E.T M dc).1 ≠ 0 →
      AffLo S c dc (fun ε p => arcU (x ε p)) (loLine E.T M dc).1 (sgn M.neg (loLine E.T M dc).2) ∧ (loLine E.T M dc).2 ≤ (loLine E.T M dc).1)
    {τ : Tol} {A B : ℤ} (h : E.cell τ rc rc = some (A, B)) :
    -(Sterm L b q (rOf rc rc ε)) ≤ (A + B * ε) / 2 ^ 57 := by
  set r := rOf rc rc ε
  unfold Env.cell at h
  simp only [if_true] at h
  split_ifs at h with g1
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  set P0 : Par := ⟨E.T, E.t, mkCel rc rc, τ.n, τ.l, E.lev⟩
  set P : Par := ⟨E.T, E.ts, mkCel rc rc, τ.n, τ.l, E.levS⟩
  have z0 : (0 : ℝ) ∈ I1 := by constructor <;> norm_num
  have n := Z_ok hE hD.u0 hD.iu (ρ := fun _ => r) P0 P ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ H.strip H.far (H.Z P0 rfl rfl) (H.Z P rfl rfl) z0
  have n' : ∀ S : Acc, S.val 0 = S.A := fun S => by unfold Acc.val; rw [mul_zero, add_zero]
  rw [n'] at n
  -- `M`: only `l = 0`
  have m : ((E.W0 * ((zeroM E.T (mkCel rc rc)).1 - (zeroM E.T (mkCel rc rc)).2) / 16777216 - 1 : ℕ) : ℝ) ≤ ∑ a ∈ F0, 2 ^ 26 * (∫ y in HB, v y * (ha * hf r (lp a) (Disks.dir y))) := by
    have nn : ∀ a, 0 ≤ (2 : ℝ) ^ 26 * (∫ y in HB, v y * (ha * hf r (lp a) (Disks.dir y))) := fun a =>
      mul_nonneg (by positivity) (integral_nonneg fun y => mul_nonneg (hD.v0 y) (mul_nonneg ha_pos.le (hf_mem _ _ _).1))
    refine le_trans ?_ (Finset.single_le_sum (fun a _ => nn a) (z00 : ((0, 0) : ℤ × ℤ) ∈ F0))
    by_cases hz : (zeroM E.T (mkCel rc rc)).1 = 0
    · rw [hz]; simp only [Nat.zero_sub, mul_zero, Nat.zero_div, Nat.cast_zero]; exact nn _
    obtain ⟨z1, z2⟩ := zeroArc_ok hL hz
    have z2 := z2 ε hε
    set V := (zeroM E.T (mkCel rc rc)).1
    set D := (zeroM E.T (mkCel rc rc)).2
    have c : ∫ y in HB, v y * (ha * hf r (lp (0, 0)) (Disks.dir y)) = (∫ y in HB, v y) * arcU (r / 2) := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun mHB fun y hy => ?_
      simp only [lp_zero, hf_dir_zero hy hr, arcU]
    rw [c]
    have e1 : ((V - D : ℕ) : ℝ) ≤ arcU (r / 2) := by
      rw [Nat.cast_sub z1]
      have d0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
      simp only [sgn, if_false, Bool.false_eq_true] at z2
      have := mul_le_of_le_one_right d0 hε.2; linarith only [this, z2]
    have e2 := (mul_le_mul_of_nonneg_right hE.W0 (Nat.cast_nonneg (V - D))).trans (mul_le_mul_of_nonneg_left e1 (integral_nonneg hD.v0))
    have e3 : ((E.W0 * (V - D) / 16777216 - 1 : ℕ) : ℝ) ≤ (E.W0 * (V - D) / 16777216 : ℕ) := Nat.cast_le.2 (Nat.sub_le _ _)
    have e4 := cfl_le (E.W0 * (V - D)) 16777216
    push_cast at e4
    have e5 : (2 : ℝ) ^ 26 * (E.W0 / 2 ^ 50 * ((V - D : ℕ) : ℝ)) = E.W0 * ((V - D : ℕ) : ℝ) / 16777216 := by ring
    linarith [mul_le_mul_of_nonneg_left e2 (show (0 : ℝ) ≤ 2 ^ 26 by positivity)]
  have l : (0 : ℝ) ≤ ∑ g ∈ G1, 2 ^ 26 * (∫ y in HB, u y * ovU r g.1 g.2 y) :=
    Finset.sum_nonneg fun g _ => mul_nonneg (by positivity) ((bdL (fun _ => r) _ _).int_nn hD.u0 _ 0)
  have := total hD.b0 hD.mono hD.last q hD.iu hD.iv hD.it hD.hu hD.hv hD.ht hD.u0 hD.v0 hD.v1 hr (rOf_le h60 hε) n l m hE.cc
  refine this.trans (le_of_eq ?_)
  rw [← h.1, ← h.2]
  unfold cellZsum
  push_cast
  ring
end
end SigmaFifteen.One
