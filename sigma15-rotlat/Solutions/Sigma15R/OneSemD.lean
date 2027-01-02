import Solutions.Sigma15R.OneSemC
import Solutions.Sigma15R.OneItf
/-! # One far partner: semantics of the program, part D (the lower bounds of one partner)

- `LSv`, `LTv`: the exact lower bounds at a vertex; `rel_LS`, `rel_LT`: they are lower bounds of `σ²`.
- `Irr2`: `Irr` without the condition `0 < |c|²`; `rel_e2`: lower bounds above the line `e₂` make the partner irrelevant.
- `rel_sure`: lower bounds above the line `t ≥ 1/w` exclude that the partner kills `M`. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen I64

theorem ev8_lin (q : Q8 ℝ) (s1 s2 u : ℝ) : ev8 q s1 s2 u = (1 - u) * bil s1 s2 q.a0 q.b0 q.c0 q.d0 + u * bil s1 s2 q.a1 q.b1 q.c1 q.d1 := rfl

/-- the vertices of a Geo as a function -/
def Q8.mk8 (f : ℤ → ℤ → ℤ → ℤ → ℝ) (G : Geo) : Q8 ℝ :=
  ⟨f G.x0 G.y0 G.V1 G.V2, f G.x1 G.y0 G.V1 G.V2, f G.x0 G.y1 G.V1 G.V2, f G.x1 G.y1 G.V1 G.V2,
   f G.x0 G.y0 G.U1 G.U2, f G.x1 G.y0 G.U1 G.U2, f G.x0 G.y1 G.U1 G.U2, f G.x1 G.y1 G.U1 G.U2⟩

/-- the lower bound at a vertex (standard scale), units `2^-45` -/
def LSv (Y1 Y2 W R : ℤ) (x y A B : ℤ) : ℝ := x * (65536 * Y1 - A * W) + y * (65536 * Y2 - B * W) - 32 * (R * R)
/-- the lower bound at a vertex (small scale), units `2^-39` -/
def LTv (Y1 Y2 W R : ℤ) (x y A B : ℤ) : ℝ := x * (8192 * Y1 - A * W) + y * (8192 * Y2 - B * W) - 2 * (R * R)

namespace Geo
variable (G : Geo)

/-- irrelevant, for all `c` -/
def Irr2 : Prop := ∀ s1 s2 u, I3 s1 s2 u → ∀ σ : ℝ, 0 < σ → nsq (G.c s1 s2) ≤ σ * G.a s1 s2 u → min ((1 + 3 / 36) / wU G.n u) 1 ≤ σ ^ 2

theorem rel_mono {q q' : Q8 ℝ} (h : G.Rel q') (hq : q.le q') : G.Rel q := fun s1 s2 u hp σ hσ hle =>
  le_trans (div_le_div_of_nonneg_right (ev8_mono hq hp) (by norm_num)) (h s1 s2 u hp σ hσ hle)

theorem rel_LS {Y1 Y2 W R : ℤ} (hR : 1 ≤ R) (hW : 1024 * (3 * (Y1 * Y1) + Y2 * Y2) ≤ 3 * W * R) : G.Rel (Q8.mk8 (LSv Y1 Y2 W R) G) := by
  intro s1 s2 u hp σ hσ hle
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hW' : (1024 : ℝ) * (3 * ((Y1 : ℝ) * Y1) + (Y2 : ℝ) * Y2) ≤ 3 * W * R := by exact_mod_cast hW
  have k := sig_lower (c := G.c s1 s2) (z := ((Y1 : ℝ) / 32768, (Y2 : ℝ) / (3 * 32768))) (W := (W : ℝ) / 2 ^ 20) (q := (R : ℝ) / 2 ^ 20) hσ hle (by positivity)
    (by unfold nsq; simp only; rw [div_mul_div_comm]; rw [div_pow, div_pow, le_div_iff₀ (by norm_num)]; field_simp; nlinarith)
  refine le_trans (le_of_eq ?_) k
  unfold Q8.mk8 LSv ev8 lin bil Geo.a aR Geo.c cP ip; simp only; ring

theorem rel_LT {Y1 Y2 W R : ℤ} (hR : 1 ≤ R) (hW : 512 * (3 * (Y1 * Y1) + Y2 * Y2) ≤ 3 * W * R) : G.Rel (Q8.mk8 (fun x y A B => 64 * LTv Y1 Y2 W R x y A B) G) := by
  intro s1 s2 u hp σ hσ hle
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hW' : (512 : ℝ) * (3 * ((Y1 : ℝ) * Y1) + (Y2 : ℝ) * Y2) ≤ 3 * W * R := by exact_mod_cast hW
  have k := sig_lower (c := G.c s1 s2) (z := ((Y1 : ℝ) / 4096, (Y2 : ℝ) / (3 * 4096))) (W := (W : ℝ) / 2 ^ 14) (q := (R : ℝ) / 2 ^ 19) hσ hle (by positivity)
    (by unfold nsq; simp only; rw [div_mul_div_comm]; rw [div_pow, div_pow, le_div_iff₀ (by norm_num)]; field_simp; nlinarith)
  refine le_trans (le_of_eq ?_) k
  unfold Q8.mk8 LTv ev8 lin bil Geo.a aR Geo.c cP ip; simp only; ring

theorem wU_pos (u : ℝ) : 0 < wU G.n u := by unfold wU; positivity

/-- lower bounds above the line `e₂` -/
theorem rel_e2 {q : Q8 ℝ} (hn : NdOK G.n) (h : G.Rel q) (he : (Q8.ends (G.n.e20.z : ℝ) G.n.e21.z).le q) : G.Irr2 := by
  intro s1 s2 u hp σ hσ hle
  have a := h s1 s2 u hp σ hσ hle
  have b := ev8_mono he hp
  rw [ev8_ends] at b
  have c := hn.e2 u hp.2.2.2.2.1 hp.2.2.2.2.2
  unfold wU; linarith [div_le_div_of_nonneg_right b (show (0 : ℝ) ≤ 2 ^ 45 by norm_num)]

theorem irr2_irr (h : G.Irr2) : G.Irr := fun s1 s2 u hp σ hσ _ hle => h s1 s2 u hp σ hσ hle

/-- lower bounds above the line `t` (above `1/w`): the partner does not kill `M` -/
theorem rel_sure {q : Q8 ℝ} (hn : NdOK G.n) (h : G.Rel q) (ht : (Q8.ends (G.n.t0.z : ℝ) G.n.t1.z).le q) : G.NoKill := by
  intro s1 s2 u hp
  have w0 := G.wU_pos u
  have lo : ∀ σ : ℝ, 0 < σ → nsq (G.c s1 s2) ≤ σ * G.a s1 s2 u → 1 / wU G.n u ≤ σ ^ 2 := fun σ hσ hle => by
    have a := h s1 s2 u hp σ hσ hle
    have b := ev8_mono ht hp
    rw [ev8_ends] at b
    have c := hn.t u hp.2.2.2.2.1 hp.2.2.2.2.2
    unfold wU; linarith [div_le_div_of_nonneg_right b (show (0 : ℝ) ≤ 2 ^ 45 by norm_num)]
  by_contra hk
  replace hk := not_le.1 hk
  have r0 : 0 < √(wU G.n u) := Real.sqrt_pos.2 w0
  have hr2 : √(wU G.n u) ^ 2 = wU G.n u := Real.sq_sqrt w0.le
  have N0 := nsq_nonneg' (G.c s1 s2)
  have a0 : 0 < G.a s1 s2 u := lt_of_le_of_lt (mul_nonneg r0.le N0) hk
  rcases eq_or_lt_of_le N0 with e | e
  · -- `|c|² = 0`: every `σ` would do
    have k := lo (1 / (2 * √(wU G.n u))) (by positivity) (by rw [← e]; positivity)
    rw [div_pow, mul_pow, hr2, one_pow, div_le_div_iff₀ w0 (by positivity)] at k
    linarith
  · have k := lo (nsq (G.c s1 s2) / G.a s1 s2 u) (div_pos e a0) (by rw [div_mul_cancel₀ _ a0.ne'])
    -- `σ ≥ 1/√w`, so `√w |c|² ≥ a`
    have k2 : 1 / √(wU G.n u) ≤ nsq (G.c s1 s2) / G.a s1 s2 u := by
      have : (1 / √(wU G.n u)) ^ 2 ≤ (nsq (G.c s1 s2) / G.a s1 s2 u) ^ 2 := by rwa [div_pow, hr2, one_pow]
      exact (pow_le_pow_iff_left₀ (by positivity) (div_pos e a0).le (by norm_num)).1 this
    rw [div_le_div_iff₀ r0 a0, one_mul] at k2
    linarith

/-- irrelevant partners do not kill `M` -/
theorem irr2_nokill (h : G.Irr2) : G.NoKill := by
  intro s1 s2 u hp
  have w0 := G.wU_pos u
  have hw : min ((1 + 3 / 36) / wU G.n u) 1 ≥ 1 / wU G.n u := by
    rw [ge_iff_le, le_min_iff]; constructor
    · exact div_le_div_of_nonneg_right (by norm_num) w0.le
    · rw [div_le_one w0]; unfold wU; nlinarith [sq_nonneg (tAt G.n u)]
  have lo : ∀ σ : ℝ, 0 < σ → nsq (G.c s1 s2) ≤ σ * G.a s1 s2 u → 1 / wU G.n u ≤ σ ^ 2 := fun σ hσ hle =>
    le_trans hw (h s1 s2 u hp σ hσ hle)
  by_contra hk
  replace hk := not_le.1 hk
  have r0 : 0 < √(wU G.n u) := Real.sqrt_pos.2 w0
  have hr2 : √(wU G.n u) ^ 2 = wU G.n u := Real.sq_sqrt w0.le
  have N0 := nsq_nonneg' (G.c s1 s2)
  have a0 : 0 < G.a s1 s2 u := lt_of_le_of_lt (mul_nonneg r0.le N0) hk
  rcases eq_or_lt_of_le N0 with e | e
  · have k := lo (1 / (2 * √(wU G.n u))) (by positivity) (by rw [← e]; positivity)
    rw [div_pow, mul_pow, hr2, one_pow, div_le_div_iff₀ w0 (by positivity)] at k
    linarith
  · have k := lo (nsq (G.c s1 s2) / G.a s1 s2 u) (div_pos e a0) (by rw [div_mul_cancel₀ _ a0.ne'])
    have k2 : 1 / √(wU G.n u) ≤ nsq (G.c s1 s2) / G.a s1 s2 u := by
      have : (1 / √(wU G.n u)) ^ 2 ≤ (nsq (G.c s1 s2) / G.a s1 s2 u) ^ 2 := by rwa [div_pow, hr2, one_pow]
      exact (pow_le_pow_iff_left₀ (by positivity) (div_pos e a0).le (by norm_num)).1 this
    rw [div_le_div_iff₀ r0 a0, one_mul] at k2
    linarith

/-- `(v, c) ≤ 0` at the vertices -/
theorem neg_irr2 (h : G.aQ.le (Q8.ends 0 0)) (hN : ∀ s1 s2, 0 ≤ s1 → s1 ≤ 1 → 0 ≤ s2 → s2 ≤ 1 → 0 < nsq (G.c s1 s2)) : G.Irr2 :=
  fun s1 s2 u hp σ hσ hle => G.neg_irr h s1 s2 u hp σ hσ (hN s1 s2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1) hle
/-- a partner irrelevant at a point does not kill `M` there, if `c ≠ 0` -/
theorem irr_pt_nokill {N a w : ℝ} (w1 : 1 ≤ w) (hN : 0 < N) (h : ∀ σ : ℝ, 0 < σ → N ≤ σ * a → min ((1 + 3 / 36) / w) 1 ≤ σ ^ 2) : a ≤ √w * N := by
  have w0 : 0 < w := by linarith
  have hw : min ((1 + 3 / 36) / w) 1 ≥ 1 / w := by
    rw [ge_iff_le, le_min_iff]; constructor
    · exact div_le_div_of_nonneg_right (by norm_num) w0.le
    · rw [div_le_one w0]; exact w1
  by_contra hk
  replace hk := not_le.1 hk
  have r0 : 0 < √w := Real.sqrt_pos.2 w0
  have hr2 : √w ^ 2 = w := Real.sq_sqrt w0.le
  have a0 : 0 < a := lt_of_le_of_lt (mul_nonneg r0.le hN.le) hk
  have k := le_trans hw (h (N / a) (div_pos hN a0) (by rw [div_mul_cancel₀ _ a0.ne']))
  have k2 : 1 / √w ≤ N / a := by
    have : (1 / √w) ^ 2 ≤ (N / a) ^ 2 := by rwa [div_pow, hr2, one_pow]
    exact (pow_le_pow_iff_left₀ (by positivity) (div_pos hN a0).le (by norm_num)).1 this
  rw [div_le_div_iff₀ r0 a0, one_mul] at k2
  linarith

theorem wU_ge (u : ℝ) : 1 ≤ wU G.n u := by unfold wU; nlinarith [sq_nonneg (tAt G.n u)]

/-- irrelevant partners do not kill `M` where `c ≠ 0` -/
theorem irr_nokill (h : G.Irr) {s1 s2 u : ℝ} (hp : I3 s1 s2 u) (hN : 0 < nsq (G.c s1 s2)) : G.a s1 s2 u ≤ √(wU G.n u) * nsq (G.c s1 s2) :=
  irr_pt_nokill (G.wU_ge u) hN fun σ hσ hle => h s1 s2 u hp σ hσ hN hle

/-- irrelevant at the points `Ok` of the box -/
def IrrOn (Ok : ℝ → ℝ → Prop) : Prop := ∀ s1 s2 u, I3 s1 s2 u → Ok s1 s2 → ∀ σ : ℝ, 0 < σ → 0 < nsq (G.c s1 s2) → nsq (G.c s1 s2) ≤ σ * G.a s1 s2 u → min ((1 + 3 / 36) / wU G.n u) 1 ≤ σ ^ 2
theorem irr_on (h : G.Irr) (Ok : ℝ → ℝ → Prop) : G.IrrOn Ok := fun s1 s2 u hp _ => h s1 s2 u hp
theorem irrOn_nokill {Ok : ℝ → ℝ → Prop} (h : G.IrrOn Ok) {s1 s2 u : ℝ} (hp : I3 s1 s2 u) (hok : Ok s1 s2) (hN : 0 < nsq (G.c s1 s2)) : G.a s1 s2 u ≤ √(wU G.n u) * nsq (G.c s1 s2) :=
  irr_pt_nokill (G.wU_ge u) hN fun σ hσ hle => h s1 s2 u hp hok σ hσ hN hle
end Geo
end SigmaFifteen.FarR.OneB
