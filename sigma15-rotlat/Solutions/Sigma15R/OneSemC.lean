import Solutions.Sigma15R.OneSemB
/-! # One far partner: semantics of the program, part C (one partner, real values) -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen I64

/-- values at the vertices, interpolated: corners by `s₁, s₂`, ends by `u` -/
def ev8 (q : Q8 ℝ) (s1 s2 u : ℝ) : ℝ := lin (bil s1 s2 q.a0 q.b0 q.c0 q.d0) (bil s1 s2 q.a1 q.b1 q.c1 q.d1) u
def Q8.map {β γ : Type} (f : β → γ) (q : Q8 β) : Q8 γ := ⟨f q.a0, f q.b0, f q.c0, f q.d0, f q.a1, f q.b1, f q.c1, f q.d1⟩
def Q8.R {N : ℕ} (q : Q8 (I64 N)) : Q8 ℝ := q.map fun v => (v.z : ℝ)
def Q8.le (q q' : Q8 ℝ) : Prop := q.a0 ≤ q'.a0 ∧ q.b0 ≤ q'.b0 ∧ q.c0 ≤ q'.c0 ∧ q.d0 ≤ q'.d0 ∧ q.a1 ≤ q'.a1 ∧ q.b1 ≤ q'.b1 ∧ q.c1 ≤ q'.c1 ∧ q.d1 ≤ q'.d1
/-- the ends only -/
def Q8.ends (e0 e1 : ℝ) : Q8 ℝ := ⟨e0, e0, e0, e0, e1, e1, e1, e1⟩

def I3 (s1 s2 u : ℝ) : Prop := 0 ≤ s1 ∧ s1 ≤ 1 ∧ 0 ≤ s2 ∧ s2 ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1

theorem ev8_mono {q q' : Q8 ℝ} (h : q.le q') {s1 s2 u : ℝ} (hp : I3 s1 s2 u) : ev8 q s1 s2 u ≤ ev8 q' s1 s2 u := by
  obtain ⟨a, b, c, d, e, f, g, k⟩ := h; obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  unfold ev8 lin
  have := sub_nonneg.2 p6
  gcongr
  · exact bil_mono p1 p2 p3 p4 a b c d
  · exact bil_mono p1 p2 p3 p4 e f g k
theorem ev8_ends (e0 e1 s1 s2 u : ℝ) : ev8 (Q8.ends e0 e1) s1 s2 u = lin e0 e1 u := by
  unfold ev8 Q8.ends bil lin; ring
theorem ev8_le {q : Q8 ℝ} {M : ℝ} (h : q.le (Q8.ends M M)) {s1 s2 u : ℝ} (hp : I3 s1 s2 u) : ev8 q s1 s2 u ≤ M := by
  have := ev8_mono h hp; rw [ev8_ends] at this; unfold lin at this; linarith
theorem ge_ev8 {q : Q8 ℝ} {M : ℝ} (h : (Q8.ends M M).le q) {s1 s2 u : ℝ} (hp : I3 s1 s2 u) : M ≤ ev8 q s1 s2 u := by
  have := ev8_mono h hp; rw [ev8_ends] at this; unfold lin at this; linarith

/-- the point of a box (corners in units `2^-16`) -/
def cP (x0 x1 y0 y1 : ℤ) (s1 s2 : ℝ) : PQ := (((x0 : ℝ) + s1 * (x1 - x0)) / 65536, ((y0 : ℝ) + s2 * (y1 - y0)) / 65536)
/-- `2 (v, c)` with the integers of the ends -/
def aR (V1 V2 U1 U2 : ℤ) (u : ℝ) (c : PQ) : ℝ := ((1 - u) * (V1 * c.1 + V2 * c.2) + u * (U1 * c.1 + U2 * c.2)) / 1024
/-- `w` -/
def wU (n : Nd) (u : ℝ) : ℝ := 1 + 3 * tAt n u ^ 2

/-- **the facts about one partner** on the box `[x0, x1] × [y0, y1]` and the interval `n` -/
structure Geo where
  n : Nd
  x0 : ℤ
  x1 : ℤ
  y0 : ℤ
  y1 : ℤ
  V1 : ℤ
  V2 : ℤ
  U1 : ℤ
  U2 : ℤ
namespace Geo
variable (G : Geo)
def c (s1 s2 : ℝ) : PQ := cP G.x0 G.x1 G.y0 G.y1 s1 s2
def a (s1 s2 u : ℝ) : ℝ := aR G.V1 G.V2 G.U1 G.U2 u (G.c s1 s2)
/-- `M = 0` on the box and the interval -/
def Kill : Prop := ∀ s1 s2 u, I3 s1 s2 u → √(wU G.n u) * nsq (G.c s1 s2) < G.a s1 s2 u
/-- the partner does not make `M = 0` -/
def NoKill : Prop := ∀ s1 s2 u, I3 s1 s2 u → G.a s1 s2 u ≤ √(wU G.n u) * nsq (G.c s1 s2)
/-- the region of the partner begins beyond the bands -/
def Irr : Prop := ∀ s1 s2 u, I3 s1 s2 u → ∀ σ : ℝ, 0 < σ → 0 < nsq (G.c s1 s2) → nsq (G.c s1 s2) ≤ σ * G.a s1 s2 u → min ((1 + 3 / 36) / wU G.n u) 1 ≤ σ ^ 2
/-- lower bounds of the level where the region begins, units `2^-45` -/
def Rel (q : Q8 ℝ) : Prop := ∀ s1 s2 u, I3 s1 s2 u → ∀ σ : ℝ, 0 < σ → nsq (G.c s1 s2) ≤ σ * G.a s1 s2 u → ev8 q s1 s2 u / 2 ^ 45 ≤ σ ^ 2
/-- the values of `2 (v, c)` at the vertices, units `2^-26` -/
def aQ : Q8 ℝ := ⟨G.V1 * G.x0 + G.V2 * G.y0, G.V1 * G.x1 + G.V2 * G.y0, G.V1 * G.x0 + G.V2 * G.y1, G.V1 * G.x1 + G.V2 * G.y1,
  G.U1 * G.x0 + G.U2 * G.y0, G.U1 * G.x1 + G.U2 * G.y0, G.U1 * G.x0 + G.U2 * G.y1, G.U1 * G.x1 + G.U2 * G.y1⟩
theorem a_eq (s1 s2 u : ℝ) : G.a s1 s2 u = ev8 G.aQ s1 s2 u / 2 ^ 26 := by
  unfold a aR c cP ev8 aQ lin bil; ring

theorem neg_irr (h : G.aQ.le (Q8.ends 0 0)) : G.Irr := fun s1 s2 u hp σ hσ hN hle => by
  have : σ * G.a s1 s2 u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hσ.le (by
    have k := G.a_eq s1 s2 u; have k2 := ev8_le h hp; rw [k]; exact div_nonpos_of_nonpos_of_nonneg k2 (by norm_num))
  linarith

theorem _root_.SigmaFifteen.FarR.OneB.bil_lt {s t f00 f10 f01 f11 g00 g10 g01 g11 : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) (h1 : f00 < g00) (h2 : f10 < g10) (h3 : f01 < g01) (h4 : f11 < g11) :
    bil s t f00 f10 f01 f11 < bil s t g00 g10 g01 g11 := by
  have cv : ∀ {a b c d r : ℝ}, 0 ≤ r → r ≤ 1 → a < c → b < d → (1 - r) * a + r * b < (1 - r) * c + r * d := fun {a b c d r} r0 r1 h h' => by
    rcases le_total (c - a) (d - b) with k | k
    · nlinarith [mul_le_mul_of_nonneg_left k r0]
    · nlinarith [mul_le_mul_of_nonneg_left k (sub_nonneg.2 r1)]
  unfold bil; exact cv t0 t1 (cv s0 s1 h1 h2) (cv s0 s1 h3 h4)

/-- `|c|²` and the interpolation of its corner values -/
theorem nsq_c (s1 s2 : ℝ) : nsq (G.c s1 s2) = bil s1 s2 (nsq (cP G.x0 G.x1 G.y0 G.y1 0 0)) (nsq (cP G.x0 G.x1 G.y0 G.y1 1 0)) (nsq (cP G.x0 G.x1 G.y0 G.y1 0 1)) (nsq (cP G.x0 G.x1 G.y0 G.y1 1 1))
    - (((G.x1 : ℝ) - G.x0) ^ 2 * (s1 * (1 - s1)) + 3 * ((G.y1 : ℝ) - G.y0) ^ 2 * (s2 * (1 - s2))) / 2 ^ 32 := by
  unfold c cP nsq bil; ring

theorem tAt_mem {n : Nd} (hn : NdOK n) {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) : 0 ≤ tAt n u ∧ tAt n u ≤ (n.j1.z : ℝ) / 3072 := by
  have a : (0 : ℝ) ≤ n.j0.z := by exact_mod_cast hn.j0
  have b : (n.j0.z : ℝ) < n.j1.z := by exact_mod_cast hn.j01
  unfold tAt; constructor
  · exact div_nonneg (by nlinarith) (by norm_num)
  · rw [div_le_div_iff_of_pos_right (by norm_num)]; nlinarith
theorem sqrt_w_le {n : Nd} (hn : NdOK n) {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) : √(wU n u) ≤ (n.r1.z : ℝ) / 2 ^ 20 := by
  obtain ⟨t0, t1⟩ := tAt_mem hn u0 u1
  have r := hn.r1
  have r0 : (0 : ℝ) ≤ (n.r1.z : ℝ) / 2 ^ 20 := div_nonneg (by exact_mod_cast r.1) (by norm_num)
  refine Real.sqrt_le_iff.2 ⟨r0, le_trans ?_ r.2⟩
  unfold wU; nlinarith

theorem m0_kill (hn : NdOK G.n) (hx : G.x0 ≤ G.x1) (hy : G.y0 ≤ G.y1)
    (h : ∀ x ∈ [G.x0, G.x1], ∀ y ∈ [G.y0, G.y1], (G.n.r1.z * (x * x + 3 * (y * y)) < 67108864 * (G.V1 * x + G.V2 * y) ∧
      G.n.r1.z * (x * x + 3 * (y * y)) < 67108864 * (G.U1 * x + G.U2 * y))) : G.Kill := by
  intro s1 s2 u hp
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  set ρ : ℝ := (G.n.r1.z : ℝ) / 2 ^ 20
  have hr : 0 ≤ ρ := div_nonneg (by exact_mod_cast hn.r1.1) (by norm_num)
  -- at the ends
  have end_pos : ∀ (A B : ℤ), (∀ x ∈ [G.x0, G.x1], ∀ y ∈ [G.y0, G.y1], G.n.r1.z * (x * x + 3 * (y * y)) < 67108864 * (A * x + B * y)) →
      ρ * nsq (G.c s1 s2) < (A * (G.c s1 s2).1 + B * (G.c s1 s2).2) / 1024 := fun A B hAB => by
    have v : ∀ x ∈ [G.x0, G.x1], ∀ y ∈ [G.y0, G.y1], ρ * nsq ((x : ℝ) / 65536, (y : ℝ) / 65536) < ((A : ℝ) * (x / 65536) + B * (y / 65536)) / 1024 := fun x hx y hy => by
      have k := hAB x hx y hy
      have k' : (G.n.r1.z : ℝ) * (x * x + 3 * (y * y)) < 67108864 * (A * x + B * y) := by exact_mod_cast k
      unfold nsq; simp only [ρ]
      rw [show (G.n.r1.z : ℝ) / 2 ^ 20 * (((x : ℝ) / 65536) ^ 2 + 3 * ((y : ℝ) / 65536) ^ 2) = (G.n.r1.z : ℝ) * (x * x + 3 * (y * y)) / 2 ^ 52 by ring,
        show ((A : ℝ) * (x / 65536) + B * (y / 65536)) / 1024 = 67108864 * (A * x + B * y) / 2 ^ 52 by ring]
      exact div_lt_div_of_pos_right k' (by norm_num)
    have e := G.nsq_c s1 s2
    have q : 0 ≤ (((G.x1 : ℝ) - G.x0) ^ 2 * (s1 * (1 - s1)) + 3 * ((G.y1 : ℝ) - G.y0) ^ 2 * (s2 * (1 - s2))) / 2 ^ 32 := by
      have := sub_nonneg.2 p2; have := sub_nonneg.2 p4; positivity
    have lin_eq : (A * (G.c s1 s2).1 + B * (G.c s1 s2).2) / 1024 = bil s1 s2 ((A * (cP G.x0 G.x1 G.y0 G.y1 0 0).1 + B * (cP G.x0 G.x1 G.y0 G.y1 0 0).2) / 1024)
        ((A * (cP G.x0 G.x1 G.y0 G.y1 1 0).1 + B * (cP G.x0 G.x1 G.y0 G.y1 1 0).2) / 1024) ((A * (cP G.x0 G.x1 G.y0 G.y1 0 1).1 + B * (cP G.x0 G.x1 G.y0 G.y1 0 1).2) / 1024)
        ((A * (cP G.x0 G.x1 G.y0 G.y1 1 1).1 + B * (cP G.x0 G.x1 G.y0 G.y1 1 1).2) / 1024) := by unfold c cP bil; ring
    have c00 : cP G.x0 G.x1 G.y0 G.y1 0 0 = ((G.x0 : ℝ) / 65536, (G.y0 : ℝ) / 65536) := by unfold cP; simp
    have c10 : cP G.x0 G.x1 G.y0 G.y1 1 0 = ((G.x1 : ℝ) / 65536, (G.y0 : ℝ) / 65536) := by unfold cP; ext <;> simp
    have c01 : cP G.x0 G.x1 G.y0 G.y1 0 1 = ((G.x0 : ℝ) / 65536, (G.y1 : ℝ) / 65536) := by unfold cP; ext <;> simp
    have c11 : cP G.x0 G.x1 G.y0 G.y1 1 1 = ((G.x1 : ℝ) / 65536, (G.y1 : ℝ) / 65536) := by unfold cP; ext <;> simp
    rw [lin_eq, e, c00, c10, c01, c11]
    have lt := v G.x0 (by simp) G.y0 (by simp); have lt2 := v G.x1 (by simp) G.y0 (by simp); have lt3 := v G.x0 (by simp) G.y1 (by simp); have lt4 := v G.x1 (by simp) G.y1 (by simp)
    have b := bil_lt p1 p2 p3 p4 lt lt2 lt3 lt4
    have e2 : ∀ f00 f10 f01 f11 : ℝ, bil s1 s2 (ρ * f00) (ρ * f10) (ρ * f01) (ρ * f11) = ρ * bil s1 s2 f00 f10 f01 f11 := fun _ _ _ _ => by unfold bil; ring
    rw [e2] at b
    nlinarith [mul_nonneg hr q]
  have e0 := end_pos G.V1 G.V2 fun x hx y hy => (h x hx y hy).1
  have e1 := end_pos G.U1 G.U2 fun x hx y hy => (h x hx y hy).2
  have hw := sqrt_w_le hn p5 p6
  have hN : 0 ≤ nsq (G.c s1 s2) := nsq_nonneg' _
  have ha : G.a s1 s2 u = (1 - u) * ((G.V1 * (G.c s1 s2).1 + G.V2 * (G.c s1 s2).2) / 1024) + u * ((G.U1 * (G.c s1 s2).1 + G.U2 * (G.c s1 s2).2) / 1024) := by
    unfold a aR; ring
  rw [ha]
  calc √(wU G.n u) * nsq (G.c s1 s2) ≤ ρ * nsq (G.c s1 s2) := mul_le_mul_of_nonneg_right hw hN
    _ = (1 - u) * (ρ * nsq (G.c s1 s2)) + u * (ρ * nsq (G.c s1 s2)) := by ring
    _ < _ := by
      rcases eq_or_lt_of_le p6 with k | k
      · subst k; simp; linarith
      · have := sub_pos.2 k; nlinarith
end Geo
end SigmaFifteen.FarR.OneB
