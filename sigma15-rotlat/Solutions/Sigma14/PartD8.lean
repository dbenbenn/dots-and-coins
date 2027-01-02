import Solutions.Sigma14.PartD7
/-!
# The tangent leaf: a single copy
-/
set_option autoImplicit false
namespace SigmaFourteen.PartD
open MeasureTheory Set PartC1 PartC2 Check

noncomputable section
set_option maxRecDepth 20000

/-- the tangent inequality at the centre `z₀` -/
lemma tan_ineq {z z0 : PQ} {l1 l2 m1 m2 : ℝ} (h0 : 0 < nsq z0) (hl1 : 0 < l1) (hl2 : 0 < l2) (hm1 : 0 < m1) (hm2 : 0 < m2) :
    nsq z0 ^ 2 / (l1 * l2) * (4 * ip z z0 / nsq z0 - m1 / l1 - m2 / l2 - 1) ≤ nsq z ^ 2 / (m1 * m2) := by
  have hn := PartA1.nsq_nonneg z
  set s := √(nsq z / nsq z0) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = nsq z / nsq z0 := Real.sq_sqrt (by positivity)
  set p := m1 / l1 with hp
  set q := m2 / l2 with hq
  have pp : 0 < p := by positivity
  have qp : 0 < q := by positivity
  have h1 : ip z z0 / nsq z0 ≤ s := by
    refine le_of_sq_le_sq ?_ s0
    rw [s2, div_pow, div_le_div_iff₀ (by positivity) h0]
    have : ip z z0 ^ 2 ≤ nsq z * nsq z0 := by simp only [nsq, ip]; nlinarith [sq_nonneg (z.1 * z0.2 - z.2 * z0.1)]
    nlinarith
  have h2 : 4 * s - p - q - 1 ≤ s ^ 4 / (p * q) := by
    set m := (p + q) / 2 with hm
    have mp : 0 < m := by positivity
    have a : p * q ≤ m ^ 2 := by rw [hm]; nlinarith [sq_nonneg (p - q)]
    have b : s ^ 4 / m ^ 2 ≤ s ^ 4 / (p * q) := div_le_div_of_nonneg_left (by positivity) (by positivity) a
    refine le_trans ?_ b
    have c : ∀ t k : ℝ, t ^ 4 / k ^ 2 = (t ^ 2 / k) ^ 2 := fun t k => by rw [div_pow]; ring
    rw [c s m]
    have d : 2 * s ≤ s ^ 2 / m + m := by
      have : s ^ 2 / m + m - 2 * s = (s - m) ^ 2 / m := by field_simp; ring
      have : 0 ≤ (s - m) ^ 2 / m := by positivity
      linarith
    have : p + q = 2 * m := by rw [hm]; ring
    nlinarith [sq_nonneg (s ^ 2 / m - 1)]
  have e : nsq z ^ 2 / (m1 * m2) = nsq z0 ^ 2 / (l1 * l2) * (s ^ 4 / (p * q)) := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, s2, hp, hq]; field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h2) (by positivity)
  have : 4 * ip z z0 / nsq z0 = 4 * (ip z z0 / nsq z0) := by ring
  linarith

variable {P Q hu hw h0 du qd V1 V2 s1 s2 r1 r2 z1 z2 N T1 T2 W1 W2 L1 L2 : ℕ} {r α0 θ ρ : ℝ} {c : Cp}

/-- one position, one copy that is near on both rays -/
lemma tan_point {x : PQ} (h : VOK V1 V2 s1 s2 r1 r2 z1 z2) (hl : Lst x (vr V1) (vr V2) [c])
    (n1 : nsq (x + cpv c) + 2 ^ (-(29 : ℤ)) ≤ 2 * (z1 / 2 ^ 40) * ip (dV V1) (x + cpv c))
    (n2 : nsq (x + cpv c) + 2 ^ (-(29 : ℤ)) ≤ 2 * (z2 / 2 ^ 40) * ip (dV V2) (x + cpv c)) :
    0 < ip (dV V1) (x + cpv c) ∧ 0 < ip (dV V2) (x + cpv c) ∧ SK (vr V1) (vr V2) x ≤ (vr V2 - vr V1) / 2 *
      ((z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - nsq (x + cpv c) ^ 2 / (4 * (ip (dV V1) (x + cpv c) * ip (dV V2) (x + cpv c)))) := by
  set z := x + cpv c with hz
  have hn := PartA1.nsq_nonneg z
  have hp : (0 : ℝ) < 2 ^ (-(29 : ℤ)) := by positivity
  have pos : ∀ {Z V : ℕ}, nsq z + 2 ^ (-(29 : ℤ)) ≤ 2 * ((Z : ℝ) / 2 ^ 40) * ip (dV V) z → 0 < ip (dV V) z := by
    intro Z V hh
    by_contra hneg
    have : (0 : ℝ) ≤ (Z : ℝ) / 2 ^ 40 := by positivity
    nlinarith [mul_nonneg this (neg_nonneg.2 (not_lt.1 hneg))]
  have i1 := pos n1
  have i2 := pos n2
  refine ⟨i1, i2, ?_⟩
  have safe : ∀ {V : ℕ}, 0 < ip (dV V) z → Safe (Cs x [c]) (vr V) (nsq z / (2 * ip (dV V) z)) := by
    intro V hi
    have hz' : ∀ y ∈ Cs x [c], y = z := by rintro y ⟨d, hd, rfl⟩; rw [List.mem_singleton.1 hd]
    refine ⟨fun y hy => ?_, fun hy => ?_⟩
    · rw [hz' y hy, ← dV_eq]; refine le_of_eq ?_; field_simp
    · have := hz' 0 hy
      rw [← this] at hi; simp [ip] at hi
  have key := cellK_safe (vr_lt h.lt) h.hz (safe i1) (safe i2) (by positivity) (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; linarith) (by rw [div_le_iff₀ (by positivity)]; linarith)
  refine hl.SK_le.trans (key.trans (le_of_eq ?_))
  field_simp
  ring

set_option maxHeartbeats 1000000 in
/-- the pointwise bound in the coordinates of the box -/
lemma tan_box {x0 l y1 y2 x : PQ} {u w δ hw' : ℝ} (hd : Dec x0 u w δ x) (d0 : 0 ≤ δ) (d1 : δ ≤ 2 ^ (-(33 : ℤ)))
    (hy1 : nsq y1 ≤ 4 / 3) (hy2 : nsq y2 ≤ 4 / 3) (hw1 : |w| ≤ hw')
    (c1 : nsq (x0 + l) ≤ 2 * (11 / 10) * ip y1 (x0 + l)) (c2 : nsq (x0 + l) ≤ 2 * (11 / 10) * ip y2 (x0 + l)) (p0 : 0 < nsq (x0 + l))
    (i1 : 0 < ip y1 (x + l)) (i2 : 0 < ip y2 (x + l)) :
    nsq (x0 + l) * (nsq (x0 + l) * (ip y1 (x0 + l) * ip y2 (x0 + l)) -
        |4 * ip (x0 + l) x0 * (ip y1 (x0 + l) * ip y2 (x0 + l)) - nsq (x0 + l) * (ip y1 x0 * ip y2 (x0 + l) + ip y2 x0 * ip y1 (x0 + l))| * hw' - 2 ^ (-(25 : ℤ))) /
        (4 * (ip y1 (x0 + l) * ip y2 (x0 + l)) ^ 2) +
      u * (nsq (x0 + l) * (4 * ip (x0 + l) (Jv x0) * (ip y1 (x0 + l) * ip y2 (x0 + l)) -
        nsq (x0 + l) * (ip y1 (Jv x0) * ip y2 (x0 + l) + ip y2 (Jv x0) * ip y1 (x0 + l))) / (4 * (ip y1 (x0 + l) * ip y2 (x0 + l)) ^ 2)) ≤
      nsq (x + l) ^ 2 / (4 * (ip y1 (x + l) * ip y2 (x + l))) := by
  obtain ⟨ν, hx, hν⟩ := hd.ex
  set z0 := x0 + l with hz0
  have l1 : 0 < ip y1 z0 := by linarith
  have l2 : 0 < ip y2 z0 := by linarith
  -- sizes
  have cs : ∀ y : PQ, nsq y ≤ 4 / 3 → 0 < ip y z0 → nsq z0 ≤ 2 * (11 / 10) * ip y z0 → ip y z0 ≤ 3 := by
    intro y hy hi hc
    have : ip y z0 ^ 2 ≤ nsq y * nsq z0 := by simp only [nsq, ip]; nlinarith [sq_nonneg (y.1 * z0.2 - y.2 * z0.1)]
    have : ip y z0 ^ 2 ≤ 4 / 3 * (2 * (11 / 10) * ip y z0) := this.trans (mul_le_mul hy hc p0.le (by norm_num))
    nlinarith
  have m1 := cs y1 hy1 l1 c1
  have m2 := cs y2 hy2 l2 c2
  have hN : nsq z0 ≤ 33 / 5 := by linarith
  have n0 := abs_le.1 (ip_abs_le (a := z0) (b := ν) (s := 3) (by norm_num) d0 (by linarith) hν)
  have n1 := abs_le.1 (ip_abs_le (a := y1) (b := ν) (s := 6 / 5) (by norm_num) d0 (by linarith) hν)
  have n2 := abs_le.1 (ip_abs_le (a := y2) (b := ν) (s := 6 / 5) (by norm_num) d0 (by linarith) hν)
  have ex1 : ip y1 (x + l) = ip y1 z0 + u * ip y1 (Jv x0) + w * ip y1 x0 + ip y1 ν := by
    rw [hx, hz0]; simp only [ip, Jv, Prod.fst_add, Prod.snd_add]; ring
  have ex2 : ip y2 (x + l) = ip y2 z0 + u * ip y2 (Jv x0) + w * ip y2 x0 + ip y2 ν := by
    rw [hx, hz0]; simp only [ip, Jv, Prod.fst_add, Prod.snd_add]; ring
  have ex0 : ip (x + l) z0 = nsq z0 + u * ip z0 (Jv x0) + w * ip z0 x0 + ip z0 ν := by
    rw [hx, hz0]; simp only [ip, nsq, Jv, Prod.fst_add, Prod.snd_add]; ring
  have key := tan_ineq (z := x + l) p0 l1 l2 i1 i2
  rw [ex0] at key
  rw [show nsq (x + l) ^ 2 / (4 * (ip y1 (x + l) * ip y2 (x + l))) = nsq (x + l) ^ 2 / (ip y1 (x + l) * ip y2 (x + l)) / 4 by field_simp]
  refine le_trans ?_ (div_le_div_of_nonneg_right key (by norm_num))
  rw [ex1, ex2]
  generalize ip z0 ν = ν0 at *
  generalize ip y1 ν = ν1 at *
  generalize ip y2 ν = ν2 at *
  generalize ip y1 z0 = p at *
  generalize ip y2 z0 = q at *
  generalize nsq z0 = M at *
  generalize ip z0 (Jv x0) = t at *
  generalize ip z0 x0 = W at *
  generalize ip y1 (Jv x0) = A1 at *
  generalize ip y2 (Jv x0) = A2 at *
  generalize ip y1 x0 = E1 at *
  generalize ip y2 x0 = E2 at *
  set G := 4 * W * (p * q) - M * (E1 * q + E2 * p) with hG
  have e : M ^ 2 / (p * q) * (4 * (M + u * t + w * W + ν0) / M - (p + u * A1 + w * E1 + ν1) / p - (q + u * A2 + w * E2 + ν2) / q - 1) / 4 =
      M * (M * (p * q) + w * G + (4 * ν0 * (p * q) - M * (ν1 * q + ν2 * p))) / (4 * (p * q) ^ 2) +
      u * (M * (4 * t * (p * q) - M * (A1 * q + A2 * p)) / (4 * (p * q) ^ 2)) := by
    rw [hG]; field_simp; ring
  rw [e]
  have hwG : -(|G| * hw') ≤ w * G := by
    have : |w * G| ≤ |G| * hw' := by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)
    exact (abs_le.1 this).1
  have hpq : p * q ≤ 9 := by nlinarith
  have hpq0 : 0 < p * q := by positivity
  have err : -(2 : ℝ) ^ (-(25 : ℤ)) ≤ 4 * ν0 * (p * q) - M * (ν1 * q + ν2 * p) := by
    have t0 : -(27 * δ) ≤ ν0 * (p * q) := by nlinarith [mul_le_mul_of_nonneg_left hpq d0]
    have t1 : ν1 * q ≤ 18 / 5 * δ := by nlinarith
    have t2 : ν2 * p ≤ 18 / 5 * δ := by nlinarith
    have t3 : M * (ν1 * q + ν2 * p) ≤ 48 * δ := by
      have : M * (ν1 * q + ν2 * p) ≤ M * (36 / 5 * δ) := mul_le_mul_of_nonneg_left (by linarith) p0.le
      nlinarith
    have : (2 : ℝ) ^ (-(25 : ℤ)) = 256 * 2 ^ (-(33 : ℤ)) := by norm_num
    rw [this]; linarith
  refine add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ p0.le) (by positivity)) le_rfl
  linarith

/-- integer part -/
lemma vT2_eq (G L12 : ℕ) : vT2 hw z1 z2 N L12 G = z1 * z2 - N * (N * L12 - (G * hw / 2 ^ 40 + 1 + 2 ^ 153)) * 2 ^ 18 / (L12 * L12 * 4) := by
  have : vT2 hw z1 z2 N L12 G = z1 * z2 - Nat.shiftLeft (N * (N * L12 - (Nat.shiftRight (G * hw) 40 + 1 + Nat.shiftLeft 1 153))) 18 / (L12 * L12 * 4) := by
    unfold vT2; rfl
  rw [this]; simp only [shlE, shrE, one_mul]

lemma int_sin_zero (θ : ℝ) : ∫ φ in (-θ)..θ, Real.sin φ = 0 := by simp [integral_sin]

set_option maxHeartbeats 1000000 in
/-- **tangent leaf** -/
lemma leafT (h : VOK V1 V2 s1 s2 r1 r2 z1 z2) (hb : Bx P Q hu hw h0 du qd r α0 θ ρ)
    (hl : ∀ φ, |φ| ≤ θ → Lst (circ r (α0 + φ)) (vr V1) (vr V2) [c]) (hq : CQ P Q V1 V2 c.a c.b N T1 T2 W1 W2 L1 L2)
    (n1 : nearB P Q hu hw qd N T1 T2 W1 W2 L1 V1 z1 = true) (n2 : nearB P Q hu hw qd N T1 T2 W1 W2 L2 V2 z2 = true) {G : ℕ}
    (hG : (G : ℝ) = |4 * ip (xr P Q + xr c.a c.b) (xr P Q) * (ip (dV V1) (xr P Q + xr c.a c.b) * ip (dV V2) (xr P Q + xr c.a c.b)) -
      nsq (xr P Q + xr c.a c.b) * (ip (dV V1) (xr P Q) * ip (dV V2) (xr P Q + xr c.a c.b) + ip (dV V2) (xr P Q) * ip (dV V1) (xr P Q + xr c.a c.b))| * 2 ^ 178) :
    PartD.Q r (α0 - θ) (α0 + θ) (vr V1) (vr V2) ≤ θ * (vr V2 - vr V1) * ((vT2 hw z1 z2 N (L1 * L2) G : ℝ) / 2 ^ 80) := by
  have hv := vr_lt h.lt
  have hV1 := h.lt.le.trans h.le
  have g1 := nearB_real hq.N hq.T hq.W hq.L1 n1
  have g2 := nearB_real hq.N hq.T hq.W hq.L2 n2
  have hN := hq.N
  have hL1 := hq.L1
  have hL2 := hq.L2
  obtain ⟨δ, d0, d1, dd⟩ := hb.dec
  have npt : ∀ φ, |φ| ≤ θ → _ := fun φ hφ => tan_point h (hl φ hφ)
    (near_leaf (hb.inBox hφ) hq.N hq.T hq.W hq.L1 hV1 h.hz1 ((hl φ hφ).bd c (.head _)) n1)
    (near_leaf (hb.inBox hφ) hq.N hq.T hq.W hq.L2 h.le h.hz2 ((hl φ hφ).bd c (.head _)) n2)
  have hwn : (0 : ℝ) ≤ hw / 2 ^ 40 := by positivity
  have hun : (0 : ℝ) ≤ hu / 2 ^ 40 := by positivity
  have gg1 := GG_nonneg (xr P Q) (xr P Q + xr c.a c.b) (dV V1) (z1 / 2 ^ 40) hun hwn
  have gg2 := GG_nonneg (xr P Q) (xr P Q + xr c.a c.b) (dV V2) (z2 / 2 ^ 40) hun hwn
  change ∀ φ, |φ| ≤ θ → 0 < ip (dV V1) (circ r (α0 + φ) + xr c.a c.b) ∧ 0 < ip (dV V2) (circ r (α0 + φ) + xr c.a c.b) ∧ SK (vr V1) (vr V2) (circ r (α0 + φ)) ≤
    (vr V2 - vr V1) / 2 * ((z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - nsq (circ r (α0 + φ) + xr c.a c.b) ^ 2 /
      (4 * (ip (dV V1) (circ r (α0 + φ) + xr c.a c.b) * ip (dV V2) (circ r (α0 + φ) + xr c.a c.b)))) at npt
  have hnn := PartA1.nsq_nonneg (xr P Q + xr c.a c.b)
  have hqd : (0 : ℝ) ≤ qd / 2 ^ 89 := by positivity
  have h28 : (0 : ℝ) < 2 ^ (-(28 : ℤ)) := by positivity
  have hz10 : (0 : ℝ) ≤ z1 / 2 ^ 40 := by positivity
  have hz20 : (0 : ℝ) ≤ z2 / 2 ^ 40 := by positivity
  have l1 : 0 < ip (dV V1) (xr P Q + xr c.a c.b) := by
    by_contra hneg
    nlinarith [mul_nonneg hz10 (neg_nonneg.2 (not_lt.1 hneg))]
  have l2 : 0 < ip (dV V2) (xr P Q + xr c.a c.b) := by
    by_contra hneg
    nlinarith [mul_nonneg hz20 (neg_nonneg.2 (not_lt.1 hneg))]
  have c1 : nsq (xr P Q + xr c.a c.b) ≤ 2 * (11 / 10) * ip (dV V1) (xr P Q + xr c.a c.b) := by nlinarith [mul_le_mul_of_nonneg_right h.hz1 l1.le]
  have c2 : nsq (xr P Q + xr c.a c.b) ≤ 2 * (11 / 10) * ip (dV V2) (xr P Q + xr c.a c.b) := by nlinarith [mul_le_mul_of_nonneg_right h.hz2 l2.le]
  have p0 : 0 < nsq (xr P Q + xr c.a c.b) := by
    refine nsq_pos fun e => ?_
    rw [e] at l1; simp [ip] at l1
  rw [max_eq_left l1.le] at hL1
  rw [max_eq_left l2.le] at hL2
  rw [vT2_eq]
  have hcast := sub_cast_ge (z1 * z2) (N * (N * (L1 * L2) - (G * hw / 2 ^ 40 + 1 + 2 ^ 153)) * 2 ^ 18 / (L1 * L2 * (L1 * L2) * 4))
  have hθ := hb.pos
  have hv' : 0 ≤ vr V2 - vr V1 := by linarith
  have hL12 : ((L1 * L2 : ℕ) : ℝ) = ip (dV V1) (xr P Q + xr c.a c.b) * ip (dV V2) (xr P Q + xr c.a c.b) * 2 ^ 98 := by push_cast; rw [hL1, hL2]; ring
  set n := N * (L1 * L2) - (G * hw / 2 ^ 40 + 1 + 2 ^ 153) with hn
  have hdiv : ((N * n * 2 ^ 18 / (L1 * L2 * (L1 * L2) * 4) : ℕ) : ℝ) ≤ N * n * 2 ^ 18 / ((L1 * L2 : ℕ) * (L1 * L2 : ℕ) * 4) := by
    refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
  rcases Nat.eq_zero_or_pos n with hz | hnpos
  · -- nothing subtracted
    refine (Q_le_const hθ fun φ hφ => (npt φ hφ).2.2.trans (?_ : _ ≤ (vr V2 - vr V1) / 2 * ((z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40)))).trans ?_
    · refine mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (by linarith)
      have := (npt φ hφ).1; have := (npt φ hφ).2.1; positivity
    · rw [hz, mul_zero, zero_mul, Nat.zero_div, Nat.sub_zero]
      refine le_of_eq ?_; push_cast; ring
  · set z0 := xr P Q + xr c.a c.b with hz0
    set p := ip (dV V1) z0 with hp
    set q := ip (dV V2) z0 with hq'
    set M := nsq z0 with hM
    set β := M * (4 * ip z0 (Jv (xr P Q)) * (p * q) - M * (ip (dV V1) (Jv (xr P Q)) * q + ip (dV V2) (Jv (xr P Q)) * p)) / (4 * (p * q) ^ 2) with hβ
    set Gr := |4 * ip z0 (xr P Q) * (p * q) - M * (ip (dV V1) (xr P Q) * q + ip (dV V2) (xr P Q) * p)| with hGr
    set F := M * (M * (p * q) - Gr * (hw / 2 ^ 40) - 2 ^ (-(25 : ℤ))) / (4 * (p * q) ^ 2) with hF
    have pt : ∀ φ, |φ| ≤ θ → SK (vr V1) (vr V2) (circ r (α0 + φ)) ≤
        (vr V2 - vr V1) / 2 * ((z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - F - ρ * Real.sin (θ * (φ / θ)) / √3 * β) := by
      intro φ hφ
      obtain ⟨i1, i2, i3⟩ := npt φ hφ
      refine i3.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have := tan_box (dd φ hφ) d0 d1 (nsq_dV_le hV1) (nsq_dV_le h.le) (hb.w φ hφ) c1 c2 p0 i1 i2
      rw [mul_div_cancel₀ _ hθ.ne']
      linarith
    refine (Q_le_avg hθ (G := fun τ => (vr V2 - vr V1) / 2 * ((z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - F - ρ * Real.sin (θ * τ) / √3 * β)) (by fun_prop) pt).trans ?_
    have i0 : ∫ τ in (-1 : ℝ)..1, Real.sin (θ * τ) = 0 := by
      rw [intervalIntegral.integral_comp_mul_left (fun t => Real.sin t) hθ.ne']; simp [integral_sin]
    have ii : ∫ τ in (-1 : ℝ)..1, ((vr V2 - vr V1) / 2 * ((z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - F - ρ * Real.sin (θ * τ) / √3 * β)) =
        (vr V2 - vr V1) * ((z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - F) := by
      have e : ∀ τ : ℝ, (vr V2 - vr V1) / 2 * ((z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - F - ρ * Real.sin (θ * τ) / √3 * β) =
          (vr V2 - vr V1) / 2 * ((z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - F) - ((vr V2 - vr V1) / 2 * (ρ / √3 * β)) * Real.sin (θ * τ) := fun τ => by ring
      simp only [e]
      rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const, intervalIntegral.integral_const_mul, i0,
        smul_eq_mul]; ring
    rw [ii]
    -- the integers
    have hnr : (n : ℝ) ≤ (M * (p * q) - Gr * (hw / 2 ^ 40) - 2 ^ (-(25 : ℤ))) * 2 ^ 178 := by
      have hle : G * hw / 2 ^ 40 + 1 + 2 ^ 153 ≤ N * (L1 * L2) := by omega
      have f1 := div_succ_ge (G * hw) (2 ^ 40) (by positivity)
      have : (n : ℝ) = N * (L1 * L2 : ℕ) - (((G * hw / 2 ^ 40 + 1 : ℕ) : ℝ) + 2 ^ 153) := by
        rw [hn, Nat.cast_sub hle]; push_cast; ring
      rw [this, hN, hL12]
      push_cast at f1 ⊢
      rw [hG] at f1
      have e25 : (2 : ℝ) ^ (-(25 : ℤ)) * 2 ^ 178 = 2 ^ 153 := by norm_num
      have : (M * (p * q) - Gr * (hw / 2 ^ 40) - 2 ^ (-(25 : ℤ))) * 2 ^ 178 = M * 2 ^ 80 * (p * q * 2 ^ 98) - Gr * 2 ^ 178 * hw / 2 ^ 40 - 2 ^ 153 := by
        rw [← e25]; ring
      rw [this]; linarith
    have hF2 : (N : ℝ) * n * 2 ^ 18 / ((L1 * L2 : ℕ) * (L1 * L2 : ℕ) * 4) ≤ F * 2 ^ 80 := by
      have hpq : 0 < p * q := mul_pos l1 l2
      rw [hL12, hN, hF, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hnr (by positivity : (0 : ℝ) ≤ M * 2 ^ 98 * (4 * (p * q) ^ 2))
      calc _ = M * 2 ^ 98 * (4 * (p * q) ^ 2) * (n : ℝ) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have fin : (z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - F ≤ ((z1 * z2 - N * n * 2 ^ 18 / (L1 * L2 * (L1 * L2) * 4) : ℕ) : ℝ) / 2 ^ 80 := by
      rw [le_div_iff₀ (by positivity)]
      push_cast at hcast ⊢
      push_cast at hdiv hF2
      have : ((z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - F) * 2 ^ 80 = z1 * z2 - F * 2 ^ 80 := by ring
      rw [this]; linarith
    calc _ = θ * (vr V2 - vr V1) * ((z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - F) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left fin (by positivity)

end
end SigmaFourteen.PartD
