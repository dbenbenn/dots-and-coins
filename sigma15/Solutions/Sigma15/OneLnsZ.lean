import Solutions.Sigma15.OneModR
import Solutions.Sigma15.OneLineP
/-!
# The one-partner bound by arcs, part C: the affine model of the sine of the angle between two lattice points
-/
set_option autoImplicit false
open MeasureTheory SigmaFourteen Finset
namespace SigmaFifteen.One
open SigmaFifteen SigmaFifteen.OneArc

/-- inverse distance: `R₀/R = 1 + q/R₀ ± b²`, `= 1 ± b`, `b = ρ/(R₀ - ρ)` -/
theorem inv_exp {R₀ R ρ q : ℝ} (hρ : 0 ≤ ρ) (h0 : ρ < R₀) (hq : |q| ≤ ρ) (h1 : 0 ≤ R - R₀ + q) (h2 : R - R₀ + q ≤ ρ ^ 2 / (2 * (R₀ - ρ))) (h3 : |R - R₀| ≤ ρ) :
    |R₀ / R - 1| ≤ ρ / (R₀ - ρ) ∧ |R₀ / R - 1 - q / R₀| ≤ (ρ / (R₀ - ρ)) ^ 2 := by
  have a := abs_le.1 h3
  have q1 := abs_le.1 hq
  have D : 0 < R₀ - ρ := by linarith
  have Rp : 0 < R := by linarith
  have R0p : 0 < R₀ := by linarith
  have DR : R₀ - ρ ≤ R := by linarith
  constructor
  · rw [show R₀ / R - 1 = -(R - R₀) / R by field_simp; ring, abs_div, abs_neg, abs_of_pos Rp]
    exact div_le_div₀ hρ h3 D DR
  · set s := R - R₀ + q with hs
    have e : R₀ / R - 1 - q / R₀ = (q ^ 2 / R₀ - s * (1 + q / R₀)) / R := by
      have : R = R₀ - q + s := by rw [hs]; ring
      field_simp; rw [this]; ring
    have w0 : 0 ≤ 1 + q / R₀ := by
      have : -1 ≤ q / R₀ := by rw [le_div_iff₀ R0p]; linarith
      linarith
    have w1 : 1 + q / R₀ ≤ 2 := by
      have : q / R₀ ≤ 1 := by rw [div_le_iff₀ R0p]; linarith
      linarith
    have u1 : q ^ 2 / R₀ ≤ ρ ^ 2 / (R₀ - ρ) := div_le_div₀ (sq_nonneg _) (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq 2) D (by linarith)
    have u2 : s * (1 + q / R₀) ≤ ρ ^ 2 / (R₀ - ρ) := by
      have := mul_le_mul h2 w1 w0 (h1.trans h2)
      refine this.trans (le_of_eq ?_); field_simp
    have u3 : 0 ≤ s * (1 + q / R₀) := mul_nonneg h1 w0
    have u4 : 0 ≤ q ^ 2 / R₀ := by positivity
    rw [e, abs_div, abs_of_pos Rp, show (ρ / (R₀ - ρ)) ^ 2 = ρ ^ 2 / (R₀ - ρ) / (R₀ - ρ) by field_simp]
    exact div_le_div₀ (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩) D DR

/-- product of the two expansions; `Z₀ = c₀/(R₀ R₀')`, `Λ` the change of the numerator over `R₀ R₀'` -/
theorem prod_exp {Z₀ Λ u u' α α' b b' : ℝ} (hZ : 0 ≤ Z₀) (hb : 0 ≤ b) (h1 : |u - 1| ≤ b) (h2 : |u - 1 - α| ≤ b ^ 2) (h1' : |u' - 1| ≤ b') (h2' : |u' - 1 - α'| ≤ b' ^ 2) :
    |(Z₀ + Λ) * (u * u') - (Z₀ + (Λ + Z₀ * (α + α')))| ≤ Z₀ * (b ^ 2 + b' ^ 2 + b * b') + |Λ| * (b + b' + b * b') := by
  have p : |(u - 1) * (u' - 1)| ≤ b * b' := by rw [abs_mul]; exact mul_le_mul h1 h1' (abs_nonneg _) hb
  have a1 : |u * u' - 1 - α - α'| ≤ b ^ 2 + b' ^ 2 + b * b' := by
    rw [show u * u' - 1 - α - α' = ((u - 1 - α) + (u' - 1 - α')) + (u - 1) * (u' - 1) by ring]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h2 h2')) p)
  have a2 : |u * u' - 1| ≤ b + b' + b * b' := by
    rw [show u * u' - 1 = ((u - 1) + (u' - 1)) + (u - 1) * (u' - 1) by ring]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h1')) p)
  rw [show (Z₀ + Λ) * (u * u') - (Z₀ + (Λ + Z₀ * (α + α'))) = Z₀ * (u * u' - 1 - α - α') + Λ * (u * u' - 1) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hZ]; exact mul_le_mul_of_nonneg_left a1 hZ
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left a2 (abs_nonneg _)

/-- what is known about the distance of `ŷ` from a lattice point: `R ≤ 2^25 |l - ŷ| ≤ R + 2`, and its square -/
structure RadOK (N R : ℕ) (D : ℝ) : Prop where
  big : 2 ^ 24 ≤ R
  lo : (R : ℝ) ≤ 2 ^ 25 * √D
  hi : 2 ^ 25 * √D ≤ R + 2
  Nlo : (N : ℝ) ≤ 2 ^ 50 * D
  Nhi : 2 ^ 50 * D ≤ N + 4

theorem rad_ok {n : Node} (hn : NodeOK n) {L1 L2 nl : ℕ} (hnl : (nl : ℝ) = nsq (lOf L1 L2)) (hb : 2 ^ 24 ≤ isq (dist2 n L1 L2 nl)) :
    RadOK (dist2 n L1 L2 nl) (isq (dist2 n L1 L2 nl)) (nsq (lOf L1 L2 - n.cen)) := by
  rw [isq_ok] at hb ⊢
  have a := Nat.sqrt_le' (dist2 n L1 L2 nl)
  have b := Nat.lt_succ_sqrt' (dist2 n L1 L2 nl)
  have hpos : 0 < dist2 n L1 L2 nl := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h] at hb; norm_num at hb
  have e : ((dist2 n L1 L2 nl : ℕ) : ℝ) = 2 ^ 50 * nsq (lOf L1 L2 - n.cen) - (2 ^ 50 * nsq n.cen - n.m2) := by
    unfold dist2 at hpos ⊢
    rw [Nat.cast_sub (Nat.sub_pos_iff_lt.1 hpos).le]
    push_cast; rw [hnl]
    simp only [p50, nsq, lOf, Node.cen, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
  have m1 := hn.m2_le
  have m2 := hn.m2_ge
  rw [div_le_iff₀ (by norm_num)] at m1
  rw [le_div_iff₀ (by norm_num)] at m2
  have N1 : ((dist2 n L1 L2 nl : ℕ) : ℝ) ≤ 2 ^ 50 * nsq (lOf L1 L2 - n.cen) := by rw [e]; linarith
  have N2 : 2 ^ 50 * nsq (lOf L1 L2 - n.cen) ≤ ((dist2 n L1 L2 nl : ℕ) : ℝ) + 4 := by rw [e]; linarith
  generalize dist2 n L1 L2 nl = N at *
  have a' : ((Nat.sqrt N : ℕ) : ℝ) ^ 2 ≤ N := by exact_mod_cast a
  have b' : (N : ℝ) ≤ ((Nat.sqrt N : ℕ) + 1 : ℝ) ^ 2 := by exact_mod_cast b.le
  have r1 : (16777216 : ℝ) ≤ (Nat.sqrt N : ℕ) := by exact_mod_cast hb
  generalize Nat.sqrt N = R at *
  have q : (2 : ℝ) ^ 25 * √(nsq (lOf L1 L2 - n.cen)) = √(2 ^ 50 * nsq (lOf L1 L2 - n.cen)) := by
    rw [Real.sqrt_mul (by norm_num), show (2 : ℝ) ^ 50 = (2 ^ 25) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hb, ?_, ?_, N1, N2⟩
  · rw [q]; exact Real.le_sqrt_of_sq_le (a'.trans N1)
  · rw [q]; refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩; nlinarith

theorem fl_le' (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le
theorem dist_cast' (a b : ℕ) : (dist a b : ℝ) = |(a : ℝ) - b| := by
  unfold dist; split_ifs with h
  · have : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (by linarith)]
  · have : (b : ℝ) ≤ a := by exact_mod_cast (not_le.1 h).le
    rw [Nat.cast_sub (not_le.1 h).le, abs_of_nonneg (by linarith)]
theorem flg (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := (fl a b hb).le

/-- reciprocals of the distance -/
theorem RadOK.inv {N R : ℕ} {D : ℝ} (h : RadOK N R D) : 0 < √D ∧ 1 / √D ≤ ((p50 / R : ℕ) + 1 : ℝ) / 2 ^ 25 := by
  have r1 : (2 : ℝ) ^ 24 ≤ R := by exact_mod_cast h.big
  have r0 : (0 : ℝ) < R := lt_of_lt_of_le (by norm_num) r1
  have d0 : 0 < √D := by have := h.lo; have : 0 < 2 ^ 25 * √D := by linarith
                         exact pos_of_mul_pos_right this (by norm_num)
  refine ⟨d0, ?_⟩
  have := flg p50 R (by exact_mod_cast r0)
  refine le_trans ?_ (div_le_div_of_nonneg_right this (by norm_num))
  rw [div_div, div_le_div_iff₀ d0 (by positivity), show (p50 : ℝ) = 2 ^ 50 by norm_num [p50]]
  nlinarith [h.lo]

theorem RadOK.b {N R rho : ℕ} {D : ℝ} (h : RadOK N R D) (hr : rho ≤ 2 ^ 22) : (rho : ℝ) / 2 ^ 25 < √D ∧
    2 ^ 25 * ((rho / 2 ^ 25 : ℝ) / (√D - rho / 2 ^ 25)) ≤ ((rho * (p50 / (R - rho) + 1) / 33554432 + 1 : ℕ) : ℝ) := by
  have r1 : (16777216 : ℝ) ≤ R := by exact_mod_cast h.big
  have r2 : (rho : ℝ) ≤ 4194304 := by exact_mod_cast hr
  have lt : rho < R := by have := h.big; omega
  have pos : (0 : ℝ) < R - rho := by linarith
  have hlo := h.lo
  have d1 : 0 < √D - rho / 2 ^ 25 := by rw [sub_pos, div_lt_iff₀ (by norm_num)]; linarith
  refine ⟨by linarith, ?_⟩
  have a := flg p50 (R - rho) (by omega)
  rw [Nat.cast_sub lt.le, show (p50 : ℝ) = 2 ^ 50 by norm_num [p50]] at a
  have b := flg (rho * (p50 / (R - rho) + 1)) 33554432 (by norm_num)
  push_cast at b ⊢
  refine le_trans ?_ b
  have c := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg rho : (0 : ℝ) ≤ rho)
  refine le_trans ?_ (div_le_div_of_nonneg_right c (by norm_num))
  have d2 : 0 < 2 ^ 25 * √D - rho := by linarith
  have e : 2 ^ 25 * ((rho / 2 ^ 25 : ℝ) / (√D - rho / 2 ^ 25)) = rho * 2 ^ 25 / (2 ^ 25 * √D - rho) := by field_simp
  rw [e, mul_div_assoc', div_div, div_le_div_iff₀ d2 (by positivity)]
  have : (0 : ℝ) ≤ rho := Nat.cast_nonneg _
  nlinarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ 2 ^ 25 * √D - rho - (R - rho))]

theorem up {a b m : ℕ} (hm : 0 < m) {x y : ℝ} (hx : x ≤ a) (hy : y ≤ b) (y0 : 0 ≤ y) : x * y / m ≤ ((a * b / m + 1 : ℕ) : ℝ) := by
  have := flg (a * b) m hm
  push_cast at this ⊢
  exact (div_le_div_of_nonneg_right (mul_le_mul hx hy y0 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans this

theorem ip_two {d e : PQ} : |d.1 * e.1| + |3 * d.2 * e.2| ≤ (|d.1| + 3 * |d.2|) * (|e.1| + |e.2|) := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  nlinarith [mul_nonneg (abs_nonneg d.1) (abs_nonneg e.2), mul_nonneg (abs_nonneg d.2) (abs_nonneg e.1)]
theorem sum_le {d : PQ} : |d.1| + |3 * d.2| ≤ 2 * √(nsq d) := by
  rw [show 2 * √(nsq d) = √(2 ^ 2 * nsq d) by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
  apply Real.le_sqrt_of_sq_le
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  simp only [nsq]
  nlinarith [sq_nonneg (|d.1| - |d.2|), sq_abs d.1, sq_abs d.2]

/-- the center value: `Z = 2^30 √3 c / (|l - ŷ| |l' - ŷ|) ± eZ` -/
theorem cenZ {N R N' R' c : ℕ} {D D' : ℝ} (h : RadOK N R D) (h' : RadOK N' R' D') (hc : √3 * (c / 2 ^ 50) ≤ √D * √D') :
    |2 ^ 30 * (√3 * (c / 2 ^ 50) / (√D * √D')) - ((c * 1859775393 / (R * R') : ℕ) : ℝ)| ≤
      ((4 + 4 * (c * 1859775393 / (R * R')) / R + 4 * (c * 1859775393 / (R * R')) / R' : ℕ) : ℝ) := by
  have r1 : (16777216 : ℝ) ≤ R := by exact_mod_cast h.big
  have r1' : (16777216 : ℝ) ≤ R' := by exact_mod_cast h'.big
  have R0 : 0 < R := by have := h.big; omega
  have R0' : 0 < R' := by have := h'.big; omega
  have a0 := h.inv.1
  have a0' := h'.inv.1
  have s3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have s31 : (1859775393 : ℝ) / 2 ^ 30 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have s32 : √3 ≤ (1859775394 : ℝ) / 2 ^ 30 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have f := flg (c * 1859775393) (R * R') (Nat.mul_pos R0 R0')
  have f' := fl_le' (c * 1859775393) (R * R')
  set Z := c * 1859775393 / (R * R') with hZ
  have g1 := flg (4 * Z) R R0
  have g2 := flg (4 * Z) R' R0'
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have Z0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  push_cast at f f' g1 g2 ⊢
  set A := √D
  set A' := √D'
  have pA : 0 < A * A' := mul_pos a0 a0'
  have pR : (0 : ℝ) < R * R' := by positivity
  have lo : (R * R' : ℝ) ≤ 2 ^ 50 * (A * A') := by
    have := mul_le_mul h.lo h'.lo (Nat.cast_nonneg _) (by positivity)
    refine this.trans (le_of_eq ?_); ring
  have hi : 2 ^ 50 * (A * A') ≤ (R + 2) * (R' + 2) := by
    have := mul_le_mul h.hi h'.hi (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) this; ring
  have e : 2 ^ 30 * (√3 * (c / 2 ^ 50) / (A * A')) = 2 ^ 30 * √3 * c / (2 ^ 50 * (A * A')) := by field_simp
  rw [e]
  have k1 : (1859775393 : ℝ) ≤ 2 ^ 30 * √3 := by rw [div_le_iff₀ (by norm_num)] at s31; linarith
  have k2 : 2 ^ 30 * √3 ≤ (1859775394 : ℝ) := by rw [le_div_iff₀ (by norm_num)] at s32; linarith
  have cR : (c : ℝ) / (R * R') ≤ 1 := by
    rw [div_le_one pR]
    have a1 : √3 * c ≤ 2 ^ 50 * (A * A') := by
      have : √3 * (c / 2 ^ 50) * 2 ^ 50 = √3 * c := by field_simp
      linarith [mul_le_mul_of_nonneg_right hc (by norm_num : (0 : ℝ) ≤ 2 ^ 50)]
    have a2 : (1.5 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right a2 c0]
  rw [abs_le]; constructor
  · have x1 : Z * (1 - 2 / R - 2 / R') ≤ 2 ^ 30 * √3 * c / (2 ^ 50 * (A * A')) := by
      have y1 : (Z : ℝ) * (R * R') ≤ 2 ^ 30 * √3 * c := by
        rw [le_div_iff₀ pR] at f'; exact f'.trans (by nlinarith)
      rw [le_div_iff₀ (by positivity)]
      have y2 : (1 - 2 / R - 2 / R' : ℝ) * ((R + 2) * (R' + 2)) ≤ R * R' := by
        have : (1 - 2 / R - 2 / R' : ℝ) * ((R + 2) * (R' + 2)) = R * R' * ((1 - 2 / R - 2 / R') * ((1 + 2 / R) * (1 + 2 / R'))) := by field_simp
        rw [this]; refine mul_le_of_le_one_right pR.le ?_
        have u0 : (0 : ℝ) ≤ 2 / R := by positivity
        have u0' : (0 : ℝ) ≤ 2 / R' := by positivity
        generalize (2 / R : ℝ) = u at *
        generalize (2 / R' : ℝ) = u' at *
        nlinarith [mul_nonneg u0 u0', mul_nonneg (mul_nonneg u0 u0') (add_nonneg u0 u0')]
      have y3 : (0 : ℝ) ≤ 1 - 2 / R - 2 / R' := by
        have : (2 / R : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have : (2 / R' : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      calc Z * (1 - 2 / R - 2 / R') * (2 ^ 50 * (A * A')) ≤ Z * (1 - 2 / R - 2 / R') * ((R + 2) * (R' + 2)) := mul_le_mul_of_nonneg_left hi (mul_nonneg Z0 y3)
        _ = Z * ((1 - 2 / R - 2 / R') * ((R + 2) * (R' + 2))) := by ring
        _ ≤ Z * (R * R') := mul_le_mul_of_nonneg_left y2 Z0
        _ ≤ _ := y1
    have x2 : Z * (1 - 2 / R - 2 / R') = (Z : ℝ) - (4 * Z / R) / 2 - (4 * Z / R') / 2 := by ring
    have x3 : (0 : ℝ) ≤ 4 * Z / R := by positivity
    have x4 : (0 : ℝ) ≤ 4 * Z / R' := by positivity
    linarith
  · have x1 : 2 ^ 30 * √3 * c / (2 ^ 50 * (A * A')) ≤ 1859775394 * c / (R * R') := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right k2 c0) pR lo
    have x2 : 1859775394 * c / (R * R') = c * 1859775393 / (R * R') + (c : ℝ) / (R * R') := by ring
    have x3 : (0 : ℝ) ≤ ((4 * Z / R : ℕ) : ℝ) := Nat.cast_nonneg _
    have x4 : (0 : ℝ) ≤ ((4 * Z / R' : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

set_option maxHeartbeats 3000000 in
theorem zmodel_ok {n : Node} (hn : NodeOK n) {L1 L2 d1p d1m d2 N N' R R' : ℕ} {l' : PQ} (hl' : l' = lOf L1 L2 + ((d1p : ℝ) - d1m, (d2 : ℝ)))
    (hδ : d1p + d1m + d2 ≤ 2) (h : RadOK N R (nsq (lOf L1 L2 - n.cen))) (h' : RadOK N' R' (nsq (l' - n.cen))) :
    ∃ σ : ℝ, |σ| = 1 ∧ (let z := zmodel n L1 L2 d1p d1m d2 R R' (p50 / R) (p50 / R')
      MdlOK ⟨z.Z, z.V, z.Q, false, 0, z.gb, 0, 0⟩ n.box n.cen
        fun _ y => √3 * (σ * crs (lOf L1 L2) l' y) / (√(nsq (lOf L1 L2 - y)) * √(nsq (l' - y)))) := by
  set l := lOf L1 L2 with hl
  -- a sign that makes the cross product at the center positive
  obtain ⟨σ, hσ, hσc⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * crs l l' n.cen = |crs l l' n.cen| := by
    rcases le_total 0 (crs l l' n.cen) with h | h
    · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
  refine ⟨σ, hσ, ?_⟩
  have hl1 : l'.1 - l.1 = (d1p : ℝ) - d1m := by rw [hl']; simp
  have hl2 : l'.2 - l.2 = (d2 : ℝ) := by rw [hl']; simp
  obtain ⟨a0, ai⟩ := h.inv
  obtain ⟨a0', ai'⟩ := h'.inv
  obtain ⟨br, bb⟩ := h.b hn.rho_le
  obtain ⟨br', bb'⟩ := h'.b hn.rho_le
  -- the cross product at the center
  let p := (L1 * p50) * d2 + (256 * p50 + n.lam * n.wv) * d1p + (L2 * p50) * d1m
  let m := (256 * p50 + n.lam * 33554432) * d2 + (L2 * p50) * d1p + (256 * p50 + n.lam * n.wv) * d1m
  have hcr : ((dist p m : ℕ) : ℝ) / 2 ^ 50 = |crs l l' n.cen| := by
    rw [dist_cast', show crs l l' n.cen = ((p : ℝ) - m) / 2 ^ 50 by
      have : crs l l' n.cen = (l.1 - n.cen.1) * (l'.2 - l.2) - (l.2 - n.cen.2) * (l'.1 - l.1) := by unfold crs; ring
      rw [this, hl1, hl2, hl]
      simp only [p, m, p50, lOf, Node.cen]; push_cast; ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 50)]
  have hsin : √3 * |crs l l' n.cen| ≤ √(nsq (l - n.cen)) * √(nsq (l' - n.cen)) := by
    rw [← Real.sqrt_mul (PartA1.nsq_nonneg _), ← ip_sq_add_crs]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]; nlinarith [sq_nonneg (ip (l - n.cen) (l' - n.cen))]
  have cz := cenZ (c := dist p m) h h' (by rw [hcr]; exact hsin)
  rw [hcr] at cz
  unfold zmodel; dsimp only
  change |_ - ((dist p m * 1859775393 / (R * R') : ℕ) : ℝ)| ≤ _ at cz
  change MdlOK ⟨dist p m * 1859775393 / (R * R'), _, _, false, 0, _, 0, 0⟩ _ _ _
  set Z := dist p m * 1859775393 / (R * R') with hZ
  set eZ := 4 + 4 * Z / R + 4 * Z / R' with heZ
  set iR := p50 / R
  set iR' := p50 / R'
  set g := n.el * (dist (d2 * 33554432 + d1m * n.wv) (d1p * n.wv) + 1) / 33554432 + 1 + n.f * (d1p + d1m) with hg
  set rr := (iR + 5) * (iR' + 5) / 33554432 + 1 with hrr
  set V1 := (g * 1859775394 / 33554432 + 1) * rr / 33554432 + 1 with hV1
  set V2 := (Z + eZ) * (n.rho * (iR + iR' + 10) / 33554432 + 1) / 33554432 + 1 with hV2
  set b := n.rho * (p50 / (R - n.rho) + 1) / 33554432 + 1
  set b' := n.rho * (p50 / (R' - n.rho) + 1) / 33554432 + 1
  set q := (b * b + b' * b' + b * b') / 1048576 + 1 with hq
  set Q1 := (Z + eZ) * q / 1073741824 + 1 with hQ1
  set Q2 := (V1 + V2) * (32 * (b + b') + (b * b' / 1048576 + 1)) / 1073741824 + 1 with hQ2
  set d := l - n.cen with hd
  set d' := l' - n.cen with hd'
  set A := √(nsq d) with hA
  set A' := √(nsq d') with hA'
  set ρ : ℝ := n.rho / 2 ^ 25 with hρ
  have ρ0 : 0 ≤ ρ := by positivity
  set Z₀ : ℝ := √3 * |crs l l' n.cen| / (A * A') with hZ₀
  have Z00 : 0 ≤ Z₀ := by positivity
  have pA : 0 < A * A' := mul_pos a0 a0'
  have z1 : 2 ^ 30 * Z₀ ≤ ((Z + eZ : ℕ) : ℝ) := by push_cast; linarith [(abs_le.1 cz).2]
  have iA : 1 / A ≤ ((iR : ℝ) + 1) / 2 ^ 25 := ai
  have iA' : 1 / A' ≤ ((iR' : ℝ) + 1) / 2 ^ 25 := ai'
  have iA0 : 0 < 1 / A := by positivity
  have iA0' : 0 < 1 / A' := by positivity
  have hrr1 : 1 / A * (1 / A') ≤ rr / 2 ^ 25 := by
    have := up (a := iR + 5) (b := iR' + 5) (m := 33554432) (by norm_num) (x := 1 / A * 2 ^ 25) (y := 1 / A' * 2 ^ 25)
      (by push_cast; rw [le_div_iff₀ (by norm_num)] at iA; linarith) (by push_cast; rw [le_div_iff₀ (by norm_num)] at iA'; linarith) (by positivity)
    rw [← hrr] at this
    rw [le_div_iff₀ (by norm_num)]
    refine le_trans (le_of_eq ?_) this; push_cast; ring
  have s32 : √3 * 2 ^ 30 ≤ ((1859775394 : ℕ) : ℝ) := by
    have : √3 ≤ (1859775394 : ℝ) / 2 ^ 30 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    rw [le_div_iff₀ (by norm_num)] at this; push_cast; exact this
  have s3p : 0 ≤ √3 := Real.sqrt_nonneg 3
  -- the change of the cross product on the box
  have F1 : ∀ y ∈ n.box, |crs l l' y - crs l l' n.cen| * 2 ^ 25 ≤ g := by
    intro y hy
    obtain ⟨y1, y2⟩ := hy
    have e : crs l l' y - crs l l' n.cen = (y.1 - n.cen.1) * (((d1p : ℝ) - d1m) * (n.wv / 2 ^ 25) - d2) + ((d1p : ℝ) - d1m) * (y.2 - n.cen.2 - n.wv / 2 ^ 25 * (y.1 - n.cen.1)) := by
      rw [crs_affine, crs_affine, ← hl1, ← hl2]; ring
    have w1 : |((d1p : ℝ) - d1m) * (n.wv / 2 ^ 25) - d2| = ((dist (d2 * 33554432 + d1m * n.wv) (d1p * n.wv) : ℕ) : ℝ) / 2 ^ 25 := by
      rw [dist_cast', ← abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 25), ← abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 25), abs_sub_comm]
      congr 1; push_cast; ring
    have w2 : |(d1p : ℝ) - d1m| ≤ d1p + d1m := by
      have : (0 : ℝ) ≤ d1p := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ d1m := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    have u1 := up (a := n.el) (b := dist (d2 * 33554432 + d1m * n.wv) (d1p * n.wv) + 1) (m := 33554432) (by norm_num) (x := n.el) le_rfl
      (y := (dist (d2 * 33554432 + d1m * n.wv) (d1p * n.wv) : ℕ)) (by push_cast; linarith) (Nat.cast_nonneg _)
    rw [e, hg, Nat.cast_add]
    have t1 := mul_le_mul y1 (le_of_eq w1) (abs_nonneg _) (by positivity)
    have t2 := mul_le_mul w2 y2 (abs_nonneg _) (by positivity)
    rw [← abs_mul] at t1 t2
    refine (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add t1 t2)) (by norm_num)).trans ?_
    refine le_trans (le_of_eq ?_) (add_le_add u1 le_rfl); push_cast; ring
  have F2 : ∀ y ∈ n.box, 2 ^ 30 * |√3 * (σ * (crs l l' y - crs l l' n.cen)) / (A * A')| ≤ V1 := by
    intro y hy
    have f1 := F1 y hy
    have u1 := up (a := g) (b := 1859775394) (m := 33554432) (by norm_num) f1 s32 (by positivity)
    have u2 := up (m := 33554432) (by norm_num) u1 (by rw [le_div_iff₀ (by norm_num)] at hrr1; exact hrr1 : 1 / A * (1 / A') * 2 ^ 25 ≤ (rr : ℝ)) (by positivity)
    rw [← hV1] at u2
    refine le_trans (le_of_eq ?_) u2
    rw [abs_div, abs_mul, abs_mul, hσ, abs_of_nonneg s3p, abs_of_pos pA]; push_cast; field_simp; ring
  have F3 : 2 ^ 30 * (Z₀ * (ρ / A + ρ / A')) ≤ V2 := by
    have u1 := up (a := n.rho) (b := iR + iR' + 10) (m := 33554432) (by norm_num) (x := n.rho) le_rfl (y := (1 / A + 1 / A') * 2 ^ 25)
      (by push_cast; rw [le_div_iff₀ (by norm_num)] at iA iA'; linarith) (by positivity)
    have u2 := up (m := 33554432) (by norm_num) z1 u1 (by positivity)
    rw [← hV2] at u2
    refine le_trans (le_of_eq ?_) u2
    rw [hρ]; push_cast; field_simp; ring
  have F4 : 2 ^ 30 * (Z₀ * ((ρ / (A - ρ)) ^ 2 + (ρ / (A' - ρ)) ^ 2 + ρ / (A - ρ) * (ρ / (A' - ρ)))) ≤ Q1 := by
    have D : 0 < A - ρ := by linarith
    have D' : 0 < A' - ρ := by linarith
    have β0 : 0 ≤ ρ / (A - ρ) := by positivity
    have β0' : 0 ≤ ρ / (A' - ρ) := by positivity
    generalize ρ / (A - ρ) = β at *
    generalize ρ / (A' - ρ) = β' at *
    have u1 : 2 ^ 30 * (β ^ 2 + β' ^ 2 + β * β') ≤ q := by
      have := flg (b * b + b' * b' + b * b') 1048576 (by norm_num)
      rw [hq]; push_cast at this ⊢
      refine le_trans ?_ this
      have m1 := mul_le_mul bb bb (by positivity) (Nat.cast_nonneg _)
      have m2 := mul_le_mul bb' bb' (by positivity) (Nat.cast_nonneg _)
      have m3 := mul_le_mul bb bb' (by positivity) (Nat.cast_nonneg _)
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    have u2 := up (m := 1073741824) (by norm_num) z1 u1 (by positivity)
    rw [← hQ1] at u2
    refine le_trans (le_of_eq ?_) u2
    push_cast; ring
  have F5 : ∀ L : ℝ, 0 ≤ L → 2 ^ 30 * L ≤ V1 → 2 ^ 30 * (L * (ρ / (A - ρ) + ρ / (A' - ρ) + ρ / (A - ρ) * (ρ / (A' - ρ)))) ≤ Q2 := by
    intro L L0 hL
    have D : 0 < A - ρ := by linarith
    have D' : 0 < A' - ρ := by linarith
    have β0 : 0 ≤ ρ / (A - ρ) := by positivity
    have β0' : 0 ≤ ρ / (A' - ρ) := by positivity
    generalize ρ / (A - ρ) = β at *
    generalize ρ / (A' - ρ) = β' at *
    have u1 : 2 ^ 30 * (β + β' + β * β') ≤ ((32 * (b + b') + (b * b' / 1048576 + 1) : ℕ) : ℝ) := by
      have := flg (b * b') 1048576 (by norm_num)
      push_cast at this ⊢
      have m3 := mul_le_mul bb bb' (by positivity) (Nat.cast_nonneg _)
      have m4 : 2 ^ 30 * (β * β') ≤ (b * b' : ℝ) / 1048576 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith
    have hL' : 2 ^ 30 * L ≤ ((V1 + V2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg V2 : (0 : ℝ) ≤ V2)]
    have u2 := up (m := 1073741824) (by norm_num) hL' u1 (by positivity)
    rw [← hQ2] at u2
    refine le_trans (le_of_eq ?_) u2
    push_cast; ring
  have δ1 : |(d1p : ℝ) - d1m| + d2 ≤ 2 := by
    have : (d1p + d1m + d2 : ℝ) ≤ 2 := by exact_mod_cast hδ
    have : (0 : ℝ) ≤ d1p := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ d1m := Nat.cast_nonneg _
    have : |(d1p : ℝ) - d1m| ≤ d1p + d1m := by rw [abs_le]; constructor <;> linarith
    linarith
  have A2 : nsq d = A ^ 2 := (Real.sq_sqrt (PartA1.nsq_nonneg _)).symm
  have A2' : nsq d' = A' ^ 2 := (Real.sq_sqrt (PartA1.nsq_nonneg _)).symm
  refine ⟨⟨0, √3 * (σ * -d2) / (A * A') + Z₀ * (d.1 / A ^ 2 + d'.1 / A' ^ 2), √3 * (σ * ((d1p : ℝ) - d1m)) / (A * A') + Z₀ * (3 * d.2 / A ^ 2 + 3 * d'.2 / A' ^ 2),
    by simp [sgn], ?_, fun ε _ y hy => ?_⟩⟩
  · dsimp only
    have g1 : |√3 * (σ * -(d2 : ℝ)) / (A * A') + Z₀ * (d.1 / A ^ 2 + d'.1 / A' ^ 2)| ≤ √3 * d2 * (1 / A * (1 / A')) + Z₀ * (|d.1| / A ^ 2 + |d'.1| / A' ^ 2) := by
      refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
      · rw [abs_div, abs_mul, abs_mul, hσ, abs_neg, abs_of_nonneg s3p, abs_of_pos pA, abs_of_nonneg (Nat.cast_nonneg d2 : (0 : ℝ) ≤ d2)]; field_simp
      · rw [abs_mul, abs_of_nonneg Z00]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (le_of_eq ?_)) Z00
        rw [abs_div, abs_div, abs_of_pos (by positivity : 0 < A ^ 2), abs_of_pos (by positivity : 0 < A' ^ 2)]
    have g2 : |√3 * (σ * ((d1p : ℝ) - d1m)) / (A * A') + Z₀ * (3 * d.2 / A ^ 2 + 3 * d'.2 / A' ^ 2)| ≤
        √3 * |(d1p : ℝ) - d1m| * (1 / A * (1 / A')) + Z₀ * (|3 * d.2| / A ^ 2 + |3 * d'.2| / A' ^ 2) := by
      refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
      · rw [abs_div, abs_mul, abs_mul, hσ, abs_of_nonneg s3p, abs_of_pos pA]; field_simp
      · rw [abs_mul, abs_of_nonneg Z00]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (le_of_eq ?_)) Z00
        rw [abs_div, abs_div, abs_of_pos (by positivity : 0 < A ^ 2), abs_of_pos (by positivity : 0 < A' ^ 2)]
    have e1 : |d.1| / A ^ 2 + |3 * d.2| / A ^ 2 ≤ 2 * (1 / A) := by
      rw [← add_div, div_le_iff₀ (by positivity)]
      refine (sum_le (d := d)).trans (le_of_eq ?_); rw [← hA]; field_simp
    have e2 : |d'.1| / A' ^ 2 + |3 * d'.2| / A' ^ 2 ≤ 2 * (1 / A') := by
      rw [← add_div, div_le_iff₀ (by positivity)]
      refine (sum_le (d := d')).trans (le_of_eq ?_); rw [← hA']; field_simp
    have k1 : √3 * d2 * (1 / A * (1 / A')) + √3 * |(d1p : ℝ) - d1m| * (1 / A * (1 / A')) ≤ 4 * (rr / 2 ^ 25) := by
      have s2 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have : √3 * (|(d1p : ℝ) - d1m| + d2) ≤ 2 * 2 := mul_le_mul s2 δ1 (by positivity) (by norm_num)
      have := mul_le_mul this hrr1 (by positivity) (by norm_num)
      linarith
    have k2 : Z₀ * (2 * (1 / A) + 2 * (1 / A')) ≤ ((2 * (Z + eZ) * (iR + iR' + 10) / 1073741824 + 1 : ℕ) : ℝ) / 2 ^ 25 := by
      have u1 := up (a := 2 * (Z + eZ)) (b := iR + iR' + 10) (m := 1073741824) (by norm_num) (x := 2 * (2 ^ 30 * Z₀)) (y := (1 / A + 1 / A') * 2 ^ 25)
        (by push_cast at z1 ⊢; linarith) (by push_cast; rw [le_div_iff₀ (by norm_num)] at iA iA'; linarith) (by positivity)
      rw [le_div_iff₀ (by norm_num)]
      refine le_trans (le_of_eq ?_) u1; push_cast; ring
    have k3 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) Z00
    refine (add_le_add g1 g2).trans ?_
    refine le_trans ?_ (le_trans (add_le_add k1 k2) (le_of_eq ?_))
    · linarith
    · push_cast; ring
  · set η := y - n.cen with hη
    have hηρ : √(nsq η) ≤ ρ := hn.rho y hy
    have yd : l - y = d - η := by rw [hd, hη]; abel
    have yd' : l' - y = d' - η := by rw [hd', hη]; abel
    obtain ⟨x1, x2, x3⟩ := dist_exp hηρ br
    obtain ⟨x1', x2', x3'⟩ := dist_exp hηρ br'
    rw [← hA, ← yd] at x1 x2 x3
    rw [← hA', ← yd'] at x1' x2' x3'
    have q1 : |ip d η / A| ≤ ρ := by
      rw [abs_div, abs_of_pos a0, div_le_iff₀ a0]
      refine (ip_abs_le d η).trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hηρ a0.le
    have q1' : |ip d' η / A'| ≤ ρ := by
      rw [abs_div, abs_of_pos a0', div_le_iff₀ a0']
      refine (ip_abs_le d' η).trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hηρ a0'.le
    obtain ⟨v1, v2⟩ := inv_exp ρ0 br q1 x1 x2 x3
    obtain ⟨v1', v2'⟩ := inv_exp ρ0 br' q1' x1' x2' x3'
    have B0 : 0 < √(nsq (l - y)) := by linarith [(abs_le.1 x3).1]
    have B0' : 0 < √(nsq (l' - y)) := by linarith [(abs_le.1 x3').1]
    set B := √(nsq (l - y))
    set B' := √(nsq (l' - y))
    set Λ := √3 * (σ * (crs l l' y - crs l l' n.cen)) / (A * A') with hΛ
    have key := prod_exp (Λ := Λ) Z00 (div_nonneg ρ0 (by linarith)) v1 v2 v1' v2'
    have L : (√3 * (σ * -d2) / (A * A') + Z₀ * (d.1 / A ^ 2 + d'.1 / A' ^ 2)) * (y.1 - n.cen.1) +
        (√3 * (σ * ((d1p : ℝ) - d1m)) / (A * A') + Z₀ * (3 * d.2 / A ^ 2 + 3 * d'.2 / A' ^ 2)) * (y.2 - n.cen.2) = Λ + Z₀ * (ip d η / A / A + ip d' η / A' / A') := by
      have e : crs l l' y - crs l l' n.cen = -d2 * (y.1 - n.cen.1) + ((d1p : ℝ) - d1m) * (y.2 - n.cen.2) := by
        rw [crs_affine, crs_affine, ← hl1, ← hl2]; ring
      rw [hΛ, e]
      simp only [ip, hη, Prod.fst_sub, Prod.snd_sub]
      field_simp; ring
    have val : √3 * (σ * crs l l' y) / (B * B') = (Z₀ + Λ) * (A / B * (A' / B')) := by
      rw [hZ₀, ← hσc, hΛ]; field_simp; ring
    dsimp only
    rw [L, val]
    have f2 := F2 y hy
    rw [← hΛ] at f2
    constructor
    · rw [zero_mul, zero_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 30)]
      have w1 : |ip d η / A / A + ip d' η / A' / A'| ≤ ρ / A + ρ / A' := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_div, abs_of_pos a0]; exact div_le_div_of_nonneg_right q1 a0.le
        · rw [abs_div, abs_of_pos a0']; exact div_le_div_of_nonneg_right q1' a0'.le
      have w2 : |Λ + Z₀ * (ip d η / A / A + ip d' η / A' / A')| ≤ |Λ| + Z₀ * (ρ / A + ρ / A') := by
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_nonneg Z00]; exact mul_le_mul_of_nonneg_left w1 Z00
      refine (mul_le_mul_of_nonneg_left w2 (by norm_num)).trans ?_
      rw [mul_add]; push_cast; linarith
    · have f5 := F5 |Λ| (abs_nonneg _) f2
      have w := mul_le_mul_of_nonneg_left key (by norm_num : (0 : ℝ) ≤ 2 ^ 30)
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 30), ← abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 30)] at w
      have e : 2 ^ 30 * ((Z₀ + Λ) * (A / B * (A' / B'))) - (Z + (0 * ε + 2 ^ 30 * (Λ + Z₀ * (ip d η / A / A + ip d' η / A' / A')))) =
          2 ^ 30 * ((Z₀ + Λ) * (A / B * (A' / B')) - (Z₀ + (Λ + Z₀ * (ip d η / A / A + ip d' η / A' / A')))) + (2 ^ 30 * Z₀ - Z) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add w cz).trans ?_)
      push_cast at F4 f5 ⊢; linarith
end SigmaFifteen.One
