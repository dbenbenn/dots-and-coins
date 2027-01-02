import Solutions.Sigma14.PartG3
/-!
# The half-plane leaf of the machine
-/
set_option autoImplicit false
namespace SigmaFourteen.PartG
open MeasureTheory Set PartC1 PartC2 Check PartD

noncomputable section
set_option maxRecDepth 20000

variable {x0 w1 w2 : PQ} {V1 V2 : ℕ} {cs : List Cp} {c : Cp} {b : Bp} {s1 s2 r1 r2 z1 z2 h a0 a1 a2 : ℕ} {k : K3}

lemma twice {y x l w : PQ} : ip y (x + l - w) = 2 * ip y (x + l) - ip y (x + l + w) := by rw [ip_plus y (x + l) w, ip_minus]; ring

/-- the condition of one ray -/
lemma ray_af {y z : PQ} {S : ℝ} {N0 N1 N2 L0 L1 L2 S' : ℕ} {n0 n1 n2 l0 l1 l2 s t : ℝ} (hS : S = (S' : ℝ) / 2 ^ 40) (hz : nsq z ≤ af n0 n1 n2 s t) (hi : ip y z = af l0 l1 l2 s t)
    (e0 : (N0 : ℝ) = n0 * 2 ^ 80) (e1 : (N1 : ℝ) = n1 * 2 ^ 80) (e2 : (N2 : ℝ) = n2 * 2 ^ 80) (f0 : (L0 : ℝ) = l0 * 2 ^ 49) (f1 : (L1 : ℝ) = l1 * 2 ^ 49) (f2 : (L2 : ℝ) = l2 * 2 ^ 49) :
    (nsq z * S - 2 * ip y z) * 2 ^ 120 ≤ af (N0 * S' - L0 * 2 ^ 72) (N1 * S' - L1 * 2 ^ 72) (N2 * S' - L2 * 2 ^ 72) s t := by
  have : nsq z * S ≤ af n0 n1 n2 s t * S := mul_le_mul_of_nonneg_right hz (by rw [hS]; positivity)
  calc _ ≤ (af n0 n1 n2 s t * S - 2 * ip y z) * 2 ^ 120 := by gcongr
    _ = _ := by rw [hi, hS, e0, e1, e2, f0, f1, f2]; unfold af; ring

set_option maxHeartbeats 1000000 in
lemma leaf2 (hv : VOK V1 V2 s1 s2 r1 r2 z1 z2) (hB : BOK b x0 w1 w2) (hl : ∀ s t : ℝ, |s| + |t| ≤ 1 → Lst (pt x0 w1 w2 s t) (vr V1) (vr V2) cs) (hc : c ∈ cs) :
    Res x0 w1 w2 V1 V2 (lH b c V1 V2 s1 s2 r2 z1 z2 h a0 a1 a2 k) k a0 a1 a2 := by
  obtain ⟨_, _, -, -, -, -, -, l2, -, q2⟩ := hv.unit
  have zm1 : (z1 : ℝ) / 2 ^ 40 ≤ ((max z1 z2 : ℕ) : ℝ) / 2 ^ 40 := by gcongr; exact le_max_left _ _
  have zm2 : (z2 : ℝ) / 2 ^ 40 ≤ ((max z1 z2 : ℕ) : ℝ) / 2 ^ 40 := by gcongr; exact le_max_right _ _
  have hr0 : (0 : ℝ) ≤ (r2 : ℝ) / 2 ^ 40 := by positivity
  have hrz : (r2 : ℝ) / 2 ^ 40 ≤ ((max z1 z2 : ℕ) : ℝ) / 2 ^ 40 := (q2.trans l2).trans zm2
  have hsup : 0 ≤ (((max z1 z2 : ℕ) : ℝ) / 2 ^ 40) ^ 2 - ((r2 : ℝ) / 2 ^ 40) ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ hr0 hrz 2)
  have hs1 := hv.hs1
  have hs2 := hv.hs2
  have hr2 := hv.hr2
  rw [dV_eq] at hs1 hs2 hr2
  have S1 := Real.sqrt_le_iff.2 ⟨by positivity, hs1⟩
  have S2 := Real.sqrt_le_iff.2 ⟨by positivity, hs2⟩
  have big0 : (0 : ℝ) ≤ 3072 * 2 ^ 80 := by positivity
  rw [lH_eq, lH0_eq]
  split_ifs with hL
  swap; · exact .inl rfl
  obtain ⟨hL1, hL2⟩ := and2_iff.1 hL
  obtain ⟨l11, l12, l13, l14⟩ := and4_iff.1 hL1
  obtain ⟨l21, l22, l23, l24⟩ := and4_iff.1 hL2
  rw [Nat.ble_eq] at l11 l12 l13 l14 l21 l22 l23 l24
  rw [lH1_eq]
  split_ifs with hRR
  swap; · exact .inl rfl
  rw [Nat.ble_eq] at hRR
  rw [lH2_eq]
  clear hL hL1 hL2
  have ec : xr c.a c.b = cpv c := rfl
  obtain ⟨c1, c2, c3, c4⟩ := hB.corner (cpv c)
  have P11 := ln_pos l11
  have P12 := ln_pos l12
  have P13 := ln_pos l13
  have P14 := ln_pos l14
  have P21 := ln_pos l21
  have P22 := ln_pos l22
  have P23 := ln_pos l23
  have P24 := ln_pos l24
  have P10 := ln_real V1 b.p0 b.q0 c.a c.b
  have P20 := ln_real V2 b.p0 b.q0 c.a c.b
  have hN0 := nq_real b.p0 b.q0 c.a c.b
  have hN1 := nq_real b.p1 b.q1 c.a c.b
  have hN2 := nq_real b.p2 b.q2 c.a c.b
  have hN3 := nq_real b.p3 b.q3 c.a c.b
  have hN4 := nq_real b.p4 b.q4 c.a c.b
  rw [ec, hB.e0] at P10 P20 hN0
  rw [ec, c1] at P11 P21 hN1
  rw [ec, c2] at P12 P22 hN2
  rw [ec, c3, twice] at P13 P23
  rw [ec, c4, twice] at P14 P24
  rw [ec, c3, nsq_minus] at hN3
  rw [ec, c4, nsq_minus] at hN4
  rw [max_eq_left (by linarith [P11.1, P13.1])] at P10
  rw [max_eq_left (by linarith [P21.1, P23.1])] at P20
  replace P11 := P11.2
  replace P12 := P12.2
  replace P13 := P13.2
  replace P14 := P14.2
  replace P21 := P21.2
  replace P22 := P22.2
  replace P23 := P23.2
  replace P24 := P24.2
  have hN0' : ((nq (b.p0 + c.a) (b.q0 + c.b) + b.M : ℕ) : ℝ) = (nsq (x0 + cpv c) + (b.M : ℝ) / 2 ^ 80) * 2 ^ 80 := by
    rw [Nat.cast_add, hN0]; field_simp
  have w1n := nsq_plus (x0 + cpv c) w1
  have w2n := nsq_plus (x0 + cpv c) w2
  rw [hB.m1] at w1n hN3
  rw [hB.m2] at w2n hN4
  have R1 : ∀ s t : ℝ, |s| + |t| ≤ 1 → _ := fun s t hst => ray_af (S := (s1 : ℝ) / 2 ^ 40) (y := dV V1) rfl (nsq_af (x0 := x0) (l := cpv c) hB.m1 hB.m2 hst)
    (show ip (dV V1) _ = af (ip (dV V1) (x0 + cpv c)) (ip (dV V1) (x0 + cpv c + w1)) (ip (dV V1) (x0 + cpv c + w2)) s t by rw [ip_pt, ip_plus _ (x0 + cpv c) w1, ip_plus _ (x0 + cpv c) w2]; unfold af; ring)
    hN0' hN1 hN2 P10 P11 P12
  have R2 : ∀ s t : ℝ, |s| + |t| ≤ 1 → _ := fun s t hst => ray_af (S := (s2 : ℝ) / 2 ^ 40) (y := dV V2) rfl (nsq_af (x0 := x0) (l := cpv c) hB.m1 hB.m2 hst)
    (show ip (dV V2) _ = af (ip (dV V2) (x0 + cpv c)) (ip (dV V2) (x0 + cpv c + w1)) (ip (dV V2) (x0 + cpv c + w2)) s t by rw [ip_pt, ip_plus _ (x0 + cpv c) w1, ip_plus _ (x0 + cpv c) w2]; unfold af; ring)
    hN0' hN1 hN2 P20 P21 P22
  -- the relations of the corners
  have N3 : (nq (b.p3 + c.a) (b.q3 + c.b) : ℝ) = 2 * ((nq (b.p0 + c.a) (b.q0 + c.b) + b.M : ℕ) : ℝ) - nq (b.p1 + c.a) (b.q1 + c.b) := by
    rw [hN3, hN0', hN1, w1n]; ring
  have N4 : (nq (b.p4 + c.a) (b.q4 + c.b) : ℝ) = 2 * ((nq (b.p0 + c.a) (b.q0 + c.b) + b.M : ℕ) : ℝ) - nq (b.p2 + c.a) (b.q2 + c.b) := by
    rw [hN4, hN0', hN2, w2n]; ring
  have L13 : (ln V1 (b.p3 + c.a) (b.q3 + c.b) : ℝ) = 2 * ln V1 (b.p0 + c.a) (b.q0 + c.b) - ln V1 (b.p1 + c.a) (b.q1 + c.b) := by rw [P13, P10, P11]; ring
  have L14 : (ln V1 (b.p4 + c.a) (b.q4 + c.b) : ℝ) = 2 * ln V1 (b.p0 + c.a) (b.q0 + c.b) - ln V1 (b.p2 + c.a) (b.q2 + c.b) := by rw [P14, P10, P12]; ring
  have L23 : (ln V2 (b.p3 + c.a) (b.q3 + c.b) : ℝ) = 2 * ln V2 (b.p0 + c.a) (b.q0 + c.b) - ln V2 (b.p1 + c.a) (b.q1 + c.b) := by rw [P23, P20, P21]; ring
  have L24 : (ln V2 (b.p4 + c.a) (b.q4 + c.b) : ℝ) = 2 * ln V2 (b.p0 + c.a) (b.q0 + c.b) - ln V2 (b.p2 + c.a) (b.q2 + c.b) := by rw [P24, P20, P22]; ring
  clear P10 P11 P12 P13 P14 P20 P21 P22 P23 P24 hN0 hN1 hN2 hN3 hN4 w1n w2n l11 l12 l13 l14 l21 l22 l23 l24 c1 c2 c3 c4 ec hN0'
  have hD : ∀ s t, pt x0 w1 w2 s t + cpv c ∈ Cs (pt x0 w1 w2 s t) cs := fun s t => ⟨c, hc, rfl⟩
  generalize nq (b.p0 + c.a) (b.q0 + c.b) + b.M = N0 at *
  generalize nq (b.p1 + c.a) (b.q1 + c.b) = N1 at *
  generalize nq (b.p2 + c.a) (b.q2 + c.b) = N2 at *
  generalize nq (b.p3 + c.a) (b.q3 + c.b) = N3 at *
  generalize nq (b.p4 + c.a) (b.q4 + c.b) = N4 at *
  generalize ln V1 (b.p0 + c.a) (b.q0 + c.b) = L1 at *
  generalize ln V2 (b.p0 + c.a) (b.q0 + c.b) = L2 at *
  generalize ln V1 (b.p1 + c.a) (b.q1 + c.b) = L11 at *
  generalize ln V2 (b.p1 + c.a) (b.q1 + c.b) = L21 at *
  generalize ln V1 (b.p2 + c.a) (b.q2 + c.b) = L12 at *
  generalize ln V2 (b.p2 + c.a) (b.q2 + c.b) = L22 at *
  generalize ln V1 (b.p3 + c.a) (b.q3 + c.b) = L13 at *
  generalize ln V2 (b.p3 + c.a) (b.q3 + c.b) = L23 at *
  generalize ln V1 (b.p4 + c.a) (b.q4 + c.b) = L14 at *
  generalize ln V2 (b.p4 + c.a) (b.q4 + c.b) = L24 at *
  have hS : ((nmax z1 z2 * nmax z1 z2 - r2 * r2 : ℕ) : ℝ) = ((((max z1 z2 : ℕ) : ℝ) / 2 ^ 40) ^ 2 - ((r2 : ℝ) / 2 ^ 40) ^ 2) * 2 ^ 80 := by
    rw [nmax_eq]
    have : r2 ≤ max z1 z2 := by
      have := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ 40)).1 hrz
      exact_mod_cast this
    rw [Nat.cast_sub (Nat.mul_le_mul this this)]; push_cast; ring
  generalize nmax z1 z2 * nmax z1 z2 - r2 * r2 = S at *
  simp only [dV_eq] at R1 R2
  have HF := fun (D : Set PQ) K R G n e1 e2 e3 e4 e5 => half_fin (D := D) (K := K) (R := R) (G := G) (n := n) (vr_nonneg V1) (vr_lt hv.lt) (vr_le hv.le) hv.hz zm1 zm2 hr0 hr2 hsup
    S1 S2 N3 N4 L13 L14 L23 L24 e1 e2 e3 e4 e5
  replace HF := fun D => HF D _ _ _ _ rfl rfl hRR rfl rfl
  obtain ⟨t0, t1, t2⟩ := (HF ∅).1
  have fin := fun s t hst => (hl s t hst).SK_le.trans ((HF _).2 (hD s t) hst (R1 s t hst) (R2 s t hst))
  clear HF R1 R2 hD
  refine .inr ⟨h, _, _, _, _, _, _, rfl, fun s t hst => ?_, acc_step hv.lt (hv_real t0), acc_step hv.lt (hv_real t1), acc_step hv.lt (hv_real t2)⟩
  refine (mul_le_mul_of_nonneg_right (fin s t hst) big0).trans (le_of_eq ?_)
  rw [hS]
  unfold af hR vr; ring

end
end SigmaFourteen.PartG
