import Solutions.Sigma15R.PpSl
import Solutions.Sigma15R.BesWR
/-! # Polynomial side: the affine form of `TP / 32` on a small cell, `tpTM_mem` -/
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace SigmaFifteen.FarR.Pair.Pp
open Finset SigmaFourteen SigmaFourteen.Rotlat
open SigmaFifteen.Bes (WD)

/-- the forms of the local variables -/
theorem mkD_ok {X : TM} {t : Fin 4 → ℝ} {f Y u : ℝ} {x0 k e : Int64} (h : X.Mem t f) (ho : X.ok = true) (hx : |vr x0| ≤ 1073741824) (hk : |vr k| ≤ 32) (hk0 : 0 ≤ vr k) (he : |vr e| ≤ 1)
    (hY : |Y - vr x0| ≤ vr e) (hu : 2 ^ 19 * u = vr k * (2 ^ 26 * f - Y)) (hd : (mkD X x0 k e).ok = true) : DvOK (mkD X x0 k e) t u := by
  have hb : ∀ z : SigmaFifteen.FarR.OneB.I64 BB, |vr z.v| ≤ 1073741824 := fun z => by
    have := z.h; unfold vr; rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast this
  have M := h ho; unfold TM.ev at M
  have M : |2 ^ 26 * f - (vr X.c.v + (vr X.l0.v * t 0 + vr X.l1.v * t 1 + vr X.l2.v * t 2 + vr X.l3.v * t 3))| ≤ vr X.r.v := M
  obtain ⟨a1, a2⟩ := vr_sub (hb X.c) hx (by norm_num)
  obtain ⟨b1, b2⟩ := vr_mul a2 hk (by norm_num)
  obtain ⟨l0, l0'⟩ := vr_mul (hb X.l0) hk (by norm_num)
  obtain ⟨l1, l1'⟩ := vr_mul (hb X.l1) hk (by norm_num)
  obtain ⟨l2, l2'⟩ := vr_mul (hb X.l2) hk (by norm_num)
  obtain ⟨l3, l3'⟩ := vr_mul (hb X.l3) hk (by norm_num)
  obtain ⟨r1, r2⟩ := vr_add (hb X.r) he (by norm_num)
  obtain ⟨r3, r4⟩ := vr_mul r2 hk (by norm_num)
  have n1 : ∀ {x : Int64}, |vr x| ≤ 1073741824 * 32 → vr (aa x) = |vr x| ∧ |vr (aa x)| ≤ 1073741824 * 32 := fun h => ⟨aa_v h (by norm_num), by rw [aa_v h (by norm_num), abs_abs]; exact h⟩
  obtain ⟨s1, s1'⟩ := vr_add (n1 l0').2 (n1 l1').2 (by norm_num)
  obtain ⟨s2, s2'⟩ := vr_add s1' (n1 l2').2 (by norm_num)
  obtain ⟨s3, s3'⟩ := vr_add s2' (n1 l3').2 (by norm_num)
  obtain ⟨s4, s4'⟩ := vr_add s3' r4 (by norm_num)
  have R0 : 0 ≤ vr (mkD X x0 k e).r := by
    show 0 ≤ vr ((X.r.v + e) * k); rw [r3, r1]
    exact mul_nonneg (add_nonneg ((abs_nonneg _).trans M) ((abs_nonneg _).trans hY)) hk0
  have S : vr (mkD X x0 k e).s = |vr (mkD X x0 k e).l0| + |vr (mkD X x0 k e).l1| + |vr (mkD X x0 k e).l2| + |vr (mkD X x0 k e).l3| + vr (mkD X x0 k e).r := by
    show vr (aa (X.l0.v * k) + aa (X.l1.v * k) + aa (X.l2.v * k) + aa (X.l3.v * k) + (X.r.v + e) * k) = _
    rw [s4, s3, s2, s1, (n1 l0').1, (n1 l1').1, (n1 l2').1, (n1 l3').1]; rfl
  have L : |vr (mkD X x0 k e).c| + vr (mkD X x0 k e).s ≤ 786432 := by
    unfold Dv.ok at hd; rw [decide_eq_true_iff, Int64.le_iff_toInt_le, show (786432 : Int64).toInt = 786432 by decide] at hd
    have ac := aa_v b2 (by norm_num)
    have := (vr_add (x := aa ((X.c.v - x0) * k)) (M := (1073741824 + 1073741824) * 32) (by rw [ac, abs_abs]; exact b2) s4' (by norm_num)).1
    have hd : vr (aa (mkD X x0 k e).c + (mkD X x0 k e).s) ≤ 786432 := by unfold vr; exact_mod_cast hd
    exact (this.trans (by rw [ac]; rfl)).symm.le.trans hd
  have q0 := abs_nonneg (vr (mkD X x0 k e).c); have q1 := abs_nonneg (vr (mkD X x0 k e).l0); have q2 := abs_nonneg (vr (mkD X x0 k e).l1)
  have q3 := abs_nonneg (vr (mkD X x0 k e).l2); have q4 := abs_nonneg (vr (mkD X x0 k e).l3)
  refine ⟨by unfold B19; linarith, by unfold B19; linarith, by unfold B19; linarith, by unfold B19; linarith, by unfold B19; rw [abs_of_nonneg R0]; linarith, R0, S, L, ?_⟩
  show |2 ^ 19 * u - (vr ((X.c.v - x0) * k) + (vr (X.l0.v * k) * t 0 + vr (X.l1.v * k) * t 1 + vr (X.l2.v * k) * t 2 + vr (X.l3.v * k) * t 3))| ≤ vr ((X.r.v + e) * k)
  rw [b1, a1, l0, l1, l2, l3, r3, r1, hu]
  rw [show vr k * (2 ^ 26 * f - Y) - ((vr X.c.v - vr x0) * vr k + (vr X.l0.v * vr k * t 0 + vr X.l1.v * vr k * t 1 + vr X.l2.v * vr k * t 2 + vr X.l3.v * vr k * t 3)) =
    ((2 ^ 26 * f - (vr X.c.v + (vr X.l0.v * t 0 + vr X.l1.v * t 1 + vr X.l2.v * t 2 + vr X.l3.v * t 3))) - (Y - vr x0)) * vr k by ring, abs_mul, abs_of_nonneg hk0]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add M hY)) hk0

/-- the data of the cell -/
theorem mkCl_ok {a b c : Dv} {t : Fin 4 → ℝ} {u v w : ℝ} (ht : Cube t) (ha : DvOK a t u) (hb : DvOK b t v) (hc : DvOK c t w) :
    ClOK (mkCl a b c) (u - vr a.c / 2 ^ 19) (v - vr b.c / 2 ^ 19) (w - vr c.c / 2 ^ 19) := by
  have V : ∀ {d : Dv} {u : ℝ}, DvOK d t u → VarOK d.c (aa d.c + d.s) (u - vr d.c / 2 ^ 19) := fun {d u} h => by
    obtain ⟨s0, s1, s2, c1⟩ := h.s0
    obtain ⟨-, d1, -⟩ := h.dl ht
    have ac := aa_v c1 (by norm_num)
    have e := (vr_add (x := aa d.c) (M := 786432) (by rw [ac, abs_abs]; exact c1) s2 (by norm_num)).1
    rw [ac] at e
    refine ⟨c1, by rw [e, abs_of_nonneg (by positivity)]; exact h.le, d1.trans (by rw [div_le_iff₀ (by positivity)]; exact s1.trans (by norm_num)), ?_⟩
    rw [e, add_div]
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) d1)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 19)]
  have D : ∀ {p q r : Dv} {x y z : ℝ}, DvOK p t x → DvOK q t y → DvOK r t z → DOK (tri3 p.s q.s r.s) ((x - vr p.c / 2 ^ 19) * (y - vr q.c / 2 ^ 19) * (z - vr r.c / 2 ^ 19)) := fun {p q r x y z} h1 h2 h3 => by
    obtain ⟨p0, p1, -⟩ := h1.s0; obtain ⟨q0, q1, -⟩ := h2.s0; obtain ⟨r0, r1, -⟩ := h3.s0
    obtain ⟨T1, T2⟩ := tri3_v p0 p1 q0 q1 r0 r1
    refine ⟨le_trans ?_ T1, T2⟩
    rw [abs_mul, abs_mul]
    have := mul_le_mul (mul_le_mul (h1.dl ht).2.1 (h2.dl ht).2.1 (abs_nonneg _) (by positivity)) (h3.dl ht).2.1 (abs_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 30)).trans (le_of_eq (by ring))
  have E : ∀ {T : Int64} {x y : ℝ}, DOK T x → x = y → DOK T y := fun h e => e ▸ h
  exact ⟨V ha, V hb, V hc, E (D ha ha ha) (by ring), E (D ha ha hb) (by ring), E (D ha hb hb) (by ring), E (D hb hb hb) (by ring), E (D ha ha hc) (by ring), D ha hb hc, E (D hb hb hc) (by ring), E (D ha hc hc) (by ring),
    E (D hb hc hc) (by ring), E (D hc hc hc) (by ring)⟩

/-- the shift by 7 -/
theorem sh7 {x : Int64} : |vr (x >>> 7) - vr x / 2 ^ 7| ≤ 1 := by
  obtain ⟨a, b⟩ := vr_shr x 7 (by norm_num)
  have a : vr (x >>> 7) ≤ vr x / 2 ^ 7 := a; have b : vr x / 2 ^ 7 < vr (x >>> 7) + 1 := b
  rw [abs_le]; constructor <;> linarith
theorem hf_v {x : Int64} {N : ℕ} (h : |vr x| ≤ N) : |vr (hf x)| ≤ N ∧ vr (hf x) ≤ vr x / 2 ∧ vr x / 2 ≤ vr (hf x) + 1 := by
  obtain ⟨a, b⟩ := vr_shr x 1 (by norm_num)
  have a : vr (hf x) ≤ vr x / 2 ^ 1 := a; have b : vr x / 2 ^ 1 < vr (hf x) + 1 := b
  rw [pow_one] at a b
  exact ⟨floor_abs (vr_int _) ⟨N, by push_cast; rfl⟩ a b (by rw [abs_div, abs_two]; linarith [abs_nonneg (vr x)]), a, b.le⟩

/-- the real estimate behind `pull` -/
theorem pull_real {F V G Q D : ℝ} {t : Fin 4 → ℝ} (ht : Cube t) {q0 q1 q2 q3 q01 q02 q03 q12 q13 q23 m0 m1 m2 m3 m01 m02 m03 m12 m13 m23 g0 g1 g2 g3 k0 k1 k2 k3 pr E : ℝ}
    (h0 : |F - (V + D)| ≤ pr) (h1 : |D - (G + Q)| ≤ E) (hG : G = g0 * t 0 + g1 * t 1 + g2 * t 2 + g3 * t 3)
    (hQ : Q = q0 * t 0 ^ 2 + q1 * t 1 ^ 2 + q2 * t 2 ^ 2 + q3 * t 3 ^ 2 + (q01 * (t 0 * t 1) + q02 * (t 0 * t 2) + q03 * (t 0 * t 3) + q12 * (t 1 * t 2) + q13 * (t 1 * t 3) + q23 * (t 2 * t 3)))
    (a0 : |m0 - q0| ≤ 12) (a1 : |m1 - q1| ≤ 12) (a2 : |m2 - q2| ≤ 12) (a3 : |m3 - q3| ≤ 12)
    (a01 : |m01 - q01| ≤ 24) (a02 : |m02 - q02| ≤ 24) (a03 : |m03 - q03| ≤ 24) (a12 : |m12 - q12| ≤ 24) (a13 : |m13 - q13| ≤ 24) (a23 : |m23 - q23| ≤ 24)
    (b0 : |k0 - g0| ≤ 3) (b1 : |k1 - g1| ≤ 3) (b2 : |k2 - g2| ≤ 3) (b3 : |k3 - g3| ≤ 3) :
    |F - (V + (m0 + m1 + m2 + m3) / 2 + (k0 * t 0 + k1 * t 1 + k2 * t 2 + k3 * t 3))| ≤ pr + E + (|m0| + |m1| + |m2| + |m3|) / 2 + (|m01| + |m02| + |m03| + |m12| + |m13| + |m23|) + 204 := by
  have s : ∀ i, |t i ^ 2| ≤ 1 := fun i => pw2 (ht i)
  have p : ∀ i j, |t i * t j| ≤ 1 := fun i j => mul1 (ht i) (ht j)
  have u : ∀ (m : ℝ) i j, |m * (t i * t j)| ≤ |m| := fun m i j => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (p i j)
  have A0 := abs_le.1 (ap_mul a0 (s 0)); have A1 := abs_le.1 (ap_mul a1 (s 1)); have A2 := abs_le.1 (ap_mul a2 (s 2)); have A3 := abs_le.1 (ap_mul a3 (s 3))
  have A01 := abs_le.1 (ap_mul a01 (p 0 1)); have A02 := abs_le.1 (ap_mul a02 (p 0 2)); have A03 := abs_le.1 (ap_mul a03 (p 0 3))
  have A12 := abs_le.1 (ap_mul a12 (p 1 2)); have A13 := abs_le.1 (ap_mul a13 (p 1 3)); have A23 := abs_le.1 (ap_mul a23 (p 2 3))
  have B0 := abs_le.1 (ap_mul b0 (ht 0)); have B1 := abs_le.1 (ap_mul b1 (ht 1)); have B2 := abs_le.1 (ap_mul b2 (ht 2)); have B3 := abs_le.1 (ap_mul b3 (ht 3))
  have S0 := abs_le.1 (sq_half (M := m0) (ht 0)); have S1 := abs_le.1 (sq_half (M := m1) (ht 1)); have S2 := abs_le.1 (sq_half (M := m2) (ht 2)); have S3 := abs_le.1 (sq_half (M := m3) (ht 3))
  have U01 := abs_le.1 (u m01 0 1); have U02 := abs_le.1 (u m02 0 2); have U03 := abs_le.1 (u m03 0 3); have U12 := abs_le.1 (u m12 1 2); have U13 := abs_le.1 (u m13 1 3); have U23 := abs_le.1 (u m23 2 3)
  have h0 := abs_le.1 h0; have h1 := abs_le.1 h1
  rw [hG, hQ] at h1
  rw [abs_le]
  constructor
  · linarith only [h0.1, h1.1, A0.1, A1.1, A2.1, A3.1, A01.1, A02.1, A03.1, A12.1, A13.1, A23.1, B0.1, B1.1, B2.1, B3.1, S0.1, S1.1, S2.1, S3.1, U01.1, U02.1, U03.1, U12.1, U13.1, U23.1]
  · linarith only [h0.2, h1.2, A0.2, A1.2, A2.2, A3.2, A01.2, A02.2, A03.2, A12.2, A13.2, A23.2, B0.2, B1.2, B2.2, B3.2, S0.2, S1.2, S2.2, S3.2, U01.2, U02.2, U03.2, U12.2, U13.2, U23.2]

set_option maxHeartbeats 1000000 in
theorem pull_mem {p : J3} {a b c : Dv} {P0 err : Int64} {T : TM} {t : Fin 4 → ℝ} {u v w F f : ℝ} (ht : Cube t) (ha : DvOK a t u) (hb : DvOK b t v) (hc : DvOK c t w)
    (hp : M3 p (u - vr a.c / 2 ^ 19) (v - vr b.c / 2 ^ 19) (w - vr c.c / 2 ^ 19) F) (h : pull p a b c P0 err = some T) (hP : |vr P0| ≤ 549755813888) (he : |vr err| ≤ 33554432)
    (hf' : |2 ^ 21 * f - (vr P0 / 2 ^ 9 + 2 ^ 21 * F)| ≤ vr err) : T.Mem t (f / 32) := by
  unfold pull at h; dsimp only at h
  split_ifs at h with k
  obtain ⟨q', hF⟩ := hp k.1
  have q : JB p := by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ := q'; exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩
  obtain rfl := Option.some.inj h
  intro _
  obtain ⟨-, sa, sa', ca⟩ := ha.s0; obtain ⟨-, sb, sb', cb⟩ := hb.s0; obtain ⟨-, sc, sc', cc⟩ := hc.s0
  obtain ⟨da1, da2, da3⟩ := ha.dl ht; obtain ⟨db1, db2, db3⟩ := hb.dl ht; obtain ⟨dc1, dc2, dc3⟩ := hc.dl ht
  have LC := lin_change (g1 := vr p.g1) (g2 := vr p.g2) (g3 := vr p.g3) (h11 := vr p.h11) (h12 := vr p.h12) (h13 := vr p.h13) (h22 := vr p.h22) (h23 := vr p.h23) (h33 := vr p.h33) da3 db3 dc3 da2 db2 dc2 da1 db1 dc1
  have RR := rr_ap q ⟨sa', ha.r⟩ ⟨sb', hb.r⟩ ⟨sc', hc.r⟩
  have Q0 := mq_ap q ha.l0 hb.l0 hc.l0; have Q1 := mq_ap q ha.l1 hb.l1 hc.l1; have Q2 := mq_ap q ha.l2 hb.l2 hc.l2; have Q3 := mq_ap q ha.l3 hb.l3 hc.l3
  have X01 := mx_ap q ha.l0 hb.l0 hc.l0 ha.l1 hb.l1 hc.l1; have X02 := mx_ap q ha.l0 hb.l0 hc.l0 ha.l2 hb.l2 hc.l2; have X03 := mx_ap q ha.l0 hb.l0 hc.l0 ha.l3 hb.l3 hc.l3
  have X12 := mx_ap q ha.l1 hb.l1 hc.l1 ha.l2 hb.l2 hc.l2; have X13 := mx_ap q ha.l1 hb.l1 hc.l1 ha.l3 hb.l3 hc.l3; have X23 := mx_ap q ha.l2 hb.l2 hc.l2 ha.l3 hb.l3 hc.l3
  have G0 := lg_ap q ha.l0 hb.l0 hc.l0; have G1 := lg_ap q ha.l1 hb.l1 hc.l1; have G2 := lg_ap q ha.l2 hb.l2 hc.l2; have G3 := lg_ap q ha.l3 hb.l3 hc.l3
  have E := pull_real (V := vr p.v) (F := 2 ^ 28 * F) ht (D := vr p.g1 * (u - vr a.c / 2 ^ 19) + vr p.g2 * (v - vr b.c / 2 ^ 19) + vr p.g3 * (w - vr c.c / 2 ^ 19) + (vr p.h11 * (u - vr a.c / 2 ^ 19) ^ 2 + vr p.h12 * ((u - vr a.c / 2 ^ 19) * (v - vr b.c / 2 ^ 19)) + vr p.h13 * ((u - vr a.c / 2 ^ 19) * (w - vr c.c / 2 ^ 19)) + vr p.h22 * (v - vr b.c / 2 ^ 19) ^ 2 + vr p.h23 * ((v - vr b.c / 2 ^ 19) * (w - vr c.c / 2 ^ 19)) + vr p.h33 * (w - vr c.c / 2 ^ 19) ^ 2))
    (by convert hF using 2; ring) (LC.trans (by have := (abs_le.1 RR.2).1; linarith : _ ≤ vr (rr p a b c) + 30)) (G := _) (Q := _) (by unfold Dv.A; ring) (by unfold Dv.A Qf Qx; ring)
    Q0.2 Q1.2 Q2.2 Q3.2 X01.2 X02.2 X03.2 X12.2 X13.2 X23.2 G0.2 G1.2 G2.2 G3.2
  -- the center
  obtain ⟨M1, M1'⟩ := vr_add Q0.1 Q1.1 (by norm_num)
  obtain ⟨M2, M2'⟩ := vr_add M1' Q2.1 (by norm_num)
  obtain ⟨M3, M3'⟩ := vr_add M2' Q3.1 (by norm_num)
  obtain ⟨H1, H2, H3⟩ := hf_v (N := 110000000000000) (M3'.trans (by norm_num))
  obtain ⟨C1, C1'⟩ := vr_add q.v H1 (by norm_num)
  have C2 := abs_le.1 (sh7 (x := p.v + hf (mq p a.l0 b.l0 c.l0 + mq p a.l1 b.l1 c.l1 + mq p a.l2 b.l2 c.l2 + mq p a.l3 b.l3 c.l3)))
  have C2' : |vr ((p.v + hf (mq p a.l0 b.l0 c.l0 + mq p a.l1 b.l1 c.l1 + mq p a.l2 b.l2 c.l2 + mq p a.l3 b.l3 c.l3)) >>> 7)| ≤ (1000000000000000 : ℕ) := by
    obtain ⟨x, y⟩ := vr_shr (p.v + hf (mq p a.l0 b.l0 c.l0 + mq p a.l1 b.l1 c.l1 + mq p a.l2 b.l2 c.l2 + mq p a.l3 b.l3 c.l3)) 7 (by norm_num)
    exact floor_abs (vr_int _) ⟨1000000000000000, by norm_num⟩ x y (by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 7), div_le_iff₀ (by positivity)]; exact C1'.trans (by norm_num))
  obtain ⟨Pa, Pb⟩ := vr_shr P0 9 (by norm_num)
  have Pa : vr (P0 >>> 9) ≤ vr P0 / 2 ^ 9 := Pa; have Pb : vr P0 / 2 ^ 9 < vr (P0 >>> 9) + 1 := Pb
  have Pc : |vr (P0 >>> 9)| ≤ 549755813888 := floor_abs (vr_int _) ⟨549755813888, by norm_num⟩ Pa Pb (by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 9), div_le_iff₀ (by positivity)]; exact hP.trans (by norm_num))
  obtain ⟨C3, -⟩ := vr_add C2' Pc (by norm_num)
  rw [C1] at C2
  rw [M3, M2, M1] at H2 H3
  -- the coefficients
  have K0 := abs_le.1 ((ap_mul (sh7 (x := lg p a.l0 b.l0 c.l0)) (ht 0))); have K1 := abs_le.1 ((ap_mul (sh7 (x := lg p a.l1 b.l1 c.l1)) (ht 1)))
  have K2 := abs_le.1 ((ap_mul (sh7 (x := lg p a.l2 b.l2 c.l2)) (ht 2))); have K3 := abs_le.1 ((ap_mul (sh7 (x := lg p a.l3 b.l3 c.l3)) (ht 3)))
  -- the remainder
  have A0 := Q0.aa (by norm_num); have A1 := Q1.aa (by norm_num); have A2 := Q2.aa (by norm_num); have A3 := Q3.aa (by norm_num)
  have B01 := X01.aa (by norm_num); have B02 := X02.aa (by norm_num); have B03 := X03.aa (by norm_num); have B12 := X12.aa (by norm_num); have B13 := X13.aa (by norm_num); have B23 := X23.aa (by norm_num)
  have SA := ((A0.add A1 (by norm_num)).add A2 (by norm_num)).add A3 (by norm_num)
  have SB := ((((B01.add B02 (by norm_num)).add B03 (by norm_num)).add B12 (by norm_num)).add B13 (by norm_num)).add B23 (by norm_num)
  obtain ⟨J1, J2, J3⟩ := hf_v (N := 110000000000000) (SA.1.trans (by norm_num))
  obtain ⟨R1, R1'⟩ := vr_add q.r RR.1 (by norm_num)
  obtain ⟨R2, R2'⟩ := vr_add R1' J1 (by norm_num)
  obtain ⟨R3, R3'⟩ := vr_add R2' SB.1 (by norm_num)
  have h240 : vr 240 = 240 := by unfold vr; rw [show (240 : Int64).toInt = 240 by decide]; norm_num
  have h8 : vr 8 = 8 := by unfold vr; rw [show (8 : Int64).toInt = 8 by decide]; norm_num
  obtain ⟨R4, R4'⟩ := vr_add (y := 240) (N := 240) R3' (by rw [h240]; norm_num) (by norm_num)
  obtain ⟨R5, R6⟩ := vr_shr _ 7 (by norm_num) |>.imp id id
  have R7 := floor_abs (N := 1000000000000000) (vr_int _) ⟨1000000000000000, by norm_num⟩ R5 R6 (by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 7), div_le_iff₀ (by positivity)]; exact R4'.trans (by norm_num))
  obtain ⟨R8, R8'⟩ := vr_add (y := 8) (N := 8) R7 (by rw [h8]; norm_num) (by norm_num)
  obtain ⟨R9, -⟩ := vr_add R8' he (by norm_num)
  rw [R4, R3, R2, R1, h240] at R6
  rw [R8, h8] at R9
  have SA2 := (abs_le.1 SA.2).1; have SB2 := (abs_le.1 SB.2).1
  show |2 ^ 26 * (f / 32) - (vr _ + (vr _ * t 0 + vr _ * t 1 + vr _ * t 2 + vr _ * t 3))| ≤ vr _
  dsimp only
  have R9' := R9.symm.le
  refine le_trans ?_ R9'
  rw [C3]
  have E := abs_le.1 E; have hf' := abs_le.1 hf'
  rw [show (2 : ℝ) ^ 26 * (f / 32) = 2 ^ 21 * f by ring, abs_le]
  constructor
  · linarith only [E.1, hf'.1, C2.1, C2.2, Pa, Pb, K0.1, K1.1, K2.1, K3.1, R6, J3, H2, H3, SA2, SB2]
  · linarith only [E.2, hf'.2, C2.1, C2.2, Pa, Pb, K0.2, K1.2, K2.2, K3.2, R6, J3, H2, H3, SA2, SB2]

/-! ### The data of the base cell -/
theorem base_coef {sl : SL} {i2 i1 : ℤ} {rw' : RW} {bp : BP} (h3 : row sl i2 = some rw') (h4 : base rw' i1 = some bp) (n : ℕ) : F42 bp.c[n]! := by
  obtain ⟨-, -, -, l3, -⟩ := row_spec h3
  unfold base at h4; dsimp only at h4
  split_ifs at h4
  obtain rfl := Option.some.inj h4
  dsimp only
  by_cases hn : n < 512
  · rw [getElem!_pos _ _ (by simpa using hn), Array.getElem_ofFn]; dsimp only
    split_ifs with hd
    · have tt : ∀ a < 49, TabOK (tab1 0 false) (tab1 3 false) (tab1 3 true) (((i1 % 256).toNat * 8 + n % 8) * 49 + a) _ := fun a ha => tab1_ok i1 (by omega) ha
      have S := dot_bound (l3 (n / 8) (by omega)) (oc := ((i1 % 256).toNat * 8 + n % 8) * 49) (C := T1C) (D := T1N) (fun a ha => (tt a ha).c) (fun a ha => by
        have := (tt a ha).n; have e : T1N[((i1 % 256).toNat * 8 + n % 8) * 49 + a]!.toInt = _ := this
        rw [e, abs_neg]; exact (tt a ha).s)
      have R := rs_near (s := 24) (by norm_num) (by norm_num) S
      have z : (0 : Int64) = Int64.ofInt 0 := rfl
      have S' : |((∑ i ∈ range 49, (rw'.re[49 * (n / 8) + i]!.toInt * T1C[((i1 % 256).toNat * 8 + n % 8) * 49 + i]!.toInt + rw'.im[49 * (n / 8) + i]!.toInt * T1N[((i1 % 256).toNat * 8 + n % 8) * 49 + i]!.toInt) : ℤ) : ℝ)| ≤ 137438949376 * 67108865 := by
        exact_mod_cast S
      rw [z, dot2_eq, zero_add]
      unfold F42 vr
      have R := abs_le.1 R; have S' := abs_le.1 S'
      rw [abs_le]; constructor
      · nlinarith only [R.1, S'.1]
      · nlinarith only [R.2, S'.2]
    · exact F0
  · rw [getElem!_neg _ _ (by simpa using hn)]; exact F0

theorem psi0_near (J : ℕ) (hJ : J ≤ 131072) : |2 ^ 26 * (Real.pi * J / 65536) - (psi0 J : ℝ)| ≤ 1 ∧ (psi0 J).natAbs ≤ 1073741824 := by
  have hJ' : (J : ℝ) ≤ 131072 := by exact_mod_cast hJ
  have J0 : (0 : ℝ) ≤ J := by positivity
  obtain ⟨a, b⟩ := idiv (Pi60 * J + 562949953421312) (b := 1125899906842624) (by norm_num)
  have a : (psi0 J : ℝ) ≤ _ := a; have b : _ < (psi0 J : ℝ) + 1 := b
  push_cast at a b
  have p := abs_le.1 pi60
  have p1 : Real.pi * J * 1152921504606846976 ≤ (Pi60 + 2) * J := by
    have : Real.pi * 1152921504606846976 ≤ Pi60 + 2 := by have := p.2; norm_num at this ⊢; linarith
    nlinarith
  have p2 : ((Pi60 : ℝ) - 2) * J ≤ Real.pi * J * 1152921504606846976 := by
    have : (Pi60 : ℝ) - 2 ≤ Real.pi * 1152921504606846976 := by have := p.1; norm_num at this ⊢; linarith
    nlinarith
  have hP : (Pi60 : ℝ) = 3622009729038561421 := by unfold Pi60; norm_num
  rw [hP] at a b p1 p2
  have x1 : -1 ≤ 2 ^ 26 * (Real.pi * J / 65536) - (psi0 J : ℝ) := by norm_num at a p1 p2 ⊢; linarith
  have x2 : 2 ^ 26 * (Real.pi * J / 65536) - (psi0 J : ℝ) ≤ 1 := by norm_num at b p1 p2 ⊢; linarith
  refine ⟨abs_le.2 ⟨x1, x2⟩, ?_⟩
  have y1 : (psi0 J : ℝ) ≤ (1073741824 : ℤ) := by push_cast; linarith
  have y2 : ((-1 : ℤ) : ℝ) ≤ (psi0 J : ℝ) := by push_cast; linarith
  have y1 : psi0 J ≤ 1073741824 := by exact_mod_cast y1
  have y2 : -1 ≤ psi0 J := by exact_mod_cast y2
  omega

/-- `2^(hs - 7)` -/
theorem two_hs {hs : ℕ} (h7 : 7 ≤ hs) (h12 : hs ≤ 12) : vr (1 <<< Int64.ofNat (hs - 7)) = 2 ^ hs / 2 ^ 7 := by
  have k : ∀ {z : ℤ} {x : Int64}, x.toInt = z → vr x = z := fun h => by unfold vr; rw [h]
  interval_cases hs
  · rw [k (z := 1) (by decide)]; norm_num
  · rw [k (z := 2) (by decide)]; norm_num
  · rw [k (z := 4) (by decide)]; norm_num
  · rw [k (z := 8) (by decide)]; norm_num
  · rw [k (z := 16) (by decide)]; norm_num
  · rw [k (z := 32) (by decide)]; norm_num

theorem vr_of {z : ℤ} {N : ℕ} (h : z.natAbs ≤ N) (hN : N < 9223372036854775808) : vr (Int64.ofInt z) = z ∧ |vr (Int64.ofInt z)| ≤ N := by
  have e : vr (Int64.ofInt z) = z := by unfold vr; rw [ofInt_toInt' (by rw [Int.abs_eq_natAbs]; omega)]
  refine ⟨e, ?_⟩
  rw [e, ← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h

/-! ### The error bound outside of the base cell -/
theorem up_v {x y : Int64} {M N K : ℝ} (hx : 0 ≤ vr x) (hx' : vr x ≤ M) (hy : 0 ≤ vr y) (hy' : vr y ≤ N) (h : M * N < 9223372036854775808) (hK : M * N / 2 ^ 19 + 1 ≤ K) (hK' : K ≤ 33554432) :
    vr x * vr y / 2 ^ 19 ≤ vr (up x y) ∧ 0 ≤ vr (up x y) ∧ vr (up x y) ≤ K := by
  obtain ⟨a, b⟩ := m19_v (M := M) (N := N) (by rw [abs_of_nonneg hx]; exact hx') (by rw [abs_of_nonneg hy]; exact hy') h
  have l : 0 ≤ vr x * vr y / 2 ^ 19 := by positivity
  have u : vr x * vr y / 2 ^ 19 ≤ M * N / 2 ^ 19 := div_le_div_of_nonneg_right (mul_le_mul hx' hy' hy (hx.trans hx')) (by positivity)
  have e := (vr_add (x := m19 x y) (y := 1) (M := 33554432) (N := 1) (by rw [abs_le]; constructor <;> linarith) (by rw [vr1, abs_one]) (by norm_num)).1
  rw [vr1] at e
  have e : vr (up x y) = vr (m19 x y) + 1 := e
  rw [e]; exact ⟨b.le, by linarith, by linarith⟩
theorem er8_v {e err : Int64} (h0 : 0 ≤ vr e) (h1 : vr e ≤ 786432) (r0 : 0 ≤ vr err) (r1 : vr err ≤ 1048576) :
    ∃ σ : ℝ, 1 ≤ σ ∧ σ ≤ 3 / 2 ∧ vr e / 2 ^ 19 ≤ 65 / 64 * σ ∧ vr err * σ ^ 8 ≤ vr (er8 e err) ∧ |vr (er8 e err)| ≤ 33554432 := by
  have c1 : vr 532480 = 532480 := by unfold vr; rw [show (532480 : Int64).toInt = 532480 by decide]; norm_num
  have c2 : vr 516223 = 516223 := by unfold vr; rw [show (516223 : Int64).toInt = 516223 by decide]; norm_num
  have i : e ≤ 532480 ↔ vr e ≤ 532480 := by rw [← c1, Int64.le_iff_toInt_le]; unfold vr; exact_mod_cast Iff.rfl
  unfold er8; dsimp only
  split_ifs with k
  · have k := i.1 k
    refine ⟨1, le_rfl, by norm_num, ?_, by simp, by rw [abs_of_nonneg r0]; linarith⟩
    rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  · have k := not_le.1 fun a => k (i.2 a)
    obtain ⟨a1, a2, a3⟩ := up_v (M := 786432) (N := 516223) (K := 774336) h0 h1 (by rw [c2]; norm_num) (by rw [c2]) (by norm_num) (by norm_num) (by norm_num)
    rw [c2] at a1
    generalize up e 516223 = t0 at a1 a2 a3 ⊢
    obtain ⟨b1, b2, b3⟩ := up_v (K := 1143700) a2 a3 a2 a3 (by norm_num) (by norm_num) (by norm_num)
    generalize up t0 t0 = t1 at b1 b2 b3 ⊢
    obtain ⟨d1, d2, d3⟩ := up_v (K := 2495000) b2 b3 b2 b3 (by norm_num) (by norm_num) (by norm_num)
    generalize up t1 t1 = t2 at d1 d2 d3 ⊢
    obtain ⟨f1, f2, f3⟩ := up_v (K := 11873400) d2 d3 d2 d3 (by norm_num) (by norm_num) (by norm_num)
    generalize up t2 t2 = t3 at f1 f2 f3 ⊢
    obtain ⟨g1, g2, g3⟩ := up_v (K := 33554432) r0 r1 f2 f3 (by norm_num) (by norm_num) (by norm_num)
    have sq : ∀ {x y z : ℝ}, 0 ≤ x → x ≤ y → y * y / 2 ^ 19 ≤ z → x * x / 2 ^ 19 ≤ z := fun h1 h2 h3 => (div_le_div_of_nonneg_right (mul_self_le_mul_self h1 h2) (by positivity)).trans h3
    have p2 := sq (by positivity) b1 d1
    have p3 := sq (by positivity) p2 f1
    refine ⟨vr t0 / 2 ^ 19, ?_, ?_, ?_, ?_, by rw [abs_of_nonneg g2]; exact g3⟩
    · rw [le_div_iff₀ (by positivity)]; norm_num at a1 ⊢; linarith
    · rw [div_le_iff₀ (by positivity)]; norm_num; linarith
    · rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ (by positivity); norm_num at a1 ⊢; linarith
    · refine le_trans ?_ g1
      rw [mul_div_assoc]; refine mul_le_mul_of_nonneg_left ?_ r0
      rw [le_div_iff₀ (by positivity)]; exact le_trans (le_of_eq (by ring)) p3
theorem mxx_v (x y : Int64) : vr x ≤ vr (mxx x y) ∧ vr y ≤ vr (mxx x y) ∧ (mxx x y = x ∨ mxx x y = y) := by
  have i : x ≤ y ↔ vr x ≤ vr y := by rw [Int64.le_iff_toInt_le]; unfold vr; exact_mod_cast Iff.rfl
  unfold mxx; split_ifs with k
  · exact ⟨i.1 k, le_rfl, Or.inr rfl⟩
  · exact ⟨le_rfl, (not_le.1 fun a => k (i.2 a)).le, Or.inl rfl⟩

set_option maxHeartbeats 1000000 in
/-- **the affine form of the trigonometric polynomial on a cell** -/
theorem tpTM_mem {hs J : ℕ} {P0 i2 i1 : ℤ} {l : List WD} {nd : ND} {sl : SL} {rw' : RW} {bp : BP} {X1 X2 Psi T : TM} {t : Fin 4 → ℝ} {x : PQ} {ψ : ℝ}
    (H1 : prep hs P0 l = some nd) (H2 : slice nd J = some sl) (H3 : row sl i2 = some rw') (H4 : base rw' i1 = some bp) (H5 : tpTM bp X1 X2 Psi = some T)
    (ht : Cube t) (h1 : X1.Mem t x.1) (h2 : X2.Mem t x.2) (h3 : Psi.Mem t ψ) : T.Mem t (TP ((P0 : ℝ) / 2 ^ 30) (Bes.wavesR l) x ψ / 32) := by
  obtain ⟨h7, h12, hP, -, -, e1, e2, e3, -⟩ := prep_spec H1
  obtain ⟨f1, f2, -⟩ := slice_spec H2
  obtain ⟨g1, g2, g3, -⟩ := row_spec H3
  have hc := base_coef H3 H4
  have B := fun {σ u v w : ℝ} => @base_poly _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 σ u v w
  unfold base at H4; dsimp only at H4
  split_ifs at H4 with k
  obtain ⟨k1, k2, k3, k4⟩ := k
  rw [g3] at k2; rw [g2, f2] at k3; rw [g1, f1, e3] at k4
  have b1 : bp.hs = hs := by rw [← Option.some.inj H4]; dsimp only; rw [g1, f1, e1]
  have b2 : bp.P0 = Int64.ofInt P0 := by rw [← Option.some.inj H4]; dsimp only; rw [g1, f1, e2]
  have b3 : bp.err = Int64.ofInt (errN hs (group l).length l) := by rw [← Option.some.inj H4]; dsimp only; rw [g1, f1, e3]
  have b4 : bp.x0 = Int64.ofInt ((2 * i1 + 1) * 262144) := by rw [← Option.some.inj H4]
  have b5 : bp.y0 = Int64.ofInt ((2 * i2 + 1) * 131072) := by rw [← Option.some.inj H4]; dsimp only; rw [g3]
  have b6 : bp.z0 = Int64.ofInt (psi0 J) := by rw [← Option.some.inj H4]; dsimp only; rw [g2, f2]
  clear H4
  obtain ⟨P1, P2⟩ := vr_of hP (by norm_num); obtain ⟨E1, E2⟩ := vr_of (z := (errN hs (group l).length l : ℤ)) (N := 1048576) (by simpa using k4) (by norm_num)
  obtain ⟨x1, x2⟩ := vr_of (z := (2 * i1 + 1) * 262144) (N := 1073741824) (by omega) (by norm_num)
  obtain ⟨y1, y2⟩ := vr_of (z := (2 * i2 + 1) * 131072) (N := 1073741824) (by omega) (by norm_num)
  obtain ⟨p1, p2⟩ := psi0_near J k3
  obtain ⟨z1, z2⟩ := vr_of p2 (by norm_num)
  rw [← b2] at P1 P2; rw [← b3] at E1 E2; rw [← b4] at x1 x2; rw [← b5] at y1 y2; rw [← b6] at z1 z2
  unfold tpTM at H5; dsimp only at H5
  split_ifs at H5 with o
  simp only [Bool.and_eq_true] at o
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := o
  have v0 : vr 0 = 0 := z0
  have v2 : vr 2 = 2 := by unfold vr; rw [show (2 : Int64).toInt = 2 by decide]; norm_num
  have v4 : vr 4 = 4 := by unfold vr; rw [show (4 : Int64).toInt = 4 by decide]; norm_num
  have vh := two_hs h7 h12; rw [← b1] at vh
  have p32 : (2 : ℝ) ^ bp.hs / 2 ^ 7 ≤ 32 := by
    rw [b1, div_le_iff₀ (by positivity)]; exact (pow_le_pow_right₀ (by norm_num) h12).trans (by norm_num)
  have pp : (2 : ℝ) ^ hs ≠ 0 := by positivity
  have da : DvOK _ t (256 * (x.1 - (2 * i1 + 1) / 256)) := mkD_ok (Y := vr bp.x0) h1 o1 x2 (by rw [v2]; norm_num) (by rw [v2]; norm_num) (by rw [v0]; norm_num) (by rw [v0]; simp) (by rw [v2, x1]; push_cast; ring) o4
  have db : DvOK _ t (512 * (x.2 - (2 * i2 + 1) / 512)) := mkD_ok (Y := vr bp.y0) h2 o2 y2 (by rw [v4]; norm_num) (by rw [v4]; norm_num) (by rw [v0]; norm_num) (by rw [v0]; simp) (by rw [v4, y1]; push_cast; ring) o5
  have dc : DvOK _ t (2 ^ hs * (ψ - Real.pi * J / 65536)) := mkD_ok (Y := 2 ^ 26 * (Real.pi * J / 65536)) h3 o3 z2 (by rw [vh, abs_of_nonneg (by positivity)]; exact p32) (by rw [vh]; positivity) (by rw [vr1]; norm_num) (by rw [vr1, z1]; exact p1)
    (by rw [vh, b1]; ring) o6
  have one : ∀ {d : Dv} {u : ℝ}, DvOK d t u → |u| ≤ vr (aa d.c + d.s) / 2 ^ 19 ∧ 0 ≤ vr (aa d.c + d.s) ∧ vr (aa d.c + d.s) ≤ 786432 := fun {d u} h => by
    obtain ⟨s0, s1, s2, c1⟩ := h.s0
    have ac := aa_v c1 (by norm_num)
    have e := (vr_add (x := aa d.c) (M := 786432) (by rw [ac, abs_abs]; exact c1) s2 (by norm_num)).1
    rw [ac] at e; rw [e]
    have c := (h.dl ht).2.1
    have := (abs_add_le _ _).trans (add_le_add c (le_refl |vr d.c / 2 ^ 19|)); rw [sub_add_cancel] at this
    refine ⟨this.trans (le_of_eq ?_), by positivity, h.le⟩
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 19), ← add_div, add_comm]
  obtain ⟨ua, na, ma⟩ := one da; obtain ⟨ub, nb, mb⟩ := one db; obtain ⟨uc, nc, mc⟩ := one dc
  set ea := aa (mkD X1 bp.x0 2 0).c + (mkD X1 bp.x0 2 0).s
  set eb := aa (mkD X2 bp.y0 4 0).c + (mkD X2 bp.y0 4 0).s
  set ec := aa (mkD Psi bp.z0 (1 <<< Int64.ofNat (bp.hs - 7)) 1).c + (mkD Psi bp.z0 (1 <<< Int64.ofNat (bp.hs - 7)) 1).s
  obtain ⟨m1, m2, m3⟩ := mxx_v ea eb
  obtain ⟨n1, n2, n3⟩ := mxx_v (mxx ea eb) ec
  have E0 : 0 ≤ vr bp.err := by rw [E1]; positivity
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := er8_v (e := mxx (mxx ea eb) ec) (err := bp.err) (na.trans (m1.trans n1))
    (by rcases n3 with h | h <;> rw [h]; rcases m3 with h | h <;> rw [h]; exacts [ma, mb, mc]) E0 (by simpa using (abs_le.1 E2).2)
  have sv : ∀ {u : ℝ} {e : Int64}, |u| ≤ vr e / 2 ^ 19 → vr e ≤ vr (mxx (mxx ea eb) ec) → |u| ≤ 65 / 64 * σ := fun h1 h2 => h1.trans ((div_le_div_of_nonneg_right h2 (by positivity)).trans s3)
  have B := B s1 s2 (sv ua (m1.trans n1)) (sv ub (m2.trans n1)) (sv uc n2)
  have ex : (((2 * i1 + 1) / 256 + 256 * (x.1 - (2 * i1 + 1) / 256) / 256, (2 * i2 + 1) / 512 + 512 * (x.2 - (2 * i2 + 1) / 512) / 512) : PQ) = x := by ext <;> dsimp only <;> ring
  have ep : Real.pi * J / 65536 + 2 ^ hs * (ψ - Real.pi * J / 65536) / 2 ^ hs = ψ := by rw [mul_div_cancel_left₀ _ pp]; ring
  rw [ex, ep] at B
  have PM := poly_mem (mkCl_ok ht da db dc) hc
  refine pull_mem ht da db dc (by simpa only [mkCl, add_sub_cancel] using PM) H5 (by exact_mod_cast P2) s5 ?_
  refine le_trans ?_ s4
  rw [P1, E1]
  rw [le_div_iff₀ (by positivity)] at B
  have alg : ∀ A P S E : ℝ, |A - (P / 2 ^ 30 + S)| * 2 ^ 21 ≤ E → |2 ^ 21 * A - (P / 2 ^ 9 + 2 ^ 21 * S)| ≤ E := fun A P S E h => by
    rw [show 2 ^ 21 * A - (P / 2 ^ 9 + 2 ^ 21 * S) = (A - (P / 2 ^ 30 + S)) * 2 ^ 21 by ring, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 21)]; exact h
  exact alg _ _ _ _ B

/-- **parity**: the sum of the two frequencies is even -/
theorem prep_even {hs : ℕ} {P0 : ℤ} {l : List WD} {nd : ND} (h : prep hs P0 l = some nd) : ∀ w ∈ l, (w.a + w.b) % 2 = 0 := by
  obtain ⟨-, -, -, ok, fl, -⟩ := prep_spec h
  intro w hw
  rw [← fl, List.mem_flatMap] at hw
  obtain ⟨g, hg, hw⟩ := hw
  unfold Gr.fl at hw
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hw
  exact (ok_spec (ok g hg)).1
end SigmaFifteen.FarR.Pair.Pp
#print axioms SigmaFifteen.FarR.Pair.Pp.tpTM_mem
#print axioms SigmaFifteen.FarR.Pair.Pp.prep_even
