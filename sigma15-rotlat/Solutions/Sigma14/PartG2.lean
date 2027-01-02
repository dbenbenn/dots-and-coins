import Solutions.Sigma14.PartG1
/-!
# The leaves: constant, tangent
-/
set_option autoImplicit false
namespace SigmaFourteen.PartG
open MeasureTheory Set PartC1 PartC2 Check PartD

noncomputable section
set_option maxRecDepth 20000

/-- `f0, f1, f2` give an affine upper bound of the shortfall of the cone on the box, in the units of the accumulators -/
def LB (x0 w1 w2 : PQ) (V1 V2 : ℕ) (f0 f1 f2 : ℝ) : Prop :=
  ∀ s t : ℝ, |s| + |t| ≤ 1 → SK (vr V1) (vr V2) (pt x0 w1 w2 s t) * (3072 * 2 ^ 80) ≤ af f0 f1 f2 s t

/-- what a node of the machine does: it fails, or it goes on with accumulators that grew by an affine upper bound, up to rounding -/
def Res (x0 w1 w2 : PQ) (V1 V2 R : ℕ) (k : K3) (a0 a1 a2 : ℕ) : Prop :=
  R = BIG ∨ ∃ (h' b0 b1 b2 : ℕ) (f0 f1 f2 : ℝ), R = k h' b0 b1 b2 ∧ LB x0 w1 w2 V1 V2 f0 f1 f2 ∧
    |(b0 : ℝ) - a0 - f0| ≤ (V2 : ℝ) - V1 ∧ |(b1 : ℝ) - a1 - f1| ≤ (V2 : ℝ) - V1 ∧ |(b2 : ℝ) - a2 - f2| ≤ (V2 : ℝ) - V1

variable {x0 w1 w2 : PQ} {V1 V2 : ℕ} {s t : ℝ} {cs : List Cp} {c : Cp} {b : Bp} {s1 s2 r1 r2 z1 z2 h a0 a1 a2 : ℕ} {k : K3}

lemma vr_sub (V1 V2 : ℕ) : (vr V2 - vr V1) / 2 * (3072 * 2 ^ 80) = ((V2 : ℝ) - V1) * 2 ^ 80 := by unfold vr; ring

lemma lK_eq (v : ℕ) : lK V1 V2 v h a0 a1 a2 k = k h (a0 + (V2 - V1) * v) (a1 + (V2 - V1) * v) (a2 + (V2 - V1) * v) := rfl

/-- a step of an accumulator with a value `v` that is within `1` of `x` -/
lemma acc_step {a v : ℕ} {x : ℝ} (hV : V1 < V2) (h : |(v : ℝ) - x| ≤ 1) : |((a + (V2 - V1) * v : ℕ) : ℝ) - a - ((V2 : ℝ) - V1) * x| ≤ (V2 : ℝ) - V1 := by
  have hv : (0 : ℝ) ≤ (V2 : ℝ) - V1 := sub_nonneg.2 (Nat.cast_le.2 (le_of_lt hV))
  have e : ((a + (V2 - V1) * v : ℕ) : ℝ) - a - ((V2 : ℝ) - V1) * x = ((V2 : ℝ) - V1) * (v - x) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hV.le]; ring
  rw [e, abs_mul, abs_of_nonneg hv]
  exact mul_le_of_le_one_right hv h

lemma res_const {v : ℕ} (hV : V1 < V2) (hb : ∀ s t : ℝ, |s| + |t| ≤ 1 → SK (vr V1) (vr V2) (pt x0 w1 w2 s t) ≤ (vr V2 - vr V1) / 2 * ((v : ℝ) / 2 ^ 80)) :
    Res x0 w1 w2 V1 V2 (lK V1 V2 v h a0 a1 a2 k) k a0 a1 a2 := by
  have st : ∀ a : ℕ, _ := fun a => acc_step (V1 := V1) (V2 := V2) (a := a) (v := v) (x := v) hV (by simp)
  refine .inr ⟨h, _, _, _, _, _, _, lK_eq v, fun s t hst => ?_, st a0, st a1, st a2⟩
  have := mul_le_mul_of_nonneg_right (hb s t hst) (by positivity : (0 : ℝ) ≤ 3072 * 2 ^ 80)
  refine this.trans (le_of_eq ?_)
  have e := vr_sub V1 V2
  unfold af
  calc _ = (vr V2 - vr V1) / 2 * (3072 * 2 ^ 80) * (v / 2 ^ 80) := by ring
    _ = _ := by rw [e]; field_simp; ring

lemma leaf6 (hv : VOK V1 V2 s1 s2 r1 r2 z1 z2) (hl : ∀ s t : ℝ, |s| + |t| ≤ 1 → Lst (pt x0 w1 w2 s t) (vr V1) (vr V2) cs) :
    Res x0 w1 w2 V1 V2 (lK V1 V2 (z1 * z2 - r1 * r2) h a0 a1 a2 k) k a0 a1 a2 :=
  res_const hv.lt fun s t hst => leafD hv (hl s t hst)

lemma leaf1 (hv : VOK V1 V2 s1 s2 r1 r2 z1 z2) (hB : BOK b x0 w1 w2) (hl : ∀ s t : ℝ, |s| + |t| ≤ 1 → Lst (pt x0 w1 w2 s t) (vr V1) (vr V2) cs) :
    Res x0 w1 w2 V1 V2 (lK V1 V2 (z1 * z2 - sfs b V1 cs z1 * sfs b V2 cs z2) h a0 a1 a2 k) k a0 a1 a2 := by
  refine res_const hv.lt fun s t hst => ?_
  obtain ⟨m1, g1⟩ := sfs_safe (V := V1) hB hst cs z1
  obtain ⟨m2, g2⟩ := sfs_safe (V := V2) hB hst cs z2
  generalize sfs b V1 cs z1 = k1 at *
  generalize sfs b V2 cs z2 = k2 at *
  have l1 : (k1 : ℝ) / 2 ^ 40 ≤ z1 / 2 ^ 40 := by have : (k1 : ℝ) ≤ z1 := by exact_mod_cast m1
                                                  gcongr
  have l2 : (k2 : ℝ) / 2 ^ 40 ≤ z2 / 2 ^ 40 := by have : (k2 : ℝ) ≤ z2 := by exact_mod_cast m2
                                                  gcongr
  refine (hl s t hst).SK_le.trans ((cellK_safe (vr_lt hv.lt) hv.hz g1 g2 (by positivity) (by positivity) l1 l2).trans ?_)
  have hh := vr_lt hv.lt
  have a := sub_cast_ge (z1 * z2) (k1 * k2)
  push_cast at a
  have c : (z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - k1 / 2 ^ 40 * (k2 / 2 ^ 40) ≤ ((z1 * z2 - k1 * k2 : ℕ) : ℝ) / 2 ^ 80 := by
    rw [le_div_iff₀ (by positivity)]
    calc _ = (z1 : ℝ) * z2 - k1 * k2 := by ring
      _ ≤ _ := a
  calc _ = (vr V2 - vr V1) / 2 * ((z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - k1 / 2 ^ 40 * (k2 / 2 ^ 40)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left c (by linarith)

lemma leaf0 (hv : VOK V1 V2 s1 s2 r1 r2 z1 z2) (hB : BOK b x0 w1 w2) (hl : ∀ s t : ℝ, |s| + |t| ≤ 1 → Lst (pt x0 w1 w2 s t) (vr V1) (vr V2) cs) (hc : c ∈ cs)
    (n1 : nr b c V1 r1 = true) (n2 : nr b c V2 r2 = true) : Res x0 w1 w2 V1 V2 (k h a0 a1 a2) k a0 a1 a2 := by
  have hV : (0 : ℝ) ≤ (V2 : ℝ) - V1 := sub_nonneg.2 (Nat.cast_le.2 hv.lt.le)
  refine .inr ⟨h, a0, a1, a2, 0, 0, 0, rfl, fun s t hst => ?_, by simpa using hV, by simpa using hV, by simpa using hV⟩
  have := leafZ hv (hl s t hst) hc (nr_real hB n1 hst) (nr_real hB n2 hst)
  have := mul_nonpos_of_nonpos_of_nonneg this (by positivity : (0 : ℝ) ≤ 3072 * 2 ^ 80)
  simpa [af] using this

/-! ### The tangent leaf -/

/-- the values of the tangent bound -/
def tX (N0 LL Ni M l1 l2 l1i l2i : ℝ) : ℝ := 2 * ((Ni + N0) * LL) - (2 * (M * LL) + N0 * (l1i * l2 + l2i * l1) + N0 * LL)
def tvR (N0 LL X : ℝ) : ℝ := N0 * X / (4 * LL ^ 2)

lemma tan_affine {l y1 y2 : PQ} {M : ℝ} (m1 : nsq w1 = M) (m2 : nsq w2 = M) (p0 : 0 < nsq (x0 + l)) (l1 : 0 < ip y1 (x0 + l)) (l2 : 0 < ip y2 (x0 + l))
    (i1 : 0 < ip y1 (pt x0 w1 w2 s t + l)) (i2 : 0 < ip y2 (pt x0 w1 w2 s t + l)) :
    af (tvR (nsq (x0 + l)) (ip y1 (x0 + l) * ip y2 (x0 + l)) (nsq (x0 + l) * (ip y1 (x0 + l) * ip y2 (x0 + l))))
      (tvR (nsq (x0 + l)) (ip y1 (x0 + l) * ip y2 (x0 + l)) (tX (nsq (x0 + l)) (ip y1 (x0 + l) * ip y2 (x0 + l)) (nsq (x0 + l + w1)) M (ip y1 (x0 + l)) (ip y2 (x0 + l)) (ip y1 (x0 + l + w1)) (ip y2 (x0 + l + w1))))
      (tvR (nsq (x0 + l)) (ip y1 (x0 + l) * ip y2 (x0 + l)) (tX (nsq (x0 + l)) (ip y1 (x0 + l) * ip y2 (x0 + l)) (nsq (x0 + l + w2)) M (ip y1 (x0 + l)) (ip y2 (x0 + l)) (ip y1 (x0 + l + w2)) (ip y2 (x0 + l + w2)))) s t ≤
      nsq (pt x0 w1 w2 s t + l) ^ 2 / (4 * (ip y1 (pt x0 w1 w2 s t + l) * ip y2 (pt x0 w1 w2 s t + l))) := by
  have key := tan_ineq (z := pt x0 w1 w2 s t + l) p0 l1 l2 i1 i2
  have e : ip (pt x0 w1 w2 s t + l) (x0 + l) = nsq (x0 + l) + s * ip (x0 + l) w1 + t * ip (x0 + l) w2 := by
    simp only [pt, ip, nsq, Prod.fst_add, Prod.snd_add]; ring
  rw [show ∀ A B : ℝ, A / (4 * B) = A / B / 4 from fun A B => by field_simp]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right key (by norm_num))
  rw [e, ip_pt, ip_pt, nsq_plus (x0 + l) w1, nsq_plus (x0 + l) w2, ip_plus y1 (x0 + l) w1, ip_plus y1 (x0 + l) w2, ip_plus y2 (x0 + l) w1, ip_plus y2 (x0 + l) w2, m1, m2]
  generalize nsq (x0 + l) = N at *
  generalize ip y1 (x0 + l) = p at *
  generalize ip y2 (x0 + l) = q at *
  unfold af tvR tX
  field_simp; ring

lemma addE (a b : ℕ) : Nat.add a b = a + b := rfl
lemma mulE (a b : ℕ) : Nat.mul a b = a * b := rfl
lemma subE (a b : ℕ) : Nat.sub a b = a - b := rfl

lemma lT_eq : lT b c V1 V2 z1 z2 h a0 a1 a2 k = if and2 (nr b c V1 z1) (nr b c V2 z2) = true then
    lT3 b.M V1 V2 (z1 * z2) (nq (b.p0 + c.a) (b.q0 + c.b)) (ln V1 (b.p0 + c.a) (b.q0 + c.b)) (ln V2 (b.p0 + c.a) (b.q0 + c.b))
      (ln V1 (b.p0 + c.a) (b.q0 + c.b) * ln V2 (b.p0 + c.a) (b.q0 + c.b)) h a0 a1 a2
      (nq (b.p1 + c.a) (b.q1 + c.b)) (ln V1 (b.p1 + c.a) (b.q1 + c.b)) (ln V2 (b.p1 + c.a) (b.q1 + c.b))
      (nq (b.p2 + c.a) (b.q2 + c.b)) (ln V1 (b.p2 + c.a) (b.q2 + c.b)) (ln V2 (b.p2 + c.a) (b.q2 + c.b)) k else BIG := cnd_eq _ _ _

lemma lT3_eq (M zz N0 L1 L2 LL N1 L11 L21 N2 L12 L22 : ℕ) : lT3 M V1 V2 zz N0 L1 L2 LL h a0 a1 a2 N1 L11 L21 N2 L12 L22 k =
    if and2 (Nat.ble (tS M N0 L1 L2 LL L11 L21) (tG N0 LL N1)) (Nat.ble (tS M N0 L1 L2 LL L12 L22) (tG N0 LL N2)) = true then
      k h (a0 + (V2 - V1) * (zz - tF N0 LL (N0 * LL))) (a1 + (V2 - V1) * (zz - tF N0 LL (tG N0 LL N1 - tS M N0 L1 L2 LL L11 L21)))
        (a2 + (V2 - V1) * (zz - tF N0 LL (tG N0 LL N2 - tS M N0 L1 L2 LL L12 L22))) else BIG := cnd_eq _ _ _
lemma tG_eq (N0 LL Ni : ℕ) : tG N0 LL Ni = 2 * ((Ni + N0) * LL) := rfl
lemma tS_eq (M N0 L1 L2 LL L1i L2i : ℕ) : tS M N0 L1 L2 LL L1i L2i = 2 * (M * LL) + N0 * (L1i * L2 + L2i * L1) + N0 * LL := rfl
lemma tF_eq (N0 LL X : ℕ) : tF N0 LL X = N0 * X * 2 ^ 18 / (4 * (LL * LL)) := by
  have : tF N0 LL X = Nat.shiftLeft (N0 * X) 18 / (4 * (LL * LL)) := rfl
  rw [this, shlE]

/-- the integer value of the tangent bound -/
lemma tF_real {N0 LL X zz : ℕ} {n ll x z : ℝ} (hN : (N0 : ℝ) = n * 2 ^ 80) (hL : (LL : ℝ) = ll * 2 ^ 98) (hX : (X : ℝ) = x * 2 ^ 178) (hl : 0 < ll)
    (hz : (zz : ℝ) = z * 2 ^ 80) (hle : tvR n ll x ≤ z) : |((zz - tF N0 LL X : ℕ) : ℝ) - (z - tvR n ll x) * 2 ^ 80| ≤ 1 := by
  rw [tF_eq]
  have hd : 0 < 4 * (LL * LL) := by
    have : (0 : ℝ) < LL := by rw [hL]; positivity
    have : 0 < LL := by exact_mod_cast this
    positivity
  have e : ((N0 * X * 2 ^ 18 : ℕ) : ℝ) / ((4 * (LL * LL) : ℕ) : ℝ) = tvR n ll x * 2 ^ 80 := by
    push_cast; rw [hN, hL, hX, tvR]; field_simp; ring
  have u : ((N0 * X * 2 ^ 18 / (4 * (LL * LL)) : ℕ) : ℝ) ≤ tvR n ll x * 2 ^ 80 := e ▸ Nat.cast_div_le
  have l := floor_ge (N0 * X * 2 ^ 18) (4 * (LL * LL)) hd
  rw [e, Nat.cast_add, Nat.cast_one] at l
  generalize N0 * X * 2 ^ 18 / (4 * (LL * LL)) = F at *
  have hF : F ≤ zz := by
    have : (F : ℝ) ≤ zz := by rw [hz]; refine u.trans (by gcongr)
    exact_mod_cast this
  rw [Nat.cast_sub hF, hz, abs_le]; constructor <;> linarith

set_option maxHeartbeats 1000000 in
lemma leaf3 (hv : VOK V1 V2 s1 s2 r1 r2 z1 z2) (hB : BOK b x0 w1 w2) (hl : ∀ s t : ℝ, |s| + |t| ≤ 1 → Lst (pt x0 w1 w2 s t) (vr V1) (vr V2) [c]) :
    Res x0 w1 w2 V1 V2 (lT b c V1 V2 z1 z2 h a0 a1 a2 k) k a0 a1 a2 := by
  rw [lT_eq]
  split_ifs with hn
  swap; · exact .inl rfl
  obtain ⟨n1, n2⟩ := and2_iff.1 hn
  rw [lT3_eq]
  split_ifs with hg
  swap; · exact .inl rfl
  obtain ⟨g1, g2⟩ := and2_iff.1 hg
  rw [Nat.ble_eq] at g1 g2
  have pts := fun s t (hst : |s| + |t| ≤ 1) => tan_point hv (hl s t hst) (nr_real hB n1 hst) (nr_real hB n2 hst)
  have p00 : pt x0 w1 w2 0 0 = x0 := by ext <;> simp [pt]
  have p10 : pt x0 w1 w2 1 0 = x0 + w1 := by ext <;> simp [pt]
  have p01 : pt x0 w1 w2 0 1 = x0 + w2 := by ext <;> simp [pt]
  have P0 := pts 0 0 (by simp)
  have P1 := pts 1 0 (by simp)
  have P2 := pts 0 1 (by simp)
  rw [p00] at P0
  rw [p10, show x0 + w1 + cpv c = x0 + cpv c + w1 by abel] at P1
  rw [p01, show x0 + w2 + cpv c = x0 + cpv c + w2 by abel] at P2
  have q0 : 0 < nsq (x0 + cpv c) := by
    refine nsq_pos fun e => ?_
    have := P0.1; rw [e] at this; simp [ip] at this
  -- the integers
  have ec : xr c.a c.b = cpv c := rfl
  obtain ⟨c1, c2, -, -⟩ := hB.corner (cpv c)
  have hN0 := nq_real b.p0 b.q0 c.a c.b
  have hN1 := nq_real b.p1 b.q1 c.a c.b
  have hN2 := nq_real b.p2 b.q2 c.a c.b
  have hL1 := ln_real V1 b.p0 b.q0 c.a c.b
  have hL2 := ln_real V2 b.p0 b.q0 c.a c.b
  have hL11 := ln_real V1 b.p1 b.q1 c.a c.b
  have hL21 := ln_real V2 b.p1 b.q1 c.a c.b
  have hL12 := ln_real V1 b.p2 b.q2 c.a c.b
  have hL22 := ln_real V2 b.p2 b.q2 c.a c.b
  rw [ec, hB.e0] at hN0 hL1 hL2
  rw [ec, c1] at hN1 hL11 hL21
  rw [ec, c2] at hN2 hL12 hL22
  rw [max_eq_left P0.1.le] at hL1
  rw [max_eq_left P0.2.1.le] at hL2
  rw [max_eq_left P1.1.le] at hL11
  rw [max_eq_left P1.2.1.le] at hL21
  rw [max_eq_left P2.1.le] at hL12
  rw [max_eq_left P2.2.1.le] at hL22
  have aff := fun s t (hst : |s| + |t| ≤ 1) => tan_affine (s := s) (t := t) (l := cpv c) hB.m1 hB.m2 q0 P0.1 P0.2.1 (pts s t hst).1 (pts s t hst).2.1
  have hM : ((b.M : ℕ) : ℝ) = (b.M : ℝ) / 2 ^ 80 * 2 ^ 80 := by field_simp
  have hsk := fun s t (hst : |s| + |t| ≤ 1) => (pts s t hst).2.2
  clear pts hn hg n1 n2 hl p00 p10 p01 c1 c2 ec
  generalize (b.M : ℝ) / 2 ^ 80 = M at *
  generalize b.M = Mi at *
  generalize nq (b.p0 + c.a) (b.q0 + c.b) = N0 at *
  generalize nq (b.p1 + c.a) (b.q1 + c.b) = N1 at *
  generalize nq (b.p2 + c.a) (b.q2 + c.b) = N2 at *
  generalize ln V1 (b.p0 + c.a) (b.q0 + c.b) = L1 at *
  generalize ln V2 (b.p0 + c.a) (b.q0 + c.b) = L2 at *
  generalize ln V1 (b.p1 + c.a) (b.q1 + c.b) = L11 at *
  generalize ln V2 (b.p1 + c.a) (b.q1 + c.b) = L21 at *
  generalize ln V1 (b.p2 + c.a) (b.q2 + c.b) = L12 at *
  generalize ln V2 (b.p2 + c.a) (b.q2 + c.b) = L22 at *
  have pp := mul_pos P0.1 P0.2.1
  have hLL : ((L1 * L2 : ℕ) : ℝ) = (ip (dV V1) (x0 + cpv c) * ip (dV V2) (x0 + cpv c)) * 2 ^ 98 := by push_cast; rw [hL1, hL2]; ring
  have hz : ((z1 * z2 : ℕ) : ℝ) = ((z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40)) * 2 ^ 80 := by push_cast; ring
  have hvv : 0 < (vr V2 - vr V1) / 2 := by have := vr_lt hv.lt; linarith
  -- the values are not negative
  have nn : ∀ s t (hst : |s| + |t| ≤ 1), af _ _ _ s t ≤ (z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) := fun s t hst => by
    have a := SK_nonneg (vr V1) (vr V2) (pt x0 w1 w2 s t)
    have b := nonneg_of_mul_nonneg_right (a.trans (hsk s t hst)) hvv
    exact (aff s t hst).trans (by linarith)
  have n0 := nn 0 0 (by simp)
  have n1 := nn 1 0 (by simp)
  have n2 := nn 0 1 (by simp)
  simp only [af, zero_mul, one_mul, add_zero, add_sub_cancel] at n0 n1 n2
  have X0 : ((N0 * (L1 * L2) : ℕ) : ℝ) = nsq (x0 + cpv c) * (ip (dV V1) (x0 + cpv c) * ip (dV V2) (x0 + cpv c)) * 2 ^ 178 := by
    rw [Nat.cast_mul, hN0, hLL]; ring
  have X1 : ((tG N0 (L1 * L2) N1 - tS Mi N0 L1 L2 (L1 * L2) L11 L21 : ℕ) : ℝ) = tX (nsq (x0 + cpv c)) (ip (dV V1) (x0 + cpv c) * ip (dV V2) (x0 + cpv c))
      (nsq (x0 + cpv c + w1)) M (ip (dV V1) (x0 + cpv c)) (ip (dV V2) (x0 + cpv c)) (ip (dV V1) (x0 + cpv c + w1)) (ip (dV V2) (x0 + cpv c + w1)) * 2 ^ 178 := by
    rw [Nat.cast_sub g1, tG_eq, tS_eq]; push_cast; rw [hN0, hN1, hL1, hL2, hL11, hL21, hM, tX]; ring
  have X2 : ((tG N0 (L1 * L2) N2 - tS Mi N0 L1 L2 (L1 * L2) L12 L22 : ℕ) : ℝ) = tX (nsq (x0 + cpv c)) (ip (dV V1) (x0 + cpv c) * ip (dV V2) (x0 + cpv c))
      (nsq (x0 + cpv c + w2)) M (ip (dV V1) (x0 + cpv c)) (ip (dV V2) (x0 + cpv c)) (ip (dV V1) (x0 + cpv c + w2)) (ip (dV V2) (x0 + cpv c + w2)) * 2 ^ 178 := by
    rw [Nat.cast_sub g2, tG_eq, tS_eq]; push_cast; rw [hN0, hN2, hL1, hL2, hL12, hL22, hM, tX]; ring
  refine .inr ⟨h, _, _, _, _, _, _, rfl, fun s t hst => ?_, acc_step hv.lt (tF_real hN0 hLL X0 pp hz n0), acc_step hv.lt (tF_real hN0 hLL X1 pp hz n1),
    acc_step hv.lt (tF_real hN0 hLL X2 pp hz n2)⟩
  have a := mul_le_mul_of_nonneg_right ((hsk s t hst).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (aff s t hst) _) hvv.le)) (by positivity : (0 : ℝ) ≤ 3072 * 2 ^ 80)
  refine a.trans (le_of_eq ?_)
  have e := vr_sub V1 V2
  calc _ = (vr V2 - vr V1) / 2 * (3072 * 2 ^ 80) * ((z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - af _ _ _ s t) := by ring
    _ = _ := by rw [e]; unfold af; ring

end
end SigmaFourteen.PartG
