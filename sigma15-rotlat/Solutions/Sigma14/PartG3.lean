import Solutions.Sigma14.PartG2
import Solutions.Sigma14.PartD7
/-!
# The half-plane leaf
-/
set_option autoImplicit false
namespace SigmaFourteen.PartG
open MeasureTheory Set PartC1 PartC2 Check PartD

noncomputable section
set_option maxRecDepth 20000

/-- a chord above the clamped linear function -/
lemma cl_chord {T g n B : ℝ} (hB : 0 < B) (h1 : -n ≤ T) (h2 : T ≤ g) (hg : 0 ≤ g) (hn : 0 ≤ n) : cl (T / B) ≤ g * (T + n) / ((g + n) * B) := by
  refine (cl_le_max _).trans ?_
  rcases (add_nonneg hg hn).eq_or_lt with h | h
  · have g0 : g = 0 := by linarith
    have n0 : n = 0 := by linarith
    have T0 : T = 0 := by linarith
    simp [g0, n0, T0]
  · refine max_le (by have : 0 ≤ T + n := by linarith
                      positivity) ?_
    rw [div_le_div_iff₀ hB (by positivity)]
    have : T * (g + n) ≤ g * (T + n) := by nlinarith
    nlinarith

/-- the bounds of an affine function on the box -/
lemma af_le {f0 f1 f2 s t g : ℝ} (hst : |s| + |t| ≤ 1) (h1 : f1 ≤ g) (h2 : f2 ≤ g) (h3 : 2 * f0 - f1 ≤ g) (h4 : 2 * f0 - f2 ≤ g) : af f0 f1 f2 s t ≤ g := by
  have := lin_le hst (abs_le.2 ⟨by linarith, by linarith⟩ : |f1 - f0| ≤ g - f0) (abs_le.2 ⟨by linarith, by linarith⟩ : |f2 - f0| ≤ g - f0)
  have := (abs_le.1 this).2
  unfold af; linarith

lemma le_af {f0 f1 f2 s t g : ℝ} (hst : |s| + |t| ≤ 1) (h1 : g ≤ f1) (h2 : g ≤ f2) (h3 : g ≤ 2 * f0 - f1) (h4 : g ≤ 2 * f0 - f2) : g ≤ af f0 f1 f2 s t := by
  have := af_le (f0 := -f0) (f1 := -f1) (f2 := -f2) (g := -g) hst (by linarith) (by linarith) (by linarith) (by linarith)
  unfold af at *; linarith

/-- the geometry of the half-plane leaf, with real numbers: `a_i`, `b_i` are the conditions of the two rays at the centre and at the corners -/
lemma half_real {D : Set PQ} {v1 v2 z1 z2 zm r S1 S2 lam : ℝ} (hlam : 0 < lam) (v0 : 0 ≤ v1) (hv : v1 < v2) (v3 : v2 ≤ 1 / 3)
    (hz : ZOK v1 v2 z1 z2) (m1 : z1 ≤ zm) (m2 : z2 ≤ zm) (r0 : 0 ≤ r) (hr : r ^ 2 * nsq (dir v2) ≤ 1) (hsup : 0 ≤ zm ^ 2 - r ^ 2)
    (hS1 : √(nsq (dir v1)) ≤ S1) (hS2 : √(nsq (dir v2)) ≤ S2) {z : PQ} (hD : z ∈ D) {s t a0 a1 a2 b0 b1 b2 κ g n : ℝ} (hst : |s| + |t| ≤ 1)
    (h1 : (nsq z * S1 - 2 * ip (dir v1) z) * lam ≤ af a0 a1 a2 s t) (h2 : (nsq z * S2 - 2 * ip (dir v2) z) * lam ≤ af b0 b1 b2 s t)
    (hB : 0 < |b0 - a0|) (k1 : |b1 - a1 - (b0 - a0)| ≤ κ) (k2 : |b2 - a2 - (b0 - a0)| ≤ κ) (hg : 0 ≤ g) (hn : 0 ≤ n)
    (g1 : a1 + b1 + (κ + |b0 - a0|) ≤ g) (g2 : a2 + b2 + (κ + |b0 - a0|) ≤ g) (g3 : 2 * (a0 + b0) - (a1 + b1) + (κ + |b0 - a0|) ≤ g) (g4 : 2 * (a0 + b0) - (a2 + b2) + (κ + |b0 - a0|) ≤ g)
    (n1 : -n ≤ a1 + b1 + (κ + |b0 - a0|)) (n2 : -n ≤ a2 + b2 + (κ + |b0 - a0|)) (n3 : -n ≤ 2 * (a0 + b0) - (a1 + b1) + (κ + |b0 - a0|))
    (n4 : -n ≤ 2 * (a0 + b0) - (a2 + b2) + (κ + |b0 - a0|)) :
    volume.real (KD D ∩ Cone v1 v2) ≤ (v2 - v1) / 2 * (zm ^ 2 - r ^ 2) *
      (g * (af (a0 + b0 + (κ + |b0 - a0|)) (a1 + b1 + (κ + |b0 - a0|)) (a2 + b2 + (κ + |b0 - a0|)) s t + n) / ((g + n) * (2 * |b0 - a0|))) := by
  obtain ⟨ε, hε, he⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ε * |b0 - a0| = b0 - a0 := by
    rcases le_total 0 (b0 - a0) with h | h
    · exact ⟨1, .inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos h]; ring⟩
  have hd := abs_le.1 (lin_le hst k1 k2)
  have ee : ε * (|b0 - a0| / 2 / lam) = (b0 - a0) / 2 / lam := by
    calc _ = ε * |b0 - a0| / 2 / lam := by ring
      _ = _ := by rw [he]
  have key := half_point (Bb := |b0 - a0| / 2 / lam) (M := (af a0 a1 a2 s t + af b0 b1 b2 s t + κ) / 2 / lam) v0 hv v3 hz m1 m2 r0 hr hsup hS1 hS2 hD (by positivity) hε
    (by rw [ee, ← sub_div, le_div_iff₀ hlam]
        refine h1.trans ?_
        unfold af; linarith [hd.1])
    (by rw [ee, ← add_div, le_div_iff₀ hlam]
        refine h2.trans ?_
        unfold af; linarith [hd.2])
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) hsup))
  generalize |b0 - a0| = R at *
  have e : ((af a0 a1 a2 s t + af b0 b1 b2 s t + κ) / 2 / lam + R / 2 / lam) / (2 * (R / 2 / lam)) = af (a0 + b0 + (κ + R)) (a1 + b1 + (κ + R)) (a2 + b2 + (κ + R)) s t / (2 * R) := by
    unfold af; field_simp; ring
  rw [e]
  exact cl_chord (by positivity) (le_af hst n1 n2 (by linarith) (by linarith)) (af_le hst g1 g2 (by linarith) (by linarith)) hg hn

/-! ### The integers -/

lemma le_max4 (a b c d : ℕ) : a ≤ max4 a b c d ∧ b ≤ max4 a b c d ∧ c ≤ max4 a b c d ∧ d ≤ max4 a b c d := by
  unfold max4; rw [nmax_eq, nmax_eq, nmax_eq]; omega

lemma max4_real {A1 B1 A2 B2 A3 B3 A4 B4 : ℕ} : (A1 : ℝ) - B1 ≤ (max4 (Nat.sub A1 B1) (Nat.sub A2 B2) (Nat.sub A3 B3) (Nat.sub A4 B4) : ℕ) ∧
    (A2 : ℝ) - B2 ≤ (max4 (Nat.sub A1 B1) (Nat.sub A2 B2) (Nat.sub A3 B3) (Nat.sub A4 B4) : ℕ) ∧
    (A3 : ℝ) - B3 ≤ (max4 (Nat.sub A1 B1) (Nat.sub A2 B2) (Nat.sub A3 B3) (Nat.sub A4 B4) : ℕ) ∧
    (A4 : ℝ) - B4 ≤ (max4 (Nat.sub A1 B1) (Nat.sub A2 B2) (Nat.sub A3 B3) (Nat.sub A4 B4) : ℕ) := by
  obtain ⟨h1, h2, h3, h4⟩ := le_max4 (Nat.sub A1 B1) (Nat.sub A2 B2) (Nat.sub A3 B3) (Nat.sub A4 B4)
  exact ⟨(sub_cast_ge _ _).trans (Nat.cast_le.2 h1), (sub_cast_ge _ _).trans (Nat.cast_le.2 h2), (sub_cast_ge _ _).trans (Nat.cast_le.2 h3),
    (sub_cast_ge _ _).trans (Nat.cast_le.2 h4)⟩

lemma dP_real (s N L : ℕ) : ((dP s N L : ℕ) : ℝ) = N * s + L * 2 ^ 72 := by
  have : dP s N L = N * s + Nat.shiftLeft L 72 := rfl
  rw [this, shlE]; push_cast; ring

lemma hv_eq (S g n B2 X Y : ℕ) : hv S g n B2 X Y = S * (g * (X + n - Y)) / ((g + n) * (2 * B2)) := rfl

/-- the exact value -/
def hR (S g n B2 T : ℝ) : ℝ := S * (g * (T + n)) / ((g + n) * (2 * B2))

lemma hv_real {S g n B2 X Y : ℕ} (hn : (Y : ℝ) - X ≤ n) : |((hv S g n B2 X Y : ℕ) : ℝ) - hR S g n B2 (X - Y)| ≤ 1 := by
  rw [hv_eq]
  have hY : Y ≤ X + n := by
    have : (Y : ℝ) ≤ ((X + n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have e : hR S g n B2 (X - Y) = ((S * (g * (X + n - Y)) : ℕ) : ℝ) / (((g + n) * (2 * B2) : ℕ) : ℝ) := by
    unfold hR; push_cast [Nat.cast_sub hY]; ring
  rw [e]
  generalize S * (g * (X + n - Y)) = P
  generalize (g + n) * (2 * B2) = Q
  have u : ((P / Q : ℕ) : ℝ) ≤ (P : ℝ) / Q := Nat.cast_div_le
  rcases Nat.eq_zero_or_pos Q with h | h
  · subst h; simp
  · have l := floor_ge P Q h
    rw [Nat.cast_add, Nat.cast_one] at l
    rw [abs_le]; constructor <;> linarith

variable {x0 w1 w2 : PQ} {V1 V2 : ℕ} {cs : List Cp} {c : Cp} {b : Bp} {s1 s2 r1 r2 z1 z2 h a0 a1 a2 : ℕ} {k : K3}

lemma lH0_eq (S N0 L1 L2 N1 L11 L21 N2 L12 L22 N3 L13 L23 N4 L14 L24 : ℕ) :
    lH0 V1 V2 s1 s2 S h a0 a1 a2 N0 L1 L2 N1 L11 L21 N2 L12 L22 N3 L13 L23 N4 L14 L24 k =
    if and2 (and4 (Nat.ble 1 L11) (Nat.ble 1 L12) (Nat.ble 1 L13) (Nat.ble 1 L14)) (and4 (Nat.ble 1 L21) (Nat.ble 1 L22) (Nat.ble 1 L23) (Nat.ble 1 L24)) = true then
      lH1 V1 V2 S
        (max4 (absd (dP s2 N1 L11 + dP s1 N0 L2) (dP s1 N1 L21 + dP s2 N0 L1)) (absd (dP s2 N2 L12 + dP s1 N0 L2) (dP s1 N2 L22 + dP s2 N0 L1))
          (absd (dP s2 N3 L13 + dP s1 N0 L2) (dP s1 N3 L23 + dP s2 N0 L1)) (absd (dP s2 N4 L14 + dP s1 N0 L2) (dP s1 N4 L24 + dP s2 N0 L1)))
        (absd (dP s2 N0 L1) (dP s1 N0 L2))
        (N0 * (s1 + s2)) (Nat.shiftLeft (L1 + L2) 72) (N1 * (s1 + s2)) (Nat.shiftLeft (L11 + L21) 72) (N2 * (s1 + s2)) (Nat.shiftLeft (L12 + L22) 72)
        (N3 * (s1 + s2)) (Nat.shiftLeft (L13 + L23) 72) (N4 * (s1 + s2)) (Nat.shiftLeft (L14 + L24) 72) h a0 a1 a2 k else BIG := cnd_eq _ _ _

lemma lH1_eq (S K R A0 B0 A1 B1 A2 B2 A3 B3 A4 B4 : ℕ) : lH1 V1 V2 S K R A0 B0 A1 B1 A2 B2 A3 B3 A4 B4 h a0 a1 a2 k =
    if Nat.ble 1 R = true then lH2 V1 V2 S R (A0 + (K + R)) B0 (A1 + (K + R)) B1 (A2 + (K + R)) B2 (A3 + (K + R)) B3 (A4 + (K + R)) B4 h a0 a1 a2 k else BIG := cnd_eq _ _ _

lemma lH2_eq (S R A0 B0 A1 B1 A2 B2 A3 B3 A4 B4 : ℕ) : lH2 V1 V2 S R A0 B0 A1 B1 A2 B2 A3 B3 A4 B4 h a0 a1 a2 k =
    k h (a0 + (V2 - V1) * hv S (max4 (Nat.sub A1 B1) (Nat.sub A2 B2) (Nat.sub A3 B3) (Nat.sub A4 B4)) (max4 (Nat.sub B1 A1) (Nat.sub B2 A2) (Nat.sub B3 A3) (Nat.sub B4 A4)) R A0 B0)
      (a1 + (V2 - V1) * hv S (max4 (Nat.sub A1 B1) (Nat.sub A2 B2) (Nat.sub A3 B3) (Nat.sub A4 B4)) (max4 (Nat.sub B1 A1) (Nat.sub B2 A2) (Nat.sub B3 A3) (Nat.sub B4 A4)) R A1 B1)
      (a2 + (V2 - V1) * hv S (max4 (Nat.sub A1 B1) (Nat.sub A2 B2) (Nat.sub A3 B3) (Nat.sub A4 B4)) (max4 (Nat.sub B1 A1) (Nat.sub B2 A2) (Nat.sub B3 A3) (Nat.sub B4 A4)) R A2 B2) := rfl

lemma lH_eq : lH b c V1 V2 s1 s2 r2 z1 z2 h a0 a1 a2 k = lH0 V1 V2 s1 s2 (nmax z1 z2 * nmax z1 z2 - r2 * r2) h a0 a1 a2
    (nq (b.p0 + c.a) (b.q0 + c.b) + b.M) (ln V1 (b.p0 + c.a) (b.q0 + c.b)) (ln V2 (b.p0 + c.a) (b.q0 + c.b))
    (nq (b.p1 + c.a) (b.q1 + c.b)) (ln V1 (b.p1 + c.a) (b.q1 + c.b)) (ln V2 (b.p1 + c.a) (b.q1 + c.b))
    (nq (b.p2 + c.a) (b.q2 + c.b)) (ln V1 (b.p2 + c.a) (b.q2 + c.b)) (ln V2 (b.p2 + c.a) (b.q2 + c.b))
    (nq (b.p3 + c.a) (b.q3 + c.b)) (ln V1 (b.p3 + c.a) (b.q3 + c.b)) (ln V2 (b.p3 + c.a) (b.q3 + c.b))
    (nq (b.p4 + c.a) (b.q4 + c.b)) (ln V1 (b.p4 + c.a) (b.q4 + c.b)) (ln V2 (b.p4 + c.a) (b.q4 + c.b)) k := rfl

/-- the two parts of the sum, as real numbers -/
lemma AB_real (N L L' K R : ℕ) : ((N * (s1 + s2) + (K + R) : ℕ) : ℝ) - (Nat.shiftLeft (L + L') 72 : ℕ) = (N * s1 - L * 2 ^ 72) + (N * s2 - L' * 2 ^ 72) + (K + R) := by
  rw [shlE]; push_cast; ring

set_option maxHeartbeats 1000000 in
lemma half_fin {D : Set PQ} {v1 v2 z1 z2 zm r : ℝ} (v0 : 0 ≤ v1) (hv : v1 < v2) (v3 : v2 ≤ 1 / 3)
    (hz : ZOK v1 v2 z1 z2) (m1 : z1 ≤ zm) (m2 : z2 ≤ zm) (r0 : 0 ≤ r) (hr : r ^ 2 * nsq (dir v2) ≤ 1) (hsup : 0 ≤ zm ^ 2 - r ^ 2)
    (hS1 : √(nsq (dir v1)) ≤ (s1 : ℝ) / 2 ^ 40) (hS2 : √(nsq (dir v2)) ≤ (s2 : ℝ) / 2 ^ 40) {N0 L1 L2 N1 L11 L21 N2 L12 L22 N3 L13 L23 N4 L14 L24 K R G n : ℕ}
    (hN3 : (N3 : ℝ) = 2 * N0 - N1) (hN4 : (N4 : ℝ) = 2 * N0 - N2) (hL13 : (L13 : ℝ) = 2 * L1 - L11) (hL14 : (L14 : ℝ) = 2 * L1 - L12)
    (hL23 : (L23 : ℝ) = 2 * L2 - L21) (hL24 : (L24 : ℝ) = 2 * L2 - L22)
    (hK : K = max4 (absd (dP s2 N1 L11 + dP s1 N0 L2) (dP s1 N1 L21 + dP s2 N0 L1)) (absd (dP s2 N2 L12 + dP s1 N0 L2) (dP s1 N2 L22 + dP s2 N0 L1))
          (absd (dP s2 N3 L13 + dP s1 N0 L2) (dP s1 N3 L23 + dP s2 N0 L1)) (absd (dP s2 N4 L14 + dP s1 N0 L2) (dP s1 N4 L24 + dP s2 N0 L1)))
    (hR' : R = absd (dP s2 N0 L1) (dP s1 N0 L2)) (hR1 : 1 ≤ R)
    (hG : G = max4 (Nat.sub (N1 * (s1 + s2) + (K + R)) (Nat.shiftLeft (L11 + L21) 72)) (Nat.sub (N2 * (s1 + s2) + (K + R)) (Nat.shiftLeft (L12 + L22) 72))
      (Nat.sub (N3 * (s1 + s2) + (K + R)) (Nat.shiftLeft (L13 + L23) 72)) (Nat.sub (N4 * (s1 + s2) + (K + R)) (Nat.shiftLeft (L14 + L24) 72)))
    (hn : n = max4 (Nat.sub (Nat.shiftLeft (L11 + L21) 72) (N1 * (s1 + s2) + (K + R))) (Nat.sub (Nat.shiftLeft (L12 + L22) 72) (N2 * (s1 + s2) + (K + R)))
      (Nat.sub (Nat.shiftLeft (L13 + L23) 72) (N3 * (s1 + s2) + (K + R))) (Nat.sub (Nat.shiftLeft (L14 + L24) 72) (N4 * (s1 + s2) + (K + R)))) :
    (((Nat.shiftLeft (L1 + L2) 72 : ℕ) : ℝ) - (N0 * (s1 + s2) + (K + R) : ℕ) ≤ n ∧ ((Nat.shiftLeft (L11 + L21) 72 : ℕ) : ℝ) - (N1 * (s1 + s2) + (K + R) : ℕ) ≤ n ∧
      ((Nat.shiftLeft (L12 + L22) 72 : ℕ) : ℝ) - (N2 * (s1 + s2) + (K + R) : ℕ) ≤ n) ∧
    ∀ {z : PQ} (_ : z ∈ D) {s t : ℝ} (_ : |s| + |t| ≤ 1)
      (_ : (nsq z * (s1 / 2 ^ 40) - 2 * ip (dir v1) z) * 2 ^ 120 ≤ af (N0 * s1 - L1 * 2 ^ 72) (N1 * s1 - L11 * 2 ^ 72) (N2 * s1 - L12 * 2 ^ 72) s t)
      (_ : (nsq z * (s2 / 2 ^ 40) - 2 * ip (dir v2) z) * 2 ^ 120 ≤ af (N0 * s2 - L2 * 2 ^ 72) (N1 * s2 - L21 * 2 ^ 72) (N2 * s2 - L22 * 2 ^ 72) s t),
      volume.real (KD D ∩ Cone v1 v2) ≤ (v2 - v1) / 2 * af (hR (zm ^ 2 - r ^ 2) G n R ((N0 * (s1 + s2) + (K + R) : ℕ) - (Nat.shiftLeft (L1 + L2) 72 : ℕ)))
        (hR (zm ^ 2 - r ^ 2) G n R ((N1 * (s1 + s2) + (K + R) : ℕ) - (Nat.shiftLeft (L11 + L21) 72 : ℕ)))
        (hR (zm ^ 2 - r ^ 2) G n R ((N2 * (s1 + s2) + (K + R) : ℕ) - (Nat.shiftLeft (L12 + L22) 72 : ℕ))) s t := by
  obtain ⟨k1, k2, -, -⟩ := le_max4 (absd (dP s2 N1 L11 + dP s1 N0 L2) (dP s1 N1 L21 + dP s2 N0 L1)) (absd (dP s2 N2 L12 + dP s1 N0 L2) (dP s1 N2 L22 + dP s2 N0 L1))
          (absd (dP s2 N3 L13 + dP s1 N0 L2) (dP s1 N3 L23 + dP s2 N0 L1)) (absd (dP s2 N4 L14 + dP s1 N0 L2) (dP s1 N4 L24 + dP s2 N0 L1))
  rw [← hK] at k1 k2
  replace k1 : ((absd (dP s2 N1 L11 + dP s1 N0 L2) (dP s1 N1 L21 + dP s2 N0 L1) : ℕ) : ℝ) ≤ K := Nat.cast_le.2 k1
  replace k2 : ((absd (dP s2 N2 L12 + dP s1 N0 L2) (dP s1 N2 L22 + dP s2 N0 L1) : ℕ) : ℝ) ≤ K := Nat.cast_le.2 k2
  rw [absd_real, Nat.cast_add, Nat.cast_add, dP_real, dP_real, dP_real, dP_real] at k1 k2
  have hRr : (R : ℝ) = |((N0 : ℝ) * s2 - L2 * 2 ^ 72) - (N0 * s1 - L1 * 2 ^ 72)| := by
    rw [hR', absd_real, dP_real, dP_real]; congr 1; ring
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1
  have g := max4_real (A1 := N1 * (s1 + s2) + (K + R)) (B1 := Nat.shiftLeft (L11 + L21) 72) (A2 := N2 * (s1 + s2) + (K + R)) (B2 := Nat.shiftLeft (L12 + L22) 72)
    (A3 := N3 * (s1 + s2) + (K + R)) (B3 := Nat.shiftLeft (L13 + L23) 72) (A4 := N4 * (s1 + s2) + (K + R)) (B4 := Nat.shiftLeft (L14 + L24) 72)
  have m := max4_real (B1 := N1 * (s1 + s2) + (K + R)) (A1 := Nat.shiftLeft (L11 + L21) 72) (B2 := N2 * (s1 + s2) + (K + R)) (A2 := Nat.shiftLeft (L12 + L22) 72)
    (B3 := N3 * (s1 + s2) + (K + R)) (A3 := Nat.shiftLeft (L13 + L23) 72) (B4 := N4 * (s1 + s2) + (K + R)) (A4 := Nat.shiftLeft (L14 + L24) 72)
  rw [← hG] at g
  rw [← hn] at m
  clear hG hn hK hR'
  have e0 := AB_real (s1 := s1) (s2 := s2) N0 L1 L2 K R
  have e1 := AB_real (s1 := s1) (s2 := s2) N1 L11 L21 K R
  have e2 := AB_real (s1 := s1) (s2 := s2) N2 L12 L22 K R
  have e3 := AB_real (s1 := s1) (s2 := s2) N3 L13 L23 K R
  have e4 := AB_real (s1 := s1) (s2 := s2) N4 L14 L24 K R
  rw [e0, e1, e2]
  rw [e1, e2, e3, e4] at g
  obtain ⟨g1, g2, g3, g4⟩ := g
  obtain ⟨n1, n2, n3, n4⟩ := m
  rw [← neg_sub, e1] at n1
  rw [← neg_sub, e2] at n2
  rw [← neg_sub, e3] at n3
  rw [← neg_sub, e4] at n4
  rw [hN3, hL13, hL23] at g3 n3
  rw [hN4, hL14, hL24] at g4 n4
  have q0 : ((Nat.shiftLeft (L1 + L2) 72 : ℕ) : ℝ) - (N0 * (s1 + s2) + (K + R) : ℕ) = -((N0 * s1 - L1 * 2 ^ 72) + (N0 * s2 - L2 * 2 ^ 72) + (K + R)) := by rw [← e0]; ring
  have q1 : ((Nat.shiftLeft (L11 + L21) 72 : ℕ) : ℝ) - (N1 * (s1 + s2) + (K + R) : ℕ) = -((N1 * s1 - L11 * 2 ^ 72) + (N1 * s2 - L21 * 2 ^ 72) + (K + R)) := by rw [← e1]; ring
  have q2 : ((Nat.shiftLeft (L12 + L22) 72 : ℕ) : ℝ) - (N2 * (s1 + s2) + (K + R) : ℕ) = -((N2 * s1 - L12 * 2 ^ 72) + (N2 * s2 - L22 * 2 ^ 72) + (K + R)) := by rw [← e2]; ring
  rw [q0, q1, q2]
  clear q0 q1 q2 e0 e1 e2 e3 e4 hN3 hN4 hL13 hL14 hL23 hL24
  have u1 : 2 * ((N0 : ℝ) * s1 - L1 * 2 ^ 72) - (N1 * s1 - L11 * 2 ^ 72) = (2 * N0 - N1) * s1 - (2 * L1 - L11) * 2 ^ 72 := by ring
  have u2 : 2 * ((N0 : ℝ) * s2 - L2 * 2 ^ 72) - (N1 * s2 - L21 * 2 ^ 72) = (2 * N0 - N1) * s2 - (2 * L2 - L21) * 2 ^ 72 := by ring
  have u3 : 2 * ((N0 : ℝ) * s1 - L1 * 2 ^ 72) - (N2 * s1 - L12 * 2 ^ 72) = (2 * N0 - N2) * s1 - (2 * L1 - L12) * 2 ^ 72 := by ring
  have u4 : 2 * ((N0 : ℝ) * s2 - L2 * 2 ^ 72) - (N2 * s2 - L22 * 2 ^ 72) = (2 * N0 - N2) * s2 - (2 * L2 - L22) * 2 ^ 72 := by ring
  rw [← u1, ← u2] at g3 n3
  rw [← u3, ← u4] at g4 n4
  clear u1 u2 u3 u4
  have w1 : (N1 : ℝ) * s2 + L11 * 2 ^ 72 + (N0 * s1 + L2 * 2 ^ 72) - (N1 * s1 + L21 * 2 ^ 72 + (N0 * s2 + L1 * 2 ^ 72)) =
      (N1 * s2 - L21 * 2 ^ 72) - (N1 * s1 - L11 * 2 ^ 72) - ((N0 * s2 - L2 * 2 ^ 72) - (N0 * s1 - L1 * 2 ^ 72)) := by ring
  have w2 : (N2 : ℝ) * s2 + L12 * 2 ^ 72 + (N0 * s1 + L2 * 2 ^ 72) - (N2 * s1 + L22 * 2 ^ 72 + (N0 * s2 + L1 * 2 ^ 72)) =
      (N2 * s2 - L22 * 2 ^ 72) - (N2 * s1 - L12 * 2 ^ 72) - ((N0 * s2 - L2 * 2 ^ 72) - (N0 * s1 - L1 * 2 ^ 72)) := by ring
  rw [w1] at k1
  rw [w2] at k2
  clear w1 w2
  have hg0 : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  generalize (G : ℝ) = G at *
  generalize (n : ℝ) = n at *
  generalize (K : ℝ) = K at *
  generalize (R : ℝ) = R at *
  generalize (N0 : ℝ) * s1 - L1 * 2 ^ 72 = a0 at *
  generalize (N1 : ℝ) * s1 - L11 * 2 ^ 72 = a1 at *
  generalize (N2 : ℝ) * s1 - L12 * 2 ^ 72 = a2 at *
  generalize (N0 : ℝ) * s2 - L2 * 2 ^ 72 = b0 at *
  generalize (N1 : ℝ) * s2 - L21 * 2 ^ 72 = b1 at *
  generalize (N2 : ℝ) * s2 - L22 * 2 ^ 72 = b2 at *
  refine ⟨⟨by linarith, n1, n2⟩, fun {z} hzD {s t} hst h1 h2 => ?_⟩
  subst hRr
  have key := half_real (lam := 2 ^ 120) (by positivity) v0 hv v3 hz m1 m2 r0 hr hsup hS1 hS2 hzD hst h1 h2 hR0 k1 k2 hg0 hn0 g1 g2 (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  refine key.trans (le_of_eq ?_)
  unfold hR af; ring

lemma ln_pos {V P Q a b : ℕ} (h : 1 ≤ ln V (P + a) (Q + b)) : 0 < ip (dV V) (xr P Q + xr a b) ∧ (ln V (P + a) (Q + b) : ℝ) = ip (dV V) (xr P Q + xr a b) * 2 ^ 49 := by
  have e := ln_real V P Q a b
  have h' : (1 : ℝ) ≤ (ln V (P + a) (Q + b) : ℝ) := by exact_mod_cast h
  have : 0 < ip (dV V) (xr P Q + xr a b) := by
    by_contra hh
    rw [max_eq_right (not_lt.1 hh)] at e
    norm_num at e; linarith
  exact ⟨this, by rw [e, max_eq_left this.le]⟩

lemma nsq_af {M : ℝ} {l : PQ} {s t : ℝ} (m1 : nsq w1 = M) (m2 : nsq w2 = M) (hst : |s| + |t| ≤ 1) :
    nsq (pt x0 w1 w2 s t + l) ≤ af (nsq (x0 + l) + M) (nsq (x0 + l + w1)) (nsq (x0 + l + w2)) s t := by
  rw [nsq_pt, nsq_plus (x0 + l) w1, nsq_plus (x0 + l) w2, m1, m2]
  have := nsq_box hst m1 m2
  unfold af; linarith


end
end SigmaFourteen.PartG
