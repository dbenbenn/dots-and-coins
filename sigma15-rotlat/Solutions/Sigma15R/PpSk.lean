import Solutions.Sigma15R.PpSj
/-! # Polynomial side: Horner's rule, soundness -/
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace SigmaFifteen.FarR.Pair.Pp
open Finset

abbrev F42 (x : Int64) : Prop := |vr x| ≤ 1099511627776
theorem vrn (n : ℕ) (h : n < 1000) : vr (Int64.ofNat n) = n ∧ |vr (Int64.ofNat n)| ≤ n := by
  have e : vr (Int64.ofNat n) = n := by unfold vr; rw [Int64.toInt_ofNat_of_lt (by omega)]; push_cast; rfl
  exact ⟨e, by rw [e, abs_of_nonneg (by positivity)]⟩

/-- `a + p c`: value and rounding -/
theorem lin_v {a p c : Int64} (ha : F42 a) (hp : F42 p) (hc : |vr c| ≤ 786432) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ vr (a + m19 p c) = vr a + vr p * (vr c / 2 ^ 19) - θ := by
  obtain ⟨m1, m2⟩ := m19_v hp hc (by norm_num)
  have b := m19_b (M := 1099511627776) (N := 1649267441664) (by push_cast; exact hp) hc (by norm_num) (by norm_num)
  obtain ⟨e, -⟩ := vr_add ha b (by norm_num)
  refine ⟨vr p * (vr c / 2 ^ 19) - vr (m19 p c), ?_, ?_, by rw [e]; ring⟩ <;> rw [show vr p * (vr c / 2 ^ 19) = vr p * vr c / 2 ^ 19 by ring] <;> linarith
/-- the remainder of the previous step -/
theorem rem_v {r e : Int64} (hr : F42 r) (he : |vr e| ≤ 786432) : vr r * (vr e / 2 ^ 19) ≤ vr (m19 r e) + 1 ∧ |vr (m19 r e)| ≤ 1649267441664 := by
  obtain ⟨m1, m2⟩ := m19_v hr he (by norm_num)
  have b := m19_b (M := 1099511627776) (N := 1649267441664) (by push_cast; exact hr) he (by norm_num) (by norm_num)
  exact ⟨by rw [show vr r * (vr e / 2 ^ 19) = vr r * vr e / 2 ^ 19 by ring]; exact m2.le, by push_cast at b; exact b⟩

theorem a00 {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : |θ| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
theorem a01 {θ d : ℝ}  (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {e : ℝ} (hd : |d| ≤ e) : |θ * d| ≤ e := by rw [abs_mul, abs_of_nonneg h0]; exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans hd
theorem sum3 {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) : |a + b + c| ≤ A + B + C := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)

theorem pwd {a : ℝ} (ha : |a| ≤ 3 / 2) : |a ^ 2| ≤ 9 / 4 := by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans (by norm_num)
/-- the form in one variable -/
def M1 (p : J1) (d F : ℝ) : Prop := p.ok = true → F42 p.v ∧ F42 p.g ∧ F42 p.h ∧ F42 p.r ∧ |2 ^ 28 * F - (vr p.v + vr p.g * d + vr p.h * d ^ 2)| ≤ vr p.r
/-- what is known of a variable: center `c`, `e ≥ |c| + Δ` -/
structure VarOK (c e : Int64) (d : ℝ) : Prop where
  hc : |vr c| ≤ 786432
  he : |vr e| ≤ 786432
  hd : |d| ≤ 3 / 2
  hu : |vr c / 2 ^ 19 + d| ≤ vr e / 2 ^ 19
structure DOK (D : Int64) (t : ℝ) : Prop where
  l : |t| * 2 ^ 30 ≤ vr D
  u : vr D ≤ 3623880000

theorem DOK.b {h D : Int64} {t : ℝ} (q : DOK D t) (hh : F42 h) : |vr h * t| ≤ vr (hD h D) ∧ |vr (hD h D)| ≤ 3711000000000 := by
  rw [abs_mul]; exact hD_v hh q.l (abs_nonneg t) q.u
theorem rem_le {r e : Int64} {c : ℝ} {ρ x : ℝ} (hr : F42 r) (he : |vr e| ≤ 786432) (h1 : |ρ| ≤ vr r) (h2 : |x| ≤ vr e / 2 ^ 19) : |ρ * x| ≤ vr (m19 r e) + 1 := by
  rw [abs_mul]; exact (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)).trans (rem_v hr he).1

theorem st1_mem {c e D a : Int64} {p : J1} {d F : ℝ} (hp : M1 p d F) (hv : VarOK c e d) (hD : DOK D (d ^ 3)) (ha : F42 a) :
    M1 (st1 c e D a p) d (vr a / 2 ^ 28 + F * (vr c / 2 ^ 19 + d)) := by
  intro h
  unfold st1 at h ⊢; dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩ := h
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp k0
  refine ⟨f42_v k1, f42_v k2, f42_v k3, f42_v k4, ?_⟩
  obtain ⟨x1, x1a, x1b, e1⟩ := lin_v ha p1 hv.hc
  obtain ⟨x2, x2a, x2b, e2⟩ := lin_v p1 p2 hv.hc
  obtain ⟨x3, x3a, x3b, e3⟩ := lin_v p2 p3 hv.hc
  obtain ⟨-, r2⟩ := rem_v p4 hv.he
  obtain ⟨q1, q2⟩ := hD.b p3
  obtain ⟨s1, s2⟩ := vr_add r2 q2 (by norm_num)
  obtain ⟨s3, -⟩ := vr_add s2 (vrn 6 (by norm_num)).2 (by norm_num)
  have s3 : vr (m19 p.r e + Pp.hD p.h D + 6) = vr (m19 p.r e) + vr (Pp.hD p.h D) + 6 := by rw [← s1]; exact s3.trans (by rw [(vrn 6 (by norm_num)).1]; norm_num)
  rw [e1, e2, e3, s3]
  set γ := vr c / 2 ^ 19
  have R := rem_le (c := 0) p4 hv.he p5 hv.hu
  have i : 2 ^ 28 * (vr a / 2 ^ 28 + F * (γ + d)) - (vr a + vr p.v * γ - x1 + (vr p.v + vr p.g * γ - x2) * d + (vr p.g + vr p.h * γ - x3) * d ^ 2) =
      (2 ^ 28 * F - (vr p.v + vr p.g * d + vr p.h * d ^ 2)) * (γ + d) + vr p.h * d ^ 3 + (x1 + x2 * d + x3 * d ^ 2) := by ring
  rw [i]
  have d2 := pwd hv.hd
  have T := sum3 (a00 x1a x1b) (a01 x2a x2b hv.hd) (a01 x3a x3b d2)
  exact (sum3 R q1 T).trans (by linarith)

theorem pU_mem {c e D : Int64} {A : Array Int64} {o : ℕ} {d : ℝ} (hv : VarOK c e d) (hD : DOK D (d ^ 3)) : ∀ (n : ℕ) (p : J1) (F : ℝ), (∀ i < n, F42 A[o + i]!) → M1 p d F →
    M1 (pU c e D A o n p) d (∑ i ∈ range n, vr A[o + i]! / 2 ^ 28 * (vr c / 2 ^ 19 + d) ^ i + F * (vr c / 2 ^ 19 + d) ^ n)
  | 0, p, F, _, hp => by simpa [pU] using hp
  | n + 1, p, F, hA, hp => by
    have := pU_mem hv hD n _ _ (fun i hi => hA i (by omega)) (st1_mem hp hv hD (hA n (by omega)))
    unfold pU; convert this using 1; rw [sum_range_succ]; ring
theorem rowU_mem {c e D : Int64} {A : Array Int64} {o n : ℕ} {d : ℝ} (hv : VarOK c e d) (hD : DOK D (d ^ 3)) (hA : ∀ i ≤ n, F42 A[o + i]!) :
    M1 (rowU c e D A o n) d (∑ i ∈ range (n + 1), vr A[o + i]! / 2 ^ 28 * (vr c / 2 ^ 19 + d) ^ i) := by
  have z : vr 0 = 0 := by unfold vr; simp
  have := pU_mem hv hD n ⟨A[o + n]!, 0, 0, 0, f42 A[o + n]!⟩ (vr A[o + n]! / 2 ^ 28) (fun i hi => hA i hi.le) (fun h => ⟨hA n le_rfl, by simp [F42, z], by simp [F42, z], by simp [F42, z], by
    dsimp only; rw [z, show 2 ^ 28 * (vr A[o + n]! / 2 ^ 28) - (vr A[o + n]! + 0 * d + 0 * d ^ 2) = 0 by ring, abs_zero]⟩)
  unfold rowU; rw [sum_range_succ]; exact this

/-- the form in two variables -/
def M2 (p : J2) (d1 d2 F : ℝ) : Prop := p.ok = true → F42 p.v ∧ F42 p.g1 ∧ F42 p.g2 ∧ F42 p.h11 ∧ F42 p.h12 ∧ F42 p.h22 ∧ F42 p.r ∧
  |2 ^ 28 * F - (vr p.v + vr p.g1 * d1 + vr p.g2 * d2 + vr p.h11 * d1 ^ 2 + vr p.h12 * (d1 * d2) + vr p.h22 * d2 ^ 2)| ≤ vr p.r

theorem abs3 {a b c : ℝ} : |a + b + c| ≤ |a| + |b| + |c| := sum3 le_rfl le_rfl le_rfl
theorem muld {a b : ℝ} (ha : |a| ≤ 3 / 2) (hb : |b| ≤ 3 / 2) : |a * b| ≤ 9 / 4 := by rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
theorem mul1 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb
theorem pw2 {a : ℝ} (ha : |a| ≤ 1) : |a ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha

theorem st2_mem {c e D1 D2 D3 : Int64} {a : J1} {p : J2} {d1 d2 G F : ℝ} (hp : M2 p d1 d2 F) (ha : M1 a d1 G) (h1 : |d1| ≤ 3 / 2) (hv : VarOK c e d2)
    (hD1 : DOK D1 (d1 ^ 2 * d2)) (hD2 : DOK D2 (d1 * d2 ^ 2)) (hD3 : DOK D3 (d2 ^ 3)) : M2 (st2 c e D1 D2 D3 a p) d1 d2 (G + F * (vr c / 2 ^ 19 + d2)) := by
  intro h
  unfold st2 at h ⊢; dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨k0, ka⟩, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩ := h
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hp k0
  obtain ⟨b1, b2, b3, b4, b5⟩ := ha ka
  refine ⟨f42_v k1, f42_v k2, f42_v k3, f42_v k4, f42_v k5, f42_v k6, f42_v k7, ?_⟩
  obtain ⟨x1, x1a, x1b, e1⟩ := lin_v b1 p1 hv.hc
  obtain ⟨x2, x2a, x2b, e2⟩ := lin_v b2 p2 hv.hc
  obtain ⟨x3, x3a, x3b, e3⟩ := lin_v p1 p3 hv.hc
  obtain ⟨x4, x4a, x4b, e4⟩ := lin_v b3 p4 hv.hc
  obtain ⟨x5, x5a, x5b, e5⟩ := lin_v p2 p5 hv.hc
  obtain ⟨x6, x6a, x6b, e6⟩ := lin_v p3 p6 hv.hc
  obtain ⟨-, r2⟩ := rem_v p7 hv.he
  obtain ⟨q1, q1'⟩ := hD1.b p4; obtain ⟨q2, q2'⟩ := hD2.b p5; obtain ⟨q3, q3'⟩ := hD3.b p6
  obtain ⟨s1, t1⟩ := vr_add b4 r2 (by norm_num)
  obtain ⟨s2, t2⟩ := vr_add t1 q1' (by norm_num)
  obtain ⟨s3, t3⟩ := vr_add t2 q2' (by norm_num)
  obtain ⟨s4, t4⟩ := vr_add t3 q3' (by norm_num)
  obtain ⟨s5, -⟩ := vr_add t4 (vrn 12 (by norm_num)).2 (by norm_num)
  have s5 : vr (a.r + m19 p.r e + hD p.h11 D1 + hD p.h12 D2 + hD p.h22 D3 + 12) = vr a.r + vr (m19 p.r e) + vr (hD p.h11 D1) + vr (hD p.h12 D2) + vr (hD p.h22 D3) + 12 := by
    rw [← s1, ← s2, ← s3, ← s4]; exact s5.trans (by rw [(vrn 12 (by norm_num)).1]; norm_num)
  rw [e1, e2, e3, e4, e5, e6, s5]
  set γ := vr c / 2 ^ 19
  have R := rem_le (c := 0) p7 hv.he p8 hv.hu
  have i : 2 ^ 28 * (G + F * (γ + d2)) - (vr a.v + vr p.v * γ - x1 + (vr a.g + vr p.g1 * γ - x2) * d1 + (vr p.v + vr p.g2 * γ - x3) * d2 + (vr a.h + vr p.h11 * γ - x4) * d1 ^ 2 + (vr p.g1 + vr p.h12 * γ - x5) * (d1 * d2) + (vr p.g2 + vr p.h22 * γ - x6) * d2 ^ 2) =
      ((2 ^ 28 * G - (vr a.v + vr a.g * d1 + vr a.h * d1 ^ 2)) + (2 ^ 28 * F - (vr p.v + vr p.g1 * d1 + vr p.g2 * d2 + vr p.h11 * d1 ^ 2 + vr p.h12 * (d1 * d2) + vr p.h22 * d2 ^ 2)) * (γ + d2))
      + (vr p.h11 * (d1 ^ 2 * d2) + vr p.h12 * (d1 * d2 ^ 2) + vr p.h22 * d2 ^ 3) + ((x1 + x2 * d1 + x3 * d2) + (x4 * d1 ^ 2 + x5 * (d1 * d2) + x6 * d2 ^ 2)) := by ring
  rw [i]
  have T1 := sum3 (a00 x1a x1b) (a01 x2a x2b h1) (a01 x3a x3b hv.hd)
  have T2 := sum3 (a01 x4a x4b (pwd h1)) (a01 x5a x5b (muld h1 hv.hd)) (a01 x6a x6b (pwd hv.hd))
  exact (sum3 ((abs_add_le _ _).trans (add_le_add b5 R)) (sum3 q1 q2 q3) ((abs_add_le _ _).trans (add_le_add T1 T2))).trans (by linarith)

/-- the data of a cell at a point -/
structure ClOK (q : Cl) (d1 d2 d3 : ℝ) : Prop where
  v1 : VarOK q.c1 q.e1 d1
  v2 : VarOK q.c2 q.e2 d2
  v3 : VarOK q.c3 q.e3 d3
  d111 : DOK q.d111 (d1 ^ 3)
  d112 : DOK q.d112 (d1 ^ 2 * d2)
  d122 : DOK q.d122 (d1 * d2 ^ 2)
  d222 : DOK q.d222 (d2 ^ 3)
  d113 : DOK q.d113 (d1 ^ 2 * d3)
  d123 : DOK q.d123 (d1 * d2 * d3)
  d223 : DOK q.d223 (d2 ^ 2 * d3)
  d133 : DOK q.d133 (d1 * d3 ^ 2)
  d233 : DOK q.d233 (d2 * d3 ^ 2)
  d333 : DOK q.d333 (d3 ^ 3)

/-- the sum in the first variable -/
def SU (A : Array Int64) (o n : ℕ) (u : ℝ) : ℝ := ∑ i ∈ range (n + 1), vr A[o + i]! / 2 ^ 28 * u ^ i
theorem pV_mem {q : Cl} {A : Array Int64} {o t : ℕ} {d1 d2 d3 : ℝ} (hq : ClOK q d1 d2 d3) (hA : ∀ i : ℕ, F42 A[i]!) : ∀ (n : ℕ) (p : J2) (F : ℝ), M2 p d1 d2 F →
    M2 (pV q A o t n p) d1 d2 (∑ j ∈ range n, SU A (o + 8 * j) (t - j) (vr q.c1 / 2 ^ 19 + d1) * (vr q.c2 / 2 ^ 19 + d2) ^ j + F * (vr q.c2 / 2 ^ 19 + d2) ^ n)
  | 0, p, F, hp => by simpa [pV] using hp
  | n + 1, p, F, hp => by
    have := pV_mem hq hA (o := o) (t := t) n _ _ (st2_mem hp (rowU_mem (n := t - n) (o := o + 8 * n) hq.v1 hq.d111 fun i _ => hA _) hq.v1.hd hq.v2 hq.d112 hq.d122 hq.d222)
    unfold pV; convert this using 1; rw [sum_range_succ]; unfold SU; ring
def SV (A : Array Int64) (o t : ℕ) (u v : ℝ) : ℝ := ∑ j ∈ range (t + 1), SU A (o + 8 * j) (t - j) u * v ^ j
theorem z0 : vr 0 = 0 := by unfold vr; simp
theorem F0 : F42 0 := by unfold F42; rw [z0, abs_zero]; norm_num
theorem j12_mem {a : J1} {d1 d2 F : ℝ} (h : M1 a d1 F) : M2 (j12 a) d1 d2 F := fun k => by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h k
  refine ⟨a1, a2, F0, a3, F0, F0, a4, ?_⟩
  unfold j12; dsimp only; rw [z0]; convert a5 using 2; ring
theorem rowV_mem {q : Cl} {A : Array Int64} {o t : ℕ} {d1 d2 d3 : ℝ} (hq : ClOK q d1 d2 d3) (hA : ∀ i : ℕ, F42 A[i]!) :
    M2 (rowV q A o t) d1 d2 (SV A o t (vr q.c1 / 2 ^ 19 + d1) (vr q.c2 / 2 ^ 19 + d2)) := by
  have := pV_mem hq hA (o := o) (t := t) t _ _ (j12_mem (d2 := d2) (rowU_mem (n := 0) (o := o + 8 * t) hq.v1 hq.d111 fun i _ => hA _))
  unfold rowV SV; rw [sum_range_succ, Nat.sub_self]; exact this

/-- the form in three variables -/
def M3 (p : J3) (d1 d2 d3 F : ℝ) : Prop := p.ok = true → (F42 p.v ∧ F42 p.g1 ∧ F42 p.g2 ∧ F42 p.g3 ∧ F42 p.h11 ∧ F42 p.h12 ∧ F42 p.h13 ∧ F42 p.h22 ∧ F42 p.h23 ∧ F42 p.h33 ∧ F42 p.r) ∧
  |2 ^ 28 * F - (vr p.v + vr p.g1 * d1 + vr p.g2 * d2 + vr p.g3 * d3 + vr p.h11 * d1 ^ 2 + vr p.h12 * (d1 * d2) + vr p.h13 * (d1 * d3) + vr p.h22 * d2 ^ 2 + vr p.h23 * (d2 * d3) + vr p.h33 * d3 ^ 2)| ≤ vr p.r

theorem st3_mem {q : Cl} {a : J2} {p : J3} {d1 d2 d3 G F : ℝ} (hq : ClOK q d1 d2 d3) (hp : M3 p d1 d2 d3 F) (ha : M2 a d1 d2 G) : M3 (st3 q a p) d1 d2 d3 (G + F * (vr q.c3 / 2 ^ 19 + d3)) := by
  intro h
  unfold st3 at h ⊢; dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k0, ka⟩, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩ := h
  obtain ⟨⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩, p12⟩ := hp k0
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := ha ka
  refine ⟨⟨f42_v k1, f42_v k2, f42_v k3, f42_v k4, f42_v k5, f42_v k6, f42_v k7, f42_v k8, f42_v k9, f42_v k10, f42_v k11⟩, ?_⟩
  have hv := hq.v3; have h1 := hq.v1.hd; have h2 := hq.v2.hd; have h3 := hv.hd
  obtain ⟨x1, x1a, x1b, e1⟩ := lin_v b1 p1 hv.hc
  obtain ⟨x2, x2a, x2b, e2⟩ := lin_v b2 p2 hv.hc
  obtain ⟨x3, x3a, x3b, e3⟩ := lin_v b3 p3 hv.hc
  obtain ⟨x4, x4a, x4b, e4⟩ := lin_v p1 p4 hv.hc
  obtain ⟨x5, x5a, x5b, e5⟩ := lin_v b4 p5 hv.hc
  obtain ⟨x6, x6a, x6b, e6⟩ := lin_v b5 p6 hv.hc
  obtain ⟨x7, x7a, x7b, e7⟩ := lin_v p2 p7 hv.hc
  obtain ⟨x8, x8a, x8b, e8⟩ := lin_v b6 p8 hv.hc
  obtain ⟨x9, x9a, x9b, e9⟩ := lin_v p3 p9 hv.hc
  obtain ⟨x0, x0a, x0b, e0⟩ := lin_v p4 p10 hv.hc
  obtain ⟨-, r2⟩ := rem_v p11 hv.he
  obtain ⟨q1, q1'⟩ := hq.d113.b p5; obtain ⟨q2, q2'⟩ := hq.d123.b p6; obtain ⟨q3, q3'⟩ := hq.d223.b p8
  obtain ⟨q4, q4'⟩ := hq.d133.b p7; obtain ⟨q5, q5'⟩ := hq.d233.b p9; obtain ⟨q6, q6'⟩ := hq.d333.b p10
  obtain ⟨s1, t1⟩ := vr_add b7 r2 (by norm_num)
  obtain ⟨s2, t2⟩ := vr_add t1 q1' (by norm_num)
  obtain ⟨s3, t3⟩ := vr_add t2 q2' (by norm_num)
  obtain ⟨s4, t4⟩ := vr_add t3 q3' (by norm_num)
  obtain ⟨s5, t5⟩ := vr_add t4 q4' (by norm_num)
  obtain ⟨s6, t6⟩ := vr_add t5 q5' (by norm_num)
  obtain ⟨s7, t7⟩ := vr_add t6 q6' (by norm_num)
  obtain ⟨s8, -⟩ := vr_add t7 (vrn 20 (by norm_num)).2 (by norm_num)
  have s8 : vr (a.r + m19 p.r q.e3 + hD p.h11 q.d113 + hD p.h12 q.d123 + hD p.h22 q.d223 + hD p.h13 q.d133 + hD p.h23 q.d233 + hD p.h33 q.d333 + 20) =
      vr a.r + vr (m19 p.r q.e3) + vr (hD p.h11 q.d113) + vr (hD p.h12 q.d123) + vr (hD p.h22 q.d223) + vr (hD p.h13 q.d133) + vr (hD p.h23 q.d233) + vr (hD p.h33 q.d333) + 20 := by
    rw [← s1, ← s2, ← s3, ← s4, ← s5, ← s6, ← s7]; exact s8.trans (by rw [(vrn 20 (by norm_num)).1]; norm_num)
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e0, s8]
  set γ := vr q.c3 / 2 ^ 19
  have R := rem_le (c := 0) p11 hv.he p12 hv.hu
  have i : 2 ^ 28 * (G + F * (γ + d3)) - (vr a.v + vr p.v * γ - x1 + (vr a.g1 + vr p.g1 * γ - x2) * d1 + (vr a.g2 + vr p.g2 * γ - x3) * d2 + (vr p.v + vr p.g3 * γ - x4) * d3 + (vr a.h11 + vr p.h11 * γ - x5) * d1 ^ 2
        + (vr a.h12 + vr p.h12 * γ - x6) * (d1 * d2) + (vr p.g1 + vr p.h13 * γ - x7) * (d1 * d3) + (vr a.h22 + vr p.h22 * γ - x8) * d2 ^ 2 + (vr p.g2 + vr p.h23 * γ - x9) * (d2 * d3) + (vr p.g3 + vr p.h33 * γ - x0) * d3 ^ 2) =
      ((2 ^ 28 * G - (vr a.v + vr a.g1 * d1 + vr a.g2 * d2 + vr a.h11 * d1 ^ 2 + vr a.h12 * (d1 * d2) + vr a.h22 * d2 ^ 2))
        + (2 ^ 28 * F - (vr p.v + vr p.g1 * d1 + vr p.g2 * d2 + vr p.g3 * d3 + vr p.h11 * d1 ^ 2 + vr p.h12 * (d1 * d2) + vr p.h13 * (d1 * d3) + vr p.h22 * d2 ^ 2 + vr p.h23 * (d2 * d3) + vr p.h33 * d3 ^ 2)) * (γ + d3))
      + ((vr p.h11 * (d1 ^ 2 * d3) + vr p.h12 * (d1 * d2 * d3) + vr p.h22 * (d2 ^ 2 * d3)) + (vr p.h13 * (d1 * d3 ^ 2) + vr p.h23 * (d2 * d3 ^ 2) + vr p.h33 * d3 ^ 3))
      + ((x1 + x2 * d1 + x3 * d2) + (x4 * d3 + x5 * d1 ^ 2 + x6 * (d1 * d2)) + ((x7 * (d1 * d3) + x8 * d2 ^ 2 + x9 * (d2 * d3)) + x0 * d3 ^ 2)) := by ring
  rw [i]
  have T1 := sum3 (a00 x1a x1b) (a01 x2a x2b h1) (a01 x3a x3b h2)
  have T2 := sum3 (a01 x4a x4b h3) (a01 x5a x5b (pwd h1)) (a01 x6a x6b (muld h1 h2))
  have T3 := sum3 (a01 x7a x7b (muld h1 h3)) (a01 x8a x8b (pwd h2)) (a01 x9a x9b (muld h2 h3))
  have T4 := a01 x0a x0b (pwd h3)
  exact (sum3 ((abs_add_le _ _).trans (add_le_add b8 R)) ((abs_add_le _ _).trans (add_le_add (sum3 q1 q2 q3) (sum3 q4 q5 q6))) (sum3 T1 T2 ((abs_add_le _ _).trans (add_le_add T3 T4)))).trans (by linarith)

theorem pW_mem {q : Cl} {A : Array Int64} {d1 d2 d3 : ℝ} (hq : ClOK q d1 d2 d3) (hA : ∀ i : ℕ, F42 A[i]!) : ∀ (n : ℕ) (p : J3) (F : ℝ), M3 p d1 d2 d3 F →
    M3 (pW q A n p) d1 d2 d3 (∑ k ∈ range n, SV A (64 * k) (7 - k) (vr q.c1 / 2 ^ 19 + d1) (vr q.c2 / 2 ^ 19 + d2) * (vr q.c3 / 2 ^ 19 + d3) ^ k + F * (vr q.c3 / 2 ^ 19 + d3) ^ n)
  | 0, p, F, hp => by simpa [pW] using hp
  | n + 1, p, F, hp => by
    have := pW_mem hq hA n _ _ (st3_mem hq hp (rowV_mem (o := 64 * n) (t := 7 - n) hq hA))
    unfold pW; convert this using 1; rw [sum_range_succ]; ring
theorem j23_mem {a : J2} {d1 d2 d3 F : ℝ} (h : M2 a d1 d2 F) : M3 (j23 a) d1 d2 d3 F := fun k => by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h k
  refine ⟨⟨a1, a2, a3, F0, a4, a5, F0, a6, F0, F0, a7⟩, ?_⟩
  unfold j23; dsimp only; rw [z0]; convert a8 using 2; ring

/-- **the polynomial at the center of the cell** -/
theorem poly_mem {q : Cl} {A : Array Int64} {d1 d2 d3 : ℝ} (hq : ClOK q d1 d2 d3) (hA : ∀ i : ℕ, F42 A[i]!) :
    M3 (poly q A) d1 d2 d3 (T3 fun k j i => vr A[64 * k + 8 * j + i]! / 2 ^ 28 * ((vr q.c1 / 2 ^ 19 + d1) ^ i * (vr q.c2 / 2 ^ 19 + d2) ^ j * (vr q.c3 / 2 ^ 19 + d3) ^ k)) := by
  have := pW_mem hq hA 7 _ _ (j23_mem (d3 := d3) (rowV_mem (o := 448) (t := 0) hq hA))
  unfold poly; convert this using 1
  generalize vr q.c1 / 2 ^ 19 + d1 = u; generalize vr q.c2 / 2 ^ 19 + d2 = v; generalize vr q.c3 / 2 ^ 19 + d3 = w
  have e : ∀ k ≤ 7, ∑ j ∈ range (8 - k), ∑ i ∈ range (8 - k - j), vr A[64 * k + 8 * j + i]! / 2 ^ 28 * (u ^ i * v ^ j * w ^ k) = SV A (64 * k) (7 - k) u v * w ^ k := fun k hk => by
    unfold SV; rw [sum_mul, show 8 - k = 7 - k + 1 by omega]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    unfold SU; rw [sum_mul, sum_mul, show 7 - k + 1 - j = 7 - k - j + 1 by omega]
    exact sum_congr rfl fun i _ => by ring
  unfold T3; rw [sum_range_succ, sum_congr rfl fun k hk => e k (by have := mem_range.1 hk; omega), e 7 le_rfl]
end SigmaFifteen.FarR.Pair.Pp
