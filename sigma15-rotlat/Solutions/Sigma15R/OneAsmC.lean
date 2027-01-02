import Solutions.Sigma15R.OneItf
import Solutions.Sigma15R.OneSemC
/-! # One far partner: what the tests of a thin cone mean (partner `0`) -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen I64

theorem z_vat (A : I64 3072) (B : I64 2) (j : I64 1024) : (vat A B j).z = A.z + B.z * j.z := by unfold vat; rw [z_add, z_mul]

/-- a direction of the interval as a place `u` -/
theorem tAt_surj {n : Nd} (hn : NdOK n) {t : ℝ} (h0 : (n.j0.z : ℝ) / 3072 ≤ t) (h1 : t ≤ (n.j1.z : ℝ) / 3072) : ∃ u, 0 ≤ u ∧ u ≤ 1 ∧ tAt n u = t := by
  have p : (0 : ℝ) < (n.j1.z : ℝ) - n.j0.z := by have : (n.j0.z : ℝ) < n.j1.z := by exact_mod_cast hn.j01
                                                 linarith
  refine ⟨(3072 * t - n.j0.z) / (n.j1.z - n.j0.z), div_nonneg (by linarith) p.le, (div_le_one p).2 (by linarith), ?_⟩
  unfold tAt; field_simp; ring

/-- `2 (v, c)` by the integers of the ends -/
theorem aa_ends {k : ℕ} (hk : k < 12) (n : Nd) (u : ℝ) (y : PQ) :
    aa (gF k) (tAt n u) y = aR (vat (frm k).A1 (frm k).B1 n.j0).z (vat (frm k).A2 (frm k).B2 n.j0).z (vat (frm k).A1 (frm k).B1 n.j1).z (vat (frm k).A2 (frm k).B2 n.j1).z u y := by
  rw [aa_frame hk]
  have e1 : (frI k).1 = (frm k).A1.z := rfl
  have e2 : (frI k).2.1 = (frm k).B1.z := rfl
  have e3 : (frI k).2.2.1 = (frm k).A2.z := rfl
  have e4 : (frI k).2.2.2 = (frm k).B2.z := rfl
  rw [e1, e2, e3, e4]
  simp only [z_vat]
  unfold aR tAt; push_cast; ring

theorem coneT_one {n : Nd} {k0 k1 : I64 1024} {V1 V2 U1 U2 : I64 5120} {b : Bx} (h : coneT n k0 k1 V1 V2 U1 U2 b = 1) :
    768 * V1.z + V2.z * k0.z ≤ 0 ∧ 768 * V1.z + V2.z * k1.z ≤ 0 ∧ 768 * U1.z + U2.z * k0.z ≤ 0 ∧ 768 * U1.z + U2.z * k1.z ≤ 0 := by
  unfold coneT at h; dsimp only at h
  have e1 : (768 : Int64).toInt = 768 := rfl
  have e2 : (0 : Int64).toInt = 0 := rfl
  split_ifs at h with a b
  · simp only [Bool.and_eq_true, le_iff, z_mul, z_add, z_c, e1, e2] at a
    exact ⟨a.1.1.1, a.1.1.2, a.1.2, a.2⟩
  · exact absurd h (by norm_num)
theorem coneT_zero {n : Nd} {k0 k1 : I64 1024} {V1 V2 U1 U2 : I64 5120} {b : Bx} (h : coneT n k0 k1 V1 V2 U1 U2 b = 0) :
    n.r1.z * b.x1.z < 65536 * (768 * V1.z + V2.z * k0.z) ∧ n.r1.z * b.x1.z < 65536 * (768 * V1.z + V2.z * k1.z) ∧
    n.r1.z * b.x1.z < 65536 * (768 * U1.z + U2.z * k0.z) ∧ n.r1.z * b.x1.z < 65536 * (768 * U1.z + U2.z * k1.z) := by
  unfold coneT at h; dsimp only at h
  have e1 : (768 : Int64).toInt = 768 := rfl
  have e2 : (65536 : Int64).toInt = 65536 := rfl
  split_ifs at h with a b
  · simp only [Bool.and_eq_true, lt_iff, z_mul, z_add, z_c, e1, e2] at b
    exact ⟨b.1.1.1, b.1.1.2, b.1.2, b.2⟩

/-- a point of the triangle, not the lattice point: `x₁ > 0` -/
theorem tri_pos {x : PQ} (h : tri x) (h0 : x ≠ 0) : 0 < x.1 := by
  obtain ⟨a, b, _⟩ := h
  rcases eq_or_lt_of_le (show 0 ≤ x.1 by linarith) with e | e
  · exact absurd (Prod.ext e.symm (by simp only [Prod.snd_zero]; linarith)) h0
  · exact e

/-- `2 (v, x)` on the cone: `x₁` times a mean of the four values -/
theorem aR_cone {k : ℕ} {x : PQ} (hx : 0 < x.1) (hk : inCone k x) : ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ ∀ (V1 V2 U1 U2 : ℤ) (u : ℝ),
    aR V1 V2 U1 U2 u x = x.1 * bil s u (768 * V1 + V2 * k) (768 * V1 + V2 * (k + 1)) (768 * U1 + U2 * k) (768 * U1 + U2 * (k + 1)) / 786432 := by
  obtain ⟨h1, h2⟩ := hk
  refine ⟨768 * x.2 / x.1 - k, ?_, ?_, fun V1 V2 U1 U2 u => ?_⟩
  · rw [sub_nonneg, le_div_iff₀ hx]; exact h1
  · rw [sub_le_iff_le_add, div_le_iff₀ hx]; linarith
  · unfold aR bil; field_simp; ring

section
variable {n : Nd} (hn : NdOK n) {k0 k1 : I64 1024} {k : ℕ} (e0 : k0.z = k) (e1 : k1.z = k + 1) {b : Bx} {x : PQ} (hx : x ∈ OmC b k) {k' : ℕ} (hk' : k' < 12)
  {t : ℝ} (t0 : (n.j0.z : ℝ) / 3072 ≤ t) (t1 : t ≤ (n.j1.z : ℝ) / 3072)
include hn e0 e1 hx hk' t0 t1

/-- **result `1`** -/
theorem coneT_neg (h : coneT n k0 k1 (vat (frm k').A1 (frm k').B1 n.j0) (vat (frm k').A2 (frm k').B2 n.j0) (vat (frm k').A1 (frm k').B1 n.j1) (vat (frm k').A2 (frm k').B2 n.j1) b = 1) :
    aa (gF k') t (x + off 0) ≤ 0 := by
  obtain ⟨u, u0, u1, rfl⟩ := tAt_surj hn t0 t1
  obtain ⟨_, hc, ht, h0⟩ := hx
  have xp := tri_pos ht h0
  obtain ⟨s, s0, s1, hs⟩ := aR_cone xp hc
  rw [show x + off 0 = x by simp [off], aa_ends hk', hs]
  obtain ⟨a, b, c, d⟩ := coneT_one h
  rw [e0] at a c; rw [e1] at b d
  have cv : ∀ {v : ℤ}, v ≤ 0 → (v : ℝ) ≤ 0 := fun h => by exact_mod_cast h
  have := bil_mono s0 s1 u0 u1 (cv a) (cv b) (cv c) (cv d)
  have z : bil s u 0 0 0 0 = 0 := by unfold bil; ring
  rw [z] at this; push_cast at this
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos xp.le this) (by norm_num)
theorem coneT_noKill (h : coneT n k0 k1 (vat (frm k').A1 (frm k').B1 n.j0) (vat (frm k').A2 (frm k').B2 n.j0) (vat (frm k').A1 (frm k').B1 n.j1) (vat (frm k').A2 (frm k').B2 n.j1) b = 1) :
    NoKillP k' x t 0 :=
  (coneT_neg hn e0 e1 hx hk' t0 t1 h).trans (mul_nonneg (Real.sqrt_nonneg _) (nsq_nonneg' _))
theorem coneT_irr (h : coneT n k0 k1 (vat (frm k').A1 (frm k').B1 n.j0) (vat (frm k').A2 (frm k').B2 n.j0) (vat (frm k').A1 (frm k').B1 n.j1) (vat (frm k').A2 (frm k').B2 n.j1) b = 1) :
    IrrP k' x t 0 := fun σ hσ hle => by
  have a := coneT_neg hn e0 e1 hx hk' t0 t1 h
  have p := tri_pos hx.2.2.1 hx.2.2.2
  have e : x + off 0 = x := by simp [off]
  have q : 0 < nsq (x + off 0) := by rw [e]; unfold nsq; positivity
  have := mul_nonpos_of_nonneg_of_nonpos hσ.le a
  linarith

/-- **result `0`** -/
theorem coneT_kill (h : coneT n k0 k1 (vat (frm k').A1 (frm k').B1 n.j0) (vat (frm k').A2 (frm k').B2 n.j0) (vat (frm k').A1 (frm k').B1 n.j1) (vat (frm k').A2 (frm k').B2 n.j1) b = 0) :
    KillP k' x t 0 := by
  obtain ⟨u, u0, u1, rfl⟩ := tAt_surj hn t0 t1
  obtain ⟨hb, hc, ht, h0⟩ := hx
  have xp := tri_pos ht h0
  obtain ⟨s, s0, s1, hs⟩ := aR_cone xp hc
  unfold KillP
  rw [show x + off 0 = x by simp [off], aa_ends hk', hs]
  obtain ⟨a, b', c, d⟩ := coneT_zero h
  rw [e0] at a c; rw [e1] at b' d
  set R : ℝ := (n.r1.z : ℝ) * b.x1.z / 65536 with hR
  have cv : ∀ {v : ℤ}, n.r1.z * b.x1.z < 65536 * v → R < v := fun {v} h => by
    rw [hR, div_lt_iff₀ (by norm_num)]; have : (n.r1.z : ℝ) * b.x1.z < 65536 * v := by exact_mod_cast h
    linarith
  have := bil_lt s0 s1 u0 u1 (cv a) (cv b') (cv c) (cv d)
  have z : bil s u R R R R = R := by unfold bil; ring
  rw [z] at this; push_cast at this
  have hw := Geo.sqrt_w_le hn u0 u1
  have r0 : (0 : ℝ) ≤ n.r1.z := by exact_mod_cast hn.r1.1
  have N : nsq x ≤ 4 / 3 * (x.1 * (b.x1.z / 65536)) := by
    have h1 : x.1 ≤ b.x1.z / 65536 := by rw [le_div_iff₀ (by norm_num)]; linarith [hb.2.1]
    have h2 : (3 * x.2) ^ 2 ≤ x.1 ^ 2 := pow_le_pow_left₀ (by linarith [ht.1]) ht.2.1 2
    have h3 := mul_le_mul_of_nonneg_left h1 xp.le
    unfold nsq; nlinarith
  calc √(wt (tAt n u)) * nsq x ≤ (n.r1.z : ℝ) / 2 ^ 20 * (4 / 3 * (x.1 * (b.x1.z / 65536))) := mul_le_mul hw N (nsq_nonneg' _) (by positivity)
    _ = x.1 * R / 786432 := by rw [hR]; ring
    _ < _ := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left this xp) (by norm_num)
end
end SigmaFifteen.FarR.OneB
#print axioms SigmaFifteen.FarR.OneB.coneT_irr
#print axioms SigmaFifteen.FarR.OneB.coneT_noKill
#print axioms SigmaFifteen.FarR.OneB.coneT_kill
