import Solutions.Sigma15R.OneSemI
/-! # One far partner: semantics of the program, part J (the density and the integral of `rS`) -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen I64 Finset

theorem zero_and' (b : UInt8) : (0 : UInt8) &&& b = 0 := UInt8.zero_and

theorem b1_two (w : ℝ) : b1 w 2 = (1 + 2 / 36) / w := by unfold b1; norm_num
theorem b1_three (w : ℝ) : b1 w 3 = (1 + 3 / 36) / w := by unfold b1; norm_num

theorem rS_corner (n : Nd) (s : St) (y : Q8 (I64 193514048585728)) :
    (rS n s y).va.z = (y.a0.z + y.a1.z + (if s.un = 0 then n.g0.z + n.g1.z else 0)) * n.pw.z ∧
    (rS n s y).vb.z = (y.b0.z + y.b1.z + (if s.un = 0 then n.g0.z + n.g1.z else 0)) * n.pw.z ∧
    (rS n s y).vc.z = (y.c0.z + y.c1.z + (if s.un = 0 then n.g0.z + n.g1.z else 0)) * n.pw.z ∧
    (rS n s y).vd.z = (y.d0.z + y.d1.z + (if s.un = 0 then n.g0.z + n.g1.z else 0)) * n.pw.z := by
  unfold rS; split_ifs with h <;> simp only [tr_z, z_wk, z_add, h, if_true, if_false, and_self] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

theorem Lsel_poor {n : Nd} {s : St} (h : s.poor = true) : (Lsel n s).R = Q8.ends (n.q0.z : ℝ) n.q1.z := by
  unfold Lsel; rw [if_pos h]; rfl
theorem Lsel_rich {n : Nd} {s : St} (h : s.poor = false) : (Lsel n s).R = stQ s := by
  unfold Lsel; rw [if_neg (by simp [h])]; rfl

theorem fN_zero_pt {k : ℕ} (hk : k < 12) {x : PQ} (hx : tri x) {σ t : ℝ} (σ0 : 0 < σ) (σ1 : σ < 1) (t0 : 0 ≤ t) (t1 : t ≤ 1 / 3)
    (h : fN (gF k x) (σ, σ * t) = 0) : ∃ j < 7, nsq (x + off j) ≤ σ * aa (gF k) t (x + off j) := by
  by_contra H
  push Not at H
  have := fN_one (sym_gF k) (tri_nsq hx) σ0.le σ1 t0 t1 H
  rw [h] at this; norm_num at this

section
variable {Ω : Set PQ} (hΩ : ∀ x ∈ Ω, tri x ∧ x ≠ 0) {k : ℕ} (hk : k < 12) {n : Nd} (hn : NdOK n) {b : Bx}
  (hx : b.x0.z < b.x1.z) (hy : b.y0.z < b.y1.z) {s : St} (hI : ∀ j < 7, PartOK (Okb Ω b) (Gk k n b j) s (bitJ j))
include hΩ hk hn hx hy hI

/-- the level of the region: beyond the bands, or above the lower bounds -/
theorem low_alt {s1 s2 u : ℝ} (hp : I3 s1 s2 u) (hok : Okb Ω b s1 s2) {σ : ℝ} (σ0 : 0 < σ) (σ1 : σ < 1) (hw : 1 ≤ σ ^ 2 * wt (tAt n u))
    (hN : fN (gF k (cBx b s1 s2)) (σ, σ * tAt n u) = 0) :
    min ((1 + 3 / 36) / wt (tAt n u)) 1 ≤ σ ^ 2 ∨ ev8 (Lsel n s).R s1 s2 u / 2 ^ 45 ≤ σ ^ 2 := by
  obtain ⟨t0, t1⟩ := tAt_third hn hp.2.2.2.2.1 hp.2.2.2.2.2
  obtain ⟨j, hj, hle⟩ := fN_zero_pt hk (hΩ _ hok).1 σ0 σ1 t0 t1 hN
  have w0 : 0 < wt (tAt n u) := by unfold wt; positivity
  rcases hI j hj with H | ⟨_, hrel, _⟩
  · left
    have hN' := nsq_off_pos (hΩ _ hok).1 (hΩ _ hok).2 hj
    have := H s1 s2 u hp hok σ σ0 (by rw [gp_c b hj]; exact hN') (by rw [gp_c b hj, gk_a hk n b hj]; exact hle)
    rwa [wU_eq] at this
  · right
    cases hpo : s.poor
    · have := hrel hpo s1 s2 u hp σ σ0 (by rw [gp_c b hj, gk_a hk n b hj]; exact hle)
      rwa [Lsel_rich hpo]
    · rw [Lsel_poor hpo, ev8_ends]
      have q := hn.q u hp.2.2.2.2.1 hp.2.2.2.2.2
      have : 1 / wt (tAt n u) ≤ σ ^ 2 := by rw [div_le_iff₀ w0]; linarith
      unfold wt at this; linarith

/-- **the density** at a point of `Ω` -/
theorem dens_S {s1 s2 u : ℝ} (hp : I3 s1 s2 u) (hok : Okb Ω b s1 s2) :
    Gd pS qS (gF k (cBx b s1 s2)) (tAt n u) ≤ ev8 (yS n s).R s1 s2 u / 2 ^ 25 + (if s.un = 0 then lin n.g0.z n.g1.z u / 2 ^ 25 else 0) := by
  obtain ⟨t0, t1⟩ := tAt_third hn hp.2.2.2.2.1 hp.2.2.2.2.2
  set t := tAt n u with ht
  obtain ⟨d1, d1'⟩ := Dq_ok n s 1 hp
  obtain ⟨d2, d2'⟩ := Dq_ok n s 2 hp
  simp only [if_true, show (2 : ℕ) ≠ 1 by decide, if_false] at d1' d2'
  have hE : ∀ σ, 0 < σ → σ < 1 → 1 ≤ σ ^ 2 * (1 + 3 * t ^ 2) → fM (gF k (cBx b s1 s2)) (σ, σ * t) = 1 → fN (gF k (cBx b s1 s2)) (σ, σ * t) = 0 →
      min (b1 (1 + 3 * t ^ 2) 2) 1 - σ ^ 2 ≤ ev8 (Dq n s 1) s1 s2 u / 2 ^ 24 ∧ min (b1 (1 + 3 * t ^ 2) 3) 1 - σ ^ 2 ≤ ev8 (Dq n s 2) s1 s2 u / 2 ^ 24 := by
    intro σ σ0 σ1 hw _ hN
    have w0 : 0 < 1 + 3 * t ^ 2 := by positivity
    rw [b1_two, b1_three]
    have m23 : min ((1 + 2 / 36) / (1 + 3 * t ^ 2)) 1 ≤ min ((1 + 3 / 36) / (1 + 3 * t ^ 2)) 1 :=
      min_le_min_right _ (div_le_div_of_nonneg_right (by norm_num) w0.le)
    have e1 := hn.e1 u hp.2.2.2.2.1 hp.2.2.2.2.2
    have e2 := hn.e2 u hp.2.2.2.2.1 hp.2.2.2.2.2
    have D1 : 0 ≤ ev8 (Dq n s 1) s1 s2 u / 2 ^ 24 := div_nonneg d1 (by norm_num)
    have D2 : 0 ≤ ev8 (Dq n s 2) s1 s2 u / 2 ^ 24 := div_nonneg d2 (by norm_num)
    rcases low_alt hΩ hk hn hx hy hI hp hok σ0 σ1 hw hN with h | h
    · unfold wt at h; constructor <;> linarith
    · constructor
      · have : (lin n.e10.z n.e11.z u - ev8 (Lsel n s).R s1 s2 u) / 2 ^ 45 = lin n.e10.z n.e11.z u / 2 ^ 45 - ev8 (Lsel n s).R s1 s2 u / 2 ^ 45 := by ring
        rw [this] at d1'; linarith
      · have : (lin n.e20.z n.e21.z u - ev8 (Lsel n s).R s1 s2 u) / 2 ^ 45 = lin n.e20.z n.e21.z u / 2 ^ 45 - ev8 (Lsel n s).R s1 s2 u / 2 ^ 45 := by ring
        rw [this] at d2'; linarith
  obtain ⟨g1, g2⟩ := Gd_S t0 t1 (div_nonneg d1 (by norm_num)) (div_nonneg d2 (by norm_num)) hE
  have ey : (142922 * (ev8 (Dq n s 1) s1 s2 u / 2 ^ 24) + 1954230 * (ev8 (Dq n s 2) s1 s2 u / 2 ^ 24)) / 2 = ev8 (yS n s).R s1 s2 u / 2 ^ 25 := by
    rw [ev8_yS]; ring
  rw [ey] at g1 g2
  split_ifs with hun
  · -- `M` is sure
    have hM : ∀ σ, 0 < σ → fM (gF k (cBx b s1 s2)) (σ, σ * t) = 1 := fun σ σ0 => by
      refine fM_one (sym_gF k) (tri_nsq (hΩ _ hok).1) σ0.le fun j hj => ?_
      have hN' := nsq_off_pos (hΩ _ hok).1 (hΩ _ hok).2 hj
      rcases hI j hj with H | ⟨_, _, hnk⟩
      · have := (Gk k n b j).irrOn_nokill H hp hok (by rw [gp_c b hj]; exact hN')
        rw [gp_c b hj, gk_a hk n b hj, wU_eq] at this; exact this
      · have := hnk (by rw [hun]; exact zero_and' _) s1 s2 u hp
        rw [gp_c b hj, gk_a hk n b hj, wU_eq] at this; exact this
    have g3 := g2 hM
    have g := hn.g u hp.2.2.2.2.1 hp.2.2.2.2.2
    have : -(∑ l ∈ range 3, La l * hl (1 + 3 * t ^ 2) l) / 2 ≤ lin n.g0.z n.g1.z u / 2 ^ 25 := by
      have : lin n.g0.z n.g1.z u / 2 ^ 25 = lin n.g0.z n.g1.z u / 2 ^ 24 / 2 := by ring
      rw [this]; linarith
    linarith
  · linarith

/-- **the integral of the value `rS`** -/
theorem int_rS {x : PQ} (hxΩ : x ∈ Ω) (hxb : inBx b x) :
    ∫ t in ((n.j0.z : ℝ) / 3072)..((n.j1.z : ℝ) / 3072), Gd pS qS (gF k x) t ≤ bilR b (rS n s (yS n s)) x / (12 * 2 ^ 34) := by
  obtain ⟨s1, s2, a, b', c, d, hbil, rfl⟩ := pt_par hx hy hxb
  set y := yS n s
  set G0 : ℝ := if s.un = 0 then (n.g0.z : ℝ) else 0
  set G1 : ℝ := if s.un = 0 then (n.g1.z : ℝ) else 0
  have k := int_affine hn (Gd_int pS qS (gF k (cBx b s1 s2))) (A := (bil s1 s2 y.a0.z y.b0.z y.c0.z y.d0.z + G0) / 2 ^ 25)
    (B := (bil s1 s2 y.a1.z y.b1.z y.c1.z y.d1.z + G1) / 2 ^ 25) (fun u u0 u1 => by
      have := dens_S hΩ hk hn hx hy hI ⟨a, b', c, d, u0, u1⟩ hxΩ
      refine this.trans (le_of_eq ?_)
      simp only [G0, G1]; split_ifs <;> simp only [ev8, lin, Q8.R, Q8.map, y] <;> ring)
  refine k.trans (le_of_eq ?_)
  rw [hbil]
  obtain ⟨ea, eb, ec, ed⟩ := rS_corner n s y
  rw [ea, eb, ec, ed]
  simp only [G0, G1]; split_ifs <;> push_cast <;> simp only [bil] <;> ring
end
end SigmaFifteen.FarR.OneB
