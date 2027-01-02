import Solutions.Sigma15R.OneSemN
/-! # One far partner: semantics of the program, part O (`ival`, `coneS`: the hypotheses of `boxOK_S`, `coneOK_S`) -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen I64 MeasureTheory

/-- the outcomes of `ival` -/
theorem ival_cases {P : Par} {n : Nd} {lev : ℕ} {V1 V2 U1 U2 : I64 5120} {b : Bx} {mask : UInt8} {s0 : St} {res : Res}
    (h : ival P n lev V1 V2 U1 U2 b mask s0 = some res) :
    (parts n V1 V2 U1 U2 b mask 7 s0 = none ∧ res = .val .zero) ∨
    (∃ s, parts n V1 V2 U1 U2 b mask 7 s0 = some s ∧ (res = .split s.ms ∨ res = .val (rS n s (yS n s)) ∨
      ∃ av q, edgeS P n lev V1 V2 U1 U2 b s (yS n s) av = some q ∧ res = .val q)) := by
  unfold ival at h
  split at h
  · rename_i hp; exact Or.inl ⟨hp, (Option.some.inj h).symm⟩
  · rename_i s hp
    refine Or.inr ⟨s, hp, ?_⟩
    repeat' (try dsimp only at h); (first | split at h | split_ifs at h)
    all_goals first
      | exact Or.inl (Option.some.inj h).symm
      | exact Or.inr (Or.inl (Option.some.inj h).symm)
      | exact Or.inr (Or.inr ⟨_, _, by assumption, (Option.some.inj h).symm⟩)

/-- a vanishing integrand -/
theorem int_zero {n : Nd} (hn : NdOK n) {f : ℝ → ℝ} (H : ∀ t : ℝ, (n.j0.z : ℝ) / 3072 ≤ t → t ≤ (n.j1.z : ℝ) / 3072 → f t = 0) (b : Bx) (x : PQ) (Sc : ℝ) :
    ∫ t in ((n.j0.z : ℝ) / 3072)..((n.j1.z : ℝ) / 3072), f t ≤ bilR b .zero x / Sc := by
  have le : (n.j0.z : ℝ) / 3072 ≤ (n.j1.z : ℝ) / 3072 := by
    have : (n.j0.z : ℝ) ≤ n.j1.z := by exact_mod_cast hn.j01.le
    linarith
  rw [bilR_zero, zero_div, intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => by
    rw [Set.uIcc_of_le le] at ht; exact H t ht.1 ht.2]
  simp

section
variable {Ω : Set PQ} (hΩ : ∀ x ∈ Ω, tri x ∧ x ≠ 0) {b : Bx} (hΩb : ∀ x ∈ Ω, inBx b x) {k : ℕ} (hk : k < 12) {n : Nd} (hn : NdOK n)
  (hx : b.x0.z < b.x1.z) (hy : b.y0.z < b.y1.z)
include hΩ hΩb hk hn hx hy

/-- **one interval** -/
theorem ival_sound {P : Par} {lev : ℕ} {mask : UInt8} {s0 : St} {res : Res}
    (hpre : ∀ j < 7, mask &&& bitJ j = 0 → PartOK (Okb Ω b) (Gk k n b j) s0 (bitJ j))
    (h : ival P n lev (VF k n).1 (VF k n).2.1 (VF k n).2.2.1 (VF k n).2.2.2 b mask s0 = some res) :
    (∀ r, res = .val r → ∀ x ∈ Ω, ∫ t in ((n.j0.z : ℝ) / 3072)..((n.j1.z : ℝ) / 3072), Gd pS qS (gF k x) t ≤ bilR b r x / (12 * 2 ^ 34)) ∧
    (∀ m', res = .split m' → PmS Ω k n.j0.z n.j1.z m') := by
  have po := parts_ok (Okb Ω b) hn hx.le hy.le 7 le_rfl s0 _ (fun j hj k => k.elim (fun e => by omega) (hpre j hj)) rfl
  rcases ival_cases h with ⟨hp, rfl⟩ | ⟨s, hp, hr⟩
  · refine ⟨fun r e x hxΩ => ?_, (fun m' e => by cases e)⟩
    cases e
    obtain ⟨j, hj, hK⟩ := po.1 hp
    exact int_zero hn (fun t t0 t1 => Gd_kill pS qS (killP_of hΩ hk hn hx hy hj hK (hΩb x hxΩ) t0 t1)) b x _
  · obtain ⟨hI, _⟩ := po.2 s hp
    rcases hr with rfl | rfl | ⟨av, q, hq, rfl⟩
    · refine ⟨(fun r e => by cases e), fun m' e => ?_⟩
      cases e
      intro x hxΩ t t0 t1 j hj hm
      rcases hI j hj with H | ⟨H, _⟩
      · exact irrP_of_on hΩ hk hn hx hy hj H hxΩ (hΩb x hxΩ) t0 t1
      · exact (H hm).elim
    · refine ⟨fun r e x hxΩ => ?_, (fun m' e => by cases e)⟩
      cases e
      exact int_rS hΩ hk hn hx hy hI hxΩ (hΩb x hxΩ)
    · refine ⟨fun r e x hxΩ => ?_, (fun m' e => by cases e)⟩
      cases e
      exact int_edgeS hΩ hk hn hx hy hI hq hxΩ (hΩb x hxΩ)

/-- irrelevance at all points gives irrelevance on the box -/
theorem irrOn_of_pt {j : ℕ} (hj : j < 7) (H : ∀ x ∈ Ω, ∀ t : ℝ, (n.j0.z : ℝ) / 3072 ≤ t → t ≤ (n.j1.z : ℝ) / 3072 → IrrP k x t j) :
    (Gk k n b j).IrrOn (Okb Ω b) := by
  intro s1 s2 u hp hok σ hσ _ hle
  obtain ⟨t0, t1⟩ := tAt_in hn hp.2.2.2.2.1 hp.2.2.2.2.2
  have := H _ hok _ t0 t1 σ hσ
  rw [gp_c b hj, gk_a hk n b hj] at hle
  rw [wU_eq]; exact this hle
end

theorem omB_ok (b : Bx) : (∀ x ∈ OmB b, tri x ∧ x ≠ 0) ∧ ∀ x ∈ OmB b, inBx b x := ⟨fun _ h => h.2, fun _ h => h.1⟩
theorem omC_ok (b : Bx) (k : ℕ) : (∀ x ∈ OmC b k, tri x ∧ x ≠ 0) ∧ ∀ x ∈ OmC b k, inBx b x := ⟨fun _ h => h.2.2, fun _ h => h.1⟩

/-- **the hypothesis of `boxOK_S`** -/
theorem ivS_box (b : Bx) (hx : b.x0.z < b.x1.z) (hy : b.y0.z < b.y1.z) :
    IvSound (Gd pS qS) (12 * 2 ^ 34) (OmB b) (PmS (OmB b)) (fun n l V1 V2 U1 U2 b m => ival parS n l V1 V2 U1 U2 b m .init) b := by
  intro k hk n lev m res hn hP h
  exact ival_sound (omB_ok b).1 (omB_ok b).2 hk hn hx hy (fun j hj hm => Or.inl (irrOn_of_PmS (omB_ok b).1 hk hn hx hy hj hP hm)) h

theorem bits254 : ∀ i : ℕ, i < 8 → (254 : UInt8).toBitVec.getLsbD i = false → (1 : UInt8).toBitVec.getLsbD i = true := by decide
theorem mask254 {m : UInt8} {j : ℕ} (hj : j < 7) (hj0 : j ≠ 0) (h : m &&& 254 &&& bitJ j = 0) : m &&& bitJ j = 0 := by
  have key : ∀ c : UInt8, c &&& 1 = 0 → m &&& 254 &&& c = 0 → m &&& c = 0 := by
    intro c hc h; rw [u8_zero] at hc h ⊢; intro i; have a := hc i; have b := h i
    have y7 : 8 ≤ i → m.toBitVec.getLsbD i = false := fun hi => BitVec.getLsbD_of_ge _ _ hi
    have e : i < 8 → (254 : UInt8).toBitVec.getLsbD i = false → (1 : UInt8).toBitVec.getLsbD i = true := bits254 i
    rcases Nat.lt_or_ge i 8 with hi | hi
    swap
    · rw [UInt8.toBitVec_and, BitVec.getLsbD_and, y7 hi]; rfl
    have e := e hi
    simp only [UInt8.toBitVec_and, BitVec.getLsbD_and] at a b ⊢
    revert a b e
    cases m.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> cases (254 : UInt8).toBitVec.getLsbD i <;> cases (1 : UInt8).toBitVec.getLsbD i <;> decide
  exact key _ (by interval_cases j <;> first | omega | decide) h

/-- **the hypothesis of `coneOK_S`** -/
theorem ivS_cone (b : Bx) (k : ℕ) (k0 k1 : I64 1024) (e0 : k0.z = k) (e1 : k1.z = k + 1) (hx : b.x0.z < b.x1.z) (hy : b.y0.z < b.y1.z) :
    IvSound (Gd pS qS) (12 * 2 ^ 34) (OmC b k) (PmS (OmC b k)) (coneS parS k0 k1) b := by
  intro k' hk n lev m res hn hP h
  obtain ⟨hΩ, hΩb⟩ := omC_ok b k
  have other : ∀ (s0 : St) (j : ℕ), j < 7 → j ≠ 0 → m &&& 254 &&& bitJ j = 0 → PartOK (Okb (OmC b k) b) (Gk k' n b j) s0 (bitJ j) :=
    fun s0 j hj hj0 hm => Or.inl (irrOn_of_PmS hΩ hk hn hx hy hj hP (mask254 hj hj0 hm))
  unfold coneS at h
  split_ifs at h with h1
  · exact ival_sound hΩ hΩb hk hn hx hy (fun j hj hm => Or.inl (irrOn_of_PmS hΩ hk hn hx hy hj hP hm)) h
  · split at h
    · rename_i hc
      cases h
      refine ⟨fun r e x hxΩ => ?_, (fun m' e => by cases e)⟩
      cases e
      exact int_zero hn (fun t t0 t1 => Gd_kill pS qS (coneT_kill hn e0 e1 hxΩ hk t0 t1 hc)) b x _
    · rename_i hc
      refine ival_sound hΩ hΩb hk hn hx hy (fun j hj hm => ?_) h
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact Or.inl (irrOn_of_pt hΩ hΩb hk hn hx hy (by norm_num) fun x hxΩ t t0 t1 => coneT_irr hn e0 e1 hxΩ hk t0 t1 hc)
      · exact other _ j hj hj0.ne' hm
    · refine ival_sound hΩ hΩb hk hn hx hy (fun j hj hm => ?_) h
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact Or.inr ⟨by decide, fun e => by simp [St.poor0] at e, fun e => absurd e (by decide)⟩
      · exact other _ j hj hj0.ne' hm
end SigmaFifteen.FarR.OneB
