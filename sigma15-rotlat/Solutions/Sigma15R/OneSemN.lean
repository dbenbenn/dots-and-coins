import Solutions.Sigma15R.OneSemM
/-! # One far partner: semantics of the program, part N (`edgeS`, `ival`, the boxes of `F_S`) -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen I64 MeasureTheory

theorem isOne_ne {m : UInt8} (h : isOne m < 7) : m ≠ 0 := by
  rintro rfl; revert h; decide

theorem le_mx8 {N : Nat} (q : Q8 (I64 N)) : q.R.le (Q8.ends ((mx (mx4 q.a0 q.b0 q.c0 q.d0) (mx4 q.a1 q.b1 q.c1 q.d1)).z : ℝ) (mx (mx4 q.a0 q.b0 q.c0 q.d0) (mx4 q.a1 q.b1 q.c1 q.d1)).z) := by
  unfold mx4 Q8.le Q8.R Q8.map Q8.ends
  simp only [z_mx, Int.cast_max, le_max_iff, le_refl, true_or, or_true, and_self]

theorem yv_nonneg (e1 e2 : I64 52776558133248) (L : I64 140737488355328) : 0 ≤ (yv e1 e2 L).z := by
  rw [yv_z]; have := (dpos_ok e1 L).1; have := (dpos_ok e2 L).1; omega

section
variable {Ω : Set PQ} (hΩ : ∀ x ∈ Ω, tri x ∧ x ≠ 0) {k : ℕ} (hk : k < 12) {n : Nd} (hn : NdOK n) {b : Bx}
  (hx : b.x0.z < b.x1.z) (hy : b.y0.z < b.y1.z) {s : St} (hI : ∀ j < 7, PartOK (Okb Ω b) (Gk k n b j) s (bitJ j))
include hΩ hk hn hx hy hI

theorem int_edgeS {P : Par} {lev : ℕ} {av : Float} {q : R4}
    (h : edgeS P n lev (VF k n).1 (VF k n).2.1 (VF k n).2.2.1 (VF k n).2.2.2 b s (yS n s) av = some q) {x : PQ} (hxΩ : x ∈ Ω) (hxb : inBx b x) :
    ∫ t in ((n.j0.z : ℝ) / 3072)..((n.j1.z : ℝ) / 3072), Gd pS qS (gF k x) t ≤ bilR b q x / (12 * 2 ^ 34) := by
  unfold edgeS at h
  dsimp only at h
  split_ifs at h with hj
  · unfold edge at h
    split at h
    · cases h
    · rename_i U G1 G2 up _
      have hun := isOne_ne hj
      -- the state with poor bounds
      have hI' : ∀ j < 7, PartOK (Okb Ω b) (Gk k n b j) { s with poor := true } (bitJ j) := fun j hj' =>
        (hI j hj').stab ⟨fun _ h => h, ⟨0, by simp⟩, fun h => by simp at h, Q8.le_refl _⟩
      refine int_edgeV hk hn hx hy hj ?_ h hxb ?_
      · rw [z_mn, z_mx, z_mx]
        have a0 : 0 ≤ (yS n s).a0.z := by rw [yS_eq]; exact yv_nonneg _ _ _
        have e4 : (mx4 (yS n s).a0 (yS n s).b0 (yS n s).c0 (yS n s).d0).z = max (max (yS n s).a0.z (yS n s).b0.z) (max (yS n s).c0.z (yS n s).d0.z) := by
          unfold mx4; simp only [z_mx]
        rw [e4]
        exact le_min (le_trans a0 (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))) (le_trans (yv_nonneg _ _ _) (le_max_left _ _))
      · intro u u0 u1
        obtain ⟨s1, s2, a1, a2, a3, a4, _, rfl⟩ := pt_par hx hy hxb
        have hp : I3 s1 s2 u := ⟨a1, a2, a3, a4, u0, u1⟩
        have d1 := dens_S hΩ hk hn hx hy hI hp hxΩ
        have d2 := dens_S hΩ hk hn hx hy hI' hp hxΩ
        simp only [hun, if_false] at d1
        have hun' : ({ s with poor := true } : St).un ≠ 0 := hun
        simp only [hun', if_false] at d2
        have e2 : yS n { s with poor := true } = ⟨yv n.e10 n.e20 (wk n.q0 _), yv n.e10 n.e20 (wk n.q0 _), yv n.e10 n.e20 (wk n.q0 _), yv n.e10 n.e20 (wk n.q0 _),
            yv n.e11 n.e21 (wk n.q1 _), yv n.e11 n.e21 (wk n.q1 _), yv n.e11 n.e21 (wk n.q1 _), yv n.e11 n.e21 (wk n.q1 _)⟩ := by
          unfold yS; simp
        rw [e2] at d2
        have m1 := ev8_le (le_mx8 (yS n s)) hp
        have m2 : ev8 (Q8.R ⟨yv n.e10 n.e20 (wk n.q0 _), yv n.e10 n.e20 (wk n.q0 _), yv n.e10 n.e20 (wk n.q0 _), yv n.e10 n.e20 (wk n.q0 _),
            yv n.e11 n.e21 (wk n.q1 _), yv n.e11 n.e21 (wk n.q1 _), yv n.e11 n.e21 (wk n.q1 _), yv n.e11 n.e21 (wk n.q1 _)⟩) s1 s2 u ≤
            ((mx (yv n.e10 n.e20 (wk n.q0 _)) (yv n.e11 n.e21 (wk n.q1 _))).z : ℝ) := by
          refine ev8_le ?_ hp
          unfold Q8.le Q8.R Q8.map Q8.ends; simp only [z_mx, Int.cast_max, le_max_iff, le_refl, true_or, or_true, and_self]
        rw [z_mn, Int.cast_min, ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2 ^ 25)]
        have m1' := div_le_div_of_nonneg_right m1 (by norm_num : (0 : ℝ) ≤ 2 ^ 25)
        have m2' := div_le_div_of_nonneg_right m2 (by norm_num : (0 : ℝ) ≤ 2 ^ 25)
        exact le_min (by linarith) (by linarith)
end
end SigmaFifteen.FarR.OneB
