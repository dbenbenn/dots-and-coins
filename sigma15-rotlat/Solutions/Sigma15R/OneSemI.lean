import Solutions.Sigma15R.OneSemH
/-! # One far partner: semantics of the program, part I (the bound `rS` of an interval) -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen I64 Finset

/-! ### Integer facts -/
theorem dpos_ok (e : I64 52776558133248) (L : I64 140737488355328) : 0 ≤ (dpos e L).z ∧ e.z - L.z ≤ 2097152 * (dpos e L).z := by
  unfold dpos; split_ifs with h
  · rw [le_iff] at h
    have k := up21_le (sub e L) 92274689 (by decide) (by decide)
    rw [z_sub] at k
    constructor <;> omega
  · rw [le_iff] at h
    have : (c 0 92274689 (by decide)).z = 0 := rfl
    rw [this]; omega
theorem yv_z (e1 e2 : I64 52776558133248) (L : I64 140737488355328) : (yv e1 e2 L).z = 142922 * (dpos e1 L).z + 1954230 * (dpos e2 L).z := by
  unfold yv; simp only [z_wk, z_add, z_mul, z_c]; rfl
theorem tr_z (n : Nd) (x y : I64 193514048585728) (g : I64 140737488355328) : (tr n x y g).z = (x.z + y.z + g.z) * n.pw.z := by
  unfold tr; simp only [z_wk, z_mul, z_add]

/-- the lower bounds used by `yS` -/
def Lsel (n : Nd) (s : St) : Q8 (I64 140737488355328) :=
  if s.poor then ⟨wk n.q0 _, wk n.q0 _, wk n.q0 _, wk n.q0 _, wk n.q1 _, wk n.q1 _, wk n.q1 _, wk n.q1 _⟩ else ⟨s.a0, s.b0, s.c0, s.d0, s.a1, s.b1, s.c1, s.d1⟩
theorem yS_eq (n : Nd) (s : St) : yS n s = (Lsel n s).map2 (fun L e => yv e.1 e.2 L) (n.e10, n.e20) (n.e11, n.e21) := by
  unfold yS Lsel; split <;> rfl

/-- the excesses `(e - L)⁺` at the vertices -/
def Dq (n : Nd) (s : St) (i : ℕ) : Q8 ℝ :=
  ((Lsel n s).map2 (fun L e => dpos e L) (if i = 1 then n.e10 else n.e20) (if i = 1 then n.e11 else n.e21)).R

theorem ev8_yS (n : Nd) (s : St) (s1 s2 u : ℝ) : ev8 (yS n s).R s1 s2 u = 142922 * ev8 (Dq n s 1) s1 s2 u + 1954230 * ev8 (Dq n s 2) s1 s2 u := by
  rw [yS_eq]; unfold Dq; simp only [ev8, lin, bil, Q8.R, Q8.map, Q8.map2, yv_z, if_true, show (2 : ℕ) ≠ 1 by decide, if_false]; push_cast; ring

theorem Dq_ok (n : Nd) (s : St) (i : ℕ) {s1 s2 u : ℝ} (hp : I3 s1 s2 u) :
    0 ≤ ev8 (Dq n s i) s1 s2 u ∧
    (lin ((if i = 1 then n.e10 else n.e20).z) ((if i = 1 then n.e11 else n.e21).z) u - ev8 (Lsel n s).R s1 s2 u) / 2 ^ 45 ≤ ev8 (Dq n s i) s1 s2 u / 2 ^ 24 := by
  constructor
  · refine ge_ev8 ?_ hp
    unfold Dq Q8.ends Q8.le Q8.R Q8.map Q8.map2; simp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact_mod_cast (dpos_ok _ _).1
  · have m : (Q8.mk (((if i = 1 then n.e10 else n.e20).z : ℝ) - (Lsel n s).a0.z) ((if i = 1 then n.e10 else n.e20).z - (Lsel n s).b0.z) ((if i = 1 then n.e10 else n.e20).z - (Lsel n s).c0.z) ((if i = 1 then n.e10 else n.e20).z - (Lsel n s).d0.z)
        ((if i = 1 then n.e11 else n.e21).z - (Lsel n s).a1.z) ((if i = 1 then n.e11 else n.e21).z - (Lsel n s).b1.z) ((if i = 1 then n.e11 else n.e21).z - (Lsel n s).c1.z) ((if i = 1 then n.e11 else n.e21).z - (Lsel n s).d1.z)).le
        ((Dq n s i).map fun v => 2097152 * v) := by
      unfold Dq Q8.le Q8.R Q8.map Q8.map2; simp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact_mod_cast (dpos_ok _ _).2
    have k2 := ev8_mono m hp
    have e1 : ev8 ((Dq n s i).map fun v => 2097152 * v) s1 s2 u = 2097152 * ev8 (Dq n s i) s1 s2 u := by
      simp only [ev8, lin, bil, Q8.map]; ring
    have e2 : ev8 (Q8.mk (((if i = 1 then n.e10 else n.e20).z : ℝ) - (Lsel n s).a0.z) ((if i = 1 then n.e10 else n.e20).z - (Lsel n s).b0.z) ((if i = 1 then n.e10 else n.e20).z - (Lsel n s).c0.z) ((if i = 1 then n.e10 else n.e20).z - (Lsel n s).d0.z)
        ((if i = 1 then n.e11 else n.e21).z - (Lsel n s).a1.z) ((if i = 1 then n.e11 else n.e21).z - (Lsel n s).b1.z) ((if i = 1 then n.e11 else n.e21).z - (Lsel n s).c1.z) ((if i = 1 then n.e11 else n.e21).z - (Lsel n s).d1.z)) s1 s2 u =
        lin ((if i = 1 then n.e10 else n.e20).z) ((if i = 1 then n.e11 else n.e21).z) u - ev8 (Lsel n s).R s1 s2 u := by
      simp only [ev8, lin, bil, Q8.R, Q8.map]; ring
    rw [e1, e2] at k2
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
end SigmaFifteen.FarR.OneB
