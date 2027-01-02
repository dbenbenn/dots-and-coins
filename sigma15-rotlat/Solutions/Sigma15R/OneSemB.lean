import Solutions.Sigma15R.OneSemA
import Std.Tactic.BVDecide
/-! # One far partner: semantics of the program, part B (one partner, as integers) -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.OneB
open I64

theorem part_cases {n : Nd} {V1 V2 U1 U2 : I64 5120} {x0 x1 : I64 196608} {y0 y1 : I64 98304} {sm} {bit : UInt8} {s : St} {res : Option St}
    (h : part n V1 V2 U1 U2 x0 x1 y0 y1 sm bit s = res) :
    (res = some s ∧ (map8 negV x0 x1 y0 y1 V1 V2 U1 U2).all (fun b _ => b) () () = true) ∨
    (res = none ∧ (map8 (m0V n.r1) x0 x1 y0 y1 V1 V2 U1 U2).all (fun b _ => b) () () = true) ∨
    res = some (s.bad bit) ∨
    (∃ px py A sb L, lowL V1 V2 U1 U2 x0 x1 y0 y1 sm px py A sb = some L ∧ res = some s ∧ L.all (fun v e => le e v) n.e20 n.e21 = true) ∨
    (∃ px py A sb L sc, lowL V1 V2 U1 U2 x0 x1 y0 y1 sm px py A sb = some L ∧ L.all (fun v _ => le lo45 v) () () = true ∧
      res = some (s.upd L bit (L.all (fun v e => le e v) n.t0 n.t1) sc)) := by
  subst h; unfold part
  split_ifs with h1 h2
  · exact Or.inl ⟨rfl, h1⟩
  · exact Or.inr (Or.inl ⟨rfl, h2⟩)
  · obtain ⟨px, py, A, sb, sc⟩ := hintP V1 V2 U1 U2 x0 x1 y0 y1
    dsimp only
    cases hL : lowL V1 V2 U1 U2 x0 x1 y0 y1 sm px py A sb with
    | none => exact Or.inr (Or.inr (Or.inl rfl))
    | some L =>
      dsimp only
      split_ifs with h3 h4
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨px, py, A, sb, L, hL, rfl, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨px, py, A, sb, L, sc, hL, h4, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl rfl))

theorem lowL_cases {V1 V2 U1 U2 : I64 5120} {x0 x1 : I64 196608} {y0 y1 : I64 98304} {sm} {px py A sb : Float} {L : Q8 Lt}
    (h : lowL V1 V2 U1 U2 x0 x1 y0 y1 sm px py A sb = some L) :
    (sm = none ∧ ∃ Y1 Y2 W R, prmS px py A sb = some (Y1, Y2, W, R) ∧ L = map8 (LS Y1 Y2 W R) x0 x1 y0 y1 V1 V2 U1 U2) ∨
    (∃ x0' x1' y0' y1', sm = some (x0', x1', y0', y1') ∧ ∃ Y1 Y2 W R, prmT px py A sb = some (Y1, Y2, W, R) ∧ L = map8 (LT Y1 Y2 W R) x0' x1' y0' y1' V1 V2 U1 U2) := by
  unfold lowL at h
  rcases sm with _ | ⟨x0', x1', y0', y1'⟩
  · left; refine ⟨rfl, ?_⟩
    rcases hp : prmS px py A sb with _ | ⟨Y1, Y2, W, R⟩ <;> rw [hp] at h
    · cases h
    · exact ⟨Y1, Y2, W, R, rfl, (Option.some.inj h).symm⟩
  · right; refine ⟨x0', x1', y0', y1', rfl, ?_⟩
    rcases hp : prmT px py A sb with _ | ⟨Y1, Y2, W, R⟩ <;> rw [hp] at h
    · cases h
    · exact ⟨Y1, Y2, W, R, rfl, (Option.some.inj h).symm⟩

theorem prmS_ok {px py A sb : Float} {Y1 Y2 : I64 1610612} {W : I64 2147483648} {R : I64 1048576} (h : prmS px py A sb = some (Y1, Y2, W, R)) :
    1 ≤ R.z ∧ 1024 * (3 * (Y1.z * Y1.z) + Y2.z * Y2.z) ≤ 3 * W.z * R.z := by
  unfold prmS at h
  dsimp only at h
  split_ifs at h with k
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, le_iff, z_mul, z_add, z_c] at k
    have e1 : (1 : Int64).toInt = 1 := rfl
    have e3 : (3 : Int64).toInt = 3 := rfl
    have e4 : (1024 : Int64).toInt = 1024 := rfl
    rw [e1] at k; rw [e3, e4] at k
    exact ⟨k.1, by linarith [k.2]⟩
theorem prmT_ok {px py A sb : Float} {Y1 Y2 : I64 2097152} {W : I64 34359738368} {R : I64 524288} (h : prmT px py A sb = some (Y1, Y2, W, R)) :
    1 ≤ R.z ∧ 512 * (3 * (Y1.z * Y1.z) + Y2.z * Y2.z) ≤ 3 * W.z * R.z := by
  unfold prmT at h
  dsimp only at h
  split_ifs at h with k
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, le_iff, z_mul, z_add, z_c] at k
    have e1 : (1 : Int64).toInt = 1 := rfl
    have e3 : (3 : Int64).toInt = 3 := rfl
    have e4 : (512 : Int64).toInt = 512 := rfl
    rw [e1] at k; rw [e3, e4] at k
    exact ⟨k.1, by linarith [k.2]⟩
end SigmaFifteen.FarR.OneB
