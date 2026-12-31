import Solutions.Sigma15.TriA
/-! # Triangles: the range of angles, the loops over a row -/
set_option autoImplicit false
namespace SigmaFifteen.Tri
open Real

/-- the table of cosines -/
structure Dat.CosOK (D : Dat) : Prop where
  cosU : ∀ t : ℕ, t ≤ 1024 → 2 ^ 20 * (1 - Real.cos (t * Real.pi / 1024)) ≤ D.C[t]!
  cosL : ∀ t : ℕ, t ≤ 1024 → (D.C[t]! : ℝ) - 1 ≤ 2 ^ 20 * (1 - Real.cos (t * Real.pi / 1024))
  cosT : ∀ t : ℕ, t ≤ 1024 → D.C[t]! ≤ 2 ^ 21
theorem Dat.OK.cos {D : Dat} {n : ℕ} {c : SigmaFourteen.PartB.Cert} {C0 : ℝ} {S : ℝ → ℝ} {T : ℝ → ℝ → ℝ → ℝ} (h : D.OK n c C0 S T) : D.CosOK := ⟨h.cosU, h.cosL, h.cosT⟩
theorem st_mul (t : ℕ) : (t : ℝ) * π / 1024 = t * st := by unfold st; ring
theorem st_mem {t : ℕ} (h : t ≤ 1024) : (t : ℝ) * st ∈ Set.Icc 0 π := by
  have h' : (t : ℝ) ≤ 1024 := by exact_mod_cast h
  have := pi_pos
  refine ⟨mul_nonneg (Nat.cast_nonneg _) st_pos.le, ?_⟩
  unfold st; rw [mul_div_assoc', div_le_iff₀ (by norm_num)]; nlinarith

theorem dist_sq (a b : ℕ) : ((dist a b : ℕ) : ℝ) * (dist a b : ℕ) = ((a : ℝ) - b) ^ 2 := by
  unfold dist
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]; ring

section
variable {D : Dat} (hC : D.CosOK) {p0 p1 q0 q1 : ℕ} {s s' w θ : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1)
  (hp : 0 < (1 - s) * (p0 : ℝ) + s * p1) (hq : 0 < (1 - s') * (q0 : ℝ) + s' * q1) (hθ : θ ∈ Set.Icc 0 π)
  (hw : Law ((1 - s) * p0 + s * p1) ((1 - s') * q0 + s' * q1) w θ)
include hC hs hs' hp hq hθ hw

theorem upT_ok {w0 t : ℕ} (h0 : (w0 : ℝ) ≤ w) (ht : t ≤ 1024) (h : D.upT p0 p1 q0 q1 w0 t = true) : t * st ≤ θ := by
  unfold Dat.upT at h
  rw [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rw [h]; simpa using hθ.1
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hd : 1 - Real.cos (t * st) ≤ (D.C[t]! : ℝ) / 2 ^ 20 := by
    rw [le_div_iff₀ (by norm_num), ← st_mul]; linarith [hC.cosU t ht]
  have hw2 : (w0 : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h0 2
  have key : ∀ p q : ℕ, 1048576 * (dist p q * dist p q) + 2 * D.C[t]! * (p * q) ≤ 1048576 * (w0 * w0) →
      ((p : ℝ) - q) ^ 2 + 2 * ((D.C[t]! : ℝ) / 2 ^ 20) * (p * q) ≤ w ^ 2 := by
    intro p q h
    have h' : (1048576 * ((dist p q : ℕ) * (dist p q : ℕ)) + 2 * (D.C[t]! : ℝ) * (p * q) : ℝ) ≤ 1048576 * (w0 * w0) := by exact_mod_cast h
    rw [dist_sq] at h'
    have : ((p : ℝ) - q) ^ 2 + 2 * ((D.C[t]! : ℝ) / 2 ^ 20) * (p * q) = (1048576 * ((p : ℝ) - q) ^ 2 + 2 * (D.C[t]! : ℝ) * (p * q)) / 1048576 := by norm_num; ring
    rw [this, div_le_iff₀ (by norm_num)]; nlinarith
  refine law_ge hs hs' hp hq hθ (st_mem ht) hw hd fun e he e' he' => ?_
  interval_cases e <;> interval_cases e' <;> simp only [if_true, one_ne_zero, if_false]
  · exact key _ _ h1
  · exact key _ _ h2
  · exact key _ _ h3
  · exact key _ _ h4

theorem loT_lt {w1 t : ℕ} (hpp : p0 ≤ p1) (hqq : q0 ≤ q1) (h0 : 0 ≤ w) (h1 : w ≤ w1) (ht : t ≤ 1024) (ht' : t ≠ 1024) (h : D.loT p0 p1 q0 q1 w1 t = true) : θ < t * st := by
  unfold Dat.loT at h
  rw [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h ht'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h3⟩ := h
  have hd : ((D.C[t]! : ℝ) - 1) / 2 ^ 20 ≤ 1 - Real.cos (t * st) := by
    rw [div_le_iff₀ (by norm_num), ← st_mul]; linarith [hC.cosL t ht]
  have h2' : (0 : ℝ) ≤ (D.C[t]! : ℝ) - 1 := by exact_mod_cast h2
  have h3' : (4194304 * ((w1 : ℝ) * w1) + 2 * (|1048576 * (((p0 : ℝ) + p1) - (q0 + q1)) + ((D.C[t]! : ℝ) - 1) * (q0 + q1)| * (p1 - p0)) +
      2 * (|((D.C[t]! : ℝ) - 1) * (p0 + p1) - 1048576 * (((p0 : ℝ) + p1) - (q0 + q1))| * (q1 - q0)) : ℝ) <
      (((p0 : ℝ) + p1) - (q0 + q1)) * (1048576 * (((p0 : ℝ) + p1) - (q0 + q1))) + 2 * ((D.C[t]! : ℝ) - 1) * ((p0 + p1) * (q0 + q1)) := by
    have := (Int.cast_lt (R := ℝ)).2 h3
    push_cast [Nat.cast_natAbs] at this
    exact this
  set c := (D.C[t]! : ℝ) - 1
  have hu : |(s - 1 / 2) * ((p1 : ℝ) - p0)| ≤ ((p1 : ℝ) - p0) / 2 := by
    have : (p0 : ℝ) ≤ p1 := by exact_mod_cast hpp
    rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
  have hv : |(s' - 1 / 2) * ((q1 : ℝ) - q0)| ≤ ((q1 : ℝ) - q0) / 2 := by
    have : (q0 : ℝ) ≤ q1 := by exact_mod_cast hqq
    rw [abs_le]; constructor <;> nlinarith [hs'.1, hs'.2]
  have e1 : (1 - s) * (p0 : ℝ) + s * p1 = ((p0 : ℝ) + p1) / 2 + (s - 1 / 2) * ((p1 : ℝ) - p0) := by ring
  have e2 : (1 - s') * (q0 : ℝ) + s' * q1 = ((q0 : ℝ) + q1) / 2 + (s' - 1 / 2) * ((q1 : ℝ) - q0) := by ring
  rw [e1] at hp hw; rw [e2] at hq hw
  refine law_lt hu hv hp hq hθ (st_mem ht) hw h0 h1 (div_nonneg h2' (by norm_num)) hd ?_
  have f1 : ((p0 : ℝ) + p1) - (q0 + q1) + c / 2 ^ 20 * (q0 + q1) = (1048576 * (((p0 : ℝ) + p1) - (q0 + q1)) + c * (q0 + q1)) / 1048576 := by norm_num; ring
  have f2 : c / 2 ^ 20 * ((p0 : ℝ) + p1) - (((p0 : ℝ) + p1) - (q0 + q1)) = (c * (p0 + p1) - 1048576 * (((p0 : ℝ) + p1) - (q0 + q1))) / 1048576 := by norm_num; ring
  rw [f1, f2, abs_div, abs_div, abs_of_pos (show (0 : ℝ) < 1048576 by norm_num)]
  have := div_lt_div_of_pos_right h3' (show (0 : ℝ) < 1048576 by norm_num)
  calc _ = _ := ?_
    _ < _ := this
    _ = _ := ?_
  · ring
  · norm_num; ring

theorem loT_ok {w1 t : ℕ} (hpp : p0 ≤ p1) (hqq : q0 ≤ q1) (h0 : 0 ≤ w) (h1 : w ≤ w1) (ht : t ≤ 1024) (h : D.loT p0 p1 q0 q1 w1 t = true) : θ ≤ t * st := by
  by_cases ht' : t = 1024
  · rw [ht']; refine hθ.2.trans (le_of_eq ?_); unfold st; push_cast; ring
  · exact (loT_lt hC hs hs' hp hq hθ hw hpp hqq h0 h1 ht ht' h).le

theorem dn_ok {w0 : ℕ} (h0 : (w0 : ℝ) ≤ w) : ∀ (k t s : ℕ), t ≤ 1024 → D.dn p0 p1 q0 q1 w0 k t s ≤ 1024 ∧ (D.dn p0 p1 q0 q1 w0 k t s : ℕ) * st ≤ θ
  | 0, _, _, _ => by simp only [Dat.dn]; exact ⟨by norm_num, by simpa using hθ.1⟩
  | k + 1, t, s, h => by
    rw [Dat.dn]
    split_ifs with g
    · exact ⟨h, upT_ok hC hs hs' hp hq hθ hw h0 h g⟩
    · exact dn_ok h0 k _ _ (by omega)
theorem up_ok {w1 : ℕ} (hpp : p0 ≤ p1) (hqq : q0 ≤ q1) (h0 : 0 ≤ w) (h1 : w ≤ w1) : ∀ (k t s : ℕ), t ≤ 1024 → D.up p0 p1 q0 q1 w1 k t s ≤ 1024 ∧ θ ≤ (D.up p0 p1 q0 q1 w1 k t s : ℕ) * st
  | 0, _, _, _ => by simp only [Dat.up]; exact ⟨le_rfl, hθ.2.trans (le_of_eq (by unfold st; push_cast; ring))⟩
  | k + 1, t, s, h => by
    rw [Dat.up]
    split_ifs with g
    · exact ⟨h, loT_ok hC hs hs' hp hq hθ hw hpp hqq h0 h1 h g⟩
    · exact up_ok hpp hqq h0 h1 k _ _ (by omega)

theorem rng_ok {w0 w1 : ℕ} (hpp : p0 ≤ p1) (hqq : q0 ≤ q1) (h0 : (w0 : ℝ) ≤ w) (h1 : w ≤ w1) :
    ∃ t0 t1 : ℕ, D.rng p0 p1 q0 q1 w0 w1 = (t0, t1) ∧ t1 ≤ 1024 ∧ ∃ t : ℕ, t0 ≤ t ∧ t < t1 ∧ ∃ g ∈ Set.Icc (0 : ℝ) 1, θ = (t + g) * st := by
  have hw0 : (0 : ℝ) ≤ w := (Nat.cast_nonneg _).trans h0
  unfold Dat.rng
  dsimp only
  have A := dn_ok hC hs hs' hp hq hθ hw h0 14
  have B := up_ok hC hs hs' hp hq hθ hw hpp hqq hw0 h1 14
  set a := min (min (guess p0 q0 w0) (guess p0 q1 w0)) (min (guess p1 q0 w0) (guess p1 q1 w0))
  set b := max (max (guess p0 q0 w1) (guess p0 q1 w1)) (max (guess p1 q0 w1) (guess p1 q1 w1))
  have A := A (min 1023 a.toUInt64.toNat) 1 (by omega)
  have B := B (min 1024 b.ceil.toUInt64.toNat) 1 (by omega)
  set t0 := D.dn p0 p1 q0 q1 w0 14 (min 1023 a.toUInt64.toNat) 1
  set t1 := D.up p0 p1 q0 q1 w1 14 (min 1024 b.ceil.toUInt64.toNat) 1
  have top : θ ≤ ((1024 : ℕ) : ℝ) * st := hθ.2.trans (le_of_eq (by unfold st; push_cast; ring))
  have hst := st_pos
  split_ifs with c1 c2
  · exact ⟨_, _, rfl, B.1, step_of c1 A.2 B.2⟩
  · refine ⟨_, _, rfl, by omega, step_of (by omega) A.2 (B.2.trans ?_)⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t1 ≤ t0 + 1)) hst.le
  · refine ⟨_, _, rfl, le_rfl, step_of (by omega) (le_trans ?_ A.2) top⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1023 ≤ t0)) hst.le
end

/-! ## Loops -/
theorem mx_le (r : Array ℕ) : ∀ (k t z : ℕ), z ≤ mx r k t z ∧ ∀ i, t ≤ i → i < t + k → r[i]! ≤ mx r k t z
  | 0, t, z => ⟨le_rfl, fun i h1 h2 => by omega⟩
  | k + 1, t, z => by
    obtain ⟨h1, h2⟩ := mx_le r k (t + 1) (max z r[t]!)
    refine ⟨(le_max_left _ _).trans h1, fun i a b => ?_⟩
    rcases Nat.eq_or_lt_of_le a with e | e
    · rw [← e]; exact (le_max_right _ _).trans h1
    · exact h2 i e (by omega)
theorem rmax_le {r g : Array ℕ} {t0 t1 : ℕ} (hg : ∀ t < 1024, r[t]! ≤ g[t / 16]!) (h1 : t1 ≤ 1024) {t : ℕ} (a : t0 ≤ t) (b : t ≤ t1) : r[t]! ≤ rmax r g t0 t1 := by
  unfold rmax
  dsimp only
  split_ifs with c
  · obtain ⟨x1, x2⟩ := mx_le r (t1 + 1 - 16 * ((t1 + 1) / 16)) (16 * ((t1 + 1) / 16)) (mx g ((t1 + 1) / 16 - (t0 + 15) / 16) ((t0 + 15) / 16) (mx r (16 * ((t0 + 15) / 16) - t0) t0 0))
    obtain ⟨y1, y2⟩ := mx_le g ((t1 + 1) / 16 - (t0 + 15) / 16) ((t0 + 15) / 16) (mx r (16 * ((t0 + 15) / 16) - t0) t0 0)
    obtain ⟨z1, z2⟩ := mx_le r (16 * ((t0 + 15) / 16) - t0) t0 0
    rcases lt_or_ge t (16 * ((t0 + 15) / 16)) with d | d
    · exact (z2 t a (by omega)).trans (y1.trans x1)
    rcases lt_or_ge t (16 * ((t1 + 1) / 16)) with e | e
    · exact (hg t (by omega)).trans ((y2 (t / 16) (by omega) (by omega)).trans x1)
    · exact x2 t e (by omega)
  · exact (mx_le r (t1 + 1 - t0) t0 0).2 t a (by omega)

theorem lp_le (r0 r1 r2 r3 C : Array ℕ) (a0 a1 a2 a3 c : ℕ) (s : Bool) : ∀ (k t z z' : ℕ), z ≤ (lp r0 r1 r2 r3 C a0 a1 a2 a3 c s k t z z').1 ∧ z' ≤ (lp r0 r1 r2 r3 C a0 a1 a2 a3 c s k t z z').2 ∧
    ∀ i, t ≤ i → i < t + k → a0 * r0[i]! + a1 * r1[i]! + a2 * r2[i]! + a3 * r3[i]! ≤ (lp r0 r1 r2 r3 C a0 a1 a2 a3 c s k t z z').1 ∧
      a0 * r0[i]! + a1 * r1[i]! + a2 * r2[i]! + a3 * r3[i]! + c * C[if s then 1024 - i else i]! ≤ (lp r0 r1 r2 r3 C a0 a1 a2 a3 c s k t z z').2
  | 0, t, z, z' => ⟨le_rfl, le_rfl, fun i h1 h2 => by omega⟩
  | k + 1, t, z, z' => by
    rw [lp]
    obtain ⟨h1, h2, h3⟩ := lp_le r0 r1 r2 r3 C a0 a1 a2 a3 c s k (t + 1) (max z (a0 * r0[t]! + a1 * r1[t]! + a2 * r2[t]! + a3 * r3[t]!))
      (max z' (a0 * r0[t]! + a1 * r1[t]! + a2 * r2[t]! + a3 * r3[t]! + c * C[if s then 1024 - t else t]!))
    refine ⟨(le_max_left _ _).trans h1, (le_max_left _ _).trans h2, fun i a b => ?_⟩
    rcases Nat.eq_or_lt_of_le a with e | e
    · rw [← e]; exact ⟨(le_max_right _ _).trans h1, (le_max_right _ _).trans h2⟩
    · exact h3 i e (by omega)
end SigmaFifteen.Tri
