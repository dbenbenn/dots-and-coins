import Solutions.Sigma15.TriKP
import Solutions.Sigma15.Trig
import Mathlib.Analysis.Real.Pi.Bounds
/-! # Triangles, tables: the cosines -/
set_option autoImplicit false
namespace SigmaFifteen.Tri.K
open SigmaFifteen.Model

/-! ## The step -/
theorem uv_dbl {c s c' s' : ℤ} {u τ : ℝ} (h : UV (c / 2 ^ 70) (s / 2 ^ 70) u τ) (h1 : c ^ 2 + s ^ 2 ≤ (2 ^ 70) ^ 2)
    (h2 : (c' * 2 ^ 70 - (c * c - s * s)) ^ 2 + (s' * 2 ^ 70 - (s * c + c * s)) ^ 2 ≤ (2 ^ 71) ^ 2) :
    UV (c' / 2 ^ 70) (s' / 2 ^ 70) (2 * u) (2 * τ + 1 / 2 ^ 69) := by
  have h1' : ((c : ℝ) / 2 ^ 70) ^ 2 + (s / 2 ^ 70) ^ 2 ≤ 1 := by
    have : (c : ℝ) ^ 2 + (s : ℝ) ^ 2 ≤ (2 ^ 70) ^ 2 := by exact_mod_cast h1
    rw [div_pow, div_pow, ← add_div]; exact (div_le_one (by positivity)).2 this
  have := (h.add h h1').round (c' := (c' : ℝ) / 2 ^ 70) (s' := (s' : ℝ) / 2 ^ 70) (ρ := 1 / 2 ^ 69) (by positivity) (by
    have h2 : ((c' : ℝ) * 2 ^ 70 - (c * c - s * s)) ^ 2 + ((s' : ℝ) * 2 ^ 70 - (s * c + c * s)) ^ 2 ≤ (2 ^ 71) ^ 2 := by exact_mod_cast h2
    have e : ((c' : ℝ) / 2 ^ 70 - (c / 2 ^ 70 * (c / 2 ^ 70) - s / 2 ^ 70 * (s / 2 ^ 70))) ^ 2 + ((s' : ℝ) / 2 ^ 70 - (s / 2 ^ 70 * (c / 2 ^ 70) + c / 2 ^ 70 * (s / 2 ^ 70))) ^ 2
      = (((c' : ℝ) * 2 ^ 70 - (c * c - s * s)) ^ 2 + ((s' : ℝ) * 2 ^ 70 - (s * c + c * s)) ^ 2) / (2 ^ 140) ^ 2 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    exact h2.trans (by norm_num))
  rw [show 2 * u = u + u by ring, show 2 * τ = τ + τ by ring]; exact this

theorem step_uv : UV (cc1 / 2 ^ 60) (ss1 / 2 ^ 60) (Real.pi / 1024) (5 / 10 ^ 17) := by
  have a := Real.pi_gt_d20; have b := Real.pi_lt_d20
  have h := UV.small (t := 314159265358979323846 / 10 ^ 20 / 65536) (by rw [abs_of_pos (by norm_num)]; norm_num)
  have h := h.angle (v := Real.pi / 65536) (η := 1 / 10 ^ 24) (by rw [abs_le]; constructor <;> linarith)
  have h := h.round (c' := ((1180591619360943203355 : ℤ) : ℝ) / 2 ^ 70) (s' := ((56593901994552563 : ℤ) : ℝ) / 2 ^ 70) (ρ := 1 / 2 ^ 69) (by positivity) (by norm_num)
  have h := uv_dbl (c := 1180591619360943203355) (s := 56593901994552563) (c' := 1180591615291538906785) (s' := 113187803859055375) h (by norm_num) (by norm_num)
  have h := uv_dbl (c := 1180591615291538906785) (s := 113187803859055375) (c' := 1180591599013921767784) (s' := 226375606677712749) h (by norm_num) (by norm_num)
  have h := uv_dbl (c := 1180591599013921767784) (s := 226375606677712749) (c' := 1180591533903453960927) (s' := 452751205032241554) h (by norm_num) (by norm_num)
  have h := uv_dbl (c := 1180591533903453960927) (s := 452751205032241554) (c' := 1180591273461594705217) (s' := 905502343479013398) h (by norm_num) (by norm_num)
  have h := uv_dbl (c := 1180591273461594705217) (s := 905502343479013398) (c' := 1180590231694349200600) (s' := 1811004154274327880) h (by norm_num) (by norm_num)
  have h := uv_dbl (c := 1180590231694349200600) (s := 1811004154274327880) (c' := 1180586064628431414277) (s' := 3622004047080944643) h (by norm_num) (by norm_num)
  have h := h.round (c' := (cc1 : ℝ) / 2 ^ 60) (s' := (ss1 : ℝ) / 2 ^ 60) (ρ := 15 / 10 ^ 18) (by positivity) (by norm_num [cc1, ss1])
  rw [show 2 * (2 * (2 * (2 * (2 * (2 * (Real.pi / 65536)))))) = Real.pi / 1024 by ring] at h
  refine h.mono ?_
  rw [abs_of_pos (by norm_num)]; norm_num

/-! ## The table -/
theorem fl_sub (a : ℤ) : (0 : ℝ) ≤ a / U60 - ((a / U60 : ℤ) : ℝ) ∧ (a : ℝ) / U60 - ((a / U60 : ℤ) : ℝ) ≤ 1 := by
  have h0 : (0 : ℤ) < U60 := by decide
  have h0' : (0 : ℝ) < U60 := by exact_mod_cast h0
  have e : ((a % U60 : ℤ) : ℝ) = a - U60 * ((a / U60 : ℤ) : ℝ) := by exact_mod_cast Int.emod_def a U60
  have e1 : (0 : ℝ) ≤ ((a % U60 : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg a h0.ne'
  have e2 : ((a % U60 : ℤ) : ℝ) ≤ U60 := by exact_mod_cast (Int.emod_lt_of_pos a h0).le
  have : (a : ℝ) / U60 - ((a / U60 : ℤ) : ℝ) = ((a % U60 : ℤ) : ℝ) / U60 := by rw [e]; field_simp
  rw [this]; exact ⟨by positivity, (div_le_one h0').2 e2⟩

/-- what is evaluated: norms, and the entries of the table of cosines are exact enough -/
def wk : ℕ → ℕ → ℤ × ℤ → Bool
  | 0, _, _ => true
  | n + 1, t, p => decide (p.1 ^ 2 + p.2 ^ 2 ≤ U60 ^ 2) && (t % 512 == 0 ||
      (decide (0 ≤ (U60 - p.1 + 262144) / 1099511627776) && decide ((U60 - p.1 + 262144) / 1099511627776 * 1099511627776 ≤ U60 - p.1 - 262144) && decide ((U60 - p.1 + 262144) / 1099511627776 < 2097152)))
      && wk n (t + 1) (rot p)
theorem wk_all : wk 1025 0 (U60, 0) = true := by decide +kernel
/-- the same as a statement -/
def Wk (p : ℤ × ℤ) (k : ℕ) : Prop := p.1 ^ 2 + p.2 ^ 2 ≤ U60 ^ 2 ∧ (k % 512 = 0 ∨
      (0 ≤ (U60 - p.1 + 262144) / 1099511627776 ∧ (U60 - p.1 + 262144) / 1099511627776 * 1099511627776 ≤ U60 - p.1 - 262144 ∧ (U60 - p.1 + 262144) / 1099511627776 < 2097152))
theorem wk_ok : ∀ (n t : ℕ), wk n t (cs t) = true → ∀ k, t ≤ k → k < t + n → Wk (cs k) k
  | 0, t, _, k, h1, h2 => by omega
  | n + 1, t, h, k, h1, h2 => by
    rw [wk, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      refine ⟨of_decide_eq_true h.1.1, ?_⟩
      have := h.1.2
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      tauto
    · exact wk_ok n (t + 1) h.2 k e (by omega)
theorem cs_fact {t : ℕ} (h : t ≤ 1024) : Wk (cs t) t := wk_ok 1025 0 wk_all t (Nat.zero_le t) (by omega)

theorem cs_uv {t : ℕ} (h : t ≤ 1024) : UV ((cs t).1 / U60) ((cs t).2 / U60) (t * (Real.pi / 1024)) (t * (5 / 10 ^ 17 + 1 / 2 ^ 59)) := by
  have u : (U60 : ℝ) = 2 ^ 60 := by norm_num [U60]
  refine UV.table (N := 1024) (C := fun k => ((cs k).1 : ℝ) / U60) (S := fun k => ((cs k).2 : ℝ) / U60) step_uv (by positivity) (by norm_num [cs, U60]) (fun k hk => ?_) (fun k hk => ?_) t h
  · have := (cs_fact hk.le).1
    have : ((cs k).1 : ℝ) ^ 2 + ((cs k).2 : ℝ) ^ 2 ≤ U60 ^ 2 := by exact_mod_cast this
    rw [div_pow, div_pow, ← add_div]; exact (div_le_one (by rw [u]; positivity)).2 this
  · have a := fl_sub ((cs k).1 * cc1 - (cs k).2 * ss1); have b := fl_sub ((cs k).2 * cc1 + (cs k).1 * ss1)
    simp only [cs, rot]
    generalize ((cs k).1 * cc1 - (cs k).2 * ss1) / U60 = p at *
    generalize ((cs k).2 * cc1 + (cs k).1 * ss1) / U60 = q at *
    push_cast at a b
    rw [u] at a b ⊢
    generalize ((cs k).1 : ℝ) = x at *; generalize ((cs k).2 : ℝ) = y at *
    have e : ((p : ℝ) / 2 ^ 60 - (x / 2 ^ 60 * (cc1 / 2 ^ 60) - y / 2 ^ 60 * (ss1 / 2 ^ 60))) ^ 2 + ((q : ℝ) / 2 ^ 60 - (y / 2 ^ 60 * (cc1 / 2 ^ 60) + x / 2 ^ 60 * (ss1 / 2 ^ 60))) ^ 2
      = (((x * cc1 - y * ss1) / 2 ^ 60 - p) ^ 2 + ((y * cc1 + x * ss1) / 2 ^ 60 - q) ^ 2) / (2 ^ 60) ^ 2 := by field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    have a2 := pow_le_one₀ (n := 2) a.1 a.2; have b2 := pow_le_one₀ (n := 2) b.1 b.2
    have : ((1 : ℝ) / 2 ^ 59) ^ 2 * (2 ^ 60) ^ 2 = 4 := by norm_num
    rw [this]; linarith

/-- **the error of the table** -/
theorem cs_err {t : ℕ} (h : t ≤ 1024) : |((cs t).1 : ℝ) - U60 * Real.cos (t * Real.pi / 1024)| ≤ 262144 := by
  have h2 := (cs_uv h).2; have h0 := (cs_uv h).1
  have a : |((cs t).1 : ℝ) / U60 - Real.cos (t * (Real.pi / 1024))| ≤ t * (5 / 10 ^ 17 + 1 / 2 ^ 59) :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (((cs t).2 : ℝ) / U60 - Real.sin (t * (Real.pi / 1024)))]) h0
  have ht : (t : ℝ) ≤ 1024 := by exact_mod_cast h
  have b : (t : ℝ) * (5 / 10 ^ 17 + 1 / 2 ^ 59) ≤ 262144 / 2 ^ 60 := (mul_le_mul_of_nonneg_right ht (by positivity)).trans (by norm_num)
  have u : (U60 : ℝ) = 2 ^ 60 := by norm_num [U60]
  rw [mul_div_assoc, u]
  rw [u] at a
  have e : ((cs t).1 : ℝ) - 2 ^ 60 * Real.cos (t * (Real.pi / 1024)) = 2 ^ 60 * ((cs t).1 / 2 ^ 60 - Real.cos (t * (Real.pi / 1024))) := by field_simp
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ (2 : ℝ) ^ 60 * (262144 / 2 ^ 60) := mul_le_mul_of_nonneg_left (a.trans b) (by positivity)
    _ = _ := by norm_num

theorem csGo_size : ∀ (n t : ℕ) (r : Array ℤ), (csGo n (cs t) r).size = r.size + n
  | 0, _, r => by simp [csGo]
  | n + 1, t, r => by rw [csGo, show rot (cs t) = cs (t + 1) from rfl, csGo_size n]; simp; omega
theorem csGo_get : ∀ (n t : ℕ) (r : Array ℤ), r.size = t → (∀ k < t, r[k]! = (cs k).1) → ∀ k < t + n, (csGo n (cs t) r)[k]! = (cs k).1
  | 0, _, r, _, h, k, hk => by simpa [csGo] using h k hk
  | n + 1, t, r, h0, h, k, hk => by
    rw [csGo, show rot (cs t) = cs (t + 1) from rfl]
    refine csGo_get n (t + 1) _ (by simp [h0]) (fun k hk => ?_) k (by omega)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with e | e
    · have := h k e
      rw [getElem!_pos r k (by omega)] at this
      rw [getElem!_pos _ k (by simp; omega), Array.getElem_push_lt (by omega)]; exact this
    · subst e
      rw [getElem!_pos _ k (by simp; omega)]; simp [← h0]
theorem cosT_get {t : ℕ} (h : t ≤ 1024) : cosT[t]! = (cs t).1 := csGo_get 1025 0 #[] rfl (by simp) t (by omega)

theorem map_range_get {α : Type} [Inhabited α] (f : ℕ → α) {n k : ℕ} (h : k < n) : ((Array.range n).map f)[k]! = f k := by
  rw [getElem!_pos _ k (by simpa using h)]; simp

theorem mkC_get {t : ℕ} (h : t ≤ 1024) : mkC[t]! = cEnt cosT t := map_range_get _ (by omega)
theorem c_exact {t : ℕ} (h : t ≤ 1024) (h0 : t % 512 = 0) : ((t / 512 * 1048576 : ℕ) : ℝ) = 2 ^ 20 * (1 - Real.cos (t * Real.pi / 1024)) := by
  obtain rfl | rfl | rfl : t = 0 ∨ t = 512 ∨ t = 1024 := by omega
  · simp
  · rw [show ((512 : ℕ) : ℝ) * Real.pi / 1024 = Real.pi / 2 by push_cast; ring]; norm_num
  · rw [show ((1024 : ℕ) : ℝ) * Real.pi / 1024 = Real.pi by push_cast; ring]; norm_num
theorem mkC_ok {t : ℕ} (h : t ≤ 1024) : 2 ^ 20 * (1 - Real.cos (t * Real.pi / 1024)) ≤ mkC[t]! ∧ (mkC[t]! : ℝ) - 1 ≤ 2 ^ 20 * (1 - Real.cos (t * Real.pi / 1024)) ∧ mkC[t]! ≤ 2 ^ 21 := by
  rw [mkC_get h, cEnt]
  split_ifs with h0
  · rw [c_exact h h0]; exact ⟨le_rfl, by linarith, by omega⟩
  · rw [cosT_get h]
    have e := abs_le.1 (cs_err h)
    obtain ⟨h1, h2, h3⟩ := (cs_fact h).2.resolve_left h0
    have u : (U60 : ℝ) = 2 ^ 60 := by norm_num [U60]
    have k := Int.lt_ediv_add_one_mul_self (U60 - (cs t).1 + 262144) (show (0 : ℤ) < 1099511627776 by norm_num)
    generalize (U60 - (cs t).1 + 262144) / 1099511627776 = z at *
    have ez : (((z + 1).toNat : ℕ) : ℝ) = z + 1 := by
      have : (((z + 1).toNat : ℕ) : ℤ) = z + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have k' : (U60 : ℝ) - (cs t).1 + 262144 < (z + 1) * 1099511627776 := by exact_mod_cast k
    have h2' : (z : ℝ) * 1099511627776 ≤ U60 - (cs t).1 - 262144 := by exact_mod_cast h2
    rw [u] at h2'
    rw [u] at e k'
    refine ⟨?_, ?_, by omega⟩
    · rw [ez]; norm_num at *; linarith [e.1, e.2]
    · rw [ez]; norm_num at *; linarith [e.1, e.2]

theorem mkCd_ok {s : ℕ} (h : s < 2048) : 2 ^ 26 * (1 + Real.cos (s * Real.pi / 1024)) ≤ mkCd[s]! := by
  rw [show mkCd[s]! = dEnt cosT s from map_range_get _ h, dEnt]
  have key : ∀ t : ℕ, t ≤ 1024 → 2 ^ 26 * (1 + Real.cos (t * Real.pi / 1024)) ≤ (((U60 + cosT[t]! + 262144) / 17179869184 + 1).toNat : ℝ) := by
    intro t ht
    rw [cosT_get ht]
    have e := abs_le.1 (cs_err ht)
    have u : (U60 : ℝ) = 2 ^ 60 := by norm_num [U60]
    have k := Int.lt_ediv_add_one_mul_self (U60 + (cs t).1 + 262144) (show (0 : ℤ) < 17179869184 by norm_num)
    generalize (U60 + (cs t).1 + 262144) / 17179869184 = z at *
    have ez : (z : ℝ) + 1 ≤ (((z + 1).toNat : ℕ) : ℝ) := by exact_mod_cast Int.self_le_toNat (z + 1)
    have k' : (U60 : ℝ) + (cs t).1 + 262144 < (z + 1) * 17179869184 := by exact_mod_cast k
    rw [u] at e k'
    refine le_trans ?_ ez
    norm_num at *; linarith [e.1, e.2]
  split_ifs with h1
  · exact key s h1
  · have := key (2048 - s) (by omega)
    rwa [show ((2048 - s : ℕ) : ℝ) * Real.pi / 1024 = 2 * Real.pi - s * Real.pi / 1024 by rw [Nat.cast_sub h.le]; push_cast; ring, Real.cos_two_pi_sub] at this
end SigmaFifteen.Tri.K
