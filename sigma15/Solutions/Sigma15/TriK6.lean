import Solutions.Sigma15.TriK5
import Solutions.Sigma15.OneRun
/-! # Triangles, tables: the one-side bound from runs of cells -/
set_option autoImplicit false
namespace SigmaFifteen.Tri.K
open Finset SigmaFourteen Real

/-- the run as in `OneRun` -/
def Rn.run (R : Rn) : One.Run := ⟨R.a, R.b, R.s⟩
/-- the ends of the cells of a run -/
noncomputable def zn (R : Rn) (i : ℕ) : ℝ := (R.e i : ℝ) / 2 ^ 40
/-- the function of a run -/
noncomputable def Ln (R : Rn) : ℝ → ℝ := pl (R.s.size - 1) (zn R) fun i => (R.s[i]! : ℝ) / 2 ^ 25
theorem zn_eq (R : Rn) (i : ℕ) : zn R i = (R.b + 2 * R.a * i) / 2 ^ 25 := by unfold zn Rn.e; push_cast; ring
theorem zn_lt {R : Rn} (h : 0 < R.a) (i : ℕ) : zn R i < zn R (i + 1) := by
  have : (0 : ℝ) < R.a := by exact_mod_cast h
  rw [zn_eq, zn_eq]; gcongr; push_cast; linarith

theorem lin_pl {R : Rn} (ha : 0 < R.a) (hs : 2 ≤ R.s.size) {r : ℝ} (h0 : (R.b : ℝ) ≤ r * 2 ^ 25) (h1 : r * 2 ^ 25 ≤ R.run.e) : One.lin R.a R.b R.s r = Ln R r := by
  have a0 : (0 : ℝ) < R.a := by exact_mod_cast ha
  unfold One.lin; dsimp only
  set x := (r * 2 ^ 25 - R.b) / (2 * R.a) with hx
  have x0 : 0 ≤ x := div_nonneg (by linarith) (by positivity)
  have xr : r * 2 ^ 25 = R.b + 2 * R.a * x := by rw [hx]; field_simp; ring
  set i := min ⌊x⌋₊ (R.s.size - 2) with hi
  have hin : i < R.s.size - 1 := by have := min_le_right ⌊x⌋₊ (R.s.size - 2); omega
  have x1 : (i : ℝ) ≤ x := (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le x0)
  have x2 : x ≤ i + 1 := by
    rcases le_total ⌊x⌋₊ (R.s.size - 2) with h' | h'
    · rw [hi, min_eq_left h']; exact (Nat.lt_floor_add_one x).le
    · rw [hi, min_eq_right h']
      have e : ((R.s.size - 1 : ℕ) : ℝ) = ((R.s.size - 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : R.s.size - 1 = R.s.size - 2 + 1)
      have h1 : r * 2 ^ 25 ≤ R.b + 2 * R.a * ((R.s.size - 1 : ℕ) : ℝ) := by unfold One.Run.e Rn.run at h1; push_cast at h1 ⊢; exact h1
      rw [xr, e] at h1
      exact le_of_mul_le_mul_left (by linarith : 2 * (R.a : ℝ) * x ≤ 2 * R.a * (((R.s.size - 2 : ℕ) : ℝ) + 1)) (by positivity)
  clear_value i
  have er : r = (R.b + 2 * R.a * x) / 2 ^ 25 := by rw [← xr]; field_simp
  unfold Ln
  rw [pl_cell (fun g _ => zn_lt ha g) hin (by rw [zn_eq, er]; gcongr) (by rw [zn_eq, er]; push_cast; gcongr)]
  have ep : (r - zn R i) / (zn R (i + 1) - zn R i) = x - i := by
    rw [div_eq_iff (sub_pos.2 (zn_lt ha i)).ne', zn_eq, zn_eq, er]; push_cast; ring
  rw [ep]; ring

/-! ## Comparison at a point -/
theorem leK_ok {a b : ℤ} (h : leK a b = true) : 10000 * √3 * a ≤ b := by
  have h := of_decide_eq_true h
  have k0 : (17320508075 : ℝ) / 1000000 ≤ 10000 * √3 := by
    have := Real.le_sqrt' (x := 1.7320508075) (y := 3) (by norm_num) |>.2 (by norm_num); linarith
  have k1 : 10000 * √3 ≤ (17320508076 : ℝ) / 1000000 := by
    have := Real.sqrt_le_iff.2 (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ≤ 1.7320508076 ∧ (3 : ℝ) ≤ 1.7320508076 ^ 2); linarith
  split_ifs at h with c
  · have h : (17320508076 : ℝ) * a ≤ 1000000 * b := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right k1 (by exact_mod_cast c : (0 : ℝ) ≤ a); linarith
  · have h : (17320508075 : ℝ) * a ≤ 1000000 * b := by exact_mod_cast h
    have := mul_le_mul_of_nonpos_right k0 (by exact_mod_cast (not_le.1 c).le : (a : ℝ) ≤ 0); linarith
theorem at1_ok {X : Array ℕ} (hX : Inc X) {V : Array ℤ} {R : Rn} (ha : 0 < R.a) {i g x : ℕ} (hi : i < R.s.size - 1) (hg : g < gn X)
    (e0 : R.e i ≤ x) (e1 : x ≤ R.e (i + 1)) (z0 : zf X g ≤ x) (z1 : x ≤ zf X (g + 1)) (h : at1 X V R i g x = true) :
    10000 * √3 * Ln R ((x : ℝ) / 2 ^ 40) ≤ Sv X V ((x : ℝ) / 2 ^ 40) := by
  have h := leK_ok h
  have a0 : (0 : ℝ) < R.a := by exact_mod_cast ha
  have hz := zf_lt hX g hg
  have hz' : (0 : ℝ) < zf X (g + 1) - zf X g := sub_pos.2 (by exact_mod_cast hz)
  have ee : (R.e (i + 1) : ℝ) = R.e i + 2 * R.a * 32768 := by unfold Rn.e; push_cast; ring
  unfold Ln Sv
  rw [pl_cell (fun g _ => zn_lt ha g) hi (by unfold zn; gcongr) (by unfold zn; gcongr), pl_cell (zr_lt hX) hg (by unfold zr; gcongr) (by unfold zr; gcongr)]
  unfold zn zr
  rw [ee]
  rw [← sub_div, ← sub_div, ← sub_div, ← sub_div, div_div_div_cancel_right₀ (by positivity), div_div_div_cancel_right₀ (by positivity)]
  push_cast [Nat.cast_sub hz.le, Nat.cast_sub e0, Nat.cast_sub z0] at h
  generalize (zf X (g + 1) : ℝ) = Z1 at *; generalize (zf X g : ℝ) = Z0 at *; generalize (R.e i : ℝ) = E0 at *
  generalize (R.s[i]! : ℝ) = s0 at *; generalize (R.s[i + 1]! : ℝ) = s1 at *; generalize (V[g]! : ℝ) = v0 at *; generalize (V[g + 1]! : ℝ) = v1 at *
  generalize 10000 * √3 = κ at *
  have p : 0 < (2 * (R.a : ℝ) * 32768) * (Z1 - Z0) * 2 ^ 25 := by positivity
  refine le_of_mul_le_mul_right ?_ p
  have l : κ * ((1 - (x - E0) / (E0 + 2 * R.a * 32768 - E0)) * (s0 / 2 ^ 25) + (x - E0) / (E0 + 2 * R.a * 32768 - E0) * (s1 / 2 ^ 25)) * ((2 * (R.a : ℝ) * 32768) * (Z1 - Z0) * 2 ^ 25) =
      κ * (((2 * R.a * 32768 - (x - E0)) * s0 + (x - E0) * s1) * (Z1 - Z0)) := by
    rw [add_sub_cancel_left]; field_simp
  have m : ((1 - ((x : ℝ) - Z0) / (Z1 - Z0)) * (v0 / 2 ^ 16) + (x - Z0) / (Z1 - Z0) * (v1 / 2 ^ 16)) * ((2 * (R.a : ℝ) * 32768) * (Z1 - Z0) * 2 ^ 25) =
      ((Z1 - Z0 - (x - Z0)) * v0 + (x - Z0) * v1) * (2 * R.a * 32768) * 512 := by
    have := hz'.ne'; field_simp; ring
  rw [l, m]; exact h

/-! ## The walk -/
theorem between {n n' c c' : ℕ} {z v z' v' : ℕ → ℝ} (h : ∀ g < n, z g < z (g + 1)) (h' : ∀ g < n', z' g < z' (g + 1)) (hc : c < n) (hc' : c' < n') {lo hi r κ : ℝ}
    (a0 : z c ≤ lo) (a1 : hi ≤ z (c + 1)) (b0 : z' c' ≤ lo) (b1 : hi ≤ z' (c' + 1)) (h0 : κ * pl n z v lo ≤ pl n' z' v' lo) (h1 : κ * pl n z v hi ≤ pl n' z' v' hi)
    (r0 : lo ≤ r) (r1 : r ≤ hi) : κ * pl n z v r ≤ pl n' z' v' r := by
  rcases eq_or_lt_of_le (r0.trans r1) with e | e
  · rw [le_antisymm (e ▸ r1) r0]; exact h0
  · have d := sub_pos.2 e
    have hs : (r - lo) / (hi - lo) ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) d.le, (div_le_one d).2 (by linarith)⟩
    have er : r = (1 - (r - lo) / (hi - lo)) * lo + (r - lo) / (hi - lo) * hi := by field_simp; ring
    rw [er, pl_sub h hc a0 a1 e.le hs, pl_sub h' hc' b0 b1 e.le hs]
    have := mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hs.2); have := mul_le_mul_of_nonneg_left h1 hs.1
    linarith
theorem walk_ok {X : Array ℕ} (hX : Inc X) {V : Array ℤ} {R : Rn} (ha : 0 < R.a) (n : ℕ) : ∀ i g : ℕ, i < R.s.size - 1 → g < gn X → walk X V (gn X) R n i g = true →
    ∀ r : ℝ, zn R i ≤ r → zr X g ≤ r → r ≤ zn R (R.s.size - 1) → r ≤ zr X (gn X) → 10000 * √3 * Ln R r ≤ Sv X V r := by
  induction n with
  | zero => intro _ _ _ _ h; simp [walk] at h
  | succ n ih =>
    intro i g hi hg h r r0 r0' r1 r1'
    unfold walk at h; dsimp only at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hz := zf_lt hX g hg
    have he : R.e i ≤ R.e (i + 1) := by unfold Rn.e; gcongr; omega
    have L := at1_ok hX ha hi hg (le_max_left _ _) (h1.trans (min_le_left _ _)) (le_max_right _ _) (h1.trans (min_le_right _ _)) h2
    have H := at1_ok hX ha hi hg ((le_max_left _ _).trans h1) (min_le_left _ _) ((le_max_right _ _).trans h1) (min_le_right _ _) h3
    by_cases hr : r ≤ (min (R.e (i + 1)) (zf X (g + 1)) : ℕ) / 2 ^ 40
    · refine between (fun g _ => zn_lt ha g) (zr_lt hX) hi hg ?_ ?_ ?_ ?_ L H ?_ hr
      · unfold zn; gcongr; exact le_max_left _ _
      · unfold zn; gcongr; exact min_le_left _ _
      · unfold zr; gcongr; exact le_max_right _ _
      · unfold zr; gcongr; exact min_le_right _ _
      · rcases max_choice (R.e i) (zf X g) with e | e <;> rw [e]
        · exact r0
        · exact r0'
    · have hr := (not_le.1 hr).le
      split_ifs at h4 with c d d
      · rw [min_eq_left c] at hr
        rw [show R.s.size - 1 = i + 1 by omega] at r1
        have e : r = zn R (i + 1) := le_antisymm r1 hr
        rw [min_eq_left c] at H; rw [e]; exact H
      · rw [min_eq_left c] at hr
        exact ih (i + 1) g (by omega) hg h4 r hr r0' r1 r1'
      · rw [min_eq_right (not_le.1 c).le] at hr H
        rw [← d] at r1'
        have e : r = zr X (g + 1) := le_antisymm r1' hr
        rw [e]; exact H
      · rw [min_eq_right (not_le.1 c).le] at hr
        exact ih i (g + 1) hi (by omega) h4 r r0 hr r1 r1'

theorem okS_ok {X : Array ℕ} (hX : Inc X) {V : Array ℤ} {R : Rn} (h : okS X V R = true) : 0 < R.a ∧ 2 ≤ R.s.size ∧
    ∀ r : ℝ, (R.b : ℝ) ≤ r * 2 ^ 25 → r * 2 ^ 25 ≤ R.run.e → r ≤ nd X (X.size - 1) → 10000 * √3 * One.lin R.run.a R.run.b R.run.s r ≤ Sv X V r := by
  unfold okS at h; dsimp only at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
  refine ⟨a, b, fun r h0 h1 h2 => ?_⟩
  have zG : zr X (gn X) = nd X (X.size - 1) := by have := zr_eq X (X.size - 1) (e := 0) (by omega); simpa [gn] using this
  have e0 : zn R 0 ≤ r := by rw [zn_eq, div_le_iff₀ (by positivity)]; simpa using h0
  rw [show One.lin R.run.a R.run.b R.run.s r = Ln R r from lin_pl a b h0 h1]
  refine walk_ok hX a _ 0 _ (by omega) c e r e0 (le_trans ?_ e0) ?_ (by rw [zG]; exact h2)
  · unfold zr zn; gcongr
  · rw [zn_eq, le_div_iff₀ (by positivity)]; unfold One.Run.e Rn.run at h1; push_cast at h1 ⊢; exact h1

/-- **`V` lies above the runs** -/
theorem okV_runs {X : Array ℕ} (hX : Inc X) {V : Array ℤ} : ∀ {l : List Rn}, okV X V l = true → ∀ m M : ℕ, One.joined (l.map Rn.run) m M = true →
    ∀ r : ℝ, (m : ℝ) ≤ r * 2 ^ 25 → r * 2 ^ 25 < M → r ≤ nd X (X.size - 1) → 10000 * √3 * One.runs (l.map Rn.run) r ≤ Sv X V r
  | [], _, m, M, h, r, h1, h2, _ => by
    have : (M : ℝ) ≤ m := by exact_mod_cast (by simpa [One.joined] using h : M ≤ m)
    linarith
  | R :: l, hV, m, M, h, r, h1, h2, h3 => by
    have hV' : okS X V R = true ∧ okV X V l = true := by
      unfold okV at hV ⊢; rw [List.map_cons, List.all_cons, Bool.and_eq_true] at hV; exact hV
    rw [List.map_cons, One.joined, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.map_cons, One.runs]
    split_ifs with g
    · exact (okS_ok hX hV'.1).2.2 r ((Nat.cast_le.2 h.1).trans h1) g h3
    · exact okV_runs hX hV'.2 _ M h.2 r (not_le.1 g).le h2 h3
/-- **`Facts.one`** for the function `Sv` of the tables -/
theorem one_of_okV {X : Array ℕ} (hX : Inc X) (hT : 15032385536 ≤ X[X.size - 1]!) {V : Array ℤ} {l : List Rn} (hV : okV X V l = true) (hj : One.joined (l.map Rn.run) 0 1879048193 = true)
    {L : ℕ} {b : ℕ → ℝ} {q : ℕ → Quad} (H : ∀ R ∈ l, R.run.OK L b q) :
    ∀ r : ℝ, 0 < r → r ≤ 4 * (((15 : ℕ) : ℝ) - 1) → -(10000 * √3 * Sterm L b q r) ≤ Sv X V r := fun r hr hr' => by
  refine (One.one_of_runs hj (by simpa using H) (by positivity) r hr hr').trans ?_
  push_cast at hr'
  refine okV_runs hX hV 0 1879048193 hj r (by push_cast; positivity) (by push_cast; linarith) (hr'.trans ?_)
  have : (15032385536 : ℝ) ≤ X[X.size - 1]! := by exact_mod_cast hT
  unfold nd; rw [le_div_iff₀ (by positivity)]; linarith
end SigmaFifteen.Tri.K
