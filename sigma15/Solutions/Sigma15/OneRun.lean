import Solutions.Sigma15.OneCellE
import Solutions.Sigma15.OneCellP
/-! # The one-partner bound by arcs: runs of cells against stored values -/
set_option autoImplicit false
open SigmaFourteen
namespace SigmaFifteen.One
open SigmaFifteen SigmaFifteen.OneArc
noncomputable section

/-- the function given by values at equidistant points: linear between them -/
def lin (a b : ℕ) (s : Array Int) (r : ℝ) : ℝ :=
  let x := (r * 2 ^ 25 - b) / (2 * a)
  let i := min ⌊x⌋₊ (s.size - 2)
  ((i + 1 - x) * (s[i]! : ℝ) + (x - i) * (s[i + 1]! : ℝ)) / 2 ^ 25

/-- what a cell gives -/
def CellSound (E : Env) (L : ℕ) (b : ℕ → ℝ) (q : ℕ → Quad) : Prop :=
  ∀ (τ : Tol) (rc a : ℕ) (A B : ℤ), E.cell τ rc a = some (A, B) → ∀ ε ∈ I1, 0 < rOf rc a ε → -(Sterm L b q (rOf rc a ε)) ≤ (A + B * ε) / 2 ^ 57

/-- **Every answer of the program is a bound of the one-partner term.** -/
theorem cell_sound {lev s levS levM : ℕ} (h1 : lev + 5 ≤ Dm) (h2 : s + levS + 5 ≤ Dm) (h3 : levM ≤ Dm) {b : ℕ → ℝ} {q : ℕ → Quad} (R : Rule b q) :
    CellSound (mkEnv lev s levS levM) 12 b q := by
  intro τ rc a A B h ε hε hr
  have hE := mkEnv_ok h1 h2 h3
  have hD := dens_rule R
  generalize mkEnv lev s levS levM = E at h hE
  have hL : ∀ (M : Mdl) (S : Set PQ) (c : PQ) (x : ℝ → PQ → ℝ), MdlOK M S c x → ∀ dc, (loLine E.T M dc).1 ≠ 0 →
      AffLo S c dc (fun ε p => arcU (x ε p)) (loLine E.T M dc).1 (sgn M.neg (loLine E.T M dc).2) ∧ (loLine E.T M dc).2 ≤ (loLine E.T M dc).1 :=
    fun M S c x hm dc hne => loLine_ok hE.tab hm dc hne
  have g : stripOK (mkCel rc a) E.s = true ∧ a ≠ 0 ∧ a ≤ 16777216 ∧ a ≤ rc ∧ rc + a ≤ 2013265920 ∧ (rc ≠ a → 8 * a ≤ rc) := by
    have h := h
    unfold Env.cell at h
    dsimp only at h
    split_ifs at h with c1 c2 c3
    all_goals
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, not_lt, Bool.not_eq_false] at c1
      first
        | exact ⟨c1.1.1.1.1, c1.1.1.1.2, c1.1.1.2, c1.1.2, c1.2, fun h => absurd c2 h⟩
        | exact ⟨c1.1.1.1.1, c1.1.1.1.2, c1.1.1.2, c1.1.2, c1.2, fun _ => not_lt.1 c3⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g
  by_cases hc : rc = a
  · subst hc
    refine cell_zero hE hD g5 hε hr (cellZ_ok g1 hr ?_) hL h
    have r0 : (0 : ℝ) ≤ rc := Nat.cast_nonneg _
    unfold rOf; rw [mul_div_cancel₀ _ (by positivity)]; nlinarith [hε.2]
  · exact cell_pos hE hD (Nat.pos_of_ne_zero g2) (g6 hc) g5 (cellH_ok hE.tab ⟨Nat.pos_of_ne_zero g2, by omega, g6 hc, by omega⟩ g1) hL h hε

theorem okRun_ok {E : Env} {L : ℕ} {bb : ℕ → ℝ} {q : ℕ → Quad} (hE : CellSound E L bb q) {τs : List Tol} {a b : ℕ} (ha : 0 < a) {s : Array Int} (hs : 2 ≤ s.size)
    (h : E.okRun τs a b s = true) {r : ℝ} (hr : 0 < r) (h0 : (b : ℝ) ≤ r * 2 ^ 25) (h1 : r * 2 ^ 25 ≤ b + 2 * a * ((s.size - 1 : ℕ) : ℝ)) :
    -(Sterm L bb q r) ≤ lin a b s r := by
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  unfold lin
  dsimp only
  set x := (r * 2 ^ 25 - b) / (2 * a) with hx
  have x0 : 0 ≤ x := div_nonneg (by linarith) (by positivity)
  have xr : r * 2 ^ 25 = b + 2 * a * x := by rw [hx]; field_simp; ring
  set i := min ⌊x⌋₊ (s.size - 2) with hi
  have hin : i < s.size - 1 := by have := min_le_right ⌊x⌋₊ (s.size - 2); omega
  have x1 : (i : ℝ) ≤ x := (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le x0)
  have x2 : x ≤ i + 1 := by
    rcases le_total ⌊x⌋₊ (s.size - 2) with h' | h'
    · rw [hi, min_eq_left h']; exact (Nat.lt_floor_add_one x).le
    · rw [hi, min_eq_right h']
      have e : ((s.size - 1 : ℕ) : ℝ) = ((s.size - 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : s.size - 1 = s.size - 2 + 1)
      rw [xr, e] at h1
      have := le_of_mul_le_mul_left (by linarith : 2 * (a : ℝ) * x ≤ 2 * a * (((s.size - 2 : ℕ) : ℝ) + 1)) (by positivity)
      exact this
  clear_value i
  unfold Env.okRun at h
  simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp] at h
  have h := h i hin
  change E.okC τs (b + 2 * a * i + a) a s[i]! s[i + 1]! = true at h
  unfold Env.okC at h
  dsimp only at h
  rw [List.any_eq_true] at h
  obtain ⟨τ, -, h⟩ := h
  split at h
  · exact absurd h (by simp)
  rename_i A B hc
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  have g1 : (A : ℝ) - B ≤ s[i]! * 4294967296 := by have := h.1; unfold sU at this; exact_mod_cast this
  have g2 : (A : ℝ) + B ≤ s[i + 1]! * 4294967296 := by have := h.2; unfold sU at this; exact_mod_cast this
  set ε := 2 * (x - i) - 1 with hε
  have e1 : ε ∈ I1 := ⟨by rw [hε]; linarith, by rw [hε]; linarith⟩
  have er : rOf (b + 2 * a * i + a) a ε = r := by
    unfold rOf; push_cast; rw [div_eq_iff (by positivity), xr, hε]; ring
  have := hE _ _ _ A B hc ε e1 (by rw [er]; exact hr)
  rw [er] at this
  refine this.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have m1 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ i + 1 - x by linarith)
  have m2 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ x - i by linarith)
  have e2 : (A : ℝ) + B * ε = (i + 1 - x) * (A - B) + (x - i) * (A + B) := by rw [hε]; ring
  rw [e2]
  norm_num
  nlinarith

/-- a run: half width of the cells, begin, values; unit of lengths `2^-25` -/
structure Run where
  a : ℕ
  b : ℕ
  s : Array Int
/-- the end -/
def Run.e (R : Run) : ℕ := R.b + 2 * R.a * (R.s.size - 1)
/-- the values of a run are bounds -/
def Run.OK (R : Run) (L : ℕ) (b : ℕ → ℝ) (q : ℕ → Quad) : Prop :=
  ∀ r : ℝ, 0 < r → (R.b : ℝ) ≤ r * 2 ^ 25 → r * 2 ^ 25 ≤ R.e → -(Sterm L b q r) ≤ lin R.a R.b R.s r
theorem Run.ok {E : Env} {L : ℕ} {bb : ℕ → ℝ} {q : ℕ → Quad} (hE : CellSound E L bb q) (τs : List Tol) {R : Run} (ha : 0 < R.a) (hs : 2 ≤ R.s.size)
    (h : E.okRun τs R.a R.b R.s = true) : R.OK L bb q := fun _ hr h0 h1 =>
  okRun_ok hE ha hs h hr h0 (by unfold Run.e at h1; push_cast at h1 ⊢; exact h1)

/-- the function of a list of runs: the first run that reaches `r` -/
def runs : List Run → ℝ → ℝ
  | [], _ => 0
  | R :: l, r => if r * 2 ^ 25 ≤ R.e then lin R.a R.b R.s r else runs l r
/-- the runs join, from `m` to `M` -/
def joined : List Run → ℕ → ℕ → Bool
  | [], m, M => M ≤ m
  | R :: l, m, M => R.b ≤ m && joined l R.e M
theorem runs_ok {L : ℕ} {b : ℕ → ℝ} {q : ℕ → Quad} : ∀ (l : List Run) (m M : ℕ), joined l m M = true → (∀ R ∈ l, R.OK L b q) →
    ∀ r : ℝ, 0 < r → (m : ℝ) ≤ r * 2 ^ 25 → r * 2 ^ 25 < M → -(Sterm L b q r) ≤ runs l r
  | [], m, M, h, _, r, _, h1, h2 => by
    have : (M : ℝ) ≤ m := by exact_mod_cast (by simpa [joined] using h : M ≤ m)
    linarith
  | R :: l, m, M, h, H, r, hr, h1, h2 => by
    rw [joined, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [runs]
    split_ifs with g
    · exact H R List.mem_cons_self r hr ((Nat.cast_le.2 h.1).trans h1) g
    · exact runs_ok l _ M h.2 (fun R hR => H R (List.mem_cons_of_mem _ hR)) r hr (not_le.1 g).le h2
/-- **`Facts.one`** for `15` points -/
theorem one_of_runs {L : ℕ} {b : ℕ → ℝ} {q : ℕ → Quad} {l : List Run} (h : joined l 0 1879048193 = true) (H : ∀ R ∈ l, R.OK L b q) {κ : ℝ} (hκ : 0 < κ) :
    ∀ r : ℝ, 0 < r → r ≤ 4 * (((15 : ℕ) : ℝ) - 1) → -(κ * Sterm L b q r) ≤ κ * runs l r := fun r hr hr' => by
  have := runs_ok l 0 1879048193 h H r hr (by push_cast; positivity) (by push_cast at hr' ⊢; linarith)
  have := mul_le_mul_of_nonneg_left this hκ.le
  linarith
end
end SigmaFifteen.One
