import Solutions.Sigma15R.BesTp
import Solutions.Sigma15R.BesR
/-! # Pairs: a z cell from its parts, for any checker with the statement of `chkV_sound`

The proof of `PrZ.zcell_sound` with the checker as a variable. -/
set_option autoImplicit false
set_option linter.auxLemma false
noncomputable section
namespace SigmaFifteen.Bes.Q
open MeasureTheory SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen SigmaFifteen.FarR SigmaFifteen.FarR.Pair SigmaFifteen.FarR.Pair.Z
open SigmaFifteen.FarR.OneB (I64)

variable {ck : Chk} {nd0 nd1 : Pp.ND} {z0 z1 : ℤ} {single : Bool} {tol : Float} {n d : ℕ}
/-- the statement of `chkV_sound` for a checker -/
def ChkSound (ck : Chk) : Prop := ∀ {bp0 bp1 : Pp.BP} {F0 F1 : PQ → ℝ → ℝ} (_ : PSpec bp0 F0) (_ : PSpec bp1 F1)
    {z0 z1 : ℤ} (_ : 0 ≤ z0) (_ : z0 < z1) {single : Bool} {tol : Float} {n d : ℕ} {b : Bv}
    (_ : ck Pgen rules_gen p0_gen bp0 bp1 z0 z1 single tol n d b = true) {x : PQ} {ψ z : ℝ} (_ : InBv b x ψ z)
    (_ : (z0 : ℝ) / 2 ^ 28 ≤ z) (_ : z ≤ (z1 : ℝ) / 2 ^ 28) (_ : 0 ≤ ψ) (_ : ψ ≤ Real.pi / 6)
    (_ : ¬ isLat x) (_ : ¬ isLat (circ z ψ)) (_ : single = false → ¬ isLat (x - circ z ψ)),
    Gs single x (circ z ψ) ≤ Bes.lin (z0 / 2 ^ 28) (z1 / 2 ^ 28) (F0 x ψ) (F1 x ψ) z
/-- the base cell `(k, i2, i1)` is accepted -/
def RootC (ck : Chk) (nd0 nd1 : Pp.ND) (z0 z1 : ℤ) (single : Bool) (tol : Float) (n d k i2 i1 : ℕ) : Prop :=
  ∃ s0 s1 r0 r1 bp0 bp1, Pp.slice nd0 (256 * k) = some s0 ∧ Pp.slice nd1 (256 * k) = some s1 ∧ Pp.row s0 (i2 : ℤ) = some r0 ∧ Pp.row s1 (i2 : ℤ) = some r1 ∧
    Pp.base r0 (i1 : ℤ) = some bp0 ∧ Pp.base r1 (i1 : ℤ) = some bp1 ∧
    ck Pgen rules_gen p0_gen bp0 bp1 z0 z1 single tol n d (rootB z0 z1 k (i2 : ℤ) (i1 : ℤ)) = true
theorem rowsBadC_sound {k r m : ℕ} (h : rowsBadC Pgen rules_gen p0_gen ck nd0 nd1 z0 z1 single tol n d k r m = 0) {i2 i1 : ℕ} (h1 : r ≤ i2) (h2 : i2 < r + m) (hi : i1 < 256) :
    RootC ck nd0 nd1 z0 z1 single tol n d k i2 i1 := by
  unfold rowsBadC at h
  exact rowsG_sound (fun _ _ => rfl) h h1 h2 hi
/-- what a part proves -/
def TaskC (ck : Chk) (nd0 nd1 : Pp.ND) (z0 z1 : ℤ) (single : Bool) (tol : Float) (n d : ℕ) (l : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ t ∈ l, rowsBadC Pgen rules_gen p0_gen ck nd0 nd1 z0 z1 single tol n d t.1 t.2.1 t.2.2 = 0
/-- **a part that is accepted has no failed task** -/
theorem tasksC_sound {l : List (ℕ × ℕ × ℕ)} (h : tasksBadC Pgen rules_gen p0_gen ck nd0 nd1 z0 z1 single tol n d l = 0) : TaskC ck nd0 nd1 z0 z1 single tol n d l := fun t ht => by
  unfold tasksBadC at h; rw [List.foldl_map] at h
  have := (fold_zero (fun c a => Nat.le_add_right c _) h).2 t ht
  rwa [Nat.zero_add] at this
theorem TaskC.app {l l' : List (ℕ × ℕ × ℕ)} (h : TaskC ck nd0 nd1 z0 z1 single tol n d l) (h' : TaskC ck nd0 nd1 z0 z1 single tol n d l') : TaskC ck nd0 nd1 z0 z1 single tol n d (l ++ l') :=
  fun t ht => (List.mem_append.1 ht).elim (h t) (h' t)
theorem roots_ofC {l : List (ℕ × ℕ × ℕ)} (h : TaskC ck nd0 nd1 z0 z1 single tol n d l) (hc : covL l = true) :
    ∀ k < 44, ∀ i2 : ℕ, i2 < 256 → ∀ i1 : ℕ, i1 < 256 → RootC ck nd0 nd1 z0 z1 single tol n d k i2 i1 := fun k hk i2 h2 i1 h1 => by
  obtain ⟨t, ht, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hc k (List.mem_range.2 hk)) i2 (List.mem_range.2 h2))
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e
  have := h t ht; rw [e.1.1] at this
  exact rowsBadC_sound this e.1.2 e.2 h1

/-- **soundness of one z cell** (over the fundamental domain), any sound checker -/
theorem cell_soundC (hS : ChkSound ck) {P0 P1 : ℤ} {l0 l1 : List WD} (hp0 : Pp.prep 7 P0 l0 = some nd0) (hp1 : Pp.prep 7 P1 l1 = some nd1)
    (hz0p : 0 ≤ z0) (hz : z0 < z1) (hr : ∀ k < 44, ∀ i2 : ℕ, i2 < 256 → ∀ i1 : ℕ, i1 < 256 → RootC ck nd0 nd1 z0 z1 single tol n d k i2 i1)
    {z : ℝ} (hz0 : (z0 : ℝ) / 2 ^ 28 ≤ z) (hz1 : z ≤ (z1 : ℝ) / 2 ^ 28) {x : PQ} {ψ : ℝ}
    (hx1 : 0 ≤ x.1) (hx1' : x.1 ≤ 2) (hx2 : 0 ≤ x.2) (hx2' : x.2 ≤ 1) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ Real.pi / 6)
    (hx : ¬ isLat x) (hw : ¬ isLat (circ z ψ)) (hy : single = false → ¬ isLat (x - circ z ψ)) :
    Gs single x (circ z ψ) ≤ Bes.lin ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28)
      (TP ((P0 : ℝ) / 2 ^ 30) (Bes.wavesR l0) x ψ) (TP ((P1 : ℝ) / 2 ^ 30) (Bes.wavesR l1) x ψ) z := by
  have pp := Real.pi_pos
  obtain ⟨c1, a1, b1⟩ := idx (a := 128 * x.1) (N := 256) (by linarith) (by push_cast; linarith) (by norm_num)
  obtain ⟨c2, a2, b2⟩ := idx (a := 256 * x.2) (N := 256) (by linarith) (by push_cast; linarith) (by norm_num)
  set i1 := min (256 - 1) ⌊128 * x.1⌋₊
  set i2 := min (256 - 1) ⌊256 * x.2⌋₊
  have v0 : 0 ≤ 256 * (ψ / Real.pi) := by positivity
  have v1 : 256 * (ψ / Real.pi) ≤ 256 / 6 := by
    have : ψ / Real.pi ≤ 1 / 6 := by rw [div_le_iff₀ pp]; linarith
    linarith
  set k := ⌊256 * (ψ / Real.pi) + 1 / 2⌋₊
  have ka : (k : ℝ) ≤ 256 * (ψ / Real.pi) + 1 / 2 := Nat.floor_le (by linarith)
  have kb : 256 * (ψ / Real.pi) + 1 / 2 < k + 1 := Nat.lt_floor_add_one _
  have kc : k < 44 := by
    have : (k : ℝ) < 44 := by linarith
    exact_mod_cast this
  obtain ⟨s0, s1, r0, r1, bp0, bp1, e0, e1, f0, f1, g0, g1, hb⟩ := hr k kc i2 c2 i1 c1
  have S0 : PSpec bp0 (fun x ψ => TP ((P0 : ℝ) / 2 ^ 30) (Bes.wavesR l0) x ψ) :=
    fun _ _ _ _ _ _ _ h5 ht h1 h2 h3 => Pp.tpTM_mem hp0 e0 f0 g0 h5 ht h1 h2 h3
  have S1 : PSpec bp1 (fun x ψ => TP ((P1 : ℝ) / 2 ^ 30) (Bes.wavesR l1) x ψ) :=
    fun _ _ _ _ _ _ _ h5 ht h1 h2 h3 => Pp.tpTM_mem hp1 e1 f1 g1 h5 ht h1 h2 h3
  have hin : InBv (rootB z0 z1 k i2 i1) x ψ z := by
    refine ⟨![2 ^ 32 * x.1, 2 ^ 32 * x.2, 2 ^ 32 * (ψ / Real.pi), 2 ^ 32 * z], ?_, ?_, ?_, ?_, ?_, trivial⟩
    · simp only [rootB, Matrix.cons_val_zero]; push_cast
      rw [abs_le]; constructor <;> nlinarith
    · simp only [rootB, Matrix.cons_val_one]; push_cast
      rw [abs_le]; constructor <;> nlinarith
    · simp only [rootB, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; push_cast
      rw [abs_le]; constructor <;> nlinarith
    · simp only [rootB, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]; push_cast
      rw [div_le_iff₀ (by norm_num)] at hz0; rw [le_div_iff₀ (by norm_num)] at hz1
      rw [abs_le]; constructor <;> nlinarith
    · simp only [rootB, ptOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.cons_val_three, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · ext <;> dsimp only <;> field_simp
      · field_simp
      · field_simp
  exact hS S0 S1 hz0p hz hb hin hz0 hz1 hψ0 hψ1 hx hw hy

variable {P0 P1 : ℤ} {l0 l1 : List WD} {l : List (ℕ × ℕ × ℕ)}
/-- **a z cell of J**, any sound checker -/
theorem nodeCJ {nd0 nd1 : Pp.ND} {z0 z1 : ℕ} (hS : ChkSound ck) (e0 : nd0 = mkND P0 l0) (e1 : nd1 = mkND P1 l1) (s0 : symOK l0 = true) (s1 : symOK l1 = true) (p0 : (Pp.prep 7 P0 l0).isSome = true) (p1 : (Pp.prep 7 P1 l1).isSome = true)
    (hz : Nat.ble z1 z0 = false) (h : TaskC ck nd0 nd1 (Int.ofNat z0) (Int.ofNat z1) false tol n d l) (hc : covL l = true) : CJ (P0, l0) (P1, l1) z0 z1 := by
  subst e0 e1
  have hz' : z0 < z1 := not_le.1 fun hh => by rw [Nat.ble_eq_true_of_le hh] at hz; cases hz
  have H : ∀ z ∈ Set.Icc (((Int.ofNat z0 : ℤ) : ℝ) / 2 ^ 28) (((Int.ofNat z1 : ℤ) : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), 0 ≤ x.1 → x.1 ≤ 2 → 0 ≤ x.2 → x.2 ≤ 1 → 0 ≤ ψ → ψ ≤ Real.pi / 6 →
      ¬ isLat x → ¬ isLat (circ z ψ) → ¬ isLat (x - circ z ψ) →
      FarR.Hs x (circ z ψ) ≤ lin (((Int.ofNat z0 : ℤ) : ℝ) / 2 ^ 28) (((Int.ofNat z1 : ℤ) : ℝ) / 2 ^ 28) (TP (P0 / 2 ^ 30) (wavesR l0) x ψ) (TP (P1 / 2 ^ 30) (wavesR l1) x ψ) z :=
    fun _ hz'' _ _ a1 a2 a3 a4 a5 a6 n1 n2 n3 => by
      have h := cell_soundC hS (prep_of p0) (prep_of p1) (Int.natCast_nonneg _) (Int.ofNat_lt.2 hz') (roots_ofC h hc) hz''.1 hz''.2 a1 a2 a3 a4 a5 a6 n1 n2 (fun _ => n3)
      simpa [Gs] using h
  have := Sy.reduceJ s0 s1 H
  simpa only [CJ, Int.ofNat_eq_natCast, Int.cast_natCast] using this
/-- **a z cell of E**, any sound checker -/
theorem nodeCE {nd0 nd1 : Pp.ND} {z0 z1 : ℕ} (hS : ChkSound ck) (e0 : nd0 = mkND P0 l0) (e1 : nd1 = mkND P1 l1) (s0 : symOK l0 = true) (s1 : symOK l1 = true) (p0 : (Pp.prep 7 P0 l0).isSome = true) (p1 : (Pp.prep 7 P1 l1).isSome = true)
    (hz : Nat.ble z1 z0 = false) (h : TaskC ck nd0 nd1 (Int.ofNat z0) (Int.ofNat z1) true tol n d l) (hc : covL l = true) : CE (P0, l0) (P1, l1) z0 z1 := by
  subst e0 e1
  have hz' : z0 < z1 := not_le.1 fun hh => by rw [Nat.ble_eq_true_of_le hh] at hz; cases hz
  have H : ∀ z ∈ Set.Icc (((Int.ofNat z0 : ℤ) : ℝ) / 2 ^ 28) (((Int.ofNat z1 : ℤ) : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), 0 ≤ x.1 → x.1 ≤ 2 → 0 ≤ x.2 → x.2 ≤ 1 → 0 ≤ ψ → ψ ≤ Real.pi / 6 →
      ¬ isLat x → ¬ isLat (circ z ψ) →
      Fp x (circ z ψ) ≤ lin (((Int.ofNat z0 : ℤ) : ℝ) / 2 ^ 28) (((Int.ofNat z1 : ℤ) : ℝ) / 2 ^ 28) (TP (P0 / 2 ^ 30) (wavesR l0) x ψ) (TP (P1 / 2 ^ 30) (wavesR l1) x ψ) z :=
    fun _ hz'' _ _ a1 a2 a3 a4 a5 a6 n1 n2 => by
      have h := cell_soundC hS (prep_of p0) (prep_of p1) (Int.natCast_nonneg _) (Int.ofNat_lt.2 hz') (roots_ofC h hc) hz''.1 hz''.2 a1 a2 a3 a4 a5 a6 n1 n2 (fun h => absurd h (by decide))
      simpa [Gs] using h
  have := Sy.reduceE s0 s1 H
  simpa only [CE, Int.ofNat_eq_natCast, Int.cast_natCast] using this
/-- the second program is a case of this: the statement is that of `chkV_sound` -/
example (sp : Heur) : ChkSound (fun Pf H h0 bp0 bp1 z0 z1 single tol n d b => chkV Pf H h0 bp0 bp1 z0 z1 single tol (fun b => (sp bp0 bp1 z0 z1 single tol b).1) (fun b => (sp bp0 bp1 z0 z1 single tol b).2) n d b) :=
  by intro _ _ _ _ h0 h1 _ _ h2 h3 _ _ _ _ _ hb _ _ _ hin a b c d e f g; exact chkV_sound OneB.Sm.cosOK h0 h1 h2 h3 hb hin a b c d e f g
end SigmaFifteen.Bes.Q
#print axioms SigmaFifteen.Bes.Q.nodeCJ
#print axioms SigmaFifteen.Bes.Q.nodeCE
