import Solutions.Sigma15R.PrV
import Solutions.Sigma15R.PrZp
import Solutions.Sigma15R.PpF
import Solutions.Sigma15R.PrW
/-! # Pairs: soundness of the run of one z cell (`PrZp.lean`)

The base cells `rootB z0 z1 k i2 i1` (`k < 44`, `i2, i1 < 256`) cover `[0,2] × [0,1] × [0, π/6] × [z0, z1] / 2^28`;
on each, `chkV_sound` with the polynomial forms of `Pp.tpTM_mem` gives the inequality. -/
set_option autoImplicit false
set_option linter.auxLemma false
noncomputable section
namespace SigmaFifteen.FarR.Pair.Z
open MeasureTheory TM SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen
open SigmaFifteen.FarR.OneB (I64)

/-- the base cells of a block of slices (the matches are reduced by their equations, never by `whnf`: the kernel would evaluate `Pp.slice`) -/
theorem blockOK_root {nd0 nd1 : Pp.ND} {z0 z1 : ℤ} {single : Bool} {tol : Float} {n d k0 k1 k i2 i1 : ℕ}
    (hb : blockOK Pgen rules_gen p0_gen nd0 nd1 z0 z1 single tol n d k0 k1 = true) (hk0 : k0 ≤ k) (hk1 : k < k1) (h2 : i2 < 256) (h1 : i1 < 256) :
    rootOK Pgen rules_gen p0_gen nd0 nd1 z0 z1 single tol n d k i2 i1 = true := by
  rw [blockOK] at hb
  have h := List.all_eq_true.1 hb (k - k0) (List.mem_range.2 (by omega))
  rw [show k0 + (k - k0) = k by omega] at h
  extract_lets k' at h
  have hk : k' = k := rfl
  clear_value k'
  subst hk
  rw [rootOK]
  rcases e0 : Pp.slice nd0 (256 * k') with _ | s0 <;> rcases e1 : Pp.slice nd1 (256 * k') with _ | s1 <;> rw [e0, e1] at h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  simp (config := {iota := false, zeta := false}) only [rootOK.match_5.eq_1] at h ⊢
  have h := List.all_eq_true.1 h i2 (List.mem_range.2 h2)
  extract_lets i2' at h
  have hk : i2' = (i2 : ℤ) := rfl
  clear_value i2'
  subst hk
  rcases f0 : Pp.row s0 (i2 : ℤ) with _ | r0 <;> rcases f1 : Pp.row s1 (i2 : ℤ) with _ | r1 <;> rw [f0, f1] at h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  simp (config := {iota := false, zeta := false}) only [rootOK.match_3.eq_1] at h ⊢
  have h := List.all_eq_true.1 h i1 (List.mem_range.2 h1)
  extract_lets i1' at h
  have hk : i1' = (i1 : ℤ) := rfl
  clear_value i1'
  subst hk
  rcases g0 : Pp.base r0 (i1 : ℤ) with _ | bp0 <;> rcases g1 : Pp.base r1 (i1 : ℤ) with _ | bp1 <;> rw [g0, g1] at h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  simp (config := {iota := false, zeta := false}) only [rootOK.match_1.eq_1] at h ⊢
  exact h

/-- all base cells from one block `0 ≤ k < 44` -/
theorem roots_of_block {nd0 nd1 : Pp.ND} {z0 z1 : ℤ} {single : Bool} {tol : Float} {n d : ℕ}
    (hb : blockOK Pgen rules_gen p0_gen nd0 nd1 z0 z1 single tol n d 0 44 = true) :
    ∀ k < 44, ∀ i2 : ℕ, i2 < 256 → ∀ i1 : ℕ, i1 < 256 → rootOK Pgen rules_gen p0_gen nd0 nd1 z0 z1 single tol n d k (i2 : ℤ) (i1 : ℤ) = true :=
  fun _ hk _ h2 _ h1 => blockOK_root hb (Nat.zero_le _) hk h2 h1

theorem rootOK_spec {nd0 nd1 : Pp.ND} {z0 z1 : ℤ} {single : Bool} {tol : Float} {n d k : ℕ} {i2 i1 : ℤ}
    (h : rootOK Pgen rules_gen p0_gen nd0 nd1 z0 z1 single tol n d k i2 i1 = true) :
    ∃ s0 s1 r0 r1 bp0 bp1, Pp.slice nd0 (256 * k) = some s0 ∧ Pp.slice nd1 (256 * k) = some s1 ∧ Pp.row s0 i2 = some r0 ∧ Pp.row s1 i2 = some r1 ∧
      Pp.base r0 i1 = some bp0 ∧ Pp.base r1 i1 = some bp1 ∧
      chkV Pgen rules_gen p0_gen bp0 bp1 z0 z1 single tol (fun b => (spZ bp0 bp1 z0 z1 single tol b).1) (fun b => (spZ bp0 bp1 z0 z1 single tol b).2) n d
        (rootB z0 z1 k i2 i1) = true := by
  rw [rootOK] at h
  rcases e0 : Pp.slice nd0 (256 * k) with _ | s0 <;> rcases e1 : Pp.slice nd1 (256 * k) with _ | s1 <;> rw [e0, e1] at h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  simp (config := {iota := false, zeta := false}) only [rootOK.match_5.eq_1] at h
  rcases f0 : Pp.row s0 i2 with _ | r0 <;> rcases f1 : Pp.row s1 i2 with _ | r1 <;> rw [f0, f1] at h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  simp (config := {iota := false, zeta := false}) only [rootOK.match_3.eq_1] at h
  rcases g0 : Pp.base r0 i1 with _ | bp0 <;> rcases g1 : Pp.base r1 i1 with _ | bp1 <;> rw [g0, g1] at h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  simp (config := {iota := false, zeta := false}) only [rootOK.match_1.eq_1] at h
  exact ⟨s0, s1, r0, r1, bp0, bp1, rfl, rfl, f0, f1, g0, g1, h⟩

/-- a cell index for `a ∈ [0, N]` -/
theorem idx {a : ℝ} {N : ℕ} (h0 : 0 ≤ a) (h1 : a ≤ N) (hN : 0 < N) :
    min (N - 1) ⌊a⌋₊ < N ∧ ((min (N - 1) ⌊a⌋₊ : ℕ) : ℝ) ≤ a ∧ a ≤ ((min (N - 1) ⌊a⌋₊ : ℕ) : ℝ) + 1 := by
  refine ⟨by omega, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast min_le_right _ _) (Nat.floor_le h0)
  · rcases le_total ⌊a⌋₊ (N - 1) with h | h
    · rw [min_eq_right h]; exact (Nat.lt_floor_add_one a).le
    · rw [min_eq_left h]
      have : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [this]; linarith

/-- **soundness of one z cell** (over the fundamental domain) -/
theorem zcell_sound (hC : OneB.Sm.CosOK) {P0 P1 : ℤ} {l0 l1 : List Bes.WD} {nd0 nd1 : Pp.ND} (hp0 : Pp.prep 7 P0 l0 = some nd0) (hp1 : Pp.prep 7 P1 l1 = some nd1)
    {z0 z1 : ℤ} (hz0p : 0 ≤ z0) (hz : z0 < z1) {single : Bool} {tol : Float} {n d : ℕ}
    (hr : ∀ k < 44, ∀ i2 : ℕ, i2 < 256 → ∀ i1 : ℕ, i1 < 256 → rootOK Pgen rules_gen p0_gen nd0 nd1 z0 z1 single tol n d k (i2 : ℤ) (i1 : ℤ) = true)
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
  obtain ⟨s0, s1, r0, r1, bp0, bp1, e0, e1, f0, f1, g0, g1, hb⟩ := rootOK_spec (hr k kc i2 c2 i1 c1)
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
  exact chkV_sound hC S0 S1 hz0p hz hb hin hz0 hz1 hψ0 hψ1 hx hw hy

/-- **one z cell of J** (the hypothesis `H` of `Sy.reduceJ`) -/
theorem zcellJ (hC : OneB.Sm.CosOK) {P0 P1 : ℤ} {l0 l1 : List Bes.WD} {nd0 nd1 : Pp.ND} (hp0 : Pp.prep 7 P0 l0 = some nd0) (hp1 : Pp.prep 7 P1 l1 = some nd1)
    {z0 z1 : ℤ} (hz0p : 0 ≤ z0) (hz : z0 < z1) {tol : Float} {n d : ℕ}
    (hr : ∀ k < 44, ∀ i2 : ℕ, i2 < 256 → ∀ i1 : ℕ, i1 < 256 → rootOK Pgen rules_gen p0_gen nd0 nd1 z0 z1 false tol n d k (i2 : ℤ) (i1 : ℤ) = true) :
    ∀ z ∈ Set.Icc ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), 0 ≤ x.1 → x.1 ≤ 2 → 0 ≤ x.2 → x.2 ≤ 1 → 0 ≤ ψ → ψ ≤ Real.pi / 6 →
      ¬ isLat x → ¬ isLat (circ z ψ) → ¬ isLat (x - circ z ψ) →
      FarR.Hs x (circ z ψ) ≤ Bes.lin ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28) (TP ((P0 : ℝ) / 2 ^ 30) (Bes.wavesR l0) x ψ) (TP ((P1 : ℝ) / 2 ^ 30) (Bes.wavesR l1) x ψ) z :=
  fun _ hz' _ _ a1 a2 a3 a4 a5 a6 n1 n2 n3 => by
    have h := zcell_sound hC hp0 hp1 hz0p hz hr hz'.1 hz'.2 a1 a2 a3 a4 a5 a6 n1 n2 (fun _ => n3)
    simpa [Gs] using h

/-- **one z cell of E** (the hypothesis `H` of `Sy.reduceE`) -/
theorem zcellE (hC : OneB.Sm.CosOK) {P0 P1 : ℤ} {l0 l1 : List Bes.WD} {nd0 nd1 : Pp.ND} (hp0 : Pp.prep 7 P0 l0 = some nd0) (hp1 : Pp.prep 7 P1 l1 = some nd1)
    {z0 z1 : ℤ} (hz0p : 0 ≤ z0) (hz : z0 < z1) {tol : Float} {n d : ℕ}
    (hr : ∀ k < 44, ∀ i2 : ℕ, i2 < 256 → ∀ i1 : ℕ, i1 < 256 → rootOK Pgen rules_gen p0_gen nd0 nd1 z0 z1 true tol n d k (i2 : ℤ) (i1 : ℤ) = true) :
    ∀ z ∈ Set.Icc ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), 0 ≤ x.1 → x.1 ≤ 2 → 0 ≤ x.2 → x.2 ≤ 1 → 0 ≤ ψ → ψ ≤ Real.pi / 6 →
      ¬ isLat x → ¬ isLat (circ z ψ) →
      Fp x (circ z ψ) ≤ Bes.lin ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28) (TP ((P0 : ℝ) / 2 ^ 30) (Bes.wavesR l0) x ψ) (TP ((P1 : ℝ) / 2 ^ 30) (Bes.wavesR l1) x ψ) z :=
  fun _ hz' _ _ a1 a2 a3 a4 a5 a6 n1 n2 => by
    have h := zcell_sound hC hp0 hp1 hz0p hz hr hz'.1 hz'.2 a1 a2 a3 a4 a5 a6 n1 n2 (fun h => absurd h (by decide))
    simpa [Gs] using h

/-- **one z cell of J, everywhere** (the `H` of `Bes.hypJ_of` for one cell) -/
theorem zcell_allJ (hC : OneB.Sm.CosOK) {P0 P1 : ℤ} {l0 l1 : List Bes.WD} {nd0 nd1 : Pp.ND} (hs0 : Bes.symOK l0 = true) (hs1 : Bes.symOK l1 = true)
    (hp0 : Pp.prep 7 P0 l0 = some nd0) (hp1 : Pp.prep 7 P1 l1 = some nd1)
    {z0 z1 : ℤ} (hz0p : 0 ≤ z0) (hz : z0 < z1) {tol : Float} {n d : ℕ}
    (hr : ∀ k < 44, ∀ i2 : ℕ, i2 < 256 → ∀ i1 : ℕ, i1 < 256 → rootOK Pgen rules_gen p0_gen nd0 nd1 z0 z1 false tol n d k (i2 : ℤ) (i1 : ℤ) = true) :
    ∀ z ∈ Set.Icc ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), ¬ isLat x → ¬ isLat (circ z ψ) → ¬ isLat (x - circ z ψ) →
      FarR.Hs x (circ z ψ) ≤ Bes.lin ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28) (TP ((P0 : ℝ) / 2 ^ 30) (Bes.wavesR l0) x ψ) (TP ((P1 : ℝ) / 2 ^ 30) (Bes.wavesR l1) x ψ) z :=
  Sy.reduceJ hs0 hs1 (zcellJ hC hp0 hp1 hz0p hz hr)

/-- **one z cell of E, everywhere** (the `H` of `Bes.hypE_of` for one cell) -/
theorem zcell_allE (hC : OneB.Sm.CosOK) {P0 P1 : ℤ} {l0 l1 : List Bes.WD} {nd0 nd1 : Pp.ND} (hs0 : Bes.symOK l0 = true) (hs1 : Bes.symOK l1 = true)
    (hp0 : Pp.prep 7 P0 l0 = some nd0) (hp1 : Pp.prep 7 P1 l1 = some nd1)
    {z0 z1 : ℤ} (hz0p : 0 ≤ z0) (hz : z0 < z1) {tol : Float} {n d : ℕ}
    (hr : ∀ k < 44, ∀ i2 : ℕ, i2 < 256 → ∀ i1 : ℕ, i1 < 256 → rootOK Pgen rules_gen p0_gen nd0 nd1 z0 z1 true tol n d k (i2 : ℤ) (i1 : ℤ) = true) :
    ∀ z ∈ Set.Icc ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), ¬ isLat x → ¬ isLat (circ z ψ) →
      Fp x (circ z ψ) ≤ Bes.lin ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28) (TP ((P0 : ℝ) / 2 ^ 30) (Bes.wavesR l0) x ψ) (TP ((P1 : ℝ) / 2 ^ 30) (Bes.wavesR l1) x ψ) z :=
  Sy.reduceE hs0 hs1 (zcellE hC hp0 hp1 hz0p hz hr)

end SigmaFifteen.FarR.Pair.Z

#print axioms SigmaFifteen.FarR.Pair.Z.blockOK_root
#print axioms SigmaFifteen.FarR.Pair.Z.zcell_sound
#print axioms SigmaFifteen.FarR.Pair.Z.zcell_allJ
#print axioms SigmaFifteen.FarR.Pair.Z.zcell_allE
