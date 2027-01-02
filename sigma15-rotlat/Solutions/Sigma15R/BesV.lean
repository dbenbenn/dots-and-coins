import Solutions.Sigma15R.BesS
import Solutions.Sigma15R.BesT
/-! # Pairs: a z cell whose parts come from different programs

`ckAny` accepts a root if some sound checker accepts it (with some depth). It is sound by definition, so `cell_soundC` holds for it, and a part of any program gives roots accepted by it. -/
set_option autoImplicit false
set_option linter.auxLemma false
noncomputable section
namespace SigmaFifteen.Bes.Q
open MeasureTheory SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen SigmaFifteen.FarR SigmaFifteen.FarR.Pair SigmaFifteen.FarR.Pair.Z
open SigmaFifteen.FarR.OneB (I64)

open Classical in
/-- some sound checker accepts -/
def ckAny : Chk := fun Pf H h0 bp0 bp1 z0 z1 single tol _ _ b => decide (∃ (ck : Chk) (n d : ℕ), ChkSound ck ∧ ck Pf H h0 bp0 bp1 z0 z1 single tol n d b = true)
theorem ckAny_sound : ChkSound ckAny := by
  intro _ _ _ _ h0 h1 _ _ h2 h3 _ _ _ _ _ hb _ _ _ hin a b c d e f g
  simp only [ckAny, decide_eq_true_eq] at hb
  obtain ⟨_, _, _, hS, h⟩ := hb
  exact hS h0 h1 h2 h3 h hin a b c d e f g
/-- a heuristic of the second program as a checker -/
def ckH (sp : Heur) : Chk := fun Pf H h0 bp0 bp1 z0 z1 single tol n d b => chkV Pf H h0 bp0 bp1 z0 z1 single tol (fun b => (sp bp0 bp1 z0 z1 single tol b).1) (fun b => (sp bp0 bp1 z0 z1 single tol b).2) n d b
theorem ckH_sound (sp : Heur) : ChkSound (ckH sp) := by
  intro _ _ _ _ h0 h1 _ _ h2 h3 _ _ _ _ _ hb _ _ _ hin a b c d e f g; exact chkV_sound OneB.Sm.cosOK h0 h1 h2 h3 hb hin a b c d e f g

variable {nd0 nd1 : Pp.ND} {z0 z1 : ℤ} {single : Bool} {tol : Float} {n d : ℕ} {l l' : List (ℕ × ℕ × ℕ)}
/-- every root of the tasks is accepted by some sound checker -/
def TaskA (nd0 nd1 : Pp.ND) (z0 z1 : ℤ) (single : Bool) (tol : Float) (l : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ t ∈ l, ∀ i2 : ℕ, t.2.1 ≤ i2 → i2 < t.2.1 + t.2.2 → ∀ i1 : ℕ, i1 < 256 → RootC ckAny nd0 nd1 z0 z1 single tol 0 0 t.1 i2 i1
theorem TaskA.app (h : TaskA nd0 nd1 z0 z1 single tol l) (h' : TaskA nd0 nd1 z0 z1 single tol l') : TaskA nd0 nd1 z0 z1 single tol (l ++ l') :=
  fun t ht => (List.mem_append.1 ht).elim (h t) (h' t)
theorem RootC.any {ck : Chk} (hS : ChkSound ck) {k i2 i1 : ℕ} (h : RootC ck nd0 nd1 z0 z1 single tol n d k i2 i1) : RootC ckAny nd0 nd1 z0 z1 single tol 0 0 k i2 i1 := by
  obtain ⟨s0, s1, r0, r1, bp0, bp1, a, b, c, e, f, g, hb⟩ := h
  refine ⟨s0, s1, r0, r1, bp0, bp1, a, b, c, e, f, g, ?_⟩
  simp only [ckAny, decide_eq_true_eq]
  exact ⟨ck, n, d, hS, hb⟩
/-- a part of a program with its own checker (programs 3 and 4) -/
theorem TaskC.any {ck : Chk} (hS : ChkSound ck) (h : TaskC ck nd0 nd1 z0 z1 single tol n d l) : TaskA nd0 nd1 z0 z1 single tol l :=
  fun t ht _ h1 h2 _ hi => (rowsBadC_sound (h t ht) h1 h2 hi).any hS
/-- a part of program 2 -/
theorem TaskS.any {sp : Heur} (h : TaskS sp nd0 nd1 z0 z1 single tol n d l) : TaskA nd0 nd1 z0 z1 single tol l :=
  fun t ht _ h1 h2 _ hi => RootC.any (ck := ckH sp) (ckH_sound sp) (n := n) (d := d) (rowsBadH_sound (h t ht) h1 h2 hi)
theorem roots_ofA (h : TaskA nd0 nd1 z0 z1 single tol l) (hc : covL l = true) :
    ∀ k < 44, ∀ i2 : ℕ, i2 < 256 → ∀ i1 : ℕ, i1 < 256 → RootC ckAny nd0 nd1 z0 z1 single tol 0 0 k i2 i1 := fun k hk i2 h2 i1 h1 => by
  obtain ⟨t, ht, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hc k (List.mem_range.2 hk)) i2 (List.mem_range.2 h2))
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e
  have := h t ht i2 e.1.2 e.2 i1 h1
  rwa [e.1.1] at this

variable {P0 P1 : ℤ} {l0 l1 : List WD}
/-- **a z cell of J**, parts of any programs -/
theorem nodeAJ {nd0 nd1 : Pp.ND} {z0 z1 : ℕ} (e0 : nd0 = mkND P0 l0) (e1 : nd1 = mkND P1 l1) (s0 : symOK l0 = true) (s1 : symOK l1 = true) (p0 : (Pp.prep 7 P0 l0).isSome = true) (p1 : (Pp.prep 7 P1 l1).isSome = true)
    (hz : Nat.ble z1 z0 = false) (h : TaskA nd0 nd1 (Int.ofNat z0) (Int.ofNat z1) false tol l) (hc : covL l = true) : CJ (P0, l0) (P1, l1) z0 z1 := by
  subst e0 e1
  have hz' : z0 < z1 := not_le.1 fun hh => by rw [Nat.ble_eq_true_of_le hh] at hz; cases hz
  have H : ∀ z ∈ Set.Icc (((Int.ofNat z0 : ℤ) : ℝ) / 2 ^ 28) (((Int.ofNat z1 : ℤ) : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), 0 ≤ x.1 → x.1 ≤ 2 → 0 ≤ x.2 → x.2 ≤ 1 → 0 ≤ ψ → ψ ≤ Real.pi / 6 →
      ¬ isLat x → ¬ isLat (circ z ψ) → ¬ isLat (x - circ z ψ) →
      FarR.Hs x (circ z ψ) ≤ lin (((Int.ofNat z0 : ℤ) : ℝ) / 2 ^ 28) (((Int.ofNat z1 : ℤ) : ℝ) / 2 ^ 28) (TP (P0 / 2 ^ 30) (wavesR l0) x ψ) (TP (P1 / 2 ^ 30) (wavesR l1) x ψ) z :=
    fun _ hz'' _ _ a1 a2 a3 a4 a5 a6 n1 n2 n3 => by
      have h := cell_soundC ckAny_sound (prep_of p0) (prep_of p1) (Int.natCast_nonneg _) (Int.ofNat_lt.2 hz') (roots_ofA h hc) hz''.1 hz''.2 a1 a2 a3 a4 a5 a6 n1 n2 (fun _ => n3)
      simpa [Gs] using h
  have := Sy.reduceJ s0 s1 H
  simpa only [CJ, Int.ofNat_eq_natCast, Int.cast_natCast] using this
/-- **a z cell of E**, parts of any programs -/
theorem nodeAE {nd0 nd1 : Pp.ND} {z0 z1 : ℕ} (e0 : nd0 = mkND P0 l0) (e1 : nd1 = mkND P1 l1) (s0 : symOK l0 = true) (s1 : symOK l1 = true) (p0 : (Pp.prep 7 P0 l0).isSome = true) (p1 : (Pp.prep 7 P1 l1).isSome = true)
    (hz : Nat.ble z1 z0 = false) (h : TaskA nd0 nd1 (Int.ofNat z0) (Int.ofNat z1) true tol l) (hc : covL l = true) : CE (P0, l0) (P1, l1) z0 z1 := by
  subst e0 e1
  have hz' : z0 < z1 := not_le.1 fun hh => by rw [Nat.ble_eq_true_of_le hh] at hz; cases hz
  have H : ∀ z ∈ Set.Icc (((Int.ofNat z0 : ℤ) : ℝ) / 2 ^ 28) (((Int.ofNat z1 : ℤ) : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), 0 ≤ x.1 → x.1 ≤ 2 → 0 ≤ x.2 → x.2 ≤ 1 → 0 ≤ ψ → ψ ≤ Real.pi / 6 →
      ¬ isLat x → ¬ isLat (circ z ψ) →
      Fp x (circ z ψ) ≤ lin (((Int.ofNat z0 : ℤ) : ℝ) / 2 ^ 28) (((Int.ofNat z1 : ℤ) : ℝ) / 2 ^ 28) (TP (P0 / 2 ^ 30) (wavesR l0) x ψ) (TP (P1 / 2 ^ 30) (wavesR l1) x ψ) z :=
    fun _ hz'' _ _ a1 a2 a3 a4 a5 a6 n1 n2 => by
      have h := cell_soundC ckAny_sound (prep_of p0) (prep_of p1) (Int.natCast_nonneg _) (Int.ofNat_lt.2 hz') (roots_ofA h hc) hz''.1 hz''.2 a1 a2 a3 a4 a5 a6 n1 n2 (fun h => absurd h (by decide))
      simpa [Gs] using h
  have := Sy.reduceE s0 s1 H
  simpa only [CE, Int.ofNat_eq_natCast, Int.cast_natCast] using this
end SigmaFifteen.Bes.Q
#print axioms SigmaFifteen.Bes.Q.nodeAJ
#print axioms SigmaFifteen.Bes.Q.nodeAE
