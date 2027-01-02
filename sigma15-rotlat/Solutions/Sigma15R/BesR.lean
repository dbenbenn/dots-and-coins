import Solutions.Sigma15R.BesQ
import Solutions.Sigma15R.PrZ
import Solutions.Sigma15R.OneSumR0
import Solutions.Sigma15R.BesO
/-! # Pairs: the inequality of a z cell from its parts, in the form of `hypJ_of`, `hypE_of` -/
set_option autoImplicit false
namespace SigmaFifteen.Bes.Q
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen.FarR SigmaFifteen.FarR.Pair SigmaFifteen.FarR.Pair.Z

variable {P0 P1 : ℤ} {l0 l1 : List WD} {z0 z1 : ℕ} {tol : Float} {n d : ℕ} {l : List (ℕ × ℕ × ℕ)}
/-- **a z cell of J** -/
theorem cellJ (s0 : symOK l0 = true) (s1 : symOK l1 = true) (p0 : (Pp.prep 7 P0 l0).isSome = true) (p1 : (Pp.prep 7 P1 l1).isSome = true) (hz : z0 < z1)
    (h : TaskOK (mkND P0 l0) (mkND P1 l1) (Int.ofNat z0) (Int.ofNat z1) false tol n d l) (hc : covL l = true) :
    ∀ z ∈ Set.Icc ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), ¬ isLat x → ¬ isLat (circ z ψ) → ¬ isLat (x - circ z ψ) →
      FarR.Hs x (circ z ψ) ≤ lin ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28) (TP (P0 / 2 ^ 30) (wavesR l0) x ψ) (TP (P1 / 2 ^ 30) (wavesR l1) x ψ) z := by
  have := zcell_allJ OneB.Sm.cosOK s0 s1 (prep_of p0) (prep_of p1) (z0 := Int.ofNat z0) (z1 := Int.ofNat z1) (Int.natCast_nonneg _) (Int.ofNat_lt.2 hz) (roots_of h hc)
  simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using this
/-- **a z cell of E** -/
theorem cellE (s0 : symOK l0 = true) (s1 : symOK l1 = true) (p0 : (Pp.prep 7 P0 l0).isSome = true) (p1 : (Pp.prep 7 P1 l1).isSome = true) (hz : z0 < z1)
    (h : TaskOK (mkND P0 l0) (mkND P1 l1) (Int.ofNat z0) (Int.ofNat z1) true tol n d l) (hc : covL l = true) :
    ∀ z ∈ Set.Icc ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), ¬ isLat x → ¬ isLat (circ z ψ) →
      Fp x (circ z ψ) ≤ lin ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28) (TP (P0 / 2 ^ 30) (wavesR l0) x ψ) (TP (P1 / 2 ^ 30) (wavesR l1) x ψ) z := by
  have := zcell_allE OneB.Sm.cosOK s0 s1 (prep_of p0) (prep_of p1) (z0 := Int.ofNat z0) (z1 := Int.ofNat z1) (Int.natCast_nonneg _) (Int.ofNat_lt.2 hz) (roots_of h hc)
  simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using this

/-- the inequality of a cell between the nodes with the data `u`, `v` -/
def CJ (u v : ℤ × List WD) (z0 z1 : ℕ) : Prop := ∀ z ∈ Set.Icc ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), ¬ isLat x → ¬ isLat (circ z ψ) → ¬ isLat (x - circ z ψ) →
  FarR.Hs x (circ z ψ) ≤ lin ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28) (TP (u.1 / 2 ^ 30) (wavesR u.2) x ψ) (TP (v.1 / 2 ^ 30) (wavesR v.2) x ψ) z
def CE (u v : ℤ × List WD) (z0 z1 : ℕ) : Prop := ∀ z ∈ Set.Icc ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), ¬ isLat x → ¬ isLat (circ z ψ) →
  Fp x (circ z ψ) ≤ lin ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28) (TP (u.1 / 2 ^ 30) (wavesR u.2) x ψ) (TP (v.1 / 2 ^ 30) (wavesR v.2) x ψ) z
/-- `cellJ` for data given by names: nothing has to be unfolded to apply it -/
theorem nodeJ {nd0 nd1 : Pp.ND} (e0 : nd0 = mkND P0 l0) (e1 : nd1 = mkND P1 l1) (s0 : symOK l0 = true) (s1 : symOK l1 = true) (p0 : (Pp.prep 7 P0 l0).isSome = true) (p1 : (Pp.prep 7 P1 l1).isSome = true)
    (hz : Nat.ble z1 z0 = false) (h : TaskOK nd0 nd1 (Int.ofNat z0) (Int.ofNat z1) false tol n d l) (hc : covL l = true) : CJ (P0, l0) (P1, l1) z0 z1 := by
  subst e0 e1; exact cellJ s0 s1 p0 p1 (not_le.1 fun hh => by rw [Nat.ble_eq_true_of_le hh] at hz; cases hz) h hc
/-- `cellE` for data given by names: nothing has to be unfolded to apply it -/
theorem nodeE {nd0 nd1 : Pp.ND} (e0 : nd0 = mkND P0 l0) (e1 : nd1 = mkND P1 l1) (s0 : symOK l0 = true) (s1 : symOK l1 = true) (p0 : (Pp.prep 7 P0 l0).isSome = true) (p1 : (Pp.prep 7 P1 l1).isSome = true)
    (hz : Nat.ble z1 z0 = false) (h : TaskOK nd0 nd1 (Int.ofNat z0) (Int.ofNat z1) true tol n d l) (hc : covL l = true) : CE (P0, l0) (P1, l1) z0 z1 := by
  subst e0 e1; exact cellE s0 s1 p0 p1 (not_le.1 fun hh => by rw [Nat.ble_eq_true_of_le hh] at hz; cases hz) h hc
/-- all cells of a group, first node `i` -/
def AllJ : List (ℤ × List WD) → List (ℕ × ℕ × ℕ × ℤ) → ℕ → Prop
  | u :: v :: w, C :: cl, i => (C.1 = i ∧ CJ u v C.2.1 C.2.2.1) ∧ AllJ (v :: w) cl (i + 1)
  | _, [], _ => True
  | _, _, _ => False
def AllE : List (ℤ × List WD) → List (ℕ × ℕ × ℕ × ℤ) → ℕ → Prop
  | u :: v :: w, C :: cl, i => (C.1 = i ∧ CE u v C.2.1 C.2.2.1) ∧ AllE (v :: w) cl (i + 1)
  | _, [], _ => True
  | _, _, _ => False
theorem allJ_at : ∀ (w : List (ℤ × List WD)) (cl : List (ℕ × ℕ × ℕ × ℤ)) (i : ℕ) (p : List (ℤ × List WD)), p.length = i → AllJ w cl i → ∀ C ∈ cl, CJ (p ++ w).toArray[C.1]! (p ++ w).toArray[C.1 + 1]! C.2.1 C.2.2.1
  | _, [], _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | [], _ :: _, _, _, _, h => absurd h (by simp [AllJ])
  | [_], _ :: _, _, _, _, h => absurd h (by simp [AllJ])
  | u :: v :: w, C :: cl, i, p, hp, h => fun D hD => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases List.mem_cons.1 hD with rfl | hD
    · rw [h1]
      have a : (p ++ u :: v :: w).toArray[i]! = u := by simp [← hp]
      have b : (p ++ u :: v :: w).toArray[i + 1]! = v := by simp [← hp]
      rw [a, b]; exact h2
    · have := allJ_at (v :: w) cl (i + 1) (p ++ [u]) (by simp [hp]) h3 D hD
      rwa [List.append_assoc, List.singleton_append] at this
theorem allE_at : ∀ (w : List (ℤ × List WD)) (cl : List (ℕ × ℕ × ℕ × ℤ)) (i : ℕ) (p : List (ℤ × List WD)), p.length = i → AllE w cl i → ∀ C ∈ cl, CE (p ++ w).toArray[C.1]! (p ++ w).toArray[C.1 + 1]! C.2.1 C.2.2.1
  | _, [], _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | [], _ :: _, _, _, _, h => absurd h (by simp [AllE])
  | [_], _ :: _, _, _, _, h => absurd h (by simp [AllE])
  | u :: v :: w, C :: cl, i, p, hp, h => fun D hD => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases List.mem_cons.1 hD with rfl | hD
    · rw [h1]
      have a : (p ++ u :: v :: w).toArray[i]! = u := by simp [← hp]
      have b : (p ++ u :: v :: w).toArray[i + 1]! = v := by simp [← hp]
      rw [a, b]; exact h2
    · have := allE_at (v :: w) cl (i + 1) (p ++ [u]) (by simp [hp]) h3 D hD
      rwa [List.append_assoc, List.singleton_append] at this

variable {NM : ℕ} {Ns : List ℕ} {p : List ℤ} {A : Array (Array ℤ)} {cl : List (ℕ × ℕ × ℕ × ℤ)} {ts : List ℤ}
/-- **the hypothesis of a group of J** from its cells -/
theorem hypJ {w : List (ℤ × List WD)} (hw : wdsOK NM Ns p A w.toArray = true) (hc : cellsOK A.size ts cl = true) (H : AllJ w cl 0) : HypJ NM Ns p A cl :=
  hypJ_of hw hc (allJ_at w cl 0 [] rfl H)
/-- **the hypothesis of a group of E** from its cells -/
theorem hypE {w : List (ℤ × List WD)} (hw : wdsOK NM Ns p A w.toArray = true) (hc : cellsOK A.size ts cl = true) (H : AllE w cl 0) : HypE NM Ns p A cl :=
  hypE_of hw hc (allE_at w cl 0 [] rfl H)
end SigmaFifteen.Bes.Q
#print axioms SigmaFifteen.Bes.Q.cellJ
#print axioms SigmaFifteen.Bes.Q.hypJ
