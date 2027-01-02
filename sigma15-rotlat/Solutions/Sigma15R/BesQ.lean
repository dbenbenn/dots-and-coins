import Solutions.Sigma15R.BesQp
import Solutions.Sigma15R.PrM
/-! # Pairs: a z cell from its parts -/
set_option autoImplicit false
namespace SigmaFifteen.Bes.Q
open SigmaFifteen.FarR SigmaFifteen.FarR.Pair SigmaFifteen.FarR.Pair.Z

theorem prep_of {P0 : ℤ} {l : List WD} (h : (Pp.prep 7 P0 l).isSome = true) : Pp.prep 7 P0 l = some (mkND P0 l) := by
  unfold mkND
  generalize Pp.prep 7 P0 l = o at h ⊢
  cases o with
  | none => cases h
  | some n => rfl

/-- a count of failures that is 0 has no failures -/
theorem fold_zero {α : Type*} {f : ℕ → α → ℕ} (hf : ∀ c a, c ≤ f c a) : ∀ {l : List α} {c : ℕ}, l.foldl f c = 0 → c = 0 ∧ ∀ a ∈ l, f 0 a = 0
  | [], _, h => ⟨h, fun _ h => absurd h List.not_mem_nil⟩
  | a :: l, c, h => by
    obtain ⟨h1, h2⟩ := fold_zero hf (l := l) (c := f c a) h
    have c0 : c = 0 := Nat.le_zero.1 (h1 ▸ hf c a)
    subst c0
    exact ⟨rfl, fun b hb => (List.mem_cons.1 hb).elim (fun e => e ▸ h1) (h2 b)⟩
theorem fold_le {α : Type*} {f : ℕ → α → ℕ} (hf : ∀ c a, c ≤ f c a) : ∀ (l : List α) (c : ℕ), c ≤ l.foldl f c
  | [], _ => le_refl _
  | a :: l, c => (hf c a).trans (fold_le hf l (f c a))

section
variable {S R B : Type}
theorem colG_le (bs : R → ℤ → Option B) (ck : B → B → ℕ → Bool) (bd : ℕ → Bool) (r0 r1 : R) (c i : ℕ) : c ≤ colG bs ck bd r0 r1 c i := by
  unfold colG; split
  · split <;> omega
  · omega
theorem rowG_le (rw : S → ℤ → Option R) (bs : R → ℤ → Option B) (ck : B → B → ℕ → ℕ → Bool) (bd : ℕ → ℕ → Bool) (s0 s1 : S) (c r : ℕ) : c ≤ rowG rw bs ck bd s0 s1 c r := by
  unfold rowG; split
  · exact fold_le (colG_le _ _ _ _ _) _ _
  · omega
theorem rowsG_sound {sl0 sl1 : Option S} {rw : S → ℤ → Option R} {bs : R → ℤ → Option B} {ck : B → B → ℕ → ℕ → Bool} {bd : ℕ → ℕ → Bool} (hbd : ∀ r i, bd r i = false) {r m : ℕ}
    (h : rowsG sl0 sl1 rw bs ck bd r m = 0) {r' i : ℕ} (h1 : r ≤ r') (h2 : r' < r + m) (hi : i < 256) :
    ∃ s0 s1 r0 r1 b0 b1, sl0 = some s0 ∧ sl1 = some s1 ∧ rw s0 (Int.ofNat r') = some r0 ∧ rw s1 (Int.ofNat r') = some r1 ∧ bs r0 (Int.ofNat i) = some b0 ∧ bs r1 (Int.ofNat i) = some b1 ∧ ck b0 b1 r' i = true := by
  unfold rowsG at h
  split at h
  case h_2 => exact absurd h one_ne_zero
  rename_i s0 s1
  have a := (fold_zero (fun c j => rowG_le rw bs ck bd s0 s1 c (r + j)) h).2 (r' - r) (List.mem_range.2 (by omega))
  rw [show r + (r' - r) = r' by omega] at a
  unfold rowG at a
  split at a
  case h_2 => omega
  rename_i r0 r1 e0 e1
  have b := (fold_zero (colG_le _ _ _ _ _) a).2 i (List.mem_range.2 hi)
  unfold colG at b
  split at b
  case h_2 => omega
  rename_i b0 b1 f0 f1
  rw [hbd, Bool.or_false] at b
  refine ⟨s0, s1, r0, r1, b0, b1, rfl, rfl, e0, e1, f0, f1, ?_⟩
  by_contra hn; rw [if_neg hn] at b; omega
end

variable {nd0 nd1 : Pp.ND} {z0 z1 : ℤ} {single : Bool} {tol : Float} {n d : ℕ}
theorem rowsBad_sound {k r m : ℕ} (h : rowsBad Pgen rules_gen p0_gen nd0 nd1 z0 z1 single tol n d k r m = 0) {i2 i1 : ℕ} (h1 : r ≤ i2) (h2 : i2 < r + m) (hi : i1 < 256) :
    rootOK Pgen rules_gen p0_gen nd0 nd1 z0 z1 single tol n d k (i2 : ℤ) (i1 : ℤ) = true := by
  unfold rowsBad at h
  obtain ⟨s0, s1, r0, r1, b0, b1, e0, e1, f0, f1, g0, g1, H⟩ := rowsG_sound (fun _ _ => rfl) h h1 h2 hi
  rw [Int.ofNat_eq_natCast] at f0 f1 g0 g1
  simp only [Int.ofNat_eq_natCast] at H
  -- the matches are reduced by their equations, never by `whnf` (see `blockOK_root`)
  rw [rootOK, e0, e1]
  simp (config := {iota := false, zeta := false}) only [rootOK.match_5.eq_1]
  rw [f0, f1]
  simp (config := {iota := false, zeta := false}) only [rootOK.match_3.eq_1]
  rw [g0, g1]
  simp (config := {iota := false, zeta := false}) only [rootOK.match_1.eq_1]
  exact H
/-- what a part proves -/
def TaskOK (nd0 nd1 : Pp.ND) (z0 z1 : ℤ) (single : Bool) (tol : Float) (n d : ℕ) (l : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ t ∈ l, rowsBad Pgen rules_gen p0_gen nd0 nd1 z0 z1 single tol n d t.1 t.2.1 t.2.2 = 0
/-- **a part that is accepted has no failed task** -/
theorem tasks_sound {l : List (ℕ × ℕ × ℕ)} (h : tasksBad Pgen rules_gen p0_gen nd0 nd1 z0 z1 single tol n d l = 0) : TaskOK nd0 nd1 z0 z1 single tol n d l := fun t ht => by
  unfold tasksBad at h; rw [List.foldl_map] at h
  have := (fold_zero (fun c a => Nat.le_add_right c _) h).2 t ht
  rwa [Nat.zero_add] at this
theorem TaskOK.app {l l' : List (ℕ × ℕ × ℕ)} (h : TaskOK nd0 nd1 z0 z1 single tol n d l) (h' : TaskOK nd0 nd1 z0 z1 single tol n d l') : TaskOK nd0 nd1 z0 z1 single tol n d (l ++ l') :=
  fun t ht => (List.mem_append.1 ht).elim (h t) (h' t)
/-- the tasks cover all rows of all slices -/
def covL (l : List (ℕ × ℕ × ℕ)) : Bool := (List.range 44).all fun k => (List.range 256).all fun r => l.any fun t => t.1 == k && decide (t.2.1 ≤ r) && decide (r < t.2.1 + t.2.2)
/-- **all base cells of a z cell from its parts** -/
theorem roots_of {l : List (ℕ × ℕ × ℕ)} (h : TaskOK nd0 nd1 z0 z1 single tol n d l) (hc : covL l = true) :
    ∀ k < 44, ∀ i2 : ℕ, i2 < 256 → ∀ i1 : ℕ, i1 < 256 → rootOK Pgen rules_gen p0_gen nd0 nd1 z0 z1 single tol n d k (i2 : ℤ) (i1 : ℤ) = true := fun k hk i2 h2 i1 h1 => by
  obtain ⟨t, ht, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hc k (List.mem_range.2 hk)) i2 (List.mem_range.2 h2))
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e
  have := h t ht; rw [e.1.1] at this
  exact rowsBad_sound this e.1.2 e.2 h1
end SigmaFifteen.Bes.Q
#print axioms SigmaFifteen.Bes.Q.roots_of
#print axioms SigmaFifteen.Bes.Q.tasks_sound
