import Solutions.Sigma15.Sto3
/-!
# `Facts.pair` from checked rectangles

A cell `(c, c')` of the table is covered when every part of it, and the strips below the first node that belong to it, lies in a computed rectangle that passed
`Tab.dom`. `covB` decides this for a list of rectangles.
-/
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Real Tri Tri.K Num
/-- a computed rectangle for the parts `a`, `b` lies below the table -/
def Part (L : ℕ) (bd : ℕ → ℝ) (q : ℕ → Quad) (Q : Tab) (c c' a b : ℕ) (zp zq : Bool) : Prop :=
  ∃ (g : GridD) (ku kd o : ℕ) (J : Rct), g.L = L ∧ g.bd = bd ∧ BlockB g q (10000 * √3) kd ku J.n o J.R J.u J.S J.v J.V00 J.V01 J.V10 J.V11 ∧ Q.dom o ku kd J = true ∧
    J.c = c ∧ J.c' = c' ∧ J.a = a ∧ J.b = b ∧ J.zp = zp ∧ J.zq = zq
/-- the whole cell -/
def Cell (L : ℕ) (bd : ℕ → ℝ) (q : ℕ → Quad) (Q : Tab) (c c' : ℕ) : Prop := ∀ a b, a < Q.sp c c' → b < Q.sp c c' → (c = c' → b ≤ a) → Part L bd q Q c c' a b false false
/-- the strip `q ≤ Y 0` along the cell `c` -/
def Strip (L : ℕ) (bd : ℕ → ℝ) (q : ℕ → Quad) (Q : Tab) (c : ℕ) : Prop := ∀ a, a < Q.sp c 0 → Part L bd q Q c 0 a 0 false true

theorem hasB_ok {g : GridD} {q : ℕ → Quad} {Q : Tab} {ku kd o : ℕ} {l : List Rct}
    (hB : ∀ J ∈ l, BlockB g q (10000 * √3) kd ku J.n o J.R J.u J.S J.v J.V00 J.V01 J.V10 J.V11) (hd : ∀ J ∈ l, Q.dom o ku kd J = true) {c c' a b : ℕ} {zp zq : Bool}
    (h : hasB l c c' a b zp zq = true) : Part g.L g.bd q Q c c' a b zp zq := by
  simp only [hasB, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
  obtain ⟨J, hJ, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨g, ku, kd, o, J, rfl, rfl, hB J hJ, hd J hJ, h1, h2, h3, h4, h5, h6⟩
theorem covB_ok {g : GridD} {q : ℕ → Quad} {Q : Tab} {ku kd o : ℕ} {l : List Rct}
    (hB : ∀ J ∈ l, BlockB g q (10000 * √3) kd ku J.n o J.R J.u J.S J.v J.V00 J.V01 J.V10 J.V11) (hd : ∀ J ∈ l, Q.dom o ku kd J = true) {c c' : ℕ}
    (h : covB Q l c c' = true) : Cell g.L g.bd q Q c c' := by
  intro a b ha hb hab
  unfold covB at h
  extract_lets m at h
  have sub : ∀ J ∈ m, J ∈ l := fun J hJ => (List.mem_filter.1 hJ).1
  have k := @hasB_ok g q Q ku kd o m (fun J hJ => hB J (sub J hJ)) (fun J hJ => hd J (sub J hJ)) c c' a b
  have h := List.all_eq_true.1 h a (List.mem_range.2 ha)
  have h := List.all_eq_true.1 h b (List.mem_range.2 (by split_ifs with e; exacts [Nat.lt_succ_of_le (hab e), hb]))
  exact k h
theorem covZ_ok {g : GridD} {q : ℕ → Quad} {Q : Tab} {ku kd o : ℕ} {l : List Rct}
    (hB : ∀ J ∈ l, BlockB g q (10000 * √3) kd ku J.n o J.R J.u J.S J.v J.V00 J.V01 J.V10 J.V11) (hd : ∀ J ∈ l, Q.dom o ku kd J = true) {c : ℕ}
    (h : covZ Q l c = true) : Strip g.L g.bd q Q c := fun a ha => hasB_ok hB hd (List.all_eq_true.1 h a (List.mem_range.2 ha))

/-- place `0` belongs to the first part of the first cell -/
theorem first {Q : Tab} (hQ : Q.OK) {c a s : ℕ} (hc : c + 1 < Q.Y.size) (hs : a < s) (h : (a : ℝ) ≤ plc Q.Y c (nd Q.Y 0) * s) : c = 0 ∧ a = 0 := by
  have s0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have l := nd_lt hQ hc
  have p0 : 0 ≤ plc Q.Y c (nd Q.Y 0) := by by_contra k; nlinarith [mul_neg_of_neg_of_pos (not_le.1 k) s0, (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have c0 : c = 0 := by
    by_contra k
    have : ∀ n, n + 1 < Q.Y.size → nd Q.Y 0 < nd Q.Y (n + 1) := fun n => by
      induction n with
      | zero => exact nd_lt hQ
      | succ n ih => intro h; exact (ih (by omega)).trans (nd_lt hQ h)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k
    have := this n (by omega)
    exact absurd p0 (not_le.2 (div_neg_of_neg_of_pos (by simpa using this) (by linarith)))
  subst c0
  refine ⟨rfl, ?_⟩
  have : plc Q.Y 0 (nd Q.Y 0) = 0 := by unfold plc; simp
  rw [this, zero_mul] at h
  exact_mod_cast le_antisymm h (Nat.cast_nonneg a)

/-- **`Facts.pair`** for the table `Q` -/
theorem pair_of_cells {L : ℕ} {bd : ℕ → ℝ} {q : ℕ → Quad} {Q : Tab} (hQ : Q.OK) (H : ∀ c c', c' ≤ c → c + 1 < Q.Y.size → Cell L bd q Q c c')
    (H1 : ∀ c, c + 1 < Q.Y.size → Strip L bd q Q c) (H2 : Part L bd q Q 0 0 0 0 true true) {R : ℝ} (hR : R ≤ nd Q.Y (Q.Y.size - 1)) :
    ∀ r s θ : ℝ, 0 < s → s ≤ r → r ≤ R → 0 ≤ θ → θ ≤ π → -(10000 * √3 * Vterm L bd q r s θ) ≤ Q.T r s θ := by
  refine pair_of_cov hQ hR (V := fun r s θ => -(10000 * √3 * Vterm L bd q r s θ)) fun p p' θ hp' hpp c c' a b t γ h => ?_
  have hp := hp'.trans_le hpp
  have C := H c c' h.hc h.lt a b h.ha h.hb h.hab
  have use : ∀ zp zq : Bool, (if zp then p ≤ nd Q.Y 0 else nd Q.Y 0 ≤ p) → (if zq then p' ≤ nd Q.Y 0 else nd Q.Y 0 ≤ p') → Part L bd q Q c c' a b zp zq →
      -(10000 * √3 * Vterm L bd q p p' θ) ≤ Q.val c c' a b t (plc Q.Y c (max p (nd Q.Y 0))) (plc Q.Y c' (max p' (nd Q.Y 0))) γ := by
    rintro zp zq h1 h2 ⟨g, ku, kd, o, J, rfl, rfl, hB, hd, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact dom_ok hQ hB hd hp hp' h1 h2 h
  rcases le_total (nd Q.Y 0) p' with k' | k'
  · exact use false false (by simpa using k'.trans hpp) (by simpa using k') C
  · have f' := first (c := c') hQ (by have := h.hc; have := h.lt; omega) h.hb (by have := h.pb.1; rwa [max_eq_right k'] at this)
    obtain ⟨rfl, rfl⟩ := f'
    rcases le_total (nd Q.Y 0) p with k | k
    · exact use false true (by simpa using k) (by simpa using k') (H1 c h.lt a h.ha)
    · obtain ⟨rfl, rfl⟩ := first hQ h.lt h.ha (by have := h.pa.1; rwa [max_eq_right k] at this)
      exact use true true (by simpa using k) (by simpa using k') H2
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.pair_of_cells
