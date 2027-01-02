import Solutions.Sigma14.PartH12
import Solutions.Sigma14.PartS2
import Solutions.Sigma14.PartS3
/-!
# From bands to the cells of the step table

`UB f t`: the triple `t = (a, b, g)` says `f r ≤ g` for `a ≤ 2^40 r ≤ b`.  `walk` runs once through the cells (boundaries `X c`, unit `2^-16`)
and a sorted list of such triples and tests `T c g` whenever band and cell meet.
-/
set_option autoImplicit false
namespace SigmaFourteen.PartK
open PartH

def UB (f : ℝ → ℝ) (t : ℕ × ℕ × ℕ) : Prop := ∀ r : ℝ, 0 < r → (t.1 : ℝ) ≤ 2 ^ 40 * r → 2 ^ 40 * r ≤ t.2.1 → f r ≤ t.2.2

def walk (X : ℕ → ℕ) (T : ℕ → ℕ → Bool) (c1 : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | 0, _, _, _ => false
  | n + 1, c, cur, L => bif Nat.ble c1 c then true else
    match L with
    | [] => false
    | t :: L' => Nat.ble t.1 cur && (T c t.2.2 && (bif Nat.ble (X (c + 1) * 2 ^ 24) t.2.1 then walk X T c1 n (c + 1) (X (c + 1) * 2 ^ 24) (t :: L')
        else walk X T c1 n c t.2.1 L'))

/-- the claim about the cell `c` up to `cur` -/
def CellTo (f : ℝ → ℝ) (X : ℕ → ℕ) (T : ℕ → ℕ → Bool) (c cur : ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → (X c : ℝ) ≤ 65536 * r → 2 ^ 40 * r ≤ cur → ∃ g : ℕ, T c g = true ∧ f r ≤ g

theorem walk_sound {f : ℝ → ℝ} {X : ℕ → ℕ} {T : ℕ → ℕ → Bool} {c1 : ℕ} : ∀ (n c cur : ℕ) (L : List (ℕ × ℕ × ℕ)), (∀ t ∈ L, UB f t) →
    walk X T c1 n c cur L = true → CellTo f X T c cur → ∀ c' < c1, c ≤ c' → CellTo f X T c' (X (c' + 1) * 2 ^ 24)
  | 0, _, _, _, _, h, _ => by simp [walk] at h
  | n + 1, c, cur, L, hL, h, hc => by
    intro c' h1 h2
    unfold walk at h
    rcases Bool.eq_false_or_eq_true (Nat.ble c1 c) with e | e
    · have := Nat.le_of_ble_eq_true e; omega
    rw [e, cond_false] at h
    cases L with
    | nil => simp at h
    | cons t L' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨a1, a2, a3⟩ := h
      have a1 := Nat.le_of_ble_eq_true a1
      have ht := hL t (List.mem_cons_self ..)
      -- the cell is covered up to the end of the band
      have ext : CellTo f X T c t.2.1 := by
        intro r r0 r1 r2
        rcases le_or_gt (2 ^ 40 * r) (cur : ℝ) with q | q
        · exact hc r r0 r1 q
        · have : (t.1 : ℝ) ≤ cur := by exact_mod_cast a1
          exact ⟨t.2.2, a2, ht r r0 (this.trans q.le) r2⟩
      rcases Bool.eq_false_or_eq_true (Nat.ble (X (c + 1) * 2 ^ 24) t.2.1) with e' | e'
      · rw [e', cond_true] at a3
        have e' := Nat.le_of_ble_eq_true e'
        have full : CellTo f X T c (X (c + 1) * 2 ^ 24) := fun r r0 r1 r2 => ext r r0 r1 (r2.trans (by exact_mod_cast e'))
        rcases Nat.eq_or_lt_of_le h2 with q | q
        · rw [← q]; exact full
        · refine walk_sound n (c + 1) _ (t :: L') hL a3 (fun r r0 r1 r2 => ?_) c' h1 q
          -- the first point of the cell
          push_cast at r2
          have er : 65536 * r = X (c + 1) := by linarith
          have h40 : 2 ^ 40 * r = ((X (c + 1) * 2 ^ 24 : ℕ) : ℝ) := by push_cast; rw [← er]; ring
          have nx : walk X T c1 n (c + 1) (X (c + 1) * 2 ^ 24) (t :: L') = true := a3
          cases n with
          | zero => simp [walk] at nx
          | succ n =>
            unfold walk at nx
            have : Nat.ble c1 (c + 1) = false := by
              rcases Bool.eq_false_or_eq_true (Nat.ble c1 (c + 1)) with z | z
              · have := Nat.le_of_ble_eq_true z; omega
              · exact z
            rw [this, cond_false] at nx
            simp only [Bool.and_eq_true] at nx
            obtain ⟨b1, b2, _⟩ := nx
            have b1 := Nat.le_of_ble_eq_true b1
            refine ⟨t.2.2, b2, ht r r0 ?_ ?_⟩
            · rw [h40]; exact_mod_cast b1
            · rw [h40]; exact_mod_cast e'
      · rw [e', cond_false] at a3
        exact walk_sound n c t.2.1 L' (fun s hs => hL s (List.mem_cons_of_mem _ hs)) a3 ext c' h1 h2

/-- the start of a walk at a cell boundary -/
theorem walk_all {f : ℝ → ℝ} {X : ℕ → ℕ} {T : ℕ → ℕ → Bool} {c1 n c0 a b g : ℕ} {L : List (ℕ × ℕ × ℕ)} (hL : ∀ t ∈ (a, b, g) :: L, UB f t)
    (h0 : a ≤ X c0 * 2 ^ 24 ∧ X c0 * 2 ^ 24 ≤ b ∧ T c0 g = true) (h : walk X T c1 n c0 (X c0 * 2 ^ 24) ((a, b, g) :: L) = true) :
    ∀ c < c1, c0 ≤ c → CellTo f X T c (X (c + 1) * 2 ^ 24) := by
  refine walk_sound n c0 _ _ hL h fun r r0 r1 r2 => ⟨g, h0.2.2, hL _ (List.mem_cons_self ..) r r0 ?_ ?_⟩
  · have : (a : ℝ) ≤ X c0 * 2 ^ 24 := by exact_mod_cast h0.1
    simp only; linarith
  · exact r2.trans (by exact_mod_cast h0.2.1)

/-- the test for the shortfall: `10^7 (g / 2^24 - budget) ≤ G c - 2^32` -/
def tK (G : ℕ → ℕ) (c g : ℕ) : Bool := Nat.ble (10 ^ 7 * g + 2 ^ 56) ((G c + 24568) * 2 ^ 24)
theorem Ebar_nonneg (r : ℝ) : 0 ≤ Ebar r := by
  unfold Ebar
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun α _ => PartA2.E_nonneg _)

/-- the test for the excess: `e c = 0` or `e c ≤ 10^7 (C0 / (3072 * 2^16) - g / 2^24)` -/
def tE (e : ℕ → ℕ) (C0 c g : ℕ) : Bool := Nat.beq (e c) 0 || Nat.ble (e c * 2 ^ 52 * 3 + 10 ^ 7 * g * 2 ^ 28 * 3) (C0 * 10 ^ 7 * 2 ^ 26)

theorem hK_of {X G : ℕ → ℕ} {c : ℕ} (h : CellTo (fun r => 2 ^ 24 * Kbar r) X (tK G) c (X (c + 1) * 2 ^ 24)) (hb : (24568 : ℝ) / 10 ^ 7 ≤ budget) (r : ℝ) (r0 : 0 < r)
    (r1 : (X c : ℝ) ≤ 65536 * r) (r2 : 65536 * r < X (c + 1)) : 10 ^ 7 * (Kbar r - budget) ≤ (G c : ℝ) - 2 ^ 32 := by
  obtain ⟨g, a, b⟩ := h r r0 r1 (by push_cast; linarith)
  have a : ((10 ^ 7 * g + 2 ^ 56 : ℕ) : ℝ) ≤ ((G c + 24568) * 2 ^ 24 : ℕ) := by exact_mod_cast Nat.le_of_ble_eq_true a
  push_cast at a
  beta_reduce at b
  norm_num at a b hb ⊢
  linarith

theorem hE_of {X e : ℕ → ℕ} {C0 c : ℕ} (h : CellTo (fun r => 2 ^ 24 * ((C0 : ℝ) / (3072 * 2 ^ 16) - Ebar r)) X (tE e C0) c (X (c + 1) * 2 ^ 24)) (r : ℝ) (r0 : 0 < r)
    (r1 : (X c : ℝ) ≤ 65536 * r) (r2 : 65536 * r < X (c + 1)) : (e c : ℝ) ≤ 10 ^ 7 * Ebar r := by
  obtain ⟨g, a, b⟩ := h r r0 r1 (by push_cast; linarith)
  rcases Bool.or_eq_true_iff.1 a with a | a
  · rw [Nat.eq_of_beq_eq_true a]; have := Ebar_nonneg r; push_cast; linarith
  have a : ((e c * 2 ^ 52 * 3 + 10 ^ 7 * g * 2 ^ 28 * 3 : ℕ) : ℝ) ≤ (C0 * 10 ^ 7 * 2 ^ 26 : ℕ) := by exact_mod_cast Nat.le_of_ble_eq_true a
  push_cast at a
  beta_reduce at b
  norm_num at a b ⊢
  linarith

/-- a band of the shortfall as a triple -/
theorem ub_K {ρ : ℝ} {WT BT : Tr} (hang : AngOK WT) (hblk : BlkOK K ρ BT) {R0 ETA RHO g : ℕ} {L : List ℕ} (h : bandOk WT BT R0 ETA RHO g L = true)
    (hρ : (RHO : ℝ) / 2 ^ 40 ≤ ρ) (hint : ∀ r : ℝ, IntervalIntegrable (fun α => K (circ r α)) MeasureTheory.volume 0 (Real.pi / 6)) {a b : ℕ}
    (hab : a + ETA = R0 ∧ b = R0 + ETA) : UB (fun r => 2 ^ 24 * Kbar r) (a, b, g) := by
  intro r r0 r1 r2
  have e1 : (a : ℝ) + ETA = R0 := by exact_mod_cast hab.1
  have e2 : (b : ℝ) = R0 + ETA := by exact_mod_cast hab.2
  have := band_K hang hblk h hρ hint r0 (by
    simp only at r1 r2
    rw [abs_le]; constructor <;> · norm_num at r1 r2 ⊢; linarith)
  beta_reduce; simp only; linarith

theorem ub_E {ρ : ℝ} {WT BT : Tr} {C0 : ℕ} (hang : AngOK WT) (hblk : BlkOK (fun x => (C0 : ℝ) / (3072 * 2 ^ 16) - E x) ρ BT) {R0 ETA RHO g : ℕ} {L : List ℕ}
    (h : bandOk WT BT R0 ETA RHO g L = true) (hρ : (RHO : ℝ) / 2 ^ 40 ≤ ρ)
    (hint : ∀ r : ℝ, IntervalIntegrable (fun α => (C0 : ℝ) / (3072 * 2 ^ 16) - E (circ r α)) MeasureTheory.volume 0 (Real.pi / 6)) {a b : ℕ}
    (hab : a + ETA = R0 ∧ b = R0 + ETA) : UB (fun r => 2 ^ 24 * ((C0 : ℝ) / (3072 * 2 ^ 16) - Ebar r)) (a, b, g) := by
  intro r r0 r1 r2
  have e1 : (a : ℝ) + ETA = R0 := by exact_mod_cast hab.1
  have e2 : (b : ℝ) = R0 + ETA := by exact_mod_cast hab.2
  have := band_E _ hang hblk h hρ hint r0 (by
    simp only at r1 r2
    rw [abs_le]; constructor <;> · norm_num at r1 r2 ⊢; linarith)
  beta_reduce; simp only; linarith

/-- the analytic bound for small radii -/
theorem ub_small {a b g : ℕ} (h : 80 * b ≤ 2 ^ 40 ∧ b ≤ g * 2 ^ 17) : UB (fun r => 2 ^ 24 * Kbar r) (a, b, g) := by
  intro r r0 _ r2
  have e1 : (80 : ℝ) * b ≤ 2 ^ 40 := by exact_mod_cast h.1
  have e2 : (b : ℝ) ≤ g * 2 ^ 17 := by exact_mod_cast h.2
  simp only at r2
  have := PartS2.Kbar_small r r0 (by norm_num at e1 r2 ⊢; linarith)
  beta_reduce; simp only
  norm_num at e2 r2 ⊢; linarith

/-- the functions the bands bound -/
noncomputable def fK (r : ℝ) : ℝ := 2 ^ 24 * Kbar r
noncomputable def fE (C0 : ℕ) (r : ℝ) : ℝ := 2 ^ 24 * ((C0 : ℝ) / (3072 * 2 ^ 16) - Ebar r)

theorem app {f : ℝ → ℝ} {l1 l2 : List (ℕ × ℕ × ℕ)} (h1 : ∀ t ∈ l1, UB f t) (h2 : ∀ t ∈ l2, UB f t) : ∀ t ∈ l1 ++ l2, UB f t :=
  List.forall_mem_append.2 ⟨h1, h2⟩

/-- the trivial bound of the excess, for the radii without a useful band -/
theorem ub_E0 {C0 a b g : ℕ} (h : C0 ≤ 12 * g) : UB (fE C0) (a, b, g) := by
  intro r _ _ _
  have h1 := Ebar_nonneg r
  have h2 : (C0 : ℝ) ≤ 12 * g := by exact_mod_cast h
  unfold fE; simp only
  norm_num; linarith

/-- the analytic bound of the excess for tiny radii -/
theorem ub_smallE {C0 a b g : ℕ} (h : 500 * b ≤ 2 ^ 40 ∧ C0 ≤ 12 * g + 7965276) : UB (fE C0) (a, b, g) := by
  intro r r0 _ r2
  have e1 : (500 : ℝ) * b ≤ 2 ^ 40 := by exact_mod_cast h.1
  have e2 : (C0 : ℝ) ≤ 12 * g + 7965276 := by exact_mod_cast h.2
  simp only at r2
  have := PartS3.Ebar_small r r0 (by norm_num at e1 r2 ⊢; linarith)
  unfold fE; simp only
  norm_num at this ⊢; linarith

end SigmaFourteen.PartK
