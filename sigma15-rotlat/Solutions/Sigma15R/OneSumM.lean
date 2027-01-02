import Solutions.Sigma15R.OneSumC
import Solutions.Sigma15R.PrB
import Solutions.Sigma15R.BesJ
/-! # One far partner: from `F ≤ P` on the triangle to a Bessel series above the circle means of `F` -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB.Sm
open MeasureTheory SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen PartH Finset

/-- the polynomial of the data -/
def Polr (P : Pol) (x : PQ) : ℝ := (P.c0 + (P.os.map fun o => (o.c : ℝ) * A o.m o.k x).sum) / 2 ^ 20

theorem sym_Polr (P : Pol) {x y : PQ} (h : Eqv y x) : Polr P y = Polr P x := by
  unfold Polr; congr 3; exact List.map_congr_left fun o _ => by rw [h _ (sym_A _ _)]

theorem hasAvg_wv (a b : ℤ) (r : ℝ) : HasAvg (fun α => wv a b (circ r α)) (BJ 0 (wn (shN a b) * r)) := by
  have h := hasAvg_cos a b 0 r 0
  convert h using 1
  · ext α; unfold wv phs; simp
  · simp

theorem hasAvg_C (m n : ℤ) (r : ℝ) : HasAvg (fun α => C m n (circ r α)) (BJ 0 (wn (shN m n) * r)) := by
  have e : shN m (-n) = shN m n := by unfold shN; rw [neg_sq]
  have a := hasAvg_wv m n r; have b := hasAvg_wv m (-n) r
  rw [e] at b
  convert (a.add b).div 2 using 1
  · ext α; rw [C_wv]; push_cast; rfl
  · ring

theorem hasAvg_A (o : Orb) (r : ℝ) : HasAvg (fun α => A o.m o.k (circ r α)) (3 * BJ 0 (wn o.N * r)) := by
  have e : ∀ m n : ℤ, 3 * m ^ 2 + n ^ 2 = (o.N : ℤ) → shN m n = o.N := fun m n h => by unfold shN; rw [h]; rfl
  have a := hasAvg_C o.m (o.m + 2 * o.k) r; have b := hasAvg_C (o.m + o.k) (o.k - o.m) r; have c := hasAvg_C o.k (2 * o.m + o.k) r
  rw [e _ _ (by unfold Orb.N; push_cast; ring)] at a b c
  have h := (a.add b).add c
  rw [show BJ 0 (wn o.N * r) + BJ 0 (wn o.N * r) + BJ 0 (wn o.N * r) = 3 * BJ 0 (wn o.N * r) by ring] at h
  exact h

theorem hasAvg_Polr (P : Pol) (r : ℝ) : HasAvg (fun α => Polr P (circ r α)) ((P.c0 + (P.os.map fun o => (o.c : ℝ) * (3 * BJ 0 (wn o.N * r))).sum) / 2 ^ 20) := by
  have k : ∀ l : List Orb, HasAvg (fun α => (l.map fun o => (o.c : ℝ) * A o.m o.k (circ r α)).sum) (l.map fun o => (o.c : ℝ) * (3 * BJ 0 (wn o.N * r))).sum := fun l => by
    induction l with
    | nil => simpa using HasAvg.const 0
    | cons o l ih => simpa only [List.map_cons, List.sum_cons] using ((hasAvg_A o r).mul o.c).add ih
  exact ((HasAvg.const _).add (k P.os)).div _

/-- adding neighbors does not change a series -/
theorem grp_sum (g : ℕ → ℝ) : ∀ l : List (ℕ × ℤ), ((grp l).map fun t => (t.2 : ℝ) * g t.1).sum = (l.map fun t => (t.2 : ℝ) * g t.1).sum
  | [] => rfl
  | (N, c) :: l => by
    have ih := grp_sum g l
    unfold grp
    cases h : grp l with
    | nil => rw [h] at ih; simp only [List.map_cons, List.sum_cons, ← ih]
    | cons t l' =>
      rw [h] at ih
      obtain ⟨N', c'⟩ := t
      dsimp only
      split_ifs with e
      · subst e; simp only [List.map_cons, List.sum_cons] at ih ⊢; rw [← ih]; push_cast; ring
      · simp only [List.map_cons, List.sum_cons] at ih ⊢; rw [← ih]

/-- **the circle mean of a function with the symmetries that is below the polynomial on the triangle** -/
theorem le_ser {F : PQ → ℝ} (hs : Sym F) {P : Pol} (h : ∀ x : PQ, 0 ≤ x.2 → 3 * x.2 ≤ x.1 → x.1 ≤ 1 → 0 < x.1 → F x ≤ Polr P x)
    {c0 : ℤ} (hc : c0 = P.c0 * 4096) {l : List (ℕ × ℤ)} (hl : grp (serL P.os) = l) {r m : ℝ} (hr : 0 < r) (hF : HasAvg (fun α => F (circ r α)) m) :
    m ≤ ser1 (c0 / 2 ^ (24 + 8)) (Bes.toR 8 l) r := by
  have key : ∀ x, ¬ isLat x → F x ≤ Polr P x := fun x hx => by
    obtain ⟨y, y1, y2, y3, hy⟩ := fold x
    have y0 : 0 < y.1 := by
      rcases (by linarith : 0 ≤ y.1).lt_or_eq with h | h
      · exact h
      · exfalso
        have e : y = latPt 0 0 := by ext <;> simp [latPt] <;> linarith
        have := hy _ sym_isLat
        rw [if_neg hx, if_pos ⟨0, 0, e⟩] at this; norm_num at this
    have := h y y1 y2 y3 y0
    rwa [hy _ hs, sym_Polr P hy] at this
  refine (avg_mono_ae hF (hasAvg_Polr P r) ((ae_not_lat hr).mono fun α hα => key _ hα)).trans (le_of_eq ?_)
  have s : ∀ l : List (ℕ × ℤ), ((Bes.toR 8 l).map fun t => t.2 * BJ 0 (wn t.1 * r)).sum = (l.map fun t => (t.2 : ℝ) * (BJ 0 (wn t.1 * r))).sum / 2 ^ 32 := fun l => by
    induction l with
    | nil => simp [Bes.toR]
    | cons t l ih => simp only [Bes.toR, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
  have s' : ∀ os : List Orb, ((serL os).map fun t => (t.2 : ℝ) * (BJ 0 (wn t.1 * r))).sum = (os.map fun o => (o.c : ℝ) * (3 * BJ 0 (wn o.N * r))).sum * 4096 := fun os => by
    induction os with
    | nil => simp [serL]
    | cons o l ih => simp only [serL, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; push_cast; ring
  unfold ser1; rw [s, ← hl, grp_sum (fun N => BJ 0 (wn N * r)), s', hc]; push_cast; ring
end SigmaFifteen.FarR.OneB.Sm
