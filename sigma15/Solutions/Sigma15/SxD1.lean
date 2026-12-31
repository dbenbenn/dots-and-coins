import Solutions.Sigma15.SxSpec
/-!
# The loops over pairs and disks: deposits, packed records
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num hiding Fmt posE endP endOK
open SigmaFifteen.NF.Rg
open SigmaFifteen.Num.Rg (Yof Pts nb)
open MeasureTheory SigmaFourteen Arcs
open SigmaFifteen.NF (Fmt posE endP endOK)

theorem TU_eq_nf : (TU : ℕ) = NF.TU := by norm_num [TU, NF.TU, NF.STEP, Num.NA, mul']
section
variable {F : Fmt} {X : Array ℕ} {a a' : ℝ → ℤ → ℝ} {w : ℕ} {σ : Bool}
theorem GX.congr (h : GX F X a) (e : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i, a p i = a' p i) : GX F X a' := by
  obtain ⟨A, N, h1, h2, h3⟩ := h
  exact ⟨A, N, h1, h2, fun p hp => (funext fun i => e p hp i : a p = a' p) ▸ h3 p hp⟩
theorem add_zero' (A : NF.Acc) (w : ℕ) (σ : Bool) : A.add (NF.Acc.zero.smul w σ) = A := by
  cases A; simp [NF.Acc.add, NF.Acc.smul, NF.Acc.zero]
/-- a deposit in the array -/
theorem GX.op {f' : Array ℕ → Array ℕ} {f : NF.Acc → NF.Acc} {δ : ℝ → ℤ → ℝ} {N : ℕ} (hH : Hom F w σ f' f) (hf : NF.Good F N (f NF.Acc.zero) δ) (h : GX F X a) :
    GX F (f' X) fun p i => a p i + sgn σ * w * δ p i := by
  obtain ⟨A, M, h1, h2⟩ := h
  rw [← add_zero' A w σ] at h1
  exact ⟨_, _, hH _ _ _ h1, h2.add (hf.smul w σ)⟩
end
section
variable {F : Fmt} (hA : SpecArr) (hF : F.OK) {X : Array ℕ} {a : ℝ → ℤ → ℝ} {w : ℕ} {σ : Bool}
include hA hF
theorem GX.turn (h : GX F X a) (s : Bool) : GX F (Sx.turn F.n w (sx s σ) 1 X) fun p i => a p i + sgn σ * w * sgn s := by
  have := GX.op (hA F hF w σ s).1 ((NF.good_zero hF).turn hF s) h
  exact this.congr fun p _ i => by rw [zero_add]
/-- turns of two neighbors -/
theorem GX.tr (h : GX F X a) {t t' : ℕ} (ht : t ≤ 1) (ht' : t' ≤ 1) (h0 : t = 0 ∨ t' = 0) :
    GX F (Sx.tr F.n w σ (t * TU) (t' * TU) X) fun p i => a p i + sgn σ * w * ((t : ℝ) - t') := by
  have T0 : TU ≠ 0 := by norm_num [TU]
  unfold Sx.tr
  interval_cases t <;> interval_cases t' <;> simp only [zero_mul, one_mul, ne_eq, not_true_eq_false, T0, not_false_eq_true, if_true, if_false]
  · exact h.congr fun p _ i => by simp
  · exact (GX.turn hA hF h false).congr fun p _ i => by simp [sgn]
  · exact (GX.turn hA hF h true).congr fun p _ i => by simp [sgn]
  · simp at h0
end

/-! ### The packed records of the mathematics -/
/-- the record `r` of the disk `idx` as a packed range `g` and packed hints `h` -/
structure RD (F : Fmt) (C : Cell) (S : Set (PQ × ℝ × ℝ)) (idx : ℕ) (r : Rc) (g h : ℕ) : Prop where
  gi : gi g = idx
  sl : gsl g = r.sl
  sh : gsh g = r.sh
  el : gel g = r.el
  eh : geh g = r.eh
  gr : GR F C (Yof S) g
  lin : r.kind = 1 → LR F C S g h ∧ ∃ ks ke, EnOK r.s (rf h 49 125) ks ∧ EnOK r.e (rf h 174 125) ke
theorem EnOK.lohi {e : En} {h k : ℕ} (H : EnOK e h k) : (endP h k).lo = e.lo ∧ (endP h k).hi = e.hi := by rw [← H.eq]; exact ⟨rfl, rfl⟩
theorem RcOK.pack {F : Fmt} {C : Cell} {S : Set (PQ × ℝ × ℝ)} {idx : ℕ} {r : Rc} (H : RcOK F C S idx r) (hk : r.kind ≠ 0) (hi : idx < 16384) : ∃ g h, RD F C S idx r g h := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := H.ord hk
  obtain ⟨-, d1, d2, d3, d4, d5, -, -⟩ := rgp_dec (sl := r.sl) (sh := r.sh) (el := r.el) (eh := r.eh) (i := idx) (f := 0) (f' := 0) (q := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) rfl
  generalize rgp r.sl r.sh r.el r.eh (idx + (0 + 0 * 2 ^ 3) * 2 ^ 14 + 0 * 2 ^ 20) = g at *
  have gr : GR F C (Yof S) g := ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun y hy p hp => by
    unfold gzs gze; rw [d1, d2, d3, d4, d5]; exact H.rng hk y hy p hp⟩
  by_cases h1 : r.kind = 1
  · obtain ⟨hs, ks, he, ke, e1, e2, e3, e4, e5, e6, e7⟩ := H.lin h1
    have q1 : rf (hs * 2 ^ 49 + he * 2 ^ 174) 49 125 = hs := by
      have h2 := e1.lt
      rw [rf_eq, show hs * 2 ^ 49 + he * 2 ^ 174 = (hs + he * 2 ^ 125) * 2 ^ 49 by ring, Nat.mul_div_cancel _ (by positivity), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
    have q2 : rf (hs * 2 ^ 49 + he * 2 ^ 174) 174 125 = he := by
      have h2 := e1.lt
      rw [rf_eq, show hs * 2 ^ 49 + he * 2 ^ 174 = hs * 2 ^ 49 + 2 ^ 174 * he by ring, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt, zero_add, Nat.mod_eq_of_lt e2.lt]
      calc hs * 2 ^ 49 < 2 ^ 125 * 2 ^ 49 := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
        _ = 2 ^ 174 := by rw [← pow_add]
    generalize hs * 2 ^ 49 + he * 2 ^ 174 = h at *
    refine ⟨g, h, d5, d1, d2, d3, d4, gr, fun _ => ⟨⟨ks, ke, ?_⟩, ks, ke, by rw [q1]; exact e1, by rw [q2]; exact e2⟩⟩
    rw [q1, q2, d1, d2, d3, d4, e1.lohi.1, e1.lohi.2, e2.lohi.1, e2.lohi.2]
    refine ⟨e1.ok, e2.ok, e3, e4, e5, e6, fun y u v hS p hp => ?_⟩
    unfold gzs gze; rw [d1, d4, d5]; exact e7 y u v hS p hp
  · exact ⟨g, 0, d5, d1, d2, d3, d4, gr, fun h => absurd h h1⟩

/-! ### Marks -/
def cv (c : Array Bool) (x : ℕ) : ℝ := if c[x]! = true then 1 else 0
theorem get_set (c : Array Bool) {i : ℕ} (hi : i < c.size) (x : ℕ) : (c.set! i true)[x]! = if x = i then true else c[x]! := by
  by_cases h : x = i
  · subst h; simp [hi]
  · rw [if_neg h]; simp only [Array.set!_eq_setIfInBounds]
    simp only [getElem!_def, Array.getElem?_setIfInBounds, if_neg (Ne.symm h)]
theorem cv_mark {c : Array Bool} {i j : ℕ} (hi : i < c.size) (hj : j < c.size) (h : free c i j = true) (hij : i ≠ j) (x : ℕ) :
    cv (mark c i j) x = cv c x + (if x = i then 1 else 0) + if x = j then 1 else 0 := by
  unfold free at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  unfold mark cv
  rw [get_set _ (by simpa using hj), get_set _ hi]
  by_cases h1 : x = j
  · subst h1; simp [h.2, Ne.symm hij]
  · by_cases h2 : x = i
    · subst h2; simp [h.1, h1]
    · simp [h1, h2]
theorem mark_size (c : Array Bool) (i j : ℕ) : (mark c i j).size = c.size := by simp [mark]
end SigmaFifteen.Sx
