import Solutions.Sigma14.PartH9
/-!
# The runs
-/
set_option autoImplicit false
namespace SigmaFourteen.PartH
open MeasureTheory Set

lemma beq_one_iff (x : ℕ) : Nat.beq x 1 = true ↔ x = 1 := by
  constructor
  · exact Nat.eq_of_beq_eq_true
  · intro h; subst h; rfl

set_option maxHeartbeats 2000000 in
theorem runCore_sound {f : PQ → ℝ} (hf : Sym f) {ρ r : ℝ} {WT : Tr} (hang : AngOK WT) (fr : St → Bool) (hfr : ∀ s, fr s = true)
    {R0 : ℕ} (hR : R0 ≤ 60 * 2 ^ 40) (hR1 : 1 ≤ R0) (blk g h ib jb np hs : ℕ) (hh : h < 64)
    (hblk : ∀ i < 64, trec blk i = 0 ∨ RecOK f ρ (trec blk i))
    (hr : 0 < r) (hr2 : r ≤ 2 * ((R0 : ℝ) / 2 ^ 40))
    (hρ : |r - (R0 : ℝ) / 2 ^ 40| + (R0 : ℝ) / 2 ^ 40 * (256 * dA) ^ 2 / 8 + 1 / 2 ^ 44 ≤ ρ)
    (hint : IntervalIntegrable (fun α => f (circ r α)) volume 0 (Real.pi / 6)) (s : St) :
    (runCore fr R0 GTc WT blk g h ib jb np hs s).a ≤ 65536 →
    ((runCore fr R0 GTc WT blk g h ib jb np hs s).ok = true → Bnd f r ((R0 : ℝ) / 2 ^ 40) s) →
    ((runCore fr R0 GTc WT blk g h ib jb np hs s).ok = true →
      Bnd f r ((R0 : ℝ) / 2 ^ 40) (runCore fr R0 GTc WT blk g h ib jb np hs s)) := by
  intro hres hB hok
  unfold runCore at hres hB hok ⊢
  beta_reduce at hres hB hok ⊢
  have hok0 := pieces_ok_mono fr hfr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hok
  simp only [and2_eq, Nat.ble_eq] at hok0
  obtain ⟨hs_ok, hg, h1024, hlo, h64⟩ := hok0
  have hgr := GT_rows hf g (by omega)
  set ge : ℕ := Nat.land (Nat.shiftRight GTc (Nat.mul 36 g)) 68719476735 with hge
  obtain ⟨c, s', σ, hcs, hσ, hl11, hl12, hl21, hl22, hL1, hL2, hdet, hsym, l0, l1, l2, l3, l4, l5, l6, l7⟩ := hgr
  simp only [Nat.add_eq, Nat.mul_eq] at h64 h1024
  have C : Ctx f ρ r R0 WT h blk (coef (Nat.shiftLeft R0 5) (nib ge 0) (nib ge 4)) (coef (Nat.shiftLeft R0 5) (nib ge 1) (nib ge 5))
      (coef (Nat.shiftLeft R0 5) (nib ge 2) (nib ge 6)) (coef (Nat.shiftLeft R0 5) (nib ge 3) (nib ge 7))
      (Nat.shiftLeft (Nat.add (Nat.mul 2 ib) jb) 46) (Nat.shiftLeft (Nat.add jb 128) 46) (Nat.beq (Nat.shiftRight ge 32) 1) :=
    { c := c
      s := s'
      σ := σ
      o := latPt ((ib : ℤ) - 64) ((jb : ℤ) - 64)
      lp11 := nib ge 0
      ln11 := nib ge 4
      lp12 := nib ge 1
      ln12 := nib ge 5
      lp21 := nib ge 2
      ln21 := nib ge 6
      lp22 := nib ge 3
      ln22 := nib ge 7
      hcs := hcs
      hσ := hσ
      hsym := fun x => hsym x _ _
      hO1 := by
        rw [shl_raw]; simp only [latPt, Nat.add_eq, Nat.mul_eq]; push_cast; ring
      hO2 := by
        rw [shl_raw]; simp only [latPt, Nat.add_eq, Nat.mul_eq]; push_cast; ring
      hOb1 := by
        rw [shl_raw]; simp only [Nat.add_eq, Nat.mul_eq]; exact Nat.mul_le_mul_right _ h64
      hOb2 := by
        rw [shl_raw]; simp only [Nat.add_eq, Nat.mul_eq]; exact Nat.mul_le_mul_right _ (by omega)
      hR := hR
      hR1 := hR1
      hh := hh
      hr := hr
      hr2 := hr2
      hρ := hρ
      hint := hint
      hblk := hblk
      hang := hang
      hA1 := rfl
      hB1 := rfl
      hA2 := rfl
      hB2 := rfl
      hlt0 := l0
      hlt1 := l4
      hlt2 := l1
      hlt3 := l5
      hlt4 := l2
      hlt5 := l6
      hlt6 := l3
      hlt7 := l7
      hl11 := hl11
      hl12 := hl12
      hl21 := hl21
      hl22 := hl22
      hL1 := hL1
      hL2 := hL2
      hsg := by rw [beq_one_iff]; exact hdet }
  refine pieces_sound C fr hfr np hs _ _ ?_ ?_ hres (fun hk => hB hk) hok
  · exact hlo
  · simp only [Nat.sub_eq, Nat.mul_eq]; omega


lemma runCore_a_mono (fr : St → Bool) (hfr : ∀ s, fr s = true) (R0 GT : ℕ) (WT : Tr) (blk g h ib jb np hs : ℕ) (s : St) :
    s.a ≤ (runCore fr R0 GT WT blk g h ib jb np hs s).a := by
  unfold runCore; beta_reduce
  refine le_trans ?_ (pieces_a_mono fr hfr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  exact le_rfl

lemma runCore_ok_mono (fr : St → Bool) (hfr : ∀ s, fr s = true) (R0 GT : ℕ) (WT : Tr) (blk g h ib jb np hs : ℕ) (s : St)
    (h' : (runCore fr R0 GT WT blk g h ib jb np hs s).ok = true) : s.ok = true := by
  unfold runCore at h'; beta_reduce at h'
  have := pieces_ok_mono fr hfr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h'
  exact ((and2_eq _ _).1 this).1

lemma land_lt_pow (x k : ℕ) : Nat.land x (2 ^ k - 1) < 2 ^ k := by
  have : Nat.land x (2 ^ k - 1) = x % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod x k
  rw [this]; exact Nat.mod_lt _ (by positivity)

theorem runOne_sound {f : PQ → ℝ} (hf : Sym f) {ρ r : ℝ} {WT BT : Tr} (hang : AngOK WT) (hblk : BlkOK f ρ BT)
    (fr : St → Bool) (hfr : ∀ s, fr s = true)
    {R0 : ℕ} (hR : R0 ≤ 60 * 2 ^ 40) (hR1 : 1 ≤ R0) (rw' : ℕ)
    (hr : 0 < r) (hr2 : r ≤ 2 * ((R0 : ℝ) / 2 ^ 40))
    (hρ : |r - (R0 : ℝ) / 2 ^ 40| + (R0 : ℝ) / 2 ^ 40 * (256 * dA) ^ 2 / 8 + 1 / 2 ^ 44 ≤ ρ)
    (hint : IntervalIntegrable (fun α => f (circ r α)) volume 0 (Real.pi / 6)) (s : St) :
    (runOne fr R0 GTc WT BT rw' s).a ≤ 65536 →
    ((runOne fr R0 GTc WT BT rw' s).ok = true → Bnd f r ((R0 : ℝ) / 2 ^ 40) s) →
    ((runOne fr R0 GTc WT BT rw' s).ok = true → Bnd f r ((R0 : ℝ) / 2 ^ 40) (runOne fr R0 GTc WT BT rw' s)) := by
  have hb : Nat.land rw' 8191 < 8192 := land_lt_pow rw' 13
  have hhh : Nat.land (Nat.shiftRight rw' 17) 63 < 64 := land_lt_pow _ 6
  exact runCore_sound hf hang fr hfr hR hR1 _ _ _ _ _ _ _ hhh (hblk _ hb) hr hr2 hρ hint s

section runs
variable (fr : St → Bool) (hfr : ∀ s, fr s = true) (R0 GT : ℕ) (WT BT : Tr)

include hfr in
lemma runs_cons (r : ℕ) (L : List ℕ) (s : St) :
    runs fr R0 GT WT BT (r :: L) s = runs fr R0 GT WT BT L (runOne fr R0 GT WT BT r s) := by
  show @Bool.rec (fun _ => St) _ _ (fr (runOne fr R0 GT WT BT r s)) = _
  rw [hfr]; rfl

include hfr in
lemma runs_a_mono (L : List ℕ) : ∀ s : St, s.a ≤ (runs fr R0 GT WT BT L s).a := by
  induction L with
  | nil => intro s; exact le_rfl
  | cons r L ih =>
    intro s
    rw [runs_cons fr hfr]
    refine le_trans ?_ (ih _)
    unfold runOne
    exact runCore_a_mono fr hfr _ _ _ _ _ _ _ _ _ _ _

include hfr in
lemma runs_ok_mono (L : List ℕ) : ∀ s : St, (runs fr R0 GT WT BT L s).ok = true → s.ok = true := by
  induction L with
  | nil => intro s h; exact h
  | cons r L ih =>
    intro s h
    rw [runs_cons fr hfr] at h
    have := ih _ h
    unfold runOne at this
    exact runCore_ok_mono fr hfr _ _ _ _ _ _ _ _ _ _ _ this

end runs

theorem runs_sound {f : PQ → ℝ} (hf : Sym f) {ρ r : ℝ} {WT BT : Tr} (hang : AngOK WT) (hblk : BlkOK f ρ BT)
    (fr : St → Bool) (hfr : ∀ s, fr s = true)
    {R0 : ℕ} (hR : R0 ≤ 60 * 2 ^ 40) (hR1 : 1 ≤ R0)
    (hr : 0 < r) (hr2 : r ≤ 2 * ((R0 : ℝ) / 2 ^ 40))
    (hρ : |r - (R0 : ℝ) / 2 ^ 40| + (R0 : ℝ) / 2 ^ 40 * (256 * dA) ^ 2 / 8 + 1 / 2 ^ 44 ≤ ρ)
    (hint : IntervalIntegrable (fun α => f (circ r α)) volume 0 (Real.pi / 6)) (L : List ℕ) :
    ∀ s : St, (runs fr R0 GTc WT BT L s).a ≤ 65536 → (s.ok = true → Bnd f r ((R0 : ℝ) / 2 ^ 40) s) →
      (runs fr R0 GTc WT BT L s).ok = true → Bnd f r ((R0 : ℝ) / 2 ^ 40) (runs fr R0 GTc WT BT L s) := by
  induction L with
  | nil => intro s _ hB hok; exact hB hok
  | cons r' L ih =>
    intro s hres hB hok
    rw [runs_cons fr hfr] at hres hok ⊢
    have hs'a : (runOne fr R0 GTc WT BT r' s).a ≤ 65536 := le_trans (runs_a_mono fr hfr R0 GTc WT BT L _) hres
    have hs_ok : s.ok = true := by
      have := runs_ok_mono fr hfr R0 GTc WT BT L _ hok
      unfold runOne at this
      exact runCore_ok_mono fr hfr _ _ _ _ _ _ _ _ _ _ _ this
    refine ih _ hres (fun hk => ?_) hok
    exact runOne_sound hf hang hblk fr hfr hR hR1 r' hr hr2 hρ hint s hs'a (fun _ => hB hs_ok) hk

end SigmaFourteen.PartH
