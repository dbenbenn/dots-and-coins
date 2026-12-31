import Solutions.Sigma15.SxD1
/-!
# The loops over pairs and disks: one pair
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num hiding Fmt posE endP endOK
open SigmaFifteen.NF.Rg
open SigmaFifteen.Num.Rg (Yof Pts nb)
open MeasureTheory SigmaFourteen Arcs
open SigmaFifteen.NF (Fmt posE endP endOK)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {S : Set (PQ × ℝ × ℝ)} {φ : Ω → ℝ × ℝ} {C : Cell} {F : Fmt}

/-- the canceled ends -/
def val (F : Fmt) (C : Cell) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → PQ) (J : Finset ℕ) (g : ℕ → ℕ) (c : Array Bool) (p : ℝ) (i : ℤ) : ℝ :=
  ∑ j ∈ J, (cv c (2 * j) * dE F C μ E (g j) p i - cv c (2 * j + 1) * dB F C μ E (g j) p i)
omit [IsProbabilityMeasure μ] in
theorem val_mark {J : Finset ℕ} {g : ℕ → ℕ} {c : Array Bool} {j k K : ℕ} (hc : c.size = 2 * K) (hJ : ∀ j ∈ J, j < K) (hj : j ∈ J) (hk : k ∈ J)
    (h : free c (2 * j) (2 * k + 1) = true) (p : ℝ) (i : ℤ) :
    val F C μ E J g (mark c (2 * j) (2 * k + 1)) p i = val F C μ E J g c p i + (dE F C μ E (g j) p i - dB F C μ E (g k) p i) := by
  have a1 := hJ j hj; have a2 := hJ k hk
  unfold val
  have e : ∀ x ∈ J, cv (mark c (2 * j) (2 * k + 1)) (2 * x) * dE F C μ E (g x) p i - cv (mark c (2 * j) (2 * k + 1)) (2 * x + 1) * dB F C μ E (g x) p i =
      (cv c (2 * x) * dE F C μ E (g x) p i - cv c (2 * x + 1) * dB F C μ E (g x) p i) + ((if x = j then dE F C μ E (g x) p i else 0) - if x = k then dB F C μ E (g x) p i else 0) := fun x _ => by
    rw [cv_mark (by omega) (by omega) h (by omega), cv_mark (by omega) (by omega) h (by omega), if_neg (by omega : ¬ 2 * x = 2 * k + 1), if_neg (by omega : ¬ 2 * x + 1 = 2 * j)]
    simp only [show (2 * x = 2 * j) = (x = j) by simp, show (2 * x + 1 = 2 * k + 1) = (x = k) by simp]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' J j, Finset.sum_ite_eq' J k, if_pos hj, if_pos hk]

/-- a unit for the gap between two linear ends, both ways -/
theorem GX.gaps (hA : SpecArr) (hF : F.OK) (hL : Law μ S E φ) {ia ib : ℕ} {a b : Rc} {ga gb ha hb t t' : ℕ} (Da : RD F C S ia a ga ha) (Db : RD F C S ib b gb hb) (ka : a.kind = 1) (kb : b.kind = 1)
    (ht : t ≤ 1) (ht' : t' ≤ 1) (n1 : b.eh + t' * TU < a.sl + t * TU + TU) (n2 : a.eh + t * TU < b.sl + t' * TU + TU) (oa : a.el = a.e.lo ∧ a.eh = a.e.hi) (ob : b.sl = b.s.lo ∧ b.sh = b.s.hi)
    {X : Array ℕ} {z : ℝ → ℤ → ℝ} {w : ℕ} {σ : Bool} (h : GX F X z) :
    GX F (Sx.ugap F.n F.T w σ a.e b.s (t * TU) (t' * TU) X) (fun p i => z p i + sgn σ * w * (dg μ F.n (fun ω => max (gs' F C gb t' p (E ω)) (ge' F C ga t p (E ω))) i - dg μ F.n (fun ω => ge' F C ga t p (E ω)) i)) ∧
    GX F (Sx.ugap F.n F.T w σ b.s a.e (t' * TU) (t * TU) X) (fun p i => z p i + sgn σ * w * (dg μ F.n (fun ω => max (gs' F C gb t' p (E ω)) (ge' F C ga t p (E ω))) i - dg μ F.n (fun ω => gs' F C gb t' p (E ω)) i)) := by
  rw [TU_eq_nf] at n1 n2 ⊢
  obtain ⟨La, _, _, -, ea⟩ := Da.lin ka
  obtain ⟨Lb, _, _, eb, -⟩ := Db.lin kb
  obtain ⟨g1, g2⟩ := two_gaps hL hF Da.gr Db.gr La Lb ht ht' (by rw [Db.eh, Da.sl]; exact n1) (by rw [Da.eh, Db.sl]; exact n2) (NF.good_zero hF)
  rw [Da.el, Da.eh, Db.sl, Db.sh, oa.1, oa.2, ob.1, ob.2] at g1 g2
  constructor
  · exact (GX.op ((hA F hF w σ true).2.2.2.2 _ _ _ _ _ _ _ _ ea eb) g1 h).congr fun p _ i => by rw [zero_add]
  · exact (GX.op ((hA F hF w σ true).2.2.2.2 _ _ _ _ _ _ _ _ eb ea) g2 h).congr fun p _ i => by rw [zero_add]

/-- what is known about a pair after its step -/
structure PU (F : Fmt) (C : Cell) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → PQ) (S : Set (PQ × ℝ × ℝ)) (J : Finset ℕ) (g : ℕ → ℕ) (w : ℕ) (σ : Bool) (ea eb t t' : ℕ)
    (c : Array Bool) (A : Array ℕ) (ok : Bool) (s : Pst) : Prop where
  ok : ok = true
  size : s.c.size = c.size
  pf : PairF C (Yof S) ea eb t t'
  good : ∀ z L : ℝ → ℤ → ℝ, GX F A (fun p i => z p i + sgn σ * w * (L p i - val F C μ E J g c p i)) →
    GX F s.A (fun p i => z p i + sgn σ * w * (L p i + LS F C μ E ea eb t t' p i - val F C μ E J g s.c p i))

theorem pairU_ok (hA : SpecArr) (hF : F.OK) (hL : Law μ S E φ) (hR : Pts μ E (Yof S)) {J : Finset ℕ} {g h : ℕ → ℕ} {R : Array Rc} {ix : ℕ → ℕ} {K : ℕ} (hJ : ∀ j ∈ J, j < K)
    (hD : ∀ j ∈ J, RD F C S (ix j) R[j]! (g j) (h j)) (hr : ∀ j ∈ J, RcOK F C S (ix j) R[j]!) (h0 : ∀ j ∈ J, R[j]!.kind ≠ 0) {ka kb : ℕ} (ja : ka ∈ J) (jb : kb ∈ J) {t t' : ℕ} (ht : t ≤ 1) (ht' : t' ≤ 1) (tt : t = 0 ∨ t' = 0)
    {w : ℕ} {σ : Bool} {c : Array Bool} {A : Array ℕ} {ok : Bool} (hc : c.size = 2 * K) {s : Pst} (hs : s = pairU F.n F.T w σ ka kb R[ka]! R[kb]! (t * TU) (t' * TU) c A ok) (hok : s.ok = true) :
    PU F C μ E S J g w σ (g ka) (g kb) t t' c A ok s := by
  have Da := hD ka ja; have Db := hD kb jb
  have Ra := hr ka ja; have Rb := hr kb jb
  have oa := Ra.ord (h0 ka ja); have ob := Rb.ord (h0 kb jb)
  have ga := Da.gr; have gb := Db.gr
  have M := fun {j k : ℕ} (hj : j ∈ J) (hk : k ∈ J) (h : free c (2 * j) (2 * k + 1) = true) => val_mark (F := F) (C := C) (μ := μ) (E := E) (g := g) hc hJ hj hk h
  have linE : ∀ {r : Rc} {i : ℕ}, RcOK F C S i r → r.kind = 1 → (r.sl = r.s.lo ∧ r.sh = r.s.hi) ∧ r.el = r.e.lo ∧ r.eh = r.e.hi := fun H k => by
    obtain ⟨_, _, _, _, -, -, e3, e4, e5, e6, -⟩ := H.lin k; exact ⟨⟨e3, e4⟩, e5, e6⟩
  have hn : 0 < F.n := by have := hF.n64; omega
  have sE : ∀ {g t : ℕ}, GR F C (Yof S) g → t ≤ 1 → ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i, dg μ F.n (fun ω => ge' F C g t p (E ω)) i = dE F C μ E g p i + t := fun hg ht p hp i =>
    dg_shift hn (hR.mem.mono fun ω hy => (hg.pos hF hy hp).2) ht i
  have sB : ∀ {g t : ℕ}, GR F C (Yof S) g → t ≤ 1 → ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i, dg μ F.n (fun ω => gs' F C g t p (E ω)) i = dB F C μ E g p i + t := fun hg ht p hp i =>
    dg_shift hn (hR.mem.mono fun ω hy => (hg.pos hF hy hp).1) ht i
  have T1 := fun {X z} (h : GX F X z) => GX.tr (w := w) (σ := σ) hA hF h ht ht' tt
  have T2 := fun {X z} (h : GX F X z) => GX.tr (w := w) (σ := σ) hA hF h ht' ht tt.symm
  have ea := Da.eh; have eb := Da.sl; have ec := Da.sh; have ed := Da.el
  have fa := Db.eh; have fb := Db.sl; have fc := Db.sh; have fd := Db.el
  generalize hra : R[ka]! = a at *
  generalize hrb : R[kb]! = b at *
  unfold pairU at hs
  dsimp only at hs
  split_ifs at hs with n1 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  all_goals first | (rw [hs] at hok; exact absurd hok Bool.false_ne_true) | skip
  all_goals
    rw [not_or, not_le, not_le] at n1
    have G1 : geh (g kb) + t' * NF.TU < gsl (g ka) + t * NF.TU + NF.TU := by rw [← TU_eq_nf]; omega
    have G2 : geh (g ka) + t * NF.TU < gsl (g kb) + t' * NF.TU + NF.TU := by rw [← TU_eq_nf]; omega
    have pf : PairF C (Yof S) (g ka) (g kb) t t' := ⟨⟨ht, ht'⟩, pair_near hF ga gb G1 G2⟩
    have ho : ok = true := by rw [hs] at hok; exact hok
    subst hs
  -- disjoint
  · refine ⟨ho, rfl, pf, fun z L H => H.congr fun p hp i => ?_⟩
    rw [LS_empty hR hF ga gb (by rw [← TU_eq_nf]; omega) hp i, add_zero]
  -- the end of `a` and the start of `b` cancel, no gap
  · refine ⟨ho, mark_size _ _ _, pf, fun z L H => ?_⟩
    refine (T1 H).congr fun p hp i => ?_
    rw [M ja jb c2.2, LS_can hR hF ga gb ht ht' (by rw [← TU_eq_nf]; omega) (by rw [← TU_eq_nf]; omega) (by rw [← TU_eq_nf]; omega) hp i]; ring
  · refine ⟨ho, mark_size _ _ _, pf, fun z L H => ?_⟩
    refine ((GX.gaps hA hF hL Da Db c1.1 c1.2.1 ht ht' (by omega) (by omega) (linE Ra c1.1).2 (linE Rb c1.2.1).1 (T1 H)).1).congr fun p hp i => ?_
    rw [M ja jb c2.2, LS_max hR hF ga gb (by rw [← TU_eq_nf]; omega) (by rw [← TU_eq_nf]; omega) hp i, sE ga ht p hp, sB gb ht' p hp]; ring
  · refine ⟨ho, rfl, pf, fun z L H => ?_⟩
    refine ((GX.gaps hA hF hL Da Db c1.1 c1.2.1 ht ht' (by omega) (by omega) (linE Ra c1.1).2 (linE Rb c1.2.1).1 H).2).congr fun p hp i => ?_
    rw [LS_max hR hF ga gb (by rw [← TU_eq_nf]; omega) (by rw [← TU_eq_nf]; omega) hp i]; ring
  -- the end of `b` and the start of `a`
  · refine ⟨ho, mark_size _ _ _, pf, fun z L H => ?_⟩
    refine (T2 H).congr fun p hp i => ?_
    rw [M jb ja c5.2, LS_can' hR hF ga gb ht ht' (by rw [← TU_eq_nf]; omega) (by rw [← TU_eq_nf]; omega) (by rw [← TU_eq_nf]; omega) hp i]; ring
  · refine ⟨ho, mark_size _ _ _, pf, fun z L H => ?_⟩
    refine ((GX.gaps hA hF hL Db Da c4.2.1 c4.1 ht' ht (by omega) (by omega) (linE Rb c4.2.1).2 (linE Ra c4.1).1 (T2 H)).1).congr fun p hp i => ?_
    rw [M jb ja c5.2, LS_symm, LS_max hR hF gb ga (by rw [← TU_eq_nf]; omega) (by rw [← TU_eq_nf]; omega) hp i, sE gb ht' p hp, sB ga ht p hp]; ring
  · refine ⟨ho, rfl, pf, fun z L H => ?_⟩
    refine ((GX.gaps hA hF hL Db Da c4.2.1 c4.1 ht' ht (by omega) (by omega) (linE Rb c4.2.1).2 (linE Ra c4.1).1 H).2).congr fun p hp i => ?_
    rw [LS_symm, LS_max hR hF gb ga (by rw [← TU_eq_nf]; omega) (by rw [← TU_eq_nf]; omega) hp i]; ring
  -- one arc in the other
  · refine ⟨ho, mark_size _ _ _, pf, fun z L H => H.congr fun p hp i => ?_⟩
    rw [M ja ja c7.2.2, LS_sw hR hF ga gb ht (by rw [← TU_eq_nf]; omega) (by rw [← TU_eq_nf]; omega) hp i]; ring
  · refine ⟨ho, mark_size _ _ _, pf, fun z L H => H.congr fun p hp i => ?_⟩
    rw [M jb jb c8.2.2, LS_symm, LS_sw hR hF gb ga ht' (by rw [← TU_eq_nf]; omega) (by rw [← TU_eq_nf]; omega) hp i]; ring
  -- the general case
  · refine ⟨ho, rfl, pf, fun z L H => ?_⟩
    have K1 := LS_crude (μ := μ) (E := E) hR hF ga gb ht ht' (by rw [← TU_eq_nf]; omega) (by rw [← TU_eq_nf]; omega) (NF.good_zero hF)
    rw [ea, eb, ec, ed, fa, fb, fc, fd, ← TU_eq_nf] at K1
    exact (GX.op ((hA F hF w σ true).2.2.1 _ _ _ _) K1 H).congr fun p hp i => by rw [zero_add]; ring
end SigmaFifteen.Sx
