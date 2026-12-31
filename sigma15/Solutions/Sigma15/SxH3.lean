import Solutions.Sigma15.SxH2
import Solutions.Sigma15.SxE3
import Solutions.Sigma15.SxC6
import Solutions.Sigma15.SxTanQ
/-!
# A piece, halved inside the program: its records
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num hiding Fmt posE endP endOK
open SigmaFifteen.Num.Rg (Yof)
open MeasureTheory SigmaFourteen Tile Arcs
open SigmaFifteen.NF (Fmt)

/-- the record of a disk without an arc -/
def Rz : Rc := ⟨0, 0, 0, 0, 0, En.bad, En.bad, tan0⟩
theorem Rz_ok {F : Fmt} {C : Cell} {S : Set (PQ × ℝ × ℝ)} {idx : ℕ} (h : ∀ η ∈ Yof S, ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ α, 0 < GG (C.rr p) α (ptL idx) η) : RcOK F C S idx Rz :=
  ⟨fun _ => h, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd h (by simp [Rz]), fun h => absurd h (by simp [Rz])⟩
/-- refused, or the same -/
def Rl (x y : Rc) : Prop := x.kind = 9 ∨ x = y
theorem Rl.rfl' (x : Rc) : Rl x x := Or.inr rfl
theorem Rl.ite {p : Prop} [Decidable p] {x x' y y' : Rc} (h : Rl x x') (h' : Rl y y') : Rl (if p then x else y) (if p then x' else y') := by
  split_ifs; exacts [h, h']
theorem Rl.bad {p : Prop} [Decidable p] {x x' : Rc} : Rl (if p then x else Rc.bad) (if p then x else x') := by
  split_ifs; exacts [Or.inr rfl, Or.inl rfl]
theorem tanRecQ_or (tab : ℕ) (b : Box) (C : Cell) (idx a : ℕ) (t : Tan) : Rl (tanRecQ t) (tanRec tab b C idx a t) := Rl.bad
set_option maxRecDepth 20000 in
/-- a record without the search is refused or that of `rec1` -/
theorem rec1Q_or (tab : ℕ) (tb : Tb) (c : Ce) (bd : Bd) (d : Di) (Tq : ℕ) (h : ∀ a, Rl (tanCR tb c bd.B d.D a) (tanRec tab bd.B.b c.C d.idx a (tan tab bd.B.b c.C d.idx a))) : Rl (rec1Q tb c bd d Tq) (rec1 tab tb c bd d Tq) := by
  unfold rec1Q rec1
  refine Rl.ite (Rl.rfl' _) ?_
  refine Rl.ite (h _) ?_
  refine Rl.ite (h _) ?_
  exact Rl.ite (Rl.rfl' _) (h _)
theorem tanCR_aux (tb : Tb) (cc : Ce) (B : Bx) (D : Dk) (a : ℕ) (t : Tan) (h : ∀ c s, tb.c[a % 3072]? = some c → tb.s[a % 3072]? = some s → tanC cc B D c s a = t) (tab : ℕ) (b : Box) (C : Cell) (idx : ℕ) :
    Rl (tanCR tb cc B D a) (tanRec tab b C idx a t) := by
  unfold tanCR
  generalize tb.c[a % 3072]? = x at h ⊢; generalize tb.s[a % 3072]? = y at h ⊢
  cases x with
  | none => exact Or.inl rfl
  | some c => cases y with
    | none => exact Or.inl rfl
    | some s => dsimp only; rw [h c s rfl rfl]; exact tanRecQ_or _ _ _ _ _ _
theorem tanCR_or {tab : ℕ} {b : Box} {B : Bx} {C : Cell} {cc : Ce} {S : Set (PQ × ℝ × ℝ)} {idx : ℕ} {D : Dk} (hS : S.Nonempty) (ht : TabOK tab) (hb : b.OKS S) (hB : Bx.of b = some B) (hC : C.OK)
    (hc : Ce.of C = some cc) (hi : idx < 16384) (ha : annIn C idx = true) (hD : Dk.of idx = some D) (a : ℕ) :
    Rl (tanCR (Tb.of tab) cc B D a) (tanRec tab b C idx a (tan tab b C idx a)) :=
  tanCR_aux _ _ _ _ _ _ (fun _ _ h1 h2 => tanC_eq hS ht hb hB hC hc hi ha hD h1 h2) _ _ _ _

/-- the program's list of disks `L` for the cell -/
structure DK (C : Cell) (cd : Cd) (L : List ℕ) : Prop where
  ce : Ce.of C = some cd.C
  sz : cd.ds.size = L.length
  dk : ∀ k (h : k < cd.ds.size) (h' : k < L.length), L[k] < 16384 ∧ annIn C L[k] = true ∧ mkDi L L[k] = some cd.ds[k]
  nx : CellOK C L (nbK cd)
theorem DK.of {C : Cell} {cd : Cd} (hcd : Cd.of C = some cd) : ∃ L, DK C cd L := by
  obtain ⟨c1, c2, c3, c4⟩ := specCell C cd hcd
  generalize disks C = L at c2 c3 c4
  refine ⟨L, c1, c2, fun k hk hk' => ?_, c4⟩
  obtain ⟨idx, i1, i2⟩ := c3 k cd.ds[k] (Array.getElem?_eq_getElem hk)
  rw [List.getElem?_eq_getElem hk'] at i1
  obtain rfl := Option.some.inj i1
  have m := c4.mem _ (List.getElem_mem hk')
  exact ⟨m.1, m.2, i2⟩

/-- the records `R` are right for the points of `S`, or refused -/
def RsOK (F : Fmt) (C : Cell) (L : List ℕ) (S : Set (PQ × ℝ × ℝ)) (R : Array Rc) : Prop := R.size = L.length ∧ ∀ k (h : k < L.length), R[k]!.kind = 9 ∨ RcOK F C S L[k] R[k]!
/-- the disks marked by `P` have no arc -/
def NoA (C : Cell) (L : List ℕ) (S : Set (PQ × ℝ × ℝ)) (P : Array Rc) : Prop :=
  ∀ k (h : k < L.length), (P.getD k Rc.bad).kind = 0 → ∀ η ∈ Yof S, ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ α, 0 < GG (C.rr p) α (ptL L[k]) η
theorem getD_eq {R : Array Rc} {k : ℕ} (hk : k < R.size) : R.getD k Rc.bad = R[k]! := by
  rw [getElem!_pos R k hk, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk]; rfl
section
variable {F : Fmt} {C : Cell} {L : List ℕ} {S S' : Set (PQ × ℝ × ℝ)}
theorem NoA.empty : NoA C L S #[] := fun k _ h => by simp [Rc.bad] at h
theorem NoA.mono {P : Array Rc} (h : NoA C L S P) (hS : Yof S' ⊆ Yof S) : NoA C L S' P := fun k hk e η hη => h k hk e η (hS hη)
theorem RsOK.noA {R : Array Rc} (h : RsOK F C L S R) (hS : Yof S' ⊆ Yof S) : NoA C L S' R := fun k hk e η hη => by
  rw [getD_eq (by rw [h.1]; exact hk)] at e
  rcases h.2 k hk with h | h
  · rw [h] at e; exact absurd e (by norm_num)
  · exact h.zero e η (hS hη)
variable (hF : F.OK) {tab : ℕ} (ht : TabOK tab) (hC : C.OK) {cd : Cd} (hD : DK C cd L) {b : Box} (hb : b.OKS S) {B : Bx} (hB : Bx.of b = some B)
include hF ht hC hD hb hB
theorem recsQ_ok (hS : S.Nonempty) {P : Array Rc} (hP : NoA C L S P) : RsOK F C L S (recsQ ⟨tab, Tb.of tab, C, cd, F.n, F.T⟩ (Bd.of B C) P) := by
  refine ⟨by unfold recsQ; rw [Array.size_ofFn]; exact hD.sz, fun k hk => ?_⟩
  have hk0 : k < cd.ds.size := by rw [hD.sz]; exact hk
  obtain ⟨e2, e3, e4⟩ := hD.dk k hk0 hk
  have e : (recsQ ⟨tab, Tb.of tab, C, cd, F.n, F.T⟩ (Bd.of B C) P)[k]! = if (P.getD k Rc.bad).kind = 0 then Rz else rec1Q (Tb.of tab) cd.C (Bd.of B C) cd.ds[k] (TU / 64) := by
    unfold recsQ; rw [getElem!_pos _ k (by rw [Array.size_ofFn]; exact hk0), Array.getElem_ofFn]; rfl
  rw [e]
  split_ifs with h
  · exact Or.inr (Rz_ok (hP k hk h))
  · have hT : ∀ a, Rl (tanCR (Tb.of tab) cd.C (Bd.of B C).B cd.ds[k].D a) (tanRec tab (Bd.of B C).B.b cd.C.C cd.ds[k].idx a (tan tab (Bd.of B C).B.b cd.C.C cd.ds[k].idx a)) := fun a => by
      obtain ⟨m1, m2⟩ := mkDi_ok e4
      rw [show (Bd.of B C).B = B from rfl, Bx_b hB, Ce_C hD.ce, m2]
      exact tanCR_or hS ht hb hB hC hD.ce e2 e3 m1 a
    rcases rec1Q_or tab (Tb.of tab) cd.C (Bd.of B C) cd.ds[k] (TU / 64) hT with h | h
    · exact Or.inl h
    · rw [h]; exact specRec F hF tab b B C cd.C S _ L cd.ds[k] (Bd.of B C) (TU / 64) ht hb hB rfl hC hD.ce e2 e3 e4
theorem crudeH_ok {k : ℕ} (hk : k < cd.ds.size) (hk' : k < L.length) : (crudeH tab cd.C (Bd.of B C) cd.ds[k]).kind = 9 ∨ RcOK F C S L[k] (crudeH tab cd.C (Bd.of B C) cd.ds[k]) := by
  obtain ⟨e2, e3, e4⟩ := hD.dk k hk hk'
  have ed := (mkDi_ok e4).2; have eC := Ce_C hD.ce; have eb : (Bd.of B C).B.b = b := Bx_b hB
  have c1 := fun ol il ir or' inn => cruRec_ok (F := F) (S := S) hF ht hb hC e2 e3 ol il ir or' inn
  have c2 := fun a => crude_ok (F := F) (S := S) hF ht hb hC e2 e3 a
  generalize cd.ds[k] = d at *
  generalize L[k] = i at *
  subst ed
  generalize Bd.of B C = bd at *
  subst eb
  unfold crudeH
  rw [eC]
  exact ite_P (P := fun r => r.kind = 9 ∨ RcOK F C S d.idx r) (fun _ => c1 _ _ _ _ _) fun _ => ite_P (P := fun r => r.kind = 9 ∨ RcOK F C S d.idx r) (fun _ => c1 _ _ _ _ _) fun _ => c2 _
theorem recs2_ok {R : Array Rc} (hR : RsOK F C L S R) : RsOK F C L S (recs2 ⟨tab, Tb.of tab, C, cd, F.n, F.T⟩ (Bd.of B C) R) := by
  unfold recs2
  split_ifs with h9
  · refine ⟨by rw [Array.size_ofFn]; exact hD.sz, fun k hk => ?_⟩
    have hk0 : k < cd.ds.size := by rw [hD.sz]; exact hk
    have e : ∀ f : Fin cd.ds.size → Rc, (Array.ofFn f)[k]! = f ⟨k, hk0⟩ := fun f => by rw [getElem!_pos _ k (by rw [Array.size_ofFn]; exact hk0), Array.getElem_ofFn]
    rw [e]
    dsimp only
    rw [getD_eq (by rw [hR.1]; exact hk)]
    exact ite_P (P := fun r => r.kind = 9 ∨ RcOK F C S L[k] r) (fun _ => crudeH_ok hF ht hC hD hb hB hk0 hk) fun _ => hR.2 k hk
  · exact hR
omit hF ht hC hD hb hB in
theorem law_ne {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {φ : Ω → ℝ × ℝ} (hL : Law μ S E φ) : S.Nonempty :=
  let ⟨_, h⟩ := hL.mem.exists; ⟨_, h⟩
/-- the region of a box without halving -/
theorem leaf_ok {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [hμ : IsProbabilityMeasure μ] {E : Ω → PQ} {φ : Ω → ℝ × ℝ} (hL : Law μ S E φ) {R : Array Rc} (hR : RsOK F C L S R) {w : ℕ} {σ : Bool}
    {X X' : Array ℕ} {a : ℝ → ℤ → ℝ} (hX : GX F X a) (h : regW F.n F.T w σ (nbK cd) (recs2 ⟨tab, Tb.of tab, C, cd, F.n, F.T⟩ (Bd.of B C) R) X = (X', true)) :
    GX F X' fun p i => a p i + sgn σ * w * dN μ F.n E (C.rr p) i := by
  have hR := recs2_ok hF ht hC hD hb hB hR
  rcases regW_cases h with h | h
  · subst h
    have := dN_unit μ F.n E
    exact hX.halfs hF fun p i => this (C.rr p) i
  generalize recs2 _ _ _ = R' at hR h
  obtain rfl : X' = (region F.n F.T w σ (nbK cd) R' X).1 := (congrArg Prod.fst h).symm
  exact specRegion.{0} specArr F hF b C S Ω mΩ μ hμ E φ L _ R' X a w σ hb hL hC hD.nx hR.1 hR.2 hX (congrArg Prod.snd h)
end

/-- **A piece, halved up to `fuel` times** -/
theorem regA_ok {F : Fmt} (hF : F.OK) {tab : ℕ} (ht : TabOK tab) {C : Cell} (hC : C.OK) {cd : Cd} {L : List ℕ} (hD : DK C cd L) {tol : Float} {W : ℕ} {σ : Bool} {Ω : Type} [mΩ : MeasurableSpace Ω] {E : Ω → PQ} :
    ∀ (fuel : ℕ) {μ : Measure Ω} [hμ : IsProbabilityMeasure μ] {φ : Ω → ℝ × ℝ} {S : Set (PQ × ℝ × ℝ)} {b : Box} {B : Bx} {w : ℕ} {P : Array Rc} {X X' : Array ℕ} {a : ℝ → ℤ → ℝ},
    b.OKS S → Bx.of b = some B → Law μ S E φ → NoA C L S P → GX F X a → regA tol ⟨tab, Tb.of tab, C, cd, F.n, F.T⟩ W σ fuel w B P X = (X', true) →
    GX F X' fun p i => a p i + sgn σ * w * dN μ F.n E (C.rr p) i := by
  intro fuel
  induction fuel with
  | zero =>
    intro μ hμ φ S b B w P X X' a hb hB hL hP hX h
    rw [regA] at h
    exact leaf_ok hF ht hC hD hb hB hL (recsQ_ok hF ht hC hD hb hB (law_ne hL) hP) hX h
  | succ fuel ih =>
    intro μ hμ φ S b B w P X X' a hb hB hL hP hX h
    rw [regA] at h
    have hR := recsQ_ok hF ht hC hD hb hB (law_ne hL) hP
    have lf := fun hr => leaf_ok (w := w) (σ := σ) (X' := X') hF ht hC hD hb hB hL hR hX hr
    generalize recsQ _ _ _ = R at h hR lf
    -- the two halves
    have tw : w % 2 = 0 → ∀ (d : Bool) (R : Array Rc) (el : Array ℕ × Bool), (∀ e, NoA C L (HS d e S) R) →
        (el = (X', true) → GX F X' fun p i => a p i + sgn σ * w * dN μ F.n E (C.rr p) i) →
        (match half d false B, half d true B with
          | some B0, some B1 =>
            match regA tol ⟨tab, Tb.of tab, C, cd, F.n, F.T⟩ W σ fuel (w / 2) B0 R X with
            | (A, true) => regA tol ⟨tab, Tb.of tab, C, cd, F.n, F.T⟩ W σ fuel (w / 2) B1 R A
            | (A, false) => (A, false)
          | _, _ => el) = (X', true) → GX F X' fun p i => a p i + sgn σ * w * dN μ F.n E (C.rr p) i := by
      intro hw d R el hR hel h
      split at h
      · rename_i B0 B1 h0 h1
        obtain ⟨b0, o0, k0⟩ := half_ok hb hB h0
        obtain ⟨b1, o1, k1⟩ := half_ok hb hB h1
        have p0 := hm_prob hL.law d false; have p1 := hm_prob hL.law d true
        split at h
        · rename_i A hA
          have r0 := ih o0 k0 (hL.half d false) (hR _) hX hA
          refine (ih o1 k1 (hL.half d true) (hR _) r0 h).congr fun p _ i => ?_
          have e : (w : ℝ) = 2 * ((w / 2 : ℕ) : ℝ) := by exact_mod_cast (show w = 2 * (w / 2) by omega)
          rw [hm_dN hL.law d F.n hL.meas, e]
          ring
        · exact absurd (congrArg Prod.snd h) Bool.false_ne_true
      · exact hel h
    dsimp only at h
    split_ifs at h with hw
    · split at h
      · split at h
        · exact lf h
        · exact tw hw _ _ _ (fun _ => hR.noA HS_yof) lf h
      · refine tw hw _ _ _ (fun _ => hP.mono HS_yof) (fun h => ?_) h
        split at h
        · exact lf h
        · exact tw hw _ _ _ (fun _ => hR.noA HS_yof) lf h
    · exact lf h
#print axioms regA_ok
end SigmaFifteen.Sx
