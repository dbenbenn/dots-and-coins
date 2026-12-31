import Solutions.Sigma15.SxE2
import Solutions.Sigma15.NumColG
/-!
# The string program: the strings of a cell of distances
-/
set_option autoImplicit false
namespace SigmaFifteen.Sx
def toPb (P : Num.Pc) : Pb := ⟨P.b, P.bM, P.w⟩
def toBb (b : Num.BinC) : Bb := ⟨(b.l, b.j), b.P.map toPb, b.ew, b.et⟩
def toB (L : List (Num.BinC × Bool)) : List (Bb × Bool) := L.map fun b => (toBb b.1, b.2)

noncomputable section
open SigmaFifteen.Num hiding Fmt posE endP endOK
open MeasureTheory SigmaFourteen Tile
open SigmaFifteen.NF (Fmt)
open SigmaFifteen.Pr (Fs FineOK Fine)

theorem addG_step {f : Pb → Array ℕ → Array ℕ × Bool} {P : Pb} {L : List Pb} {A A' : Array ℕ} (h : addG f (P :: L) A = (A', true)) : ∃ A1, f P A = (A1, true) ∧ addG f L A1 = (A', true) := by
  rw [addG] at h
  split at h
  · rename_i A1 h1; exact ⟨A1, h1, h⟩
  · exact absurd (congrArg Prod.snd h) Bool.false_ne_true
theorem onB_step {o : Option Bx} {A A' : Array ℕ} {f : Bx → Array ℕ × Bool} (h : onB o A f = (A', true)) : ∃ B, o = some B ∧ f B = (A', true) := by
  cases o with
  | none => exact absurd (congrArg Prod.snd h) Bool.false_ne_true
  | some B => exact ⟨B, rfl, h⟩
theorem regP_step {K : Ctx} {M sg : Bool} {P : Pb} {A A' : Array ℕ} (h : regP K M sg P A = (A', true)) :
    ∃ B, Bx.of (if M = true then P.bM else P.b) = some B ∧ reg K.tab K.tb K.cd (Bd.of B K.C) K.n K.T P.w sg (TU / 64) A = (A', true) := onB_step h
theorem binG_step {f g : Array ℕ → Array ℕ × Bool} {fn fd : Array ℕ → Fs × Bool} {d : Bool} {Z : Array ℕ} {X : List Fs} (h : binG f g fn fd d Z = some X) :
    ∃ A FN, f Z = (A, true) ∧ fn A = (FN, true) ∧ ((d = false ∧ X = [FN]) ∨ (d = true ∧ ∃ A2 FD, g A = (A2, true) ∧ fd A2 = (FD, true) ∧ X = [FN, FD])) := by
  unfold binG at h
  split at h
  · exact absurd h (by simp)
  rename_i A h1
  split at h
  · exact absurd h (by simp)
  rename_i FN h2
  refine ⟨A, FN, h1, h2, ?_⟩
  cases d with
  | false => rw [if_neg Bool.false_ne_true] at h; exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  | true =>
    rw [if_pos rfl] at h
    split at h
    · exact absurd h (by simp)
    rename_i A2 h3
    split at h
    · exact absurd h (by simp)
    rename_i FD h4
    exact Or.inr ⟨rfl, A2, FD, h3, h4, (Option.some.inj h).symm⟩

section
variable (hRec : SpecRec) {F : Fmt} (hF : F.OK) {tab : ℕ} (ht : TabOK tab) {C : Cell} (hC : C.OK) {cd : Cd} (hcd : Cd.of C = some cd)
include hRec hF ht hC hcd
theorem addP_ok {ld : ℕ} (M sg : Bool) : ∀ (L : List Pc) (A A' : Array ℕ) (a : ℝ → ℤ → ℝ), (∀ P ∈ L, P.chk tab ld = true) → GX F A a →
    addG (regP ⟨tab, Tb.of tab, C, cd, F.n, F.T⟩ M sg) (L.map toPb) A = (A', true) →
    GX F A' fun p i => a p i + sgn sg * (L.map fun P => (P.w : ℝ) * dN (nu (P.R ld)) F.n (if M = true then unitPt else id) (C.rr p) i).sum
  | [], A, A', a, _, hA, h => by
    have h : A = A' := congrArg Prod.fst h
    subst h
    exact hA.congr fun p _ i => by simp
  | P :: L, A, A', a, hP, hA, h => by
    rw [List.map_cons] at h
    obtain ⟨A1, h1, h⟩ := addG_step h
    obtain ⟨B, hB, h1⟩ := regP_step h1
    have hp := hP P List.mem_cons_self
    have hl : LawOK (P.R ld) (if M = true then unitPt else id) (if M = true then (toPb P).bM else (toPb P).b) := by
      cases M
      · exact (pc_ok ht hp).2.2.2.1
      · exact (pc_ok ht hp).2.2.2.2
    have hm : Measurable (if M = true then unitPt else id : PQ → PQ) := by cases M; exacts [measurable_id, measurable_unitPt]
    have r := reg_ok hRec hF ht hC hcd hm hl hB hA h1
    refine (addP_ok M sg L A1 A' _ (fun P h => hP P (List.mem_cons_of_mem _ h)) r h).congr fun p _ i => ?_
    rw [List.map_cons, List.sum_cons]
    show _ + sgn sg * (P.w : ℝ) * _ + _ = _
    ring

/-- **The strings of a bin** -/
theorem strB_ok {ld : ℕ} {R : Set PQ} {b : BinC} (hc : ColOK R ld b.P b.ew b.et) (hP : ∀ P ∈ b.P, P.chk tab ld = true) {d : Bool} {X : List Fs}
    (h : strB ⟨tab, Tb.of tab, C, cd, F.n, F.T⟩ (toBb b) d = some X) :
    ∃ FN, FineOK (pos C.r0 C.r1) (nu R) F.n 4096 (fun p => fam R 1 (C.rr p)) FN ∧
      ((d = false ∧ X = [FN]) ∨ (d = true ∧ ∃ FD, FineOK (pos C.r0 C.r1) (nu R) F.n 4096 (fun p => fam R 0 (C.rr p)) FD ∧ X = [FN, FD])) := by
  have hn : 0 < F.n := by have := hF.n64; omega
  obtain ⟨A, FN, h1, h2, h⟩ := binG_step h
  have g1 := addP_ok hRec hF ht hC hcd false true b.P _ _ _ hP (specZero F hF) h1
  have e1 : ∀ p i, sgn true * (0 + sgn true * (b.P.map fun P => (P.w : ℝ) * dN (nu (P.R ld)) F.n (if false = true then unitPt else id) (C.rr p) i).sum) / 2 ^ 16 =
      (b.P.map fun P => (P.w : ℝ) * dig (nu (P.R ld)) F.n (fam (P.R ld) 1 (C.rr p)) i).sum / 2 ^ 16 := fun p i => by
    simp only [sgn, if_true, one_mul, zero_add]
    congr 2
    exact List.map_congr_left fun P h => by rw [dN_fam (pc_ok ht (hP P h)).1]; rfl
  have k1 : FineOK (pos C.r0 C.r1) (nu R) F.n 4096 (fun p => fam R 1 (C.rr p)) FN := fun p hp => by
    obtain ⟨A0, N, E, G⟩ := g1
    have m := mix_fam ht hc hP F.n 1 (C.rr p)
    exact fin_ok' hF E G h2 hp.1 (fun i => by rw [e1]; exact (m i).1) (fun i => by rw [e1]; exact (m i).2.1) (fun i => by rw [e1]; exact (m i).2.2)
  refine ⟨FN, k1, h.imp id fun h => ?_⟩
  obtain ⟨hd, A2, FD, h3, h4, h⟩ := h
  refine ⟨hd, FD, fun p hp => ?_, h⟩
  · have g2 := addP_ok hRec hF ht hC hcd true false b.P _ _ _ hP g1 h3
    obtain ⟨A0, N, E, G⟩ := g2
    have m := mix_fam ht hc hP F.n 0 (C.rr p)
    have e2 : ∀ i, sgn false * (0 + sgn true * (b.P.map fun P => (P.w : ℝ) * dN (nu (P.R ld)) F.n (if false = true then unitPt else id) (C.rr p) i).sum +
        sgn false * (b.P.map fun P => (P.w : ℝ) * dN (nu (P.R ld)) F.n (if true = true then unitPt else id) (C.rr p) i).sum) / 2 ^ 16 =
        (b.P.map fun P => (P.w : ℝ) * dig (nu (P.R ld)) F.n (fam (P.R ld) 0 (C.rr p)) i).sum / 2 ^ 16 := fun i => by
      have : (b.P.map fun P => (P.w : ℝ) * dig (nu (P.R ld)) F.n (fam (P.R ld) 0 (C.rr p)) i) =
          b.P.map fun P => (P.w : ℝ) * dN (nu (P.R ld)) F.n unitPt (C.rr p) i - (P.w : ℝ) * dN (nu (P.R ld)) F.n id (C.rr p) i :=
        List.map_congr_left fun P h => by rw [dD_fam (pc_ok ht (hP P h)).1 (pc_pos ht (hP P h)) hn (r := C.rr p) hp.2]; ring
      have sub : ∀ (f g : Pc → ℝ) (L : List Pc), (L.map fun P => f P - g P).sum = (L.map f).sum - (L.map g).sum := fun f g L => by
        induction L with
        | nil => simp
        | cons P L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [this, sub]
      simp only [sgn, if_true, if_false, Bool.false_eq_true]
      ring
    exact fin_ok' hF E G h4 hp.1 (fun i => by rw [e2]; exact (m i).1) (fun i => by rw [e2]; exact (m i).2.1) (fun i => by rw [e2]; exact (m i).2.2)

/-- all bins -/
theorem strBs_ok {g : GridD} : ∀ (L : List (BinC × Bool)) (Y : List Fs), (∀ b ∈ L, b.1.chk tab g = true) → strBs ⟨tab, Tb.of tab, C, cd, F.n, F.T⟩ (toB L) = some Y →
    List.Forall₂ (fun k f => FineOK (pos C.r0 C.r1) (nu (g.R k.1)) F.n 4096 (fun p => fam (g.R k.1) k.2 (C.rr p)) f) (keysB (toB L)) Y
  | [], Y, _, h => by
    simp only [toB, List.map_nil, strBs, Option.some.injEq] at h
    subst h; exact List.Forall₂.nil
  | b :: L, Y, hL, h => by
    have hb := hL b List.mem_cons_self
    simp only [toB, List.map_cons, strBs] at h
    split at h
    · exact absurd h (by simp)
    rename_i X h1
    split at h
    · exact absurd h (by simp)
    rename_i Y' h2
    obtain rfl := Option.some.inj h
    have ih := strBs_ok L Y' (fun b h => hL b (List.mem_cons_of_mem _ h)) h2
    have hc := (BinC.ok ht hb).1
    have eR : binR (g.w * b.1.j) (g.w * (b.1.j + 1)) (4096 * (g.ld + b.1.l)) (4096 * (g.ld + b.1.l + 1)) (4096 * g.ld) = g.R (b.1.l, b.1.j) := by
      rw [GridD.R]; exact binR_smul _ _ _ _ _ (by norm_num)
    rw [eR] at hc
    obtain ⟨FN, k1, k⟩ := strB_ok hRec hF ht hC hcd hc (BinC.pcs hb) h1
    simp only [toB, List.map_cons, keysB]
    refine List.rel_append ?_ ih
    rcases k with ⟨hd, rfl⟩ | ⟨hd, FD, k2, rfl⟩ <;> rw [hd]
    · exact List.Forall₂.cons k1 List.Forall₂.nil
    · exact List.Forall₂.cons k1 (List.Forall₂.cons k2 List.Forall₂.nil)
end

/-- **All strings of a cell** -/
theorem strC_ok (hRec : SpecRec) {tab : ℕ} (ht : TabOK tab) {C : Cell} (hC : C.OK) {g : GridD} {n : ℕ} {L : List (BinC × Bool)} (hL : ∀ b ∈ L, b.1.chk tab g = true) {Y : Array Fs}
    (h : strC tab (Tb.of tab) n C (toB L) = some Y) :
    List.Forall₂ (fun k f => FineOK (pos C.r0 C.r1) (nu (g.R k.1)) n 4096 (fun p => fam (g.R k.1) k.2 (C.rr p)) f) (keysB (toB L)) Y.toList := by
  unfold strC at h
  split_ifs at h with hn
  · split at h
    · rename_i cd hcd
      obtain ⟨Z, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact strBs_ok hRec (F := ⟨n, TU / n⟩) ⟨hn.1, hn.2.1, hn.2.2.trans TU_eq_nf⟩ ht hC hcd L Z hL h1
    · exact absurd h (by simp)
#print axioms strC_ok
end
end SigmaFifteen.Sx
