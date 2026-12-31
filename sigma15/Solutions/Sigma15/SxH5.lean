import Solutions.Sigma15.SxH3
import Solutions.Sigma15.SxH4
/-!
# The strings of a bin with halved pieces
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num hiding Fmt posE endP endOK
open MeasureTheory SigmaFourteen Tile SigmaFifteen.Arcs
open SigmaFifteen.NF (Fmt)
open SigmaFifteen.Pr (Fs FineOK Fine)

/-- what the strings need of a piece: `R` is the set of its points -/
structure PbOK (P : Pb) (R : Set PQ) : Prop where
  reg : Region R
  pos : ∀ y ∈ R, 0 < y.1
  b : LawOK R id P.b
  bM : LawOK R unitPt P.bM
/-- what they need of a bin with the points `R`: its pieces with their points, and the weights -/
def BbOK (R : Set PQ) (b : Bb) : Prop := ∃ L : List (Pb × Set PQ), b.P = L.map Prod.fst ∧ (∀ x ∈ L, PbOK x.1 x.2) ∧ ∀ (n : ℕ) (a : Fin 2) (r : ℝ) (i : ℤ),
  let m := (L.map fun x => (x.1.w : ℝ) * dig (nu x.2) n (fam x.2 a r) i).sum / 2 ^ 16; let d := dig (nu R) n (fam R a r) i
  |d - m| ≤ b.ew / 2 ^ 30 ∧ |d - m| ≤ b.et / 2 ^ 30 * m ∧ |d - m| ≤ b.et / 2 ^ 30 * (1 - m)
theorem regPA_step {o : Opt} {K : Ctx} {M sg : Bool} {P : Pb} {A A' : Array ℕ} (h : regPA o K M sg P A = (A', true)) :
    ∃ B, Bx.of (if M = true then P.bM else P.b) = some B ∧ regA (o.tol.toFloat / 1000) K (65536 * 2 ^ o.dm) sg o.dm (P.w * 2 ^ o.dm) B #[] A = (A', true) := onB_step h
section
variable {F : Fmt} (hF : F.OK) {tab : ℕ} (ht : TabOK tab) {C : Cell} (hC : C.OK) {cd : Cd} (hcd : Cd.of C = some cd) {o : Opt}
include hF ht hC hcd
theorem addPA_ok (M sg : Bool) : ∀ (L : List (Pb × Set PQ)) (A A' : Array ℕ) (a : ℝ → ℤ → ℝ), (∀ x ∈ L, PbOK x.1 x.2) → GX F A a →
    addG (regPA o ⟨tab, Tb.of tab, C, cd, F.n, F.T⟩ M sg) (L.map Prod.fst) A = (A', true) →
    GX F A' fun p i => a p i + sgn sg * 2 ^ o.dm * (L.map fun x => (x.1.w : ℝ) * dN (nu x.2) F.n (if M = true then unitPt else id) (C.rr p) i).sum
  | [], A, A', a, _, hA, h => by
    have h : A = A' := congrArg Prod.fst h
    subst h
    exact hA.congr fun p _ i => by simp
  | x :: L, A, A', a, hP, hA, h => by
    rw [List.map_cons] at h
    obtain ⟨A1, h1, h⟩ := addG_step h
    obtain ⟨B, hB, h1⟩ := regPA_step h1
    have hp := hP x List.mem_cons_self
    have hl : LawOK x.2 (if M = true then unitPt else id) (if M = true then x.1.bM else x.1.b) := by
      cases M
      · exact hp.b
      · exact hp.bM
    have hm : Measurable (if M = true then unitPt else id : PQ → PQ) := by cases M; exacts [measurable_id, measurable_unitPt]
    obtain ⟨Ω, mΩ, μ, E, φ, S, hμ, hL, hS, he⟩ := hl
    obtain ⟨D, hD⟩ := DK.of hcd
    have r := regA_ok hF ht hC hD o.dm hS hB hL NoA.empty hA h1
    refine (addPA_ok M sg L A1 A' _ (fun P h => hP P (List.mem_cons_of_mem _ h)) r h).congr fun p _ i => ?_
    rw [List.map_cons, List.sum_cons, dN_law hL.meas, he, ← dN_law hm]
    push_cast
    ring

/-- **The strings of a bin** -/
theorem strBA_ok {R : Set PQ} {b : Bb} (hb : BbOK R b) {d : Bool} {X : List Fs} (h : strBA o ⟨tab, Tb.of tab, C, cd, F.n, F.T⟩ b d = some X) :
    ∃ FN, FineOK (pos C.r0 C.r1) (nu R) F.n 4096 (fun p => fam R 1 (C.rr p)) FN ∧
      ((d = false ∧ X = [FN]) ∨ (d = true ∧ ∃ FD, FineOK (pos C.r0 C.r1) (nu R) F.n 4096 (fun p => fam R 0 (C.rr p)) FD ∧ X = [FN, FD])) := by
  have hn : 0 < F.n := by have := hF.n64; omega
  have hM : 0 < 2 ^ o.dm := by positivity
  have M0 : (2 : ℝ) ^ o.dm ≠ 0 := by positivity
  obtain ⟨L, eL, hP, mx⟩ := hb
  obtain ⟨A, FN, h1, h2, h⟩ := binG_step h
  rw [eL] at h1 h
  have g1 := addPA_ok hF ht hC hcd false true L _ _ _ hP (specZero F hF) h1
  have e1 : ∀ p i, sgn true * (0 + sgn true * 2 ^ o.dm * (L.map fun x => (x.1.w : ℝ) * dN (nu x.2) F.n (if false = true then unitPt else id) (C.rr p) i).sum) / (2 ^ 16 * ((2 ^ o.dm : ℕ) : ℝ)) =
      (L.map fun x => (x.1.w : ℝ) * dig (nu x.2) F.n (fam x.2 1 (C.rr p)) i).sum / 2 ^ 16 := fun p i => by
    have : (L.map fun x => (x.1.w : ℝ) * dig (nu x.2) F.n (fam x.2 1 (C.rr p)) i) = L.map fun x => (x.1.w : ℝ) * dN (nu x.2) F.n (if false = true then unitPt else id) (C.rr p) i :=
      List.map_congr_left fun x h => by rw [dN_fam (hP x h).reg]; rfl
    rw [this]
    simp only [sgn, if_true, one_mul, zero_add]
    push_cast
    field_simp
  have k1 : FineOK (pos C.r0 C.r1) (nu R) F.n 4096 (fun p => fam R 1 (C.rr p)) FN := fun p hp => by
    obtain ⟨A0, N, E, G⟩ := g1
    have m := mx F.n 1 (C.rr p)
    exact finM_ok hF E hM G h2 hp.1 (fun i => by rw [e1]; exact (m i).1) (fun i => by rw [e1]; exact (m i).2.1) (fun i => by rw [e1]; exact (m i).2.2)
  refine ⟨FN, k1, h.imp id fun h => ?_⟩
  obtain ⟨hd, A2, FD, h3, h4, h⟩ := h
  refine ⟨hd, FD, fun p hp => ?_, h⟩
  have g2 := addPA_ok hF ht hC hcd true false L _ _ _ hP g1 h3
  obtain ⟨A0, N, E, G⟩ := g2
  have m := mx F.n 0 (C.rr p)
  have e2 : ∀ i, sgn false * (0 + sgn true * 2 ^ o.dm * (L.map fun x => (x.1.w : ℝ) * dN (nu x.2) F.n (if false = true then unitPt else id) (C.rr p) i).sum +
      sgn false * 2 ^ o.dm * (L.map fun x => (x.1.w : ℝ) * dN (nu x.2) F.n (if true = true then unitPt else id) (C.rr p) i).sum) / (2 ^ 16 * ((2 ^ o.dm : ℕ) : ℝ)) =
      (L.map fun x => (x.1.w : ℝ) * dig (nu x.2) F.n (fam x.2 0 (C.rr p)) i).sum / 2 ^ 16 := fun i => by
    have : (L.map fun x => (x.1.w : ℝ) * dig (nu x.2) F.n (fam x.2 0 (C.rr p)) i) =
        L.map fun x => (x.1.w : ℝ) * dN (nu x.2) F.n unitPt (C.rr p) i - (x.1.w : ℝ) * dN (nu x.2) F.n id (C.rr p) i :=
      List.map_congr_left fun x h => by rw [dD_fam (hP x h).reg (hP x h).pos hn (r := C.rr p) hp.2]; ring
    have sub : ∀ (f g : Pb × Set PQ → ℝ) (L : List (Pb × Set PQ)), (L.map fun P => f P - g P).sum = (L.map f).sum - (L.map g).sum := fun f g L => by
      induction L with
      | nil => simp
      | cons P L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [this, sub]
    simp only [sgn, if_true, if_false, Bool.false_eq_true]
    push_cast
    field_simp
    ring
  exact finM_ok hF E hM G h4 hp.1 (fun i => by rw [e2]; exact (m i).1) (fun i => by rw [e2]; exact (m i).2.1) (fun i => by rw [e2]; exact (m i).2.2)

/-- all bins; `RR` the points of the bins -/
theorem strBsA_ok {RR : ℕ × ℕ → Set PQ} : ∀ (L : List (Bb × Bool)) (Y : List Fs), (∀ b ∈ L, BbOK (RR b.1.k) b.1) → strBsA o ⟨tab, Tb.of tab, C, cd, F.n, F.T⟩ L = some Y →
    List.Forall₂ (fun k f => FineOK (pos C.r0 C.r1) (nu (RR k.1)) F.n 4096 (fun p => fam (RR k.1) k.2 (C.rr p)) f) (keysB L) Y
  | [], Y, _, h => by
    simp only [strBsA, Option.some.injEq] at h
    subst h; exact List.Forall₂.nil
  | b :: L, Y, hL, h => by
    simp only [strBsA] at h
    split at h
    · exact absurd h (by simp)
    rename_i X h1
    split at h
    · exact absurd h (by simp)
    rename_i Y' h2
    obtain rfl := Option.some.inj h
    have ih := strBsA_ok L Y' (fun b h => hL b (List.mem_cons_of_mem _ h)) h2
    obtain ⟨FN, k1, k⟩ := strBA_ok hF ht hC hcd (hL b List.mem_cons_self) h1
    simp only [keysB]
    refine List.rel_append ?_ ih
    rcases k with ⟨hd, rfl⟩ | ⟨hd, FD, k2, rfl⟩ <;> rw [hd]
    · exact List.Forall₂.cons k1 List.Forall₂.nil
    · exact List.Forall₂.cons k1 (List.Forall₂.cons k2 List.Forall₂.nil)
end

/-- the strings of a cell are right for the bins `B` with the points `RR` -/
def StrsOK (RR : ℕ × ℕ → Set PQ) (n : ℕ) (C : Cell) (B : List (Bb × Bool)) (Y : List Fs) : Prop :=
  List.Forall₂ (fun k f => FineOK (pos C.r0 C.r1) (nu (RR k.1)) n 4096 (fun p => fam (RR k.1) k.2 (C.rr p)) f) (keysB B) Y
/-- **All strings of a cell**, halved pieces -/
theorem strCA_ok {tab : ℕ} (ht : TabOK tab) {C : Cell} (hC : C.OK) {o : Opt} {RR : ℕ × ℕ → Set PQ} {n : ℕ} {L : List (Bb × Bool)} (hL : ∀ b ∈ L, BbOK (RR b.1.k) b.1) {Y : Array Fs}
    (h : strCA o tab (Tb.of tab) n C L = some Y) : StrsOK RR n C L Y.toList := by
  unfold strCA at h
  split_ifs at h with hn
  · split at h
    · rename_i cd hcd
      obtain ⟨Z, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact strBsA_ok (F := ⟨n, TU / n⟩) ⟨hn.1, hn.2.1, hn.2.2.trans TU_eq_nf⟩ ht hC hcd L Z hL h1
    · exact absurd h (by simp)
#print axioms strCA_ok
end SigmaFifteen.Sx
