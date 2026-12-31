import Solutions.Sigma15.SxH5
import Solutions.Sigma15.SxH6
import Solutions.Sigma15.SxE3
import Solutions.Sigma15.SxC6
import Solutions.Sigma15.SxG0
/-!
# The strings of a cell cut into parts; the old program for the same pieces
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num hiding Fmt posE endP endOK
open SigmaFifteen.Num.Rg (Yof Pts nb)
open MeasureTheory SigmaFourteen Tile SigmaFifteen.Arcs
open SigmaFifteen.NF (Fmt)
open SigmaFifteen.Pr (Fs FineOK Fine)

/-- **The weights of the pieces**: the digits of a bin from those of its pieces -/
theorem mix_famG {R : Set PQ} {RR : Pc → Set PQ} {L : List Pc} {ew et : ℕ} (hc : PcsOK R RR L ew et) (n : ℕ) (a : Fin 2) (r : ℝ) (i : ℤ) :
    let m := (L.map fun P => (P.w : ℝ) * dig (nu (RR P)) n (fam (RR P) a r) i).sum / 2 ^ 16; let d := dig (nu R) n (fam R a r) i
    |d - m| ≤ ew / 2 ^ 30 ∧ |d - m| ≤ et / 2 ^ 30 * m ∧ |d - m| ≤ et / 2 ^ 30 * (1 - m) := by
  intro m d
  have := hc.reg.isProbabilityMeasure
  have I := ind_fam GG1_meas (fun y hy => hy.1) a r
  have e1 : dig (nu R) n (fam GG1 a r) i = d := dig_sub hc.reg.meas (G := GG1) (fun y hy => ⟨hc.reg.lo y hy, hc.pos y hy⟩) n a r i
  have e2 : ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * dig (nu (RR L[j])) n (fam GG1 a r) i = m := by
    have : ∀ P ∈ L, dig (nu (RR P)) n (fam GG1 a r) i = dig (nu (RR P)) n (fam (RR P) a r) i := fun P h =>
      have hr := hc.regP P h
      dig_sub hr.meas (G := GG1) (fun y hy => ⟨hr.lo y hy, hc.posP P h y hy⟩) n a r i
    simp only [m]
    have o : ∀ f : Pc → ℝ, ∑ j : Fin L.length, f L[j] = (L.map f).sum := fun f => by
      rw [← List.sum_ofFn]; congr 1; exact List.ofFn_getElem_eq_map L f
    rw [o fun P => (P.w : ℝ) / 2 ^ 16 * dig (nu (RR P)) n (fam GG1 a r) i, div_eq_mul_inv, ← List.sum_map_mul_right]
    refine congrArg _ (List.map_congr_left fun P h => ?_)
    rw [this P h]; ring
  have hν : ∀ j : Fin L.length, IsProbabilityMeasure (nu (RR L[j])) := fun j => (hc.regP _ (List.getElem_mem j.2)).isProbabilityMeasure
  have M := hc.mean
  have k1 : |d - m| ≤ ew / 2 ^ 30 + 0 * m := by
    rw [← e1, ← e2]; exact dig_mixL (n := n) hν (α := ew / 2 ^ 30) (β := 0) (fun F h1 h2 => by simpa using (M F h1 h2).1) I i
  have k2 : |d - m| ≤ 0 + et / 2 ^ 30 * m := by
    rw [← e1, ← e2]; exact dig_mixL (n := n) hν (α := 0) (β := et / 2 ^ 30) (fun F h1 h2 => by simpa using (M F h1 h2).2.1) I i
  have k3 : |d - m| ≤ et / 2 ^ 30 + -(et / 2 ^ 30) * m := by
    rw [← e1, ← e2]; exact dig_mixL (n := n) hν (α := et / 2 ^ 30) (β := -(et / 2 ^ 30)) (fun F h1 h2 => ((M F h1 h2).2.2).trans (le_of_eq (by ring))) I i
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **the pieces of a good bin** -/
theorem PcsOK.bb {R : Set PQ} {RR : Pc → Set PQ} {b : BinC} (hc : PcsOK R RR b.P b.ew b.et) : BbOK R (toBb b) := by
  refine ⟨b.P.map fun P => (toPb P, RR P), by simp [toBb], fun x hx => ?_, fun n a r i => ?_⟩
  · obtain ⟨P, h, rfl⟩ := List.mem_map.1 hx
    exact ⟨hc.regP P h, hc.posP P h, hc.lawN P h, hc.lawM P h⟩
  · rw [List.map_map]
    exact mix_famG hc n a r i
theorem BbOK.good {g : GridD} {b : BinC} (h : b.Good g) : BbOK (g.R (b.l, b.j)) (toBb b) := h.elim fun _ h => PcsOK.bb h

/-! ### The old program -/
section
variable {F : Fmt} (hF : F.OK) {tab : ℕ} (ht : TabOK tab) {C : Cell} (hC : C.OK) {cd : Cd} (hcd : Cd.of C = some cd)
include hF ht hC hcd
theorem addPO_ok (M sg : Bool) : ∀ (L : List (Pb × Set PQ)) (A A' : Array ℕ) (a : ℝ → ℤ → ℝ), (∀ x ∈ L, PbOK x.1 x.2) → GX F A a →
    addG (regP ⟨tab, Tb.of tab, C, cd, F.n, F.T⟩ M sg) (L.map Prod.fst) A = (A', true) →
    GX F A' fun p i => a p i + sgn sg * (L.map fun x => (x.1.w : ℝ) * dN (nu x.2) F.n (if M = true then unitPt else id) (C.rr p) i).sum
  | [], A, A', a, _, hA, h => by
    have h : A = A' := congrArg Prod.fst h
    subst h
    exact hA.congr fun p _ i => by simp
  | x :: L, A, A', a, hP, hA, h => by
    rw [List.map_cons] at h
    obtain ⟨A1, h1, h⟩ := addG_step h
    obtain ⟨B, hB, h1⟩ := regP_step h1
    have hp := hP x List.mem_cons_self
    have hl : LawOK x.2 (if M = true then unitPt else id) (if M = true then x.1.bM else x.1.b) := by
      cases M
      · exact hp.b
      · exact hp.bM
    have hm : Measurable (if M = true then unitPt else id : PQ → PQ) := by cases M; exacts [measurable_id, measurable_unitPt]
    have r := reg_ok specRec hF ht hC hcd hm hl hB hA h1
    refine (addPO_ok M sg L A1 A' _ (fun P h => hP P (List.mem_cons_of_mem _ h)) r h).congr fun p _ i => ?_
    rw [List.map_cons, List.sum_cons]
    ring

/-- **The strings of a bin** -/
theorem strBO_ok {R : Set PQ} {b : Bb} (hb : BbOK R b) {d : Bool} {X : List Fs} (h : strB ⟨tab, Tb.of tab, C, cd, F.n, F.T⟩ b d = some X) :
    ∃ FN, FineOK (pos C.r0 C.r1) (nu R) F.n 4096 (fun p => fam R 1 (C.rr p)) FN ∧
      ((d = false ∧ X = [FN]) ∨ (d = true ∧ ∃ FD, FineOK (pos C.r0 C.r1) (nu R) F.n 4096 (fun p => fam R 0 (C.rr p)) FD ∧ X = [FN, FD])) := by
  have hn : 0 < F.n := by have := hF.n64; omega
  obtain ⟨L, eL, hP, mx⟩ := hb
  obtain ⟨A, FN, h1, h2, h⟩ := binG_step h
  rw [eL] at h1 h
  have g1 := addPO_ok hF ht hC hcd false true L _ _ _ hP (specZero F hF) h1
  have e1 : ∀ p i, sgn true * (0 + sgn true * (L.map fun x => (x.1.w : ℝ) * dN (nu x.2) F.n (if false = true then unitPt else id) (C.rr p) i).sum) / 2 ^ 16 =
      (L.map fun x => (x.1.w : ℝ) * dig (nu x.2) F.n (fam x.2 1 (C.rr p)) i).sum / 2 ^ 16 := fun p i => by
    have : (L.map fun x => (x.1.w : ℝ) * dig (nu x.2) F.n (fam x.2 1 (C.rr p)) i) = L.map fun x => (x.1.w : ℝ) * dN (nu x.2) F.n (if false = true then unitPt else id) (C.rr p) i :=
      List.map_congr_left fun x h => by rw [dN_fam (hP x h).reg]; rfl
    rw [this]
    simp only [sgn, if_true, one_mul, zero_add]
  have k1 : FineOK (pos C.r0 C.r1) (nu R) F.n 4096 (fun p => fam R 1 (C.rr p)) FN := fun p hp => by
    obtain ⟨A0, N, E, G⟩ := g1
    have m := mx F.n 1 (C.rr p)
    exact fin_ok' hF E G h2 hp.1 (fun i => by rw [e1]; exact (m i).1) (fun i => by rw [e1]; exact (m i).2.1) (fun i => by rw [e1]; exact (m i).2.2)
  refine ⟨FN, k1, h.imp id fun h => ?_⟩
  obtain ⟨hd, A2, FD, h3, h4, h⟩ := h
  refine ⟨hd, FD, fun p hp => ?_, h⟩
  have g2 := addPO_ok hF ht hC hcd true false L _ _ _ hP g1 h3
  obtain ⟨A0, N, E, G⟩ := g2
  have m := mx F.n 0 (C.rr p)
  have e2 : ∀ i, sgn false * (0 + sgn true * (L.map fun x => (x.1.w : ℝ) * dN (nu x.2) F.n (if false = true then unitPt else id) (C.rr p) i).sum +
      sgn false * (L.map fun x => (x.1.w : ℝ) * dN (nu x.2) F.n (if true = true then unitPt else id) (C.rr p) i).sum) / 2 ^ 16 =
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
    ring
  exact fin_ok' hF E G h4 hp.1 (fun i => by rw [e2]; exact (m i).1) (fun i => by rw [e2]; exact (m i).2.1) (fun i => by rw [e2]; exact (m i).2.2)

/-- all bins; `RR` the points of the bins -/
theorem strBsO_ok {RR : ℕ × ℕ → Set PQ} : ∀ (L : List (Bb × Bool)) (Y : List Fs), (∀ b ∈ L, BbOK (RR b.1.k) b.1) → strBs ⟨tab, Tb.of tab, C, cd, F.n, F.T⟩ L = some Y →
    List.Forall₂ (fun k f => FineOK (pos C.r0 C.r1) (nu (RR k.1)) F.n 4096 (fun p => fam (RR k.1) k.2 (C.rr p)) f) (keysB L) Y
  | [], Y, _, h => by
    simp only [strBs, Option.some.injEq] at h
    subst h; exact List.Forall₂.nil
  | b :: L, Y, hL, h => by
    simp only [strBs] at h
    split at h
    · exact absurd h (by simp)
    rename_i X h1
    split at h
    · exact absurd h (by simp)
    rename_i Y' h2
    obtain rfl := Option.some.inj h
    have ih := strBsO_ok L Y' (fun b h => hL b (List.mem_cons_of_mem _ h)) h2
    obtain ⟨FN, k1, k⟩ := strBO_ok hF ht hC hcd (hL b List.mem_cons_self) h1
    simp only [keysB]
    refine List.rel_append ?_ ih
    rcases k with ⟨hd, rfl⟩ | ⟨hd, FD, k2, rfl⟩ <;> rw [hd]
    · exact List.Forall₂.cons k1 List.Forall₂.nil
    · exact List.Forall₂.cons k1 (List.Forall₂.cons k2 List.Forall₂.nil)
end

/-- all strings of a cell, the old program -/
theorem strCO_ok {tab : ℕ} (ht : TabOK tab) {C : Cell} (hC : C.OK) {RR : ℕ × ℕ → Set PQ} {n : ℕ} {L : List (Bb × Bool)} (hL : ∀ b ∈ L, BbOK (RR b.1.k) b.1) {Y : Array Fs}
    (h : strC tab (Tb.of tab) n C L = some Y) : StrsOK RR n C L Y.toList := by
  unfold strC at h
  split_ifs at h with hn
  · split at h
    · rename_i cd hcd
      obtain ⟨Z, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact strBsO_ok (F := ⟨n, TU / n⟩) ⟨hn.1, hn.2.1, hn.2.2.trans TU_eq_nf⟩ ht hC hcd L Z hL h1
    · exact absurd h (by simp)

/-! ### Parts of a cell -/
theorem part_cell {C : Cell} (hC : C.OK) {k r : ℕ} (hr : 0 < r) (e : r * k = C.rho) {j : ℕ} (hj : j < k) :
    (mkCell (C.rl + (2 * j + 1) * r) r).OK ∧ ∀ q : ℝ, (mkCell (C.rl + (2 * j + 1) * r) r).rr q = C.rr ((j + q) / k) := by
  obtain ⟨rc, rho, d1, d2, d3, d4, rfl⟩ := hC.is
  have e : r * k = rho := e
  have e1 : (mkCell rc rho).rl = rc - rho := by simp only [mkCell, sub']
  have e2 : (mkCell rc rho).rp = rc + rho := by simp only [mkCell, add']
  have a1 : (2 * j + 1) * r + r ≤ 2 * rho := by
    calc _ = 2 * (r * (j + 1)) := by ring
      _ ≤ 2 * (r * k) := by gcongr; omega
      _ = _ := by rw [e]
  have a2 : r ≤ rho := by rw [← e]; exact Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨⟨_, r, hr, by omega, ?_, by rw [e1]; omega, rfl⟩, fun q => ?_⟩
  · rw [e1]
    have : r ≤ (2 * j + 1) * r := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have b1 : (mkCell ((mkCell rc rho).rl + (2 * j + 1) * r) r).rl = rc - rho + (2 * j + 1) * r - r := by rw [e1]; simp only [mkCell, sub']
    have b2 : (mkCell ((mkCell rc rho).rl + (2 * j + 1) * r) r).rp = rc - rho + (2 * j + 1) * r + r := by rw [e1]; simp only [mkCell, add']
    have b3 : rc - rho + (2 * j + 1) * r - r = rc - rho + 2 * j * r := by
      have : (2 * j + 1) * r = 2 * j * r + r := by ring
      omega
    have k0 : (k : ℝ) ≠ 0 := by have : 0 < k := by omega
                                positivity
    have e' : (rho : ℝ) = r * k := by rw [← e]; push_cast; ring
    unfold Cell.rr Cell.r0 Cell.r1
    rw [b1, b2, b3, e1, e2]
    push_cast [Nat.cast_sub (show rho ≤ rc by omega)]
    rw [e']
    field_simp
    ring

theorem mapM_opt {α β : Type} (f : α → Option β) : ∀ (L : List α) (Y : List β), L.mapM f = some Y → List.Forall₂ (fun a b => f a = some b) L Y
  | [], Y, h => by simp at h; subst h; exact List.Forall₂.nil
  | a :: L, Y, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b, h1, Y', h2, rfl⟩ := h
    exact List.Forall₂.cons h1 (mapM_opt f L Y' h2)

theorem strCA_n {o : Opt} {tab : ℕ} {tb : Tb} {n : ℕ} {C : Cell} {L : List (Bb × Bool)} {Y : Array Fs} (h : strCA o tab tb n C L = some Y) : 0 < n := by
  unfold strCA at h
  split_ifs at h with hn
  have := hn.1
  omega
section
variable {tab : ℕ} (ht : TabOK tab) {o : Opt} {RR : ℕ × ℕ → Set PQ} {n : ℕ} {L : List (Bb × Bool)} (hL : ∀ b ∈ L, BbOK (RR b.1.k) b.1)
include ht hL
theorem parts_ok {a r : ℕ} : ∀ (fuel j : ℕ) (X : List (Array Fs)), (∀ i < fuel, (mkCell (a + (2 * (j + i) + 1) * r) r).OK) → parts o tab (Tb.of tab) n L a r fuel j = some X →
    X.length = fuel ∧ (0 < fuel → 0 < n) ∧ ∀ i < fuel, StrsOK RR n (mkCell (a + (2 * (j + i) + 1) * r) r) L (X.getD i #[]).toList
  | 0, j, X, _, h => by
    rw [parts, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun h => absurd h (by omega), fun i hi => absurd hi (by omega)⟩
  | fuel + 1, j, X, hC, h => by
    rw [parts] at h
    split at h
    · exact absurd h (by simp)
    rename_i F h1
    split at h
    · exact absurd h (by simp)
    rename_i X' h2
    obtain rfl := Option.some.inj h
    obtain ⟨l, _, ih⟩ := parts_ok fuel (j + 1) X' (fun i hi => by have := hC (i + 1) (by omega); rwa [show j + (i + 1) = j + 1 + i by omega] at this) h2
    refine ⟨by rw [List.length_cons, l], fun _ => strCA_n h1, fun i hi => ?_⟩
    cases i with
    | zero => exact strCA_ok ht (hC 0 hi) hL h1
    | succ i =>
      have := ih i (by omega)
      rw [show j + 1 + i = j + (i + 1) by omega] at this
      simpa using this

/-- **All strings of a cell**, cut into parts -/
theorem strCK_ok {C : Cell} (hC : C.OK) {Y : Array Fs} (h : strCK o tab (Tb.of tab) n C L = some Y) : StrsOK RR n C L Y.toList := by
  unfold strCK at h
  split_ifs at h with h1 h2
  · exact strCA_ok ht hC hL h
  obtain ⟨hk, hr, e⟩ := h2
  split at h
  · exact absurd h (by simp)
  rename_i X hX
  generalize C.rho / o.k = r at *
  obtain ⟨Z, hZ, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨lX, n0, H⟩ := parts_ok ht hL o.k 0 X (fun i hi => by rw [Nat.zero_add]; exact (part_cell hC hr e hi).1) hX
  have M := mapM_opt (α := ℕ) (β := Fs) _ _ _ hZ
  have lZ : (keysB L).length = Z.length := by have := M.length_eq; rwa [List.length_range] at this
  have M := (List.forall₂_iff_get.1 M).2
  refine List.forall₂_iff_get.2 ⟨lZ, fun i i1 i2 => ?_⟩
  have m := M i (by rw [List.length_range]; exact i1) i2
  simp only [List.get_eq_getElem, List.getElem_range] at m ⊢
  unfold mrg at m
  split at m
  rename_i G u v _
  split_ifs at m with m1
  rw [← Option.some.inj m]
  set F := (X.map fun F => F.getD i f0).toArray with hF
  have sF : F.size = o.k := by simp [hF, lX]
  refine mrgOK_ok (n0 hk) (by rw [sF]; exact hk) m1 (A := fun p j => dig (nu (RR (keysB L)[i].1)) n (fam (RR (keysB L)[i].1) (keysB L)[i].2 (C.rr p)) j) (fun p hp => hp.1) fun j hj q hq _ => ?_
  rw [sF] at hj ⊢
  have c := part_cell hC hr e hj
  have h3 := H j hj
  rw [Nat.zero_add] at h3
  have h4 := (List.forall₂_iff_get.1 h3).2 i i1 (by rw [← h3.length_eq]; exact i1)
  have h5 := h4 q ⟨hq, ?_⟩
  · rw [← c.2 q]
    have l1 : j < X.length := by rw [lX]; exact hj
    have l2 : i < (X.getD j #[]).toList.length := by rw [← h3.length_eq]; exact i1
    have : F.getD j f0 = (X.getD j #[]).toList[i] := by
      simp only [Array.length_toList] at l2
      simp only [List.getD_eq_getElem _ _ l1] at l2 ⊢
      simp [hF, Array.getD, l1, l2]
    rw [this]
    exact h5
  · obtain ⟨rc, rho, d1, d2, d3, d4, d5⟩ := c.1.is
    show 0 < (mkCell (C.rl + (2 * j + 1) * r) r).rr q
    rw [d5]
    have q0 : (0 : ℝ) < rc - rho := by have : (rho : ℝ) + 1 ≤ rc := by exact_mod_cast d3
                                       linarith
    have q1 : (1 : ℝ) ≤ rho := by exact_mod_cast d1
    unfold Cell.rr Cell.r0 Cell.r1
    simp only [mkCell, sub', add']
    rw [Nat.cast_sub (by omega), Nat.cast_add, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine div_pos ?_ (by norm_num)
    nlinarith [mul_nonneg hq.1 (show (0 : ℝ) ≤ rho by linarith)]
#print axioms strCK_ok
#print axioms strCO_ok
end
end SigmaFifteen.Sx
