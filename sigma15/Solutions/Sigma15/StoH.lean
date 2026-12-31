import Solutions.Sigma15.Sto4
import Solutions.Sigma15.StoG
import Solutions.Sigma15.StoY2
import Solutions.Sigma15.SxF3
/-! # Files of pairs: soundness -/
set_option autoImplicit false
open Real
namespace SigmaFifteen.Sto
open Tri Tri.K Num Sx Pr
theorem covP_eq : ∀ (L : List SideC) (a : ℕ), covP L a = Num.covB (L.map SideC.bc) a
  | [], _ => rfl
  | c :: L, a => by simp only [covP, List.map_cons, Num.covB, covP_eq L]; rfl
theorem sideP_eq (R u : ℕ) (L : List SideC) : (covP L 0 && L.all (atP R u)) = sideB R u (L.map SideC.bc) := by
  unfold sideB; rw [covP_eq, List.all_map]; rfl
theorem sideChk_ok {Y : Array ℕ} {S : Side} (h : sideChk Y S = true) :
    sideB (S.r0 Y) (S.st Y) ((S.cells Y).map SideC.bc) = true ∧ (∀ c ∈ S.cells Y, c.b ≤ 256) ∧ ∀ c ∈ S.cells Y, c.c.st = none ∧ c.c.C.OK := by
  unfold sideChk at h
  extract_lets L R u at h
  rw [sideP_eq] at h
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at h
  refine ⟨h.1.1, h.1.2, fun c hc => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  exact ⟨rfl, cellRC_ok (h.2 x hx)⟩
theorem cOB_ok {kb ku n c v : ℕ} (h : cOB kb ku n c v = true) : cOK2 kb ku n c v := by
  simp only [cOB, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩
theorem st_ge (Y : Array ℕ) {S : Side} (hz : S.z = true) : 256 * S.u Y ≤ S.b + 256 * S.st Y := by
  unfold Side.st; rw [if_pos hz]; omega
theorem kap_ok {g : GridD} {q : ℕ → Quad} {E : Env} {kd : ℕ} (hq : RuleIs g q E.Kn kd) : ∀ l < g.L, Kb (q l) ((kap E l : ℕ) / kd) := fun l hl => by
  have d : (0 : ℝ) < kd := by exact_mod_cast hq.1
  have H : ∀ x : ℤ, x.natAbs ≤ kap E l → |(x : ℝ) / kd| ≤ (kap E l : ℕ) / kd := fun x h => by
    rw [abs_div, abs_of_pos d]
    refine div_le_div_of_nonneg_right ?_ d.le
    have := (Nat.cast_le (α := ℝ)).2 h
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  unfold Kb
  simp only [hq.2 l hl, ← sub_div]
  have c : ∀ a b : ℤ, (a : ℝ) - b = ((a - b : ℤ) : ℝ) := fun a b => by push_cast; rfl
  rw [c, c]
  refine ⟨H _ ?_, H _ ?_, H _ ?_, H _ ?_, H _ ?_⟩ <;> simp [kap]
theorem kapS_eq (E : Env) (kd : ℕ) : ∀ L, ∑ l ∈ Finset.range L, ((kap E l : ℕ) / kd : ℝ) * ((wid[l]?.getD 0 : ℕ) / 1000000) = (kapS E L : ℕ) / (1000000 * kd)
  | 0 => by simp [kapS]
  | L + 1 => by rw [Finset.sum_range_succ, kapS_eq E kd L, kapS]; push_cast; ring
/-- **the cells and strips of a file** -/
theorem file_ok {g : GridD} (hg : g.VolOK) (hb : 1 ≤ g.bd 0) (hm : Monotone g.bd) (hwd : ∀ l < g.L, Wid g.bd l ((wid[l]?.getD 0 : ℕ) / 1000000)) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → Fin 2 → ℤ} {kd : ℕ} (hq : RuleIs g q Kn kd) {Z : Setup} (hZ : Z.ok (g.L * g.ns) g.A g.ns g.V0 g.V1 Kn = true)
    {E : Env} (hE : E.For g Kn) (ht : TabOK E.tab) {L L' : List (BinC × Bool)} (hL : ∀ b ∈ L, b.1.Good g) (hL' : ∀ b ∈ L', b.1.Good g) (eB : E.B = toB L) (eB' : E.B' = toB L')
    (hV : ∀ k ∈ keysB E.B, k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1) (hV' : ∀ k ∈ keysB E.B', k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1)
    {Q : Tab} {o : ℕ} {XS YS : List Side} {J C : List (ℕ × ℕ)} {S : List ℕ} {co : Bool} (h : fileB Q Z E o kd XS YS J C S co = true) :
    (∀ c ∈ C, Cell g.L g.bd q Q c.1 c.2) ∧ (∀ c ∈ S, Strip g.L g.bd q Q c) ∧ (co = true → Part g.L g.bd q Q 0 0 0 0 true true) := by
  unfold fileB fitB at h
  extract_lets l w F m at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hw⟩, hc⟩, h6⟩ := h
  have cl : ∀ {L : List (BinC × Bool)}, (∀ b ∈ L, b.1.Good g) → ∀ {N : ℕ} {W : List Side}, (∀ x ∈ W, sideChk Q.Y x = true) →
      ∀ X ∈ W.map (Side.cells Q.Y), ∀ c ∈ X, ClOK g E.tab (Tb.of E.tab) N (toB L) c.c := fun hL N W hW X hX c hc => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hX
    obtain ⟨a, b⟩ := (sideChk_ok (hW x hx)).2.2 c hc
    obtain ⟨_, _, ⟨C, st⟩⟩ := c
    obtain rfl : st = none := a
    exact ClOK.good ht hL b
  have sd : ∀ {W : List Side}, (∀ x ∈ W, sideChk Q.Y x = true) → ∀ (i : ℕ) (X : List SideC), (W.map (Side.cells Q.Y))[i]? = some X → sideB ((W.toArray[i]! : Side).r0 Q.Y) ((W.toArray[i]! : Side).st Q.Y) (X.map SideC.bc) = true := fun {W} hW i X hX => by
    rw [List.getElem?_map] at hX
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hX
    have : W.toArray[i]! = x := by simp [List.getElem!_eq_getElem?_getD, hx]
    rw [this]
    exact (sideChk_ok (hW x (List.mem_of_getElem? hx))).1
  have be : ∀ {W : List Side}, (∀ x ∈ W, sideChk Q.Y x = true) → ∀ X ∈ W.map (Side.cells Q.Y), ∀ c ∈ X, c.b ≤ 256 := fun hW X hX c hc => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hX
    exact (sideChk_ok (hW x hx)).2.1 c hc
  have R := runManyC_ok hg hq hZ hE (κ := 10000 * √3) (by positivity) (o := o + w.c' + w.c) (XS := XS.map (Side.cells Q.Y)) (YS := YS.map (Side.cells Q.Y))
    (P := fun i : ℕ => ((XS.toArray[i]! : Side).r0 Q.Y, (XS.toArray[i]! : Side).st Q.Y)) (P' := fun i : ℕ => ((YS.toArray[i]! : Side).r0 Q.Y, (YS.toArray[i]! : Side).st Q.Y))
    (eB ▸ cl hL h1) (eB' ▸ cl hL' h2) hV hV' (sd h1) (sd h2) (be h1) (be h2) (J := l.map Jb.rc) (fun r hr => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
      have := (h3 j hj).1
      exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩) h6
  unfold strB at hw
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hw
  obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := hw
  have K := kap_ok (E := E) (hE.Kn.symm ▸ hq)
  have hs : ∑ l ∈ Finset.range g.L, ((kap E l : ℕ) / kd : ℝ) * ((wid[l]?.getD 0 : ℕ) / 1000000) ≤ (w.kb : ℝ) / (1000000 * kd) := by
    rw [hE.n1, ← hE.ns, Nat.mul_div_cancel _ w4] at w5
    rw [kapS_eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast w5) (by positivity)
  have n0 : 0 < 2 ^ Z.P.k := by positivity
  have B : ∀ r ∈ m, BlockB g q (10000 * √3) kd Z.ku r.n o r.R r.u r.S r.v r.V00 r.V01 r.V10 r.V11 := fun r hr => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
    have H : BlockB g q (10000 * √3) kd Z.ku (2 ^ Z.P.k) (o + w.c' + w.c) ((XS.toArray[j.i]! : Side).r0 Q.Y) ((XS.toArray[j.i]! : Side).st Q.Y) ((YS.toArray[j.j]! : Side).r0 Q.Y) ((YS.toArray[j.j]! : Side).st Q.Y)
        j.r.V00 j.r.V01 j.r.V10 j.r.V11 := R j.rc (List.mem_map_of_mem hj)
    have e := w3 j hj
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hj
    have mem : ∀ {W : List Side} {i : ℕ}, (W.toArray[i]! : Side).z = true → (W.toArray[i]! : Side) ∈ W := fun {W} {i} hz => by
      by_cases hi : i < W.length
      · simp [List.getElem!_eq_getElem?_getD, hi]
      · simp [List.getElem!_eq_getElem?_getD, hi] at hz; exact absurd hz (by decide)
    dsimp only at H e ⊢
    generalize hX : (XS.toArray[p.1]! : Side) = X at H e ⊢
    generalize hY : (YS.toArray[p.2]! : Side) = Y at H e ⊢
    have H1 : BlockB g q (10000 * √3) kd Z.ku (2 ^ Z.P.k) (o + w.c') (X.r0 Q.Y) (X.st Q.Y) (Y.R Q.Y) (Y.u Q.Y) (rct Q o Z.ku kd Z.P.k X Y).V00 (rct Q o Z.ku kd Z.P.k X Y).V01 (rct Q o Z.ku kd Z.P.k X Y).V10 (rct Q o Z.ku kd Z.P.k X Y).V11 := by
      cases z : Y.z with
      | false => have H := BlockB.lower (by positivity) H; simpa only [Side.r0, Side.st, z, Bool.false_eq_true, if_false] using H
      | true =>
        have e := e.1.resolve_left (by simp [rct, z])
        have ww := cOB_ok ((w2 Y (hY ▸ mem (hY ▸ z))).resolve_left (by simp [z]))
        have H := strip_snd2 (κ := 10000 * √3) (o := o + w.c') hb hm K hwd hs (by positivity) n0 hq.1 ww (st_ge Q.Y z) e.1 e.2 (by have q0 : Y.r0 Q.Y = Y.b := (by rw [Side.r0, if_pos z]); rw [q0] at H; exact H)
        rw [Side.R, if_pos z]; exact H
    cases z : X.z with
    | false => have H := BlockB.lower (by positivity) H1; simp only [Side.r0, Side.st, z, Bool.false_eq_true, if_false] at H; exact H
    | true =>
      have e := e.2.resolve_left (by simp [rct, z])
      have ww := cOB_ok ((w1 X (hX ▸ mem (hX ▸ z))).resolve_left (by simp [z]))
      have H := strip_fst2 (κ := 10000 * √3) (o := o) hb hm K hwd hs (by positivity) n0 hq.1 ww (st_ge Q.Y z) e.1 e.2 (by have q0 : X.r0 Q.Y = X.b := (by rw [Side.r0, if_pos z]); rw [q0] at H1; exact H1)
      have r : (rct Q o Z.ku kd Z.P.k X Y).R = 0 := by simp only [rct, Side.R, z, if_true]
      rw [r]; exact H
  have D : ∀ r ∈ m, Q.dom o Z.ku kd r = true := fun r hr => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
    exact (h3 j hj).2
  exact ⟨fun c hc => covB_ok B D (h4 c hc), fun c hc => covZ_ok B D (h5 c hc), fun hco => hasB_ok B D (by simpa [hco] using hc)⟩
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.file_ok
