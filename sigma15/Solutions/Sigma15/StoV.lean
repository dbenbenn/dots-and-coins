import Solutions.Sigma15.StoO
import Solutions.Sigma15.StoW
/-! # Files of pairs, products once: soundness -/
set_option autoImplicit false
open Real
namespace SigmaFifteen.Sto
open Tri Tri.K Num Sx Pr
/-- **the rectangles of a file** (`file_ok` without the cells) -/
theorem file_rect {g : GridD} (hg : g.VolOK) (hb : 1 ≤ g.bd 0) (hm : Monotone g.bd) (hwd : ∀ l < g.L, Wid g.bd l ((wid[l]?.getD 0 : ℕ) / 1000000)) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → Fin 2 → ℤ} {kd : ℕ} (hq : RuleIs g q Kn kd) {Z : Setup} (hZ : Z.ok (g.L * g.ns) g.A g.ns g.V0 g.V1 Kn = true)
    {E : Env} (hE : E.For g Kn) (ht : TabOK E.tab) {L L' : List (BinC × Bool)} (hL : ∀ b ∈ L, b.1.Good g) (hL' : ∀ b ∈ L', b.1.Good g) (eB : E.B = toB L) (eB' : E.B' = toB L')
    (hV : ∀ k ∈ keysB E.B, k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1) (hV' : ∀ k ∈ keysB E.B', k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1)
    {Q : Tab} {o : ℕ} {XS YS : List Side} {J C : List (ℕ × ℕ)} {S : List ℕ} {co : Bool} (h : fileB Q Z E o kd XS YS J C S co = true) :
    ∀ p ∈ J, BlockB g q (10000 * √3) kd Z.ku (2 ^ Z.P.k) o (rct Q o Z.ku kd Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).R (rct Q o Z.ku kd Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).u
      (rct Q o Z.ku kd Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).S (rct Q o Z.ku kd Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).v
      (rct Q o Z.ku kd Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).V00 (rct Q o Z.ku kd Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).V01
      (rct Q o Z.ku kd Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).V10 (rct Q o Z.ku kd Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).V11 ∧
      Q.dom o Z.ku kd (rct Q o Z.ku kd Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!) = true := by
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
  exact fun p hp => have k : rct Q o Z.ku kd Z.P.k XS.toArray[p.1]! YS.toArray[p.2]! ∈ m := List.mem_map.2 ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, rfl⟩
    ⟨B _ k, D _ k⟩
/-- what a setup gives for the rectangles of any file -/
structure Rect (g : GridD) (q : ℕ → Quad) (Z : Setup) (E : Env) (o : ℕ) : Prop where
  gL : g.L = 12
  gd : g.bd = One.b15
  ok : ∀ {Q : Tab} {XS YS : List Side} {J C : List (ℕ × ℕ)} {S : List ℕ} {co : Bool}, fileB Q Z E o 1048576 XS YS J C S co = true →
    ∀ p ∈ J, BlockB g q (10000 * √3) 1048576 Z.ku (2 ^ Z.P.k) o (rct Q o Z.ku 1048576 Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).R (rct Q o Z.ku 1048576 Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).u
      (rct Q o Z.ku 1048576 Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).S (rct Q o Z.ku 1048576 Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).v
      (rct Q o Z.ku 1048576 Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).V00 (rct Q o Z.ku 1048576 Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).V01
      (rct Q o Z.ku 1048576 Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).V10 (rct Q o Z.ku 1048576 Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).V11 ∧
      Q.dom o Z.ku 1048576 (rct Q o Z.ku 1048576 Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!) = true
/-- `file_rect` with the setup of `mkpair.py`, as `file_set` -/
theorem rect_set {g : GridD} (hg : g.VolOK) (gL : g.L = 12) (gd : g.bd = One.b15) {V : Array (ℕ × ℕ)} (eV : V = g.arr) {Bs : List BinC} (hB : ∀ b ∈ Bs, b.Good g) {der : BinC → Bool} {L : List (BinC × Bool)} (eL : L = Bs.map fun b => (b, der b))
    {B : List (Bb × Bool)} (eB : B = toB L) {ks : List Key} (ek : ks = keysB B) (hk : keysOK V g.A (g.L * g.ns) ks = true) {Z : Setup} (hZ : Z.ok (g.L * g.ns) g.A g.ns (arV0 V g.A) (arV1 V g.A) FS.Kn = true)
    {E : Env} (e1 : E.n1 = g.L * g.ns) (e2 : E.n2 = g.A) (e3 : E.ns = g.ns) (e4 : E.V1 = arV1 V g.A) (e5 : E.Kn = FS.Kn) (e6 : E.tab = tabV) (e7 : E.B = B) (e8 : E.B' = B) {o : ℕ} :
    Rect g One.q15 Z E o := by
  subst eV eL eB ek
  rw [arV0_eq, arV1_eq] at hZ
  have hb : ∀ b ∈ Bs.map (fun b => (b, der b)), b.1.Good g := fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact hB a ha
  have hV := keysOK_ok hk
  exact ⟨gL, gd, fun {_ _ _ _ _ _ _} h => file_rect hg (gd ▸ One.b15_start) (gd ▸ One.b15_mono) (gd ▸ gL ▸ wid_ok) (ruleL gL) hZ (E := E) ⟨e1, e2, e3, fun i => by rw [e4, arV1_eq], e5⟩ (e6 ▸ tabV_ok) hb hb e7 e8 (e7 ▸ hV) (e8 ▸ hV) h⟩

/-! ## Larger tables -/
theorem domC_mono2 {n o ku kd oT D E : ℕ} {G tt tt' r r' : Array ℕ} (H : ∀ t : ℕ, r[t]! ≤ r'[t]!) (K : ∀ t : ℕ, tt[t]! ≤ tt'[t]!) (h : domC n o ku kd oT G D tt E r = true) :
    domC n o ku kd oT G D tt' E r' = true := by
  unfold domC at h ⊢
  dsimp only at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro m hm
  have := h m hm
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at this ⊢
  have k := H (m / (max n 2048 / 2048))
  have k1 := K (m / (max n 2048 / 2048))
  have k2 := K (m / (max n 2048 / 2048) + 1)
  exact ⟨this.1.trans (by gcongr), this.2.trans (by gcongr)⟩
theorem dom_mono2 {Q Q' : Tab} (e1 : Q.Y = Q'.Y) (e2 : Q.oT = Q'.oT) (e4 : Q.sp = Q'.sp) (e3 : ∀ k l t, Q'.tv k l t ≤ Q.tv k l t)
    {o ku kd : ℕ} {J : Rct} (H : ∀ t, t < 1024 → Q'.rz J.c J.c' J.a J.b t ≤ Q.rz J.c J.c' J.a J.b t) (h : Q'.dom o ku kd J = true) : Q.dom o ku kd J = true := by
  unfold Tab.dom at h ⊢
  rw [e1, e2, e4]
  dsimp only at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, List.all_eq_true.2 fun e he => List.all_eq_true.2 fun e' he' => domC_mono2 (fun t => ?_) (fun t => ?_) (List.all_eq_true.1 (List.all_eq_true.1 h.2 e he) e' he')⟩
  · by_cases k : t < 1024
    · simpa [k] using H t k
    · simp [k]
  · by_cases k : t < 1025
    · simp only [getElem!_def, Array.getElem?_map, Array.getElem?_range, k, if_true, Option.map_some]
      gcongr <;> exact e3 _ _ _
    · simp [k]
/-- a computed rectangle for every entry of `J` gives the cells that `glob` lists -/
theorem glob_ok {Z : Setup} {E : Env} {T Q : Tab} (e4 : Q.sp = T.sp) {XS YS : List Side} {J C : List (ℕ × ℕ)} {S : List ℕ} {co : Bool} (h : glob T Z E XS YS J C S co = true)
    (H : ∀ p ∈ J, Part 12 One.b15 One.q15 Q (rct0 T Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).c (rct0 T Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).c' (rct0 T Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).a
      (rct0 T Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).b (rct0 T Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).zp (rct0 T Z.P.k XS.toArray[p.1]! YS.toArray[p.2]!).zq) :
    (∀ c ∈ C, Cell 12 One.b15 One.q15 Q c.1 c.2) ∧ (∀ c ∈ S, Strip 12 One.b15 One.q15 Q c) ∧ (co = true → Part 12 One.b15 One.q15 Q 0 0 0 0 true true) := by
  unfold glob at h
  extract_lets w XA YA l at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  have P : ∀ {c c' a b : ℕ} {zp zq : Bool} {l' : List Rct}, (∀ r ∈ l', r ∈ l) → hasB l' c c' a b zp zq = true → Part 12 One.b15 One.q15 Q c c' a b zp zq := fun {c c' a b zp zq l'} hl hh => by
    simp only [hasB, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hh
    obtain ⟨r, hr, ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hh
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hl r hr)
    exact H p hp
  refine ⟨fun c hc a b ha hb hab => ?_, fun c hc a ha => ?_, fun hc => ?_⟩
  · have h := List.all_eq_true.1 h3 c hc
    unfold covB at h
    extract_lets m at h
    have h := List.all_eq_true.1 h a (List.mem_range.2 (e4 ▸ ha))
    have h := List.all_eq_true.1 h b (List.mem_range.2 (by split_ifs with e; exacts [Nat.lt_succ_of_le (hab e), e4 ▸ hb]))
    exact P (fun r hr => (List.mem_filter.1 hr).1) h
  · have h := List.all_eq_true.1 h4 c hc
    unfold covZ at h
    exact P (fun r hr => hr) (List.all_eq_true.1 h a (List.mem_range.2 (e4 ▸ ha)))
  · exact P (fun r hr => hr) (by simpa [hc] using h5)
/-- the check of a rectangle against its row is that of a file with this rectangle alone -/
theorem rowU_ok {g : GridD} {Z : Setup} {E : Env} {o : ℕ} (R : Rect g One.q15 Z E o) {T : Tab} {XS YS : List Side} {J C : List (ℕ × ℕ)} {S : List ℕ} {co : Bool} (h : glob T Z E XS YS J C S co = true)
    {p : ℕ × ℕ} (hp : (rowU T Z o (o + (payOf Z E XS YS).c' + (payOf Z E XS YS).c) 1048576 (mkFmtS (2 ^ Z.P.k) 64) XS.toArray YS.toArray ((strX Z E T.Y XS).getD []).toArray ((strY Z E T.Y YS).getD []).toArray p).2 = true) :
    fileB (withRow T (rowU T Z o (o + (payOf Z E XS YS).c' + (payOf Z E XS YS).c) 1048576 (mkFmtS (2 ^ Z.P.k) 64) XS.toArray YS.toArray ((strX Z E T.Y XS).getD []).toArray ((strY Z E T.Y YS).getD []).toArray p).1)
      Z E o 1048576 XS YS [p] [] [] false = true := by
  apply fileS_ok
  change fileS _ Z E o 1048576 XS YS [p] [] [] false (strX Z E T.Y XS) (strY Z E T.Y YS) = true
  unfold glob at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  generalize hb : (rowU T Z o (o + (payOf Z E XS YS).c' + (payOf Z E XS YS).c) 1048576 (mkFmtS (2 ^ Z.P.k) 64) XS.toArray YS.toArray ((strX Z E T.Y XS).getD []).toArray ((strY Z E T.Y YS).getD []).toArray p).1 = b
  unfold rowU at hp hb
  cases eA : strX Z E T.Y XS with
  | none => rw [eA] at hp; simp at hp
  | some A =>
  cases eB : strY Z E T.Y YS with
  | none => rw [eB] at hp; simp at hp
  | some B =>
  rw [eA, eB] at hp hb
  simp only [Option.getD_some] at hp hb
  unfold fileS
  simp only [Bool.and_eq_true, List.all_nil, Bool.not_false, Bool.true_or, and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, ?_⟩
  simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true]
  change oneS _ Z o _ 1048576 _ XS.toArray YS.toArray A.toArray B.toArray p = true
  unfold oneS
  split at hp
  swap
  · exact absurd hp (by simp)
  rename_i X Y eX eY
  rw [eX, eY] at hb ⊢
  dsimp only at hp hb ⊢
  split_ifs at hp hb with c
  dsimp only at hp hb
  rw [hb] at hp
  unfold oneT at hp
  simpa only [rectT_eq] using hp
theorem leLit_ok {d : Array (Thunk ByteArray)} {U : List (ByteArray × Bool)} (h : leLit d U = true) {i : ℕ} {u : ByteArray × Bool} (hu : U[i]? = some u) {t : ℕ} (ht : t < 1024) :
    rowV u.1 t ≤ (⟨#[], Std.HashMap.emptyWithCapacity 0, d⟩ : Rows).val i t := by
  have hi : i < U.length := (List.getElem?_eq_some_iff.1 hu).1
  have dv : 64 * (i / 64) + i % 64 = i := Nat.div_add_mod i 64
  unfold leLit at h
  dsimp only at h
  rw [List.all_map] at h
  have h := List.all_eq_true.1 h (i / 64) (List.mem_range.2 (by have := Nat.div_le_div_right (c := 64) hi.le; simp only [List.size_toArray]; omega))
  simp only [Function.comp, Task.spawn] at h
  have h := List.all_eq_true.1 h (i % 64) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  rw [dv, List.getElem?_toArray, hu] at h
  exact Nat.ble_eq ▸ List.all_eq_true.1 h t (List.mem_range.2 ht)
theorem leQ_ok {d : Array (Thunk ByteArray)} {Q : Tab} {XS YS : List Side} {J : List (ℕ × ℕ)} (h : leQ d Q XS YS J = true) {i : ℕ} {p : ℕ × ℕ} (hp : J[i]? = some p) {t : ℕ} (ht : t < 1024) :
    (⟨#[], Std.HashMap.emptyWithCapacity 0, d⟩ : Rows).val i t ≤ Q.rz XS.toArray[p.1]!.c YS.toArray[p.2]!.c XS.toArray[p.1]!.a YS.toArray[p.2]!.a t := by
  have hi : i < J.length := (List.getElem?_eq_some_iff.1 hp).1
  have dv : 64 * (i / 64) + i % 64 = i := Nat.div_add_mod i 64
  unfold leQ at h
  dsimp only at h
  rw [List.all_map] at h
  have h := List.all_eq_true.1 h (i / 64) (List.mem_range.2 (by have := Nat.div_le_div_right (c := 64) hi.le; simp only [List.size_toArray]; omega))
  simp only [Function.comp, Task.spawn] at h
  have h := List.all_eq_true.1 h (i % 64) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  rw [dv, List.getElem?_toArray, hp] at h
  exact Nat.ble_eq ▸ List.all_eq_true.1 h t (List.mem_range.2 ht)
/-- a rectangle that passed the check against its row, for a larger table -/
theorem row_part {g : GridD} {Z : Setup} {E : Env} {o : ℕ} (R : Rect g One.q15 Z E o) {T Q : Tab} {XS YS : List Side} {p : ℕ × ℕ} {b : ByteArray} (h : fileB (withRow T b) Z E o 1048576 XS YS [p] [] [] false = true)
    (e1 : Q.Y = T.Y) (e2 : Q.oT = T.oT) (e4 : Q.sp = T.sp) (e3 : ∀ k l t, T.tv k l t ≤ Q.tv k l t)
    (H : ∀ t < 1024, rowV b t ≤ Q.rz XS.toArray[p.1]!.c YS.toArray[p.2]!.c XS.toArray[p.1]!.a YS.toArray[p.2]!.a t) :
    Part 12 One.b15 One.q15 Q XS.toArray[p.1]!.c YS.toArray[p.2]!.c XS.toArray[p.1]!.a YS.toArray[p.2]!.a XS.toArray[p.1]!.z YS.toArray[p.2]!.z := by
  obtain ⟨B, dm⟩ := R.ok h p (List.mem_singleton.2 rfl)
  exact ⟨g, Z.ku, 1048576, o, _, R.gL, R.gd, B, dom_mono2 (Q' := withRow T b) e1 e2 e4 e3 H dm, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- **a file whose products are computed once**: its rectangles lie below every table with the same nodes and parts, at least these nodal values and at least the stored raises -/
theorem runU_part {g : GridD} {Z : Setup} {E : Env} {o : ℕ} (R : Rect g One.q15 Z E o) {T : Tab} {XS YS : List Side} {J C : List (ℕ × ℕ)} {S : List ℕ} {co : Bool} {U : List (ByteArray × Bool)}
    (hU : U = runU T Z E o 1048576 XS YS J (strX Z E T.Y XS) (strY Z E T.Y YS)) (h1 : glob T Z E XS YS J C S co = true) (h2 : U.all (fun u => u.2) = true) {d : Array (Thunk ByteArray)} (h3 : leLit d U = true)
    {Q : Tab} (e1 : Q.Y = T.Y) (e2 : Q.oT = T.oT) (e4 : Q.sp = T.sp) (e3 : ∀ k l t, T.tv k l t ≤ Q.tv k l t) (h4 : leQ d Q XS YS J = true) :
    ∀ k ∈ keyZ XS YS J, Part 12 One.b15 One.q15 Q k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := by
  intro k hk
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
  obtain ⟨f, F, hU⟩ : ∃ f : ℕ × ℕ → ByteArray × Bool, (∀ p, (f p).2 = true → fileB (withRow T (f p).1) Z E o 1048576 XS YS [p] [] [] false = true) ∧ U = J.map f :=
    ⟨_, fun p => rowU_ok (p := p) R h1, hU.trans (by unfold runU; rw [List.map_map]; rfl)⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
  have ui : U[i]? = some (f p) := by rw [hU, List.getElem?_map, hi]; rfl
  have ok : (f p).2 = true := List.all_eq_true.1 h2 _ (List.mem_of_getElem? ui)
  exact row_part R (F p ok) e1 e2 e4 e3 fun t ht => (leLit_ok h3 ui ht).trans (leQ_ok h4 hi ht)
/-- its cells and strips -/
theorem runU_ok {g : GridD} {Z : Setup} {E : Env} {o : ℕ} (R : Rect g One.q15 Z E o) {T : Tab} {XS YS : List Side} {J C : List (ℕ × ℕ)} {S : List ℕ} {co : Bool} {U : List (ByteArray × Bool)}
    (hU : U = runU T Z E o 1048576 XS YS J (strX Z E T.Y XS) (strY Z E T.Y YS)) (h1 : glob T Z E XS YS J C S co = true) (h2 : U.all (fun u => u.2) = true) {d : Array (Thunk ByteArray)} (h3 : leLit d U = true)
    {Q : Tab} (e1 : Q.Y = T.Y) (e2 : Q.oT = T.oT) (e4 : Q.sp = T.sp) (e3 : ∀ k l t, T.tv k l t ≤ Q.tv k l t) (h4 : leQ d Q XS YS J = true) :
    (∀ c ∈ C, Cell 12 One.b15 One.q15 Q c.1 c.2) ∧ (∀ c ∈ S, Strip 12 One.b15 One.q15 Q c) ∧ (co = true → Part 12 One.b15 One.q15 Q 0 0 0 0 true true) :=
  glob_ok e4 h1 fun p hp => runU_part R hU h1 h2 h3 e1 e2 e4 e3 h4 _ (List.mem_map.2 ⟨p, hp, rfl⟩)
/-- parts together from several files or chunks -/
theorem covK_ok {Q : Tab} {K : List (RK × Bool × Bool)} {C : List (ℕ × ℕ)} {S : List ℕ} (h : covK Q.sp K C S = true)
    (H : ∀ k ∈ K, Part 12 One.b15 One.q15 Q k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2) :
    (∀ c ∈ C, Cell 12 One.b15 One.q15 Q c.1 c.2) ∧ ∀ c ∈ S, Strip 12 One.b15 One.q15 Q c := by
  unfold covK at h
  dsimp only at h
  simp only [Std.HashSet.contains_ofList] at h
  rw [Bool.and_eq_true] at h
  refine ⟨fun c hc a b ha hb hab => ?_, fun c hc a ha => ?_⟩
  · have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h.1 c hc) a (List.mem_range.2 ha)) b (List.mem_range.2 hb)
    rw [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    rcases h with h | h
    · exact absurd (hab h.1) (by omega)
    · exact H _ (List.contains_iff_mem.1 h)
  · exact H _ (List.contains_iff_mem.1 (List.all_eq_true.1 (List.all_eq_true.1 h.2 c hc) a (List.mem_range.2 ha)))
/-- a slice of the values of `Q` -/
theorem Slice.le_ok {S : Slice} {Q : Tab} (h : S.le Q = true) (k l t : ℕ) : S.tv k l t ≤ Q.tv k l t := by
  by_cases c : (Nat.ble S.k0 k && Nat.ble t 1024) = true
  swap
  · unfold Slice.tv; rw [if_neg c]; exact Nat.zero_le _
  have c' := c
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at c'
  cases e : S.r[k - S.k0]? with
  | none => unfold Slice.tv; rw [if_pos c, e]; exact Nat.zero_le _
  | some x =>
    obtain ⟨l0, n, f⟩ := x
    by_cases b : (Nat.ble l0 l && Nat.blt l (l0 + n)) = true
    swap
    · unfold Slice.tv; rw [if_pos c, e]; dsimp only; rw [if_neg b]; exact Nat.zero_le _
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at b
    unfold Slice.le at h
    rw [List.all_map] at h
    have h := List.all_eq_true.1 h (k - S.k0) (List.mem_range.2 (Array.getElem?_eq_some_iff.1 e).1)
    simp only [Function.comp, Task.spawn, e] at h
    have h := List.all_eq_true.1 h (l - l0) (List.mem_range.2 (by omega))
    have h := List.all_eq_true.1 h t (List.mem_range.2 (by omega))
    rw [show S.k0 + (k - S.k0) = k by omega, show l0 + (l - l0) = l by omega] at h
    exact Nat.ble_eq ▸ h
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.runU_ok
#print axioms SigmaFifteen.Sto.rect_set
#print axioms SigmaFifteen.Sto.Slice.le_ok
#print axioms SigmaFifteen.Sto.runU_part
#print axioms SigmaFifteen.Sto.covK_ok
