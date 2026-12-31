import Solutions.Sigma15.StoK
import Solutions.Sigma15.StoN
/-! # Files of pairs in one pass: soundness -/
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Sx Num
open Pr (Setup)
theorem strX_eq (Z : Setup) (E : Env) (Y : Array ℕ) (XS : List Side) : strX Z E Y XS = sidesC (cellX Z E (Tb.of E.tab)) (XS.map (Side.cells Y)) := sidesP_eq _ _
theorem strY_eq (Z : Setup) (E : Env) (Y : Array ℕ) (YS : List Side) : strY Z E Y YS = sidesC (Sx.cellY Z E (Tb.of E.tab)) (YS.map (Side.cells Y)) := sidesP_eq _ _

theorem hasB_congr {f g : ℕ × ℕ → Rct} (H : ∀ p, (f p).c = (g p).c ∧ (f p).c' = (g p).c' ∧ (f p).a = (g p).a ∧ (f p).b = (g p).b ∧ (f p).zp = (g p).zp ∧ (f p).zq = (g p).zq)
    (J : List (ℕ × ℕ)) (c c' a b : ℕ) (zp zq : Bool) : hasB (J.map f) c c' a b zp zq = hasB (J.map g) c c' a b zp zq := by
  unfold hasB
  rw [List.any_map, List.any_map]
  congr 1
  funext p
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H p
  simp only [Function.comp, h1, h2, h3, h4, h5, h6]
theorem covB_congr {Q : Tab} {f g : ℕ × ℕ → Rct} (H : ∀ p, (f p).c = (g p).c ∧ (f p).c' = (g p).c' ∧ (f p).a = (g p).a ∧ (f p).b = (g p).b ∧ (f p).zp = (g p).zp ∧ (f p).zq = (g p).zq)
    (J : List (ℕ × ℕ)) (c c' : ℕ) : covB Q (J.map f) c c' = covB Q (J.map g) c c' := by
  unfold covB
  dsimp only
  rw [List.filter_map, List.filter_map]
  have e : ((fun J : Rct => J.c.beq c && J.c'.beq c') ∘ f) = ((fun J : Rct => J.c.beq c && J.c'.beq c') ∘ g) := by
    funext p; simp only [Function.comp, (H p).1, (H p).2.1]
  rw [e]
  simp only [hasB_congr H]
theorem covZ_congr {Q : Tab} {f g : ℕ × ℕ → Rct} (H : ∀ p, (f p).c = (g p).c ∧ (f p).c' = (g p).c' ∧ (f p).a = (g p).a ∧ (f p).b = (g p).b ∧ (f p).zp = (g p).zp ∧ (f p).zq = (g p).zq)
    (J : List (ℕ × ℕ)) (c : ℕ) : covZ Q (J.map f) c = covZ Q (J.map g) c := by
  unfold covZ
  simp only [hasB_congr H]
/-- **a successful check of a file is a successful `fileB`** -/
theorem fileS_ok {Q : Tab} {Z : Setup} {E : Env} {o kd : ℕ} {XS YS : List Side} {J C : List (ℕ × ℕ)} {S : List ℕ} {co : Bool}
    (h : fileS Q Z E o kd XS YS J C S co (strX Z E Q.Y XS) (strY Z E Q.Y YS) = true) : fileB Q Z E o kd XS YS J C S co = true := by
  rw [strX_eq, strY_eq] at h
  unfold fileS at h
  extract_lets w F XA YA l at h
  have K : ∀ p : ℕ × ℕ, (rct0 Q Z.P.k XA[p.1]! YA[p.2]!).c = (rct Q o Z.ku kd Z.P.k XA[p.1]! YA[p.2]!).c ∧ (rct0 Q Z.P.k XA[p.1]! YA[p.2]!).c' = (rct Q o Z.ku kd Z.P.k XA[p.1]! YA[p.2]!).c' ∧
      (rct0 Q Z.P.k XA[p.1]! YA[p.2]!).a = (rct Q o Z.ku kd Z.P.k XA[p.1]! YA[p.2]!).a ∧ (rct0 Q Z.P.k XA[p.1]! YA[p.2]!).b = (rct Q o Z.ku kd Z.P.k XA[p.1]! YA[p.2]!).b ∧
      (rct0 Q Z.P.k XA[p.1]! YA[p.2]!).zp = (rct Q o Z.ku kd Z.P.k XA[p.1]! YA[p.2]!).zp ∧ (rct0 Q Z.P.k XA[p.1]! YA[p.2]!).zq = (rct Q o Z.ku kd Z.P.k XA[p.1]! YA[p.2]!).zq :=
    fun p => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have eJ : (jbs Q o Z.ku kd Z.P.k XA YA J).map Jb.r = J.map fun p => rct Q o Z.ku kd Z.P.k XA[p.1]! YA[p.2]! := by
    unfold jbs; rw [List.map_map]; rfl
  have cz : covZ Q l = covZ Q ((jbs Q o Z.ku kd Z.P.k XA YA J).map Jb.r) := by funext c; rw [eJ]; exact covZ_congr K J c
  rw [cz] at h
  simp only [l, covB_congr K, hasB_congr K, ← eJ] at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h, hm⟩ := h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  split at hm
  swap
  · exact absurd hm (by simp)
  rename_i A B eA eB
  rw [List.all_map] at hm
  have hm : ∀ p ∈ J, oneS Q Z o (o + w.c' + w.c) kd F XA YA A.toArray B.toArray p = true := fun p hp => List.all_eq_true.1 hm p hp
  have hj : ∀ j ∈ jbs Q o Z.ku kd Z.P.k XA YA J, ∃ p ∈ J, j = ⟨p.1, p.2, rct Q o Z.ku kd Z.P.k XA[p.1]! YA[p.2]!⟩ := fun j hj => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hj
    exact ⟨p, hp, rfl⟩
  unfold fileB fitB strB runManyC
  dsimp only
  rw [eA, eB]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, ?_⟩, h3⟩, h4⟩, ⟨⟨⟨h6, h7⟩, ?_⟩, h8⟩, h9⟩, h5⟩, h10, ?_⟩
  · refine List.all_eq_true.2 fun j k => ?_
    obtain ⟨p, hp, rfl⟩ := hj j k
    have := hm p hp
    unfold oneS at this
    simp only [Bool.and_eq_true] at this ⊢
    exact this.1.1
  · refine List.all_eq_true.2 fun j k => ?_
    obtain ⟨p, hp, rfl⟩ := hj j k
    have := hm p hp
    unfold oneS at this
    simp only [Bool.and_eq_true] at this ⊢
    exact this.1.2
  · refine List.all_eq_true.2 fun r k => ?_
    obtain ⟨j, k', rfl⟩ := List.mem_map.1 k
    obtain ⟨p, hp, rfl⟩ := hj j k'
    have := hm p hp
    unfold oneS at this
    rw [Bool.and_eq_true] at this
    exact this.2

/-! ## Another table with at least these raises -/
theorem domC_mono {n o ku kd oT D E : ℕ} {G tt r r' : Array ℕ} (H : ∀ t : ℕ, r[t]! ≤ r'[t]!) (h : domC n o ku kd oT G D tt E r = true) : domC n o ku kd oT G D tt E r' = true := by
  unfold domC at h ⊢
  dsimp only at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro m hm
  have := h m hm
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at this ⊢
  have k := H (m / (max n 2048 / 2048))
  exact ⟨this.1.trans (by gcongr), this.2.trans (by gcongr)⟩
theorem dom_mono {Q Q' : Tab} (e1 : Q.Y = Q'.Y) (e2 : Q.oT = Q'.oT) (e3 : Q.tv = Q'.tv) (e4 : Q.sp = Q'.sp) (H : ∀ c c' a b t, t < 1024 → Q'.rz c c' a b t ≤ Q.rz c c' a b t)
    {o ku kd : ℕ} {J : Rct} (h : Q'.dom o ku kd J = true) : Q.dom o ku kd J = true := by
  unfold Tab.dom at h ⊢
  rw [e1, e2, e3, e4]
  dsimp only at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, List.all_eq_true.2 fun e he => List.all_eq_true.2 fun e' he' => domC_mono (fun t => ?_) (List.all_eq_true.1 (List.all_eq_true.1 h.2 e he) e' he')⟩
  by_cases k : t < 1024
  · simpa [k] using H _ _ _ _ t k
  · simp [k]
theorem Part.mono {L : ℕ} {bd : ℕ → ℝ} {q : ℕ → Quad} {Q Q' : Tab} (e1 : Q.Y = Q'.Y) (e2 : Q.oT = Q'.oT) (e3 : Q.tv = Q'.tv) (e4 : Q.sp = Q'.sp)
    (H : ∀ c c' a b t, t < 1024 → Q'.rz c c' a b t ≤ Q.rz c c' a b t) {c c' a b : ℕ} {zp zq : Bool} (h : Part L bd q Q' c c' a b zp zq) : Part L bd q Q c c' a b zp zq := by
  obtain ⟨g, ku, kd, o, J, h1, h2, h3, h4, h5⟩ := h
  exact ⟨g, ku, kd, o, J, h1, h2, h3, dom_mono e1 e2 e3 e4 H h4, h5⟩
theorem Rows.le_ok {R : Rows} {Q : Tab} (h : R.le Q = true) (c c' a b t : ℕ) (ht : t < 1024) : R.rz c c' a b t ≤ Q.rz c c' a b t := by
  unfold Rows.rz
  dsimp only
  split_ifs with e
  swap
  · exact Nat.zero_le _
  generalize R.ix.getD (c, c', a, b) R.K.size = r at e ⊢
  have hr : r < R.K.size := by
    by_contra k
    rw [Array.getElem?_eq_none (by omega)] at e
    exact absurd e (by simp)
  unfold Rows.le at h
  dsimp only at h
  rw [List.all_map] at h
  have h := List.all_eq_true.1 h (r / 64) (List.mem_range.2 (by have := Nat.div_le_div_right (c := 64) hr.le; omega))
  simp only [Function.comp, Task.spawn] at h
  have h := List.all_eq_true.1 h (r % 64) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  rw [show 64 * (r / 64) + r % 64 = r from Nat.div_add_mod r 64, e] at h
  exact Nat.ble_eq ▸ List.all_eq_true.1 h t (List.mem_range.2 ht)
/-- **what a file of pairs gives**: its cells and strips lie below every table with the same nodes and at least the raises `R` -/
def Good (T : Tab) (R : Rows) (C : List (ℕ × ℕ)) (S : List ℕ) (co : Bool) : Prop :=
  (∀ c ∈ C, Cell 12 One.b15 One.q15 (R.tab T) c.1 c.2) ∧ (∀ c ∈ S, Strip 12 One.b15 One.q15 (R.tab T) c) ∧ (co = true → Part 12 One.b15 One.q15 (R.tab T) 0 0 0 0 true true)
theorem Good.use {T Q : Tab} {R : Rows} {C : List (ℕ × ℕ)} {S : List ℕ} {co : Bool} (h : Good T R C S co) (e1 : Q.Y = T.Y) (e2 : Q.oT = T.oT) (e3 : Q.tv = T.tv) (e4 : Q.sp = T.sp)
    (hR : R.le Q = true) :
    (∀ c ∈ C, Cell 12 One.b15 One.q15 Q c.1 c.2) ∧ (∀ c ∈ S, Strip 12 One.b15 One.q15 Q c) ∧ (co = true → Part 12 One.b15 One.q15 Q 0 0 0 0 true true) := by
  have H := Rows.le_ok hR
  refine ⟨fun c hc a b ha hb hab => ?_, fun c hc a ha => ?_, fun hc => Part.mono (Q' := R.tab T) e1 e2 e3 e4 H (h.2.2 hc)⟩
  · exact Part.mono (Q' := R.tab T) e1 e2 e3 e4 H (h.1 c hc a b (e4 ▸ ha) (e4 ▸ hb) hab)
  · exact Part.mono (Q' := R.tab T) e1 e2 e3 e4 H (h.2.1 c hc a (e4 ▸ ha))
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.fileS_ok
#print axioms SigmaFifteen.Sto.Good.use
