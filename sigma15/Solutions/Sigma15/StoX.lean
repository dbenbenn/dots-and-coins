import Solutions.Sigma15.StoV
/-! # Files of pairs with one kept side: soundness -/
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Tri Tri.K Num Sx Pr
/-! ## Packed strings -/
theorem pkS_get {β : Type} {e : Pr.Str → Pr.Str} {g : Array Pr.Str → β} (h : ∀ S, g (S.map e) = g S) (S : Array Pr.Str) : (pkS e g S).get () = g S := by
  unfold pkS; dsimp only; split_ifs with h1
  · unfold mkPk; dsimp only; rw [h1, h]
  · rfl
theorem nthS_map {e : Pr.Str → Pr.Str} (h : e Str.zero = Str.zero) (S : Array Pr.Str) (i : ℕ) : nthS (S.map e) i = e (nthS S i) := by
  unfold nthS; rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases S[i]? with
  | none => exact h.symm
  | some x => rfl
theorem xcell_eX (P : Plan) (J : List Job) (S : Array Pr.Str) : xcell P J (S.map eX) = xcell P J S := by
  unfold xcell; simp only [nthS_map (e := eX) rfl]; rfl
theorem ycell_eY (P : Plan) (J : List Job) (S : Array Pr.Str) : ycell P J (S.map eY) = ycell P J S := by
  unfold ycell; simp only [nthS_map (e := eY) rfl]; rfl
theorem cellXK_get (Z : Setup) (E : Env) (tb : Sx.Tb) (c : Cl) : (cellXK Z E tb c).map (fun p => p.get ()) = cellX Z E tb c := by
  unfold cellXK cellX; dsimp only
  cases fineS E.tab tb (E.K * 2 ^ Z.P.k) E.B c E.oX with
  | none => rfl
  | some F =>
    dsimp only
    cases cellF (2 ^ Z.P.k) E.K Z.U (keysB E.B) F E.R with
    | none => rfl
    | some S => exact congrArg some (pkS_get (fun S => Prod.ext (xcell_eX _ _ S) rfl) S)
theorem cellYK_get (Z : Setup) (E : Env) (tb : Sx.Tb) (c : Cl) : (cellYK Z E tb c).map (fun p => p.get ()) = Sx.cellY Z E tb c := by
  unfold cellYK Sx.cellY; dsimp only
  cases fineS E.tab tb (E.K * 2 ^ Z.P.k) E.B' c E.oY with
  | none => rfl
  | some F =>
    dsimp only
    cases cellF (2 ^ Z.P.k) E.K Z.U (keysB E.B') F E.R' with
    | none => rfl
    | some S => exact congrArg some (pkS_get (fun S => ycell_eY _ _ S) S)
theorem seqO_pk {α : Type} {f : Cl → Option α} {f' : Cl → Option (Pk α)} (h : ∀ c, (f' c).map (fun p => p.get ()) = f c) : ∀ s : List SideC,
    (seqO (s.map fun c => Task.spawn fun _ => (f' c.c).map fun x => (c, x))).map load = sideC f s
  | [] => rfl
  | c :: X => by
    have ih := seqO_pk h X
    have e : (Task.spawn fun _ => (f' c.c).map fun x => (c, x)).get = (f' c.c).map fun x => (c, x) := rfl
    rw [List.map_cons, seqO, sideC, ← ih, e, ← h c.c]
    cases f' c.c with
    | none => rfl
    | some x => cases seqO (X.map fun c => Task.spawn fun _ => (f' c.c).map fun x => (c, x)) with
      | none => rfl
      | some T => rfl
theorem sidesK_ok {α : Type} {f : Cl → Option α} {f' : Cl → Option (Pk α)} (h : ∀ c, (f' c).map (fun p => p.get ()) = f c) : ∀ S : List (List SideC),
    (sidesK f' S).map (List.map load) = sidesC f S
  | [] => rfl
  | s :: X => by
    have ih := sidesK_ok h X
    unfold sidesK at ih ⊢
    rw [List.map_cons, seqL, sidesC, ← ih, ← seqO_pk h s]
    cases seqO (s.map fun c => Task.spawn fun _ => (f' c.c).map fun x => (c, x)) with
    | none => rfl
    | some x => cases seqL (X.map fun s => s.map fun c => Task.spawn fun _ => (f' c.c).map fun x => (c, x)) <;> rfl
/-- a kept side of a list, unpacked -/
theorem kept_get {α : Type} {S : Option (List (List (SideC × Pk α)))} {T : Option (List (List (SideC × α)))} (h : S.map (List.map load) = T) (k : ℕ) :
    (S.getD []).toArray[k]?.map load = (T.getD []).toArray[k]? := by
  subst h; cases S <;> simp
/-! ## A chunk is a file -/
theorem rowS_eq (Q : Tab) (Z : Setup) (o o' kd : ℕ) (F : Num.Fmt) (XS YS : Array Side) (A : Array (List (SideC × XCell × Int × Int))) (B : Array (List (SideC × YCell))) (p : ℕ × ℕ) :
    rowS Q Z o o' kd F XS YS A[p.1]? B[p.2]? p = rowU Q Z o o' kd F XS YS A B p := by
  unfold rowS rowU; rfl
/-- products without the strings of the cells -/
def slim (P : PT) : PT := P.map fun c => ((c.1.1, sX c.1.2.1, c.1.2.2), c.2.map fun d => ((d.1.1, sY d.1.2), d.2))
theorem ptsY_eq (Z : Setup) : ∀ (D : List (SideC × Pk YCell)) (xs : List (List (SideC × XCell × Int × Int))), ptsY Z D xs = xs.map fun X => slim (prods Z X (load D))
  | [], xs => by simp [ptsY, slim, prods, load]
  | d :: D, xs => by
    rw [ptsY, ptsY_eq Z D xs]
    simp only [List.zipWith_map, List.zipWith_self, slim, prods, load, List.map_map, List.map_cons]
    refine List.map_congr_left fun X _ => List.map_congr_left fun c _ => ?_
    simp only [Function.comp, List.map_cons, List.map_map]
theorem ptsX_eq (Z : Setup) : ∀ (D : List (SideC × Pk (XCell × Int × Int))) (ys : List (List (SideC × YCell))), ptsX Z D ys = ys.map fun Y => slim (prods Z (load D) Y)
  | [], ys => by simp [ptsX, slim, prods, load]
  | d :: D, ys => by
    rw [ptsX, ptsX_eq Z D ys]
    simp only [List.zipWith_map, List.zipWith_self, slim, prods, load, List.map_map, List.map_cons]
    try (refine List.map_congr_left fun X _ => ?_; simp only [Function.comp, List.map_map])
    try rfl
theorem rectT_slim (Z : Setup) (o : ℕ) (P : PT) (a b c d : ℕ) : rectT Z o (slim P) a b c d = rectT Z o P a b c d := by
  unfold rectT slim
  rw [List.all_map]
  congr 1
  funext c
  simp only [Function.comp, List.all_map]
  rfl
theorem needT_slim (Z : Setup) (o kd : ℕ) (r : Rct) (P : PT) : needT Z o kd r (slim P) = needT Z o kd r P := by
  unfold needT slim
  simp only [List.foldl_map]
theorem rowP_eq (Q : Tab) (Z : Setup) (o o' kd : ℕ) (F : Num.Fmt) (XS YS : Array Side) (p : ℕ × ℕ) (X : List (SideC × XCell × Int × Int)) (Y : List (SideC × YCell)) :
    rowP Q Z o o' kd F XS YS p (slim (prods Z X Y)) = rowS Q Z o o' kd F XS YS (some X) (some Y) p := by
  unfold rowP rowS oneT
  simp only [needT_slim, rectT_slim]
  have e : ((slim (prods Z X Y)).any fun c => c.2.any fun d => !Pr.rangeOK Z.P c.1.2.1 d.1.2) = X.any fun c => Y.any fun d => !Pr.rangeOK Z.P c.2.1 d.2 := by
    unfold slim prods
    rw [List.any_map, List.any_map]
    congr 1
    funext c
    simp only [Function.comp, List.any_map]
    rfl
  rw [e]
theorem grpY_eq (Q : Tab) (Z : Setup) (o o' kd : ℕ) (F : Num.Fmt) (XS YS : Array Side) (A : Array (List (SideC × XCell × Int × Int))) (B : Array (List (SideC × Pk YCell))) (g : List (ℕ × ℕ)) :
    grpY Q Z o o' kd F XS YS A B g = g.map fun p => rowS Q Z o o' kd F XS YS A[p.1]? (B[p.2]?.map load) p := by
  unfold grpY
  dsimp only
  split_ifs with h
  swap
  · rfl
  rw [ptsY_eq, List.map_map, List.zipWith_map_right, List.zipWith_self]
  refine List.map_congr_left fun p hp => ?_
  have h := List.all_eq_true.1 h p hp
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Option.isSome_iff_exists, Option.isSome_iff_exists] at h
  obtain ⟨⟨e, x, hx⟩, y, hy⟩ := h
  simp only [Function.comp]
  rw [rowP_eq, e, hx, hy]
  rfl
theorem grpX_eq (Q : Tab) (Z : Setup) (o o' kd : ℕ) (F : Num.Fmt) (XS YS : Array Side) (A : Array (List (SideC × Pk (XCell × Int × Int)))) (B : Array (List (SideC × YCell))) (g : List (ℕ × ℕ)) :
    grpX Q Z o o' kd F XS YS A B g = g.map fun p => rowS Q Z o o' kd F XS YS (A[p.1]?.map load) B[p.2]? p := by
  unfold grpX
  dsimp only
  split_ifs with h
  swap
  · rfl
  rw [ptsX_eq, List.map_map, List.zipWith_map_right, List.zipWith_self]
  refine List.map_congr_left fun p hp => ?_
  have h := List.all_eq_true.1 h p hp
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Option.isSome_iff_exists, Option.isSome_iff_exists] at h
  obtain ⟨⟨e, x, hx⟩, y, hy⟩ := h
  simp only [Function.comp]
  rw [rowP_eq, e, hx, hy]
  rfl
theorem runK_eq (kx : Bool) (Q : Tab) (Z : Setup) (E : Env) (o kd : ℕ) (K : List Side) (c : Chunk) :
    runK kx Q Z E o kd K (kept kx Z E Q.Y K) c = runU Q Z E o kd (c.X kx K) (c.Y kx K) c.J.flatten (strX Z E Q.Y (c.X kx K)) (strY Z E Q.Y (c.Y kx K)) := by
  unfold runU
  simp only [List.map_map]
  cases kx with
  | false =>
    unfold runK
    simp only [Chunk.X, Chunk.Y, kept, List.map_map]
    rw [List.map_flatten]
    congr 1
    refine List.map_congr_left fun g _ => ?_
    refine (grpY_eq _ _ _ _ _ _ _ _ _ _ g).trans (List.map_congr_left fun p _ => ?_)
    have H := kept_get (sidesK_ok (cellYK_get Z E (Tb.of E.tab)) (K.map (Side.cells Q.Y)))
    rw [H, ← strY_eq, rowS_eq]
    rfl
  | true =>
    unfold runK
    simp only [Chunk.X, Chunk.Y, kept, List.map_map]
    rw [List.map_flatten]
    congr 1
    refine List.map_congr_left fun g _ => ?_
    refine (grpX_eq _ _ _ _ _ _ _ _ _ _ g).trans (List.map_congr_left fun p _ => ?_)
    have H := kept_get (sidesK_ok (cellXK_get Z E (Tb.of E.tab)) (K.map (Side.cells Q.Y)))
    rw [H, ← strX_eq, rowS_eq]
    rfl
/-! ## The file -/
/-- the two lists of a file have the same order -/
theorem flat_idx {α β γ δ : Type} (J : α → List β) (f : α → β → γ) (g : α → β → δ) {c : α} {p : β} : ∀ {L : List α}, c ∈ L → p ∈ J c →
    ∃ i : ℕ, ((L.map fun c => (J c).map (f c)).flatten)[i]? = some (f c p) ∧ (L.flatMap fun c => (J c).map (g c))[i]? = some (g c p)
  | [], h, _ => by simp at h
  | a :: L, h, hp => by
    rcases List.mem_cons.1 h with rfl | h
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
      have il : i < (J c).length := (List.getElem?_eq_some_iff.1 hi).1
      refine ⟨i, ?_, ?_⟩
      · rw [List.map_cons, List.flatten_cons, List.getElem?_append_left (by simpa using il), List.getElem?_map, hi]; rfl
      · rw [List.flatMap_cons, List.getElem?_append_left (by simpa using il), List.getElem?_map, hi]; rfl
    · obtain ⟨i, h1, h2⟩ := flat_idx J f g h hp
      refine ⟨(J a).length + i, ?_, ?_⟩
      · rw [List.map_cons, List.flatten_cons, List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left, h1]
      · rw [List.flatMap_cons, List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left, h2]
theorem leK_ok {d : Array (Thunk ByteArray)} {Q : Tab} {ks : List RK} (h : leK d Q ks = true) {i : ℕ} {k : RK} (hk : ks[i]? = some k) {t : ℕ} (ht : t < 1024) :
    (⟨#[], Std.HashMap.emptyWithCapacity 0, d⟩ : Rows).val i t ≤ Q.rz k.1 k.2.1 k.2.2.1 k.2.2.2 t := by
  have hi : i < ks.length := (List.getElem?_eq_some_iff.1 hk).1
  have dv : 64 * (i / 64) + i % 64 = i := Nat.div_add_mod i 64
  unfold leK at h
  dsimp only at h
  rw [List.all_map] at h
  have h := List.all_eq_true.1 h (i / 64) (List.mem_range.2 (by have := Nat.div_le_div_right (c := 64) hi.le; simp only [List.size_toArray]; omega))
  simp only [Function.comp, Task.spawn] at h
  have h := List.all_eq_true.1 h (i % 64) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  rw [dv, List.getElem?_toArray, hk] at h
  exact Nat.ble_eq ▸ List.all_eq_true.1 h t (List.mem_range.2 ht)
/-- all parts of a file -/
def allF (kx : Bool) (K : List Side) (L : List Chunk) : List (RK × Bool × Bool) := L.flatMap fun c => keyZ (c.X kx K) (c.Y kx K) c.J.flatten
section
variable {g : GridD} {Z : Setup} {E : Env} {o : ℕ} (R : Rect g One.q15 Z E o) {T : Tab} {kx : Bool} {K : List Side} {L : List Chunk} {D : List (ℕ × ℕ)} {DS : List ℕ} {U : List (ByteArray × Bool)}
    (hU : U = runF kx T Z E o 1048576 K (kept kx Z E T.Y K) L) (h1 : globF kx T Z E K L D DS = true) (h2 : U.all (fun u => u.2) = true) {d : Array (Thunk ByteArray)} (h3 : leLit d U = true)
    {Q : Tab} (e1 : Q.Y = T.Y) (e2 : Q.oT = T.oT) (e4 : Q.sp = T.sp) (e3 : ∀ k l t, T.tv k l t ≤ Q.tv k l t) (h4 : leK d Q (keysF kx K L) = true)
include R hU h1 h2 h3 e1 e2 e4 e3 h4
theorem runF_rect {c : Chunk} (hc : c ∈ L) {p : ℕ × ℕ} (hp : p ∈ c.J.flatten) :
    Part 12 One.b15 One.q15 Q (c.X kx K).toArray[p.1]!.c (c.Y kx K).toArray[p.2]!.c (c.X kx K).toArray[p.1]!.a (c.Y kx K).toArray[p.2]!.a (c.X kx K).toArray[p.1]!.z (c.Y kx K).toArray[p.2]!.z := by
  unfold globF at h1
  rw [Bool.and_eq_true, List.all_map] at h1
  have G := fun c hc => List.all_eq_true.1 h1.1 c hc
  simp only [Function.comp, Task.spawn] at G
  obtain ⟨f, F, eU⟩ : ∃ f : Chunk → ℕ × ℕ → ByteArray × Bool, (∀ c ∈ L, ∀ p, (f c p).2 = true → fileB (withRow T (f c p).1) Z E o 1048576 (c.X kx K) (c.Y kx K) [p] [] [] false = true) ∧ U = (L.map fun c => c.J.flatten.map (f c)).flatten :=
    ⟨_, fun c hc p => rowU_ok (p := p) R (G c hc), hU.trans (by
      unfold runF
      congr 1
      refine List.map_congr_left fun c _ => ?_
      rw [runK_eq]
      unfold runU
      rw [List.map_map]
      rfl)⟩
  obtain ⟨i, u, k⟩ := flat_idx (fun c : Chunk => c.J.flatten) f (fun c => keyU (c.X kx K).toArray (c.Y kx K).toArray) hc hp
  rw [← eU] at u
  exact row_part R (F c hc p (List.all_eq_true.1 h2 _ (List.mem_of_getElem? u))) e1 e2 e4 e3 fun t ht => (leLit_ok h3 u ht).trans (leK_ok h4 k ht)
theorem runF_part : ∀ k ∈ allF kx K L, Part 12 One.b15 One.q15 Q k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := by
  intro k hk
  obtain ⟨c, hc, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
  exact runF_rect R hU h1 h2 h3 e1 e2 e4 e3 h4 hc hp
/-- **a file with one kept side**: the cells, the strips and the corner of its chunks, and those that several chunks cover together, lie below every table with the same nodes and parts, at least
these nodal values and at least the stored raises -/
theorem runF_ok : (∀ c ∈ L.flatMap Chunk.C ++ D, Cell 12 One.b15 One.q15 Q c.1 c.2) ∧ (∀ c ∈ L.flatMap Chunk.S ++ DS, Strip 12 One.b15 One.q15 Q c) ∧ (L.any Chunk.co = true → Part 12 One.b15 One.q15 Q 0 0 0 0 true true) := by
  have H := h1
  unfold globF at H
  rw [Bool.and_eq_true, List.all_map] at H
  have G := fun c hc => glob_ok (Q := Q) e4 (List.all_eq_true.1 H.1 c hc) fun p hp => runF_rect R hU h1 h2 h3 e1 e2 e4 e3 h4 hc hp
  have M := covK_ok (Q := Q) (e4 ▸ H.2) fun k hk => by
    obtain ⟨c, hc, hk⟩ := List.mem_flatMap.1 hk
    split_ifs at hk
    · exact runF_part R hU h1 h2 h3 e1 e2 e4 e3 h4 k (List.mem_flatMap.2 ⟨c, hc, hk⟩)
    · simp at hk
  refine ⟨fun c h => ?_, fun c h => ?_, fun h => ?_⟩
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
      exact (G a ha).1 c h
    · exact M.1 c h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
      exact (G a ha).2.1 c h
    · exact M.2 c h
  · obtain ⟨a, ha, h⟩ := List.any_eq_true.1 h
    exact (G a ha).2.2 h
end
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.runF_ok
#print axioms SigmaFifteen.Sto.runF_part
