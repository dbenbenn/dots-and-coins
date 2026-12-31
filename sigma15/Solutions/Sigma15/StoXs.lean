import Solutions.Sigma15.StoX
/-! # A file of pairs without some of its rectangles

`runF_ok` needs the raises of a table to be at least the rows of the whole file. Rectangles that were computed once more with finer steps have lower raises;
the file then still proves all its other rectangles (`runF_part_skip`). -/
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Tri Tri.K Num Sx Pr
/-- the stored rows are not above the raises of `Q` for the parts `ks`, except the parts `sk` -/
def leKs (d : Array (Thunk ByteArray)) (Q : Tab) (sk ks : List RK) : Bool :=
  let R : Rows := ⟨#[], Std.HashMap.emptyWithCapacity 0, d⟩; let ks := ks.toArray; let H := Std.HashSet.ofList sk
  ((List.range (ks.size / 64 + 1)).map fun i => Task.spawn fun _ => (List.range 64).all fun j => match ks[64 * i + j]? with
    | none => true
    | some k => H.contains k || (List.range 1024).all fun t => Nat.ble (R.val (64 * i + j) t) (Q.rz k.1 k.2.1 k.2.2.1 k.2.2.2 t)).all Task.get
theorem leKs_ok {d : Array (Thunk ByteArray)} {Q : Tab} {sk ks : List RK} (h : leKs d Q sk ks = true) {i : ℕ} {k : RK} (hk : ks[i]? = some k) (hs : sk.contains k = false) {t : ℕ} (ht : t < 1024) :
    (⟨#[], Std.HashMap.emptyWithCapacity 0, d⟩ : Rows).val i t ≤ Q.rz k.1 k.2.1 k.2.2.1 k.2.2.2 t := by
  have hi : i < ks.length := (List.getElem?_eq_some_iff.1 hk).1
  have dv : 64 * (i / 64) + i % 64 = i := Nat.div_add_mod i 64
  unfold leKs at h
  dsimp only at h
  rw [List.all_map] at h
  have h := List.all_eq_true.1 h (i / 64) (List.mem_range.2 (by have := Nat.div_le_div_right (c := 64) hi.le; simp only [List.size_toArray]; omega))
  simp only [Function.comp, Task.spawn] at h
  have h := List.all_eq_true.1 h (i % 64) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  rw [dv, List.getElem?_toArray, hk] at h
  dsimp only at h
  rw [Std.HashSet.contains_ofList, hs, Bool.false_or] at h
  exact Nat.ble_eq ▸ List.all_eq_true.1 h t (List.mem_range.2 ht)
section
variable {g : GridD} {Z : Setup} {E : Env} {o : ℕ} (R : Rect g One.q15 Z E o) {T : Tab} {kx : Bool} {K : List Side} {L : List Chunk} {D : List (ℕ × ℕ)} {DS : List ℕ} {U : List (ByteArray × Bool)}
    (hU : U = runF kx T Z E o 1048576 K (kept kx Z E T.Y K) L) (h1 : globF kx T Z E K L D DS = true) (h2 : U.all (fun u => u.2) = true) {d : Array (Thunk ByteArray)} (h3 : leLit d U = true)
    {Q : Tab} (e1 : Q.Y = T.Y) (e2 : Q.oT = T.oT) (e4 : Q.sp = T.sp) (e3 : ∀ k l t, T.tv k l t ≤ Q.tv k l t) {sk : List RK} (h4 : leKs d Q sk (keysF kx K L) = true)
include R hU h1 h2 h3 e1 e2 e4 e3 h4
theorem runF_rect_skip {c : Chunk} (hc : c ∈ L) {p : ℕ × ℕ} (hp : p ∈ c.J.flatten) (hs : sk.contains (keyU (c.X kx K).toArray (c.Y kx K).toArray p) = false) :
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
  exact row_part R (F c hc p (List.all_eq_true.1 h2 _ (List.mem_of_getElem? u))) e1 e2 e4 e3 fun t ht => (leLit_ok h3 u ht).trans (leKs_ok h4 k hs ht)
/-- the rectangles of a file that are not among `sk` -/
def allS (kx : Bool) (K : List Side) (L : List Chunk) (sk : List RK) : List (RK × Bool × Bool) := let H := Std.HashSet.ofList sk; (allF kx K L).filter fun k => !H.contains k.1
theorem runF_part_skip : ∀ k ∈ allS kx K L sk, Part 12 One.b15 One.q15 Q k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := by
  intro k hk
  unfold allS at hk
  obtain ⟨hk, hs⟩ := List.mem_filter.1 hk
  rw [Std.HashSet.contains_ofList] at hs
  obtain ⟨c, hc, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
  exact runF_rect_skip R hU h1 h2 h3 e1 e2 e4 e3 h4 hc hp (by rw [Bool.not_eq_true'] at hs; exact hs)
end
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.runF_part_skip
