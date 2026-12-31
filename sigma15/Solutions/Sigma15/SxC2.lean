import Solutions.Sigma15.SxC1
/-!
# Records of the string program: ranges and tangent arcs
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num hiding Fmt posE endP endOK sq
open SigmaFifteen.NF.Rg
open SigmaFifteen.Num.Rg (Yof Pts nb)
open MeasureTheory SigmaFourteen Arcs Ends Tile
open SigmaFifteen.NF (Fmt posE endP endOK)
variable {tab : ℕ} {b : Box} {C : Cell} {S : Set (PQ × ℝ × ℝ)} {F : Fmt} {idx : ℕ}

theorem TU_nf : NF.TU = TU := by decide
theorem STEP_nf : NF.STEP = STEP := rfl
theorem chk_ok {r : Rc} (h : r.chk.kind ≠ 9) : r.chk = r ∧ r.sl ≤ r.sh ∧ r.el ≤ r.eh ∧ r.sh ≤ r.eh ∧ r.sl ≤ r.el ∧ r.sl < r.eh ∧ r.eh < r.sl + NF.TU ∧ r.eh < 2 ^ 44 := by
  rw [TU_nf]
  unfold Rc.chk at h ⊢
  split_ifs at h ⊢ with c
  · exact ⟨rfl, c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, by have := c.2.2.2.2.2.2; omega⟩
  · exact absurd rfl h
theorem chk_bad (r : Rc) (h : r.chk.kind = 9) (P : Prop) : r.chk.kind = 9 ∨ P := Or.inl h

/-- a range from table angles -/
theorem cruRec_ok (hF : F.OK) (ht : TabOK tab) (hb : b.OKS S) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) (ol il ir or' : ℕ) (inn : Bool) :
    (cruRec tab b C idx ol il ir or' inn).kind = 9 ∨ RcOK F C S idx (cruRec tab b C idx ol il ir or' inn) := by
  obtain ⟨sh, esh⟩ : ∃ sh, sh = (if inn then il else or') * STEP := ⟨_, rfl⟩
  obtain ⟨el, eel⟩ : ∃ el, el = (if inn then ir else ol) * STEP := ⟨_, rfl⟩
  unfold cruRec
  rw [← esh, ← eel]
  split_ifs with c
  swap
  · exact Or.inl rfl
  by_cases h9 : (Rc.chk ⟨3, ol * STEP, sh, el, or' * STEP, En.bad, En.bad, tan0⟩).kind = 9
  · exact Or.inl h9
  refine Or.inr ?_
  obtain ⟨e, o1, o2, o3, o4, o5, o6, o7⟩ := chk_ok h9
  rw [e]
  dsimp only at o1 o2 o3 o4 o5 o6 o7
  obtain ⟨-, t1, v1, t2, v2, t3⟩ := c
  refine ⟨fun h => by simp at h, fun _ => ⟨o1, o2, o3, o4, o5, o6, o7⟩, fun _ => ?_, fun h => by simp at h, fun h => by simp at h⟩
  intro y hy p hp
  obtain ⟨u, v, hS⟩ := id hy
  obtain ⟨-, -, hlo, -, hex⟩ := hb.pts y u v hS
  have w1 := outside_sound' ht hb hC hi ha t1 hS hp
  have w2 := outside_sound' ht hb hC hi ha t2 hS hp
  have w3 := (side_sound' ht hb hC hi ha (by norm_num) v1 hS).2 rfl
  have w4 := (side_sound' ht hb hC hi ha (by norm_num) v2 hS).1 rfl
  rw [tang_rad, STEP_nf] at w1 w2 w3 w4
  obtain ⟨e1, e2, e3, e4⟩ := ends_cru (i := idx) (sl := ol * STEP) (eh := or' * STEP) hF hC hp hex hlo o5.le o6 w3 w4 w1 w2
  dsimp only
  cases inn
  · simp only [Bool.false_eq_true, if_false] at esh eel
    rw [esh, eel]
    exact ⟨e1, e2.trans e3, e1.trans e2, e3, e2⟩
  · obtain ⟨a1, a2⟩ := t3 rfl
    simp only [if_true] at esh eel
    rw [esh] at o1 o3; rw [eel] at o2 o4
    rw [esh, eel]
    have w5 := inside_sound' ht hb hC hi ha a1 hS hp
    have w6 := inside_sound' ht hb hC hi ha a2 hS hp
    rw [tang_rad, STEP_nf] at w5 w6
    exact ⟨e1, (e4 _ o1 o3 w5).1, (e4 _ o4 o2 w6).2, e3, e2⟩
end SigmaFifteen.Sx
