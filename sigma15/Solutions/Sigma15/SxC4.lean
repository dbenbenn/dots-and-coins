import Solutions.Sigma15.SxC3
/-!
# Records of the string program: tangent arcs
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num hiding Fmt posE endP endOK sq
open SigmaFifteen.NF.Rg
open SigmaFifteen.Num.Rg (Yof Pts nb)
open MeasureTheory SigmaFourteen Arcs Ends Tile
open SigmaFifteen.NF (Fmt posE endP endOK)
theorem tan_nf (tab : ℕ) (b : Box) (C : Cell) (idx a : ℕ) : tan tab b C idx a = NF.tan tab b C idx a := by
  delta tan NF.tan
  rfl
attribute [local irreducible] rtsOK rts NF.TU STEP adist NF.tan
variable {tab : ℕ} {b : Box} {C : Cell} {S : Set (PQ × ℝ × ℝ)} {F : Fmt} {idx : ℕ}

/-- the conclusion of `tan_sound'` -/
def TanS (C : Cell) (S : Set (PQ × ℝ × ℝ)) (idx : ℕ) (t : Tan) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ η x y, (η, x, y) ∈ S → ∀ p ∈ Set.Icc (0 : ℝ) 1, ∃ c τ : ℝ, |c - t.fc| ≤ t.df ∧ (∃ R : ℝ, 0 ≤ R ∧ η - ptL idx = circ R (NF.rad c)) ∧
    |τ - ((1 - p) * t.m0 + p * t.m1 - t.o + t.P * u x y)| ≤ t.e ∧ τ < (NF.TU / 4 : ℝ) ^ 2 ∧ ∀ α : ℝ, GG (C.rr p) (NF.rad α) (ptL idx) η ≤ 0 ↔ ∃ m : ℤ, (α - c - m * NF.TU) ^ 2 ≤ τ

theorem tanS_of (ht : TabOK tab) (hb : b.OKS S) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) (a : ℕ) (h : (NF.tan tab b C idx a).ok = true) :
    ∃ u, IsCoord u ∧ TanS C S idx (NF.tan tab b C idx a) u := NF.tan_sound' ht hb hC hi ha h

theorem rtsOK_num {t : Tan} {r : Rts} (o2 : rtsOK t r = true) :
    max t.m0 t.m1 + t.P + t.e - t.o < (r.hm + 1) * (r.hm + 1) ∧ r.hl * r.hl ≤ min t.m0 t.m1 - t.P - t.e - t.o := by
  unfold rtsOK at o2
  simp only [Bool.and_eq_true, sqOK, Nat.ble_eq, NF.Rg.blt_iff, add', sub', mul', NF.Rg.nmax_eq, NF.Rg.nmin_eq] at o2
  exact ⟨o2.1.2.2, o2.2.1⟩

theorem tan_key (hF : F.OK) (hb : b.OKS S) (hC : C.OK) {t : Tan} {r : Rts} (o2 : rtsOK t r = true) {u : ℝ → ℝ → ℝ} (hu : IsCoord u) (SO : TanS C S idx t u) {sl eh : ℕ}
    (hs : sl + t.df + r.hm + 1 = t.fc) (he : eh = t.fc + t.df + r.hm + 1) (HALF : eh < sl + NF.TU) (y : PQ) (x z : ℝ) (hS : (y, x, z) ∈ S) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ c τ : ℝ, |c - t.fc| ≤ t.df ∧ |τ - ((1 - p) * t.m0 + p * t.m1 - t.o + t.P * u x z)| ≤ t.e ∧
      ((τ ≤ 0 → r.hl = 0) ∧ (0 ≤ τ → √τ ≤ r.hm + 1 ∧ (r.hl : ℝ) ≤ √τ)) ∧
      ((τ ≤ 0 ∧ zs F C idx sl eh p y = c / F.T ∧ ze F C idx sl eh p y = c / F.T) ∨ (0 ≤ τ ∧ zs F C idx sl eh p y = (c - √τ) / F.T ∧ ze F C idx sl eh p y = (c + √τ) / F.T)) := by
  have q1 : (sl : ℝ) + t.df + r.hm + 1 = t.fc := by exact_mod_cast hs
  have q2 : (eh : ℝ) = t.fc + t.df + r.hm + 1 := by exact_mod_cast he
  obtain ⟨r1, r2⟩ := rtsOK_num o2
  obtain ⟨-, R2⟩ := rts_num r1 r2
  obtain ⟨c, τ, s1, ⟨R, s2, s3⟩, s4, s5, s6⟩ := SO y x z hS p hp
  obtain ⟨x1, y1, hlo, -, hex⟩ := hb.pts y x z hS
  have hu1 : |u x z| ≤ 1 := by rcases hu with rfl | rfl | rfl | rfl <;> simp only [abs_neg] <;> assumption
  have W := R2 hp hu1 s4
  refine ⟨c, τ, s1, s4, ⟨W.2, W.1⟩, tan_ends hF hC hp hex hlo s2 s3 ?_ s5 s6⟩
  have e : ((sl : ℝ) + eh) / 2 = t.fc := by linarith
  rw [e]
  refine s1.trans_lt ?_
  have : (0 : ℝ) ≤ r.hm := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ t.df := Nat.cast_nonneg _
  have : (eh : ℝ) < sl + NF.TU := by exact_mod_cast HALF
  linarith

theorem tan_rng (T c τ fc df hm hl w1 w2 : ℝ) (T0 : 0 < T) (hm0 : 0 ≤ hm) (s1 : |c - fc| ≤ df) (w : (τ ≤ 0 → hl = 0) ∧ (0 ≤ τ → √τ ≤ hm + 1 ∧ hl ≤ √τ))
    (H : (τ ≤ 0 ∧ w1 = c / T ∧ w2 = c / T) ∨ (0 ≤ τ ∧ w1 = (c - √τ) / T ∧ w2 = (c + √τ) / T)) :
    (fc - df - hm - 1) / T ≤ w1 ∧ w1 ≤ (fc + df - hl) / T ∧ (fc - df + hl) / T ≤ w2 ∧ w2 ≤ (fc + df + hm + 1) / T ∧ w1 ≤ w2 := by
  have s1 := abs_le.1 s1
  have m : ∀ {u v : ℝ}, u ≤ v → u / T ≤ v / T := fun h => div_le_div_of_nonneg_right h T0.le
  have := Real.sqrt_nonneg τ
  rcases H with ⟨t0, e1, e2⟩ | ⟨t0, e1, e2⟩
  · have w1 := w.1 t0
    rw [e1, e2]
    exact ⟨m (by linarith), m (by linarith), m (by linarith), m (by linarith), le_rfl⟩
  · obtain ⟨w2, w3⟩ := w.2 t0
    rw [e1, e2]
    exact ⟨m (by linarith), m (by linarith), m (by linarith), m (by linarith), m (by linarith)⟩

theorem tanRc_ok (hF : F.OK) (hb : b.OKS S) (hC : C.OK) {t : Tan} {u : ℝ → ℝ → ℝ} (hu : IsCoord u) (SO : TanS C S idx t u) (P1 : 1 ≤ t.P) (vv : adist t.m0 t.m1 = 2 * t.v)
    (o2 : rtsOK t (rts t) = true) (o3 : t.df + (rts t).hm + 1 ≤ t.fc) {sl sh el eh : ℕ}
    (esl : sl = t.fc - t.df - (rts t).hm - 1) (esh : sh = t.fc + t.df - (rts t).hl) (eel : el = t.fc - t.df + (rts t).hl) (eeh : eh = t.fc + t.df + (rts t).hm + 1)
    (ord : sl ≤ sh ∧ el ≤ eh ∧ sh ≤ eh ∧ sl ≤ el ∧ sl < eh ∧ eh < sl + NF.TU ∧ eh < 2 ^ 44) :
    RcOK F C S idx ⟨2, sl, sh, el, eh, En.bad, En.bad, t⟩ := by
  have hlm := (rts_num (rtsOK_num o2).1 (rtsOK_num o2).2).1
  have q1 : (sl : ℝ) = t.fc - t.df - (rts t).hm - 1 := by
    have : (sl : ℝ) + t.df + (rts t).hm + 1 = t.fc := by exact_mod_cast (by omega : sl + t.df + (rts t).hm + 1 = t.fc)
    linarith
  have q2 : (eh : ℝ) = t.fc + t.df + (rts t).hm + 1 := by exact_mod_cast eeh
  have q3 : (sh : ℝ) = t.fc + t.df - (rts t).hl := by
    have : (sh : ℝ) + (rts t).hl = t.fc + t.df := by exact_mod_cast (by omega : sh + (rts t).hl = t.fc + t.df)
    linarith
  have q4 : (el : ℝ) = t.fc - t.df + (rts t).hl := by
    have : (el : ℝ) + t.df = t.fc + (rts t).hl := by exact_mod_cast (by omega : el + t.df = t.fc + (rts t).hl)
    linarith
  have key := tan_key (F := F) hF hb hC o2 hu SO (sl := sl) (eh := eh) (by omega) eeh ord.2.2.2.2.2.1
  refine ⟨fun h => absurd h (by simp), fun _ => ord, fun _ => ?_, fun h => absurd h (by simp), fun _ => ⟨o2, P1, o3, esl, eeh, vv, u, hu, fun y x z hS p hp => ?_⟩⟩
  · intro y hy p hp
    obtain ⟨x, z, hS⟩ := hy
    obtain ⟨c, τ, s1, -, w, H⟩ := key y x z hS p hp
    dsimp only
    rw [q1, q2, q3, q4]
    exact tan_rng _ c τ _ _ _ _ _ _ hF.rT_pos (Nat.cast_nonneg _) s1 ⟨fun h => by exact_mod_cast w.1 h, w.2⟩ H
  · obtain ⟨c, τ, s1, s2, -, H⟩ := key y x z hS p hp
    exact ⟨c, τ, s1, s2, H⟩

theorem tanRec_cases (a : ℕ) (t : Tan) : (tanRec tab b C idx a t = crude tab b C idx a) ∨ (t.ok = true ∧ rtsOK t (rts t) = true ∧ t.df + (rts t).hm + 1 ≤ t.fc ∧
   tanRec tab b C idx a t = Rc.chk ⟨2, t.fc - t.df - (rts t).hm - 1, t.fc + t.df - (rts t).hl, t.fc - t.df + (rts t).hl, t.fc + t.df + (rts t).hm + 1, En.bad, En.bad, t⟩) := by
  delta tanRec
  by_cases c : t.ok = true ∧ rtsOK t (rts t) = true ∧ t.df + (rts t).hm + 1 ≤ t.fc
  · exact Or.inr ⟨c.1, c.2.1, c.2.2, if_pos c⟩
  · exact Or.inl (if_neg c)
theorem tan_go (a : ℕ) : 1 ≤ (NF.tan tab b C idx a).P ∧ adist (NF.tan tab b C idx a).m0 (NF.tan tab b C idx a).m1 = 2 * (NF.tan tab b C idx a).v := tan_num rfl
theorem tanChk_ok (hF : F.OK) (hb : b.OKS S) (hC : C.OK) (t : Tan) (K : 1 ≤ t.P ∧ adist t.m0 t.m1 = 2 * t.v) (SO : t.ok = true → ∃ u, IsCoord u ∧ TanS C S idx t u)
   (o1 : t.ok = true) (o2 : rtsOK t (rts t) = true) (o3 : t.df + (rts t).hm + 1 ≤ t.fc) (R : Rc)
   (h : R = Rc.chk ⟨2, t.fc - t.df - (rts t).hm - 1, t.fc + t.df - (rts t).hl, t.fc - t.df + (rts t).hl, t.fc + t.df + (rts t).hm + 1, En.bad, En.bad, t⟩) : R.kind = 9 ∨ RcOK F C S idx R := by
  by_cases h9 : R.kind = 9
  · exact Or.inl h9
  refine Or.inr ?_
  obtain ⟨u, hu, SO⟩ := SO o1
  rw [h] at h9
  obtain ⟨e, ord⟩ := chk_ok h9
  rw [h, e]
  exact tanRc_ok hF hb hC hu SO K.1 K.2 o2 o3 rfl rfl rfl rfl ord
/-- a tangent arc -/
theorem tanRec_ok (hF : F.OK) (ht : TabOK tab) (hb : b.OKS S) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) (a : ℕ) :
    (tanRec tab b C idx a (tan tab b C idx a)).kind = 9 ∨ RcOK F C S idx (tanRec tab b C idx a (tan tab b C idx a)) := by
  rcases tanRec_cases (tab := tab) (b := b) (C := C) (idx := idx) a (tan tab b C idx a) with h | ⟨o1, o2, o3, h⟩
  · exact h ▸ crude_ok hF ht hb hC hi ha a
  · have et := tan_nf tab b C idx a
    refine tanChk_ok hF hb hC (tan tab b C idx a) ?_ ?_ o1 o2 o3 _ h
    · exact et ▸ tan_go a
    · exact et ▸ tanS_of ht hb hC hi ha a
end SigmaFifteen.Sx
