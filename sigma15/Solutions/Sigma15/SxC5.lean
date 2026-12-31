import Solutions.Sigma15.SxC4
/-!
# Records of the string program: two linear ends; all records (`SpecRec`)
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

/-- the end `e` (of the sense `sg`) is near a zero of `GG` -/
def EndOf (C : Cell) (S : Set (PQ × ℝ × ℝ)) (idx : ℕ) (sg : Bool) (e : En) : Prop :=
  ∃ h k, EnOK e h k ∧ ∀ η x y, (η, x, y) ∈ S → ∀ p ∈ Set.Icc (0 : ℝ) 1, ∃ α, |α - NF.rad (posE h x y p)| ≤ NF.rad k ∧ GG (C.rr p) α (ptL idx) η = 0 ∧
    (sg = true → 0 < VV α (ptL idx) η) ∧ (sg = false → VV α (ptL idx) η < 0)

theorem mkEn_lt {a k : ℕ} {th : L4 BT} (hk : (mkEn a th k).k ≠ 0) : a < 8192 := by
  by_contra hh
  apply hk
  unfold mkEn
  dsimp only
  rw [if_pos (Or.inr (Or.inl (by omega)))]
  rfl

/-- an end of the program is refused or made by `mkEn` from table entries -/
theorem mkEnd_cases (tb : Tb) (B : Bx) (c : Ce) (f : Fb) (D : Dk) (T : P10 (4 * BN)) (lx ly : Float) (sg : Bool) (al : Float) (ea : ℕ) :
    mkEnd tb B c f D T lx ly sg al ea = En.bad ∨ ∃ (a : ℕ) (th : L4 BT) (co si : I B28), tb.c[a % 3072]? = some co ∧ tb.s[a % 3072]? = some si ∧
      mkEnd tb B c f D T lx ly sg al ea = mkEn a th (endK B c D.n T (uP B D co si) (vP B D co si) sg th) := by
  unfold mkEnd
  extract_lets
  split
  · next co si h1 h2 => exact Or.inr ⟨_, _, co, si, h1, h2, rfl⟩
  · exact Or.inl rfl

theorem mkEnd_ok (hE : SpecEnd) {B : Bx} {c : Ce} {D : Dk} (ht : TabOK tab) (hb : b.OKS S) (hB : Bx.of b = some B) (hC : C.OK) (hc : Ce.of C = some c) (hi : idx < 16384)
    (ha : annIn C idx = true) (hD : Dk.of idx = some D) (f : Fb) (lx ly : Float) (sg : Bool) (al : Float) (ea : ℕ)
    (hk : (mkEnd (Tb.of tab) B c f D ((tB B D).add (r2P c)) lx ly sg al ea).k ≠ 0) :
    EndOf C S idx sg (mkEnd (Tb.of tab) B c f D ((tB B D).add (r2P c)) lx ly sg al ea) := by
  rcases mkEnd_cases (Tb.of tab) B c f D ((tB B D).add (r2P c)) lx ly sg al ea with e | ⟨a, th, co, si, h1, h2, e⟩
  · rw [e] at hk; exact absurd rfl hk
  · rw [e] at hk ⊢
    have ha' := mkEn_lt hk
    obtain ⟨h, H⟩ := hint_mk ha' th
    obtain ⟨-, k1, ok⟩ := mkEn_ok H hk
    exact ⟨h, _, ok, hE tab b B C c S idx D ht hb hB hC hc hi ha hD a h th sg co si _ ha' H h1 h2 rfl k1⟩

/-- a record of two linear ends -/
theorem lin_ok (hF : F.OK) (hb : b.OKS S) (hC : C.OK) {s e : En} (hs : EndOf C S idx false s) (he : EndOf C S idx true e) (c1 : s.hi ≤ e.lo) (c2 : e.hi < s.lo + TU) :
    (Rc.chk ⟨1, s.lo, s.hi, e.lo, e.hi, s, e, tan0⟩).kind = 9 ∨ RcOK F C S idx (Rc.chk ⟨1, s.lo, s.hi, e.lo, e.hi, s, e, tan0⟩) := by
  by_cases h9 : (Rc.chk ⟨1, s.lo, s.hi, e.lo, e.hi, s, e, tan0⟩).kind = 9
  · exact Or.inl h9
  refine Or.inr ?_
  obtain ⟨er, bo⟩ := chk_ok h9
  rw [er]
  clear h9 er
  obtain ⟨hh, ks, oks, As⟩ := hs
  obtain ⟨he', ke, oke, Ae⟩ := he
  have T0 := hF.rT_pos
  have es : endP hh ks = ⟨s.x0, s.x1, s.v, s.P, s.m, s.lo, s.hi⟩ := oks.eq.symm
  have ee : endP he' ke = ⟨e.x0, e.x1, e.v, e.P, e.m, e.lo, e.hi⟩ := oke.eq.symm
  have half : e.hi < s.lo + NF.TU := by rw [TU_nf]; exact c2
  have m : ∀ {u v : ℝ}, u ≤ v → u / F.T ≤ v / F.T := fun h => div_le_div_of_nonneg_right h T0.le
  have key : ∀ y u v, (y, u, v) ∈ S → ∀ p ∈ Set.Icc (0 : ℝ) 1, |zs F C idx s.lo e.hi p y - posE hh u v p / F.T| ≤ ks / F.T ∧ |ze F C idx s.lo e.hi p y - posE he' u v p / F.T| ≤ ke / F.T := by
    intro y u v hS p hp
    obtain ⟨x1, y1, hlo, -, hex⟩ := hb.pts y u v hS
    obtain ⟨α, a1, a2, -, a3⟩ := As y u v hS p hp
    obtain ⟨β, b1, b2, b3, -⟩ := Ae y u v hS p hp
    have a3 := a3 rfl; have b3 := b3 rfl
    have p1 := posE_range oks.ok x1 y1 hp; have p2 := posE_range oke.ok x1 y1 hp
    rw [es] at p1; rw [ee] at p2
    dsimp only at p1 p2
    have a4 := abs_le.1 a1; have b4 := abs_le.1 b1
    have u1 : NF.rad s.lo ≤ α := by have := rad_le.2 p1.2.1; rw [rad_add] at this; linarith
    have u2 : α ≤ NF.rad s.hi := by have := rad_le.2 p1.2.2.1; rw [rad_add] at this; linarith
    have u3 : NF.rad e.lo ≤ β := by have := rad_le.2 p2.2.1; rw [rad_add] at this; linarith
    have u4 : β ≤ NF.rad e.hi := by have := rad_le.2 p2.2.2.1; rw [rad_add] at this; linarith
    have u5 : NF.rad s.hi ≤ NF.rad e.lo := rad_le.2 (by exact_mod_cast c1)
    have E := ends_reg (F := F) (i := idx) (sl := s.lo) (eh := e.hi) hC hp hex hlo half (s := α) (e := β) u1 (by linarith) u4 a3 b3 a2 b2
    have conv : ∀ (γ P : ℝ) (k : ℕ), |γ - NF.rad P| ≤ NF.rad k → |F.n * γ / (2 * Real.pi) - P / F.T| ≤ k / F.T := by
      intro γ P k h
      have h := abs_le.1 h
      have w1 := (cell_mono hF (u := P - k) (x := γ)).1.1 (by rw [rad_sub]; linarith)
      have w2 := (cell_mono hF (u := P + k) (x := γ)).2.1 (by rw [rad_add]; linarith)
      rw [abs_le]; rw [sub_div] at w1; rw [add_div] at w2; constructor <;> linarith
    exact ⟨by rw [E.1]; exact conv _ _ _ a1, by rw [E.2]; exact conv _ _ _ b1⟩
  refine ⟨fun h => by simp at h, fun _ => bo, fun _ => ?_, fun _ => ⟨hh, ks, he', ke, oks, oke, rfl, rfl, rfl, rfl, key⟩, fun h => by simp at h⟩
  intro y hy p hp
  obtain ⟨u, v, hS⟩ := hy
  obtain ⟨x1, y1, -⟩ := hb.pts y u v hS
  have p1 := posE_range oks.ok x1 y1 hp; have p2 := posE_range oke.ok x1 y1 hp
  rw [es] at p1; rw [ee] at p2
  dsimp only at p1 p2 ⊢
  obtain ⟨k1, k2⟩ := key y u v hS p hp
  have k1 := abs_le.1 k1; have k2 := abs_le.1 k2
  have q1 := m p1.2.1; have q2 := m p1.2.2.1; have q3 := m p2.2.1; have q4 := m p2.2.2.1
  have q5 : (s.hi : ℝ) / F.T ≤ e.lo / F.T := m (by exact_mod_cast c1)
  rw [add_div] at q1 q2 q3 q4
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem Bx_b {b : Box} {B : Bx} (h : Bx.of b = some B) : B.b = b := by
  simp only [Bx.of, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  rw [← h]
theorem Ce_C {C : Cell} {c : Ce} (h : Ce.of C = some c) : c.C = C := by
  simp only [Ce.of, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := h
  rw [← h]
theorem mkDi_ok {L : List ℕ} {d : Di} (h : mkDi L idx = some d) : Dk.of idx = some d.D ∧ d.idx = idx := by
  unfold mkDi at h
  split at h
  · next D hD => rw [hD]; simp only [Option.some.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
  · exact absurd h (by simp)

theorem ite_P {P : Rc → Prop} {p : Prop} [Decidable p] {x y : Rc} (h : p → P x) (h' : ¬p → P y) : P (if p then x else y) := by
  split_ifs with c
  · exact h c
  · exact h' c

/-- the four ways to a record -/
theorem rec1_cases (tab : ℕ) (tb : Tb) (c : Ce) (bd : Bd) (d : Di) (Tq : ℕ) (P : Rc → Prop)
    (h0 : noarc bd.B c (tB bd.B d.D) = true → P ⟨0, 0, 0, 0, 0, En.bad, En.bad, tan0⟩)
    (h2 : ∀ a, P (tanRec tab bd.B.b c.C d.idx a (tan tab bd.B.b c.C d.idx a)))
    (h1 : ∀ lx ly al al' ea s e, s = mkEnd tb bd.B c bd.f d.D ((tB bd.B d.D).add (r2P c)) lx ly false al ea → e = mkEnd tb bd.B c bd.f d.D ((tB bd.B d.D).add (r2P c)) lx ly true al' ea →
      s.k ≠ 0 → e.k ≠ 0 → s.hi ≤ e.lo → e.hi < s.lo + TU → P (Rc.chk ⟨1, s.lo, s.hi, e.lo, e.hi, s, e, tan0⟩)) : P (rec1 tab tb c bd d Tq) := by
  unfold rec1
  refine ite_P h0 fun _ => ?_
  refine ite_P (fun _ => h2 _) fun _ => ?_
  exact ite_P (fun _ => h2 _) fun h3 => ite_P (fun h4 => h1 _ _ _ _ _ _ _ rfl rfl (fun h => h3 (Or.inl h)) (fun h => h3 (Or.inr (Or.inl h))) h4.1 h4.2) fun _ => h2 _

/-- **Every record of the program is right, or refused.** -/
theorem specRec_of (hN : SpecNoarc) (hE : SpecEnd) : SpecRec := by
  intro F hF tab b B C c S idx L d bd Tq ht hb hB ebd hC hc hi ha hd
  obtain ⟨hD, ed⟩ := mkDi_ok hd
  have eb := Bx_b hB
  have eC := Ce_C hc
  subst ebd
  refine rec1_cases tab (Tb.of tab) c bd d Tq (fun r => r.kind = 9 ∨ RcOK F C S idx r) (fun h => Or.inr ?_) (fun a => ?_) (fun lx ly al al' ea s e es ee ks ke c1 c2 => ?_)
  · exact ⟨fun _ => hN b bd.B C c S idx d.D hb hB hC hc hi ha hD h, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd h (by simp), fun h => absurd h (by simp)⟩
  · rw [eb, eC, ed]; exact tanRec_ok hF ht hb hC hi ha a
  · rw [es] at ks; rw [ee] at ke
    have := mkEnd_ok (S := S) hE ht hb hB hC hc hi ha hD bd.f lx ly false al ea ks
    have := mkEnd_ok (S := S) hE ht hb hB hC hc hi ha hD bd.f lx ly true al' ea ke
    rw [← es] at *; rw [← ee] at *
    exact lin_ok hF hb hC ‹_› ‹_› c1 c2
end SigmaFifteen.Sx
