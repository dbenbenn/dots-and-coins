import Solutions.Sigma14.PartW3
import Solutions.Sigma14.PartG5
/-!
# Moving cones: the leaf and the machine
-/
set_option autoImplicit false
namespace SigmaFourteen.PartW
open MeasureTheory Set Mov Check PartD PartC2 PartG

noncomputable section
set_option maxRecDepth 20000

variable {D : Set PQ} {x0 w1 w2 : PQ} {b : Bp} {cs : List Cp}

lemma Gi_nonneg (D : Set PQ) (a c : ℝ) : 0 ≤ Gi D a c := mul_nonneg (Gv_nonneg _ _ _) (by positivity)
lemma Gi_split (D : Set PQ) (a m c : ℝ) : Gi D a c ≤ Gi D a m + Gi D m c := by
  unfold Gi; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (Gv_split _ _ _ _) (by positivity)
lemma Gi_mono {a c a' c' : ℝ} (h1 : a' ≤ a) (h2 : c ≤ c') : Gi D a c ≤ Gi D a' c' :=
  mul_le_mul_of_nonneg_right (Gv_mono (dv_le h1) (dv_le h2)) (by positivity)
lemma Gi_empty {a c : ℝ} (h : c ≤ a) : Gi D a c = 0 := by unfold Gi; rw [Gv_empty (dv_le h), zero_mul]

lemma Rz.map {α β : Type} {R : ℕ} {r : β → ℕ} {g : α → β} {P : α → Prop} {Q : β → Prop} (h : Rz R (fun y => r (g y)) P) (H : ∀ y, P y → Q (g y)) : Rz R r Q := by
  rcases h with h | ⟨x, e, p⟩
  exacts [.inl h, .inr ⟨g x, e, H x p⟩]
lemma Ry.toz {α : Type} {R a : ℕ} {r : α → ℕ} {P : Prop} {Q : α → Prop} (h : Ry R a P) (H : P → Rz a r Q) : Rz R r Q := by
  rcases h with h | ⟨e, p⟩
  · exact .inl h
  · rw [e]; exact H p

/-! ### The chain of cones -/
/-- after the cones from `l` on: they end at `e`, there is nothing between `e` and `v2` -/
def CH (x0 w1 w2 : PQ) (cs : List Cp) (v2 : ℝ) (one : Bool) (l T : Af) (x : ℕ × Af) : Prop := ∀ s t : ℝ, |s| + |t| ≤ 1 → ∃ e : ℝ,
  (one = false → ev l s t ≤ e) ∧ (ev l s t ≤ e → Gi (Dx x0 w1 w2 cs s t) (ev l s t) e + ev T s t ≤ ev x.2 s t) ∧ Gi (Dx x0 w1 w2 cs s t) e v2 = 0

lemma ev_dirV (V : ℕ) (s t : ℝ) : ev (dirV V) s t = 1024 * V := by unfold dirV; rw [ev_acs]; push_cast; simp
lemma ev_dirB (V : ℕ) (s t : ℝ) : ev (dirB V) s t = 1024 * V - 262144 := by
  unfold dirB; rw [ev_acs, isb_eq, show Nat.mul 1024 V = 1024 * V from rfl]; push_cast; ring

lemma go_ok (h : BOK b x0 w1 w2) (v2 : ℝ) (one : Bool) (l T e : Af) (h' Vm k1 k2 : ℕ) (r : KT)
    (H : ∀ s t : ℝ, |s| + |t| ≤ 1 → Gi (Dx x0 w1 w2 cs s t) (ev e s t) v2 = 0) :
    Rz (Mov.iff (Bool.or one (ipo (loA (asu e l)))) (cone b (mkW b) cs l e Vm k1 k2 T (r h')) BIG) (fun x : ℕ × Af => r x.1 x.2) (CH x0 w1 w2 cs v2 one l T) := by
  refine Rz.test fun c => ?_
  refine Rz.map (g := fun T' => (h', T')) (cone_ok h l e Vm k1 k2 T (r h')) fun T' hT s t hst => ⟨ev e s t, fun h1 => ?_, hT s t hst, H s t hst⟩
  subst h1
  have c' : ipo (loA (asu e l)) = true := c
  rw [ipo_iff] at c'
  have c'' : (0 : ℝ) ≤ loA (asu e l) := by exact_mod_cast c'
  have := loA_le (asu e l) hst
  rw [ev_asu] at this; linarith

lemma lastC_ok (h : BOK b x0 w1 w2) (V2 Rk Rv Rm : ℕ) (one : Bool) (hh : ℕ) (l T : Af) (r : KT) :
    Rz (lastC b (mkW b) cs V2 Rk Rv Rm one hh l T r) (fun x : ℕ × Af => r x.1 x.2) (CH x0 w1 w2 cs (1024 * V2) one l T) := by
  unfold lastC
  dsimp only
  rw [iff_eq]; split_ifs with c
  · exact go_ok h _ one l T _ _ _ _ _ r fun s t _ => Gi_empty (by rw [ev_dirV])
  rw [fA_eq]
  refine Rz.test fun c1 => ?_
  have c1 : V2 + 256 ≤ Rv := Nat.le_of_ble_eq_true c1
  refine (zone_ok h Rk Rm (dirB Rv) _ _).toz fun hz => go_ok h _ one l T _ _ _ _ _ r fun s t hst => ?_
  refine le_antisymm ((Gi_mono le_rfl ?_).trans (hz s t hst).2.le) (Gi_nonneg _ _ _)
  rw [ev_dirB]
  have : (V2 : ℝ) + 256 ≤ Rv := by exact_mod_cast c1
  linarith

lemma conesC_succ (V2 Rk Rv Rm n : ℕ) (one : Bool) (hh : ℕ) (l T : Af) (r : KT) : conesC b (mkW b) cs V2 Rk Rv Rm (n + 1) one hh l T r =
    fA (rdA (Nat.shiftRight hh 18)) fun e => Mov.iff (ipo (loA (asu e l))) (cone b (mkW b) cs l e (Nat.land hh n10) (fd hh 10 n4) (fd hh 14 n4) T
      fun T' => conesC b (mkW b) cs V2 Rk Rv Rm n false (Nat.shiftRight hh 75) e T' r) BIG := rfl

lemma conesC_ok (h : BOK b x0 w1 w2) (V2 Rk Rv Rm : ℕ) (r : KT) : ∀ (n : ℕ) (one : Bool) (hh : ℕ) (l T : Af),
    Rz (conesC b (mkW b) cs V2 Rk Rv Rm n one hh l T r) (fun x : ℕ × Af => r x.1 x.2) (CH x0 w1 w2 cs (1024 * V2) one l T)
  | 0, one, hh, l, T => lastC_ok h V2 Rk Rv Rm one hh l T r
  | n + 1, one, hh, l, T => by
    rw [conesC_succ, fA_eq]
    generalize rdA _ = e
    refine Rz.test fun c => ?_
    rw [ipo_iff] at c
    have c' : (0 : ℝ) ≤ loA (asu e l) := by exact_mod_cast c
    refine (cone_ok h l e _ _ _ T _).bind fun T' hT => (conesC_ok h V2 Rk Rv Rm r n false _ e T').mono fun x hx s t hst => ?_
    have h1 := loA_le (asu e l) hst
    rw [ev_asu] at h1
    have h2 : ev l s t ≤ ev e s t := by linarith
    obtain ⟨e', a1, a2, a3⟩ := hx s t hst
    have h3 := a1 rfl
    refine ⟨e', fun _ => h2.trans h3, fun _ => ?_, a3⟩
    have h4 := a2 h3
    have h5 := hT s t hst h2
    have h6 := Gi_split (Dx x0 w1 w2 cs s t) (ev l s t) (ev e s t) e'
    linarith

/-- the whole sector -/
lemma CH.tot {v1 v2 : ℝ} {l T : Af} {x : ℕ × Af} (h : CH x0 w1 w2 cs v2 true l T x) (hT : ∀ s t, ev T s t = 0)
    (hl : ∀ s t : ℝ, |s| + |t| ≤ 1 → Gi (Dx x0 w1 w2 cs s t) v1 (ev l s t) = 0) (s t : ℝ) (hst : |s| + |t| ≤ 1) :
    Gi (Dx x0 w1 w2 cs s t) v1 v2 ≤ max (ev x.2 s t) 0 := by
  obtain ⟨e, -, a2, a3⟩ := h s t hst
  have h1 := hl s t hst
  have h2 := Gi_split (Dx x0 w1 w2 cs s t) v1 (ev l s t) v2
  rcases le_total (ev l s t) e with hh | hh
  · have h3 := a2 hh
    rw [hT] at h3
    have h4 := Gi_split (Dx x0 w1 w2 cs s t) (ev l s t) e v2
    exact le_trans (by linarith) (le_max_left _ _)
  · have h3 : Gi (Dx x0 w1 w2 cs s t) (ev l s t) v2 ≤ Gi (Dx x0 w1 w2 cs s t) e v2 := Gi_mono hh le_rfl
    exact le_trans (by linarith) (le_max_right _ _)

/-! ### The value -/
variable {V1 V2 : ℕ} {k : K3}

lemma chd_ok {g r x : ℤ} (hg : 0 ≤ g) (hr : 0 < r) (hx : 0 ≤ r + x) : |((chd g r x : ℕ) : ℝ) - g * (r + x) / (2 * r)| ≤ 1 := by
  have e : chd g r x = iNat g * iNat (r + x) / (2 * iNat r) + 1 := by unfold chd; rw [iad_eq]; rfl
  have e1 := iNat_real hg
  have e2 := iNat_real hx
  have e3 := iNat_real hr.le
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hn : 0 < iNat r := by have : (0 : ℝ) < iNat r := by rw [e3]; exact hr'
                             exact_mod_cast this
  have u : ((iNat g * iNat (r + x) / (2 * iNat r) : ℕ) : ℝ) ≤ ((iNat g * iNat (r + x) : ℕ) : ℝ) / ((2 * iNat r : ℕ) : ℝ) := Nat.cast_div_le
  have l := floor_ge (iNat g * iNat (r + x)) (2 * iNat r) (by positivity)
  rw [e]
  push_cast at u l e2 ⊢
  rw [e1, e2, e3] at u l
  rw [abs_le]; constructor <;> linarith

lemma fin_ok (hV : V1 < V2) (a0 a1 a2 h : ℕ) (T : Af) (hb : ∀ s t : ℝ, |s| + |t| ≤ 1 → SK (vr V1) (vr V2) (pt x0 w1 w2 s t) * (3072 * 2 ^ 80) ≤ max (ev T s t) 0) :
    Res x0 w1 w2 V1 V2 (Mov.fin a0 a1 a2 k h T) k a0 a1 a2 := by
  have hv : (1 : ℝ) ≤ (V2 : ℝ) - V1 := by have : (V1 : ℝ) + 1 ≤ V2 := by exact_mod_cast hV
                                          linarith
  have hd := fun s t (hst : |s| + |t| ≤ 1) => abs_le.1 (dev_le T hst)
  have hr0 := rad_nonneg T
  have ha : |(T.a : ℝ)| ≤ rad T := by rw [rad_eq]; exact le_max_left _ _
  have hb' : |(T.b : ℝ)| ≤ rad T := by rw [rad_eq]; exact le_max_right _ _
  unfold Mov.fin
  simp only [fo_eq, isu_eq, iad_eq, inv_eq]
  generalize rad T = r at *
  rw [iff_eq]; split_ifs with c1
  · rw [ipo_iff] at c1
    have c1' : (0 : ℝ) ≤ -((T.c : ℝ) + r) := by exact_mod_cast c1
    refine .inr ⟨h, a0, a1, a2, 0, 0, 0, rfl, fun s t hst => (hb s t hst).trans ?_, ?_, ?_, ?_⟩
    · refine max_le ?_ (by simp [af])
      have := (hd s t hst).2
      simp only [af, ev]; linarith
    all_goals simp; linarith
  have g0 : 0 < T.c + r := by by_contra hh; exact c1 ((ipo_iff _).2 (by linarith [not_lt.1 hh]))
  have g0' : (0 : ℝ) < (T.c : ℝ) + r := by exact_mod_cast g0
  rw [abs_le] at ha hb'
  rw [iff_eq]; split_ifs with c2
  · rw [ipo_iff] at c2
    have c2' : (0 : ℝ) ≤ (T.c : ℝ) - r := by exact_mod_cast c2
    have n0 : 0 ≤ T.c := by have : (0 : ℝ) ≤ T.c := by linarith
                            exact_mod_cast this
    have n1 : 0 ≤ T.c + T.a := by have : (0 : ℝ) ≤ (T.c : ℝ) + T.a := by linarith [ha.1]
                                  exact_mod_cast this
    have n2 : 0 ≤ T.c + T.b := by have : (0 : ℝ) ≤ (T.c : ℝ) + T.b := by linarith [hb'.1]
                                  exact_mod_cast this
    have e0 := iNat_real n0
    have e1 := iNat_real n1
    have e2 := iNat_real n2
    push_cast at e1 e2
    refine .inr ⟨h, _, _, _, T.c, T.c + T.a, T.c + T.b, rfl, fun s t hst => (hb s t hst).trans ?_, ?_, ?_, ?_⟩
    · refine max_le (le_of_eq (by simp only [af, ev]; ring)) ?_
      have := (hd s t hst).1
      simp only [af]; linarith
    · rw [addE, Nat.cast_add, e0]; simp; linarith
    · rw [addE, Nat.cast_add, e1]; simp; linarith
    · rw [addE, Nat.cast_add, e2]; simp; linarith
  have m0 : T.c - r < 0 := by by_contra hh; exact c2 ((ipo_iff _).2 (not_lt.1 hh))
  have m0' : (T.c : ℝ) - r < 0 := by exact_mod_cast m0
  have r0 : 0 < r := by omega
  have r0' : (0 : ℝ) < r := by exact_mod_cast r0
  have q0 := chd_ok g0.le r0 (x := Int.ofNat 0) (by simpa using r0.le)
  have q1 := chd_ok g0.le r0 (x := T.a) (by have : (0 : ℝ) ≤ (r : ℝ) + T.a := by linarith [ha.1]
                                            exact_mod_cast this)
  have q2 := chd_ok g0.le r0 (x := T.b) (by have : (0 : ℝ) ≤ (r : ℝ) + T.b := by linarith [hb'.1]
                                            exact_mod_cast this)
  have st : ∀ (a v : ℕ) (f : ℝ), |(v : ℝ) - f| ≤ 1 → |((Nat.add a v : ℕ) : ℝ) - a - f| ≤ (V2 : ℝ) - V1 := fun a v f hh => by
    rw [addE, Nat.cast_add, show (a : ℝ) + v - a - f = v - f by ring]; exact hh.trans hv
  refine .inr ⟨h, _, _, _, _, _, _, rfl, fun s t hst => (hb s t hst).trans ?_, st _ _ _ q0, st _ _ _ q1, st _ _ _ q2⟩
  have hs := hd s t hst
  have e : af (((T.c + r : ℤ) : ℝ) * ((r : ℝ) + ((Int.ofNat 0 : ℤ) : ℝ)) / (2 * r)) (((T.c + r : ℤ) : ℝ) * ((r : ℝ) + (T.a : ℝ)) / (2 * r)) (((T.c + r : ℤ) : ℝ) * ((r : ℝ) + (T.b : ℝ)) / (2 * r)) s t =
      ((T.c : ℝ) + r) * (r + (s * T.a + t * T.b)) / (2 * r) := by
    simp only [af]; push_cast; field_simp; ring
  rw [e]
  have e' : ev T s t = T.c + (s * T.a + t * T.b) := by unfold ev; ring
  rw [e']
  generalize s * (T.a : ℝ) + t * T.b = u at *
  refine max_le ?_ (div_nonneg (mul_nonneg g0'.le (by linarith [hs.1])) (by positivity))
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) - T.c by linarith) (show 0 ≤ (r : ℝ) - u by linarith [hs.2])]

/-! ### The leaf -/
lemma Ry.res {R r a0 a1 a2 : ℕ} {P : Prop} (h : Ry R r P) (H : P → Res x0 w1 w2 V1 V2 r k a0 a1 a2) : Res x0 w1 w2 V1 V2 R k a0 a1 a2 := by
  rcases h with h | ⟨e, p⟩
  · exact .inl h
  · rw [e]; exact H p
lemma vr_dv (V : ℕ) : vr V = dv (1024 * V) := by unfold vr dv; ring

lemma lW_ok (h : BOK b x0 w1 w2) (hV : V1 < V2) (hl : LL x0 w1 w2 V1 V2 cs) (hh a0 a1 a2 : ℕ) : Res x0 w1 w2 V1 V2 (lW b cs V1 V2 hh a0 a1 a2 k) k a0 a1 a2 := by
  -- the cones and the value
  have key : ∀ (l : Af) (Rk Rv Rm n h' : ℕ), (∀ s t : ℝ, |s| + |t| ≤ 1 → Gi (Dx x0 w1 w2 cs s t) (1024 * V1) (ev l s t) = 0) →
      Res x0 w1 w2 V1 V2 (conesC b (mkW b) cs V2 Rk Rv Rm n true h' l (acs (Int.ofNat 0)) (Mov.fin a0 a1 a2 k)) k a0 a1 a2 := by
    intro l Rk Rv Rm n h' H
    rcases conesC_ok (cs := cs) h V2 Rk Rv Rm (Mov.fin a0 a1 a2 k) n true h' l (acs (Int.ofNat 0)) with e | ⟨x, e, hx⟩
    · exact .inl e
    rw [e]
    refine fin_ok hV _ _ _ _ _ fun s t hst => le_trans ?_ (hx.tot (v1 := 1024 * V1) (fun s t => by rw [ev_acs]; simp) H s t hst)
    unfold Gi; rw [← vr_dv, ← vr_dv]
    exact mul_le_mul_of_nonneg_right (hl s t hst).SK_le (by positivity)
  unfold lW
  dsimp only
  have rest : ∀ (l : Af) (Rk h' : ℕ) (n : ℕ), (∀ s t : ℝ, |s| + |t| ≤ 1 → Gi (Dx x0 w1 w2 cs s t) (1024 * V1) (ev l s t) = 0) →
      Res x0 w1 w2 V1 V2 (Mov.iff (Nat.beq Rk 0) (conesC b (mkW b) cs V2 Rk 0 0 n true h' l (acs (Int.ofNat 0)) (Mov.fin a0 a1 a2 k))
        (conesC b (mkW b) cs V2 Rk (Nat.land h' n10) (fd h' 10 n10) n true (Nat.shiftRight h' 20) l (acs (Int.ofNat 0)) (Mov.fin a0 a1 a2 k))) k a0 a1 a2 := by
    intro l Rk h' n H
    rw [iff_eq]; split_ifs
    exacts [key _ _ _ _ _ _ H, key _ _ _ _ _ _ H]
  rw [iff_eq]; split_ifs with c
  · exact rest _ _ _ _ fun s t _ => Gi_empty (by rw [ev_dirV])
  rw [fA_eq, iff_eq]; split_ifs with c1
  swap; · exact .inl rfl
  have c1 : fd hh 11 n10 ≤ V1 + 256 := Nat.le_of_ble_eq_true c1
  refine Ry.res (zone_ok h _ _ _ _ _) fun hz => rest _ _ _ _ fun s t hst => ?_
  refine le_antisymm ((Gi_mono ?_ le_rfl).trans (hz s t hst).1.le) (Gi_nonneg _ _ _)
  rw [ev_dirB]
  have : ((fd hh 11 n10 : ℕ) : ℝ) ≤ V1 + 256 := by exact_mod_cast c1
  linarith

/-! ### The machine -/
variable {s1 s2 r1 r2 z1 z2 h a0 a1 a2 : ℕ}
lemma iff_ind {P : ℕ → Prop} {c : Bool} {a b : ℕ} (h1 : c = true → P a) (h2 : P b) : P (Mov.iff c a b) := by
  rw [iff_eq]; split_ifs with h
  exacts [h1 h, h2]

lemma ts_ok {ih : Tv} (IH : Snd x0 w1 w2 ih) (hB : BOK b x0 w1 w2) (h1 : V1 < V2) (h2 : V2 ≤ 512) (hl : LL x0 w1 w2 V1 V2 cs) (t : ℕ)
    (hv : VOK V1 V2 (sv V1) (sv V2) (rv V1) (rv V2) z1 z2) :
    Res x0 w1 w2 V1 V2 (Mov.ts b ih cs (cellVc V1 V2) h a0 a1 a2 k V1 V2 (sv V1) (sv V2) (rv V1) (rv V2) z1 z2 t) k a0 a1 a2 := by
  have big : Res x0 w1 w2 V1 V2 BIG k a0 a1 a2 := .inl rfl
  unfold Mov.ts
  refine iff_ind (P := fun R => Res x0 w1 w2 V1 V2 R k a0 a1 a2) (fun _ => iff_ind (P := fun R => Res x0 w1 w2 V1 V2 R k a0 a1 a2) (fun _ => ?_) ?_)
    (iff_ind (P := fun R => Res x0 w1 w2 V1 V2 R k a0 a1 a2) (fun _ => iff_ind (P := fun R => Res x0 w1 w2 V1 V2 R k a0 a1 a2) (fun _ => ?_) ?_)
      (iff_ind (P := fun R => Res x0 w1 w2 V1 V2 R k a0 a1 a2) (fun _ => ?_) ?_))
  · cases cs with
    | nil => exact big
    | cons c l =>
      refine iff_ind (P := fun R => Res x0 w1 w2 V1 V2 R k a0 a1 a2) (fun hh => ?_) big
      obtain ⟨m1, m2⟩ := and2_iff.1 hh
      exact leaf0 hv hB hl (.head _) m1 m2
  · exact lW_ok hB h1 hl _ _ _ _
  · cases cs with
    | nil => exact big
    | cons c l =>
      refine iff_ind (P := fun R => Res x0 w1 w2 V1 V2 R k a0 a1 a2) (fun hh => ?_) big
      obtain ⟨m1, m2⟩ := and2_iff.1 hh
      exact IH l V1 V2 h a0 a1 a2 k h1 h2 fun s t hst => (hl s t hst).drop (vr_lt h1) hv.hz (fr_real hB m1 hst) (fr_real hB m2 hst)
  · exact tV_sound IH h2 hl _
  · exact leaf6 hv hl
  · exact IH (rotl cs) V1 V2 h a0 a1 a2 k h1 h2 fun s t hst => (hl s t hst).perm fun _ => mem_rotl

lemma tv_succ (b : Bp) (n : ℕ) (cs : List Cp) (V1 V2 s1 s2 r1 r2 z1 z2 h a0 a1 a2 : ℕ) (k : K3) : Mov.tv b (n + 1) cs ⟨V1, V2, s1, s2, r1, r2, z1, z2⟩ h a0 a1 a2 k =
    Mov.ts b (Mov.tv b n) cs ⟨V1, V2, s1, s2, r1, r2, z1, z2⟩ (Nat.shiftRight h 3) a0 a1 a2 k V1 V2 s1 s2 r1 r2 z1 z2 (Nat.land h 7) := rfl

theorem tv_ok (hB : BOK b x0 w1 w2) : ∀ n, Snd x0 w1 w2 (Mov.tv b n)
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ => .inl rfl
  | n + 1 => fun cs V1 V2 h a0 a1 a2 k h1 h2 hl => by
    obtain ⟨z1, z2, e, hv⟩ := cellVc_ok h1 h2
    have := ts_ok (h := Nat.shiftRight h 3) (a0 := a0) (a1 := a1) (a2 := a2) (k := k) (tv_ok hB n) hB h1 h2 hl (Nat.land h 7) hv
    rw [e] at this ⊢
    rw [tv_succ]; exact this

end
end SigmaFourteen.PartW
