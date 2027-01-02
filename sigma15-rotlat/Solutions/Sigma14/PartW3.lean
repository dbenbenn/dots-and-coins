import Solutions.Sigma14.PartW2
/-!
# Moving cones: intercepts, one cone, the zones
-/
set_option autoImplicit false
namespace SigmaFourteen.PartW
open MeasureTheory Set Mov Check PartD PartC2 PartG

noncomputable section
set_option maxRecDepth 20000

/-! ### Volumes of cones -/
/-- the shortfall of the cone for the listed copies -/
def Gv (D : Set PQ) (v1 v2 : ℝ) : ℝ := volume.real (KD D ∩ Cone v1 v2)

variable {D : Set PQ} {v v1 v2 z1 z2 k1 k2 n : ℝ}

lemma Gv_nonneg (D : Set PQ) (v1 v2 : ℝ) : 0 ≤ Gv D v1 v2 := measureReal_nonneg
lemma Gv_split (D : Set PQ) (v1 v v2 : ℝ) : Gv D v1 v2 ≤ Gv D v1 v + Gv D v v2 := split_le _ (volume_KD_ne D)
lemma Gv_mono {u1 u2 : ℝ} (h1 : u1 ≤ v1) (h2 : v2 ≤ u2) : Gv D v1 v2 ≤ Gv D u1 u2 := by
  refine measureReal_mono ?_ (ne_top_of_le_ne_top (volume_KD_ne D) (measure_mono inter_subset_left))
  rintro y ⟨hy, h0, h3, h4⟩
  exact ⟨hy, h0, (mul_le_mul_of_nonneg_right h1 h0.le).trans h3, h4.trans (mul_le_mul_of_nonneg_right h2 h0.le)⟩
lemma Gv_empty (h : v2 ≤ v1) : Gv D v1 v2 = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (Gv_nonneg _ _ _)
  have h0 : ∀ v, Safe D v 0 := fun v => ⟨fun z _ => by simpa using PartA1.nsq_nonneg z, fun _ => rfl⟩
  have a := cellK_safe (D := D) (show v1 < v1 + δ by linarith) (ZOK_one _ _) (h0 _) (h0 _) le_rfl le_rfl zero_le_one zero_le_one
  have b : Gv D v1 v2 ≤ Gv D v1 (v1 + δ) := Gv_mono le_rfl (by linarith)
  unfold Gv at *; linarith

/-! ### Intercepts -/
/-- the intercept `z` in the direction `v` of the edge (`Vm = 0`) or of the tangent line -/
def ZP (Vm : ℕ) (v z : ℝ) : Prop := (Vm = 0 ∧ z = 1) ∨
  (Vm ≠ 0 ∧ 0 < z ∧ 0 < 1 + 3 * v * vr Vm ∧ cap * (1 + 3 * vr Vm ^ 2) ≤ (z * (1 + 3 * v * vr Vm)) ^ 2)

lemma cap_ge : (1 : ℝ) ≤ cap := by unfold cap; norm_num

lemma ZOK_line' (g1 : 0 < 1 + 3 * v1 * n) (g2 : 0 < 1 + 3 * v2 * n) (z1p : 0 < z1) (z2p : 0 < z2)
    (c1 : cap * (1 + 3 * n ^ 2) ≤ (z1 * (1 + 3 * v1 * n)) ^ 2) (c2 : cap * (1 + 3 * n ^ 2) ≤ (z2 * (1 + 3 * v2 * n)) ^ 2) :
    ZOK v1 v2 z1 z2 := by
  refine ⟨z1p, z2p, fun a b ha hb h => ⟨ha, hb, ?_⟩⟩
  have hc := h.2
  rw [L_apply] at hc
  simp only [nsq] at hc
  generalize hg1 : 1 + 3 * v1 * n = g at *
  generalize hg2 : 1 + 3 * v2 * n = g' at *
  set P := a * g + b * g' with hP
  have P0 : 0 ≤ P := by positivity
  have hP2 : P ^ 2 ≤ cap * (1 + 3 * n ^ 2) := by
    have : P = (a + b) + 3 * (a * v1 + b * v2) * n := by rw [hP, ← hg1, ← hg2]; ring
    rw [this]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
    nlinarith [sq_nonneg ((a + b) * n - (a * v1 + b * v2))]
  have p1 : P ≤ z1 * g := abs_le_of_sq_le_sq' (hP2.trans c1) (by positivity) |>.2
  have p2 : P ≤ z2 * g' := abs_le_of_sq_le_sq' (hP2.trans c2) (by positivity) |>.2
  simp only
  rcases P0.eq_or_lt with h0 | h0
  · have a0 : a * g = 0 := by nlinarith [mul_nonneg ha g1.le, mul_nonneg hb g2.le]
    have b0 : b * g' = 0 := by nlinarith [mul_nonneg ha g1.le, mul_nonneg hb g2.le]
    rw [(mul_eq_zero.1 a0).resolve_right g1.ne', (mul_eq_zero.1 b0).resolve_right g2.ne']
    simp; positivity
  · rw [sc_iff z1p z2p]
    have e1 : a / z1 * P ≤ a * g := by
      calc a / z1 * P ≤ a / z1 * (z1 * g) := by gcongr
        _ = a * g := by field_simp
    have e2 : b / z2 * P ≤ b * g' := by
      calc b / z2 * P ≤ b / z2 * (z2 * g') := by gcongr
        _ = b * g' := by field_simp
    exact le_of_mul_le_mul_right (by linarith : (a / z1 + b / z2) * P ≤ 1 * P) h0

lemma ZP.ok {Vm : ℕ} (h1 : ZP Vm v1 z1) (h2 : ZP Vm v2 z2) : ZOK v1 v2 z1 z2 := by
  rcases h1 with ⟨e, rfl⟩ | ⟨e, p, g, c⟩ <;> rcases h2 with ⟨e', rfl⟩ | ⟨e', p', g', c'⟩
  exacts [ZOK_one _ _, absurd e e', absurd e' e, ZOK_line' g g' p p' c c']

lemma nsq_dir_pos (v : ℝ) : 0 < nsq (dir v) := by rw [nsq_dir']; positivity
/-- the unit circle is below the intercept -/
lemma ZP.unit {Vm : ℕ} {z : ℝ} (h : ZP Vm v z) : 1 / √(nsq (dir v)) ≤ z := by
  have hs := Real.sqrt_pos.2 (nsq_dir_pos v)
  rcases h with ⟨e, rfl⟩ | ⟨e, p, g, c⟩
  · rw [div_le_one hs]; exact Real.one_le_sqrt.2 (by rw [nsq_dir']; nlinarith [sq_nonneg v])
  rw [div_le_iff₀ hs]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (nsq_dir_pos v).le, nsq_dir']
  generalize vr Vm = n at *
  have h1 : (1 + 3 * v * n) ^ 2 ≤ (1 + 3 * v ^ 2) * (1 + 3 * n ^ 2) := by nlinarith [sq_nonneg (v - n)]
  have h2 : 1 * (1 + 3 * n ^ 2) ≤ cap * (1 + 3 * n ^ 2) := mul_le_mul_of_nonneg_right cap_ge (by positivity)
  rw [mul_pow] at c
  have h3 : 0 < 1 + 3 * n ^ 2 := by positivity
  have h4 : z ^ 2 * (1 + 3 * v * n) ^ 2 ≤ z ^ 2 * ((1 + 3 * v ^ 2) * (1 + 3 * n ^ 2)) := by gcongr
  refine le_of_mul_le_mul_right (a := 1 + 3 * n ^ 2) ?_ h3
  linarith

/-- the last step of `zet` -/
def zt3 (Q Z : Af) (T : ℤ) (r : Af → ℕ) : ℕ :=
  Mov.iff (ipo (isu (isu T (isu (loA (pr Z Q)) (qD Z Q))) (Int.ofNat 1))) (r ⟨iad Z.c (iad (idi (isu T (isu (loA (pr Z Q)) (qD Z Q))) (loA Q)) (Int.ofNat 1)), Z.a, Z.b⟩) (r Z)
def zt2 (Q : Af) (T : ℤ) (r : Af → ℕ) : ℕ :=
  Mov.iff (ipo (isu (loA Q) (Int.ofNat 1))) (zt3 Q ⟨idi T Q.c, Mov.inv (idi (imu (idi T Q.c) Q.a) Q.c), Mov.inv (idi (imu (idi T Q.c) Q.b) Q.c)⟩ T r) BIG

lemma zet_ok (l : Af) (Vm : ℕ) (r : Af → ℕ) : Rz (zet l Vm r) r fun z => ∀ s t : ℝ, |s| + |t| ≤ 1 → ZP Vm (dv (ev l s t)) (ev z s t / 2 ^ 35) := by
  unfold zet
  rw [iff_eq]; split_ifs with c0
  · refine .mk' _ fun s t _ => .inl ⟨Nat.eq_of_beq_eq_true c0, ?_⟩
    rw [ev_acs]; norm_num
  have hV0 : Vm ≠ 0 := fun h => c0 (by rw [h]; rfl)
  refine Rz.test fun hV => ?_
  have hV : Vm ≤ 512 := Nat.le_of_ble_eq_true hV
  simp only [fA_eq, fo_eq]
  change Rz (zt2 ⟨iad C2 (imu l.c (Int.ofNat Vm)), imu (Int.ofNat Vm) l.a, imu (Int.ofNat Vm) l.b⟩ (zT Vm) r) r _
  -- the values
  have eQ : ∀ s t : ℝ, ev ⟨iad C2 (imu l.c (Int.ofNat Vm)), imu (Int.ofNat Vm) l.a, imu (Int.ofNat Vm) l.b⟩ s t = 805306368 * (1 + 3 * dv (ev l s t) * vr Vm) := fun s t => by
    have eC : ((C2 : ℤ) : ℝ) = 805306368 := by unfold C2; norm_num
    simp only [ev, iad_eq, imu_eq, dv, vr]; push_cast; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; rw [eC]; ring
  generalize (⟨iad C2 (imu l.c (Int.ofNat Vm)), imu (Int.ofNat Vm) l.a, imu (Int.ofNat Vm) l.b⟩ : Af) = Q at *
  have ht := vt_ok hV
  have hT : 2 ^ 35 * √(cap * (1 + 3 * vr Vm ^ 2)) * 805306368 ≤ ((zT Vm : ℤ) : ℝ) := by
    have eC : ((C2 : ℤ) : ℝ) = 805306368 := by unfold C2; norm_num
    have e : zT Vm = (((SC * sv Vm) / 2 ^ 45 : ℕ) + 1 : ℤ) * C2 := by
      unfold zT; rw [imu_eq, iad_eq, show Nat.shiftRight (Nat.mul SC (fld SV 48 Vm)) 45 = SC * sv Vm / 2 ^ 45 from Nat.shiftRight_eq_div_pow _ _]; rfl
    have f := floor_ge (SC * sv Vm) (2 ^ 45) (by positivity)
    rw [e]; push_cast at f ⊢; rw [eC]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ f) (by norm_num)
    rw [eSC]
    have s1 := ht.s1
    rw [dV_eq, nsq_dir'] at s1
    have h1 : √(cap * (1 + 3 * vr Vm ^ 2)) ≤ 1132016505530 / 2 ^ 40 * ((sv Vm : ℝ) / 2 ^ 40) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow]
      have : cap ≤ (1132016505530 / 2 ^ 40) ^ 2 := by unfold cap; norm_num
      exact mul_le_mul this s1 (by positivity) (by positivity)
    calc _ ≤ 2 ^ 35 * (1132016505530 / 2 ^ 40 * ((sv Vm : ℝ) / 2 ^ 40)) := by gcongr
      _ = _ := by ring
  generalize zT Vm = T at *
  unfold zt2
  refine Rz.test fun c1 => ?_
  rw [ipo_iff, isu_eq] at c1
  have q1 : (1 : ℤ) ≤ loA Q := by simpa using c1
  have q1' : (1 : ℝ) ≤ loA Q := by exact_mod_cast q1
  generalize (⟨idi T _, _, _⟩ : Af) = Z
  unfold zt3
  -- what is needed
  have fin : ∀ Z' : Af, (∀ s t : ℝ, |s| + |t| ≤ 1 → (T : ℝ) ≤ ev Z' s t * ev Q s t) → ∀ s t : ℝ, |s| + |t| ≤ 1 → ZP Vm (dv (ev l s t)) (ev Z' s t / 2 ^ 35) := by
    intro Z' h s t hst
    have h1 := h s t hst
    have h2 := q1'.trans (loA_le Q hst)
    have hc := cap_ge
    have hr : 0 < √(cap * (1 + 3 * vr Vm ^ 2)) := Real.sqrt_pos.2 (by positivity)
    have hs : √(cap * (1 + 3 * vr Vm ^ 2)) ^ 2 = cap * (1 + 3 * vr Vm ^ 2) := Real.sq_sqrt (by positivity)
    have h3 : 0 < ev Z' s t := by
      by_contra hh
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hh) (by linarith : 0 ≤ ev Q s t)
      have : 0 < 2 ^ 35 * √(cap * (1 + 3 * vr Vm ^ 2)) * 805306368 := by positivity
      linarith
    rw [eQ] at h1 h2
    have h4 : 0 < 1 + 3 * dv (ev l s t) * vr Vm := by linarith
    refine .inr ⟨hV0, by positivity, h4, ?_⟩
    rw [← hs]
    refine pow_le_pow_left₀ hr.le ?_ 2
    have := hT.trans h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hZ : ∀ s t : ℝ, |s| + |t| ≤ 1 → (T : ℝ) - ((T - (loA (pr Z Q) - qD Z Q) : ℤ) : ℝ) ≤ ev Z s t * ev Q s t := fun s t hst => by
    have a := pr_le_mul Z Q hst
    have b := loA_le (pr Z Q) hst
    push_cast; linarith
  rw [isu_eq T, isu_eq (loA (pr Z Q))]
  generalize T - (loA (pr Z Q) - qD Z Q) = e at *
  rw [iff_eq]; split_ifs with c2
  · rw [ipo_iff, isu_eq] at c2
    have e1 : (1 : ℤ) ≤ e := by simpa using c2
    have e1' : (1 : ℝ) ≤ e := by exact_mod_cast e1
    refine .mk' _ (fin _ fun s t hst => ?_)
    have hq := (abs_le.1 (idi_real e (d := loA Q) (by omega))).1
    have a := hZ s t hst
    have b := loA_le Q hst
    have ez : ev ⟨iad Z.c (iad (idi e (loA Q)) (Int.ofNat 1)), Z.a, Z.b⟩ s t = ev Z s t + ((idi e (loA Q) : ℝ) + 1) := by
      simp only [ev, iad_eq]; push_cast; ring
    rw [ez, add_mul]
    have h1 : (e : ℝ) / loA Q ≤ (idi e (loA Q) : ℝ) + 1 := by linarith
    have h0 : 0 ≤ (idi e (loA Q) : ℝ) + 1 := le_trans (by positivity) h1
    rw [div_le_iff₀ (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_left b h0
    linarith
  · refine .mk' _ (fin _ fun s t hst => ?_)
    have e1 : e ≤ 0 := by
      by_contra hh; exact c2 (by rw [ipo_iff, isu_eq]; simp only [Int.ofNat_eq_natCast, Nat.cast_one]; omega)
    have e1' : (e : ℝ) ≤ 0 := by exact_mod_cast e1
    have a := hZ s t hst
    linarith

/-! ### Lower bounds of the distances -/
variable {x0 w1 w2 : PQ} {b : Bp} {cs : List Cp}

lemma nth_ok (r : Cp → ℕ) : ∀ (cs : List Cp) (n : ℕ), nth cs r n = BIG ∨ ∃ c ∈ cs, nth cs r n = r c
  | [], _ => .inl rfl
  | c :: _, 0 => .inr ⟨c, .head _, rfl⟩
  | c :: cs, n + 1 => by
    rcases nth_ok r cs n with h | ⟨d, hd, e⟩
    exacts [.inl h, .inr ⟨d, .tail _ hd, e⟩]

lemma low_ok (k : Af) (e : ℤ) (r : Af → ℕ) : Rz (low k e r) r fun y => ∀ s t : ℝ, |s| + |t| ≤ 1 → 0 ≤ ev y s t ∧ ev y s t = ev k s t - e := by
  unfold low
  rw [fo_eq]
  refine Rz.test fun h => ?_
  rw [ipo_iff, isu_eq, isu_eq] at h
  refine .mk' _ fun s t hst => ⟨?_, by simp only [ev, isu_eq]; push_cast; ring⟩
  have a := (abs_le.1 (dev_le k hst)).1
  have h' : (0 : ℝ) ≤ k.c - e - rad k := by exact_mod_cast h
  simp only [ev, isu_eq]; push_cast; linarith

/-- `y` is a lower bound of the intercept `z`, below the unit circle (code 1) or below all distances -/
def KP (b : Bp) (cs : List Cp) (l z : Af) (code : ℕ) (y : Af) : Prop := ∀ s t : ℝ, |s| + |t| ≤ 1 → 0 ≤ ev y s t ∧ ev y s t ≤ ev z s t ∧
  (code = 0 → ev y s t = ev z s t) ∧ (code = 1 → ev y s t / 2 ^ 35 ≤ 1 / √(nsq (dir (dv (ev l s t))))) ∧
  (code ≠ 1 → ∀ c ∈ cs, Bl (mkW b) (cz b c) (ev l s t) (ev y s t) s t)

lemma kap_ok (b : Bp) (cs : List Cp) (l z : Af) (code : ℕ) (r : Af → ℕ) : Rz (kap b (mkW b) cs l z code r) r (KP b cs l z code) := by
  match code with
  | 0 =>
    change Rz (dls b (mkW b) l z cs (Int.ofNat 0) fun e => Mov.iff (ipo (Mov.inv e)) (low z (Int.ofNat 0) r) BIG) r _
    refine (dls_ok b (mkW b) l z _ cs _ le_rfl).bind fun e he => Rz.test fun h => (low_ok z _ r).mono fun y hy s t hst => ?_
    rw [ipo_iff, inv_eq] at h
    have h1 : 0 ≤ e := he.1
    have e0 : e = 0 := by omega
    obtain ⟨a1, a2⟩ := hy s t hst
    have a2 : ev y s t = ev z s t := by simpa using a2
    refine ⟨a1, a2.le, fun _ => a2, fun h => absurd h (by decide), fun _ c hc => he.2 s t hst _ a1 ?_ c hc⟩
    rw [e0, a2]; simp
  | 1 =>
    change Rz (rho l fun R => Mov.iff (ipo (loA (asu z R))) (low R (Int.ofNat 0) r) BIG) r _
    refine (rho_ok l _).bind fun R hR => Rz.test fun h => (low_ok R _ r).mono fun y hy s t hst => ?_
    rw [ipo_iff] at h
    have h' : (0 : ℝ) ≤ loA (asu z R) := by exact_mod_cast h
    have h2 := loA_le (asu z R) hst
    rw [ev_asu] at h2
    obtain ⟨a1, a2⟩ := hy s t hst
    have a2 : ev y s t = ev R s t := by simpa using a2
    refine ⟨a1, by linarith, fun h => absurd h (by decide), fun _ => a2 ▸ hR s t hst, fun h => absurd rfl h⟩
  | j + 2 =>
    change Rz (nth cs _ j) r _
    rcases nth_ok _ cs j with h | ⟨c, hc, e⟩
    · exact .inl h
    rw [e]
    simp only [fo_eq, fA_eq]
    refine Rz.test fun _ => ?_
    generalize (⟨_, _, _⟩ : Af) = k
    refine (dls_ok b (mkW b) l k _ cs _ (by rw [imx_eq]; exact le_max_left _ _)).bind fun e he => (low_ok k _ r).mono fun y hy s t hst => ?_
    rw [imx_eq] at he
    obtain ⟨a1, a2⟩ := hy s t hst
    have h1 : ((hiA (asu k z) : ℤ) : ℝ) ≤ e := by exact_mod_cast (le_max_right _ _).trans he.1
    have h2 := le_hiA (asu k z) hst
    rw [ev_asu] at h2
    exact ⟨a1, by linarith, fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ c hc => he.2 s t hst _ a1 a2.le c hc⟩

/-! ### One cone -/
/-- the listed copies at the position -/
def Dx (x0 w1 w2 : PQ) (cs : List Cp) (s t : ℝ) : Set PQ := Cs (pt x0 w1 w2 s t) cs
/-- the shortfall between two integer directions, in the units of the accumulators -/
def Gi (D : Set PQ) (l1 l2 : ℝ) : ℝ := Gv D (dv l1) (dv l2) * (3072 * 2 ^ 80)

lemma dv_lt {a b : ℝ} (h : a < b) : dv a < dv b := by unfold dv; linarith
lemma dv_le {a b : ℝ} (h : a ≤ b) : dv a ≤ dv b := by unfold dv; linarith

lemma cone_val (h : BOK b x0 w1 w2) {l1 l2 z1 z2 x y : Af} {Vm k1 k2 : ℕ} (hk : k1 = 1 ↔ k2 = 1)
    (Z1 : ∀ s t : ℝ, |s| + |t| ≤ 1 → ZP Vm (dv (ev l1 s t)) (ev z1 s t / 2 ^ 35)) (Z2 : ∀ s t : ℝ, |s| + |t| ≤ 1 → ZP Vm (dv (ev l2 s t)) (ev z2 s t / 2 ^ 35))
    (K1 : KP b cs l1 z1 k1 x) (K2 : KP b cs l2 z2 k2 y) {s t : ℝ} (hst : |s| + |t| ≤ 1) (hl : ev l1 s t ≤ ev l2 s t) :
    Gi (Dx x0 w1 w2 cs s t) (ev l1 s t) (ev l2 s t) ≤ (ev l2 s t - ev l1 s t) * (ev z1 s t * ev z2 s t - ev x s t * ev y s t) := by
  rcases hl.eq_or_lt with hl | hl
  · unfold Gi; rw [Gv_empty (dv_le hl.ge), hl]; simp
  have Z1 := Z1 s t hst
  have Z2 := Z2 s t hst
  obtain ⟨a1, a2, -, a4, a5⟩ := K1 s t hst
  obtain ⟨b1, b2, -, b4, b5⟩ := K2 s t hst
  have key : Gv (Dx x0 w1 w2 cs s t) (dv (ev l1 s t)) (dv (ev l2 s t)) ≤ (dv (ev l2 s t) - dv (ev l1 s t)) * ((ev z1 s t / 2 ^ 35 * (ev z2 s t / 2 ^ 35) - ev x s t / 2 ^ 35 * (ev y s t / 2 ^ 35)) / 2) := by
    have hd := dv_lt hl
    by_cases hk1 : k1 = 1
    · have hk2 := hk.1 hk1
      have n1 := nsq_dir_pos (dv (ev l1 s t))
      have n2 := nsq_dir_pos (dv (ev l2 s t))
      have u : ∀ n : ℝ, 0 < n → (1 / √n) ^ 2 * n = 1 := fun n hn => by rw [div_pow, Real.sq_sqrt hn.le]; field_simp
      refine (cellK_unit hd (Z1.ok Z2) (u _ n1) (u _ n2) (by positivity) (by positivity) Z1.unit Z2.unit).trans ?_
      have := mul_le_mul (a4 hk1) (b4 hk2) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    · exact cellK_safe hd (Z1.ok Z2) (Bl_safe h (a5 hk1)) (Bl_safe h (b5 fun e => hk1 (hk.2 e))) (by positivity) (by positivity) (by gcongr) (by gcongr)
  unfold Gi
  refine (mul_le_mul_of_nonneg_right key (by positivity)).trans (le_of_eq ?_)
  unfold dv; ring

lemma sam_iff {a b : Bool} (h : sam a b = true) : a = true ↔ b = true := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

lemma cone_ok (h : BOK b x0 w1 w2) (l1 l2 : Af) (Vm k1 k2 : ℕ) (T : Af) (r : Af → ℕ) : Rz (cone b (mkW b) cs l1 l2 Vm k1 k2 T r) r fun T' =>
    ∀ s t : ℝ, |s| + |t| ≤ 1 → ev l1 s t ≤ ev l2 s t → Gi (Dx x0 w1 w2 cs s t) (ev l1 s t) (ev l2 s t) + ev T s t ≤ ev T' s t := by
  unfold cone
  refine Rz.test fun hs => ?_
  have hk : k1 = 1 ↔ k2 = 1 := by
    have := sam_iff hs
    rwa [Nat.beq_eq, Nat.beq_eq] at this
  refine (zet_ok l1 Vm _).bind fun z1 Z1 => (zet_ok l2 Vm _).bind fun z2 Z2 => (kap_ok b cs l1 z1 k1 _).bind fun x K1 => (kap_ok b cs l2 z2 k2 _).bind fun y K2 => ?_
  have hv := fun s t (hst : |s| + |t| ≤ 1) => cone_val h hk Z1 Z2 K1 K2 hst
  simp only [fA_eq, fo_eq]
  rw [iff_eq]; split_ifs with c
  · refine .mk' _ fun s t hst hl => ?_
    have a := hv s t hst hl
    have e1 := mul_le_pr z1 z2 hst
    have e2 := pr_le_mul x y hst
    have eD := ev_asu l2 l1 s t
    have ed := ev_asu (pr z1 z2) (pr x y) s t
    generalize asu l2 l1 = D at *
    generalize asu (pr z1 z2) (pr x y) = d at *
    have e3 : ev ⟨iad d.c (iad (qU z1 z2) (qD x y)), d.a, d.b⟩ s t = ev d s t + qU z1 z2 + qD x y := by simp only [ev, iad_eq]; push_cast; ring
    have e4 := mul_le_pr D ⟨iad d.c (iad (qU z1 z2) (qD x y)), d.a, d.b⟩ hst
    generalize (⟨iad d.c (iad (qU z1 z2) (qD x y)), d.a, d.b⟩ : Af) = d' at *
    have e5 : ev ⟨iad T.c (iad (pr D d').c (qU D d')), iad T.a (pr D d').a, iad T.b (pr D d').b⟩ s t = ev T s t + ev (pr D d') s t + qU D d' := by simp only [ev, iad_eq]; push_cast; ring
    rw [e5]
    have e6 := mul_le_mul_of_nonneg_left (show ev z1 s t * ev z2 s t - ev x s t * ev y s t ≤ ev d' s t by linarith) (show 0 ≤ ev D s t by linarith)
    rw [eD] at e4 e6
    linarith
  · refine .mk' _ fun s t hst hl => ?_
    have : hiA (asu l2 l1) < 0 := by
      by_contra hh; exact c ((ipo_iff _).2 (not_lt.1 hh))
    have h1 : ((hiA (asu l2 l1) : ℤ) : ℝ) < 0 := by exact_mod_cast this
    have h2 := le_hiA (asu l2 l1) hst
    rw [ev_asu] at h2; linarith

/-! ### The zones -/
lemma dead_ok (h : BOK b x0 w1 w2) (l : Af) (c : Cp) (r : ℕ) : Ry (dead (mkW b) l (Int.ofNat b.M) (cP b.p0 c.a) (cP b.q0 c.b) r) r
    (∀ s t : ℝ, |s| + |t| ≤ 1 → √(nsq (dir (dv (ev l s t)))) * nsq (pt x0 w1 w2 s t + cpv c) < 2 * ip (dir (dv (ev l s t))) (pt x0 w1 w2 s t + cpv c)) := by
  unfold dead
  refine (rho_ok l _).bindy fun R hR => Ry.test fun h0 => ?_
  simp only [fA_eq]
  refine Ry.test fun h1 => .inr ⟨rfl, fun s t hst => ?_⟩
  rw [ip_cop h, nsq_cop h]
  have D := ln_lo (mkW b) (cP b.p0 c.a) (cP b.q0 c.b) l hst
  have N := nn_ev (mkW b) (cP b.p0 c.a) (cP b.q0 c.b) s t
  have M := Mr_le h hst
  have d0 := qD_nonneg l (qw (mkW b))
  have hN : 0 ≤ Nr (mkW b) (cP b.p0 c.a) (cP b.q0 c.b) s t := by unfold Nr; positivity
  generalize lnA (mkW b) (cP b.p0 c.a) (cP b.q0 c.b) l = L at *
  generalize nnA (mkW b) (cP b.p0 c.a) (cP b.q0 c.b) = NN at *
  generalize qD l (qw (mkW b)) = d at *
  generalize Lr (mkW b) (cP b.p0 c.a) (cP b.q0 c.b) (ev l s t) s t = X at *
  generalize Nr (mkW b) (cP b.p0 c.a) (cP b.q0 c.b) s t = Y at *
  rw [ipo_iff] at h0 h1
  have h0' : (0 : ℝ) ≤ loA R := by exact_mod_cast h0
  have R0 := h0'.trans (loA_le R hst)
  simp only [isu_eq, iad_eq, imu_eq, T13] at h1
  have h1' : (0 : ℝ) ≤ loA (asu (pr R L) NN) - qD R L - hiA R * d - (8192 * b.M + 1) := by exact_mod_cast h1
  have a1 := loA_le (asu (pr R L) NN) hst
  rw [ev_asu] at a1
  have a2 := pr_le_mul R L hst
  have a3 := mul_le_mul_of_nonneg_left D R0
  have a4 := mul_le_mul_of_nonneg_right (le_hiA R hst) d0
  have a5 : 2 ^ 13 * Y < ev R s t * X := by rw [N]; linarith
  have hX : 0 < X := by
    by_contra hh
    have := mul_nonpos_of_nonneg_of_nonpos R0 (not_lt.1 hh)
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ 13) hN]
  have hq := Real.sqrt_pos.2 (nsq_dir_pos (dv (ev l s t)))
  have a6 := hR s t hst
  generalize √(nsq (dir (dv (ev l s t)))) = q at *
  rw [div_le_div_iff₀ (by positivity) hq] at a6
  have a7 := mul_lt_mul_of_pos_left a5 hq
  have a8 := mul_le_mul_of_nonneg_right a6 hX.le
  have a9 : q * Y < 2 ^ 22 * X := by linarith
  calc _ = q * Y / 2 ^ 80 := by ring
    _ < 2 ^ 22 * X / 2 ^ 80 := by gcongr
    _ = _ := by ring

lemma zone_ok (h : BOK b x0 w1 w2) (kd Vm : ℕ) (f l : Af) (r : ℕ) : Ry (zone b (mkW b) cs kd Vm f l r) r
    (∀ s t : ℝ, |s| + |t| ≤ 1 → Gi (Dx x0 w1 w2 cs s t) (ev f s t) (ev l s t) = 0 ∧ Gi (Dx x0 w1 w2 cs s t) (ev l s t) (ev f s t) = 0) := by
  unfold zone
  rw [iff_eq]; split_ifs with c
  · rcases nth_ok (fun c => fo (cP b.p0 c.a) fun p => fo (cP b.q0 c.b) fun q => dead (mkW b) f (Int.ofNat b.M) p q (dead (mkW b) l (Int.ofNat b.M) p q r)) cs (Nat.sub kd 8) with e | ⟨c, hc, e⟩
    · exact .inl e
    rw [e]; simp only [fo_eq]
    rcases dead_ok h f c (dead (mkW b) l (Int.ofNat b.M) (cP b.p0 c.a) (cP b.q0 c.b) r) with e | ⟨e, h1⟩
    · exact .inl e
    rw [e]
    rcases dead_ok h l c r with e | ⟨e, h2⟩
    · exact .inl e
    refine .inr ⟨e, fun s t hst => ?_⟩
    have hz : pt x0 w1 w2 s t + cpv c ∈ Dx x0 w1 w2 cs s t := ⟨c, hc, rfl⟩
    have key : ∀ l1 l2 : ℝ, √(nsq (dir (dv l1))) * nsq (pt x0 w1 w2 s t + cpv c) < 2 * ip (dir (dv l1)) (pt x0 w1 w2 s t + cpv c) →
        √(nsq (dir (dv l2))) * nsq (pt x0 w1 w2 s t + cpv c) < 2 * ip (dir (dv l2)) (pt x0 w1 w2 s t + cpv c) → Gi (Dx x0 w1 w2 cs s t) l1 l2 = 0 := fun l1 l2 a b => by
      unfold Gi
      rcases le_or_gt l2 l1 with hh | hh
      · rw [Gv_empty (dv_le hh), zero_mul]
      · have := cellK_zero (dv_lt hh) hz a b
        unfold Gv; rw [this, zero_mul]
    exact ⟨key _ _ (h1 s t hst) (h2 s t hst), key _ _ (h2 s t hst) (h1 s t hst)⟩
  · refine (zet_ok f Vm _).bindy fun z1 Z1 => (zet_ok l Vm _).bindy fun z2 Z2 => (kap_ok b cs f z1 0 _).bindy fun x K1 => (kap_ok b cs l z2 0 _).bindy fun y K2 => .inr ⟨rfl, fun s t hst => ?_⟩
    have p : ∀ a b : ℝ, 0 ≤ Gi (Dx x0 w1 w2 cs s t) a b := fun a b => mul_nonneg (Gv_nonneg _ _ _) (by positivity)
    have e : ∀ a b : ℝ, b ≤ a → Gi (Dx x0 w1 w2 cs s t) a b = 0 := fun a b hh => by unfold Gi; rw [Gv_empty (dv_le hh), zero_mul]
    have e1 := (K1 s t hst).2.2.1 rfl
    have e2 := (K2 s t hst).2.2.1 rfl
    constructor
    · rcases le_total (ev l s t) (ev f s t) with hh | hh
      · exact e _ _ hh
      · refine le_antisymm ((cone_val h Iff.rfl Z1 Z2 K1 K2 hst hh).trans (le_of_eq ?_)) (p _ _)
        rw [e1, e2]; ring
    · rcases le_total (ev f s t) (ev l s t) with hh | hh
      · exact e _ _ hh
      · refine le_antisymm ((cone_val h Iff.rfl Z2 Z1 K2 K1 hst hh).trans (le_of_eq ?_)) (p _ _)
        rw [e1, e2]; ring

end
end SigmaFourteen.PartW
