import Solutions.Sigma15R.BesI
/-! # Scans of Bessel series: blocks of distances and tails, one partner; one partner and a pair -/
set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
namespace SigmaFifteen.Bes
open SigmaFourteen.Rotlat SigmaFifteen.FarR Set

theorem wfOK_sound {p q w : ℕ} (h : wfOK p q w = true) : W0 w ((p : ℝ) / 2 ^ q) := by
  unfold wfOK at h; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have r1 : (111 : ℝ) * 2 ^ q ≤ 2 * p := by exact_mod_cast h1
  have r2 : (2 : ℝ) ^ (80 + q) ≤ w * w * p := by exact_mod_cast h2
  clear h1 h2
  have q0 : (0 : ℝ) < 2 ^ q := by positivity
  have a : 111 / 2 ≤ (p : ℝ) / 2 ^ q := by rw [le_div_iff₀ q0]; linarith
  refine ⟨a, ?_⟩
  have p0 : 0 < (p : ℝ) / 2 ^ q := by linarith
  have s0 := Real.sqrt_pos.2 p0
  rw [div_le_div_iff₀ s0 (by positivity), one_mul]
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt p0.le, mul_div_assoc', le_div_iff₀ q0]
  rw [pow_add] at r2; norm_num at r2 ⊢; linarith

/-- the first distance of a block, less `1 / 4` -/
theorem p_real {e j : ℕ} (h : 0 < 4 * j - 2 ^ e) : ((4 * j - 2 ^ e : ℕ) : ℝ) / 2 ^ (e + 2) = (j : ℝ) / 2 ^ e - 1 / 4 := by
  rw [Nat.cast_sub (by omega)]; push_cast; rw [pow_add]; field_simp; ring
theorem wfOK_pos {p q w : ℕ} (h : wfOK p q w = true) : 0 < p := by
  unfold wfOK at h; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  have : 0 < 2 ^ q := by positivity
  omega

theorem t_units (t : ℤ) (l : ℕ) (x : ℝ) (h : x ≤ ((t * 2 ^ 14 - Int.ofNat l + (l : ℕ) : ℤ) : ℝ) / 2 ^ 30) : x ≤ t / 2 ^ 16 := by
  refine h.trans (le_of_eq ?_); simp only [Int.ofNat_eq_natCast, sub_add_cancel]; push_cast; ring

theorem blkO_sound {O : On} {c0 : ℝ} {L : List (ℕ × ℝ)} (h : OnR O c0 L) {t : ℤ} {e j n : ℕ} (hb : blkO O t e j n = true) {r : ℝ}
    (hr : r ∈ Icc ((j : ℝ) / 2 ^ e) (((j + n : ℕ) : ℝ) / 2 ^ e)) : ser1 c0 L r ≤ t / 2 ^ 16 := by
  unfold blkO at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hb
  have hw := wfOK_sound h1
  rw [p_real (wfOK_pos h1)] at hw
  exact t_units _ _ _ (scanO_sound h hw h2 h3 (by linarith) h4 hr.1 hr.2)

theorem evO_sound {O : On} {c0 : ℝ} {L : List (ℕ × ℝ)} (h : OnR O c0 L) : env1 L ≤ (evO O : ℝ) / 2 ^ 64 := by
  have e0 : env1 L = (O.l.map fun t => |(t.2 : ℝ) / 2 ^ 24| * (8145 / 10000 / √(wn t.1.N))).sum := by unfold env1; rw [h.l, List.map_map]; rfl
  unfold evO; rw [isum_eq, e0, list_cast, div_eq_mul_inv (List.sum _), ← list_mul]
  refine list_le _ _ O.l fun t ht => ?_
  push_cast; rw [natAbs_real, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 24)]
  calc _ ≤ |(t.2 : ℝ)| / 2 ^ 24 * (t.1.g / 2 ^ 40) := mul_le_mul_of_nonneg_left (h.sh t ht).g (by positivity)
    _ = _ := by ring
theorem env1_nonneg (l : List (ℕ × ℝ)) : 0 ≤ env1 l := List.sum_nonneg fun x hx => by
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx; positivity
theorem env2_nonneg (l : List (ℕ × ℕ × ℝ)) : 0 ≤ env2 l := List.sum_nonneg fun x hx => by
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx; positivity

/-- the integers of a tail -/
theorem tail_units {c t : ℤ} {E w : ℕ} {R x : ℝ} (hw : W0 w R) (hx : x ≤ (E : ℝ) / 2 ^ 64) (x0 : 0 ≤ x) (h : c * 2 ^ 80 + Int.ofNat (E * w) ≤ t * 2 ^ 88) : (c : ℝ) / 2 ^ 24 + x / √R ≤ t / 2 ^ 16 := by
  have a : x / √R ≤ E / 2 ^ 64 * (w / 2 ^ 40) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul hx hw.2 (by positivity) (by positivity)
  have b : (c : ℝ) * 2 ^ 80 + E * w ≤ t * 2 ^ 88 := by
    rw [Int.ofNat_eq_natCast] at h; exact_mod_cast h
  calc _ ≤ (c : ℝ) / 2 ^ 24 + E / 2 ^ 64 * (w / 2 ^ 40) := by linarith
    _ = ((c : ℝ) * 2 ^ 80 + E * w) / 2 ^ 104 := by ring
    _ ≤ (t * 2 ^ 88) / 2 ^ 104 := div_le_div_of_nonneg_right b (by positivity)
    _ = _ := by ring
theorem R1000 {e j : ℕ} (h : 1000 * 2 ^ e ≤ j) : (1000 : ℝ) ≤ (j : ℝ) / 2 ^ e := by
  rw [le_div_iff₀ (by positivity)]; exact_mod_cast h

theorem tailO_sound {O : On} {c0 : ℝ} {L : List (ℕ × ℝ)} (h : OnR O c0 L) {t : ℤ} {e j : ℕ} (hb : tailO O t e j = true) {r : ℝ} (hr : (j : ℝ) / 2 ^ e ≤ r) : ser1 c0 L r ≤ t / 2 ^ 16 := by
  unfold tailO at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb
  refine (ser1_env h.N4 (R1000 h2) hr).trans ?_
  rw [h.c]; exact tail_units (wfOK_sound h1) (evO_sound h) (env1_nonneg _) h3

/-! ### Covering -/
theorem cover {Q : ℝ → Prop} {e1 j1 : ℕ} (he : ∀ r, (j1 : ℝ) / 2 ^ e1 ≤ r → Q r) : ∀ (l : List (ℕ × ℕ × ℕ)) (e0 j0 : ℕ), chain e1 j1 e0 j0 l = true →
    (∀ b ∈ l, ∀ r ∈ Icc ((b.2.1 : ℝ) / 2 ^ b.1) (((b.2.1 + b.2.2 : ℕ) : ℝ) / 2 ^ b.1), Q r) → ∀ r, (j0 : ℝ) / 2 ^ e0 ≤ r → Q r
  | [], e0, j0, h, _, r, hr => he r (le_trans (by
      rw [chain, decide_eq_true_eq] at h
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast h) hr)
  | b :: l, e0, j0, h, hl, r, hr => by
    rw [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_total r (((b.2.1 + b.2.2 : ℕ) : ℝ) / 2 ^ b.1) with h' | h'
    · refine hl b List.mem_cons_self r ⟨le_trans ?_ hr, h'⟩
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast h.1
    · exact cover he l _ _ h.2 (fun b hb => hl b (List.mem_cons_of_mem _ hb)) r h'

/-- **one partner, all distances from `j0 / 2^e0` on** -/
theorem one_all {O : On} {c0 : ℝ} {L : List (ℕ × ℝ)} (h : OnR O c0 L) {t : ℤ} {e0 j0 e1 j1 : ℕ} {l : List (ℕ × ℕ × ℕ)} (hc : chain e1 j1 e0 j0 l = true)
    (hl : ∀ b ∈ l, blkO O t b.1 b.2.1 b.2.2 = true) (ht : tailO O t e1 j1 = true) {r : ℝ} (hr : (j0 : ℝ) / 2 ^ e0 ≤ r) : ser1 c0 L r ≤ t / 2 ^ 16 :=
  cover (Q := fun r => ser1 c0 L r ≤ t / 2 ^ 16) (fun _ => tailO_sound h ht) l e0 j0 hc (fun b hb _ => blkO_sound h (hl b hb)) r hr

/-! ### Coefficients in a finer unit -/
def toR (u : ℕ) (l : List (ℕ × ℤ)) : List (ℕ × ℝ) := l.map fun t => (t.1, (t.2 : ℝ) / 2 ^ (24 + u))
theorem rnd_ok {u : ℕ} {c0 : ℤ} {l : List (ℕ × ℤ)} (h4 : ∀ t ∈ l, 4 ≤ t.1) {r : ℝ} (hr : 111 / 2 ≤ r) :
    ser1 (c0 / 2 ^ (24 + u)) (toR u l) r ≤ ser1 (rnd0 u c0 l / 2 ^ 24) (toR1 (rnd u l)) r := by
  have sh : ∀ c : ℤ, |(c : ℝ) / 2 ^ (24 + u) - (Int.shiftRight c u : ℝ) / 2 ^ 24| ≤ 1 / 2 ^ 24 := fun c => by
    have s : (Int.shiftRight c u : ℝ) ≤ c / 2 ^ u ∧ (c : ℝ) / 2 ^ u < Int.shiftRight c u + 1 := by
      have h : (c : ℝ) / 2 ^ u - 1 < (Int.shiftRight c u : ℝ) ∧ (Int.shiftRight c u : ℝ) ≤ c / 2 ^ u := shr_real c u
      exact ⟨h.2, by linarith [h.1]⟩
    rw [show (c : ℝ) / 2 ^ (24 + u) = c / 2 ^ u / 2 ^ 24 by rw [pow_add]; field_simp, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 24)]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [s.1], by linarith [s.2]⟩) (by positivity)
  have key : ∀ l : List (ℕ × ℤ), (∀ t ∈ l, 4 ≤ t.1) → ((toR u l).map fun t => t.2 * BJ 0 (wn t.1 * r)).sum ≤ ((toR1 (rnd u l)).map fun t => t.2 * BJ 0 (wn t.1 * r)).sum + l.length / 2 ^ 24 := by
    intro l; induction l with
    | nil => intro _; simp [toR, toR1, rnd]
    | cons t l ih =>
      intro hl
      have ih := ih fun t ht => hl t (List.mem_cons_of_mem _ ht)
      have b := BJ_small (hl t List.mem_cons_self) hr
      simp only [toR, toR1, rnd, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      have a : ((t.2 : ℝ) / 2 ^ (24 + u) - (Int.shiftRight t.2 u : ℝ) / 2 ^ 24) * BJ 0 (wn t.1 * r) ≤ 1 / 2 ^ 24 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        calc _ ≤ 1 / 2 ^ 24 * (83 / 1000 : ℝ) := mul_le_mul (sh _) b (abs_nonneg _) (by positivity)
          _ ≤ _ := by norm_num
      push_cast; rw [add_div]; linarith
  have c := (le_abs_self _).trans (sh c0)
  have k := key l h4
  unfold ser1 rnd0; push_cast; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; rw [add_div, add_div]; linarith

/-! ### One partner and a pair -/
theorem leAll_get {s : ℤ} : ∀ {vs : List (List ℤ)} {t : List ℤ}, leAll s vs t = true → vs.length = t.length ∧ ∀ z < vs.length, ∀ x ∈ vs.getD z [], x ≤ t.getD z 0 - s
  | [], [], _ => by simp
  | v :: vs, t :: ts, h => by
    simp only [leAll, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := leAll_get h.2
    refine ⟨by simp [h1], fun z hz x hx => ?_⟩
    rcases z with _ | z
    · exact h.1 x (by simpa using hx)
    · simp only [List.getD_cons_succ] at hx ⊢; exact h2 z (by simpa using hz) x hx
theorem scanP_get {P : Pr} {X : Pre} {s : ℕ → ℤ} {e : ℕ} {t : List ℤ} : ∀ (n j : ℕ), scanP P X s e t n j = true → ∀ i ≤ n, ∃ v, valsP P X e (j + i) = some v ∧ leAll (s (j + i)) v t = true
  | 0, j, h, i, hi => by
    obtain rfl : i = 0 := by omega
    rw [scanP] at h; revert h; rw [add_zero]
    cases valsP P X e j with
    | none => intro h; simp at h
    | some v => exact fun h => ⟨v, rfl, h⟩
  | n + 1, j, h, i, hi => by
    rw [scanP, Bool.and_eq_true] at h
    rcases i with _ | i
    · have h := h.1; revert h; rw [add_zero]
      cases valsP P X e j with
      | none => intro h; simp at h
      | some v => exact fun h => ⟨v, rfl, h⟩
    · have := scanP_get n (j + 1) h.2 i (by omega)
      rwa [show j + 1 + i = j + (i + 1) by ring] at this

theorem cell_ph {a0 : ℕ} (ha : a0 < 512) {φ : ℝ} (h0 : ph a0 ≤ φ) (h1 : φ ≤ Real.pi) : ∃ a < 512 - a0, φ ∈ Icc (ph (a0 + a)) (ph (a0 + a + 1)) := by
  have pp := Real.pi_pos
  have e : ∀ n : ℕ, ph n = Real.pi / 512 * n := fun n => by unfold ph; ring
  have h : ∀ x : ℝ, x = φ / (Real.pi / 512) → φ = Real.pi / 512 * x := fun x hx => by rw [hx]; field_simp
  obtain ⟨x, hx⟩ : ∃ x, x = φ / (Real.pi / 512) := ⟨_, rfl⟩
  have hx := h x hx
  have g : (0 : ℝ) < Real.pi / 512 := by positivity
  have k0 : (a0 : ℝ) ≤ x := by rw [e, hx] at h0; exact le_of_mul_le_mul_left h0 g
  have k1 : x ≤ ((a0 + (512 - a0) : ℕ) : ℝ) := by
    rw [show a0 + (512 - a0) = 512 by omega]; refine le_of_mul_le_mul_left (a := Real.pi / 512) ?_ g
    rw [← hx]; push_cast; linarith
  obtain ⟨i, hi, hr⟩ := cell_of (e := 0) (j := a0) (n := 512 - a0) (by omega) (r := x) (by simpa using k0) (by simpa using k1)
  refine ⟨i, hi, ?_⟩
  simp only [pow_zero, div_one] at hr
  rw [e, e, hx]; exact ⟨mul_le_mul_of_nonneg_left hr.1 g.le, mul_le_mul_of_nonneg_left hr.2 g.le⟩
theorem ph_lt (a : ℕ) : ph a < ph (a + 1) := by
  unfold ph; push_cast; have := Real.pi_pos
  rw [show Real.pi * ((a : ℝ) + 1) / 512 = Real.pi * a / 512 + Real.pi / 512 by ring]; have : 0 < Real.pi / 512 := by positivity
  linarith
theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n z : ℕ} (h : z < n) : ((List.range n).map f).getD z d = f z := by
  rw [List.getD_eq_getElem?_getD]; simp [h]

theorem ser2_L2_bd {P : Pr} {co : ℕ → ℕ → ℕ → ℤ} {c : ℕ → ℤ} (h : PrR P co c) {a0 e j : ℕ} (ha : a0 < 512) (jm : j ≤ 2 ^ 24) (r0 : 111 / 2 ≤ (j : ℝ) / 2 ^ e) {s : ℤ} {t : List ℤ} {v : List (List ℤ)}
    (hv : valsP P (mkPre P a0) e j = some v) (hl : leAll s v t = true) {z : ℕ} (hz : z < P.n) {φ : ℝ} (h0 : ph a0 ≤ φ) (h1 : φ ≤ Real.pi) :
    ser2 (c z / 2 ^ 24) (L2 P co z) (j / 2 ^ e) φ ≤ ((t.getD z 0 - s : ℤ) : ℝ) / 2 ^ 30 := by
  obtain ⟨V, hV, k⟩ := valsP_sound h jm r0 hv
  obtain ⟨a, ha', hφ⟩ := cell_ph ha h0 h1
  obtain ⟨_, l⟩ := leAll_get hl
  have l := l z (by rw [hV]; simpa using hz)
  rw [hV, getD_map_range _ _ hz] at l
  have l' : ∀ b < 513 - a0, V z b ≤ t.getD z 0 - s := fun b hb => l _ (List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩)
  exact (k z hz a ha' φ hφ).trans (lin_le hφ (ph_lt _) (div_le_div_of_nonneg_right (Int.cast_le.2 (l' a (by omega))) (by positivity)) (div_le_div_of_nonneg_right (Int.cast_le.2 (l' (a + 1) (by omega))) (by positivity)))

theorem sum1_nonneg {l : List (ℕ × ℝ)} (h : ∀ t ∈ l, 4 ≤ t.1) : 0 ≤ sum1 l := by
  unfold sum1; refine List.sum_nonneg fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact mul_nonneg (abs_nonneg _) (KB_nonneg (h t ht))
theorem sum2_nonneg {l : List (ℕ × ℕ × ℝ)} (h : ∀ t ∈ l, 4 ≤ t.1 ∧ t.2.1 ≤ 60) : 0 ≤ sum2 l := by
  unfold sum2; refine List.sum_nonneg fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact mul_nonneg (abs_nonneg _) (KB_nonneg (h t ht).1)

/-- **the scan of one partner and a pair** -/
theorem blkP_sound {O : On} {c0 : ℝ} {L : List (ℕ × ℝ)} (hO : OnR O c0 L) {P : Pr} {co : ℕ → ℕ → ℕ → ℤ} {c : ℕ → ℤ} (h : PrR P co c) {a0 e j n : ℕ} (ha : a0 < 512) {s0 : ℤ} {t : List ℤ}
    (hb : blkP P O a0 s0 t e j n = true) {z : ℕ} (hz : z < P.n) {φ : ℝ} (h0 : ph a0 ≤ φ) (h1 : φ ≤ Real.pi) {r : ℝ} (hr : r ∈ Icc ((j : ℝ) / 2 ^ e) (((j + n : ℕ) : ℝ) / 2 ^ e)) :
    ser1 c0 L r + s0 / 2 ^ 16 + ser2 (c z / 2 ^ 24) (L2 P co z) r φ ≤ (t.getD z 0 : ℤ) / 2 ^ 16 := by
  unfold blkP at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := hb
  have hw := wfOK_sound w1
  rw [p_real (wfOK_pos w1)] at hw
  set w := wf (4 * j - 2 ^ e) (e + 2)
  obtain ⟨i, hi, hr⟩ := cell_of w2 hr.1 hr.2
  have st := step_eq e (j + i)
  have pe : (0 : ℝ) < 1 / 2 ^ e := by positivity
  have hj : (j : ℝ) / 2 ^ e ≤ ((j + i : ℕ) : ℝ) / 2 ^ e := div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity)
  have node : ∀ i ≤ n, ser1 c0 L (((j + i : ℕ) : ℝ) / 2 ^ e) + ser2 (c z / 2 ^ 24) (L2 P co z) (((j + i : ℕ) : ℝ) / 2 ^ e) φ ≤ (((t.getD z 0 - s0) * 2 ^ 14 - Int.ofNat (loss (O.dd + P.dd.getD z 0) w e) : ℤ) : ℝ) / 2 ^ 30 := fun i hi => by
    obtain ⟨v, v1, v2⟩ := scanP_get n j w4 i hi
    have hj : (j : ℝ) / 2 ^ e ≤ ((j + i : ℕ) : ℝ) / 2 ^ e := div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity)
    have r55 : 111 / 2 ≤ ((j + i : ℕ) : ℝ) / 2 ^ e := by linarith [hw.1]
    have a := ser2_L2_bd h ha (by omega) r55 v1 v2 hz h0 h1
    have b := valO_sound hO (e := e) (j := j + i) (by omega) r55
    rw [getD_map_range _ _ hz] at a
    push_cast at a b ⊢; rw [sub_div] at a; linarith
  have n0 := node i (by omega)
  have n1 := node (i + 1) (by omega)
  rw [← add_assoc] at n1
  have hab : ((j + i : ℕ) : ℝ) / 2 ^ e < ((j + i + 1 : ℕ) : ℝ) / 2 ^ e := by linarith
  have Rj : (j : ℝ) / 2 ^ e - 1 / 4 ≤ ((j + i : ℕ) : ℝ) / 2 ^ e := by linarith
  have s1 := sum1_nonneg hO.N4
  have s2 := sum2_nonneg (h.N4 z)
  have K0 : 0 ≤ (sum1 L + sum2 (L2 P co z)) := by linarith
  have nr := ((ser1_near (c0 := c0) hO.N4 hw.1 Rj hab).add (ser2_near (c0 := c z / 2 ^ 24) (h.N4 z) φ hw.1 Rj hab)).le (by positivity) hr
  rw [st, ← add_div] at nr
  have lo := loss_ok (e := e) (dd := O.dd + P.dd.getD z 0) hw (by push_cast; exact add_le_add hO.dd (h.dd z hz)) K0
  have li := lin_le hr hab n0 n1
  have fin : ser1 c0 L r + ser2 (c z / 2 ^ 24) (L2 P co z) r φ ≤ (((t.getD z 0 - s0) * 2 ^ 14 - Int.ofNat (loss (O.dd + P.dd.getD z 0) w e) + (loss (O.dd + P.dd.getD z 0) w e : ℕ) : ℤ) : ℝ) / 2 ^ 30 := by
    rw [Int.cast_add, add_div, Int.cast_natCast]; linarith
  have := t_units _ _ _ fin
  push_cast at this; rw [sub_div] at this; linarith

theorem getD_c {P : Pr} {co : ℕ → ℕ → ℕ → ℤ} {c : ℕ → ℤ} (h : PrR P co c) {z : ℕ} (hz : z < P.n) : P.c0.getD z 0 = c z := by rw [h.c0, getD_map_range _ _ hz]
theorem tailP_sound {O : On} {c0 : ℝ} {L : List (ℕ × ℝ)} (hO : OnR O c0 L) {P : Pr} {co : ℕ → ℕ → ℕ → ℤ} {c : ℕ → ℤ} (h : PrR P co c) (hE : EvR P co) {k : ℕ} {t : List ℤ} {e j : ℕ}
    (hb : tailP P O k t e j = true) {z : ℕ} (hz : z < P.n) {φ : ℝ} {r r' : ℝ} (hr : (j : ℝ) / 2 ^ e ≤ r) (hr' : (j : ℝ) / 2 ^ e ≤ r') :
    (k = 1 → ser1 c0 L r + ser2 (c z / 2 ^ 24) (L2 P co z) r φ ≤ (t.getD z 0 : ℤ) / 2 ^ 16) ∧
    (k = 2 → ser1 c0 L r + ser1 c0 L r' + ser2 (c z / 2 ^ 24) (L2 P co z) r φ ≤ (t.getD z 0 : ℤ) / 2 ^ 16) := by
  unfold tailP at hb; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb
  have hw := wfOK_sound h1
  have R := R1000 h2
  have a1 := ser1_env (c0 := c0) hO.N4 R hr
  have a2 := ser1_env (c0 := c0) hO.N4 R hr'
  have a3 := ser2_env (c0 := c z / 2 ^ 24) (h.N4 z) φ R hr
  have e1 := evO_sound hO
  have e2 := hE.ev z hz
  have n1 := env1_nonneg L
  have n2 := env2_nonneg (L2 P co z)
  have b := h3 z hz
  rw [getD_c h hz] at b
  have T := tail_units (x := k * env1 L + env2 (L2 P co z)) hw (by push_cast; rw [add_div, mul_div_assoc]; exact add_le_add (mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _)) e2) (by positivity) b
  rw [add_div, mul_div_assoc] at T
  push_cast at T; simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at T
  rw [add_div, mul_div_assoc, ← hO.c] at T
  constructor
  · rintro rfl; push_cast at T; linarith
  · rintro rfl; push_cast at T; linarith
end SigmaFifteen.Bes
