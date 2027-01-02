import Solutions.Sigma15R.BesE
/-! # Scans of Bessel series: one partner -/
set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
namespace SigmaFifteen.Bes
open SigmaFourteen.Rotlat SigmaFifteen.FarR Set

theorem tr30 {x : ℝ} : x / 2 ^ 30 * 2 ^ 30 = x := by field_simp

/-- what is needed of the data of a one-partner series -/
structure OnR (O : On) (c0 : ℝ) (L : List (ℕ × ℝ)) : Prop where
  l : L = O.l.map fun t => (t.1.N, (t.2 : ℝ) / 2 ^ 24)
  c : c0 = O.c0 / 2 ^ 24
  sh : ∀ t ∈ O.l, ShR t.1
  dd : sum1 L ≤ (O.dd : ℝ)
  er : (O.l.map fun t => (|(t.2 : ℝ)| / 2 ^ 24 * (8 / 10 ^ 7) + 1 / 2 ^ 28 : ℝ)).sum ≤ (O.er : ℝ) / 2 ^ 30
theorem OnR.N4 {O : On} {c0 : ℝ} {L : List (ℕ × ℝ)} (h : OnR O c0 L) : ∀ t ∈ L, 4 ≤ t.1 := fun t ht => by
  rw [h.l, List.mem_map] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  exact (h.sh s hs).N4

theorem sumO_sound {e j : ℕ} {w q : ℤ} (hr : RR e j w q) : ∀ (l : List (Sh × ℤ)) (a : ℤ), (∀ t ∈ l, ShR t.1) →
    (l.map fun t => (t.2 : ℝ) / 2 ^ 24 * BJ 0 (wn t.1.N * (j / 2 ^ e))).sum ≤ ((sumO tab e j w q l a : ℤ) - a : ℝ) / 2 ^ 28 + (l.map fun t => |(t.2 : ℝ)| / 2 ^ 24 * (8 / 10 ^ 7) + 1 / 2 ^ 28).sum
  | [], a, _ => by simp [sumO]
  | (s, c) :: l, a, h => by
    have ih := sumO_sound hr l (a + ms c (j01 tab s e j w q).1 29) fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨_, h0, _⟩ := j01_near (h (s, c) List.mem_cons_self) hr
    have m := (ms_real c (j01 tab s e j w q).1 29).1
    simp only [List.map_cons, List.sum_cons]
    have e0 : sumO tab e j w q ((s, c) :: l) a = sumO tab e j w q l (a + ms c (j01 tab s e j w q).1 29) := rfl
    rw [e0, BJ_eq]; push_cast at ih ⊢
    set V := (j01 tab s e j w q).1
    set B := BI 0 (wn s.N * (j / 2 ^ e))
    have p : (c : ℝ) / 2 ^ 24 * B ≤ c / 2 ^ 24 * (V / 2 ^ 33) + |(c : ℝ)| / 2 ^ 24 * (8 / 10 ^ 7) := by
      have h1 : (c : ℝ) / 2 ^ 24 * (B - V / 2 ^ 33) ≤ |(c : ℝ)| / 2 ^ 24 * (8 / 10 ^ 7) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 24), abs_sub_comm]
        exact mul_le_mul_of_nonneg_left h0 (by positivity)
      linarith
    have m2 : (c : ℝ) / 2 ^ 24 * (V / 2 ^ 33) ≤ (ms c V 29 : ℝ) / 2 ^ 28 + 1 / 2 ^ 28 := by
      have e1 : (c : ℝ) / 2 ^ 24 * (V / 2 ^ 33) = c * V / 2 ^ 29 / 2 ^ 28 := by ring
      rw [e1, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have e2 : ((sumO tab e j w q l (a + ms c V 29) : ℝ) - (a + ms c V 29)) / 2 ^ 28 = ((sumO tab e j w q l (a + ms c V 29) : ℝ) - a) / 2 ^ 28 - (ms c V 29 : ℝ) / 2 ^ 28 := by ring
    rw [e2] at ih; linarith

theorem BJ_small {N : ℕ} (hN : 4 ≤ N) {r : ℝ} (hr : 111 / 2 ≤ r) : |BJ 0 (wn N * r)| ≤ 83 / 1000 := by
  have k0 := wn_lo hN
  have x1 : 201 ≤ wn N * r := by nlinarith
  rw [BJ_eq]
  refine (BI_amp62 (X := 201) (m := 0) (by norm_num) x1 (by norm_num)).trans ?_
  have : (1417 / 100 : ℝ) ≤ √(wn N * r) := Real.le_sqrt_of_sq_le (by linarith)
  calc _ ≤ 7997 / 10000 / (1417 / 100) * (201 / (201 - 63) : ℝ) := by gcongr
    _ ≤ _ := by norm_num

/-- **the value at a node** -/
theorem valO_sound {O : On} {c0 : ℝ} {L : List (ℕ × ℝ)} (h : OnR O c0 L) {e j : ℕ} (jm : j ≤ 2 ^ 24) (r0 : 111 / 2 ≤ (j : ℝ) / 2 ^ e) : ser1 c0 L (j / 2 ^ e) ≤ (valO tab O e j : ℝ) / 2 ^ 30 := by
  have hE := h.er
  unfold ser1; rw [h.l, List.map_map, h.c]
  unfold valO; dsimp only
  split_ifs with hw
  · have hr := RR_of jm r0 hw
    have s := sumO_sound hr O.l 0 h.sh
    simp only [Function.comp_def]
    push_cast at s ⊢
    rw [sub_zero] at s
    have e1 : ∀ x : ℝ, (x * 4 + (O.c0 : ℝ) * 64 + (O.er : ℝ)) / 2 ^ 30 = x / 2 ^ 28 + O.c0 / 2 ^ 24 + O.er / 2 ^ 30 := fun x => by ring
    simp only [Int.ofNat_eq_natCast] at s ⊢
    rw [e1]; linarith
  · have key : ∀ l : List (Sh × ℤ), (∀ t ∈ l, ShR t.1) → (l.map fun t => (t.2 : ℝ) / 2 ^ 24 * BJ 0 (wn t.1.N * (j / 2 ^ e))).sum ≤ (l.map fun t => |(t.2 : ℝ)| / 2 ^ 24 * (8 / 10 ^ 7) + 1 / 2 ^ 28).sum * 2 ^ 20 := by
      intro l; induction l with
      | nil => intro _; simp
      | cons t l ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons, add_mul]
        refine add_le_add ?_ (ih fun t ht => hl t (List.mem_cons_of_mem _ ht))
        have b := BJ_small (hl t List.mem_cons_self).N4 r0
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 24)]
        have : |(t.2 : ℝ)| / 2 ^ 24 * |BJ 0 (wn t.1.N * (j / 2 ^ e))| ≤ |(t.2 : ℝ)| / 2 ^ 24 * (83 / 1000) := mul_le_mul_of_nonneg_left b (by positivity)
        refine this.trans ?_
        have p : 0 ≤ |(t.2 : ℝ)| / 2 ^ 24 := by positivity
        norm_num at p ⊢; nlinarith
    have k := key O.l h.sh
    have k2 := mul_le_mul_of_nonneg_right hE (by norm_num : (0 : ℝ) ≤ 2 ^ 20)
    simp only [Function.comp_def]
    push_cast
    have e1 : ((O.c0 : ℝ) * 64 + (O.er : ℝ) * 1048576) / 2 ^ 30 = O.c0 / 2 ^ 24 + O.er / 2 ^ 30 * 2 ^ 20 := by ring
    rw [e1]; linarith

/-- `2^40 / √R0`, rounded up -/
def W0 (w0 : ℕ) (R0 : ℝ) : Prop := 111 / 2 ≤ R0 ∧ 1 / √R0 ≤ (w0 : ℝ) / 2 ^ 40
theorem loss_ok {dd w0 e : ℕ} {R0 K : ℝ} (hw : W0 w0 R0) (hK : K ≤ dd) (K0 : 0 ≤ K) : K / √R0 * (1 / 2 ^ e) ^ 2 / 8 ≤ (loss dd w0 e : ℝ) / 2 ^ 30 := by
  have a : K / √R0 ≤ dd * (w0 / 2 ^ 40) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul hK hw.2 (by positivity) (Nat.cast_nonneg _)
  have b : (dd : ℝ) * w0 / 2 ^ (2 * e + 13) ≤ loss dd w0 e := by
    have : dd * w0 < (dd * w0 / 2 ^ (2 * e + 13) + 1) * 2 ^ (2 * e + 13) := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)
    have : (dd : ℝ) * w0 ≤ (loss dd w0 e) * 2 ^ (2 * e + 13) := by unfold loss; exact_mod_cast this.le
    rw [div_le_iff₀ (by positivity)]; exact this
  calc _ ≤ (dd : ℝ) * (w0 / 2 ^ 40) * (1 / 2 ^ e) ^ 2 / 8 := by gcongr
    _ = (dd : ℝ) * w0 / 2 ^ (2 * e + 13) / 2 ^ 30 := by
      have : (2 : ℝ) ^ (2 * e + 13) = 2 ^ e * 2 ^ e * 2 ^ 13 := by rw [pow_add, two_mul, pow_add]
      rw [this]; field_simp; norm_num
    _ ≤ _ := div_le_div_of_nonneg_right b (by positivity)

theorem scanO_get {O : On} {e : ℕ} {t : ℤ} : ∀ (n j : ℕ), scanO tab O e t n j = true → ∀ i ≤ n, valO tab O e (j + i) ≤ t
  | 0, j, h, i, hi => by obtain rfl : i = 0 := by omega
                         simpa [scanO] using h
  | n + 1, j, h, i, hi => by
    rw [scanO, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases i with _ | i
    · exact h.1
    · have := scanO_get n (j + 1) h.2 i (by omega)
      rwa [show j + 1 + i = j + (i + 1) by ring] at this

/-- the cell of a grid that contains a number -/
theorem cell_of {e j n : ℕ} (hn : 0 < n) {r : ℝ} (h0 : (j : ℝ) / 2 ^ e ≤ r) (h1 : r ≤ ((j + n : ℕ) : ℝ) / 2 ^ e) :
    ∃ i < n, r ∈ Icc (((j + i : ℕ) : ℝ) / 2 ^ e) (((j + i + 1 : ℕ) : ℝ) / 2 ^ e) := by
  have p : (0 : ℝ) < 2 ^ e := by positivity
  rw [div_le_iff₀ p] at h0; rw [le_div_iff₀ p] at h1
  set x := r * 2 ^ e
  rcases eq_or_lt_of_le h1 with h | h
  · refine ⟨n - 1, by omega, ?_, ?_⟩
    · rw [div_le_iff₀ p, show r * 2 ^ e = x from rfl, h]; exact_mod_cast (by omega : j + (n - 1) ≤ j + n)
    · rw [le_div_iff₀ p, show r * 2 ^ e = x from rfl, h]; exact_mod_cast (by omega : j + n ≤ j + (n - 1) + 1)
  · have x0 : 0 ≤ x := (Nat.cast_nonneg _).trans h0
    have f1 : j ≤ ⌊x⌋₊ := Nat.le_floor h0
    have f2 : ⌊x⌋₊ < j + n := (Nat.floor_lt x0).2 h
    refine ⟨⌊x⌋₊ - j, by omega, ?_, ?_⟩
    · rw [div_le_iff₀ p, show j + (⌊x⌋₊ - j) = ⌊x⌋₊ by omega]; exact Nat.floor_le x0
    · rw [le_div_iff₀ p, show j + (⌊x⌋₊ - j) + 1 = ⌊x⌋₊ + 1 by omega]; push_cast; exact (Nat.lt_floor_add_one x).le

theorem step_eq (e j : ℕ) : ((j + 1 : ℕ) : ℝ) / 2 ^ e - (j : ℝ) / 2 ^ e = 1 / 2 ^ e := by push_cast; ring

/-- between two nodes -/
theorem ser1_cell {O : On} {c0 : ℝ} {L : List (ℕ × ℝ)} (h : OnR O c0 L) {w0 : ℕ} {R0 : ℝ} (hw : W0 w0 R0) {e j : ℕ} (jm : j + 1 ≤ 2 ^ 24) (hj : R0 ≤ (j : ℝ) / 2 ^ e) {t : ℤ}
    (h0 : valO tab O e j ≤ t) (h1 : valO tab O e (j + 1) ≤ t) {r : ℝ} (hr : r ∈ Icc ((j : ℝ) / 2 ^ e) (((j + 1 : ℕ) : ℝ) / 2 ^ e)) : ser1 c0 L r ≤ ((t + loss O.dd w0 e : ℤ) : ℝ) / 2 ^ 30 := by
  have st := step_eq e j
  have hab : (j : ℝ) / 2 ^ e < ((j + 1 : ℕ) : ℝ) / 2 ^ e := by
    have : (0 : ℝ) < 1 / 2 ^ e := by positivity
    linarith
  have s0 : 0 ≤ sum1 L := by
    unfold sum1; refine List.sum_nonneg fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact mul_nonneg (abs_nonneg _) (KB_nonneg (h.N4 t ht))
  have n := (ser1_near (c0 := c0) h.N4 hw.1 hj hab).le (div_nonneg s0 (Real.sqrt_nonneg _)) hr
  rw [st] at n
  have l := loss_ok (e := e) hw h.dd s0
  have j55 := hw.1.trans hj
  have v0 := (valO_sound h (e := e) (j := j) (by omega) j55).trans (div_le_div_of_nonneg_right (Int.cast_le.2 h0) (by positivity))
  have v1 := (valO_sound h (e := e) (j := j + 1) jm (j55.trans hab.le)).trans (div_le_div_of_nonneg_right (Int.cast_le.2 h1) (by positivity))
  have := lin_le hr hab v0 v1
  push_cast; rw [add_div]; linarith

/-- **the scan of a one-partner series** -/
theorem scanO_sound {O : On} {c0 : ℝ} {L : List (ℕ × ℝ)} (h : OnR O c0 L) {w0 : ℕ} {R0 : ℝ} (hw : W0 w0 R0) {e j n : ℕ} (hn : 0 < n) (jm : j + n ≤ 2 ^ 24) (hj : R0 ≤ (j : ℝ) / 2 ^ e) {t : ℤ}
    (hs : scanO tab O e t n j = true) {r : ℝ} (h0 : (j : ℝ) / 2 ^ e ≤ r) (h1 : r ≤ ((j + n : ℕ) : ℝ) / 2 ^ e) : ser1 c0 L r ≤ ((t + loss O.dd w0 e : ℤ) : ℝ) / 2 ^ 30 := by
  obtain ⟨i, hi, hr⟩ := cell_of hn h0 h1
  refine ser1_cell h hw (by omega) (hj.trans ?_) (scanO_get n j hs i (by omega)) (by have := scanO_get n j hs (i + 1) (by omega); rwa [← add_assoc] at this) hr
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity)

/-! ### The data made from coefficients -/
def toR1 (l : List (ℕ × ℤ)) : List (ℕ × ℝ) := l.map fun t => (t.1, (t.2 : ℝ) / 2 ^ 24)
theorem foldl_isum (l : List ℕ) (a : ℕ) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, List.sum_cons]; ring
theorem isum_eq (l : List ℕ) : isum l = l.sum := by unfold isum; rw [foldl_isum]; simp
theorem mkSh_N (N : ℕ) : (mkSh N).N = N := rfl
theorem shsOK_sound {l : List Sh} (h : shsOK l = true) : ∀ s ∈ l, ShR s := fun s hs => shOK_sound (List.all_eq_true.1 h s hs)
theorem list_le {α : Type*} (f g : α → ℝ) : ∀ l : List α, (∀ t ∈ l, f t ≤ g t) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => by simp
  | t :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h t List.mem_cons_self) (list_le f g l fun t ht => h t (List.mem_cons_of_mem _ ht))
theorem list_mul {α : Type*} (f : α → ℝ) (c : ℝ) : ∀ l : List α, (l.map fun t => f t * c).sum = (l.map f).sum * c
  | [] => by simp
  | t :: l => by simp only [List.map_cons, List.sum_cons, add_mul, list_mul f c l]
theorem list_cast {α : Type*} (f : α → ℕ) : ∀ l : List α, (((l.map f).sum : ℕ) : ℝ) = (l.map fun t => (f t : ℝ)).sum
  | [] => by simp
  | t :: l => by simp only [List.map_cons, List.sum_cons, Nat.cast_add, list_cast f l]
theorem div_up (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have : a < (a / b + 1) * b := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb
  rw [div_le_iff₀ (by exact_mod_cast hb)]; exact_mod_cast this.le
theorem ShR.KB_le {s : Sh} (h : ShR s) : KB s.N ≤ s.d / 2 ^ 10 := h.d
theorem natAbs_real (c : ℤ) : ((c.natAbs : ℕ) : ℝ) = |(c : ℝ)| := by rw [Nat.cast_natAbs]; push_cast; rfl

theorem mkOn_ok {c0 : ℤ} {l : List (ℕ × ℤ)} (h : shsOK (l.map fun t => mkSh t.1) = true) : OnR (mkOn c0 l) (c0 / 2 ^ 24) (toR1 l) := by
  have hs := shsOK_sound h
  have hs : ∀ t ∈ l, ShR (mkSh t.1) := fun t ht => hs _ (List.mem_map.2 ⟨t, ht, rfl⟩)
  refine ⟨by simp [mkOn, toR1, mkSh_N, Function.comp_def], rfl, fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨s, h1, rfl⟩ := List.mem_map.1 ht; exact hs s h1
  · have e : ((mkOn c0 l).dd : ℕ) = ((l.map fun t => t.2.natAbs * (mkSh t.1).d).sum) / 2 ^ 34 + 1 := by simp [mkOn, isum_eq, List.map_map, Function.comp_def]
    rw [e]; refine le_trans ?_ (div_up _ _ (by positivity))
    rw [list_cast, div_eq_mul_inv, ← list_mul]; unfold sum1 toR1; rw [List.map_map]
    refine list_le _ _ l fun t ht => ?_
    have k := (hs t ht).KB_le
    rw [mkSh_N] at k
    simp only [Function.comp]; push_cast; rw [natAbs_real, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 24)]
    calc _ ≤ |(t.2 : ℝ)| / 2 ^ 24 * ((mkSh t.1).d / 2 ^ 10) := mul_le_mul_of_nonneg_left k (by positivity)
      _ = _ := by ring
  · have e : (mkOn c0 l).er = (l.map fun t => t.2.natAbs).sum * 3222 / 2 ^ 24 + 4 * l.length + 1 := by simp [mkOn, isum_eq]
    have e2 : (((mkOn c0 l).l.map fun t => |(t.2 : ℝ)| / 2 ^ 24 * (8 / 10 ^ 7) + 1 / 2 ^ 28).sum) = (l.map fun t => |(t.2 : ℝ)|).sum * (1 / 2 ^ 24 * (8 / 10 ^ 7)) + l.length / 2 ^ 28 := by
      simp only [mkOn, List.map_map, Function.comp_def]
      induction l with
      | nil => simp
      | cons t l ih =>
        have ih := ih (by unfold shsOK at h ⊢; rw [List.map_cons, List.all_cons, Bool.and_eq_true] at h; exact h.2) (fun s hs' => shsOK_sound h _ (List.mem_cons_of_mem _ hs')) (fun t ht => hs t (List.mem_cons_of_mem _ ht)) (by simp [mkOn, isum_eq])
        simp only [List.map_cons, List.sum_cons, List.length_cons]; rw [ih]; push_cast; ring
    rw [e, e2]
    set A := (l.map fun t => t.2.natAbs).sum with hA
    have a : (l.map fun t => |(t.2 : ℝ)|).sum = A := by rw [hA, list_cast]; simp only [natAbs_real]
    rw [a]
    have b := div_up (A * 3222) (2 ^ 24) (by positivity)
    have A0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    push_cast at b ⊢
    set Q := ((A * 3222 / 2 ^ 24 : ℕ) : ℝ)
    rw [show ((A : ℝ) * (1 / 2 ^ 24 * (8 / 10 ^ 7)) + l.length / 2 ^ 28) = (A * (1 / 2 ^ 24 * (8 / 10 ^ 7)) * 2 ^ 30 + 4 * l.length) / 2 ^ 30 by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    norm_num at b ⊢; linarith
end SigmaFifteen.Bes
