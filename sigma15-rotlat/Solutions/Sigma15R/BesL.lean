import Solutions.Sigma15R.BesK
/-! # Scans of Bessel series: the joint scan of two partners and a pair -/
set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
namespace SigmaFifteen.Bes
open SigmaFourteen.Rotlat SigmaFifteen.FarR Set

theorem angs_get {T : Array (ℤ × ℤ)} {S : STab} {R f : ℕ} {b : ℤ} {z dz : ℕ} : ∀ (xs ys : List ℤ) (a : ℕ), angs T S R f b z dz a xs ys = true → ∀ i, i + 1 < xs.length →
    box T S R b f ((a + i) * 2 ^ 52) (2 ^ 51) z dz (xs.getD i 0) (ys.getD i 0) (xs.getD (i + 1) 0) (ys.getD (i + 1) 0) = true
  | [], _, _, _, i, hi => by simp at hi
  | [x], _, _, _, i, hi => by simp at hi
  | x :: x' :: xs, [], a, h, _, _ => by simp [angs] at h
  | x :: x' :: xs, [y], a, h, _, _ => by simp [angs] at h
  | x :: x' :: xs, y :: y' :: ys, a, h, i, hi => by
    rw [angs, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := angs_get (x' :: xs) (y' :: ys) (a + 1) h.2 i (by simpa using hi)
      rw [show a + 1 + i = a + (i + 1) by ring] at this
      simpa only [List.getD_cons_succ] using this
theorem scanJ_get {P : Pr} {X : Pre} {S : STab} {s : ℕ → ℤ} {e f : ℕ} {l : List Zc} : ∀ (n j : ℕ), scanJ P X S s e f l n j = true → ∀ i ≤ n, ∃ v, valsP P X e (j + i) = some v ∧ cells X S ((j + i) <<< (40 - e)) f (s (j + i)) v l = true
  | 0, j, h, i, hi => by
    obtain rfl : i = 0 := by omega
    rw [scanJ] at h; revert h; rw [add_zero]
    cases valsP P X e j with
    | none => intro h; simp at h
    | some v => exact fun h => ⟨v, rfl, h⟩
  | n + 1, j, h, i, hi => by
    rw [scanJ, Bool.and_eq_true] at h
    rcases i with _ | i
    · have h := h.1; revert h; rw [add_zero]
      cases valsP P X e j with
      | none => intro h; simp at h
      | some v => exact fun h => ⟨v, rfl, h⟩
    · have := scanJ_get n (j + 1) h.2 i (by omega)
      rwa [show j + 1 + i = j + (i + 1) by ring] at this

theorem lin_scale {a b u v x k c : ℝ} (hk : k ≠ 0) (hab : a < b) : lin (k * a) (k * b) (u / c) (v / c) (k * x) = lin a b u v x / c := by
  unfold lin; have : b - a ≠ 0 := by linarith
  have : k * b - k * a ≠ 0 := by rw [← mul_sub]; exact mul_ne_zero hk this
  rw [← mul_sub, ← mul_sub, ← mul_sub]; field_simp
theorem an_eq (x : ℝ) : an x = 2 * Real.pi / 2 ^ 62 * x := by unfold an; ring
theorem lin_an {a b u v x c : ℝ} (hab : a < b) : lin (an a) (an b) (u / c) (v / c) (an x) = lin a b u v x / c := by
  rw [an_eq a, an_eq b, an_eq x]; exact lin_scale (by have := Real.pi_pos; positivity) hab
theorem ph_an (a : ℕ) : ph a = an ((a * 2 ^ 52 : ℕ) : ℝ) := by unfold ph an; push_cast; norm_num; ring
theorem an_surj (φ : ℝ) : ∃ x, φ = an x := ⟨φ / (2 * Real.pi / 2 ^ 62), by rw [an_eq]; have := Real.pi_pos; field_simp⟩
theorem an_le_iff {x y : ℝ} : an x ≤ an y ↔ x ≤ y := by
  rw [an_eq, an_eq]; exact mul_le_mul_iff_right₀ (by have := Real.pi_pos; positivity)

/-- **one distance**: all angles from `ph a0` on, all `z` of the cell -/
theorem cell_sound {f : ℝ → ℝ} {S : STab} (hS : TabR S f) {P : Pr} {co : ℕ → ℕ → ℕ → ℤ} {c : ℕ → ℤ} (h : PrR P co c) {a0 e j fu : ℕ} (ha : a0 < 512) (jm : j ≤ 2 ^ 24) (r0 : 111 / 2 ≤ (j : ℝ) / 2 ^ e) (he : e ≤ 40)
    {s : ℤ} {v : List (List ℤ)} {l : List Zc} (hv : valsP P (mkPre P a0) e j = some v) (hc : cells (mkPre P a0) S (j <<< (40 - e)) fu s v l = true) {C : Zc} (hC : C ∈ l) (hi : C.i + 1 < P.n) (hz : 0 < C.dz)
    {φ y : ℝ} (h0 : ph a0 ≤ φ) (h1 : φ ≤ Real.pi) (hy : y ∈ Icc (C.z : ℝ) (C.z + 2 * C.dz))
    (o1 : (S.k0 : ℝ) / 2 ^ S.g ≤ opp (j / 2 ^ e) (y / 2 ^ 40) φ) (o2 : opp (j / 2 ^ e) (y / 2 ^ 40) φ < ((S.k0 + (S.A.size - 1) : ℕ) : ℝ) / 2 ^ S.g) :
    f (opp (j / 2 ^ e) (y / 2 ^ 40) φ) + lin C.z (C.z + 2 * C.dz) (ser2 (c C.i / 2 ^ 24) (L2 P co C.i) (j / 2 ^ e) φ) (ser2 (c (C.i + 1) / 2 ^ 24) (L2 P co (C.i + 1)) (j / 2 ^ e) φ) y ≤ ((C.t - s : ℤ) : ℝ) / 2 ^ 30 := by
  obtain ⟨V, hV, k⟩ := valsP_sound h jm r0 hv
  obtain ⟨a, ha', hφ⟩ := cell_ph ha h0 h1
  unfold cells at hc
  have q := List.all_eq_true.1 hc C hC
  rw [mkPre_tb, mkPre_a0, hV, getD_map_range _ _ (by omega), getD_map_range _ _ hi] at q
  have q := angs_get _ _ _ q a (by simp; omega)
  rw [getD_map_range _ _ (by omega), getD_map_range _ _ (by omega), getD_map_range _ _ (by omega), getD_map_range _ _ (by omega)] at q
  obtain ⟨x, rfl⟩ := an_surj φ
  have eR : ((j <<< (40 - e) : ℕ) : ℝ) / 2 ^ 40 = (j : ℝ) / 2 ^ e := by
    rw [Nat.shiftLeft_eq]; push_cast
    rw [show (2 : ℝ) ^ 40 = 2 ^ (40 - e) * 2 ^ e by rw [← pow_add]; congr 1; omega]; field_simp
  have ex : ph (a0 + a + 1) = an ((((a0 + a) * 2 ^ 52 : ℕ) : ℝ) + 2 * ((2 ^ 51 : ℕ) : ℝ)) := by rw [ph_an]; congr 1; push_cast; ring
  have ex0 := ph_an (a0 + a)
  have hx : x ∈ Icc (((a0 + a) * 2 ^ 52 : ℕ) : ℝ) ((((a0 + a) * 2 ^ 52 : ℕ) : ℝ) + 2 * ((2 ^ 51 : ℕ) : ℝ)) := by
    rw [ex, ex0] at hφ; exact ⟨an_le_iff.1 hφ.1, an_le_iff.1 hφ.2⟩
  have dzp : (0 : ℝ) < C.dz := by exact_mod_cast hz
  have B := box_sound csT_tab hS _ _ _ _ _ _ _ _ _ q (by norm_num) hz (by omega) x hx y hy (by rw [eR]; exact o1) (by rw [eR]; exact o2)
  rw [eR] at B
  have hlt : (((a0 + a) * 2 ^ 52 : ℕ) : ℝ) < (((a0 + a) * 2 ^ 52 : ℕ) : ℝ) + 2 * ((2 ^ 51 : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((2 ^ 51 : ℕ) : ℝ) := by positivity
    linarith
  have nd : ∀ z < P.n, ser2 (c z / 2 ^ 24) (L2 P co z) (j / 2 ^ e) (an x) ≤ lin (((a0 + a) * 2 ^ 52 : ℕ) : ℝ) ((((a0 + a) * 2 ^ 52 : ℕ) : ℝ) + 2 * ((2 ^ 51 : ℕ) : ℝ)) (V z a) (V z (a + 1)) x / 2 ^ 30 := fun z hz => by
    have := k z hz a ha' _ hφ
    rwa [ex, ex0, lin_an hlt] at this
  have L := lin_mono hy (by linarith) (nd C.i (by omega)) (nd (C.i + 1) hi)
  have L2 : ∀ u v : ℝ, lin (C.z : ℝ) (C.z + 2 * C.dz) (u / 2 ^ 30) (v / 2 ^ 30) y = lin (C.z : ℝ) (C.z + 2 * C.dz) u v y / 2 ^ 30 := fun u v => by unfold lin; ring
  rw [L2] at L
  unfold bil at B
  have := div_le_div_of_nonneg_right B (by positivity : (0 : ℝ) ≤ 2 ^ 30)
  rw [add_div, mul_div_cancel_right₀ _ (by positivity)] at this
  linarith

theorem lin_conv {a b x : ℝ} (hx : x ∈ Icc a b) (hab : a < b) : ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ ∀ u v, lin a b u v x = s * u + t * v := by
  have d : 0 < b - a := by linarith
  refine ⟨(b - x) / (b - a), (x - a) / (b - a), div_nonneg (by linarith [hx.2]) d.le, div_nonneg (by linarith [hx.1]) d.le, by field_simp; ring, fun u v => ?_⟩
  unfold lin; ring
theorem cos248 : Real.cos (ph 248) ≤ 1 / 20 := by
  have e : ph 248 = Real.pi / 2 - Real.pi / 64 := by unfold ph; push_cast; ring
  rw [e, Real.cos_pi_div_two_sub]
  exact (Real.sin_le (by positivity)).trans (by linarith [Real.pi_lt_d2])
/-- beyond `ph 248` the third side is at most `1 / 4` smaller -/
theorem opp_lo {r z φ : ℝ} (z0 : 0 ≤ z) (z4 : z ≤ 4) (h0 : ph 248 ≤ φ) (h1 : φ ≤ Real.pi) : r - 1 / 4 ≤ opp r z φ := by
  have c := (Real.cos_le_cos_of_nonneg_of_le_pi (by unfold ph; positivity) h1 h0).trans cos248
  rw [opp_eq]
  have : r - z * Real.cos φ ≤ √((r - z * Real.cos φ) ^ 2 + (z * Real.sin φ) ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (z * Real.sin φ)])
  have : z * Real.cos φ ≤ z * (1 / 20) := mul_le_mul_of_nonneg_left c z0
  linarith
theorem opp_hi {r z φ : ℝ} (r0 : 0 ≤ r) (z0 : 0 ≤ z) : opp r z φ ≤ r + z := by
  unfold opp; refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos φ) (by positivity : 0 ≤ 2 * r * z); nlinarith

set_option maxHeartbeats 1000000 in
/-- **the joint scan** -/
theorem blkJ_sound {O : On} {c0 : ℝ} {L : List (ℕ × ℝ)} (hO : OnR O c0 L) {P : Pr} {co : ℕ → ℕ → ℕ → ℤ} {c : ℕ → ℤ} (h : PrR P co c) {l : List (ℕ × ℕ × ℕ × ℤ)} {e fu g j n : ℕ}
    (hb : blkJ P O l e fu g j n = true) {C : ℕ × ℕ × ℕ × ℤ} (hC : C ∈ l) {φ ζ : ℝ} (h0 : ph 248 ≤ φ) (h1 : φ ≤ Real.pi) (hζ : ζ ∈ Icc ((C.2.1 : ℝ) / 2 ^ 28) ((C.2.2.1 : ℝ) / 2 ^ 28))
    {r : ℝ} (hr : r ∈ Icc ((j : ℝ) / 2 ^ e) (((j + n : ℕ) : ℝ) / 2 ^ e)) :
    ser1 c0 L r + ser1 c0 L (opp r ζ φ) + lin ((C.2.1 : ℝ) / 2 ^ 28) ((C.2.2.1 : ℝ) / 2 ^ 28) (ser2 (c C.1 / 2 ^ 24) (L2 P co C.1) r φ) (ser2 (c (C.1 + 1) / 2 ^ 24) (L2 P co (C.1 + 1)) r φ) ζ ≤ C.2.2.2 / 2 ^ 16 := by
  unfold blkJ at hb; dsimp only at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, w7⟩, _⟩, w8⟩, w9⟩ := hb
  obtain ⟨⟨c1, c2⟩, c3⟩ : (C.1 + 1 < P.n ∧ C.2.1 < C.2.2.1) ∧ C.2.2.1 ≤ 2 ^ 30 := by
    have := List.all_eq_true.1 w8 C hC; simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  have hw := wfOK_sound w1
  have pp := wfOK_pos w1
  have hp := p_real pp
  rw [hp] at hw
  have hw' := wfOK_sound w2
  set p := 4 * j - 2 ^ e with hpd
  set w := wf p (e + 2)
  set k0 := p * 2 ^ g / 2 ^ (e + 2) with hk0
  set m := (j + n + 4 * 2 ^ e) * 2 ^ g / 2 ^ e + 2 - k0 with hm
  set w' := wf k0 g
  obtain ⟨hT, hs⟩ := mkS_ok hO w7 hw' (n := m + 1) (by omega)
  set S := mkS tab O g k0 (m + 1) (Int.ofNat (loss O.dd w' g)) with hSd
  have eg : S.g = g := by rw [hSd]; unfold mkS; rfl
  have ek : S.k0 = k0 := by rw [hSd]; unfold mkS; rfl
  have G : (0 : ℝ) < 2 ^ g := by positivity
  have E : (0 : ℝ) < 2 ^ e := by positivity
  have z0 : 0 ≤ ζ := (by positivity : (0 : ℝ) ≤ (C.2.1 : ℝ) / 2 ^ 28).trans hζ.1
  have z4 : ζ ≤ 4 := hζ.2.trans (by rw [div_le_iff₀ (by positivity)]; have : (C.2.2.1 : ℝ) ≤ 2 ^ 30 := by exact_mod_cast c3
                                    linarith)
  -- the range of the table
  have t0 : (k0 : ℝ) / 2 ^ g ≤ (j : ℝ) / 2 ^ e - 1 / 4 := by
    rw [← hp, div_le_div_iff₀ G (by positivity)]
    have : k0 * 2 ^ (e + 2) ≤ p * 2 ^ g := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have t1 : ((j + n : ℕ) : ℝ) / 2 ^ e + 4 < ((k0 + (m + 1 - 1) : ℕ) : ℝ) / 2 ^ g := by
    have a : (j + n + 4 * 2 ^ e) * 2 ^ g < ((j + n + 4 * 2 ^ e) * 2 ^ g / 2 ^ e + 1) * 2 ^ e := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)
    have b : (j + n + 4 * 2 ^ e) * 2 ^ g / 2 ^ e + 1 ≤ k0 + (m + 1 - 1) := by omega
    have : (j + n + 4 * 2 ^ e) * 2 ^ g < (k0 + (m + 1 - 1)) * 2 ^ e := a.trans_le (Nat.mul_le_mul_right _ b)
    have : (((j + n : ℕ) : ℝ) + 4 * 2 ^ e) * 2 ^ g < ((k0 + (m + 1 - 1) : ℕ) : ℝ) * 2 ^ e := by exact_mod_cast this
    rw [show ((j + n : ℕ) : ℝ) / 2 ^ e + 4 = (((j + n : ℕ) : ℝ) + 4 * 2 ^ e) / 2 ^ e by field_simp, div_lt_div_iff₀ E G]; exact this
  obtain ⟨i, hi, hr⟩ := cell_of w3 hr.1 hr.2
  have st := step_eq e (j + i)
  have pe : (0 : ℝ) < 1 / 2 ^ e := by positivity
  set T : ℤ := C.2.2.2 * 2 ^ 14 - Int.ofNat (loss (2 * O.dd + max (P.dd.getD C.1 0) (P.dd.getD (C.1 + 1) 0)) w e) with hTd
  set A := lin ((C.2.1 : ℝ) / 2 ^ 28) ((C.2.2.1 : ℝ) / 2 ^ 28) with hA
  have zlt : (C.2.1 : ℝ) / 2 ^ 28 < (C.2.2.1 : ℝ) / 2 ^ 28 := div_lt_div_of_pos_right (Nat.cast_lt.2 c2) (by positivity)
  -- a node
  have node : ∀ i ≤ n, ser1 c0 L (((j + i : ℕ) : ℝ) / 2 ^ e) + ser1 c0 L (opp (((j + i : ℕ) : ℝ) / 2 ^ e) ζ φ) +
      A (ser2 (c C.1 / 2 ^ 24) (L2 P co C.1) (((j + i : ℕ) : ℝ) / 2 ^ e) φ) (ser2 (c (C.1 + 1) / 2 ^ 24) (L2 P co (C.1 + 1)) (((j + i : ℕ) : ℝ) / 2 ^ e) φ) ζ ≤ (T : ℝ) / 2 ^ 30 := fun i hi => by
    obtain ⟨v, v1, v2⟩ := scanJ_get n j w9 i hi
    have hj : (j : ℝ) / 2 ^ e ≤ ((j + i : ℕ) : ℝ) / 2 ^ e := div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity)
    have hj' : ((j + i : ℕ) : ℝ) / 2 ^ e ≤ ((j + n : ℕ) : ℝ) / 2 ^ e := div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity)
    have r55 : 111 / 2 ≤ ((j + i : ℕ) : ℝ) / 2 ^ e := by linarith [hw.1]
    have b := valO_sound hO (e := e) (j := j + i) (by omega) r55
    have eζ : ζ * 2 ^ 40 / 2 ^ 40 = ζ := by field_simp
    have lo := opp_lo (r := ((j + i : ℕ) : ℝ) / 2 ^ e) z0 z4 h0 h1
    have hi' := opp_hi (r := ((j + i : ℕ) : ℝ) / 2 ^ e) (φ := φ) (by positivity) z0
    have en : (((C.2.1 * 2 ^ 12 : ℕ) : ℝ) + 2 * (((C.2.2.1 - C.2.1) * 2 ^ 11 : ℕ) : ℝ)) = 2 ^ 40 * ((C.2.2.1 : ℝ) / 2 ^ 28) := by
      rw [Nat.cast_mul (C.2.2.1 - C.2.1), Nat.cast_sub c2.le]; push_cast; ring
    have en0 : ((C.2.1 * 2 ^ 12 : ℕ) : ℝ) = 2 ^ 40 * ((C.2.1 : ℝ) / 2 ^ 28) := by push_cast; ring
    have a := cell_sound hT h (a0 := 248) (by norm_num) (by omega) r55 w6 v1 v2 (List.mem_map.2 ⟨C, hC, rfl⟩) c1 (Nat.mul_pos (by omega) (by positivity)) h0 h1 (y := ζ * 2 ^ 40)
      ⟨by show ((C.2.1 * 2 ^ 12 : ℕ) : ℝ) ≤ _
          rw [en0]; linarith [hζ.1],
       by show _ ≤ ((C.2.1 * 2 ^ 12 : ℕ) : ℝ) + 2 * (((C.2.2.1 - C.2.1) * 2 ^ 11 : ℕ) : ℝ)
          rw [en]; linarith [hζ.2]⟩ (by rw [eζ, eg, ek]; linarith) (by rw [eζ, eg, ek, hs]; linarith)
    simp only at a
    rw [eζ, en, en0, mul_comm ζ] at a
    have ls := lin_scale (k := 2 ^ 40) (x := ζ) (c := 1) (u := ser2 (c C.1 / 2 ^ 24) (L2 P co C.1) (((j + i : ℕ) : ℝ) / 2 ^ e) φ) (v := ser2 (c (C.1 + 1) / 2 ^ 24) (L2 P co (C.1 + 1)) (((j + i : ℕ) : ℝ) / 2 ^ e) φ) (by positivity) zlt
    simp only [div_one] at ls
    rw [ls] at a
    change _ ≤ ((T - valO tab O e (j + i) : ℤ) : ℝ) / 2 ^ 30 at a
    rw [Int.cast_sub, sub_div] at a
    rw [hA]; linarith
  have n0 := node i (by omega)
  have n1 := node (i + 1) (by omega)
  rw [← add_assoc] at n1
  have hj : (j : ℝ) / 2 ^ e ≤ ((j + i : ℕ) : ℝ) / 2 ^ e := div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity)
  have hab : ((j + i : ℕ) : ℝ) / 2 ^ e < ((j + i + 1 : ℕ) : ℝ) / 2 ^ e := by linarith
  have Rj : (j : ℝ) / 2 ^ e - 1 / 4 ≤ ((j + i : ℕ) : ℝ) / 2 ^ e := by linarith
  obtain ⟨s, t, s0, t0', stt, hl⟩ := lin_conv hζ zlt
  rw [← hA] at hl
  simp only [hl] at n0 n1 ⊢
  have x1 := sum1_nonneg hO.N4
  have x2 := sum2_nonneg (h.N4 C.1)
  have x3 := sum2_nonneg (h.N4 (C.1 + 1))
  set K := sum1 L + sum1 L + (s * sum2 (L2 P co C.1) + t * sum2 (L2 P co (C.1 + 1))) with hK
  have K0 : 0 ≤ K := by positivity
  set R0 := (j : ℝ) / 2 ^ e - 1 / 4 with hR0
  have nr0 := ((ser1_near (c0 := c0) hO.N4 hw.1 Rj hab).add (ser1_opp_near (c0 := c0) (z := ζ) (φ := φ) hO.N4 hw.1 (by rw [abs_of_nonneg z0]; exact z4) (fun x hx => (by rw [hR0]; linarith [hx.1] : R0 ≤ x - 1 / 4).trans (opp_lo z0 z4 h0 h1)) hab)).add
    (((ser2_near (c0 := c C.1 / 2 ^ 24) (h.N4 C.1) φ hw.1 Rj hab).const_mul s).add ((ser2_near (c0 := c (C.1 + 1) / 2 ^ 24) (h.N4 (C.1 + 1)) φ hw.1 Rj hab).const_mul t))
  rw [abs_of_nonneg s0, abs_of_nonneg t0'] at nr0
  have eK : sum1 L / √R0 + sum1 L / √R0 + (s * (sum2 (L2 P co C.1) / √R0) + t * (sum2 (L2 P co (C.1 + 1)) / √R0)) = K / √R0 := by rw [hK]; ring
  rw [eK] at nr0
  have nr := nr0.le (by positivity) hr
  rw [st] at nr
  have Kd : K ≤ ((2 * O.dd + max (P.dd.getD C.1 0) (P.dd.getD (C.1 + 1) 0) : ℕ) : ℝ) := by
    have d1 := h.dd C.1 (by omega); have d2 := h.dd (C.1 + 1) c1; have d3 := hO.dd
    have e1 : ((P.dd.getD C.1 0 : ℕ) : ℝ) ≤ ((max (P.dd.getD C.1 0) (P.dd.getD (C.1 + 1) 0) : ℕ) : ℝ) := Nat.cast_le.2 (le_max_left _ _)
    have e2 : ((P.dd.getD (C.1 + 1) 0 : ℕ) : ℝ) ≤ ((max (P.dd.getD C.1 0) (P.dd.getD (C.1 + 1) 0) : ℕ) : ℝ) := Nat.cast_le.2 (le_max_right _ _)
    rw [Nat.cast_add]
    set M := ((max (P.dd.getD C.1 0) (P.dd.getD (C.1 + 1) 0) : ℕ) : ℝ)
    have f1 := mul_le_mul_of_nonneg_left (d1.trans e1) s0
    have f2 := mul_le_mul_of_nonneg_left (d2.trans e2) t0'
    have f3 : s * M + t * M = M := by rw [← add_mul, stt, one_mul]
    push_cast; linarith
  have lo := loss_ok (e := e) hw Kd K0
  have li := lin_le hr hab n0 n1
  refine t_units _ (loss (2 * O.dd + max (P.dd.getD C.1 0) (P.dd.getD (C.1 + 1) 0)) w e) _ ?_
  rw [← hTd, Int.cast_add, add_div, Int.cast_natCast]; linarith
end SigmaFifteen.Bes
