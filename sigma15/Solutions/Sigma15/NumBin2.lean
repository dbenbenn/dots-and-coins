import Solutions.Sigma15.NumBinS
import Solutions.Sigma15.NumBin1
/-!
# The table at the edge of the hexagon, the triangles, and the mixture
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Rule Arcs

/-- a table angle -/
def bin_ang (a : ℕ) : ℝ := 2 * Real.pi * a / NA
theorem NA_eq : (NA : ℝ) = 3072 := by norm_num [NA]
theorem ang_mono {a b : ℕ} (h : a ≤ b) : bin_ang a ≤ bin_ang b := by
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  unfold bin_ang; have := Real.pi_pos; gcongr
theorem ang_nn (a : ℕ) : 0 ≤ bin_ang a := by unfold bin_ang; have := Real.pi_pos; positivity
theorem ang_le {a : ℕ} (h : a ≤ 256) : bin_ang a ≤ Real.pi / 6 := by
  have := ang_mono h; refine this.trans (le_of_eq ?_); unfold bin_ang; rw [NA_eq]; push_cast; ring

theorem bin_div_up (a b : ℕ) : (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | h
  · simp
  · have hb : (0 : ℝ) < b := by exact_mod_cast h
    rw [div_le_iff₀ hb]
    have := (Nat.lt_div_mul_add h (a := a)).le
    calc (a : ℝ) ≤ ((a / b * b + b : ℕ) : ℝ) := by exact_mod_cast this
      _ = _ := by push_cast; ring

theorem slpD_aux {u : ℝ} {c s : ℕ} (h0 : 0 < Real.cos u) (hs : 0 ≤ Real.sin u) (h1 : (c : ℝ) ≥ 2 ^ 28 * Real.cos u) (h2 : (s : ℝ) ≤ 2 ^ 28 * Real.sin u) :
    (((s <<' 97) /' (c *' c *' c) : ℕ) : ℝ) ≤ 2 ^ 40 * bin_slp u := by
  unfold bin_slp
  simp only [div', mul', shl']
  refine Nat.cast_div_le.trans ?_
  have : 0 < 2 ^ 28 * Real.cos u := by positivity
  push_cast
  calc (s * 158456325028528675187087900672 : ℝ) / (c * c * c) ≤ (2 ^ 28 * Real.sin u * 158456325028528675187087900672) / ((2 ^ 28 * Real.cos u) * (2 ^ 28 * Real.cos u) * (2 ^ 28 * Real.cos u)) := by gcongr
    _ = 2 ^ 40 * (2 * Real.sin u / Real.cos u ^ 3) := by field_simp; ring
theorem slpU_aux {u : ℝ} {c s : ℕ} (h0 : 0 < Real.cos u) (hs : 0 ≤ Real.sin u) (h1 : (c : ℝ) ≤ 2 ^ 28 * Real.cos u) (h3 : 0 < c) (h2 : (s : ℝ) ≥ 2 ^ 28 * Real.sin u) :
    2 ^ 40 * bin_slp u ≤ (((s <<' 97) /' (c *' c *' c) +' 1 : ℕ) : ℝ) := by
  unfold bin_slp
  simp only [div', mul', shl', add']
  have hc : (0 : ℝ) < c := by exact_mod_cast h3
  have := bin_div_up (s * 158456325028528675187087900672) (c * c * c)
  push_cast at this ⊢
  refine le_trans ?_ this
  calc _ = (2 ^ 28 * Real.sin u * 158456325028528675187087900672) / ((2 ^ 28 * Real.cos u) * (2 ^ 28 * Real.cos u) * (2 ^ 28 * Real.cos u)) := by field_simp; ring
    _ ≤ _ := by gcongr

section table
variable {tab a : ℕ} (ht : TabOK tab) (h : a ≤ 256)
include ht h
theorem entry_cos : ((entry tab a %' 1073741824 -' 268435455 : ℕ) : ℝ) ≥ 2 ^ 28 * Real.cos (bin_ang a) ∧ ((entry tab a %' 1073741824 -' 268435457 : ℕ) : ℝ) ≤ 2 ^ 28 * Real.cos (bin_ang a) ∧
    0 < (entry tab a %' 1073741824 -' 268435457 : ℕ) := by
  obtain ⟨-, -, h1, -⟩ := ht a (h.trans_lt (by norm_num [NA]))
  have hc := cos_ge (ang_nn a) (ang_le h)
  have h3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have h1 := abs_le.1 h1
  simp only [mod', sub']
  generalize entry tab a % 1073741824 = c at *
  unfold bin_ang at *
  have hc1 : 268435458 ≤ c := by
    have : (268435458 : ℝ) ≤ c := by linarith
    exact_mod_cast this
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  exact ⟨by linarith, by linarith, by omega⟩
theorem entry_sin : ((entry tab a /' 1073741824 -' 268435455 : ℕ) : ℝ) ≥ 2 ^ 28 * Real.sin (bin_ang a) ∧ ((entry tab a /' 1073741824 -' 268435457 : ℕ) : ℝ) ≤ 2 ^ 28 * Real.sin (bin_ang a) := by
  obtain ⟨-, -, -, h1⟩ := ht a (h.trans_lt (by norm_num [NA]))
  have hs := sin_nn (ang_nn a) (ang_le h)
  have h1 := abs_le.1 h1
  simp only [div', sub']
  generalize entry tab a / 1073741824 = c at *
  unfold bin_ang at *
  have hc1 : 268435455 ≤ c := by
    have : (268435455 : ℝ) ≤ c := by linarith
    exact_mod_cast this
  refine ⟨by rw [Nat.cast_sub hc1]; push_cast; linarith, ?_⟩
  rcases le_total 268435457 c with h | h
  · rw [Nat.cast_sub h]; push_cast; linarith
  · rw [Nat.sub_eq_zero_of_le h]; push_cast; positivity
theorem secD_le : (secD (entry tab a) : ℝ) ≤ 2 ^ 40 * sec2 (bin_ang a) := by
  obtain ⟨h1, -, -⟩ := entry_cos ht h
  have h0 := cos_pos6 (ang_nn a) (ang_le h)
  unfold secD sec2
  generalize (entry tab a %' 1073741824 -' 268435455 : ℕ) = c at *
  simp only [div', mul']
  refine Nat.cast_div_le.trans ?_
  have : 0 < 2 ^ 28 * Real.cos (bin_ang a) := by positivity
  have h2 : (2 ^ 28 * Real.cos (bin_ang a)) * (2 ^ 28 * Real.cos (bin_ang a)) ≤ (c : ℝ) * c := mul_self_le_mul_self this.le h1
  push_cast
  calc (79228162514264337593543950336 : ℝ) / (c * c) ≤ 79228162514264337593543950336 / ((2 ^ 28 * Real.cos (bin_ang a)) * (2 ^ 28 * Real.cos (bin_ang a))) := by gcongr
    _ = _ := by field_simp; norm_num
theorem secU_ge : 2 ^ 40 * sec2 (bin_ang a) ≤ (secU (entry tab a) : ℝ) := by
  obtain ⟨-, h1, h3⟩ := entry_cos ht h
  have h0 := cos_pos6 (ang_nn a) (ang_le h)
  unfold secU sec2
  generalize (entry tab a %' 1073741824 -' 268435457 : ℕ) = c at *
  simp only [div', mul', add']
  have hc : (0 : ℝ) < c := by exact_mod_cast h3
  have : 0 < 2 ^ 28 * Real.cos (bin_ang a) := by positivity
  have h2 : (c : ℝ) * c ≤ (2 ^ 28 * Real.cos (bin_ang a)) * (2 ^ 28 * Real.cos (bin_ang a)) := mul_self_le_mul_self hc.le h1
  have := bin_div_up 79228162514264337593543950336 (c * c)
  push_cast at this ⊢
  refine le_trans ?_ this
  calc _ = 79228162514264337593543950336 / ((2 ^ 28 * Real.cos (bin_ang a)) * (2 ^ 28 * Real.cos (bin_ang a))) := by field_simp; norm_num
    _ ≤ _ := by gcongr
theorem slpD_le : (slpD (entry tab a) : ℝ) ≤ 2 ^ 40 * bin_slp (bin_ang a) :=
  slpD_aux (cos_pos6 (ang_nn a) (ang_le h)) (sin_nn (ang_nn a) (ang_le h)) (entry_cos ht h).1 (entry_sin ht h).2
theorem slpU_ge : 2 ^ 40 * bin_slp (bin_ang a) ≤ (slpU (entry tab a) : ℝ) :=
  slpU_aux (cos_pos6 (ang_nn a) (ang_le h)) (sin_nn (ang_nn a) (ang_le h)) (entry_cos ht h).2.1 (entry_cos ht h).2.2 (entry_sin ht h).1
end table

theorem levD_le {l ld : ℕ} : (levD l ld : ℝ) ≤ 2 ^ 40 * ((l : ℝ) / ld) := by
  unfold levD; simp only [div', shl']
  refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
theorem levD_lt {l ld : ℕ} : 2 ^ 40 * ((l : ℝ) / ld) ≤ levD l ld + 1 := by
  unfold levD; simp only [div', shl']
  have := bin_div_up (l * 2 ^ 40) ld
  refine le_trans (le_of_eq ?_) this; push_cast; ring
theorem below_ok {tab p l ld : ℕ} (ht : TabOK tab) (hp : p ≤ 256) (h : below (entry tab p) l ld = true) : sec2 (bin_ang p) ≤ (l : ℝ) / ld := by
  unfold below at h
  rw [Nat.ble_eq] at h
  have a := secU_ge ht hp
  have b := levD_le (l := l) (ld := ld)
  have c : (secU (entry tab p) : ℝ) ≤ levD l ld := by exact_mod_cast h
  have : 2 ^ 40 * sec2 (bin_ang p) ≤ 2 ^ 40 * ((l : ℝ) / ld) := a.trans (c.trans b)
  exact le_of_mul_le_mul_left this (by positivity)
theorem lastP_ok {tab l ld a : ℕ} (ht : TabOK tab) (n p : ℕ) (hp : p ≤ 256) :
    a ≤ lastP tab l ld a n p ∧ lastP tab l ld a n p ≤ max a p ∧ (bin_ang a = bin_ang (lastP tab l ld a n p) ∨ sec2 (bin_ang (lastP tab l ld a n p)) ≤ (l : ℝ) / ld) := by
  induction n generalizing p with
  | zero => exact ⟨le_rfl, le_max_left _ _, .inl rfl⟩
  | succ n ih =>
    unfold lastP
    cases h : Nat.ble p a with
    | true => rw [cond_true]; exact ⟨le_rfl, le_max_left _ _, .inl rfl⟩
    | false =>
      have hap : a < p := by
        by_contra hn; rw [Nat.ble_eq_true_of_le (not_lt.1 hn)] at h; exact absurd h (by simp)
      rw [cond_false]
      cases h' : below (entry tab p) l ld with
      | true => rw [cond_true]; exact ⟨hap.le, le_max_right _ _, .inr (below_ok ht hp h')⟩
      | false =>
        rw [cond_false]
        obtain ⟨i1, i2, i3⟩ := ih (p -' 1) ((Nat.sub_le p 1).trans hp)
        exact ⟨i1, i2.trans (max_le_max le_rfl (Nat.sub_le p 1)), i3⟩

theorem sub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; have : (a : ℝ) ≤ b := by exact_mod_cast h
    push_cast; linarith
theorem gp_up {tab q l ld : ℕ} (ht : TabOK tab) (hq : q ≤ 256) : 2 ^ 40 * gp ((l : ℝ) / ld) (bin_ang q) ≤ ((secU (entry tab q) -' levD l ld : ℕ) : ℝ) := by
  have a := secU_ge ht hq
  have b := levD_le (l := l) (ld := ld)
  have c := sub_ge (secU (entry tab q)) (levD l ld)
  unfold gp; simp only [sub']
  rw [mul_max_of_nonneg _ _ (by positivity)]
  exact max_le (by linarith) (by rw [mul_zero]; positivity)
theorem gp_dn {tab q l ld : ℕ} (ht : TabOK tab) (hq : q ≤ 256) : ((secD (entry tab q) -' (levD l ld +' 1) : ℕ) : ℝ) ≤ 2 ^ 40 * gp ((l : ℝ) / ld) (bin_ang q) := by
  have a := secD_le ht hq
  have b := levD_lt (l := l) (ld := ld)
  simp only [sub', add']
  rcases le_total (levD l ld + 1) (secD (entry tab q)) with h | h
  · rw [Nat.cast_sub h]; push_cast
    have : sec2 (bin_ang q) - (l : ℝ) / ld ≤ gp ((l : ℝ) / ld) (bin_ang q) := le_max_left _ _
    linarith
  · rw [Nat.sub_eq_zero_of_le h]; have := gp_nn ((l : ℝ) / ld) (bin_ang q); push_cast; positivity

theorem ang_diff {p q : ℕ} (h : p ≤ q) : bin_ang q - bin_ang p = ((q - p : ℕ) : ℝ) * (2 * Real.pi / NA) := by
  unfold bin_ang; rw [Nat.cast_sub h]; ring
theorem triU_ok {k d d' n : ℕ} {g g' s v : ℝ} (hg : 2 ^ 40 * g ≤ d) (hg' : d' ≤ 2 ^ 40 * g') (g0 : 0 ≤ g) (hk : k ≤ 2 ^ 40 * s)
    (A : ∀ K, 0 < K → K ≤ s → v ≤ (g ^ 2 - g' ^ 2) / (4 * K)) (B : v ≤ g * (n * (2 * Real.pi / NA)) / 2) : 2 ^ 40 * v ≤ triU k d d' n := by
  unfold triU
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · rw [show Nat.ble 1 0 = false from rfl, cond_false]
    have st := abs_le.1 step_near
    have := bin_div_up (d * (n * (STEP + 1))) 2199023255552
    simp only [add', mul', div']
    push_cast at this ⊢
    refine le_trans ?_ this
    have : 0 ≤ 2 * Real.pi / NA := by have := Real.pi_pos; positivity
    calc 2 ^ 40 * v ≤ 2 ^ 40 * (g * (n * (2 * Real.pi / NA)) / 2) := by gcongr
      _ = (2 ^ 40 * g) * (n * (2 ^ 40 * (2 * Real.pi / NA))) / 2199023255552 := by ring
      _ ≤ (d * (n * (STEP + 1))) / 2199023255552 := by gcongr; linarith
  · rw [show Nat.ble 1 k = true from Nat.ble_eq_true_of_le k0, cond_true]
    have k0' : (0 : ℝ) < k := by exact_mod_cast k0
    have A := A (k / 2 ^ 40) (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
    have := bin_div_up (d * d - d' * d') (4 * k)
    have sb := sub_ge (d * d) (d' * d')
    simp only [add', mul', div', sub']
    push_cast at this sb ⊢
    refine le_trans ?_ this
    calc 2 ^ 40 * v ≤ 2 ^ 40 * ((g ^ 2 - g' ^ 2) / (4 * (k / 2 ^ 40))) := by gcongr
      _ = ((2 ^ 40 * g) * (2 ^ 40 * g) - (2 ^ 40 * g') * (2 ^ 40 * g')) / (4 * k) := by field_simp
      _ ≤ _ := by gcongr; exact (sub_le_sub (mul_self_le_mul_self (by positivity) hg) (mul_self_le_mul_self (Nat.cast_nonneg _) hg')).trans sb
theorem triD_ok {k d d' : ℕ} {g g' s v : ℝ} (hg : d ≤ 2 ^ 40 * g) (hg' : 2 ^ 40 * g' ≤ d') (g0 : 0 ≤ g') (hk : 2 ^ 40 * s ≤ k) (k0 : 0 < k) (v0 : 0 ≤ v)
    (A : ∀ K, 0 < K → s ≤ K → (g ^ 2 - g' ^ 2) / (4 * K) ≤ v) : (triD k d d' : ℝ) ≤ 2 ^ 40 * v := by
  unfold triD; simp only [mul', div', sub']
  have k0' : (0 : ℝ) < k := by exact_mod_cast k0
  have A := A (k / 2 ^ 40) (by positivity) (by rw [le_div_iff₀ (by positivity)]; linarith)
  rcases le_total (d' * d') (d * d) with h | h
  · refine Nat.cast_div_le.trans ?_
    rw [Nat.cast_sub h]; push_cast
    calc (d * d - d' * d' : ℝ) / (4 * k) ≤ ((2 ^ 40 * g) * (2 ^ 40 * g) - (2 ^ 40 * g') * (2 ^ 40 * g')) / (4 * k) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact sub_le_sub (mul_self_le_mul_self (Nat.cast_nonneg _) hg) (mul_self_le_mul_self (by positivity) hg')
      _ = 2 ^ 40 * ((g ^ 2 - g' ^ 2) / (4 * (k / 2 ^ 40))) := by field_simp
      _ ≤ _ := by gcongr
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_div, Nat.cast_zero]; positivity

/-- **The small triangles** -/
theorem gap_ok {tab a q l ld : ℕ} {hi : ℝ} (ht : TabOK tab) (haq : a ≤ q) (hq : q ≤ 256) (h1 : 0 < (l : ℝ) / ld) (hh : (l : ℝ) / ld ≤ hi) :
    2 ^ 40 * √3 * volume.real (Bin (bin_ang a) (bin_ang q) (l / ld) hi) ≤ gapU tab a q l ld ∧
    (sec2 (bin_ang q) ≤ hi → (gapD tab a q l ld : ℝ) ≤ 2 ^ 40 * √3 * volume.real (Bin (bin_ang a) (bin_ang q) (l / ld) hi)) := by
  unfold gapU gapD
  rcases haq.eq_or_lt with rfl | hlt
  · rw [show Nat.beq a a = true from Nat.beq_refl a, Bin_self]; simp
  have hb : Nat.beq q a = false := by
    cases hb : Nat.beq q a with
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) hlt.ne'
    | false => rfl
  rw [hb, cond_false, cond_false]
  have hp := lastP_ok (l := l) (ld := ld) (a := a) ht 16 (q -' 1) ((Nat.sub_le q 1).trans hq)
  generalize lastP tab l ld a 16 (q -' 1) = p at *
  obtain ⟨p1, p2, p3⟩ := hp
  have p2 : p ≤ q := p2.trans (max_le hlt.le (Nat.sub_le q 1))
  have p256 := p2.trans hq
  have k0 : 0 < slpU (entry tab q) := Nat.succ_pos _
  rw [mul_assoc]
  refine ⟨?_, fun h2 => ?_⟩
  · obtain ⟨A, B⟩ := area_le (ang_nn a) (ang_mono p1) (ang_mono p2) (ang_le hq) h1 hh p3
    rw [ang_diff p2] at B
    exact triU_ok (gp_up ht hq) (gp_dn ht p256) (gp_nn _ _) (slpD_le ht p256) A B
  · exact triD_ok (gp_dn ht hq) (gp_up ht p256) (gp_nn _ _) (slpU_ge ht hq) k0 (by positivity) fun K hK hs =>
      area_ge (ang_nn a) (ang_mono p1) (ang_mono p2) (ang_le hq) h1 hh h2 hK hs

/-! ### The mixture -/
/-- **Total variation**: `A` the area of the region, `a j` of the pieces; `x` too much, `g` given up. -/
theorem mix_real {n : ℕ} {a m w : Fin n → ℝ} {A x g X G E : ℝ} (hA : 0 < A) (hm : ∀ j, m j ∈ Set.Icc (0 : ℝ) 1) (hx : 0 ≤ x) (hx' : x ≤ X) (hg : 0 ≤ g) (hg' : g ≤ G)
    (hs : A = ∑ j, a j - X + G) (hw : ∑ j, w j ≤ 1) (hE : ∑ j, max (w j - a j / A) 0 + X / A + (1 - ∑ j, w j) ≤ E) :
    |(∑ j, a j * m j - x + g) / A - ∑ j, w j * m j| ≤ E := by
  have e : (∑ j, a j * m j - x + g) / A = ∑ j, a j / A * m j - x / A + g / A := by
    rw [add_div, sub_div, Finset.sum_div]; simp only [div_mul_eq_mul_div]
  have e1 : ∑ j, a j / A = 1 + X / A - G / A := by
    rw [← Finset.sum_div]; field_simp; linarith
  have h1 : ∑ j, w j * m j - ∑ j, a j / A * m j ≤ ∑ j, max (w j - a j / A) 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sub_mul]
    calc (w j - a j / A) * m j ≤ max (w j - a j / A) 0 * m j := by have := (hm j).1; gcongr; exact le_max_left _ _
      _ ≤ _ := mul_le_of_le_one_right (le_max_right _ _) (hm j).2
  have h2 : ∑ j, a j / A * m j - ∑ j, w j * m j ≤ ∑ j, max (w j - a j / A) 0 + (∑ j, a j / A - ∑ j, w j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := hm j
    rcases max_cases (w j - a j / A) 0 with h | h <;> rw [h.1] <;> nlinarith [this.1, this.2]
  have x1 : x / A ≤ X / A := by gcongr
  have x0 : 0 ≤ x / A := by positivity
  have g1 : g / A ≤ G / A := by gcongr
  have g0 : 0 ≤ g / A := by positivity
  rw [e, abs_le]
  constructor <;> linarith
end SigmaFifteen.Num
