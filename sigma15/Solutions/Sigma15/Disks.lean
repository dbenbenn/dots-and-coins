import Solutions.Sigma15.Defs
import Solutions.Sigma15.Ends
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
/-!
# Part C: one partner as a union of disks

For a fixed `y` the partner `x` is not counted in `N` iff some point of `x + Λ` lies in the closed disk of radius `|y|` about `y`, and not in `M` iff one
lies in the open disk of radius `1` about `y / |y|`. On the circle `|x| = r` these are arcs shorter than a half turn.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Disks
open MeasureTheory SigmaFourteen Finset

lemma four_le {x : PQ} {a b : ℤ × ℤ} (h : a ≠ b) : 4 ≤ nsq ((x + latPt a.1 a.2) - (x + latPt b.1 b.2)) := by
  obtain ⟨i, j⟩ := a
  obtain ⟨k, l⟩ := b
  have e : nsq ((x + latPt i j) - (x + latPt k l)) =
      ((4 * ((i - k) ^ 2 + (i - k) * (j - l) + (j - l) ^ 2) : ℤ) : ℝ) := by
    simp only [nsq, latPt, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; push_cast; ring
  rw [e]
  have h1 : 1 ≤ (i - k) ^ 2 + (i - k) * (j - l) + (j - l) ^ 2 := by
    by_contra hc
    have h0 : (i - k) ^ 2 + (i - k) * (j - l) + (j - l) ^ 2 ≤ 0 := by omega
    have hj : j - l = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.1
      nlinarith [sq_nonneg (2 * (i - k) + (j - l)), sq_nonneg (j - l)]
    have hi : i - k = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.1
      rw [hj] at h0
      nlinarith [sq_nonneg (i - k)]
    exact h (Prod.ext (by simp only; omega) (by simp only; omega))
  exact_mod_cast (by omega : 4 ≤ 4 * ((i - k) ^ 2 + (i - k) * (j - l) + (j - l) ^ 2))

/-- No two open unit disks about lattice points meet. -/
lemma two_disks (x : PQ) {a b : ℤ × ℤ} (hab : a ≠ b) (ha : nsq (x + latPt a.1 a.2) < 1) (hb : nsq (x + latPt b.1 b.2) < 1) : False := by
  have h1 := four_le (x := x) hab
  generalize x + latPt a.1 a.2 = u at *
  generalize x + latPt b.1 b.2 = v at *
  simp only [nsq, Prod.fst_sub, Prod.snd_sub] at *
  nlinarith [sq_nonneg (u.1 + v.1), sq_nonneg (u.2 + v.2)]

/-- No three disks of squared radius below `4/3` about lattice points meet. -/
theorem three_disks {σ : ℝ} (hσ : σ < 4 / 3) (x : PQ) {a b c : ℤ × ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : nsq (x + latPt a.1 a.2) ≤ σ) (hb : nsq (x + latPt b.1 b.2) ≤ σ) (hc : nsq (x + latPt c.1 c.2) ≤ σ) : False := by
  have h1 := four_le (x := x) hab
  have h2 := four_le (x := x) hac
  have h3 := four_le (x := x) hbc
  generalize x + latPt a.1 a.2 = u at *
  generalize x + latPt b.1 b.2 = v at *
  generalize x + latPt c.1 c.2 = w at *
  simp only [nsq, Prod.fst_sub, Prod.snd_sub] at *
  nlinarith [sq_nonneg (u.1 + v.1 + w.1), sq_nonneg (u.2 + v.2 + w.2)]

open Classical in
/-- `x + a` lies in the closed disk of radius `|y|` about `y` -/
def dN (x y : PQ) (a : ℤ × ℤ) : ℝ := if nsq (x + latPt a.1 a.2 - y) ≤ nsq y then 1 else 0

/-- `y / |y|` -/
def dir (y : PQ) : PQ := (√(nsq y))⁻¹ • y

open Classical in
/-- `x + a` lies in the open unit disk about `y / |y|` -/
def dM (x y : PQ) (a : ℤ × ℤ) : ℝ := if nsq (x + latPt a.1 a.2 - dir y) < 1 then 1 else 0

lemma ip_comm (y c : PQ) : ip y c = ip c y := by unfold ip; ring

/-- `1 - disks + lenses` -/
theorem fN_eq {x y : PQ} (hy : nsq y < 4 / 3) (F : Finset (ℤ × ℤ)) (hF : ∀ a, nsq (x + latPt a.1 a.2 - y) ≤ nsq y → a ∈ F) :
    fN x y = 1 - ∑ a ∈ F, dN x y a + (∑ a ∈ F, ∑ b ∈ F.erase a, dN x y a * dN x y b) / 2 := by
  classical
  have e : ∀ a : ℤ × ℤ, x - y + latPt a.1 a.2 = x + latPt a.1 a.2 - y := fun a => by abel
  set S := F.filter fun a => nsq (x + latPt a.1 a.2 - y) ≤ nsq y with hS
  have hT : ∑ a ∈ F, dN x y a = (S.card : ℝ) := by simp [dN, hS]
  have h2 : ∑ a ∈ F, ∑ b ∈ F.erase a, dN x y a * dN x y b = (S.card : ℝ) ^ 2 - S.card := by
    have : ∀ a ∈ F, ∑ b ∈ F.erase a, dN x y a * dN x y b = dN x y a * S.card - dN x y a := by
      intro a ha
      have h := Finset.add_sum_erase F (dN x y) ha
      rw [hT] at h
      have h' : dN x y a * dN x y a = dN x y a := by unfold dN; split_ifs <;> simp
      rw [← Finset.mul_sum, ← h]
      linear_combination -h'
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, hT]; ring
  have hc : S.card ≤ 2 := by
    by_contra hc
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 (not_le.1 hc)
    simp only [hS, Finset.mem_filter] at ha hb hc
    exact three_disks hy (x - y) hab hac hbc (by rw [e]; exact ha.2) (by rw [e]; exact hb.2) (by rw [e]; exact hc.2)
  have hW : y ∈ W x ↔ S.card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp only [W, Set.mem_ofPred_eq]
    constructor
    · intro h a _ hn
      have := h a.1 a.2
      rw [PartA1.nsq_sub, ip_comm] at hn
      linarith
    · intro h i j
      by_contra hn
      have h3 : nsq (x + latPt i j - y) ≤ nsq y := by rw [PartA1.nsq_sub, ip_comm]; linarith
      exact h (hF (i, j) h3) h3
  rw [hT, h2, fN]
  simp only [hW]
  interval_cases S.card <;> norm_num

lemma nsq_pos {y : PQ} (hy : y ≠ 0) : 0 < nsq y := by
  refine (PartA1.nsq_nonneg y).lt_of_ne fun h => hy ?_
  unfold nsq at h
  have h1 : y.1 ^ 2 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
  have h2 : y.2 ^ 2 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
  exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h1) (pow_eq_zero_iff two_ne_zero |>.1 h2)

lemma nsq_dir {y : PQ} (hy : y ≠ 0) : nsq (dir y) = 1 := by
  have h0 := nsq_pos hy
  have h : nsq (dir y) = (√(nsq y) ^ 2)⁻¹ * nsq y := by
    simp only [nsq, dir, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [h, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']

theorem fM_eq {x y : PQ} (hy : y ≠ 0) (F : Finset (ℤ × ℤ)) (hF : ∀ a, nsq (x + latPt a.1 a.2 - dir y) < 1 → a ∈ F) :
    fM x y = 1 - ∑ a ∈ F, dM x y a := by
  classical
  have h0 : 0 < nsq y := nsq_pos hy
  have hs : 0 < √(nsq y) := Real.sqrt_pos.2 h0
  have e : ∀ a : ℤ × ℤ, x - dir y + latPt a.1 a.2 = x + latPt a.1 a.2 - dir y := fun a => by abel
  set S := F.filter fun a => nsq (x + latPt a.1 a.2 - dir y) < 1 with hS
  have hT : ∑ a ∈ F, dM x y a = (S.card : ℝ) := by simp [dM, hS]
  have hc : S.card ≤ 1 := by
    by_contra hc
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 hc)
    simp only [hS, Finset.mem_filter] at ha hb
    exact two_disks (x - dir y) hab (by rw [e]; exact ha.2) (by rw [e]; exact hb.2)
  have key : ∀ c : PQ, nsq (c - dir y) < 1 ↔ √(nsq y) * nsq c < 2 * ip y c := by
    intro c
    have h1 : ip c (dir y) = (√(nsq y))⁻¹ * ip y c := by
      simp only [ip, dir, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [PartA1.nsq_sub, nsq_dir hy, h1, ← mul_lt_mul_iff_right₀ hs]
    have h2 : √(nsq y) * (nsq c - 2 * ((√(nsq y))⁻¹ * ip y c) + 1) = √(nsq y) * nsq c - 2 * ip y c + √(nsq y) := by
      field_simp
    rw [h2]
    constructor <;> intro h <;> linarith
  have hW : y ∈ WM x ↔ S.card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp only [WM, Set.mem_ofPred_eq, key, not_lt]
    refine ⟨fun h a _ => h a.1 a.2, fun h i j => ?_⟩
    by_contra hn
    exact hn (h (hF (i, j) ((key _).2 (not_le.1 hn))))
  rw [hT, fM]
  simp only [hW]
  interval_cases S.card <;> norm_num

/-- The centers of the disks (`x` lies in the disk about `y - a`) are at least `|y|` away from `0`. -/
theorem center_far {y : PQ} (hy : y ∈ Hex) (a : ℤ × ℤ) : nsq y ≤ nsq (y - latPt a.1 a.2) := by
  exact (PartA1.mem_Hex_iff y).1 hy a.1 a.2
theorem center_far_dir {y : PQ} (hy : y ∈ Hex) (h1 : 1 ≤ nsq y) (a : ℤ × ℤ) : 1 ≤ nsq (dir y - latPt a.1 a.2) := by
  have h0 : y ≠ 0 := by
    rintro rfl
    norm_num [nsq] at h1
  rw [← nsq_dir h0]
  refine (PartA1.mem_Hex_iff _).1 (fun i j => ?_) a.1 a.2
  have hs : 1 ≤ √(nsq y) := Real.one_le_sqrt.2 h1
  have h2 : ip (dir y) (latPt i j) = (√(nsq y))⁻¹ * ip y (latPt i j) := by
    simp only [ip, dir, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [h2]
  have h3 := hy i j
  have h4 := PartA1.nsq_nonneg (latPt i j)
  have h5 : (√(nsq y))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have h6 : 0 ≤ (√(nsq y))⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h6]

/-! ### Arcs -/

theorem nsq_circ_sub (r R α φ : ℝ) : nsq (circ r α - circ R φ) = r ^ 2 + R ^ 2 - 2 * r * R * Real.cos (α - φ) := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h : 3 * (r * Real.sin α / √3 - R * Real.sin φ / √3) ^ 2 = (r * Real.sin α - R * Real.sin φ) ^ 2 := by
    rw [← sub_div, div_pow, h3]; ring
  simp only [nsq, circ, Prod.fst_sub, Prod.snd_sub]
  rw [h, Real.cos_sub]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq α + R ^ 2 * Real.sin_sq_add_cos_sq φ

/-- the cosine of half the length of the arc of the circle of radius `r` in the disk of squared radius `σ` about a point at distance `R` -/
def gc (σ R r : ℝ) : ℝ := (r ^ 2 + R ^ 2 - σ) / (2 * r * R)

/-- Half the length of the arc. -/
def hw (σ R r : ℝ) : ℝ := Real.arccos (gc σ R r)

/-- The arcs are at most a half turn long. -/
theorem hw_lt {σ R r : ℝ} (hr : 0 < r) (hR : 0 < R) (hσ : σ ≤ R ^ 2) : 0 < gc σ R r ∧ hw σ R r < Real.pi / 2 := by
  have h : 0 < gc σ R r := by
    unfold gc
    have := pow_pos hr 2
    exact div_pos (by linarith) (by positivity)
  exact ⟨h, Real.arccos_lt_pi_div_two.2 h⟩

lemma le_iff_cos {σ R r : ℝ} (hr : 0 < r) (hR : 0 < R) (α φ : ℝ) :
    nsq (circ r α - circ R φ) ≤ σ ↔ gc σ R r ≤ Real.cos (α - φ) := by
  rw [nsq_circ_sub, gc, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

lemma lt_iff_cos {σ R r : ℝ} (hr : 0 < r) (hR : 0 < R) (α φ : ℝ) :
    nsq (circ r α - circ R φ) < σ ↔ gc σ R r < Real.cos (α - φ) := by
  rw [nsq_circ_sub, gc, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

lemma le_cos_iff {g t : ℝ} (h0 : -1 ≤ g) (h1 : g ≤ 1) (ht : |t| ≤ Real.pi) : g ≤ Real.cos t ↔ |t| ≤ Real.arccos g := by
  rw [← Real.cos_abs t]
  constructor
  · intro h
    rw [← Real.arccos_cos (abs_nonneg t) ht]
    exact Real.arccos_le_arccos h
  · intro h
    rw [← Real.cos_arccos h0 h1]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (Real.arccos_le_pi g) h

lemma lt_cos_iff {g t : ℝ} (h0 : -1 ≤ g) (h1 : g ≤ 1) (ht : |t| ≤ Real.pi) : g < Real.cos t ↔ |t| < Real.arccos g := by
  rw [← Real.cos_abs t]
  constructor
  · intro h
    rw [← Real.arccos_cos (abs_nonneg t) ht]
    exact Real.arccos_lt_arccos h0 h (Real.cos_le_one _)
  · intro h
    rw [← Real.cos_arccos h0 h1]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t) (Real.arccos_le_pi g) h

lemma exists_turn (t : ℝ) : ∃ m : ℤ, |t + m * (2 * Real.pi)| ≤ Real.pi := by
  have h := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) t
  refine ⟨-toIocDiv Real.two_pi_pos (-Real.pi) t, ?_⟩
  have e : t + ((-toIocDiv Real.two_pi_pos (-Real.pi) t : ℤ) : ℝ) * (2 * Real.pi) = toIocMod Real.two_pi_pos (-Real.pi) t := by
    rw [toIocMod, zsmul_eq_mul]; push_cast; ring
  rw [e]
  exact abs_le.2 ⟨h.1.le, by linarith [h.2]⟩

lemma cos_turn (α φ : ℝ) (m : ℤ) : Real.cos (α + m * (2 * Real.pi) - φ) = Real.cos (α - φ) := by
  rw [show α + m * (2 * Real.pi) - φ = α - φ + m * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]

theorem mem_arc_iff {σ R r : ℝ} (hr : 0 < r) (hR : 0 < R) (hσ : σ ≤ R ^ 2) (hg : gc σ R r ≤ 1) (α φ : ℝ) :
    nsq (circ r α - circ R φ) ≤ σ ↔ ∃ m : ℤ, |α + m * (2 * Real.pi) - φ| ≤ hw σ R r := by
  have h0 := (hw_lt hr hR hσ).1
  rw [le_iff_cos hr hR, hw]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_turn (α - φ)
    rw [show α - φ + m * (2 * Real.pi) = α + m * (2 * Real.pi) - φ by ring] at hm
    exact ⟨m, (le_cos_iff (by linarith) hg hm).1 (by rwa [cos_turn])⟩
  · rintro ⟨m, hm⟩
    have := (le_cos_iff (by linarith) hg (hm.trans (Real.arccos_le_pi _))).2 hm
    rwa [cos_turn] at this

theorem mem_arc_iff_lt {σ R r : ℝ} (hr : 0 < r) (hR : 0 < R) (hσ : σ ≤ R ^ 2) (hg : gc σ R r ≤ 1) (α φ : ℝ) :
    nsq (circ r α - circ R φ) < σ ↔ ∃ m : ℤ, |α + m * (2 * Real.pi) - φ| < hw σ R r := by
  have h0 := (hw_lt hr hR hσ).1
  rw [lt_iff_cos hr hR, hw]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_turn (α - φ)
    rw [show α - φ + m * (2 * Real.pi) = α + m * (2 * Real.pi) - φ by ring] at hm
    exact ⟨m, (lt_cos_iff (by linarith) hg hm).1 (by rwa [cos_turn])⟩
  · rintro ⟨m, hm⟩
    have := (lt_cos_iff (by linarith) hg (hm.le.trans (Real.arccos_le_pi _))).2 hm
    rwa [cos_turn] at this

/-- No arc if the circle does not reach the disk. -/
theorem no_arc {σ R r : ℝ} (hr : 0 < r) (hR : 0 < R) (hg : 1 < gc σ R r) (α φ : ℝ) : ¬ nsq (circ r α - circ R φ) ≤ σ := by
  rw [le_iff_cos hr hR, not_le]
  exact (Real.cos_le_one _).trans_lt hg

/-- Two arcs, with centers lifted to distance at most a half turn, meet in one arc. -/
theorem mem_lens_iff {β₁ β₂ φ₁ φ₂ : ℝ} (h1 : β₁ < Real.pi / 2) (h2 : β₂ < Real.pi / 2) (hφ : |φ₁ - φ₂| ≤ Real.pi) (α : ℝ) :
    ((∃ m : ℤ, |α + m * (2 * Real.pi) - φ₁| ≤ β₁) ∧ ∃ m : ℤ, |α + m * (2 * Real.pi) - φ₂| ≤ β₂) ↔
      ∃ m : ℤ, max (φ₁ - β₁) (φ₂ - β₂) ≤ α + m * (2 * Real.pi) ∧ α + m * (2 * Real.pi) ≤ min (φ₁ + β₁) (φ₂ + β₂) := by
  constructor
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    have hp := Real.pi_pos
    have e : m = n := by
      rw [abs_le] at hm hn hφ
      have h3 : ((m - n : ℤ) : ℝ) < 1 := by
        push_cast; by_contra h; nlinarith
      have h4 : (-1 : ℝ) < ((m - n : ℤ) : ℝ) := by
        push_cast; by_contra h; nlinarith
      have h5 : m - n < 1 := by exact_mod_cast h3
      have h6 : -1 < m - n := by exact_mod_cast h4
      omega
    subst e
    rw [abs_le] at hm hn
    exact ⟨m, max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
  · rintro ⟨m, h, h'⟩
    rw [max_le_iff] at h
    rw [le_min_iff] at h'
    exact ⟨⟨m, abs_le.2 ⟨by linarith, by linarith⟩⟩, m, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- Enclosure of an end by the sign at a given angle; no `arccos` needed. -/
theorem end_sign {σ R r : ℝ} (hr : 0 < r) (hR : 0 < R) (hσ : σ ≤ R ^ 2) (hg : gc σ R r ≤ 1) {φ e : ℝ} (h0 : φ ≤ e) (h1 : e ≤ φ + Real.pi) :
    (nsq (circ r e - circ R φ) ≤ σ ↔ e ≤ φ + hw σ R r) ∧
      (nsq (circ r (2 * φ - e) - circ R φ) ≤ σ ↔ φ - hw σ R r ≤ 2 * φ - e) := by
  have hp := (hw_lt hr hR hσ).1
  have h2 : |e - φ| = e - φ := abs_of_nonneg (by linarith)
  have h3 : gc σ R r ≤ Real.cos (e - φ) ↔ e - φ ≤ hw σ R r := by
    rw [le_cos_iff (by linarith) hg (by rw [h2]; linarith), h2, hw]
  constructor
  · rw [le_iff_cos hr hR, h3]
    constructor <;> intro h <;> linarith
  · rw [le_iff_cos hr hR, show 2 * φ - e - φ = -(e - φ) by ring, Real.cos_neg, h3]
    constructor <;> intro h <;> linarith

lemma gc_deriv {σ R r : ℝ} (hr : 0 < r) (hR : 0 < R) :
    HasDerivAt (gc σ R) ((r ^ 2 - R ^ 2 + σ) / (2 * r ^ 2 * R)) r := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + R ^ 2 - σ) (2 * r) r := by
    simpa using ((hasDerivAt_pow 2 r).add_const (R ^ 2)).sub_const σ
  have h2 : HasDerivAt (fun r : ℝ => 2 * r * R) (2 * R) r := by
    simpa using ((hasDerivAt_id r).const_mul 2).mul_const R
  refine (h1.div h2 (by positivity)).congr_deriv ?_
  field_simp
  ring

lemma gc_deriv2 {σ R r : ℝ} (hr : 0 < r) (hR : 0 < R) :
    HasDerivAt (fun r => (r ^ 2 - R ^ 2 + σ) / (2 * r ^ 2 * R)) ((R ^ 2 - σ) / (r ^ 3 * R)) r := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 - R ^ 2 + σ) (2 * r) r := by
    simpa using ((hasDerivAt_pow 2 r).sub_const (R ^ 2)).add_const σ
  have h2 : HasDerivAt (fun r : ℝ => 2 * r ^ 2 * R) (2 * (2 * r) * R) r := by
    simpa using ((hasDerivAt_pow 2 r).const_mul 2).mul_const R
  refine (h1.div h2 (by positivity)).congr_deriv ?_
  field_simp
  ring

/-- How an end moves with the distance. -/
theorem hw_deriv {σ R r : ℝ} (hr : 0 < r) (hR : 0 < R) (hσ : σ ≤ R ^ 2) (hg : gc σ R r < 1) :
    HasDerivAt (hw σ R) (-((r ^ 2 - R ^ 2 + σ) / (2 * r ^ 2 * R)) / √(1 - gc σ R r ^ 2)) r := by
  have h0 := (hw_lt hr hR hσ).1
  have h := (Real.hasDerivAt_arccos (by linarith : gc σ R r ≠ -1) hg.ne).comp r (gc_deriv (σ := σ) hr hR)
  exact h.congr_deriv (by ring)

/-- The curvature of an end, on a cell that keeps away from the tangency. -/
theorem hw_interp {σ R r₀ r₁ G A B : ℝ} (hr : 0 < r₀) (h01 : r₀ ≤ r₁) (hR : 0 < R) (hσ : σ ≤ R ^ 2) (hG : G < 1)
    (hg : ∀ r ∈ Set.Icc r₀ r₁, gc σ R r ≤ G) (hA : ∀ r ∈ Set.Icc r₀ r₁, |r ^ 2 - R ^ 2 + σ| / (2 * r ^ 2 * R) ≤ A)
    (hB : (R ^ 2 - σ) / (r₀ ^ 3 * R) ≤ B) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |hw σ R ((1 - p) * r₀ + p * r₁) - ((1 - p) * hw σ R r₀ + p * hw σ R r₁)| ≤
      (B / √(1 - G ^ 2) + G * A ^ 2 / √(1 - G ^ 2) ^ 3) * (r₁ - r₀) ^ 2 / 8 := by
  have h0 : ∀ r ∈ Set.Icc r₀ r₁, 0 < r := fun r h => hr.trans_le h.1
  have hG0 : 0 < G := (hw_lt hr hR hσ).1.trans_le (hg r₀ ⟨le_rfl, h01⟩)
  have hsG : 0 < √(1 - G ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  refine Ends.interp_error (F' := fun r => -((r ^ 2 - R ^ 2 + σ) / (2 * r ^ 2 * R)) / √(1 - gc σ R r ^ 2))
    (F'' := fun r => -((R ^ 2 - σ) / (r ^ 3 * R) / √(1 - gc σ R r ^ 2) +
      gc σ R r * ((r ^ 2 - R ^ 2 + σ) / (2 * r ^ 2 * R)) ^ 2 / √(1 - gc σ R r ^ 2) ^ 3)) h01
    (fun r h => hw_deriv (h0 r h) hR hσ ((hg r h).trans_lt hG)) (fun r h => ?_) (fun r h => ?_) hp
  · have hr' := h0 r h
    have hg0 := (hw_lt hr' hR hσ).1
    have hgG := hg r h
    have hpos : 0 < 1 - gc σ R r ^ 2 := by nlinarith
    have hs := Real.sqrt_pos.2 hpos
    have d1 : HasDerivAt (fun r => √(1 - gc σ R r ^ 2))
        (-(2 * gc σ R r * ((r ^ 2 - R ^ 2 + σ) / (2 * r ^ 2 * R))) / (2 * √(1 - gc σ R r ^ 2))) r :=
      ((((gc_deriv (σ := σ) hr' hR).pow 2).const_sub 1).sqrt hpos.ne').congr_deriv (by simp)
    refine ((gc_deriv2 (σ := σ) hr' hR).neg.div d1 hs.ne').congr_deriv ?_
    have h2 := Real.sq_sqrt hpos.le
    simp only [Pi.neg_apply]
    generalize (R ^ 2 - σ) / (r ^ 3 * R) = g2
    generalize (r ^ 2 - R ^ 2 + σ) / (2 * r ^ 2 * R) = g1
    generalize √(1 - gc σ R r ^ 2) = s at *
    field_simp
    ring
  · have hr' := h0 r h
    have hg0 := (hw_lt hr' hR hσ).1
    have hgG := hg r h
    have hle : √(1 - G ^ 2) ≤ √(1 - gc σ R r ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hs := hsG.trans_le hle
    have b0 : 0 ≤ (R ^ 2 - σ) / (r ^ 3 * R) := div_nonneg (by linarith) (by positivity)
    have b1 : (R ^ 2 - σ) / (r ^ 3 * R) ≤ B := by
      refine le_trans ?_ hB
      have := pow_le_pow_left₀ hr.le h.1 3
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by gcongr)
    have b2 : ((r ^ 2 - R ^ 2 + σ) / (2 * r ^ 2 * R)) ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * r ^ 2 * R)]
      exact pow_le_pow_left₀ (by positivity) (hA r h) 2
    have b3 := b0.trans b1
    rw [abs_neg, abs_of_nonneg (by positivity)]
    gcongr

end SigmaFifteen.Disks
