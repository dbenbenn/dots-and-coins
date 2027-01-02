import Solutions.Sigma15.OneInt
/-! # One far partner: geometry of the region of a partner by directions

A direction of the half sector is `v = (1, t)`, `0 ≤ t ≤ 1/3`, a point `y = (s, s t)`, `0 < s ≤ 1`; `w = 1 + 3 t²`, `nsq y = s² w`.
For a partner `x` and `c` in `x + Λ` put `a = 2 ip v c`, `N = nsq c`. Then `y ∈ W x` if `s a < N` for all `c`, and `y ∈ WM x` if `a ≤ √w N` for all `c`.
- `far_lat`, `lat7`: for `nsq x ≤ 4/3` only the seven shortest lattice vectors matter.
- `sig_lower`: `s a ≥ N` implies `s² ≥ 4 ip c z - 2 a W - q²` for every vector `z` and `q > 0`, `W q ≥ nsq z`: a lower bound of `σ_c = (N / a)²` that is linear in `c` and in `t`.
- `quot_seg`: `N / a` is convex in `(c, a)`.
- `inv_chord`, `inv_tan`: `w⁻¹` is concave on `[0, 1/3]`. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFifteen

theorem ip_sq_le (c z : PQ) : ip c z ^ 2 ≤ nsq c * nsq z := by
  unfold ip nsq; nlinarith [sq_nonneg (c.1 * z.2 - c.2 * z.1)]
theorem nsq_nonneg' (c : PQ) : 0 ≤ nsq c := by unfold nsq; positivity
theorem ip_ray (s t : ℝ) (c : PQ) : ip (s, s * t) c = s * ip (1, t) c := by unfold ip; ring
theorem nsq_ray (s t : ℝ) : nsq (s, s * t) = s ^ 2 * (1 + 3 * t ^ 2) := by unfold nsq; ring

/-- lattice vectors of length at least `√12` do not matter -/
theorem far_lat {x y l : PQ} (hx : nsq x ≤ 4 / 3) (hy : nsq y < 4 / 3) (hl : 12 ≤ nsq l) : 2 * ip y (x + l) < nsq (x + l) := by
  have h : nsq l ≤ 3 * (nsq (x + l - y) + nsq y + nsq x) := by
    unfold nsq; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    nlinarith [sq_nonneg (x.1 + l.1 - y.1 - y.1), sq_nonneg (x.1 + l.1 - y.1 + x.1), sq_nonneg (y.1 + x.1), sq_nonneg (x.2 + l.2 - y.2 - y.2), sq_nonneg (x.2 + l.2 - y.2 + x.2), sq_nonneg (y.2 + x.2)]
  have e : nsq (x + l - y) = nsq (x + l) - 2 * ip y (x + l) + nsq y := by
    unfold nsq ip; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; ring
  linarith

/-- the seven lattice vectors of the program -/
noncomputable def off (j : ℕ) : PQ := match j with
  | 0 => (0, 0) | 1 => (2, 0) | 2 => (-2, 0) | 3 => (1, 1) | 4 => (-1, 1) | 5 => (1, -1) | _ => (-1, -1)
theorem off_lat (j : ℕ) : ∃ a b : ℤ, off j = latPt a b := by
  unfold off; split
  · exact ⟨0, 0, by simp [latPt]⟩
  · exact ⟨1, 0, by simp [latPt]⟩
  · exact ⟨-1, 0, by simp [latPt]⟩
  · exact ⟨0, 1, by simp [latPt]⟩
  · exact ⟨-1, 1, by ext <;> simp [latPt]; norm_num⟩
  · exact ⟨1, -1, by ext <;> simp [latPt]; norm_num⟩
  · exact ⟨0, -1, by simp [latPt]⟩
theorem lat7 (i j : ℤ) : 12 ≤ nsq (latPt i j) ∨ ∃ k < 7, latPt i j = off k := by
  by_cases h : 3 ≤ i ^ 2 + i * j + j ^ 2
  · left
    have h' : (3 : ℝ) ≤ (i : ℝ) ^ 2 + i * j + (j : ℝ) ^ 2 := by exact_mod_cast h
    unfold nsq latPt; simp only; nlinarith
  · right
    have h1 : i ^ 2 ≤ 2 := by nlinarith [sq_nonneg (i + 2 * j)]
    have h2 : j ^ 2 ≤ 2 := by nlinarith [sq_nonneg (j + 2 * i)]
    have i1 : -1 ≤ i := by nlinarith
    have i2 : i ≤ 1 := by nlinarith
    have j1 : -1 ≤ j := by nlinarith
    have j2 : j ≤ 1 := by nlinarith
    interval_cases i <;> interval_cases j <;> norm_num at h
    · exact ⟨2, by norm_num, by ext <;> simp [latPt, off]⟩
    · exact ⟨4, by norm_num, by ext <;> simp [latPt, off]; norm_num⟩
    · exact ⟨6, by norm_num, by ext <;> simp [latPt, off]⟩
    · exact ⟨0, by norm_num, by ext <;> simp [latPt, off]⟩
    · exact ⟨3, by norm_num, by ext <;> simp [latPt, off]⟩
    · exact ⟨5, by norm_num, by ext <;> simp [latPt, off]; norm_num⟩
    · exact ⟨1, by norm_num, by ext <;> simp [latPt, off]⟩

/-- **Lower bound of the level** where the region of `c` begins, linear in `c` and in `a` -/
theorem sig_lower {c z : PQ} {s a W q : ℝ} (hs : 0 < s) (h : nsq c ≤ s * a) (hq : 0 < q) (hW : nsq z ≤ W * q) : 4 * ip c z - 2 * a * W - q ^ 2 ≤ s ^ 2 := by
  have n0 := nsq_nonneg' c; have m0 := nsq_nonneg' z
  have a0 : 0 ≤ a := by by_contra hh; have := mul_neg_of_pos_of_neg hs (not_le.1 hh); linarith
  have hm : 0 < s * q := mul_pos hs hq
  have h1 : (ip c z) ^ 2 ≤ (s * q) * (a * W) := (ip_sq_le c z).trans (by
    calc nsq c * nsq z ≤ (s * a) * (W * q) := mul_le_mul h hW m0 (by positivity)
      _ = _ := by ring)
  have h2 : 4 * ip c z ≤ 2 * (s * q) + 2 * (a * W) := by
    have aw : 0 ≤ a * W := by
      by_contra hh; have := mul_neg_of_pos_of_neg hm (not_le.1 hh); nlinarith [sq_nonneg (ip c z)]
    have : (2 * ip c z) ^ 2 ≤ (s * q + a * W) ^ 2 := by nlinarith [sq_nonneg (s * q - a * W)]
    have := abs_le_of_sq_le_sq' this (by positivity)
    linarith [this.2]
  nlinarith [sq_nonneg (s - q)]

/-- `N / a` is convex on segments -/
theorem quot_seg {c d : PQ} {a b q r u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : nsq c ≤ q * a) (k : nsq d ≤ r * b) : nsq ((1 - u) * c.1 + u * d.1, (1 - u) * c.2 + u * d.2) ≤ ((1 - u) * q + u * r) * ((1 - u) * a + u * b) := by
  have e : nsq ((1 - u) * c.1 + u * d.1, (1 - u) * c.2 + u * d.2) = (1 - u) ^ 2 * nsq c + u ^ 2 * nsq d + (1 - u) * u * (2 * ip c d) := by unfold nsq ip; ring
  have hv := sub_nonneg.2 u1
  have p : (ip c d) ^ 2 ≤ (q * b) * (r * a) := (ip_sq_le c d).trans (by
    calc nsq c * nsq d ≤ (q * a) * (r * b) := mul_le_mul h k (nsq_nonneg' d) (by positivity)
      _ = _ := by ring)
  have p' : 2 * ip c d ≤ q * b + r * a := by
    have : (2 * ip c d) ^ 2 ≤ (q * b + r * a) ^ 2 := by nlinarith [sq_nonneg (q * b - r * a)]
    exact (abs_le_of_sq_le_sq' this (by positivity)).2
  rw [e]
  have x1 := mul_le_mul_of_nonneg_left h (sq_nonneg (1 - u)); have x2 := mul_le_mul_of_nonneg_left k (sq_nonneg u)
  have x3 := mul_le_mul_of_nonneg_left p' (mul_nonneg hv u0)
  nlinarith

theorem w_pos (t : ℝ) : 0 < 1 + 3 * t ^ 2 := by positivity
/-- `w⁻¹` lies above its chords -/
theorem inv_chord {t0 t1 u : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ 1 / 3) (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    (1 - u) * (1 + 3 * t0 ^ 2)⁻¹ + u * (1 + 3 * t1 ^ 2)⁻¹ ≤ (1 + 3 * (t0 + u * (t1 - t0)) ^ 2)⁻¹ := by
  set t := t0 + u * (t1 - t0) with ht
  have a := w_pos t0; have b := w_pos t1; have c := w_pos t
  have hd := sub_nonneg.2 h01; have hv := sub_nonneg.2 u1
  have t2 : t ≤ t1 := by rw [ht]; nlinarith
  have t3 : t0 ≤ t := by rw [ht]; nlinarith
  have k : 0 ≤ 1 - 3 * (t0 * t1 + t * t0 + t * t1) := by nlinarith [mul_nonneg h0 (h0.trans h01)]
  rw [← sub_nonneg]
  have e : (1 + 3 * t ^ 2)⁻¹ - ((1 - u) * (1 + 3 * t0 ^ 2)⁻¹ + u * (1 + 3 * t1 ^ 2)⁻¹) =
      3 * (1 - u) * u * (t1 - t0) ^ 2 * (1 - 3 * (t0 * t1 + t * t0 + t * t1)) / ((1 + 3 * t ^ 2) * (1 + 3 * t0 ^ 2) * (1 + 3 * t1 ^ 2)) := by
    field_simp; rw [ht]; ring
  rw [e]; positivity
/-- and below its tangents -/
theorem inv_tan {t m : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 3) (m0 : 0 ≤ m) (m1 : m ≤ 1 / 3) :
    (1 + 3 * t ^ 2)⁻¹ ≤ (1 + 3 * m ^ 2)⁻¹ - 6 * m * (t - m) / (1 + 3 * m ^ 2) ^ 2 := by
  have a := w_pos t; have b := w_pos m
  rw [← sub_nonneg]
  have e : (1 + 3 * m ^ 2)⁻¹ - 6 * m * (t - m) / (1 + 3 * m ^ 2) ^ 2 - (1 + 3 * t ^ 2)⁻¹ = 3 * (t - m) ^ 2 * (1 - 3 * m ^ 2 - 6 * m * t) / ((1 + 3 * m ^ 2) ^ 2 * (1 + 3 * t ^ 2)) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ 1 - 3 * m ^ 2 - 6 * m * t := by nlinarith [mul_nonneg h0 m0]
  positivity
/-- `√w` lies below its chords (upper values `r0`, `r1` at the ends) -/
theorem sqrt_chord {t0 t1 r0 r1 u : ℝ} (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (h0 : 1 + 3 * t0 ^ 2 ≤ r0 ^ 2) (h1 : 1 + 3 * t1 ^ 2 ≤ r1 ^ 2) (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    √(1 + 3 * (t0 + u * (t1 - t0)) ^ 2) ≤ r0 + u * (r1 - r0) := by
  have hv := sub_nonneg.2 u1
  refine Real.sqrt_le_iff.2 ⟨by nlinarith, ?_⟩
  have h : 1 + 3 * (t0 * t1) ≤ r0 * r1 := by
    have : (1 + 3 * (t0 * t1)) ^ 2 ≤ (r0 * r1) ^ 2 := by
      rw [mul_pow]; refine le_trans ?_ (mul_le_mul h0 h1 (w_pos _).le (sq_nonneg _)); nlinarith [sq_nonneg (t0 - t1)]
    exact (abs_le_of_sq_le_sq' this (by positivity)).2
  have x1 := mul_le_mul_of_nonneg_left h0 (sq_nonneg (1 - u)); have x2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg u); have x3 := mul_le_mul_of_nonneg_left h (mul_nonneg hv u0)
  nlinarith
end SigmaFifteen.FarR.OneB
