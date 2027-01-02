import Solutions.Sigma14R.RG
import Solutions.Sigma14.PartH12
/-! From `K ≤ P` on the fundamental triangle, away from `0`, to the bound of the circle mean `Kbar`, for a trigonometric polynomial `P` with the symmetries of the lattice. -/
set_option autoImplicit false
namespace SigmaFourteen.Rotlat
open MeasureTheory Set Finset PartH

/-- a product wave -/
noncomputable def C (m n : ℤ) (x : PQ) : ℝ := Real.cos (Real.pi * (m * x.1)) * Real.cos (Real.pi * (n * x.2))
/-- the sum of the three product waves of an orbit -/
noncomputable def A (m k : ℤ) (x : PQ) : ℝ := C m (m + 2 * k) x + C (m + k) (k - m) x + C k (2 * m + k) x

noncomputable def wv (a b : ℝ) (x : PQ) : ℝ := Real.cos (Real.pi * (a * x.1 + b * x.2))

theorem C_wv (m n : ℤ) (x : PQ) : C m n x = (wv m n x + wv m (-n) x) / 2 := by
  unfold C wv
  have h1 := Real.cos_add (Real.pi * (m * x.1)) (Real.pi * (n * x.2))
  have h2 := Real.cos_sub (Real.pi * (m * x.1)) (Real.pi * (n * x.2))
  rw [show Real.pi * ((m:ℝ) * x.1 + n * x.2) = Real.pi * (m * x.1) + Real.pi * (n * x.2) by ring, show Real.pi * ((m:ℝ) * x.1 + -n * x.2) = Real.pi * (m * x.1) - Real.pi * (n * x.2) by ring, h1, h2]; ring

theorem wv_neg (a b : ℝ) (x : PQ) : wv (-a) (-b) x = wv a b x := by
  unfold wv; rw [show Real.pi * (-a * x.1 + -b * x.2) = -(Real.pi * (a * x.1 + b * x.2)) by ring, Real.cos_neg]

theorem C_lat (m n l : ℤ) (h : m + n = 2 * l) (x : PQ) (i j : ℤ) : C m n (x + latPt i j) = C m n x := by
  have w : ∀ n l : ℤ, m + n = 2 * l → wv m n (x + latPt i j) = wv m n x := fun n l h => by
    unfold wv latPt
    have h' : (m:ℝ) + n = 2 * l := by exact_mod_cast h
    rw [show Real.pi * ((m:ℝ) * (x + ((2 * (i:ℝ) + j, (j:ℝ)) : PQ)).1 + n * (x + ((2 * (i:ℝ) + j, (j:ℝ)) : PQ)).2) = Real.pi * (m * x.1 + n * x.2) + ((m * i + l * j : ℤ) : ℝ) * (2 * Real.pi) by
      simp only [Prod.fst_add, Prod.snd_add]; push_cast; linear_combination Real.pi * j * h', Real.cos_add_int_mul_two_pi]
  rw [C_wv, C_wv, w n l h]
  have := w (-n) (l - n) (by linarith)
  push_cast at this; rw [this]

theorem sym_A (m k : ℤ) : Sym (A m k) where
  lat x i j := by unfold A; rw [C_lat m (m + 2 * k) (m + k) (by ring), C_lat (m + k) (k - m) k (by ring), C_lat k (2 * m + k) (m + k) (by ring)]
  rot x := by
    unfold A; simp only [C_wv]
    have e1 : wv m (m + 2 * k : ℤ) ((x.1 + 3 * x.2) / 2, (x.2 - x.1) / 2) = wv k (-(2 * m + k : ℤ)) x := by
      rw [← wv_neg]; unfold wv; congr 1; push_cast; ring
    have e2 : wv m (-(m + 2 * k : ℤ)) ((x.1 + 3 * x.2) / 2, (x.2 - x.1) / 2) = wv (m + k : ℤ) (-(k - m : ℤ)) x := by unfold wv; congr 1; push_cast; ring
    have e3 : wv (m + k : ℤ) (k - m : ℤ) ((x.1 + 3 * x.2) / 2, (x.2 - x.1) / 2) = wv m (m + 2 * k : ℤ) x := by unfold wv; congr 1; push_cast; ring
    have e4 : wv (m + k : ℤ) (-(k - m : ℤ)) ((x.1 + 3 * x.2) / 2, (x.2 - x.1) / 2) = wv k (2 * m + k : ℤ) x := by unfold wv; congr 1; push_cast; ring
    have e5 : wv k (2 * m + k : ℤ) ((x.1 + 3 * x.2) / 2, (x.2 - x.1) / 2) = wv m (-(m + 2 * k : ℤ)) x := by rw [← wv_neg]; unfold wv; congr 1; push_cast; ring
    have e6 : wv k (-(2 * m + k : ℤ)) ((x.1 + 3 * x.2) / 2, (x.2 - x.1) / 2) = wv (m + k : ℤ) (k - m : ℤ) x := by unfold wv; congr 1; push_cast; ring
    rw [e1, e2, e3, e4, e5, e6]; ring
  ref x := by
    have c : ∀ m n : ℤ, C m n (x.1, -x.2) = C m n x := fun m n => by
      unfold C; simp only; rw [show Real.pi * ((n:ℝ) * -x.2) = -(Real.pi * (n * x.2)) by ring, Real.cos_neg]
    unfold A; rw [c, c, c]

/-! ### The fundamental triangle -/

def isLat (x : PQ) : Prop := ∃ i j : ℤ, x = latPt i j

open Classical in
theorem sym_isLat : Sym (fun x => if isLat x then (1:ℝ) else 0) where
  lat x i j := by
    have : isLat (x + latPt i j) ↔ isLat x := ⟨fun ⟨a, b, h⟩ => ⟨a - i, b - j, by rw [← add_right_cancel_iff (a := latPt i j), h]; ext <;> simp [latPt] <;> ring⟩,
      fun ⟨a, b, h⟩ => ⟨a + i, b + j, by rw [h]; ext <;> simp [latPt] <;> ring⟩⟩
    simp only [this]
  rot x := by
    have : isLat ((x.1 + 3 * x.2) / 2, (x.2 - x.1) / 2) ↔ isLat x := by
      constructor
      · rintro ⟨a, b, h⟩
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        simp only [latPt] at h1 h2
        exact ⟨-b, a + b, by ext <;> simp only [latPt] <;> push_cast <;> linarith⟩
      · rintro ⟨a, b, h⟩
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        simp only [latPt] at h1 h2
        exact ⟨a + b, -a, by ext <;> simp only [latPt, h1, h2] <;> push_cast <;> ring⟩
    simp only [this]
  ref x := by
    have : isLat (x.1, -x.2) ↔ isLat x := by
      constructor
      · rintro ⟨a, b, h⟩
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        simp only [latPt] at h1 h2
        exact ⟨a + b, -b, by ext <;> simp only [latPt] <;> push_cast <;> linarith⟩
      · rintro ⟨a, b, h⟩
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        simp only [latPt] at h1 h2
        exact ⟨a + b, -b, by ext <;> simp only [latPt, h1, h2] <;> push_cast <;> ring⟩
    simp only [this]

/-- `y` and `x` agree under all functions with the symmetries -/
def Eqv (y x : PQ) : Prop := ∀ f : PQ → ℝ, Sym f → f y = f x
theorem Eqv.trans {x y z : PQ} (h : Eqv x y) (h' : Eqv y z) : Eqv x z := fun f hf => (h f hf).trans (h' f hf)
theorem eqv_rot (x : PQ) : Eqv ((x.1 + 3 * x.2) / 2, (x.2 - x.1) / 2) x := fun _ hf => hf.rot x
theorem eqv_ref (x : PQ) : Eqv (x.1, -x.2) x := fun _ hf => hf.ref x
theorem eqv_lat (x : PQ) (i j : ℤ) : Eqv (x + latPt i j) x := fun _ hf => hf.lat x i j
theorem eqv_neg (x : PQ) : Eqv (-x) x := by
  have a := eqv_rot ((((x.1 + 3 * x.2) / 2 + 3 * ((x.2 - x.1) / 2)) / 2, ((x.2 - x.1) / 2 - (x.1 + 3 * x.2) / 2) / 2) : PQ)
  have b := eqv_rot (((x.1 + 3 * x.2) / 2, (x.2 - x.1) / 2) : PQ)
  have h := (a.trans b).trans (eqv_rot x)
  convert h using 1
  ext <;> simp <;> ring

/-- every point has an equivalent one in the triangle -/
theorem fold (x : PQ) : ∃ y : PQ, 0 ≤ y.2 ∧ 3 * y.2 ≤ y.1 ∧ y.1 ≤ 1 ∧ Eqv y x := by
  -- the rectangle `|x₁| ≤ 1`, `|x₂| ≤ 1/2`
  obtain ⟨y, hy1, hy2, hy⟩ : ∃ y : PQ, |y.1| ≤ 1 ∧ |y.2| ≤ 1 / 2 ∧ Eqv y x := by
    set j := round x.2
    set i := round ((x.1 - j) / 2)
    refine ⟨x + latPt (-i) (-j), ?_, ?_, eqv_lat x _ _⟩
    · have := abs_sub_round ((x.1 - j) / 2)
      rw [abs_le] at this ⊢
      simp only [latPt, Prod.fst_add]; push_cast; constructor <;> linarith [this.1, this.2]
    · have := abs_sub_round x.2
      simp only [latPt, Prod.snd_add]; push_cast; rwa [← sub_eq_add_neg]
  obtain ⟨z, hz1, hz2, hz3, hz4, hz⟩ : ∃ z : PQ, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 / 2 ∧ Eqv z x := by
    rw [abs_le] at hy1 hy2
    rcases le_total 0 y.1 with a | a <;> rcases le_total 0 y.2 with b | b
    · exact ⟨y, a, hy1.2, b, hy2.2, hy⟩
    · exact ⟨(y.1, -y.2), a, hy1.2, by simpa using b, by simp only; linarith [hy2.1], (eqv_ref y).trans hy⟩
    · refine ⟨-(y.1, -y.2), by simpa using a, by simp only [Prod.fst_neg]; linarith [hy1.1], by simpa using b, by simpa using hy2.2, ((eqv_neg _).trans (eqv_ref y)).trans hy⟩
    · refine ⟨-y, by simpa using a, by simp only [Prod.fst_neg]; linarith [hy1.1], by simpa using b, by simp only [Prod.snd_neg]; linarith [hy2.1], (eqv_neg y).trans hy⟩
  obtain ⟨w, hw1, hw2, hw3, hw4, hw⟩ : ∃ w : PQ, 0 ≤ w.1 ∧ w.1 ≤ 1 ∧ 0 ≤ w.2 ∧ w.1 + 3 * w.2 ≤ 2 ∧ Eqv w x := by
    rcases le_total (z.1 + 3 * z.2) 2 with a | a
    · exact ⟨z, hz1, hz2, hz3, a, hz⟩
    · refine ⟨-z + latPt 0 1, ?_, ?_, ?_, ?_, ((eqv_lat _ _ _).trans (eqv_neg z)).trans hz⟩ <;> simp [latPt] <;> linarith
  rcases le_total (3 * w.2) w.1 with a | a
  · exact ⟨w, hw3, a, hw2, hw⟩
  · rcases le_total w.2 w.1 with b | b
    · refine ⟨((w.1 + 3 * w.2) / 2, -((w.2 - w.1) / 2)), ?_, ?_, ?_, ((eqv_ref ((w.1 + 3 * w.2) / 2, (w.2 - w.1) / 2)).trans (eqv_rot w)).trans hw⟩ <;> simp only <;> linarith
    · refine ⟨((w.1 + 3 * w.2) / 2, (w.2 - w.1) / 2), ?_, ?_, ?_, (eqv_rot w).trans hw⟩ <;> simp only <;> linarith

/-! ### Circle means -/

theorem mean_wave (a b : ℝ) : (2 * Real.pi)⁻¹ * ∫ α in (0:ℝ)..(2 * Real.pi), Real.cos (a * Real.cos α + b * Real.sin α) = J √(a ^ 2 + b ^ 2) := by
  set w : ℂ := ⟨a, b⟩
  have hn : ‖w‖ = √(a ^ 2 + b ^ 2) := by rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp only [w]; ring
  have h1 : a = ‖w‖ * Real.cos w.arg := (Complex.norm_mul_cos_arg w).symm
  have h2 : b = ‖w‖ * Real.sin w.arg := (Complex.norm_mul_sin_arg w).symm
  rw [← hn]; unfold J; congr 1
  have p : Function.Periodic (fun α => Real.cos (‖w‖ * Real.cos α)) (2 * Real.pi) := fun α => by simp only [Real.cos_add_two_pi]
  have e : ∀ α, Real.cos (a * Real.cos α + b * Real.sin α) = (fun α => Real.cos (‖w‖ * Real.cos α)) (α - w.arg) := fun α => by
    simp only; congr 1; rw [Real.cos_sub]; conv_lhs => rw [h1, h2]
    ring
  simp only [e]
  rw [intervalIntegral.integral_comp_sub_right (fun α => Real.cos (‖w‖ * Real.cos α)) w.arg]
  have := p.intervalIntegral_add_eq (0 - w.arg) 0
  rw [show 0 - w.arg + 2 * Real.pi = 2 * Real.pi - w.arg by ring, zero_add] at this
  exact this

theorem continuous_circ (r : ℝ) : Continuous (circ r) := by unfold circ; fun_prop

theorem mean_C (m n : ℤ) (r : ℝ) (hr : 0 ≤ r) : (2 * Real.pi)⁻¹ * ∫ α in (0:ℝ)..(2 * Real.pi), C m n (circ r α) = J (Real.pi * √((m:ℝ) ^ 2 + (n:ℝ) ^ 2 / 3) * r) := by
  have h3 : √3 ≠ 0 := by positivity
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have pi := Real.pi_pos
  have e : ∀ n : ℝ, √((Real.pi * m * r) ^ 2 + (Real.pi * n * r / √3) ^ 2) = Real.pi * √((m:ℝ) ^ 2 + n ^ 2 / 3) * r := fun n => by
    rw [show (Real.pi * m * r) ^ 2 + (Real.pi * n * r / √3) ^ 2 = (Real.pi * r) ^ 2 * ((m:ℝ) ^ 2 + n ^ 2 / 3) by rw [div_pow, s3]; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  have w : ∀ n : ℝ, ∀ α, wv m n (circ r α) = Real.cos (Real.pi * m * r * Real.cos α + Real.pi * n * r / √3 * Real.sin α) := fun n α => by
    unfold wv circ; congr 1; ring
  simp only [C_wv]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add]
  · have a := mean_wave (Real.pi * m * r) (Real.pi * n * r / √3)
    have b := mean_wave (Real.pi * m * r) (Real.pi * (-n) * r / √3)
    rw [e] at a b
    simp only [← w] at a b
    rw [neg_sq] at b
    linear_combination (a + b) / 2
  · exact (by unfold wv circ; fun_prop : Continuous _).intervalIntegrable _ _
  · exact (by unfold wv circ; fun_prop : Continuous _).intervalIntegrable _ _

/-- the frequency of the orbit of `(m, k)` -/
noncomputable def om (m k : ℤ) : ℝ := 2 * Real.pi * √(((m ^ 2 + m * k + k ^ 2 : ℤ) : ℝ) / 3)

theorem mean_A (m k : ℤ) (r : ℝ) (hr : 0 ≤ r) : (2 * Real.pi)⁻¹ * ∫ α in (0:ℝ)..(2 * Real.pi), A m k (circ r α) = 3 * J (om m k * r) := by
  have c : ∀ m n, IntervalIntegrable (fun α => C m n (circ r α)) volume 0 (2 * Real.pi) := fun m n => (by unfold C circ; fun_prop : Continuous _).intervalIntegrable _ _
  have e : ∀ m' n' : ℤ, m' ^ 2 * 3 + n' ^ 2 = 4 * (m ^ 2 + m * k + k ^ 2) → Real.pi * √((m':ℝ) ^ 2 + (n':ℝ) ^ 2 / 3) = om m k := fun m' n' h => by
    have h : (m':ℝ) ^ 2 * 3 + (n':ℝ) ^ 2 = 4 * ((m ^ 2 + m * k + k ^ 2 : ℤ) : ℝ) := by exact_mod_cast h
    unfold om
    rw [show (m':ℝ) ^ 2 + (n':ℝ) ^ 2 / 3 = 2 ^ 2 * (((m ^ 2 + m * k + k ^ 2 : ℤ) : ℝ) / 3) by linarith, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  unfold A
  rw [intervalIntegral.integral_add ((c _ _).add (c _ _)) (c _ _), intervalIntegral.integral_add (c _ _) (c _ _), mul_add, mul_add, mean_C _ _ r hr, mean_C _ _ r hr, mean_C _ _ r hr,
    e m (m + 2 * k) (by ring), e (m + k) (k - m) (by ring), e k (2 * m + k) (by ring)]
  ring

theorem circ_inj {r : ℝ} (hr : 0 < r) : InjOn (circ r) (Ioc 0 (2 * Real.pi)) := by
  intro a ha b hb h
  have h3 : √3 ≠ 0 := by positivity
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [circ] at h1 h2
  have c : Real.cos a = Real.cos b := mul_left_cancel₀ hr.ne' h1
  have s : Real.sin a = Real.sin b := by field_simp at h2; exact h2
  have e := Real.Angle.cos_sin_inj c s
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at e
  obtain ⟨n, hn⟩ := e
  have pi := Real.pi_pos
  have n1 : (n:ℝ) < 1 := by by_contra hc; have : (1:ℝ) ≤ n := not_lt.1 hc; nlinarith [ha.1, ha.2, hb.1, hb.2]
  have n2 : (-1:ℝ) < n := by by_contra hc; have : (n:ℝ) ≤ -1 := not_lt.1 hc; nlinarith [ha.1, ha.2, hb.1, hb.2]
  have : n = 0 := by
    have a1 : n < 1 := by exact_mod_cast n1
    have a2 : -1 < n := by exact_mod_cast n2
    omega
  rw [this] at hn; simp at hn; linarith

theorem ae_not_lat {r : ℝ} (hr : 0 < r) : ∀ᵐ α ∂volume.restrict (Ioc 0 (2 * Real.pi)), ¬ isLat (circ r α) := by
  have c : (Ioc 0 (2 * Real.pi) ∩ {α | isLat (circ r α)}).Countable := by
    have h : (range fun p : ℤ × ℤ => latPt p.1 p.2).Countable := countable_range _
    refine MapsTo.countable_of_injOn (f := circ r) (t := range fun p : ℤ × ℤ => latPt p.1 p.2) (fun α hα => ?_) ((circ_inj hr).mono inter_subset_left) h
    obtain ⟨i, j, h⟩ := hα.2; exact ⟨(i, j), h.symm⟩
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine (c.ae_notMem volume).mono fun α h hα hl => h ⟨hα, hl⟩

/-- **The mean over a circle** of a function with the symmetries that is below a symmetric trigonometric polynomial off the lattice. -/
theorem Kbar_le_poly (p0 : ℝ) (N : ℕ) (m k : ℕ → ℤ) (c : ℕ → ℝ) (h : ∀ x : PQ, 0 ≤ x.2 → 3 * x.2 ≤ x.1 → x.1 ≤ 1 → 0 < x.1 → K x ≤ p0 + ∑ i ∈ range N, c i * A (m i) (k i) x)
    {r : ℝ} (hr : 0 < r) : Kbar r ≤ p0 + ∑ i ∈ range N, c i * (3 * J (om (m i) (k i) * r)) := by
  classical
  have pi := Real.pi_pos
  have key : ∀ x, ¬ isLat x → K x ≤ p0 + ∑ i ∈ range N, c i * A (m i) (k i) x := fun x hx => by
    obtain ⟨y, y1, y2, y3, hy⟩ := fold x
    have y0 : 0 < y.1 := by
      rcases (by linarith : 0 ≤ y.1).lt_or_eq with h | h
      · exact h
      · exfalso
        have e : y = latPt 0 0 := by ext <;> simp [latPt] <;> linarith
        have := hy _ sym_isLat
        rw [if_neg hx, if_pos ⟨0, 0, e⟩] at this; norm_num at this
    have := h y y1 y2 y3 y0
    rw [hy _ PartJ.symK] at this
    refine this.trans (le_of_eq ?_)
    congr 1; exact sum_congr rfl fun i _ => by rw [hy _ (sym_A _ _)]
  have cA : ∀ i, IntervalIntegrable (fun α => c i * A (m i) (k i) (circ r α)) volume 0 (2 * Real.pi) := fun i => (by unfold A C circ; fun_prop : Continuous _).intervalIntegrable _ _
  have cS : IntervalIntegrable (fun α => ∑ i ∈ range N, c i * A (m i) (k i) (circ r α)) volume 0 (2 * Real.pi) := (by unfold A C circ; fun_prop : Continuous _).intervalIntegrable _ _
  have e : (2 * Real.pi)⁻¹ * ∫ α in (0:ℝ)..(2 * Real.pi), (p0 + ∑ i ∈ range N, c i * A (m i) (k i) (circ r α)) = p0 + ∑ i ∈ range N, c i * (3 * J (om (m i) (k i) * r)) := by
    rw [intervalIntegral.integral_add (by simp) cS, intervalIntegral.integral_finsetSum (fun i _ => cA i), mul_add, mul_sum]
    congr 1
    · simp; field_simp
    · refine sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul, ← mean_A _ _ r hr.le]; ring
  rw [← e]; unfold Kbar
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_ae_restrict (by positivity) (PartA2.intervalIntegrable_K_circ r _ _) ((by simp : IntervalIntegrable (fun _ => p0) volume 0 (2 * Real.pi)).add cS) ?_
  rw [Filter.EventuallyLE, ← restrict_Ioc_eq_restrict_Icc]
  exact (ae_not_lat hr).mono fun α hα => key _ hα
end SigmaFourteen.Rotlat
