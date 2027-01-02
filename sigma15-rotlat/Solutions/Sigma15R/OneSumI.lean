import Solutions.Sigma15R.OneSumM
import Solutions.Sigma15R.OneIf
/-! # One far partner: the table of cosines, and interpolation of the polynomial between nodes -/
set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
namespace SigmaFifteen.FarR.OneB.Sm
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen Finset

/-! ### The table -/
def tabCh (j : ℕ) : Bool := srok ((Pi60 * j) ^ 2) (wc ((2 ^ 76) ^ 2)) 14 (2 ^ 26) (cosV j)
def CosOK : Prop := ∀ j < 65537, tabCh j = true

theorem cosV_near (h : CosOK) {j : ℕ} (hj : j ≤ 65536) : |(cosV j : ℝ) / 2 ^ 26 - Real.cos (Real.pi * j / 65536)| ≤ 5 / 4 / 2 ^ 26 := by
  have h1 := sr_near (wc_pos (by positivity)) (by norm_num) ⟨7, rfl⟩ (h j (by omega))
  rw [← cosT_sr] at h1
  set y : ℝ := ((Pi60 * j : ℕ) : ℝ) / ((2 ^ 76 : ℕ) : ℝ) with hy
  have hj' : (j : ℝ) ≤ 65536 := by exact_mod_cast hj
  have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have ey : y = Pi60 / 2 ^ 60 * j / 65536 := by rw [hy]; push_cast; ring
  have hp : |Real.pi - Pi60 / 2 ^ 60| ≤ 1 / 2 ^ 59 := P60_near
  have h2 : |y - Real.pi * j / 65536| ≤ 1 / 2 ^ 59 := by
    rw [ey, show (Pi60 : ℝ) / 2 ^ 60 * j / 65536 - Real.pi * j / 65536 = -((Real.pi - Pi60 / 2 ^ 60) * (j / 65536)) by ring, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ j / 65536)]
    have : (j : ℝ) / 65536 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hj'
    nlinarith [abs_nonneg (Real.pi - Pi60 / 2 ^ 60)]
  have y4 : |y| ≤ 4 := by
    have y0 : 0 ≤ y := by rw [ey]; positivity
    rw [abs_of_nonneg y0, ey]
    have : (Pi60 : ℝ) / 2 ^ 60 ≤ 4 := by unfold Pi60; norm_num
    have q : (0:ℝ) ≤ Pi60 / 2 ^ 60 := by positivity
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have h3 := (cos_taylor 15 y).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) y4 _) (by positivity))
  have h3 := h3.trans rem30
  have h4 := (Real.abs_cos_sub_cos_le y (Real.pi * j / 65536)).trans h2
  have h1 := abs_le.1 h1; have h3 := abs_le.1 h3; have h4 := abs_le.1 h4
  rw [show 14 + 1 = 15 from rfl] at h1
  push_cast at h1
  rw [abs_le]; constructor <;> norm_num at h1 h3 h4 ⊢ <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]

/-- the entry as an integer -/
def tz (j : ℕ) : ℤ := (ct j).toInt
theorem ct_eq (j : ℕ) : ct j = Int64.ofInt (tz j) := (Int64.ofInt_toInt _).symm

theorem cosT_get {i : ℕ} (hi : i < 131072) : cosT[i]! = Int64.ofInt (cosV (if i ≤ 65536 then i else 131072 - i)) := by
  unfold cosT; dsimp only
  rw [getElem!_pos _ i (by simpa using hi), Array.getElem_ofFn]; dsimp only
  split_ifs with h
  · rw [getElem!_pos _ i (by simp; omega), Array.getElem_ofFn]
  · rw [getElem!_pos _ (131072 - i) (by simp; omega), Array.getElem_ofFn]

theorem cosV_abs (h : CosOK) {j : ℕ} (hj : j ≤ 65536) : |cosV j| ≤ 67108865 := by
  have h1 := abs_le.1 (cosV_near h hj); have h2 := abs_le.1 (Real.abs_cos_le_one (Real.pi * j / 65536))
  have a : (cosV j : ℝ) < ((67108866 : ℤ) : ℝ) := by push_cast; norm_num at h1 ⊢; linarith [h1.2, h2.2]
  have b : ((-67108866 : ℤ) : ℝ) < cosV j := by push_cast; norm_num at h1 ⊢; linarith [h1.1, h2.1]
  have a := Int.cast_lt.1 a; have b := Int.cast_lt.1 b
  rw [abs_le]; constructor <;> omega

theorem tz_spec (h : CosOK) (j : ℕ) : |tz j| ≤ 67108865 ∧ |(tz j : ℝ) / 2 ^ 26 - Real.cos (Real.pi * j / 65536)| ≤ 5 / 4 / 2 ^ 26 := by
  have hr : j % 131072 < 131072 := Nat.mod_lt _ (by norm_num)
  have hf : (if j % 131072 ≤ 65536 then j % 131072 else 131072 - j % 131072) ≤ 65536 := by split_ifs <;> omega
  have e : tz j = cosV (if j % 131072 ≤ 65536 then j % 131072 else 131072 - j % 131072) := by
    have b := abs_le.1 (cosV_abs h hf)
    unfold tz ct; rw [cosT_get hr]; exact I64.ofInt_ok (N := 67108865) (by omega) (by norm_num)
  refine ⟨by rw [e]; exact cosV_abs h hf, ?_⟩
  have ej : (j : ℝ) = 131072 * (j / 131072 : ℕ) + (j % 131072 : ℕ) := by exact_mod_cast (Nat.div_add_mod j 131072).symm
  have c : Real.cos (Real.pi * j / 65536) = Real.cos (Real.pi * (j % 131072 : ℕ) / 65536) := by
    rw [show Real.pi * j / 65536 = Real.pi * (j % 131072 : ℕ) / 65536 + (j / 131072 : ℕ) * (2 * Real.pi) by rw [ej]; push_cast; ring_nf, Real.cos_add_nat_mul_two_pi]
  rw [e, c]
  split_ifs at hf ⊢ with h1
  · exact cosV_near h hf
  · have := cosV_near h hf
    rwa [Nat.cast_sub hr.le, show Real.pi * ((131072 : ℕ) - (j % 131072 : ℕ) : ℝ) / 65536 = 2 * Real.pi - Real.pi * (j % 131072 : ℕ) / 65536 by push_cast; ring, Real.cos_two_pi_sub] at this

/-- a product of two entries -/
theorem tz_mul (h : CosOK) (i j : ℕ) : |(tz i : ℝ) * tz j / 2 ^ 52 - Real.cos (Real.pi * i / 65536) * Real.cos (Real.pi * j / 65536)| ≤ 3 / 2 ^ 26 := by
  have a := (tz_spec h i).2; have b := (tz_spec h j).2
  have c := Real.abs_cos_le_one (Real.pi * i / 65536); have d := Real.abs_cos_le_one (Real.pi * j / 65536)
  rw [show (tz i : ℝ) * tz j / 2 ^ 52 = (tz i : ℝ) / 2 ^ 26 * (tz j / 2 ^ 26) by ring]
  generalize (tz i : ℝ) / 2 ^ 26 = u at *; generalize (tz j : ℝ) / 2 ^ 26 = v at *
  generalize Real.cos (Real.pi * i / 65536) = p at *; generalize Real.cos (Real.pi * j / 65536) = q at *
  rw [show u * v - p * q = (u - p) * (v - q) + (u - p) * q + p * (v - q) by ring]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have e1 := mul_le_mul a b (abs_nonneg _) (by positivity); have e2 := mul_le_mul a d (abs_nonneg _) (by positivity); have e3 := mul_le_mul c b (abs_nonneg _) (by norm_num)
  refine (add_le_add (add_le_add e1 e2) e3).trans (by norm_num)

/-! ### Interpolation -/
theorem bil_C' (m n x0 y0 H h : ℝ) {s t : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    |bil s t (Real.cos (Real.pi * (m * x0)) * Real.cos (Real.pi * (n * y0))) (Real.cos (Real.pi * (m * (x0 + H))) * Real.cos (Real.pi * (n * y0)))
      (Real.cos (Real.pi * (m * x0)) * Real.cos (Real.pi * (n * (y0 + h)))) (Real.cos (Real.pi * (m * (x0 + H))) * Real.cos (Real.pi * (n * (y0 + h))))
      - Real.cos (Real.pi * (m * (x0 + H * s))) * Real.cos (Real.pi * (n * (y0 + h * t)))| ≤ Real.pi ^ 2 * (m ^ 2 * H ^ 2 + n ^ 2 * h ^ 2) / 8 := by
  have f := interp_abs (Real.pi * (m * x0)) (Real.pi * m * H) s s0 s1
  have g := interp_abs (Real.pi * (n * y0)) (Real.pi * n * h) t t0 t1
  unfold bil
  rw [show Real.pi * (m * (x0 + H)) = Real.pi * (m * x0) + Real.pi * m * H by ring, show Real.pi * (n * (y0 + h)) = Real.pi * (n * y0) + Real.pi * n * h by ring,
    show Real.pi * (m * (x0 + H * s)) = Real.pi * (m * x0) + Real.pi * m * H * s by ring, show Real.pi * (n * (y0 + h * t)) = Real.pi * (n * y0) + Real.pi * n * h * t by ring]
  have c1 := Real.abs_cos_le_one (Real.pi * (m * x0) + Real.pi * m * H * s)
  have c2 := Real.abs_cos_le_one (Real.pi * (n * y0))
  have c3 := Real.abs_cos_le_one (Real.pi * (n * y0) + Real.pi * n * h)
  generalize Real.cos (Real.pi * (m * x0)) = f0 at *
  generalize Real.cos (Real.pi * (m * x0) + Real.pi * m * H) = f1 at *
  generalize Real.cos (Real.pi * (m * x0) + Real.pi * m * H * s) = f2 at *
  generalize Real.cos (Real.pi * (n * y0)) = g0 at *
  generalize Real.cos (Real.pi * (n * y0) + Real.pi * n * h) = g1 at *
  generalize Real.cos (Real.pi * (n * y0) + Real.pi * n * h * t) = g2 at *
  have c4 : |(1 - t) * g0 + t * g1| ≤ 1 := by
    have a1 := abs_le.1 c2; have a2 := abs_le.1 c3
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg t0 (by linarith [a2.1] : 0 ≤ 1 + g1), mul_nonneg t0 (by linarith [a2.2] : 0 ≤ 1 - g1), mul_nonneg (sub_nonneg.2 t1) (by linarith [a1.1] : 0 ≤ 1 + g0), mul_nonneg (sub_nonneg.2 t1) (by linarith [a1.2] : 0 ≤ 1 - g0)]
  rw [show (1 - t) * ((1 - s) * (f0 * g0) + s * (f1 * g0)) + t * ((1 - s) * (f0 * g1) + s * (f1 * g1)) - f2 * g2 =
    ((1 - s) * f0 + s * f1 - f2) * ((1 - t) * g0 + t * g1) + f2 * ((1 - t) * g0 + t * g1 - g2) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a1 := mul_le_mul f c4 (abs_nonneg _) (by positivity)
  have a2 := mul_le_mul c1 g (abs_nonneg _) (by norm_num)
  refine (add_le_add a1 a2).trans (le_of_eq ?_)
  ring

/-- interpolation of a function between the four nodes of a cell of size `2h × h` at `(x0, y0)` -/
def ip (f : PQ → ℝ) (x0 y0 h s t : ℝ) : ℝ := bil s t (f (x0, y0)) (f (x0 + 2 * h, y0)) (f (x0, y0 + h)) (f (x0 + 2 * h, y0 + h))

theorem ip_A (o : Orb) (x0 y0 h : ℝ) {s t : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    |ip (A o.m o.k) x0 y0 h s t - A o.m o.k (x0 + 2 * h * s, y0 + h * t)| ≤ Real.pi ^ 2 * (7 / 16) * h ^ 2 * o.N := by
  have k := fun m n : ℤ => bil_C' m n x0 y0 (2 * h) h s0 s1 t0 t1
  have a := abs_le.1 (k o.m (o.m + 2 * o.k)); have b := abs_le.1 (k (o.m + o.k) (o.k - o.m)); have c := abs_le.1 (k o.k (2 * o.m + o.k))
  have e : Real.pi ^ 2 * (7 / 16) * h ^ 2 * o.N = Real.pi ^ 2 * (((o.m : ℤ) : ℝ) ^ 2 * (2 * h) ^ 2 + ((o.m + 2 * o.k : ℤ) : ℝ) ^ 2 * h ^ 2) / 8 + Real.pi ^ 2 * (((o.m + o.k : ℤ) : ℝ) ^ 2 * (2 * h) ^ 2 + ((o.k - o.m : ℤ) : ℝ) ^ 2 * h ^ 2) / 8
      + Real.pi ^ 2 * (((o.k : ℤ) : ℝ) ^ 2 * (2 * h) ^ 2 + ((2 * o.m + o.k : ℤ) : ℝ) ^ 2 * h ^ 2) / 8 := by unfold Orb.N; push_cast; ring
  rw [e]
  unfold ip bil A C at *; dsimp only at *
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

theorem lsum_cons {α : Type} (f : α → ℕ) (a : α) (l : List α) : lsum f (a :: l) = f a + lsum f l := rfl

theorem abs_sum_le (l : List Orb) (f g : Orb → ℝ) (e : Orb → ℕ) (K : ℝ) (h : ∀ o ∈ l, |f o - g o| ≤ K * e o) : |(l.map f).sum - (l.map g).sum| ≤ K * lsum e l := by
  induction l with
  | nil => simp [lsum]
  | cons o l ih =>
    have a := h o List.mem_cons_self; have b := ih fun o ho => h o (List.mem_cons_of_mem _ ho)
    rw [lsum_cons]; simp only [List.map_cons, List.sum_cons]; push_cast
    rw [show f o + (l.map f).sum - (g o + (l.map g).sum) = (f o - g o) + ((l.map f).sum - (l.map g).sum) by ring]
    exact (abs_add_le _ _).trans (by linarith)

theorem ip_Polr (P : Pol) (x0 y0 h : ℝ) {s t : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    |ip (Polr P) x0 y0 h s t - Polr P (x0 + 2 * h * s, y0 + h * t)| ≤ Real.pi ^ 2 * (7 / 16) * h ^ 2 * lsum (fun o => o.c.natAbs * o.N) P.os / 2 ^ 20 := by
  have e : ∀ l : List Orb, ip (fun x => (l.map fun o => (o.c : ℝ) * A o.m o.k x).sum) x0 y0 h s t = (l.map fun o => (o.c : ℝ) * ip (A o.m o.k) x0 y0 h s t).sum := fun l => by
    induction l with
    | nil => simp [ip, bil]
    | cons o l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; unfold ip bil; ring
  have k := abs_sum_le P.os (fun o => (o.c : ℝ) * ip (A o.m o.k) x0 y0 h s t) (fun o => (o.c : ℝ) * A o.m o.k (x0 + 2 * h * s, y0 + h * t)) (fun o => o.c.natAbs * o.N) (Real.pi ^ 2 * (7 / 16) * h ^ 2) fun o _ => by
    rw [← mul_sub, abs_mul]; push_cast; rw [Nat.cast_natAbs, Int.cast_abs]
    have := mul_le_mul_of_nonneg_left (ip_A o x0 y0 h s0 s1 t0 t1) (abs_nonneg (o.c : ℝ)); linarith
  rw [← e] at k
  have e2 : ip (Polr P) x0 y0 h s t = (P.c0 + ip (fun x => (P.os.map fun o => (o.c : ℝ) * A o.m o.k x).sum) x0 y0 h s t) / 2 ^ 20 := by unfold ip bil Polr; ring
  rw [e2]; unfold Polr
  rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 20)]
  exact div_le_div_of_nonneg_right k (by positivity)
end SigmaFifteen.FarR.OneB.Sm
