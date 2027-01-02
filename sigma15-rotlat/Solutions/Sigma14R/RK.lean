import Solutions.Sigma14R.RJ
/-! `K ≤ P` on one row of the grid, from the kernel checks. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace SigmaFourteen.Rotlat
open Finset PartB PartH

/-- the polynomial, in units `1 / (16 · 3072 · 2^16)` -/
noncomputable def Pl (p0 : ℕ) (l : List Orb) (x : PQ) : ℝ := p0 + (l.map fun o => (o.c : ℝ) * A o.m o.k x).sum

theorem C_even (m n : ℤ) (x : PQ) : C m (-n) x = C m n x := by
  unfold C; push_cast; rw [show Real.pi * (-(n:ℝ) * x.2) = -(Real.pi * (n * x.2)) by ring, Real.cos_neg]

theorem prod_near {x y a b δ : ℝ} (hx : |x - a| ≤ δ) (hy : |y - b| ≤ δ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hd : δ ≤ 1 / 10) : |x * y - a * b| ≤ 21 / 10 * δ := by
  have d0 := (abs_nonneg _).trans hx
  rw [show x * y - a * b = (x - a) * (y - b) + ((x - a) * b + a * (y - b)) by ring]
  refine (abs_add_le _ _).trans ?_
  have h := abs_add_le ((x - a) * b) (a * (y - b))
  rw [abs_mul, abs_mul] at h; rw [abs_mul]
  have h1 : |x - a| * |y - b| ≤ δ * δ := mul_le_mul hx hy (abs_nonneg _) d0
  have h2 : |x - a| * |b| ≤ δ * 1 := mul_le_mul hx hb (abs_nonneg _) d0
  have h3 : |a| * |y - b| ≤ 1 * δ := mul_le_mul ha hy (abs_nonneg _) (by norm_num)
  nlinarith

theorem cw {TB : ℕ} (hTB : CosTab TB) (m n a b : ℕ) : |(ci TB (n * b) : ℝ) * ci TB (2 * m * a) / 2 ^ 48 - C m n (a / 1024, b / 2048)| ≤ 21 / 10 / 2 ^ 23 := by
  have h1 := ci_near hTB (n * b); have h2 := ci_near hTB (2 * m * a)
  have h := prod_near h2 h1 (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (by norm_num)
  have e : C m n ((a:ℝ) / 1024, (b:ℝ) / 2048) = Real.cos (Real.pi * ((2 * m * a : ℕ) : ℝ) / 2048) * Real.cos (Real.pi * ((n * b : ℕ) : ℝ) / 2048) := by
    unfold C; simp only; push_cast; congr 2 <;> ring
  rw [e, show (ci TB (n * b) : ℝ) * ci TB (2 * m * a) / 2 ^ 48 = (ci TB (2 * m * a) : ℝ) / 2 ^ 24 * (ci TB (n * b) / 2 ^ 24) by ring]
  exact h.trans (by norm_num)

theorem ov_near {TB : ℕ} (hTB : CosTab TB) (a b : ℕ) {o : Orb} (hk : o.k ≤ o.m) : |(ov TB a b o : ℝ) / 2 ^ 48 - o.c * A o.m o.k (a / 1024, b / 2048)| ≤ (63 / 10 / 2 ^ 23 : ℝ) * ((Int.natAbs o.c : ℕ) : ℝ) := by
  have h1 := cw hTB o.m (o.m + 2 * o.k) a b
  have h2 := cw hTB (o.m + o.k) (o.m - o.k) a b
  have h3 := cw hTB o.k (2 * o.m + o.k) a b
  have e : ((Int.natAbs o.c : ℕ) : ℝ) = |(o.c : ℝ)| := by rw [Nat.cast_natAbs]; push_cast; rfl
  have c2 : C ((o.m + o.k : ℕ) : ℤ) ((o.m - o.k : ℕ) : ℤ) = C ((o.m : ℤ) + o.k) ((o.k : ℤ) - o.m) := by
    funext x; rw [Nat.cast_sub hk, ← C_even, neg_sub]; push_cast; rfl
  rw [c2] at h2
  push_cast at h1 h3
  unfold ov A; push_cast; rw [e]
  rw [show (o.c : ℝ) * ((ci TB ((o.m + 2 * o.k) * b) : ℝ) * ci TB (2 * o.m * a) + ci TB ((o.m - o.k) * b) * ci TB (2 * (o.m + o.k) * a) + ci TB ((2 * o.m + o.k) * b) * ci TB (2 * o.k * a)) / 2 ^ 48 -
      o.c * (C o.m (o.m + 2 * o.k) (a / 1024, b / 2048) + C (o.m + o.k) (o.k - o.m) (a / 1024, b / 2048) + C o.k (2 * o.m + o.k) (a / 1024, b / 2048)) =
    o.c * (((ci TB ((o.m + 2 * o.k) * b) : ℝ) * ci TB (2 * o.m * a) / 2 ^ 48 - C o.m (o.m + 2 * o.k) (a / 1024, b / 2048)) +
      ((ci TB ((o.m - o.k) * b) : ℝ) * ci TB (2 * (o.m + o.k) * a) / 2 ^ 48 - C (o.m + o.k) (o.k - o.m) (a / 1024, b / 2048)) +
      ((ci TB ((2 * o.m + o.k) * b) : ℝ) * ci TB (2 * o.k * a) / 2 ^ 48 - C o.k (2 * o.m + o.k) (a / 1024, b / 2048))) by ring, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  norm_num at h1 h2 h3 ⊢; linarith

theorem lv_near {TB : ℕ} (hTB : CosTab TB) (a b p0 : ℕ) : ∀ {l : List Orb}, (∀ o ∈ l, o.OK TB) → |(p0 : ℝ) + (lv TB a b l : ℝ) / 2 ^ 48 - Pl p0 l (a / 1024, b / 2048)| ≤ (63 / 10 / 2 ^ 23 : ℝ) * ((sumc l : ℕ) : ℝ)
  | [], _ => by simp [lv, Pl, sumc]
  | o :: l, h => by
    have ih := lv_near hTB a b p0 (l := l) fun o ho => h o (List.mem_cons_of_mem _ ho)
    have h0 := ov_near hTB a b (h o (List.mem_cons_self ..)).le
    have e1 : sumc (o :: l) = sumc l + Int.natAbs o.c := rfl
    have e2 : lv TB a b (o :: l) = ov TB a b o + lv TB a b l := by unfold lv; rw [List.map_cons, List.sum_cons]
    unfold Pl at *
    rw [e1, e2, List.map_cons, List.sum_cons]; push_cast at h0 ⊢
    rw [show (p0 : ℝ) + ((ov TB a b o : ℝ) + lv TB a b l) / 2 ^ 48 - (p0 + (o.c * A o.m o.k (a / 1024, b / 2048) + (l.map fun o => (o.c : ℝ) * A o.m o.k (a / 1024, b / 2048)).sum)) =
      ((p0 : ℝ) + (lv TB a b l : ℝ) / 2 ^ 48 - (p0 + (l.map fun o => (o.c : ℝ) * A o.m o.k (a / 1024, b / 2048)).sum)) + ((ov TB a b o : ℝ) / 2 ^ 48 - o.c * A o.m o.k (a / 1024, b / 2048)) by ring, mul_add]
    exact (abs_add_le _ _).trans (add_le_add ih h0)

/-- bilinear interpolation of `f` from the corners of the square of `x` -/
noncomputable def bf (a b : ℕ) (s t : ℝ) (f : PQ → ℝ) : ℝ := bil s t (f (a / 1024, b / 2048)) (f ((a + 1) / 1024, b / 2048)) (f (a / 1024, (b + 1) / 2048)) (f ((a + 1) / 1024, (b + 1) / 2048))

theorem A_interp (m k a b : ℕ) {s t : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    |bf a b s t (A m k) - A m k ((a + s) / 1024, (b + t) / 2048)| ≤ Real.pi ^ 2 * 14 / 2 ^ 25 * ((m * m + m * k + k * k : ℕ) : ℝ) := by
  have h1 := bil_C m (m + 2 * k) a b s0 s1 t0 t1
  have h2 := bil_C (m + k) (k - m) a b s0 s1 t0 t1
  have h3 := bil_C k (2 * m + k) a b s0 s1 t0 t1
  have e : bf a b s t (A m k) - A m k ((a + s) / 1024, (b + t) / 2048) = (bf a b s t (C m (m + 2 * k)) - C m (m + 2 * k) ((a + s) / 1024, (b + t) / 2048)) +
      (bf a b s t (C (m + k) (k - m)) - C (m + k) (k - m) ((a + s) / 1024, (b + t) / 2048)) + (bf a b s t (C k (2 * m + k)) - C k (2 * m + k) ((a + s) / 1024, (b + t) / 2048)) := by
    unfold bf A bil; ring
  rw [e]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ((add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_))
  push_cast; ring

theorem P_interp (p0 a b : ℕ) {s t : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) : ∀ l : List Orb,
    |bf a b s t (Pl p0 l) - Pl p0 l ((a + s) / 1024, (b + t) / 2048)| ≤ Real.pi ^ 2 * 14 / 2 ^ 25 * sumq l
  | [] => by
    have e : bf a b s t (Pl p0 []) - Pl p0 [] ((a + s) / 1024, (b + t) / 2048) = 0 := by unfold bf bil Pl; simp; ring
    rw [e]; simp [sumq]
  | o :: l => by
    have ih := P_interp p0 a b s0 s1 t0 t1 l
    have h0 := A_interp o.m o.k a b s0 s1 t0 t1
    have e1 : sumq (o :: l) = sumq l + Int.natAbs o.c * (o.m * o.m + o.m * o.k + o.k * o.k) := rfl
    have en : ((Int.natAbs o.c : ℕ) : ℝ) = |(o.c : ℝ)| := by rw [Nat.cast_natAbs]; push_cast; rfl
    have ep : ∀ x, Pl p0 (o :: l) x = Pl p0 l x + o.c * A o.m o.k x := fun x => by unfold Pl; rw [List.map_cons, List.sum_cons]; ring
    have e2 : bf a b s t (Pl p0 (o :: l)) - Pl p0 (o :: l) ((a + s) / 1024, (b + t) / 2048) =
        (bf a b s t (Pl p0 l) - Pl p0 l ((a + s) / 1024, (b + t) / 2048)) + o.c * (bf a b s t (A o.m o.k) - A o.m o.k ((a + s) / 1024, (b + t) / 2048)) := by
      unfold bf bil; simp only [ep]; ring
    rw [e2, e1, Nat.cast_add, Nat.cast_mul, en, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ih ?_)
    rw [abs_mul]
    calc _ ≤ |(o.c : ℝ)| * (Real.pi ^ 2 * 14 / 2 ^ 25 * ((o.m * o.m + o.m * o.k + o.k * o.k : ℕ) : ℝ)) := by gcongr
      _ = _ := by ring

/-- the margin `e + 16` covers the rounding and the interpolation -/
def eok (l : List Orb) (e : ℕ) : Bool := Nat.ble (Nat.add (Nat.mul 1381758 (sumq l)) (Nat.mul 252000 (sumc l))) (Nat.mul (Nat.mul (Nat.add e 16) 10000) (2 ^ 25))

theorem row_good {TB : ℕ} (hTB : CosTab TB) {l : List Orb} (hl : ∀ o ∈ l, o.OK TB) (hs : Nat.blt (Nat.mul (3 * 2 ^ 50) (sumc l)) (2 ^ 79) = true) {p0 e : ℕ} (he : eok l e = true)
    {T : Tr} (hT : BlkOK K PartJ.N3.rho T) {u u' b : ℕ} {es : List ℕ} (hb : b ≤ 682) (h1 : rowP TB l p0 e u b = true) (h2 : rowP TB l p0 e u' (b + 1) = true) (h3 : rowK T u u' b es (Nat.div (Nat.mul 3 b) 2) = true)
    {x : PQ} (x1 : (b : ℝ) ≤ 2048 * x.2) (x2 : 2048 * x.2 ≤ b + 1) (x3 : 3 * x.2 ≤ x.1) (x4 : x.1 ≤ 1) (x5 : 0 < x.1) : K x * (16 * 3072 * 2 ^ 16) ≤ Pl p0 l x := by
  have b0 : (0:ℝ) ≤ b := Nat.cast_nonneg b
  obtain ⟨a, ha, ha', a1, a2⟩ : ∃ a : ℕ, Nat.div (Nat.mul 3 b) 2 ≤ a ∧ a < 1024 ∧ (a : ℝ) ≤ 1024 * x.1 ∧ 1024 * x.1 ≤ a + 1 := by
    have hd : Nat.div (Nat.mul 3 b) 2 = 3 * b / 2 := rfl
    rw [hd]
    rcases lt_or_ge (1024 * x.1) 1023 with h | h
    · have p : 0 ≤ 1024 * x.1 := by linarith
      refine ⟨⌊1024 * x.1⌋₊, Nat.le_floor ?_, ?_, Nat.floor_le p, (Nat.lt_floor_add_one _).le⟩
      · have : ((3 * b / 2 : ℕ) : ℝ) ≤ ((3 * b : ℕ) : ℝ) / 2 := by exact_mod_cast Nat.cast_div_le
        push_cast at this ⊢; linarith
      · exact (Nat.floor_lt p).2 (by push_cast; linarith)
    · exact ⟨1023, by omega, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨⟨z1, z2, z3, z4⟩, hK⟩ := rowK_sound hT es _ h3 a ha ha' x a1 a2 x1 x2 x5 x3
  have nd : ∀ {v c d : ℕ}, rowP TB l p0 e v d = true → c < 1026 → ul v c ≠ 0 → 16 * ((ul v c : ℝ) - 1) ≤ Pl p0 l (c / 1024, d / 2048) + (63 / 10 / 2 ^ 23 * sumc l - (e + 16)) := fun {v c d} h hc hz => by
    have h := (rowP_sound hTB hl hs h c hc).resolve_left hz
    have n := abs_le.1 (lv_near hTB c d p0 hl)
    push_cast at h; linarith [n.2]
  set s := 1024 * x.1 - a
  set t := 2048 * x.2 - b
  have s0 : 0 ≤ s := by simp only [s]; linarith
  have s1 : s ≤ 1 := by simp only [s]; linarith
  have t0 : 0 ≤ t := by simp only [t]; linarith
  have t1 : t ≤ 1 := by simp only [t]; linarith
  have m := bil_mono s0 s1 t0 t1 (nd h1 (by omega) z1) (nd h1 (by omega) z2) (nd h2 (by omega) z3) (nd h2 (by omega) z4)
  have ex : ((a + s) / 1024, (b + t) / 2048) = x := by ext <;> simp [s, t]
  have I := P_interp p0 a b s0 s1 t0 t1 l
  rw [ex] at I
  have I := (abs_le.1 I).2
  have l1 : ∀ A B C D E : ℝ, bil s t (A + E) (B + E) (C + E) (D + E) = bil s t A B C D + E := fun A B C D E => by unfold bil; ring
  have l2 : ∀ A B C D : ℝ, bil s t (16 * A) (16 * B) (16 * C) (16 * D) = 16 * bil s t A B C D := fun A B C D => by unfold bil; ring
  rw [l1, l2] at m
  push_cast at m
  have he : (1381758 * sumq l + 252000 * sumc l : ℝ) ≤ (e + 16) * 10000 * 2 ^ 25 := by
    have := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_ble_eq_true he)
    simp only [Nat.add_eq, Nat.mul_eq] at this; push_cast at this; norm_num at this ⊢; exact this
  have pi2 : Real.pi ^ 2 ≤ 98697 / 10000 := by nlinarith [Real.pi_lt_d6, Real.pi_pos]
  have q0 : (0:ℝ) ≤ sumq l := Nat.cast_nonneg _
  have g : Real.pi ^ 2 * 14 / 2 ^ 25 * sumq l ≤ 98697 / 10000 * 14 / 2 ^ 25 * sumq l := by gcongr
  have tot : 98697 / 10000 * 14 / 2 ^ 25 * (sumq l : ℝ) + 63 / 10 / 2 ^ 23 * sumc l ≤ e + 16 := by
    rw [show 98697 / 10000 * 14 / 2 ^ 25 * (sumq l : ℝ) + 63 / 10 / 2 ^ 23 * sumc l = (1381758 * sumq l + 252000 * sumc l) / (10000 * 2 ^ 25) by ring, div_le_iff₀ (by positivity)]
    linarith
  unfold bf at I
  linarith
end SigmaFourteen.Rotlat
