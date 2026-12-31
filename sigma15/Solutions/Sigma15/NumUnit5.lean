import Solutions.Sigma15.NumUnit4
/-!
# The integer checker: the integer means of a tangent arc
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

theorem sqOK_spec {a b r : ℕ} (h : sqOK (a - b) r = true) : (r : ℝ) ≤ √((a : ℝ) - b) ∧ √((a : ℝ) - b) ≤ r + 1 := by
  unfold sqOK at h
  rw [Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1
  have h2 : a - b < (r + 1) * (r + 1) := Nat.le_of_ble_eq_true h.2
  have h1 : r * r ≤ a - b := h1
  have e : √((a : ℝ) - b) = √((a - b : ℕ) : ℝ) := by
    rw [cast_tsub]
    rcases le_total 0 ((a : ℝ) - b) with h | h
    · rw [pp_of_nonneg h]
    · rw [pp_of_nonpos h, Real.sqrt_eq_zero_of_nonpos h, Real.sqrt_zero]
  rw [e]
  constructor
  · refine Real.le_sqrt_of_sq_le ?_; rw [pow_two]; exact_mod_cast h1
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩; rw [pow_two]; exact_mod_cast h2.le
theorem fd_cast (T d : ℕ) : (fd T d : ℝ) = rT d T := by
  unfold fd rT
  simp only [add', sub', mul']
  cases h : Nat.ble d T
  · have : T < d := by by_contra hc; rw [Nat.ble_eq_true_of_le (not_lt.1 hc)] at h; cases h
    rw [pp_of_nonpos (sub_nonpos.2 (by exact_mod_cast this.le))]; simp
  · push_cast [cast_tsub]; simp only [Bool.toNat_true, Nat.cast_one]; ring
theorem cdiv_le' {a b x : ℕ} (hb : 0 < b) (h : a ≤ b * x) : cdiv a b ≤ x := by
  simp only [cdiv, add', sub', div']
  rw [Nat.div_le_iff_le_mul_add_pred hb]; omega

/-- a node from rounded roots -/
theorem node_err {P a b d : ℕ} (hP : 0 < P) {X Y H : ℝ} (ha : (a : ℝ) ≤ X ∧ X ≤ a + 1) (hb : (b : ℝ) ≤ Y ∧ Y ≤ b + 1) (hYX : Y ≤ X) (hX : X ≤ H) (hba : b ≤ a) :
    |(((fd a d - fd b d) / (6 * P) : ℕ) : ℝ) - (rT d X - rT d Y) / (6 * P)| ≤ H * pp (H - d) / P + 1 := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have m := (rT_step hd b0 (by exact_mod_cast hba : (b : ℝ) ≤ a)).1
  have hle : fd b d ≤ fd a d := by have : (fd b d : ℝ) ≤ fd a d := by rw [fd_cast, fd_cast]; linarith
                                   exact_mod_cast this
  have h6 : 0 < 6 * P := by omega
  have e1 : (((fd a d - fd b d) / (6 * P) : ℕ) : ℝ) ≤ (rT d a - rT d b) / (6 * P) := by
    refine Nat.cast_div_le.trans (le_of_eq ?_); rw [Nat.cast_sub hle, fd_cast, fd_cast]; push_cast; rfl
  have e2 : (rT d a - rT d b) / (6 * P) ≤ (((fd a d - fd b d) / (6 * P) : ℕ) : ℝ) + 1 := by
    have h5 := (Nat.lt_mul_div_succ (fd a d - fd b d) h6).le
    have h5 : ((fd a d - fd b d : ℕ) : ℝ) ≤ ((6 * P : ℕ) : ℝ) * (((fd a d - fd b d) / (6 * P) : ℕ) + 1) := by exact_mod_cast h5
    rw [Nat.cast_sub hle, fd_cast, fd_cast] at h5
    rw [div_le_iff₀ (by positivity), mul_comm]; push_cast at h5 ⊢; exact h5
  have q : ∀ {n : ℕ} {Z : ℝ}, (n : ℝ) ≤ Z ∧ Z ≤ n + 1 → Z ≤ H → 0 ≤ rT d Z - rT d n ∧ rT d Z - rT d n ≤ 6 * (H * pp (H - d)) := fun {n Z} h1 h2 => by
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    obtain ⟨c1, c2⟩ := rT_step hd n0 h1.1
    refine ⟨c1, c2.trans ?_⟩
    have c3 := pp_nonneg (Z - d)
    have c4 := pp_mono (by linarith : Z - d ≤ H - d)
    have z0 := n0.trans h1.1
    calc 6 * Z * pp (Z - d) * (Z - n) ≤ 6 * Z * pp (Z - d) * 1 := mul_le_mul_of_nonneg_left (by linarith [h1.2]) (by positivity)
      _ = 6 * (Z * pp (Z - d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h2 c4 c3 (z0.trans h2)) (by norm_num)
  obtain ⟨u1, u2⟩ := q ha hX
  obtain ⟨u3, u4⟩ := q hb (hYX.trans hX)
  have e3 : H * pp (H - d) / P = 6 * (H * pp (H - d)) / (6 * P) := by field_simp
  have e4 : |(rT d a - rT d b) / (6 * P) - (rT d X - rT d Y) / (6 * P)| ≤ H * pp (H - d) / P := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 6 * P), e3]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_le]; constructor <;> linarith
  have e4 := abs_le.1 e4
  rw [abs_le]; constructor <;> linarith

theorem fd_anti {a b d P : ℕ} (h : b ≤ a) : (fd a d - fd b d) / (6 * P) ≤ (fd a 0 - fd b 0) / (6 * P) := by
  refine Nat.div_le_div_right ?_
  have h1 := rT_anti (d := d) (Nat.cast_nonneg _) (Nat.cast_nonneg b) (by exact_mod_cast h : (b : ℝ) ≤ a)
  have h2 : (fd a d : ℝ) + fd b 0 ≤ fd a 0 + fd b d := by rw [fd_cast, fd_cast, fd_cast, fd_cast]; simpa using h1
  have h2 : fd a d + fd b 0 ≤ fd a 0 + fd b d := by exact_mod_cast h2
  omega
theorem fd_bd {a b d P x y : ℕ} (hP : 0 < P) (h : b ≤ a) (ha : a * a ≤ x) (hb : y < (b + 1) * (b + 1)) (hxy : x ≤ y + 2 * P) (hPa : 2 * a + 1 ≤ P) :
    (fd a d - fd b d) / (6 * P) ≤ 3 * a := by
  refine (fd_anti h).trans ?_
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have h1 := (rT_step le_rfl (Nat.cast_nonneg b) (by exact_mod_cast h : (b : ℝ) ≤ a)).2
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hba : (b : ℝ) ≤ a := by exact_mod_cast h
  have h2 : (a : ℝ) * a - b * b ≤ 3 * P := by
    have : a * a ≤ b * b + 3 * P := by nlinarith
    have : (a : ℝ) * a ≤ b * b + 3 * P := by exact_mod_cast this
    linarith
  rw [sub_zero, pp_of_nonneg a0] at h1
  have h3 : (a : ℝ) * (a - b) ≤ 3 * P := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 6 * (a : ℝ))
  have h5 : (fd a 0 : ℝ) ≤ fd b 0 + 6 * P * (3 * a) := by rw [fd_cast, fd_cast]; push_cast; linarith
  have h5 : fd a 0 ≤ fd b 0 + 6 * P * (3 * a) := by exact_mod_cast h5
  omega
theorem tch_bd {P v e d : ℕ} {r : Rts} (hP : 2 ^ 44 ≤ P) (hv : v ≤ 4 * P) (he : e ≤ 16 * P) (hH : r.hm + 1 ≤ 2 ^ 42) (h1 : r.a0 ≤ r.hm) (h2 : r.a1 ≤ r.hm) (h3 : r.b0 ≤ r.hm)
    (h4 : r.b1 ≤ r.hm) : tch P v e r d ≤ 10 * (r.hm + 1) + 4 := by
  simp only [tch, nmax_eq, nmin_eq, add', sub', mul']
  have c1 := cdiv_le' (a := v * max (max r.a0 r.a1 + 1 - d - (min r.a0 r.a1 - d)) (max r.b0 r.b1 + 1 - d - (min r.b0 r.b1 - d))) (b := 4 * P) (x := r.hm + 1) (by omega)
    (Nat.mul_le_mul hv (by omega))
  have c2 := cdiv_le' (a := e * (r.hm + 1 - d - (r.hl - d))) (b := 2 * P) (x := 8 * (r.hm + 1)) (by omega)
    ((Nat.mul_le_mul he (by omega : _ ≤ r.hm + 1)).trans (le_of_eq (by ring)))
  have c3 := cdiv_le' (a := 2 * (r.hm + 1) * (r.hm + 1 - d)) (b := P) (x := r.hm + 1) (by omega) (Nat.mul_le_mul (by omega) (by omega))
  omega
end SigmaFifteen.Num
