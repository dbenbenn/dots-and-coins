import Solutions.Sigma14.PartB21
import Solutions.Sigma14.PartB27
/-! Part B28: soundness of the layers and of the side tables. -/
namespace SigmaFourteen.PartB
open Finset

/-! layers -/
/-- the credit of the integer layers -/
noncomputable def ily (K E lam : ℕ) : Lay where
  K := K
  nt := 13
  E := fun k => lan E k
  lam := fun k t => (lan lam (13 * k + t) : ℝ) / 65536

abbrev DL : ℝ := 23616552960

/-- a sum over the layers, evaluated in the layer `k` -/
theorem layer_sum {K : ℕ} {E : ℕ → ℝ} (hE : ∀ k < K, E k < E (k + 1)) (a : ℕ → ℝ) {k : ℕ} (hk : k < K) {e : ℝ} (h0 : E k ≤ e) (h1 : e ≤ E (k + 1)) :
    ∑ j ∈ range K, a j * cl (E j) (E (j + 1) - E j) e = ∑ j ∈ range k, a j * (E (j + 1) - E j) + a k * (e - E k) := by
  have mono : ∀ i j, i ≤ j → j ≤ K → E i ≤ E j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih => intro hj; exact (ih (by omega)).trans (hE j (by omega)).le
  obtain ⟨d, rfl⟩ : ∃ d, K = k + 1 + d := ⟨K - (k + 1), by omega⟩
  rw [sum_range_add, sum_range_succ]
  have e1 : ∑ x ∈ range d, a (k + 1 + x) * cl (E (k + 1 + x)) (E (k + 1 + x + 1) - E (k + 1 + x)) e = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have hx := mem_range.1 hx
    have := mono (k + 1) (k + 1 + x) (by omega) (by omega)
    have := hE (k + 1 + x) (by omega)
    unfold cl; rw [max_eq_right (by linarith), min_eq_left (by linarith), mul_zero]
  have e2 : ∑ j ∈ range k, a j * cl (E j) (E (j + 1) - E j) e = ∑ j ∈ range k, a j * (E (j + 1) - E j) := by
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    have := mono (j + 1) k (by omega) (by omega)
    have := hE j (by omega)
    unfold cl; rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  rw [e1, e2, add_zero]
  congr 2
  unfold cl; rw [max_eq_left (by linarith), min_eq_left (by linarith)]

structure LayOK (K E Al Be PA PB lam : ℕ) : Prop where
  cr : Credit (ily K E lam).A (ily K E lam).B
  mono : Monotone (ily K E lam).B
  A : ∀ k < K, ∀ e : ℕ, lan E k ≤ e → e ≤ lan E (k + 1) → DL * (ily K E lam).A e = ((lan PA k + lan Al k * (e - lan E k) : ℕ) : ℝ)
  B : ∀ k < K, ∀ e : ℕ, lan E k ≤ e → e ≤ lan E (k + 1) → DL * (ily K E lam).B e = ((lan PB k + lan Be k * (e - lan E k) : ℕ) : ℝ)

theorem dv1 : ∀ t < 13, ((720720 / (t + 2) : ℕ) : ℝ) = 720720 / ((t:ℝ) + 2) := by
  intro t ht; interval_cases t <;> norm_num
theorem dv2 : ∀ t < 13, ((720720 / ((t + 1) * (t + 2)) : ℕ) : ℝ) = 720720 / (((t:ℝ) + 1) * (t + 2)) := by
  intro t ht; interval_cases t <;> norm_num

theorem layok_sound {K E Al Be PA PB lam : ℕ} (h : layok K E Al Be PA PB lam = true) : LayOK K E Al Be PA PB lam := by
  obtain ⟨pa, h⟩ := and'_iff.1 h
  obtain ⟨pb, h⟩ := and'_iff.1 h
  have pa : lan PA 0 = 0 := Nat.eq_of_beq_eq_true pa
  have pb : lan PB 0 = 0 := Nat.eq_of_beq_eq_true pb
  have F : ∀ k < K, lan E k < lan E (k + 1) ∧ ∑ t ∈ range 13, lan lam (13 * k + t) = 65536 ∧ ∑ t ∈ range 13, lan lam (13 * k + t) * (720720 / (t + 2)) = lan Al k ∧
      ∑ t ∈ range 13, lan lam (13 * k + t) * (720720 / ((t + 1) * (t + 2))) = lan Be k ∧ lan PA (k + 1) = lan PA k + lan Al k * (lan E (k + 1) - lan E k) ∧
      lan PB (k + 1) = lan PB k + lan Be k * (lan E (k + 1) - lan E k) := by
    intro k hk
    obtain ⟨h1, h⟩ := and'_iff.1 (allB_iff h k hk)
    obtain ⟨h2, h⟩ := and'_iff.1 h
    obtain ⟨h3, h⟩ := and'_iff.1 h
    obtain ⟨h4, h⟩ := and'_iff.1 h
    obtain ⟨h5, h6⟩ := and'_iff.1 h
    rw [sumB_eq] at h2 h3 h4
    exact ⟨Nat.le_of_ble_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, Nat.eq_of_beq_eq_true h6⟩
  have hE : ∀ k < K, (lan E k : ℝ) < lan E (k + 1) := fun k hk => by exact_mod_cast (F k hk).1
  have al : ∀ k < K, DL * (ily K E lam).al k = lan Al k := by
    intro k hk
    have h := congrArg (Nat.cast (R := ℝ)) (F k hk).2.2.1
    push_cast only [Nat.cast_sum, Nat.cast_mul] at h
    rw [← h]
    unfold Lay.al ily
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [dv1 t (mem_range.1 ht)]
    have : ((t:ℝ) + 2) ≠ 0 := by positivity
    field_simp
    ring
  have be : ∀ k < K, DL * (ily K E lam).be k = lan Be k := by
    intro k hk
    have h := congrArg (Nat.cast (R := ℝ)) (F k hk).2.2.2.1
    push_cast only [Nat.cast_sum, Nat.cast_mul] at h
    rw [← h]
    unfold Lay.be ily
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [dv2 t (mem_range.1 ht)]
    have : ((t:ℝ) + 2) ≠ 0 := by positivity
    have : ((t:ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have pre : ∀ (P Q : ℕ), lan P 0 = 0 → (∀ k < K, lan P (k + 1) = lan P k + lan Q k * (lan E (k + 1) - lan E k)) → ∀ k ≤ K, (lan P k : ℝ) = ∑ j ∈ range k, (lan Q j : ℝ) * (lan E (j + 1) - lan E j) := by
    intro P Q h0 hs k
    induction k with
    | zero => intro _; rw [h0]; simp
    | succ k ih =>
      intro hk
      rw [sum_range_succ, ← ih (by omega), hs k hk, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (F k hk).1.le]
  refine ⟨(ily K E lam).credit (Nat.cast_nonneg _) hE (fun k _ t _ => ?_) (fun k hk => ?_), ?_, fun k hk e h0 h1 => ?_, fun k hk e h0 h1 => ?_⟩
  · unfold ily; positivity
  · have h := congrArg (Nat.cast (R := ℝ)) (F k hk).2.1
    push_cast at h
    unfold ily; rw [← sum_div, h]; norm_num
  · intro x y hxy
    unfold Lay.B
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (cl_mono _ _ hxy) ?_
    unfold Lay.be ily; positivity
  · have h0' : (lan E k : ℝ) ≤ e := by exact_mod_cast h0
    have h1' : (e : ℝ) ≤ lan E (k + 1) := by exact_mod_cast h1
    unfold Lay.A
    rw [show (∑ k ∈ range (ily K E lam).K, (ily K E lam).al k * cl ((ily K E lam).E k) ((ily K E lam).E (k + 1) - (ily K E lam).E k) e) = _ from layer_sum (E := fun k => (lan E k : ℝ)) hE _ hk h0' h1',
      mul_add, mul_sum, ← mul_assoc, al k hk, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h0, pre PA Al pa (fun k hk => (F k hk).2.2.2.2.1) k hk.le]
    congr 1
    exact sum_congr rfl fun j hj => by rw [← mul_assoc, al j ((mem_range.1 hj).trans hk)]
  · have h0' : (lan E k : ℝ) ≤ e := by exact_mod_cast h0
    have h1' : (e : ℝ) ≤ lan E (k + 1) := by exact_mod_cast h1
    unfold Lay.B
    rw [show (∑ k ∈ range (ily K E lam).K, (ily K E lam).be k * cl ((ily K E lam).E k) ((ily K E lam).E (k + 1) - (ily K E lam).E k) e) = _ from layer_sum (E := fun k => (lan E k : ℝ)) hE _ hk h0' h1',
      mul_add, mul_sum, ← mul_assoc, be k hk, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h0, pre PB Be pb (fun k hk => (F k hk).2.2.2.2.2) k hk.le]
    congr 1
    exact sum_congr rfl fun j hj => by rw [← mul_assoc, be j ((mem_range.1 hj).trans hk)]

/-! sides -/
theorem lan33 {W : ℕ} {M : ℕ → ℤ} (h : WOK W M) : ((∑ m ∈ range 33, M m : ℤ) : ℝ) = 50331648 - lan W 33 := by
  obtain ⟨q, h1, h2⟩ := h
  have : lan W 33 = q 33 := by
    rw [h2, lan_eq]
    exact digit_sum (by norm_num) q 35 33 (by norm_num) fun n hn => lt_of_le_of_lt (lane_le (lane_sum h1) (by omega)) (by norm_num)
  have e := h1 33 (by norm_num)
  simp only [wl] at e
  norm_num [sum_add_distrib] at e
  rw [this]
  have : (∑ m ∈ range 33, M m : ℤ) = 50331648 - (q 33 : ℤ) := by rw [e]; ring
  rw [this]; push_cast; ring

theorem dl72_eq (w i : ℕ) : dl72 w i = dl w i := by
  unfold dl72 dl
  change Nat.land (w >>> (72 * i)) 4722366482869645213695 = _
  rw [show (4722366482869645213695 : ℕ) = 2 ^ 72 - 1 by norm_num, land_mask, shr, pow_mul]

theorem dl_zero {w n i : ℕ} (h : Nat.beq (Nat.shiftRight w (Nat.mul 144 n)) 0 = true) (hi : 2 * n ≤ i) : dl w i = 0 := by
  have h : w >>> (144 * n) = 0 := Nat.eq_of_beq_eq_true h
  rw [shr] at h
  have h : w < 2 ^ (144 * n) := (Nat.div_eq_zero_iff_lt (by positivity)).1 h
  unfold dl
  rw [Nat.div_eq_of_lt, Nat.zero_mod]
  refine lt_of_lt_of_le h ?_
  rw [show 144 * n = 72 * (2 * n) by ring, pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) hi

theorem dl_shl (w i : ℕ) : dl (Nat.shiftLeft w 72) (i + 1) = dl w i := by
  change dl (w <<< 72) (i + 1) = _
  unfold dl
  rw [shl, show (2:ℕ) ^ 72 = ZZ by norm_num, pow_succ, Nat.mul_div_mul_right _ _ (by norm_num)]
theorem dl_shl0 (w : ℕ) : dl (Nat.shiftLeft w 72) 0 = 0 := by
  change dl (w <<< 72) 0 = _
  unfold dl
  rw [shl, show (2:ℕ) ^ 72 = ZZ by norm_num, pow_zero, Nat.div_one, Nat.mul_mod_left]

theorem sok_sound {D l00 l01 l11 n0 n1 G An sl a c : ℕ} {q A : ℝ} (h : sok D l00 l01 l11 n0 n1 G An sl a c = true) (hD : 0 < D) (hA : DL * A = An)
    (hc : (c:ℝ) = D - a)
    (hq : q * D ^ 2 = c ^ 2 * (50331648 - l00) + 2 * a * c * (50331648 - l01) + a ^ 2 * (50331648 - l11) + 2 * D * (c * (n0 - 2 ^ 30) + a * (n1 - 2 ^ 30))) :
    2 ^ 45 + (53248 * (((G:ℝ) - 2 ^ 32) - A) + 13 * q) ≤ sl := by
  have h : (35184372088832 + 53248 * G + 654311424) * (D * D) * 23616552960 + 614030376960 * (D * (c * n0 + a * n1))
    ≤ (sl + 228698418577408 + 27917287424) * (D * D) * 23616552960 + 53248 * (An * (D * D)) + 307015188480 * (c * c * l00 + 2 * (a * c) * l01 + a * a * l11) := Nat.le_of_ble_eq_true h
  have h : ((35184372088832 + 53248 * G + 654311424) * (D * D) * 23616552960 + 614030376960 * (D * (c * n0 + a * n1)) : ℝ)
    ≤ (sl + 228698418577408 + 27917287424) * (D * D) * 23616552960 + 53248 * (An * (D * D)) + 307015188480 * (c * c * l00 + 2 * (a * c) * l01 + a * a * l11) := by exact_mod_cast h
  have hD' : (0:ℝ) < D ^ 2 * DL := by have : (0:ℝ) < D := by exact_mod_cast hD
                                      positivity
  rw [← hA] at h
  refine le_of_mul_le_mul_right ?_ hD'
  have e : (2 ^ 45 + (53248 * (((G:ℝ) - 2 ^ 32) - A) + 13 * q)) * (D ^ 2 * DL) = (2 ^ 45 + 53248 * (((G:ℝ) - 2 ^ 32) - A)) * (D ^ 2 * DL) + 13 * DL * (q * D ^ 2) := by ring
  rw [e, hq]
  rw [hc] at h ⊢
  refine le_trans (le_of_eq ?_) (le_trans (sub_le_sub_right h ((228698418577408 + 27917287424) * (D * D) * 23616552960 + 53248 * (DL * A * (D * D)) + 307015188480 * ((D - a) * (D - a) * l00 + 2 * (a * (D - a)) * l01 + a * a * l11))) (le_of_eq ?_))
  · unfold DL; ring
  · unfold DL; ring
end SigmaFourteen.PartB
