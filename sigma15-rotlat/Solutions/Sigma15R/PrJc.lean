import Solutions.Sigma15R.PrJ
/-! # Pairs: soundness of the new values of a piece (`posV`, `capV`, `rel`, `trapV`) -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Pair
open MeasureTheory TM
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
variable {t : Fin 4 → ℝ} {J : ℝ → ℝ}

/-! ### Comparisons and small programs -/
theorem le_zR' {a b : ℕ} {x : I64 a} {y : I64 b} (h : x.v ≤ y.v) : (x.z : ℝ) ≤ y.z := by exact_mod_cast Int64.le_iff_toInt_le.1 h
theorem zR_nn {a : ℕ} {x : I64 a} (h : (0 : Int64) ≤ x.v) : (0 : ℝ) ≤ x.z := by
  have := le_zR' (x := (⟨0, by decide⟩ : I64 0)) h; simpa [z] using this
theorem zR_np {a : ℕ} {x : I64 a} (h : x.v ≤ (0 : Int64)) : (x.z : ℝ) ≤ 0 := by
  have := le_zR' (y := (⟨0, by decide⟩ : I64 0)) h; simpa [z] using this
theorem zR_one {a : ℕ} {x : I64 a} (h : x.v ≤ (67108864 : Int64)) : (x.z : ℝ) ≤ 2 ^ 26 := by
  have := le_zR' (y := S1) h
  have s1 : (S1.z : ℝ) = 2 ^ 26 := by norm_num [z]; rfl
  linarith
theorem pos0_ge (x : I64 6442450944) : (0 : ℝ) ≤ (pos0 x).z ∧ (x.z : ℝ) ≤ (pos0 x).z := by
  unfold pos0; split
  · rename_i h
    have := zR_np (Int64.le_of_lt h)
    have e : (((⟨0, by decide⟩ : I64 6442450944).z : ℤ) : ℝ) = 0 := by simp [z]
    rw [e]; exact ⟨le_rfl, this⟩
  · rename_i h; exact ⟨zR_nn (Int64.not_lt.1 h), le_rfl⟩
theorem z_h {p q : Pos} (h : p.v < q.v) (p0 : 0 ≤ uR p) : ((clS (q.sub p)).z : ℝ) = q.z - p.z := by
  have a := Int64.lt_iff_toInt_lt.1 h
  have p0' : (0 : ℝ) ≤ p.z := by unfold uR at p0; have := mul_nonneg p0 (by positivity : (0 : ℝ) ≤ 2 ^ 26); rwa [div_mul_cancel₀ _ (by positivity)] at this
  have p1 : 0 ≤ p.z := by exact_mod_cast p0'
  have e := z_sub q p (by decide)
  have qh := q.h
  have k : (0 : Int64) ≤ (q.sub p).v ∧ (q.sub p).v ≤ 67108864 := by
    rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le]
    have e1 : (67108864 : Int64).toInt = 67108864 := by decide
    have e2 : (0 : Int64).toInt = 0 := rfl
    rw [e1, e2]; unfold z at e p1; unfold SS at qh; omega
  have e' : (clS (q.sub p)).z = q.z - p.z := by unfold clS; rw [dif_pos k]; exact e
  rw [e']; push_cast; rfl
theorem uR_sub (p q : Pos) : uR q - uR p = ((q.z : ℝ) - p.z) / 2 ^ 26 := by unfold uR; ring

/-! ### Largest values of sums -/
theorem up_add {A B : TM} (h : (A.add B).ok = true) : A.ok = true ∧ B.ok = true ∧ (A.add B).up t = A.up t + B.up t := by
  unfold TM.add at h ⊢
  obtain ⟨ho, e, e0, e1, e2, e3, er⟩ := mk6_ok h
  rw [Bool.and_eq_true] at ho
  refine ⟨ho.1, ho.2, ?_⟩
  unfold up ev; rw [e, e0, e1, e2, e3, er]; simp only [z_add, Int.cast_add]; ring
theorem up_addc {A : TM} {k : I64 BB} (h : (A.addc k).ok = true) : A.ok = true ∧ (A.addc k).up t = A.up t + k.z / 2 ^ 26 := by
  unfold TM.addc at h ⊢
  obtain ⟨ho, e, e0, e1, e2, e3, er⟩ := mk6_ok h
  refine ⟨ho, ?_⟩
  unfold up ev; rw [e, e0, e1, e2, e3, er]; simp only [z_add, Int.cast_add]; ring
theorem mk6_ok1 {a b0 b1 b2 b3 e : ℕ} {ok : Bool} {c : I64 a} {l0 : I64 b0} {l1 : I64 b1} {l2 : I64 b2} {l3 : I64 b3} {r : I64 e}
    (h : (mk6 ok c l0 l1 l2 l3 r).ok = true) : ok = true := (mk6_ok h).1
theorem ok_sub {A B : TM} (h : (A.sub B).ok = true) : A.ok = true ∧ B.ok = true := by
  unfold TM.sub at h; simpa using mk6_ok1 h
theorem ok_mul {A B : TM} (h : (A.mul B).ok = true) : A.ok = true ∧ B.ok = true := by
  unfold TM.mul at h; have := mk6_ok1 h; rw [Bool.and_eq_true] at this
  exact ⟨(L31_z this.1).1, (L31_z this.2).1⟩
theorem ok_mulk {A : TM} {s : ℕ} {k : I64 2147483648} {hs} (h : (A.mulk s k hs).ok = true) : A.ok = true := by
  unfold TM.mulk at h; exact mk6_ok1 h
theorem of_ite_ok {b : Bool} {X : TM} (h : (if b = true then X else TM.bad).ok = true) : b = true := by
  cases b
  · cases h
  · rfl
/-- the middle value of a form with a nonnegative remainder -/
theorem mem_mid {T : TM} (h : 0 ≤ (T.r.z : ℝ)) : Mem T t (ev T t / 2 ^ 26) := fun _ => by
  rw [mul_div_cancel₀ _ (by positivity), sub_self, abs_zero]; exact h

/-! ### One step of the integral -/
theorem int_sub (hJ : IntervalIntegrable J volume 0 1) {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ b) (h1 : b ≤ 1) : IntervalIntegrable J volume a b :=
  hJ.mono_set (by rw [Set.uIcc_of_le h, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc h0 h1)
theorem PI.step (hJ : IntervalIntegrable J volume 0 1) {p q : Pos} {R R' : TM} (h0 : PI J t p R) (hpq : p.v < q.v)
    (h : R'.ok = true → R.ok = true ∧ ∃ x : ℝ, 2 * ∫ u in uR p..uR q, J u ≤ x ∧ R.up t + 2 ^ 8 * x ≤ R'.up t) : PI J t q R' := by
  have lt := uR_lt hpq
  refine ⟨h0.1.trans lt.le, fun ho => ?_⟩
  obtain ⟨o, x, hx, hR⟩ := h ho
  have a := h0.2 o
  have s := intervalIntegral.integral_add_adjacent_intervals (int_sub hJ le_rfl h0.1 (uR_le_one p)) (int_sub hJ h0.1 lt.le (uR_le_one q))
  rw [← s]
  rw [le_div_iff₀ (by positivity)] at a ⊢
  linarith

/-! ### The position in the piece -/
theorem dv_err {n m : ℕ} (x : I64 n) (y : I64 m) (hy) : |(x.z : ℝ) / y.z - (dv x y hy).z| ≤ 1 := by
  have p : (0 : ℝ) < y.z := zero_lt_one.trans_le (toR hy)
  have := (tdv x y hy).le
  have e : (x.z : ℝ) / y.z - (dv x y hy).z = (x.z - y.z * (dv x y hy).z) / y.z := by field_simp
  rw [e, abs_div, abs_of_pos p, div_le_one p]; exact this
theorem rel_spec (ht : Cube t) {T : TM} {p q : Pos} {f : ℝ} (h : Mem T t f) (hpq : p.v < q.v) : Mem (rel T p q) t ((f - uR p) / (uR q - uR p)) := by
  unfold rel; simp only []
  split
  swap
  · exact fun h => by cases h
  rename_i hh
  refine mk6_mem fun ho => ?_
  have h := h ho
  have Hp : (0 : ℝ) < ((q.sub p).z : ℝ) := zero_lt_one.trans_le (toR hh)
  have eH : ((q.sub p).z : ℝ) = q.z - p.z := by rw [z_sub]; push_cast; rfl
  have c := dv_err ((T.c.sub p).mul S1) (q.sub p) hh
  have c0 := dv_err (T.l0.mul S1) (q.sub p) hh; have c1 := dv_err (T.l1.mul S1) (q.sub p) hh
  have c2 := dv_err (T.l2.mul S1) (q.sub p) hh; have c3 := dv_err (T.l3.mul S1) (q.sub p) hh
  have cr := (abs_le.1 (dv_err (T.r.mul S1) (q.sub p) hh)).2
  have o : ((⟨6, by decide⟩ : I64 6).z : ℝ) = 6 := by norm_num [z]; rfl
  have s1 : (S1.z : ℝ) = 2 ^ 26 := by norm_num [z]; rfl
  rw [z_add _ (⟨6, by decide⟩ : I64 6), Int.cast_add, o]
  rw [z_mul, Int.cast_mul, s1] at c c0 c1 c2 c3 cr
  rw [z_sub T.c p, Int.cast_sub] at c
  rw [uR_sub, ← eH]
  unfold ev at h
  generalize ((q.sub p).z : ℝ) = H at *
  generalize ((dv ((T.c.sub p).mul S1) (q.sub p) hh).z : ℝ) = d at *
  generalize ((dv (T.l0.mul S1) (q.sub p) hh).z : ℝ) = d0 at *
  generalize ((dv (T.l1.mul S1) (q.sub p) hh).z : ℝ) = d1 at *
  generalize ((dv (T.l2.mul S1) (q.sub p) hh).z : ℝ) = d2 at *
  generalize ((dv (T.l3.mul S1) (q.sub p) hh).z : ℝ) = d3 at *
  generalize ((dv (T.r.mul S1) (q.sub p) hh).z : ℝ) = dr at *
  have A := abs_le.1 (lin_le ht ((T.l0.z : ℝ) * 2 ^ 26 / H - d0) (T.l1.z * 2 ^ 26 / H - d1) (T.l2.z * 2 ^ 26 / H - d2) (T.l3.z * 2 ^ 26 / H - d3))
  have B : |(2 ^ 26 * f - (T.c.z + (T.l0.z * t 0 + T.l1.z * t 1 + T.l2.z * t 2 + T.l3.z * t 3))) * (2 ^ 26 / H)| ≤ T.r.z * 2 ^ 26 / H := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 26 / H), mul_div_assoc]; exact mul_le_mul_of_nonneg_right h (by positivity)
  have B := abs_le.1 B; have c := abs_le.1 c
  have e : 2 ^ 26 * ((f - uR p) / (H / 2 ^ 26)) - (d + (d0 * t 0 + d1 * t 1 + d2 * t 2 + d3 * t 3)) =
      (2 ^ 26 * f - (T.c.z + (T.l0.z * t 0 + T.l1.z * t 1 + T.l2.z * t 2 + T.l3.z * t 3))) * (2 ^ 26 / H) + ((T.c.z - p.z) * 2 ^ 26 / H - d) +
      (((T.l0.z : ℝ) * 2 ^ 26 / H - d0) * t 0 + (T.l1.z * 2 ^ 26 / H - d1) * t 1 + (T.l2.z * 2 ^ 26 / H - d2) * t 2 + (T.l3.z * 2 ^ 26 / H - d3) * t 3) := by
    unfold uR; field_simp; ring
  rw [e, abs_le]
  constructor <;> linarith [A.1, A.2, B.1, B.2, c.1, c.2]

/-! ### The three values -/
theorem posV_spec (ht : Cube t) (hJ : IntervalIntegrable J volume 0 1) {p q : Pos} {R : TM} {c : Chd} {ℓ0 ℓ1 : ℝ} (h0 : PI J t p R) (hpq : p.v < q.v)
    (hL0 : Mem c.L0 t ℓ0) (hL1 : Mem c.L1 t ℓ1) (hch : ∀ u ∈ Set.Icc (uR p) (uR q), J u ≤ 0 ∨ J u ≤ chd (uR p) (uR q) ℓ0 ℓ1 u / 2) : PI J t q (posV R p q c) := by
  have lt := uR_lt hpq
  refine h0.step hJ hpq fun ho => ?_
  unfold posV at ho ⊢; simp only [] at ho ⊢
  split at ho
  swap
  · cases ho
  rename_i k; rw [if_pos k]
  simp only [Bool.and_eq_true, beq_iff_eq] at k
  obtain ⟨⟨k, o0⟩, o1⟩ := k
  obtain ⟨oR, e⟩ := up_addc (t := t) ho
  refine ⟨oR, _, rule_pos lt (int_sub hJ h0.1 lt.le (uR_le_one q)) hch, ?_⟩
  rw [e]; clear e ho
  refine add_le_add_right ?_ _
  have ez : ∀ {x : I64 BB} {n : ℕ} {y : I64 n}, x.v = y.v → (x.z : ℝ) = y.z := fun h => by unfold z; rw [h]
  rw [ez k]
  have o : ((⟨1, by decide⟩ : I64 1).z : ℝ) = 1 := by norm_num [z]; rfl
  have f := (fl 19 ((clS (q.sub p)).mul ((pos0 c.L0.hi).add (pos0 c.L1.hi))) (by decide)).2
  rw [z_add _ (⟨1, by decide⟩ : I64 1), Int.cast_add, o]
  rw [z_mul, z_add, Int.cast_mul, Int.cast_add, z_h hpq h0.1] at f
  have a0 := pos0_ge c.L0.hi; have a1 := pos0_ge c.L1.hi
  have b0 := hL0.le_hi ht o0; have b1 := hL1.le_hi ht o1
  have m0 : 2 ^ 26 * max ℓ0 0 ≤ (pos0 c.L0.hi).z := by rcases max_cases ℓ0 0 with h | h <;> rw [h.1] <;> linarith [a0.1, a0.2]
  have m1 : 2 ^ 26 * max ℓ1 0 ≤ (pos0 c.L1.hi).z := by rcases max_cases ℓ1 0 with h | h <;> rw [h.1] <;> linarith [a1.1, a1.2]
  have H : (0 : ℝ) ≤ q.z - p.z := by have := uR_sub p q; have h := sub_pos.2 lt; rw [this] at h; exact (div_pos_iff_of_pos_right (by positivity)).1 h |>.le
  have M := mul_le_mul_of_nonneg_left (add_le_add m0 m1) H
  rw [uR_sub, le_div_iff₀ (by positivity)]
  clear * - f M
  linarith
theorem capV_spec (ht : Cube t) (hJ : IntervalIntegrable J volume 0 1) {p q : Pos} {R : TM} (h0 : PI J t p R) (hpq : p.v < q.v)
    (hc : ∀ u ∈ Set.Icc (uR p) (uR q), J u ≤ 45734 / 2 ^ 26 / 2) : PI J t q (capV R p q) := by
  have lt := uR_lt hpq
  have e : ((⟨45734, by decide⟩ : I64 BB).z : ℝ) = 45734 := by norm_num [z]; rfl
  have m := mem_cst (t := t) (⟨45734, by decide⟩ : I64 BB)
  rw [e] at m
  exact posV_spec (c := ⟨true, TM.cst ⟨45734, by decide⟩, TM.cst ⟨45734, by decide⟩⟩) ht hJ h0 hpq m m fun u hu => Or.inr (by unfold chd; rw [sub_self, zero_mul, add_zero]; exact hc u hu)
/-- a form that is not positive -/
theorem np_hi (ht : Cube t) {T : TM} {f : ℝ} (h : Mem T t f) (ho : T.ok = true) (hi0 : T.hi.v ≤ 0) : f ≤ 0 := by
  have := h.le_hi ht ho; have := zR_np hi0; linarith
/-- the point `x` of a piece, `x = p + (q - p) τ` -/
theorem chd_at {p q x τ : ℝ} (a b : ℝ) (e : τ = (x - p) / (q - p)) : chd p q a b x = a + (b - a) * τ := by rw [e]; rfl
/-- the sign test of an end -/
theorem sgn_np (ht : Cube t) {p q x τ ℓ0 ℓ1 : ℝ} {L0 L1 T : TM} (hpq : p < q) (hL0 : Mem L0 t ℓ0) (hL1 : Mem L1 t ℓ1) (n0 : ℓ0 ≤ 0) (n1 : ℓ1 ≤ 0)
    (hT : Mem T t τ) (oT : T.ok = true) (e : τ = (x - p) / (q - p))
    (h : (if decide (0 ≤ T.lo.v) = true ∧ decide (T.hi.v ≤ 67108864) = true then true else (L0.add ((L1.sub L0).mul T)).ok && decide ((L0.add ((L1.sub L0).mul T)).hi.v ≤ 0)) = true) :
    chd p q ℓ0 ℓ1 x ≤ 0 := by
  rw [chd_at _ _ e]
  split at h
  · rename_i k; rw [decide_eq_true_iff, decide_eq_true_iff] at k
    have a := hT.lo_le ht oT; have b := hT.le_hi ht oT; have c := zR_nn k.1; have d := zR_one k.2
    have t0 : 0 ≤ τ := by linarith
    have t1 : τ ≤ 1 := by linarith
    nlinarith [mul_nonneg t0 (neg_nonneg.2 n1), mul_nonneg (sub_nonneg.2 t1) (neg_nonneg.2 n0)]
  · rw [Bool.and_eq_true, decide_eq_true_iff] at h
    exact np_hi ht (hL0.add ((hL1.sub hL0).mul ht hT)) h.1 h.2
theorem up_mulk (ht : Cube t) {R X : TM} {f : ℝ} {p q : Pos} (p0 : 0 ≤ uR p) (hpq : p.v < q.v) (hX : Mem X t f)
    (h : (R.add (TM.mulk 19 X ((clS (q.sub p)).wk 2147483648))).ok = true) :
    R.ok = true ∧ X.ok = true ∧ R.up t + 2 ^ 8 * ((uR q - uR p) * f / 2) ≤ (R.add (TM.mulk 19 X ((clS (q.sub p)).wk 2147483648))).up t := by
  obtain ⟨o1, o2, e⟩ := up_add (t := t) h
  refine ⟨o1, ok_mulk o2, ?_⟩
  have := (hX.mulk ht 19 ((clS (q.sub p)).wk 2147483648) (by decide)).le_up o2
  rw [z_wk, z_h hpq p0] at this
  rw [e, uR_sub]
  refine add_le_add_right (le_trans (le_of_eq ?_) this) _
  ring
/-- the end `x` of the good set that belongs to `T`: left ends (`mem_a`) and right ends (`mem_b`) -/
theorem mem_a (ht : Cube t) {p q : Pos} (hpq : p.v < q.v) {T : TM} {τ : ℝ} (hT : Mem T t τ) (ho : T.ok = true) (m : Bool)
    (h : (if m = true then decide (p.v ≤ T.lo.v) else decide (T.hi.v ≤ p.v)) = true) :
    ∃ α : ℝ, uR p ≤ α ∧ τ ≤ α ∧ Mem (if m = true then rel T p q else TM.cst (⟨0, by decide⟩ : I64 BB)) t ((α - uR p) / (uR q - uR p)) := by
  cases m
  · simp only [Bool.false_eq_true, if_false, decide_eq_true_iff] at h ⊢
    refine ⟨uR p, le_rfl, ?_, ?_⟩
    · unfold uR; rw [le_div_iff₀ (by positivity)]; linarith [hT.le_hi ht ho, le_zR' h]
    · have := mem_cst (t := t) (⟨0, by decide⟩ : I64 BB)
      convert this using 1; simp [z]
  · simp only [if_true, decide_eq_true_iff] at h ⊢
    refine ⟨τ, ?_, le_rfl, rel_spec ht hT hpq⟩
    unfold uR; rw [div_le_iff₀ (by positivity)]; linarith [hT.lo_le ht ho, le_zR' h]
theorem mem_b (ht : Cube t) {p q : Pos} (hpq : p.v < q.v) {T : TM} {τ : ℝ} (hT : Mem T t τ) (ho : T.ok = true) (m : Bool)
    (h : (if m = true then decide (T.hi.v ≤ q.v) else decide (q.v ≤ T.lo.v)) = true) :
    ∃ β : ℝ, β ≤ uR q ∧ β ≤ τ ∧ Mem (if m = true then rel T p q else TM.cst (TM.S1.wk BB)) t ((β - uR p) / (uR q - uR p)) := by
  cases m
  · simp only [Bool.false_eq_true, if_false, decide_eq_true_iff] at h ⊢
    refine ⟨uR q, le_rfl, ?_, ?_⟩
    · unfold uR; rw [div_le_iff₀ (by positivity)]; linarith [hT.lo_le ht ho, le_zR' h]
    · have := mem_cst (t := t) (S1.wk BB)
      have s1 : (S1.z : ℝ) = 2 ^ 26 := by norm_num [z]; rfl
      rw [z_wk, s1, div_self (by positivity)] at this
      rwa [div_self (sub_pos.2 (uR_lt hpq)).ne']
  · simp only [if_true, decide_eq_true_iff] at h ⊢
    refine ⟨τ, ?_, le_rfl, rel_spec ht hT hpq⟩
    unfold uR; rw [le_div_iff₀ (by positivity)]; linarith [hT.le_hi ht ho, le_zR' h]
theorem trapV_spec (ht : Cube t) (hJ : IntervalIntegrable J volume 0 1) {p q : Pos} {R : TM} {c : Chd} {ℓ0 ℓ1 : ℝ} (h0 : PI J t p R) (hpq : p.v < q.v)
    (hL0 : Mem c.L0 t ℓ0) (hL1 : Mem c.L1 t ℓ1) (hch : ∀ u ∈ Set.Icc (uR p) (uR q), J u ≤ 0 ∨ J u ≤ chd (uR p) (uR q) ℓ0 ℓ1 u / 2)
    {Ta Tb : TM} (hg : ∀ τa τb : ℝ, Mem Ta t τa → Mem Tb t τb → ∀ u ∈ Set.Icc (uR p) (uR q), τa < u → u < τb → J u ≤ chd (uR p) (uR q) ℓ0 ℓ1 u / 2)
    (ma mb : Bool) : PI J t q (trapV R p q c ma mb Ta Tb) := by
  have lt := uR_lt hpq
  have iJ := int_sub hJ h0.1 lt.le (uR_le_one q)
  refine h0.step hJ hpq fun ho => ?_
  unfold trapV at ho ⊢; simp only [] at ho ⊢
  split at ho
  · rename_i hm; rw [if_pos hm]
    split at ho
    swap
    · cases ho
    rename_i k; rw [if_pos k]
    simp only [Bool.and_eq_true, decide_eq_true_iff] at k
    obtain ⟨⟨⟨⟨⟨oa, ob⟩, ra⟩, rb⟩, ka⟩, kb⟩ := k
    have Ma := mem_mid (t := t) (zR_nn ra); have Mb := mem_mid (t := t) (zR_nn rb)
    obtain ⟨oR, -, hu⟩ := up_mulk ht h0.1 hpq (hL0.add hL1) ho
    have A : ev Ta t / 2 ^ 26 ≤ uR p := by unfold uR; rw [le_div_iff₀ (by positivity)]; linarith [Ma.le_hi ht oa, le_zR' ka]
    have B : uR q ≤ ev Tb t / 2 ^ 26 := by unfold uR; rw [div_le_iff₀ (by positivity)]; linarith [Mb.lo_le ht ob, le_zR' kb]
    have r := rule_trap lt iJ hch le_rfl le_rfl (fun u hu a b => hg _ _ Ma Mb u hu (A.trans_lt a) (b.trans_le B)) (Or.inl ⟨rfl, rfl⟩)
    rw [chd_left, chd_right lt] at r
    exact ⟨oR, _, r, hu⟩
  · rename_i hm; rw [if_neg hm]
    have k := of_ite_ok ho
    rw [if_pos k] at ho ⊢
    simp only [Bool.and_eq_true] at k
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨oa, ob⟩, ra⟩, rb⟩, ka⟩, kb⟩, o0⟩, o1⟩, n0⟩, n1⟩, sa⟩, sb⟩ := k
    have Ma := mem_mid (t := t) (zR_nn (of_decide_eq_true ra)); have Mb := mem_mid (t := t) (zR_nn (of_decide_eq_true rb))
    have n0 := np_hi ht hL0 o0 (of_decide_eq_true n0); have n1 := np_hi ht hL1 o1 (of_decide_eq_true n1)
    obtain ⟨α, pa, ta, Ha⟩ := mem_a ht hpq Ma oa ma ka
    obtain ⟨β, pb, tb, Hb⟩ := mem_b ht hpq Mb ob mb kb
    generalize (if ma = true then rel Ta p q else TM.cst (⟨0, by decide⟩ : I64 BB)) = A at *
    generalize (if mb = true then rel Tb p q else TM.cst (TM.S1.wk BB)) = B at *
    obtain ⟨oR, oX, hu⟩ := up_mulk ht h0.1 hpq ((Hb.sub Ha).mul ht ((hL0.add hL0).add ((hL1.sub hL0).mul ht (Ha.add Hb)))) ho
    obtain ⟨oB, oA⟩ := ok_sub (ok_mul oX).1
    have r := rule_trap lt iJ hch pa pb (fun u hu a b => hg _ _ Ma Mb u hu (ta.trans_lt a) (b.trans_le tb))
      (Or.inr ⟨n0, n1, sgn_np ht lt hL0 hL1 n0 n1 Ha oA rfl sa, sgn_np ht lt hL0 hL1 n0 n1 Hb oB rfl sb⟩)
    refine ⟨oR, _, r, le_trans (le_of_eq ?_) hu⟩
    have d := (sub_pos.2 lt).ne'
    clear * - d
    congr 2; unfold chd; field_simp; ring
end SigmaFifteen.FarR.Pair
