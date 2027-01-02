import Solutions.Sigma15R.OneSumI
/-! # One far partner: what the values and the checks of the program mean -/
set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
namespace SigmaFifteen.FarR.OneB.Sm
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen Finset

attribute [local irreducible] cosT ct
/-! ### The value at a node -/
/-- a column against the values `g` -/
def Phi (g : ℕ → ℤ) (Q : Array ℤ) : ℤ := ∑ n ∈ range KN, Q[n]! * g n

theorem tz_def (j : ℕ) : tz j = (ct j).toInt := rfl
attribute [local irreducible] tz

theorem Phi_modify (g : ℕ → ℤ) {Q : Array ℤ} (hQ : Q.size = KN) {i : ℕ} (hi : i < KN) (v : ℤ) : Phi g (Q.modify i (· + v)) = Phi g Q + v * g i := by
  have e : ∀ n ∈ range KN, (Q.modify i (· + v))[n]! * g n = Q[n]! * g n + if n = i then v * g i else 0 := fun n hn => by
    have hn : n < KN := mem_range.1 hn
    rw [getElem!_pos _ n (by rw [Array.size_modify, hQ]; exact hn), getElem!_pos _ n (by rw [hQ]; exact hn), Array.getElem_modify]
    by_cases h : i = n
    · subst h; simp only [if_true]; ring
    · rw [if_neg h, if_neg (Ne.symm h), add_zero]
  unfold Phi; rw [sum_congr rfl e, sum_add_distrib, sum_ite_eq' (range KN) i, if_pos (mem_range.2 hi)]

/-- the exact value at a node, unit `2^-72` -/
def ovz (X Y : ℕ) (o : Orb) : ℤ :=
  tz (o.m * X) * tz ((o.m + 2 * o.k) * Y) + tz ((o.m + o.k) * X) * tz ((o.m - o.k) * Y) + tz (o.k * X) * tz ((2 * o.m + o.k) * Y)

theorem ok_iff {o : Orb} (h : o.ok = true) : o.k ≤ o.m ∧ 2 * o.m + o.k < KN := by
  unfold Orb.ok at h; rw [Bool.and_eq_true] at h; exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩

theorem Phi_upd (X Y : ℕ) {Q : Array ℤ} (hQ : Q.size = KN) {o : Orb} (ho : o.ok = true) :
    (upd X Q o).size = KN ∧ Phi (fun n => tz (n * Y)) (upd X Q o) = Phi (fun n => tz (n * Y)) Q + o.c * ovz X Y o := by
  obtain ⟨h1, h2⟩ := ok_iff ho
  have s : ∀ (Q : Array ℤ) (i : ℕ) (v : ℤ), Q.size = KN → (Q.modify i (· + v)).size = KN := fun Q i v h => by rw [Array.size_modify, h]
  unfold upd; dsimp only; simp only [← tz_def]
  refine ⟨s _ _ _ (s _ _ _ (s _ _ _ hQ)), ?_⟩
  rw [Phi_modify _ (s _ _ _ (s _ _ _ hQ)) h2, Phi_modify _ (s _ _ _ hQ) (by omega), Phi_modify _ hQ (by omega)]
  unfold ovz; ring

theorem Phi_colZ (P : Pol) (hP : P.os.all Orb.ok = true) (X Y : ℕ) :
    (colZ P X).size = KN ∧ Phi (fun n => tz (n * Y)) (colZ P X) = (P.os.map fun o => o.c * ovz X Y o).sum := by
  have k : ∀ (l : List Orb) (Q : Array ℤ), Q.size = KN → (∀ o ∈ l, o.ok = true) →
      (l.foldl (upd X) Q).size = KN ∧ Phi (fun n => tz (n * Y)) (l.foldl (upd X) Q) = Phi (fun n => tz (n * Y)) Q + (l.map fun o => o.c * ovz X Y o).sum := fun l => by
    induction l with
    | nil => intro Q hQ _; simp [hQ]
    | cons o l ih =>
      intro Q hQ hl
      obtain ⟨a, b⟩ := Phi_upd X Y hQ (hl o List.mem_cons_self)
      obtain ⟨c, d⟩ := ih _ a fun o ho => hl o (List.mem_cons_of_mem _ ho)
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      exact ⟨c, by rw [d, b]; ring⟩
  obtain ⟨a, b⟩ := k P.os (Array.replicate KN 0) (by simp) (List.all_eq_true.1 hP)
  refine ⟨a, ?_⟩
  unfold colZ; rw [b]
  have z : Phi (fun n => tz (n * Y)) (Array.replicate KN 0) = 0 := sum_eq_zero fun n hn => by
    rw [getElem!_pos _ n (by simpa using hn), Array.getElem_replicate, zero_mul]
  rw [z, zero_add]

theorem dotF_eq (c : ℕ → Int64) (t : ℕ → ℤ) (hc : ∀ j, c j = Int64.ofInt (t j)) (Q : Array Int64) (q : ℕ → ℤ) (K : ℕ) (hq : ∀ n < K, Q[n]! = Int64.ofInt (q n)) (Y : ℕ) : ∀ n ≤ K, ∀ z : ℤ,
    dotF c Q Y n (Int64.ofInt z) = Int64.ofInt (z + ∑ i ∈ range n, q i * t (i * Y)) := fun n => by
  induction n with
  | zero => intro _ z; simp [dotF]
  | succ n ih =>
    intro h z
    unfold dotF; rw [hq n (by omega), hc, ← Int64.ofInt_mul, ← Int64.ofInt_add, ih (by omega), sum_range_succ, add_assoc, add_comm (q n * _)]
theorem dotG_eq (Q : Array Int64) (q : ℕ → ℤ) (hq : ∀ n < KN, Q[n]! = Int64.ofInt (q n)) (Y : ℕ) :
    dotG Q Y = Int64.ofInt (∑ i ∈ range KN, q i * tz (i * Y)) := by
  have h := dotF_eq (fun j => ct j) tz ct_eq Q q KN hq Y KN le_rfl 0
  rw [zero_add] at h; exact h

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) : lsum f (List.range n) = ∑ i ∈ range n, f i := by
  have e : ∀ l : List ℕ, lsum f l = (l.map f).sum := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [lsum_cons, ih, List.map_cons, List.sum_cons]
  rw [e]; induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- the value of the program and the exact value -/
theorem val_near (hT : CosOK) {P : Pol} (hP : P.os.all Orb.ok = true) {X : ℕ} {Q : Array Int64} (hc : col P X = some Q) (Y : ℕ) :
    |(val P Q Y : ℝ) - P.c0 * 2 ^ 32 - ((P.os.map fun o => o.c * ovz X Y o).sum : ℤ) / 2 ^ 20| ≤ ((KN * 67108865 : ℕ) : ℝ) := by
  obtain ⟨hs, hE⟩ := Phi_colZ P hP X Y
  unfold col at hc; dsimp only at hc
  split_ifs at hc with hb
  have hc := Option.some.inj hc
  set Z := colZ P X
  rw [lsum_range] at hb
  have hq : ∀ n < KN, Q[n]! = Int64.ofInt (rd Z[n]!) := fun n hn => by
    rw [← hc, getElem!_pos _ n (by rw [Array.size_map, hs]; exact hn), getElem!_pos Z n (by rw [hs]; exact hn), Array.getElem_map]
  set S : ℤ := ∑ n ∈ range KN, rd Z[n]! * tz (n * Y) with hS
  have hd : dotG Q Y = Int64.ofInt S := dotG_eq Q _ hq Y
  have bS : |S| ≤ 34359738368 * 67108865 := by
    calc |S| ≤ ∑ n ∈ range KN, |rd Z[n]! * tz (n * Y)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ range KN, ((rd Z[n]!).natAbs : ℤ) * 67108865 := sum_le_sum fun n _ => by
        rw [abs_mul, Int.abs_eq_natAbs (rd _)]; exact mul_le_mul_of_nonneg_left (tz_spec hT _).1 (by positivity)
      _ = ((∑ n ∈ range KN, (rd Z[n]!).natAbs : ℕ) : ℤ) * 67108865 := by rw [← sum_mul]; push_cast; rfl
      _ ≤ _ := by have := Int.ofNat_lt.2 hb; push_cast at this ⊢; linarith
  have eS : (dotG Q Y).toInt = S := by
    rw [hd]; exact I64.ofInt_ok (N := 34359738368 * 67108865) (by have := abs_le.1 bS; omega) (by norm_num)
  have dif : |(S : ℝ) - ((P.os.map fun o => o.c * ovz X Y o).sum : ℤ) / 2 ^ 20| ≤ ((KN * 67108865 : ℕ) : ℝ) := by
    rw [← hE, hS]; unfold Phi; push_cast
    rw [sum_div, ← sum_sub_distrib]
    calc _ ≤ ∑ n ∈ range KN, |(rd Z[n]! : ℝ) * tz (n * Y) - (Z[n]! : ℝ) * tz (n * Y) / 2 ^ 20| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ range KN, (67108865 : ℝ) := sum_le_sum fun n _ => by
        have t : |(tz (n * Y) : ℝ)| ≤ 67108865 := by exact_mod_cast (tz_spec hT (n * Y)).1
        have r : |(rd Z[n]! : ℝ) - Z[n]! / 2 ^ 20| ≤ 1 := by
          have a1 : 1048576 * rd Z[n]! ≤ Z[n]! := Int.mul_ediv_self_le (by norm_num)
          have a2 : Z[n]! < 1048576 * rd Z[n]! + 1048576 := Int.lt_mul_ediv_self_add (by norm_num)
          have a1 : (1048576 : ℝ) * rd Z[n]! ≤ Z[n]! := by exact_mod_cast a1
          have a2 : (Z[n]! : ℝ) < 1048576 * rd Z[n]! + 1048576 := by exact_mod_cast a2
          rw [abs_le]; constructor <;> norm_num <;> linarith
        rw [show (rd Z[n]! : ℝ) * tz (n * Y) - (Z[n]! : ℝ) * tz (n * Y) / 2 ^ 20 = ((rd Z[n]! : ℝ) - Z[n]! / 2 ^ 20) * tz (n * Y) by ring, abs_mul]
        calc _ ≤ 1 * (67108865 : ℝ) := mul_le_mul r t (abs_nonneg _) (by norm_num)
          _ = _ := one_mul _
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  unfold val; rw [eS]; push_cast at dif ⊢
  rw [show (S : ℝ) + P.c0 * 4294967296 - P.c0 * 2 ^ 32 = S by norm_num]; exact dif

theorem ovz_near (hT : CosOK) (X Y : ℕ) {o : Orb} (ho : o.k ≤ o.m) : |(ovz X Y o : ℝ) / 2 ^ 52 - A o.m o.k (X / 65536, Y / 65536)| ≤ 9 / 2 ^ 26 := by
  have e : ∀ a X : ℕ, Real.cos (Real.pi * ((a * X : ℕ) : ℝ) / 65536) = Real.cos (Real.pi * (a * (X / 65536))) := fun a X => by congr 1; push_cast; ring
  have a := abs_le.1 (tz_mul hT (o.m * X) ((o.m + 2 * o.k) * Y)); have b := abs_le.1 (tz_mul hT ((o.m + o.k) * X) ((o.m - o.k) * Y))
  have c := abs_le.1 (tz_mul hT (o.k * X) ((2 * o.m + o.k) * Y))
  rw [e, e] at a b c
  have n : Real.cos (Real.pi * (((o.k : ℤ) - (o.m : ℤ) : ℤ) * ((Y : ℝ) / 65536))) = Real.cos (Real.pi * (((o.m - o.k : ℕ) : ℝ) * (Y / 65536))) := by
    rw [← Real.cos_neg, Nat.cast_sub ho]; congr 1; push_cast; ring
  unfold A C; dsimp only; rw [n]; unfold ovz; push_cast at a b c ⊢
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

theorem val_Polr (hT : CosOK) {P : Pol} (hP : P.os.all Orb.ok = true) {X : ℕ} {Q : Array Int64} (hc : col P X = some Q) (Y : ℕ) :
    |(val P Q Y : ℝ) / 2 ^ 52 - Polr P (X / 65536, Y / 65536)| ≤ ((576 * lsum (fun o => o.c.natAbs) P.os + KN * 67108865 : ℕ) : ℝ) / 2 ^ 52 := by
  have a := val_near hT hP hc Y
  have b := abs_sum_le P.os (fun o => (o.c : ℝ) * ((ovz X Y o : ℝ) / 2 ^ 52)) (fun o => (o.c : ℝ) * A o.m o.k (X / 65536, Y / 65536)) (fun o => o.c.natAbs) (9 / 2 ^ 26) fun o ho => by
    rw [← mul_sub, abs_mul, Nat.cast_natAbs, Int.cast_abs]
    have := mul_le_mul_of_nonneg_left (ovz_near hT X Y (ok_iff (List.all_eq_true.1 hP o ho)).1) (abs_nonneg (o.c : ℝ)); linarith
  have e : (((P.os.map fun o => o.c * ovz X Y o).sum : ℤ) : ℝ) = (P.os.map fun o => (o.c : ℝ) * ((ovz X Y o : ℝ) / 2 ^ 52)).sum * 2 ^ 52 := by
    generalize P.os = l
    induction l with
    | nil => simp
    | cons o l ih => simp only [List.map_cons, List.sum_cons]; push_cast at ih ⊢; rw [ih]; ring
  rw [e] at a
  generalize (P.os.map fun o => (o.c : ℝ) * ((ovz X Y o : ℝ) / 2 ^ 52)).sum = u at *
  unfold Polr
  generalize (P.os.map fun o => (o.c : ℝ) * A o.m o.k (X / 65536, Y / 65536)).sum = v at *
  have a := abs_le.1 a; have b := abs_le.1 b
  rw [show (val P Q Y : ℝ) / 2 ^ 52 - (P.c0 + v) / 2 ^ 20 = (val P Q Y - P.c0 * 2 ^ 32 - v * 2 ^ 32) / 2 ^ 52 by ring, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 52)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  push_cast at a b ⊢
  rw [abs_le]; constructor <;> norm_num at a b ⊢ <;> linarith [a.1, a.2, b.1, b.2]

/-! ### Nodes and cells -/
/-- what is known at an accepted node -/
def NodeR (P : Pol) (D : ℝ) (b : Bx) (r : R4) (h : ℕ) (x : PQ) : Prop :=
  κ * bilR b r x / D + Real.pi ^ 2 * (7 / 16) * (h / 65536) ^ 2 * lsum (fun o => o.c.natAbs * o.N) P.os / 2 ^ 20 ≤ Polr P x

theorem κ_near : |κ - 17320508075 / 10 ^ 6| ≤ 1 / 10 ^ 6 := by
  have a : (1.7320508075 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have b : √3 ≤ 1.7320508076 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  unfold κ; rw [abs_le]; constructor <;> norm_num at a b ⊢ <;> linarith

theorem errE_ge (P : Pol) (h : ℕ) : (Real.pi ^ 2 * (7 / 16) * (h / 65536) ^ 2 * lsum (fun o => o.c.natAbs * o.N) P.os / 2 ^ 20 +
    ((576 * lsum (fun o => o.c.natAbs) P.os + KN * 67108865 : ℕ) : ℝ) / 2 ^ 52) * 2 ^ 52 ≤ errE P h := by
  unfold errE
  set H := lsum (fun o => o.c.natAbs * o.N) P.os; set G := lsum (fun o => o.c.natAbs) P.os
  obtain ⟨E, hE⟩ : ∃ E, E = 4318 * (h * h) * H / 1000 := ⟨_, rfl⟩
  have q := (Nat.lt_div_mul_add (a := 4318 * (h * h) * H) (by norm_num : 0 < 1000)).le
  rw [← hE] at q ⊢
  have q : (4318 * ((h : ℝ) * h) * H) ≤ (E : ℝ) * 1000 + 1000 := by exact_mod_cast q
  have p : Real.pi ^ 2 * (7 / 16) ≤ 4.318 := by nlinarith [Real.pi_pos, Real.pi_lt_d4]
  have k := mul_le_mul_of_nonneg_right p (by positivity : (0:ℝ) ≤ h * h * H)
  rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  push_cast at q ⊢
  rw [show Real.pi ^ 2 * (7 / 16) * ((h : ℝ) / 65536) ^ 2 * H / 2 ^ 20 * 2 ^ 52 = Real.pi ^ 2 * (7 / 16) * (h * h * H) by ring]
  norm_num at k q ⊢; linarith

theorem node_sound (hT : CosOK) {P : Pol} (hP : P.os.all Orb.ok = true) {D : ℕ} (hD : 0 < D) {b : Bx} (hx : b.x0.z < b.x1.z) (hy : b.y0.z < b.y1.z) (r : R4) (h : ℕ)
    {X : ℕ} {Q : Array Int64} (hc : col P X = some Q) (Y : ℕ) (hn : nodeOK b r (bigM b D) X Y (val P Q Y - errE P h) = true) : NodeR P D b r h (X / 65536, Y / 65536) := by
  have v := (abs_le.1 (val_Polr hT hP hc Y)).2
  have e := errE_ge P h
  have n := of_decide_eq_true hn
  set w := bilZ b r X Y with hw
  have hx' : (0:ℝ) < b.x1.z - b.x0.z := by have : (b.x0.z : ℝ) < b.x1.z := by exact_mod_cast hx
                                           linarith
  have hy' : (0:ℝ) < b.y1.z - b.y0.z := by have : (b.y0.z : ℝ) < b.y1.z := by exact_mod_cast hy
                                           linarith
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have b1 : bilR b r (X / 65536, Y / 65536) = w / ((b.x1.z - b.x0.z) * (b.y1.z - b.y0.z)) := by
    unfold bilR bil; dsimp only; rw [hw]; unfold bilZ; push_cast
    have := hx'.ne'; have := hy'.ne'
    field_simp; ring
  have n : ((17320508075 : ℝ) * w + |(w : ℝ)|) * 2 ^ 52 ≤ (val P Q Y - errE P h) * (10 ^ 6 * D * ((b.x1.z - b.x0.z) * (b.y1.z - b.y0.z))) := by
    have n : ((((17320508075 * w + w.natAbs) * 4503599627370496 : ℤ)) : ℝ) ≤ (((val P Q Y - errE P h) * bigM b D : ℤ) : ℝ) := by exact_mod_cast n
    unfold bigM at n; push_cast at n; norm_num at n ⊢; exact n
  have k : κ * w ≤ (17320508075 * w + |(w : ℝ)|) / 10 ^ 6 := by
    have a := (le_abs_self _).trans ((abs_mul (κ - 17320508075 / 10 ^ 6) (w : ℝ)).le.trans (mul_le_mul_of_nonneg_right κ_near (abs_nonneg _))); linarith
  have m : (0:ℝ) < (b.x1.z - b.x0.z) * (b.y1.z - b.y0.z) := mul_pos hx' hy'
  unfold NodeR; rw [b1]
  generalize ((b.x1.z : ℝ) - b.x0.z) * (b.y1.z - b.y0.z) = M at *
  have f : κ * (w / M) / D ≤ (val P Q Y - errE P h) / 2 ^ 52 := by
    rw [show κ * ((w : ℝ) / M) / D = κ * w / (M * D) by field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right k (by positivity : (0:ℝ) ≤ 2 ^ 52)
    refine this.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have e' := div_le_div_of_nonneg_right e (by positivity : (0:ℝ) ≤ 2 ^ 52)
  rw [mul_div_cancel_right₀ _ (by positivity)] at e'
  rw [sub_div] at f; linarith

/-- **a cell with four accepted nodes** -/
theorem cell_sound {P : Pol} {D : ℕ} {b : Bx} {r : R4} {h X Y : ℕ}
    (h1 : NodeR P D b r h (((X : ℕ) : ℝ) / 65536, ((Y : ℕ) : ℝ) / 65536)) (h2 : NodeR P D b r h (((X + 2 * h : ℕ) : ℝ) / 65536, ((Y : ℕ) : ℝ) / 65536))
    (h3 : NodeR P D b r h (((X : ℕ) : ℝ) / 65536, ((Y + h : ℕ) : ℝ) / 65536)) (h4 : NodeR P D b r h (((X + 2 * h : ℕ) : ℝ) / 65536, ((Y + h : ℕ) : ℝ) / 65536))
    (hh : 0 < h) {x : PQ} (x1 : (X : ℝ) ≤ 65536 * x.1) (x2 : 65536 * x.1 ≤ X + 2 * h) (y1 : (Y : ℝ) ≤ 65536 * x.2) (y2 : 65536 * x.2 ≤ Y + h) : κ * bilR b r x / D ≤ Polr P x := by
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  obtain ⟨s, hs⟩ : ∃ s, s = (65536 * x.1 - X) / (2 * h) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (65536 * x.2 - Y) / h := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) (by positivity)
  have t0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) (by positivity)
  have s1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; linarith
  have t1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; linarith
  have ex : x = ((X : ℝ) / 65536 + 2 * (h / 65536) * s, (Y : ℝ) / 65536 + h / 65536 * t) := by
    ext
    · dsimp only; rw [hs]; field_simp; ring
    · dsimp only; rw [ht]; field_simp; ring
  have i := (abs_le.1 (ip_Polr P (X / 65536) (Y / 65536) (h / 65536) s0 s1 t0 t1)).2
  rw [← ex] at i
  have e1 : ((X + 2 * h : ℕ) : ℝ) / 65536 = X / 65536 + 2 * (h / 65536) := by push_cast; ring
  have e2 : ((Y + h : ℕ) : ℝ) / 65536 = Y / 65536 + h / 65536 := by push_cast; ring
  rw [e1] at h2 h4; rw [e2] at h3 h4
  unfold NodeR at h1 h2 h3 h4
  have m := bil_mono s0 s1 t0 t1 h1 h2 h3 h4
  have l : ip (fun x => κ * bilR b r x / D) (X / 65536) (Y / 65536) (h / 65536) s t = κ * bilR b r x / D := by
    conv_rhs => rw [ex]
    unfold ip bilR bil; dsimp only; ring
  unfold ip at i l
  have b2 : ∀ a b c d e : ℝ, bil s t (a + e) (b + e) (c + e) (d + e) = bil s t a b c d + e := fun a b c d e => by unfold bil; ring
  rw [b2] at m; linarith

/-! ### Boxes -/
theorem mkBx_spec {x0 x1 y0 y1 : ℕ} {b : Bx} (h : mkBx x0 x1 y0 y1 = some b) : b.x0.z = x0 ∧ b.x1.z = x1 ∧ b.y0.z = y0 ∧ b.y1.z = y1 := by
  unfold mkBx at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, b', hb, c, hc, d, hd, e⟩ := h
  cases e
  exact ⟨I64.z_ofI? ha, I64.z_ofI? hb, I64.z_ofI? hc, I64.z_ofI? hd⟩

theorem cols_spec {P : Pol} {X0 d n i : ℕ} {q : Array Int64} (h : (cols P X0 d n)[i]?.join = some q) : col P (X0 + i * d) = some q := by
  unfold cols at h
  rw [Array.getElem?_ofFn] at h
  split_ifs at h
  · rwa [Option.join_some] at h
  · rw [Option.join_none] at h; exact absurd h (by simp)

/-- the cell of a point of an interval cut into `s` parts -/
theorem part {u : ℝ} {s : ℕ} (hs : 0 < s) (u0 : 0 ≤ u) (u1 : u ≤ s) : ∃ i < s, (i : ℝ) ≤ u ∧ u ≤ i + 1 := by
  rcases lt_or_ge ⌊u⌋₊ s with h | h
  · exact ⟨_, h, Nat.floor_le u0, (Nat.lt_floor_add_one u).le⟩
  · have : (s : ℝ) ≤ u := (Nat.le_floor_iff u0).1 h
    refine ⟨s - 1, by omega, ?_, ?_⟩ <;> rw [Nat.cast_sub hs] <;> push_cast <;> linarith

theorem box_sound (hT : CosOK) {P : Pol} (hP : P.os.all Orb.ok = true) {F : PQ → ℝ} {D : ℕ} (hD : 0 < D) {cv : Bx → Option R4} (hF : BoxOK F D cv) {h s a b : ℕ} (hh : 0 < h) (hs : 0 < s)
    (hc : boxOKc cv P D (errE P h) h s (cols P (2 * (h * s) * a) (2 * h) (s + 1)) a b = true) {x : PQ} (ht : tri x) (hx : 0 < x.1)
    (x1 : (2 * (h * s) * a : ℝ) ≤ 65536 * x.1) (x2 : 65536 * x.1 ≤ 2 * (h * s) * (a + 1)) (y1 : (h * s * b : ℝ) ≤ 65536 * x.2) (y2 : 65536 * x.2 ≤ h * s * (b + 1)) : F x ≤ Polr P x := by
  unfold boxOKc at hc
  split at hc
  · exact absurd hc (by simp)
  rename_i bx hb
  split at hc
  · exact absurd hc (by simp)
  rename_i r hr
  obtain ⟨b1, b2, b3, b4⟩ := mkBx_spec hb
  have hp : 0 < h * s := Nat.mul_pos hh hs
  have lx : bx.x0.z < bx.x1.z := by rw [b1, b2]; exact_mod_cast (Nat.mul_lt_mul_left (by omega : 0 < 2 * (h * s))).2 (Nat.lt_succ_self a)
  have ly : bx.y0.z < bx.y1.z := by rw [b3, b4]; exact_mod_cast (Nat.mul_lt_mul_left hp).2 (Nat.lt_succ_self b)
  have ne : x ≠ 0 := fun e => by rw [e] at hx; exact absurd hx (lt_irrefl _)
  refine (hF bx r hr lx ly x ⟨by rw [b1]; push_cast; exact x1, by rw [b2]; push_cast; exact x2, by rw [b3]; push_cast; exact y1, by rw [b4]; push_cast; exact y2⟩ ht ne).trans ?_
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  obtain ⟨i, hi, i1, i2⟩ := part (u := (65536 * x.1 - 2 * (h * s) * a) / (2 * h)) hs (div_nonneg (by linarith) (by positivity)) (by rw [div_le_iff₀ (by positivity)]; linarith)
  obtain ⟨j, hj, j1, j2⟩ := part (u := (65536 * x.2 - h * s * b) / h) hs (div_nonneg (by linarith) (by positivity)) (by rw [div_le_iff₀ (by positivity)]; linarith)
  rw [le_div_iff₀ (by positivity)] at i1 j1; rw [div_le_iff₀ (by positivity)] at i2 j2
  dsimp only at hc
  have nd : ∀ i ≤ s, ∀ j ≤ s, NodeR P D bx r h (((2 * (h * s) * a + i * (2 * h) : ℕ) : ℝ) / 65536, ((h * s * b + h * j : ℕ) : ℝ) / 65536) := fun i hi j hj => by
    have c := List.all_eq_true.1 hc i (List.mem_range.2 (by omega))
    split at c
    · exact absurd c (by simp)
    rename_i q hq
    exact node_sound hT hP hD lx ly r h (cols_spec hq) _ (List.all_eq_true.1 c j (List.mem_range.2 (by omega)))
  have n1 := nd i (by omega) j (by omega); have n2 := nd (i + 1) (by omega) j (by omega); have n3 := nd i (by omega) (j + 1) (by omega); have n4 := nd (i + 1) (by omega) (j + 1) (by omega)
  rw [show 2 * (h * s) * a + (i + 1) * (2 * h) = 2 * (h * s) * a + i * (2 * h) + 2 * h by ring] at n2 n4
  rw [show h * s * b + h * (j + 1) = h * s * b + h * j + h by ring] at n3 n4
  exact cell_sound n1 n2 n3 n4 hh (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)

theorem pall_iff {n : ℕ} {f : ℕ → Bool} (h : pall n f = true) : ∀ i < n, f i = true := fun i hi => by
  unfold pall at h; rw [List.all_map] at h
  exact List.all_eq_true.1 h i (List.mem_range.2 hi)

/-- **the points of the triangle over the slabs `a0 ≤ a < a0 + n`** -/
theorem slabs_sound (hT : CosOK) {P : Pol} (hP : P.os.all Orb.ok = true) {F : PQ → ℝ} {D : ℕ} (hD : 0 < D) {cv : Bx → Option R4} (hF : BoxOK F D cv) {h s a0 n : ℕ} (hh : 0 < h) (hs : 0 < s) (hn : 0 < n)
    (hc : slabs cv P D h s a0 n = true) {x : PQ} (ht : tri x) (hx : 0 < x.1) (x1 : (2 * (h * s) * a0 : ℝ) ≤ 65536 * x.1) (x2 : 65536 * x.1 ≤ 2 * (h * s) * (a0 + n)) : F x ≤ Polr P x := by
  have hp : (0:ℝ) < h * s := by exact_mod_cast Nat.mul_pos hh hs
  obtain ⟨i, hi, i1, i2⟩ := part (u := 65536 * x.1 / (2 * (h * s)) - a0) hn (by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith) (by rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith)
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)] at i1; rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)] at i2
  have y0 : 0 ≤ 65536 * x.2 / (h * s) := div_nonneg (by linarith [ht.1]) hp.le
  set b := ⌊65536 * x.2 / (h * s)⌋₊ with hb
  have b1 := Nat.floor_le y0; have b2 := (Nat.lt_floor_add_one (65536 * x.2 / (h * s))).le
  rw [← hb] at b1 b2
  rw [le_div_iff₀ hp] at b1; rw [div_le_iff₀ hp] at b2
  have hb3 : 3 * b ≤ 2 * (a0 + i + 1) := by
    have : (3 * b : ℝ) * (h * s) ≤ 2 * (a0 + i + 1) * (h * s) := by linarith [ht.2.1]
    exact_mod_cast le_of_mul_le_mul_right this hp
  have c := pall_iff hc i hi
  unfold slab at c; dsimp only at c
  exact box_sound hT hP hD hF hh hs (List.all_eq_true.1 c b (List.mem_range.2 (by omega))) ht hx (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by linarith)

/-! ### Cones -/
theorem ring_sound (hT : CosOK) {P : Pol} (hP : P.os.all Orb.ok = true) {F : PQ → ℝ} {D : ℕ} (hD : 0 < D) {cc : Bx → ℕ → Option R4} (hF : ConeOK F D cc) {i : ℕ} (hi4 : i < 4)
    (hc : ring cc P D i = true) {x : PQ} (ht : tri x) (hx : 0 < x.1) (x1 : (128 * i : ℝ) ≤ 65536 * x.1) (x2 : 65536 * x.1 ≤ 128 * (i + 1)) : F x ≤ Polr P x := by
  obtain ⟨k, hk, k1, k2⟩ := part (u := 768 * x.2 / x.1) (s := 256) (by norm_num) (div_nonneg (by linarith [ht.1]) hx.le) (by rw [div_le_iff₀ hx]; push_cast; linarith [ht.2.1])
  rw [le_div_iff₀ hx] at k1; rw [div_le_iff₀ hx] at k2
  have c := pall_iff hc k hk
  unfold cone at c
  split at c
  · exact absurd c (by simp)
  rename_i bx hb
  split at c
  · exact absurd c (by simp)
  rename_i r hr
  obtain ⟨b1, b2, b3, b4⟩ := mkBx_spec hb
  have lx : bx.x0.z < bx.x1.z := by rw [b1, b2]; push_cast; linarith
  have ly : bx.y0.z < bx.y1.z := by rw [b3, b4]; omega
  have ne : x ≠ 0 := fun e => by rw [e] at hx; exact absurd hx (lt_irrefl _)
  have hi4' : (i : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 hi4
  have hy1 : 65536 * x.2 ≤ (((128 * (i + 1) + 2) / 3 : ℕ) : ℝ) := by
    have q : 128 * (i + 1) ≤ 3 * ((128 * (i + 1) + 2) / 3) := by omega
    have q : (128 * ((i : ℝ) + 1)) ≤ 3 * (((128 * (i + 1) + 2) / 3 : ℕ) : ℝ) := by exact_mod_cast q
    linarith [ht.2.1]
  refine (hF bx k r hr lx ly x ⟨by rw [b1]; push_cast; exact x1, by rw [b2]; push_cast; exact x2, by rw [b3]; push_cast; linarith [ht.1], by rw [b4]; exact_mod_cast hy1⟩ ⟨k1, k2⟩ ht ne).trans ?_
  obtain ⟨p, hp, p1, p2⟩ := part (u := (65536 * x.1 - 128 * i) / 4) (s := 32) (by norm_num) (div_nonneg (by linarith) (by norm_num)) (by rw [div_le_iff₀ (by norm_num)]; push_cast; linarith)
  obtain ⟨q, hq, q1, q2⟩ := part (u := 65536 * x.2 / 2) (s := 86) (by norm_num) (div_nonneg (by linarith [ht.1]) (by norm_num)) (by rw [div_le_iff₀ (by norm_num)]; push_cast; linarith [ht.2.1])
  rw [le_div_iff₀ (by norm_num)] at p1 q1; rw [div_le_iff₀ (by norm_num)] at p2 q2
  have c := List.all_eq_true.1 (List.all_eq_true.1 c p (List.mem_range.2 hp)) q (List.mem_range.2 hq)
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  unfold coneCell at c; dsimp only at c
  rw [if_pos (by
    constructor
    · have : (k : ℝ) * (128 * i + 4 * p) ≤ 768 * (2 * q + 2) := by
        have := mul_le_mul_of_nonneg_left (by linarith : (128 * i + 4 * p : ℝ) ≤ 65536 * x.1) k0; linarith
      exact_mod_cast this
    · have : (768 : ℝ) * (2 * q) ≤ (k + 1) * (128 * i + 4 * p + 4) := by
        have := mul_le_mul_of_nonneg_left (by linarith : 65536 * x.1 ≤ (128 * i + 4 * p + 4 : ℝ)) (by linarith : (0:ℝ) ≤ k + 1); linarith
      exact_mod_cast this)] at c
  split at c
  · rename_i s0 s1 h0 h1
    simp only [Bool.and_eq_true] at c
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
    have e0 : col P (128 * i + 4 * p) = some s0 := by have := cols_spec h0; rwa [show 128 * i + p * 4 = 128 * i + 4 * p by ring] at this
    have e1 : col P (128 * i + 4 * p + 4) = some s1 := by have := cols_spec h1; rwa [show 128 * i + (p + 1) * 4 = 128 * i + 4 * p + 4 by ring] at this
    exact cell_sound (h := 2) (node_sound hT hP hD lx ly r 2 e0 _ c1) (node_sound hT hP hD lx ly r 2 e1 _ c3) (node_sound hT hP hD lx ly r 2 e0 _ c2) (node_sound hT hP hD lx ly r 2 e1 _ c4)
      (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  · exact absurd c (by simp)
end SigmaFifteen.FarR.OneB.Sm
