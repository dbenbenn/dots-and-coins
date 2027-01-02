import Solutions.Sigma15R.PrJ
/-! # Pairs: soundness of the tests of discs (`rhoU`, `badAt`, `side`, `sideAll`, `never`) and the rule of bad pieces -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Pair
open MeasureTheory TM
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
variable {t : Fin 4 → ℝ}

/-! small facts on the numbers -/
theorem le_zR {n m : ℕ} {x : I64 n} {y : I64 m} (h : x.v ≤ y.v) : (x.z : ℝ) ≤ y.z := by exact_mod_cast Int64.le_iff_toInt_le.1 h
theorem nn_zR {n : ℕ} {x : I64 n} (h : 0 ≤ x.v) : (0 : ℝ) ≤ x.z := by
  have : (0 : ℤ) ≤ x.z := Int64.le_iff_toInt_le.1 h
  exact_mod_cast this
theorem np_zR {n : ℕ} {x : I64 n} (h : x.v ≤ 0) : (x.z : ℝ) ≤ 0 := by
  have : x.z ≤ (0 : ℤ) := Int64.le_iff_toInt_le.1 h
  exact_mod_cast this
theorem neg_zR {n : ℕ} {x : I64 n} (h : x.v < 0) : (x.z : ℝ) < 0 := by
  have : x.z < (0 : ℤ) := Int64.lt_iff_toInt_lt.1 h
  exact_mod_cast this
theorem TM.Mem.nn {T : TM} {f : ℝ} (h : Mem T t f) (ht : Cube t) (ho : T.ok = true) (k : 0 ≤ T.lo.v) : 0 ≤ f := by
  have a := h.lo_le ht ho; have b := nn_zR k
  by_contra c; push Not at c; linarith
theorem TM.Mem.np {T : TM} {f : ℝ} (h : Mem T t f) (ht : Cube t) (ho : T.ok = true) (k : T.hi.v ≤ 0) : f ≤ 0 := by
  have a := h.le_hi ht ho; have b := np_zR k
  by_contra c; push Not at c; linarith
theorem abs_uR (u : Pos) : |uR u| ≤ 1 := by
  have h := u.z_le
  have h1 : u.z ≤ 67108864 := by unfold SS at h; omega
  have h2 : -67108864 ≤ u.z := by unfold SS at h; omega
  have h1 : (u.z : ℝ) ≤ 67108864 := by exact_mod_cast h1
  have h2 : (-67108864 : ℝ) ≤ u.z := by exact_mod_cast h2
  unfold uR; rw [abs_le]; constructor
  · rw [le_div_iff₀ (by positivity)]; norm_num; linarith
  · rw [div_le_iff₀ (by positivity)]; norm_num; linarith
theorem lineOK_spec {K1 K2 : Pos} (h : lineOK K1 K2 = true) : uR K1 ^ 2 + 3 * uR K2 ^ 2 ≤ 1 := by
  unfold lineOK at h; rw [decide_eq_true_iff, Int64.le_iff_toInt_le] at h
  have e : (4503599627370496 : Int64).toInt = 4503599627370496 := by decide
  have o : (⟨3, by decide⟩ : I64 3).z = 3 := by decide
  rw [e] at h
  change (((K1.mul K1).add ((K2.mul K2).mul (⟨3, by decide⟩ : I64 3))).z : ℤ) ≤ _ at h
  simp only [z_add, z_mul, o] at h
  have h : (K1.z : ℝ) * K1.z + K2.z * K2.z * 3 ≤ 4503599627370496 := by exact_mod_cast h
  have e : uR K1 ^ 2 + 3 * uR K2 ^ 2 = ((K1.z : ℝ) * K1.z + K2.z * K2.z * 3) / 4503599627370496 := by unfold uR; ring
  rw [e, div_le_one (by norm_num)]; exact h
theorem z_w3 (u : Pos) : (w3 u).z = 13510798882111488 + u.z * u.z := by
  have o : (⟨13510798882111488, by decide⟩ : I64 13510798882111488).z = 13510798882111488 := by decide
  unfold w3; rw [z_add, z_mul, o]
theorem ww_uR (u : Pos) : ww (uR u) = ((w3 u).z : ℝ) / 13510798882111488 := by
  rw [z_w3]; unfold ww uR; push_cast; ring

theorem rhoU_le (u : Pos) : rho (uR u) ≤ ((rhoU u).z : ℝ) / 2 ^ 26 := by
  have big : rho (uR u) ≤ (((⟨134217728, by decide⟩ : I64 134217728).z : ℤ) : ℝ) / 2 ^ 26 := by
    have o : (⟨134217728, by decide⟩ : I64 134217728).z = 134217728 := by decide
    rw [o]
    push_cast
    refine (abs_le_of_sq_le_sq' (b := (134217728 : ℝ) / 2 ^ 26) ?_ (by norm_num)).2
    have := (sq_le_one_iff_abs_le_one _).2 (abs_uR u)
    rw [rho_sq]; unfold ww; norm_num; linarith
  have key : ∀ R : I64 134217728, 0 ≤ R.v → (w3 u).v ≤ ((R.mul R).mul (⟨3, by decide⟩ : I64 3)).v → rho (uR u) ≤ (R.z : ℝ) / 2 ^ 26 := fun R h k => by
    have n := nn_zR h
    have k := le_zR k
    have o : (⟨3, by decide⟩ : I64 3).z = 3 := by decide
    rw [z_mul, z_mul, o] at k; push_cast at k
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [rho_sq, ww_uR, div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [k]
  unfold rhoU; simp only []
  split
  · rename_i h
    split
    · rename_i k; exact key _ h.1 k
    · exact big
  · exact big

theorem badAt_spec (ht : Cube t) {d : Act} {N a b : ℝ} (hd : ActM d t N a b) {p : Pos} (h : badAt d p = true) : FF N a b (uR p) < 0 := by
  unfold badAt at h; simp only [Bool.and_eq_true, decide_eq_true_iff] at h
  have m := ((hd.hN.mulk ht 26 ((rhoU p).wk 2147483648) (by decide)).sub hd.ha).sub (hd.hb.mulk ht 26 (p.wk 2147483648) (by decide))
  have k := (m.le_hi ht h.1).trans_lt (neg_zR h.2)
  rw [z_wk, z_wk] at k
  have r := mul_le_mul_of_nonneg_right (rhoU_le p) hd.n0
  change 2 ^ 26 * (N * (((rhoU p).z : ℝ) / 2 ^ 26) - a - b * uR p) < 0 at k
  unfold FF
  have k : N * (((rhoU p).z : ℝ) / 2 ^ 26) - a - b * uR p < 0 := by
    by_contra c; push Not at c; linarith
  linarith

theorem side_spec (ht : Cube t) {d : Act} {N a b : ℝ} (hd : ActM d t N a b) {T : TM} {τ : ℝ} (hT : Mem T t τ) {r : Bool} (h : (side d T r).ok = true) (u : ℝ) :
    (r = true → τ ≤ u → 0 ≤ FF N a b u) ∧ (r = false → u ≤ τ → 0 ≤ FF N a b u) := by
  unfold side at h; simp only [Bool.and_eq_true] at h
  generalize ps _ = K1 at h
  generalize ps _ = K2 at h
  obtain ⟨⟨⟨⟨hl, so⟩, fo⟩, hs⟩, hf⟩ := h
  have ms := (hd.hN.mulk ht 26 (K2.wk 2147483648) (by decide)).sub hd.hb
  have mf := ((hd.hN.mulk ht 26 (K1.wk 2147483648) (by decide)).sub hd.ha).add (ms.mul ht hT)
  have f0 := mf.nn ht fo (of_decide_eq_true hf)
  rw [z_wk, z_wk] at f0
  have f0 : 0 ≤ uR K1 * N - a + (uR K2 * N - b) * τ := by unfold uR; linarith
  have l := lineOK_spec hl
  constructor
  · rintro rfl hu
    rw [if_pos rfl] at hs
    have s0 := ms.nn ht so (of_decide_eq_true hs)
    rw [z_wk] at s0
    exact good_right hd.n0 l f0 (by unfold uR; linarith) hu
  · rintro rfl hu
    rw [if_neg (by decide)] at hs
    have s0 := ms.np ht so (of_decide_eq_true hs)
    rw [z_wk] at s0
    exact good_left hd.n0 l f0 (by unfold uR; linarith) hu

theorem sideAll_spec {A : Array Act} {T : TM} {r : Bool} {m : Float} {n : ℕ} (h : (sideAll A T r m n).ok = true) {i : ℕ} (hi : i < n) (hc : A[i]!.cut = true)
    (hl : lefty A[i]! m = r) : (side A[i]! T r).ok = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold sideAll at h; simp only [] at h
    by_cases e : i = n
    · subst e
      rw [if_pos (by rw [hc, hl]; simp)] at h
      by_contra c
      rw [if_neg c] at h; cases h
    · refine ih ?_ (by omega)
      split at h
      · split at h
        · exact h
        · cases h
      · exact h

theorem goodI_spec (ht : Cube t) {N a b : TM} {n α β : ℝ} (hN : Mem N t n) (ha : Mem a t α) (hb : Mem b t β) (hn : 0 ≤ n) {K1 K2 : Pos} (k1 : 0 ≤ K1.z) (k2 : 0 ≤ K2.z)
    (h : goodI N a b K1 K2 = true) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ FF n α β u := by
  unfold goodI at h; simp only [Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨⟨⟨⟨⟨hl, oN⟩, oa⟩, ob⟩, h0⟩, h1⟩ := h
  have h0 := le_zR h0; have h1 := le_zR h1
  have o : S1.z = 67108864 := by decide
  simp only [z_mul, z_add, o] at h0 h1; push_cast at h0 h1
  have lN := hN.lo_le ht oN; have la := ha.le_hi ht oa; have lb := hb.le_hi ht ob
  have k1 : (0 : ℝ) ≤ K1.z := by exact_mod_cast k1
  have k2 : (0 : ℝ) ≤ K2.z := by exact_mod_cast k2
  have m0 := mul_le_mul_of_nonneg_left lN k1
  have m1 := mul_le_mul_of_nonneg_left lN (add_nonneg k1 k2)
  norm_num at lN la lb m0 m1
  refine good_all hn (lineOK_spec hl) ?_ ?_ hu
  · unfold uR; norm_num; linarith
  · unfold uR; norm_num; linarith
theorem goodAll_spec (ht : Cube t) {N a b : TM} {n α β : ℝ} (hN : Mem N t n) (ha : Mem a t α) (hb : Mem b t β) (hn : 0 ≤ n) {v : Float}
    (h : goodAll N a b v = true) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ FF n α β u := by
  unfold goodAll at h; simp only [Bool.and_eq_true] at h
  generalize ps _ = K1 at h
  generalize ps _ = K2 at h
  obtain ⟨⟨⟨⟨hl, fo⟩, go⟩, hf⟩, hg⟩ := h
  have mf := (hN.mulk ht 26 (K1.wk 2147483648) (by decide)).sub ha
  have mg := mf.add ((hN.mulk ht 26 (K2.wk 2147483648) (by decide)).sub hb)
  have f0 := mf.nn ht fo (of_decide_eq_true hf)
  have g0 := mg.nn ht go (of_decide_eq_true hg)
  rw [z_wk] at f0; rw [z_wk, z_wk] at g0
  exact good_all hn (lineOK_spec hl) (by unfold uR; linarith) (by unfold uR; linarith) hu
/-- a disc whose center has distance at least 2 -/
theorem good_far {n α β u : ℝ} (h4 : 4 ≤ n) (hab : (α + u * β) ^ 2 ≤ 4 * n * ww u) : 0 ≤ FF n α β u := by
  have r := rho_pos u
  have : α + u * β ≤ rho u * n := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, rho_sq]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ n)) (ww_pos u).le
    linarith
  unfold FF; linarith

/-- `hab`: the disc has `N = |c|²` and `a + u b = 2 c · (direction)`; it is used only where `N ≥ 4` -/
theorem never_spec (ht : Cube t) {N a b : TM} {n α β : ℝ} (hN : Mem N t n) (ha : Mem a t α) (hb : Mem b t β) (hn : 0 ≤ n) (hab : ∀ u, (α + u * β) ^ 2 ≤ 4 * n * ww u)
    (h : never N a b = true) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ FF n α β u := by
  unfold never at h; rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · rw [Bool.and_eq_true, decide_eq_true_iff, Int64.le_iff_toInt_le] at h
    have e : (268435456 : Int64).toInt = 268435456 := by decide
    have k := h.2; rw [e] at k
    have k : (268435456 : ℝ) ≤ N.lo.z := by exact_mod_cast k
    have l := hN.lo_le ht h.1
    norm_num at l
    exact good_far (by linarith) (hab u)
  · simp only [Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨⟨⟨oa, ob⟩, h0⟩, h1⟩ := h
    have a0 := ha.np ht oa h0
    have h1 := np_zR h1; rw [z_add] at h1; push_cast at h1
    have la := ha.le_hi ht oa; have lb := hb.le_hi ht ob
    norm_num at la lb
    have s : α + β ≤ 0 := by linarith
    have := mul_nonneg (rho_pos u).le hn
    unfold FF
    nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (neg_nonneg.2 a0), mul_nonneg hu.1 (neg_nonneg.2 s)]
  · exact goodI_spec ht hN ha hb hn (by decide) (by decide) h hu
  · rw [Bool.and_eq_true] at h
    exact goodAll_spec ht hN ha hb hn h.2 hu

/-- **the rule of bad pieces**: a disc that cuts at both ends cuts in between (convexity), and there `J = 0` -/
theorem zero_rule {J : ℝ → ℝ} (ht : Cube t) (hJ : IntervalIntegrable J volume 0 1) {d : Act} {N a b : ℝ} (hd : ActM d t N a b)
    (hz : ∀ u, FF N a b u < 0 → J u = 0) {p q : Pos} {R : TM} (h0 : PI J t p R) (hpq : p.v < q.v) (hp : badAt d p = true) (hq : badAt d q = true) : PI J t q R := by
  have l := (uR_lt hpq).le
  have q1 := uR_le_one q
  have bp := badAt_spec ht hd hp; have bq := badAt_spec ht hd hq
  have z : ∫ u in uR p..uR q, J u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
    · simp
    · rw [Set.uIcc_of_le l] at hu
      exact hz u ((FF_max hd.n0 hu.1 hu.2).trans_lt (max_lt bp bq))
  have i1 : IntervalIntegrable J volume 0 (uR p) := hJ.mono_set (by
    rw [Set.uIcc_of_le h0.1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc le_rfl (l.trans q1))
  have i2 : IntervalIntegrable J volume (uR p) (uR q) := hJ.mono_set (by
    rw [Set.uIcc_of_le l, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc h0.1 q1)
  refine ⟨h0.1.trans l, fun ho => ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, z, add_zero]
  exact h0.2 ho
end SigmaFifteen.FarR.Pair
