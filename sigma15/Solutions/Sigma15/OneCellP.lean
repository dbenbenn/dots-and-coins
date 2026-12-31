import Solutions.Sigma15.OneCellD
import Solutions.Sigma15.OneModM
import Solutions.Sigma15.OneLnsP
import Solutions.Sigma15.OneLineP
/-!
# The one-partner bound by arcs: what the assembly needs of a cell (`CellH`, `CellZ`) from parts A, B, C; tests for no arc
-/
set_option autoImplicit false
open MeasureTheory SigmaFourteen Finset
namespace SigmaFifteen.One
open SigmaFifteen SigmaFifteen.OneArc
noncomputable section
attribute [local irreducible] p50 c256 c512

theorem p50r : ((p50 : ℕ) : ℝ) = 2 ^ 50 := by norm_num [p50_eq]
theorem Pt_lt {y : PQ} (h : Pt y) : √(nsq y) < 1.15471 := by
  rw [Real.sqrt_lt' (by norm_num)]; exact h.2.2.trans (by norm_num)
theorem Pt_pos {y : PQ} (h : Pt y) (b : ℤ × ℤ) : 0 < nsq (lp b - y) := by
  rw [nsq_sub_comm]; exact Real.sqrt_pos.1 (cen h b).1
/-- no arc: the circle of radius `r` around `y`-`l` is too large or too small -/
theorem FN_far {r : ℝ} (hr : 0 < r) {b : ℤ × ℤ} {y : PQ} (h : Pt y)
    (hh : r + √(nsq y) ≤ √(nsq (lp b - y)) ∨ √(nsq (lp b - y)) + √(nsq y) ≤ r) : FN r b y = 0 := by
  rw [FN, hf_zero_of_far hr (Pt_pos h b) hh, mul_zero]

/-! ### `far` -/
theorem far_ok {rc a L1 L2 : ℕ} {b : ℤ × ℤ} (hl : lOf L1 L2 = lp b) (hf : far (mkCel rc a) (nsqL L1 L2) = true) {r : ℝ} (hr : 0 < r)
    (r0 : (rc : ℝ) - a ≤ 2 ^ 25 * r) (r1 : 2 ^ 25 * r ≤ rc + a) {y : PQ} (h : Pt y) : FN r b y = 0 := by
  have hm := Pt_lt h
  have t1 := sqrt_nsq_add_le (lp b - y) y
  have t2 := sqrt_nsq_add_le (lp b) (-y)
  rw [sub_add_cancel] at t1
  rw [← sub_eq_add_neg, show nsq (-y) = nsq y by simp [nsq]] at t2
  set D := √(nsq (lp b)) with hD
  have D0 : 0 ≤ D := Real.sqrt_nonneg _
  have D2 : ((nsqL L1 L2 * p50 : ℕ) : ℝ) = (2 ^ 25 * D) ^ 2 := by
    rw [Nat.cast_mul, nsqL_cast, p50r, hl, mul_pow, hD, Real.sq_sqrt (PartA1.nsq_nonneg _)]; ring
  unfold far mkCel at hf
  dsimp only at hf
  rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at hf
  generalize nsqL L1 L2 * p50 = M at hf D2
  refine FN_far hr h ?_
  rcases hf with hf | ⟨h1, hf⟩
  · left
    have hf : (((rc + a + 77500000) * (rc + a + 77500000) : ℕ) : ℝ) ≤ M := by exact_mod_cast hf
    rw [D2] at hf; push_cast at hf
    have : (rc : ℝ) + a + 77500000 ≤ 2 ^ 25 * D := by
      refine le_of_sq_le_sq ?_ (by positivity)
      linarith [sq ((rc : ℝ) + a + 77500000)]
    linarith
  · right
    have hf : (M : ℝ) ≤ (((rc - a - 77500000) * (rc - a - 77500000) : ℕ) : ℝ) := by exact_mod_cast hf
    have h1' : (77500000 : ℝ) + a ≤ rc := by exact_mod_cast h1
    rw [D2, Nat.sub_sub, Nat.cast_mul, Nat.cast_sub (by omega)] at hf; push_cast at hf
    have : 2 ^ 25 * D ≤ (rc : ℝ) - (a + 77500000) := by
      refine le_of_sq_le_sq ?_ (by linarith)
      linarith [sq ((rc : ℝ) - (a + 77500000))]
    linarith
where
  le_of_sq_le_sq {x z : ℝ} (h : x ^ 2 ≤ z ^ 2) (hz : 0 ≤ z) : x ≤ z := abs_le_of_sq_le_sq' h hz |>.2

/-! ### points well inside of the hexagon -/
theorem nsq_ge_four {b : ℤ × ℤ} (h : b ≠ 0) : 4 ≤ nsq (lp b) := by
  have : (4 : ℤ) ≤ (2 * b.1 + b.2) ^ 2 + 3 * b.2 ^ 2 := by
    by_contra hh
    push Not at hh
    have e : (2 * b.1 + b.2) ^ 2 + 3 * b.2 ^ 2 = 4 * (b.1 ^ 2 + b.1 * b.2 + b.2 ^ 2) := by ring
    have e1 : b.1 ^ 2 + b.1 * b.2 + b.2 ^ 2 ≤ 0 := by omega
    have b2 : b.2 = 0 := by have : b.2 ^ 2 ≤ 0 := by nlinarith [sq_nonneg (2 * b.1 + b.2)]
                            exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
    have b1 : b.1 = 0 := by rw [b2] at e1; exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    exact h (Prod.ext b1 b2)
  have : ((4 : ℤ) : ℝ) ≤ (2 * b.1 + b.2) ^ 2 + 3 * b.2 ^ 2 := by exact_mod_cast this
  simpa [nsq, lp, latPt] using this

/-- `4 (1 - λ) ≥ 2 |y| r + r²`: no arc for `l ≠ 0` -/
theorem strip_real {b : ℤ × ℤ} (hb : b ≠ 0) {y : PQ} (h : y ∈ HB) {lam r : ℝ} (hl : y.1 ≤ lam) (hr : 0 < r) (hs : (2.30942 + r) * r ≤ 4 * (1 - lam)) : FN r b y = 0 := by
  have hP := HB_Pt h
  have hm := Pt_lt hP
  obtain ⟨⟨p0, p1⟩, p2, p3⟩ := h
  have y0 : 0 < y.1 := by linarith
  have w0 : 0 ≤ y.2 / y.1 := by rw [mul_zero] at p2; positivity
  have w1 : 3 * (y.2 / y.1) ≤ 1 := by rw [← mul_div_assoc, div_le_one y0]; linarith
  have hH := hex_of (lam := 1) (w := y.2 / y.1) zero_le_one le_rfl w0 w1 b.1 b.2
  have e : ip y (lp b) = y.1 * ip ((1, 1 * (y.2 / y.1)) : PQ) (lp b) := by simp only [ip]; field_simp
  have h4 := nsq_ge_four hb
  have hD : nsq y + 4 * (1 - lam) ≤ nsq (lp b - y) := by
    rw [nsq_sub', show ip (lp b) y = ip y (lp b) by simp only [ip]; ring, e]
    have := mul_le_mul_of_nonneg_left hH y0.le
    have h5 : (4 : ℝ) * (1 - y.1) ≤ nsq (lp b) * (1 - y.1) := mul_le_mul_of_nonneg_right h4 (by linarith)
    linarith
  refine FN_far hr hP (Or.inl (Real.le_sqrt_of_sq_le (le_trans ?_ hD)))
  have m0 := Real.sqrt_nonneg (nsq y)
  have m2 := Real.sq_sqrt (PartA1.nsq_nonneg y)
  nlinarith [mul_le_mul_of_nonneg_right hm.le hr.le]

/-- the product in the tests, in real terms -/
theorem prod_real {rc a : ℕ} {r : ℝ} (hr : 0 < r) (r1 : 2 ^ 25 * r ≤ rc + a) : 2 ^ 50 * ((2.30942 + r) * r) ≤ ((77500000 + (rc + a) : ℕ) : ℝ) * ((rc + a : ℕ) : ℝ) := by
  have : (2 : ℝ) ^ 50 * ((2.30942 + r) * r) = (2 ^ 25 * 2.30942 + 2 ^ 25 * r) * (2 ^ 25 * r) := by ring
  rw [this]; push_cast
  exact mul_le_mul (by linarith) r1 (by positivity) (by positivity)

theorem strip_ok {rc a s : ℕ} (hs : stripOK (mkCel rc a) s = true) {r : ℝ} (hr : 0 < r) (r1 : 2 ^ 25 * r ≤ rc + a) {b : ℤ × ℤ} (hb : b ≠ 0) {y : PQ} (h : y ∈ HB)
    (hn : y ∉ SB s) : FN r b y = 0 := by
  unfold stripOK mkCel at hs
  dsimp only at hs
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hs
  rcases hs with rfl | hs
  · rw [SB_zero] at hn; exact absurd h hn
  have hy : y.1 ≤ 1 - 9 / 64 / 2 ^ s := by
    by_contra hh; push Not at hh
    exact hn ⟨⟨hh.le, h.1.2⟩, h.2⟩
  refine strip_real hb h hy hr ?_
  have k := prod_real hr r1
  rw [Nat.add_assoc] at hs
  have hs : ((77500000 + (rc + a) : ℕ) : ℝ) * ((rc + a : ℕ) : ℝ) * 2 ^ s ≤ 633318697598976 := by exact_mod_cast hs
  have p : (0 : ℝ) < 2 ^ s := by positivity
  have k2 := (mul_le_mul_of_nonneg_right k p.le).trans hs
  rw [show 4 * (1 - (1 - 9 / 64 / (2 : ℝ) ^ s)) = 9 / 16 / 2 ^ s by ring, le_div_iff₀ p]
  linarith

/-- the test of `recZ` -/
theorem lam_ok {rc a el lam : ℕ} (hs : (77500000 + (rc + a)) * (rc + a) + 67108864 * (lam + el) ≤ 2 * p50) {r : ℝ} (hr : 0 < r) (r1 : 2 ^ 25 * r ≤ rc + a)
    {b : ℤ × ℤ} (hb : b ≠ 0) {y : PQ} (h : y ∈ HB) (hy : |y.1 - lam / 2 ^ 25| ≤ (el : ℝ) / 2 ^ 25) : FN r b y = 0 := by
  have hy := (abs_le.1 hy).2
  refine strip_real hb h (lam := (lam + el) / 2 ^ 25) (by rw [add_div]; linarith) hr ?_
  have k := prod_real hr r1
  have hs : ((77500000 + (rc + a) : ℕ) : ℝ) * ((rc + a : ℕ) : ℝ) + 67108864 * (lam + el) ≤ 2 * 2 ^ 50 := by rw [← p50r]; exact_mod_cast hs
  have q := mul_pos (by linarith : 0 < 2.30942 + r) hr
  have e : (2 : ℝ) ^ 50 * (4 * (1 - (lam + el) / 2 ^ 25)) = 2 * (2 * 2 ^ 50 - 67108864 * (lam + el)) := by ring
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 50)
  rw [e]; nlinarith

/-! ### `empt` -/
theorem dist2_hi {n : Node} (hn : NodeOK n) (L1 L2 : ℕ) : 2 ^ 25 * √(nsq (lOf L1 L2 - n.cen)) ≤ (Nat.sqrt (dist2 n L1 L2 (nsqL L1 L2)) : ℝ) + 2 := by
  have e : 2 ^ 50 * nsq (lOf L1 L2 - n.cen) - 4 ≤ (dist2 n L1 L2 (nsqL L1 L2) : ℝ) := by
    unfold dist2
    refine le_trans ?_ (Nat.sub_le_cast _ _)
    push_cast [p50r, nsqL_cast]
    have := hn.m2_ge
    rw [nsq_sub']
    have q : (2 : ℝ) ^ 50 * nsq n.cen ≤ n.m2 + 4 := by rw [le_div_iff₀ (by positivity)] at this; linarith
    simp only [ip, Node.cen, lOf] at q ⊢
    linarith
  generalize dist2 n L1 L2 (nsqL L1 L2) = N at *
  have b := Nat.lt_succ_sqrt N
  have b : N + 1 ≤ (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := b
  have b : (N : ℝ) + 1 ≤ (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := by exact_mod_cast b
  have R0 : (0 : ℝ) ≤ Nat.sqrt N := Nat.cast_nonneg _
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (PartA1.nsq_nonneg _)]
  nlinarith
where
  Nat.sub_le_cast (x z : ℕ) : (x : ℝ) - z ≤ ((x - z : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]; exact_mod_cast (by omega : x ≤ x - z + z)

theorem cen_mem (n : Node) : n.cen ∈ n.box := by
  constructor
  · rw [sub_self, abs_zero]; positivity
  · rw [sub_self, sub_self, mul_zero, sub_zero, abs_zero]; positivity

theorem empt_ok {n : Node} (hn : NodeOK n) {rc a L1 L2 : ℕ} {b : ℤ × ℤ} (hl : lOf L1 L2 = lp b)
    (he : empt (mkCel rc a) (isq (dist2 n L1 L2 (nsqL L1 L2))) n.rho n.mh = true) {r : ℝ} (hr : 0 < r) (r0 : (rc : ℝ) - a ≤ 2 ^ 25 * r) (r1 : 2 ^ 25 * r ≤ rc + a)
    {y : PQ} (hy : y ∈ n.box) (h : Pt y) : FN r b y = 0 := by
  have m := hn.mh y hy
  have ρ := hn.rho y hy
  have t1 := sqrt_nsq_add_le (lp b - y) (y - n.cen)
  have t2 := sqrt_nsq_add_le (lp b - n.cen) (-(y - n.cen))
  rw [show lp b - y + (y - n.cen) = lp b - n.cen by abel] at t1
  rw [show lp b - n.cen + -(y - n.cen) = lp b - y by abel, show nsq (-(y - n.cen)) = nsq (y - n.cen) by simp only [nsq, Prod.fst_neg, Prod.snd_neg, neg_sq]] at t2
  have hi := dist2_hi hn L1 L2
  rw [hl] at hi
  refine FN_far hr h ?_
  unfold empt mkCel at he
  dsimp only at he
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at he
  rcases he with he | he
  · left
    have c0 : (n.lam : ℝ) / 2 ^ 25 ≤ √(nsq n.cen) := by
      apply Real.le_sqrt_of_sq_le
      unfold nsq; change n.cen.1 ^ 2 ≤ _; nlinarith [sq_nonneg n.cen.2]
    have c1 := c0.trans (hn.mh _ (cen_mem n))
    have c2 : n.lam ≤ n.mh := by
      have := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ 25)).1 c1
      exact_mod_cast this
    have big : 2 ^ 24 ≤ isq (dist2 n L1 L2 (nsqL L1 L2)) := by have := hn.lam_ge; omega
    have lo := (rad_ok hn (nsqL_cast L1 L2) big).lo
    rw [hl] at lo
    have he : (rc : ℝ) + a + n.mh + n.rho ≤ (isq (dist2 n L1 L2 (nsqL L1 L2)) : ℕ) := by exact_mod_cast he
    linarith
  · right
    rw [isq_ok] at he
    have he : (Nat.sqrt (dist2 n L1 L2 (nsqL L1 L2)) : ℝ) + 2 + n.rho + n.mh + a ≤ rc := by exact_mod_cast he
    linarith

/-! ### Models -/
theorem MdlOK.mono {M : Mdl} {S S' : Set PQ} {c : PQ} {x : ℝ → PQ → ℝ} (h : MdlOK M S c x) (hs : S' ⊆ S) : MdlOK M S' c x := by
  obtain ⟨t, g, f, a, b, k⟩ := h.ex
  exact ⟨t, g, f, a, b, fun ε hε p hp => k ε hε p (hs hp)⟩
theorem gone_ok {M : Mdl} {S : Set PQ} {c : PQ} {x : ℝ → PQ → ℝ} (h : MdlOK M S c x) (hg : 1073741824 + M.V + M.Q ≤ M.X) {ε : ℝ} (hε : ε ∈ I1) {p : PQ} (hp : p ∈ S) :
    1 ≤ x ε p := by
  obtain ⟨t, g, f, a, b, k⟩ := h.ex
  obtain ⟨k1, k2⟩ := k ε hε p hp
  have hg : (1073741824 : ℝ) + M.V + M.Q ≤ M.X := by exact_mod_cast hg
  linarith [(abs_le.1 k1).1, (abs_le.1 k2).1]
theorem loLine_z {T : Tab} {M : Mdl} {dc : ℕ} (h : (loLine T M dc).1 = 0) : (loLine T M dc).2 = 0 := by
  unfold loLine at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ <;> first | rfl | skip
  dsimp only at h ⊢; omega
theorem loLine_all {T : Tab} (hT : TabOK T) {M : Mdl} {S : Set PQ} {c : PQ} {x : ℝ → PQ → ℝ} (h : MdlOK M S c x) (dc : ℕ) :
    AffLo S c dc (fun ε p => arcU (x ε p)) (loLine T M dc).1 (sgn M.neg (loLine T M dc).2) ∧ (loLine T M dc).2 ≤ (loLine T M dc).1 := by
  by_cases h0 : (loLine T M dc).1 = 0
  · rw [loLine_z h0, h0]
    exact pl_const (S := S) (c := c) (dc := dc) (k := 0) (fun ε _ p _ => by rw [Nat.cast_zero]; exact arcU_nn _) M.neg
  · exact loLine_ok hT h dc h0
theorem arcU_half {x : ℝ} (h : 0 ≤ x) : arcU x ≤ ha / 2 := by
  unfold arcU
  have := Real.arccos_le_pi_div_two.2 h
  have : Real.arccos x / Real.pi ≤ 1 / 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith
  linarith [mul_le_mul_of_nonneg_left this ha_pos.le]
theorem meas_dirw : Measurable dirw := by
  unfold dirw; fun_prop

theorem rOf_bd {rc a : ℕ} {ε : ℝ} (hε : ε ∈ I1) : (rc : ℝ) - a ≤ 2 ^ 25 * rOf rc a ε ∧ 2 ^ 25 * rOf rc a ε ≤ rc + a := by
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have e : 2 ^ 25 * rOf rc a ε = rc + a * ε := by unfold rOf; ring
  rw [e]; constructor <;> nlinarith [hε.1, hε.2]
theorem lat_le {i j : ℕ} (hi : i < 73) (hj : j < 73) : 148 ≤ (lat i j).1 ∧ (lat i j).1 ≤ 364 ∧ (lat i j).2 ≤ 292 := by
  rw [lat_eq]; dsimp only; omega

/-! ### The cells -/
theorem hypN {P : Par} (hT : TabOK P.T) {rc a : ℕ} (hc : CellOK rc a) (hC : P.C = mkCel rc a) {L1 L2 : ℕ} (h1 : L1 ≤ 512) (h2 : L2 ≤ 512) {b : ℤ × ℤ} (hl : lOf L1 L2 = lp b)
    (hf : far (mkCel rc a) (nsqL L1 L2) = false) : HypN P L1 L2 (nsqL L1 L2) fun ε y => FN (rOf rc a ε) b y := by
  have hr := fun ε (hε : ε ∈ I1) => rOf_pos hc.h8 hc.a0 hε
  have hm := fun n (hn : NodeOK n) => (model_ok hn hc h1 h2 hl hf)
  rw [hl] at hm
  refine ⟨bdN _ _, fun n hn he ε hε y hy h => ?_, fun n hn _ => ?_, fun n hn _ => ?_⟩
  · rw [hC] at he
    exact empt_ok hn hl he (hr ε hε) (rOf_bd hε).1 (rOf_bd hε).2 hy h
  · rw [hC, isq_ok]
    intro M hg ε hε y hy h
    exact FN_zero (gone_ok (hm n hn) hg hε hy)
  · rw [hC, isq_ok]
    exact upLine_ok hT ((hm n hn).mono Set.inter_subset_left) (fun ε hε y hy => (xf_pos hy.2 (hr ε hε) b).le) n.dc

theorem hypL {P : Par} (hT : TabOK P.T) {rc a : ℕ} (hc : CellOK rc a) (hC : P.C = mkCel rc a) {L1 L2 L1' L2' p m q : ℕ} (h1 : L1 ≤ 512) (h2 : L2 ≤ 512) (h1' : L1' ≤ 512) (h2' : L2' ≤ 512)
    {b b' : ℤ × ℤ} (hl : lOf L1 L2 = lp b) (hl' : lOf L1' L2' = lp b') (hab : lOf L1' L2' = lOf L1 L2 + ((p : ℝ) - m, (q : ℝ))) (hδ : p + m + q ≤ 2)
    (hδ4 : ((p : ℝ) - m) ^ 2 + 3 * (q : ℝ) ^ 2 = 4) (hf : far (mkCel rc a) (nsqL L1 L2) = false) (hf' : far (mkCel rc a) (nsqL L1' L2') = false) :
    HypL P L1 L2 (nsqL L1 L2) L1' L2' (nsqL L1' L2') p m q fun ε y => ovU (rOf rc a ε) b b' y := by
  refine ⟨bdL _ _ _, fun n hn _ _ => ?_⟩
  rw [hC]
  refine lens_ok hT hn hl.symm hl'.symm hab hδ hδ4 (nsqL_cast _ _) (nsqL_cast _ _) (fun ε hε => rOf_pos hc.h8 hc.a0 hε) ?_ ?_
  · rw [isq_ok]; exact (model_ok hn hc h1 h2 hl hf).mono Set.inter_subset_left
  · rw [isq_ok]; exact (model_ok hn hc h1' h2' hl' hf').mono Set.inter_subset_left

theorem hypM {P : ParM} (hT : TabOK P.T) {rc a : ℕ} (hc : CellOK rc a) (hC : P.C = mkCel rc a) {L1 L2 : ℕ} (h1 : L1 ≤ 512) (h2 : L2 ≤ 512) {b : ℤ × ℤ} (hl : lOf L1 L2 = lp b)
    (hfa : far (mkCel rc a) (nsqL L1 L2) = false) : HypM P L1 L2 (nsqL L1 L2) fun ε p => ha * hf (rOf rc a ε) (lp b) (dirw p.1) := by
  refine ⟨⟨fun ε => ?_, fun ε y => mul_nonneg ha_pos.le (hf_mem _ _ _).1, ha, fun ε y => mul_le_of_le_one_right ha_pos.le (hf_mem _ _ _).2⟩, fun n hn _ => ?_⟩
  · exact ((meas_hf (rOf rc a ε) (lp b)).comp (meas_dirw.comp (measurable_snd.div measurable_fst))).const_mul _
  · dsimp only
    rw [hC, isq_ok]
    have := modelM_ok hn hc h1 h2 hl hfa
    rw [hl] at this
    exact loLine_all hT this n.dc

/-- **A cell that does not begin at 0** -/
theorem cellH_ok {E : Env} {rc a : ℕ} (hT : TabOK E.T) (hc : CellOK rc a) (hs : stripOK (mkCel rc a) E.s = true) : CellH E rc a where
  strip := fun ε hε b hb y hy hn => strip_ok hs (rOf_pos hc.h8 hc.a0 hε) (rOf_bd hε).2 hb hy hn
  far := fun i hi j hj hf ε hε y h => far_ok (lOf_lat i j) hf (rOf_pos hc.h8 hc.a0 hε) (rOf_bd hε).1 (rOf_bd hε).2 h
  N := fun P e1 e2 i hi j hj => by
    intro l hf
    obtain ⟨-, l1, l2⟩ := lat_le hi hj
    rw [e2] at hf
    exact hypN (by rw [e1]; exact hT) hc e2 (l1.trans (by norm_num)) (l2.trans (by norm_num)) (lOf_lat i j) hf
  L := fun P e1 e2 i hi j hj p m q dd hd hf hf' => by
    obtain ⟨l0, l1, l2⟩ := lat_le hi hj
    rw [e2] at hf hf'
    have hab : lOf ((lat i j).1 + p - m) ((lat i j).2 + q) = lOf (lat i j).1 (lat i j).2 + ((p : ℝ) - m, (q : ℝ)) := by
      have : m ≤ (lat i j).1 + p := by
        simp only [dN3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hd
        omega
      unfold lOf; rw [Nat.cast_sub this]; push_cast
      refine Prod.ext ?_ ?_ <;> simp <;> ring
    have hl' : lOf ((lat i j).1 + p - m) ((lat i j).2 + q) = lp (ix i j + dd) := by
      rw [hab, lOf_lat]
      simp only [dN3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hd
      rcases hd with ⟨⟨rfl, rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl, rfl⟩, rfl⟩ <;> unfold lp latPt <;> refine Prod.ext ?_ ?_ <;> simp <;> ring
    have hδ : p + m + q ≤ 2 ∧ ((p : ℝ) - m) ^ 2 + 3 * (q : ℝ) ^ 2 = 4 := by
      simp only [dN3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hd
      rcases hd with ⟨⟨rfl, rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl, rfl⟩, rfl⟩ <;> norm_num
    exact hypL (by rw [e1]; exact hT) hc e2 (by omega) (by omega) (by omega) (by omega) (lOf_lat i j) hl' hab hδ.1 hδ.2 hf hf'
  M := fun P e1 e2 i hi j hj => by
    intro l hf
    obtain ⟨-, l1, l2⟩ := lat_le hi hj
    rw [e2] at hf
    exact hypM (by rw [e1]; exact hT) hc e2 (l1.trans (by norm_num)) (l2.trans (by norm_num)) (lOf_lat i j) hf

/-- the test of the recursion from 0, on the sector -/
theorem emptZ_ok {n : Node} (hn : NodeOK n) {rc L1 L2 : ℕ} {b : ℤ × ℤ} (hl : lOf L1 L2 = lp b) (h0 : nsqL L1 L2 ≠ 0 → b ≠ 0)
    (he : (empt (mkCel rc rc) (isq (dist2 n L1 L2 (nsqL L1 L2))) n.rho n.mh ||
      (nsqL L1 L2 ≠ 0 && (77500000 + (rc + rc)) * (rc + rc) + 67108864 * (n.lam + n.el) ≤ 2 * p50)) = true) {r : ℝ} (hr : 0 < r) (r1 : 2 ^ 25 * r ≤ rc + rc)
    {y : PQ} (hy : y ∈ n.box) (h : y ∈ HB) : FN r b y = 0 := by
  rw [Bool.or_eq_true] at he
  rcases he with he | he
  · exact empt_ok hn hl he hr (by rw [sub_self]; positivity) r1 hy (HB_Pt h)
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at he
    exact lam_ok he.2 hr r1 (h0 he.1) h hy.1

/-- **The cell from 0**, for a fixed distance `r` in it -/
theorem cellZ_ok {E : Env} {rc : ℕ} (hs : stripOK (mkCel rc rc) E.s = true) {r : ℝ} (hr : 0 < r) (r1 : 2 ^ 25 * r ≤ rc + rc) : CellZ E rc r where
  strip := fun ε hε b hb y hy hn => strip_ok hs hr r1 hb hy hn
  far := fun i hi j hj hf ε hε y h => far_ok (lOf_lat i j) hf hr (by rw [sub_self]; positivity) r1 h
  Z := fun P e1 e2 i hi j hj => by
    intro l hf
    refine ⟨bdN _ _, fun ε hε y h => arcU_half (xf_pos h hr _).le, fun n hn he ε hε y hy h => ?_⟩
    rw [e2] at he
    exact emptZ_ok hn (lOf_lat i j) (fun h1 h2 => h1 (nl_zero.2 h2)) he hr r1 hy h
end
end SigmaFifteen.One
