import Solutions.Sigma15.NumTab1
import Solutions.Sigma15.NumTab3
/-!
# The integer checker: the table of cosines, boxes, the law of a region

`reg_law` (uniform coordinates of a full region) is in `NumTab1`.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Rule Arcs

/-- directions `uc - uh, …, uc + uh` in table angles, squared distances `la / ld` to `lb / ld` -/
noncomputable def regN (uc uh la lb ld : ℕ) : Reg := ⟨2 * Real.pi * ((uc : ℝ) - uh) / NA, 2 * Real.pi * ((uc : ℝ) + uh) / NA, (la : ℝ) / ld, (lb : ℝ) / ld⟩

/-- the check of a region with rational data (kernel) -/
def regChk (tab uc uh la lb ld : ℕ) : Bool :=
  Nat.ble 1 uh && Nat.ble uh uc && Nat.ble (uc +' uh) 256 && Nat.ble ld la && Nat.ble (la +' 1) lb && Nat.ble (3 *' lb +' 1) (4 *' ld) &&
    (fun x => Nat.ble (lb *' (x *' x)) (ld *' 72057594037927936)) ((entry tab (uc -' uh)) %' 1073741824 +' 1 -' 268435456)

/-- `a` is the packed polynomial with the coefficients `p - n` -/
def repC (a p n : ℕ) : Bool := Nat.blt a PM && Nat.beq ((a +' n) %' PM) (p %' PM)
/-- the packed coefficients at `1, x, y, x², x y, y²` -/
def pk (b x y xx xy yy : ℕ) : ℕ := b +' x <<' 1120 +' y <<' 1280 +' xx <<' 2240 +' xy <<' 2400 +' yy <<' 2560
/-- `2 ^ 29` -/
def le29 (a : ℕ) : Bool := Nat.ble a 536870912
/-- the distance: `q0 + q1 y - Q2 y²`, error `e` -/
def boxQ (q0 q1 Q2 e la lb ld : ℕ) : Bool :=
  Nat.ble (q1 +' Q2) q0 &&
  Nat.ble (adist (2 *' ld *' (q0 *' q0)) ((la +' lb) *' 72057594037927936) +' adist (4 *' ld *' (q0 *' q1)) ((lb -' la) *' 72057594037927936) +'
      2 *' ld *' (adist (q1 *' q1) (2 *' q0 *' Q2) +' 2 *' q1 *' Q2 +' Q2 *' Q2))
    (e *' (2 *' ld *' (q0 -' (q1 +' Q2) +' 268435456)))
/-- `2 ^ 57`, `2 ^ 85` -/
def D57 : ℕ := 144115188075855872
def D85 : ℕ := 38685626227668133590597632
/-- sum of the absolute coefficients of `(q0 + q1 y - Q2 y²) (c D ∓ d L x - c M x²)` minus the polynomial with the absolute coefficients `z` -/
def devS (q0 q1 Q2 c d L M z0 z1 z2 z3 z4 z5 : ℕ) : ℕ :=
  adist (q0 *' c *' D57) (D85 *' z0) +' adist (q0 *' d *' L) (D85 *' z1) +' adist (q1 *' c *' D57) (D85 *' z2) +' adist (q0 *' c *' M) (D85 *' z3) +'
    adist (q1 *' d *' L) (D85 *' z4) +' adist (Q2 *' c *' D57) (D85 *' z5) +' Q2 *' d *' L +' q1 *' c *' M +' Q2 *' c *' M
/-- the point, `th` the half width of the directions -/
def boxP (q0 q1 Q2 c s th e eY x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : ℕ) : Bool :=
  (fun L M => (fun T E R I => Nat.ble T (D85 *' eY) && Nat.ble (R *' R +' I *' I) (E *' E))
      (D85 *' e +' (q0 +' q1) *' (3 *' D57 +' (M *' th /' 3 +' 1) +' (M *' M /' 2147483648 +' 1)))
      (D85 *' eY -' (D85 *' e +' (q0 +' q1) *' (3 *' D57 +' (M *' th /' 3 +' 1) +' (M *' M /' 2147483648 +' 1))))
      (devS q0 q1 Q2 c s L M x0 x1 x2 x3 x4 x5) (devS q0 q1 Q2 s c L M y0 y1 y2 y3 y4 y5))
    (536870912 *' th) (th *' th)
/-- a box with given coefficients (absolute values), table entry and half width -/
def boxC (b : Box) (uh la lb ld c s th q0 q1 Q2 x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : ℕ) : Bool :=
  repC b.Yx (pk x0 0 x2 0 0 0) (pk 0 x1 0 x3 x4 x5) && repC b.Yy (pk y0 y1 y2 0 y4 0) (pk 0 0 0 y3 0 y5) && repC b.Q (pk q0 0 q1 0 0 0) (pk 0 0 0 0 0 Q2) &&
  repC b.NYx (pk 0 x1 0 x3 x4 x5) (pk x0 0 x2 0 0 0) && repC b.NYy (pk 0 0 0 y3 0 y5) (pk y0 y1 y2 0 y4 0) &&
  le29 x0 && le29 x1 && le29 x2 && le29 x3 && le29 x4 && le29 x5 && le29 y0 && le29 y1 && le29 y2 && le29 y3 && le29 y4 && le29 y5 && le29 q0 && le29 q1 && le29 Q2 &&
  Nat.ble (x1 +' x2 +' (y1 +' y2)) b.a1 && Nat.ble (x3 +' x4 +' x5 +' (y3 +' y4 +' y5)) b.a2 && Nat.ble Q2 b.q2 &&
  Nat.ble b.a1 134217728 && Nat.ble b.a2 67108864 && Nat.ble b.eY 16777216 && Nat.ble b.q2 67108864 && Nat.ble b.eq 16777216 &&
  Nat.ble th 67108864 && Nat.ble (adist (uh *' STEP) (th *' 4096)) 2048 &&
  boxQ q0 q1 Q2 b.eq la lb ld && boxP q0 q1 Q2 c s th b.eq b.eY x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5
/-- a coefficient, or minus a coefficient, of a biased polynomial -/
def cfP (z k : ℕ) : ℕ := lane z k -' c0
def cfN (z k : ℕ) : ℕ := c0 -' lane z k
/-- the check of the numbers of a box (kernel) -/
def boxChk (tab : ℕ) (b : Box) (uc uh la lb ld : ℕ) : Bool :=
  (fun X Y Q e => Nat.ble 268435456 (e %' 1073741824) && Nat.ble 268435456 (e /' 1073741824) &&
    boxC b uh la lb ld (e %' 1073741824 -' 268435456) (e /' 1073741824 -' 268435456) ((uh *' STEP +' 2048) /' 4096) (cfP Q 0) (cfP Q 8) (cfN Q 16)
      (cfP X 0) (cfN X 7) (cfP X 8) (cfN X 14) (cfN X 15) (cfN X 16) (cfP Y 0) (cfP Y 7) (cfP Y 8) (cfN Y 14) (cfP Y 15) (cfN Y 16))
    (bias b.Yx) (bias b.Yy) (bias b.Q) (entry tab uc)

theorem adist_cast (a b : ℕ) : ((adist a b : ℕ) : ℝ) = |(a : ℝ) - b| := by
  simp only [adist, add', sub']
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]

noncomputable section
theorem regN_ok {tab uc uh la lb ld : ℕ} (ht : TabOK tab) (h : regChk tab uc uh la lb ld = true) : (regN uc uh la lb ld).OK := by
  simp only [regChk, Bool.and_eq_true, Nat.ble_eq, add', sub', mul', mod'] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have hp := Real.pi_pos
  have hN : (NA : ℝ) = 3072 := by norm_num [NA]
  have d0 : (0 : ℝ) < ld := by exact_mod_cast (by omega : 0 < ld)
  have r1 : (1 : ℝ) ≤ uh := by exact_mod_cast h1
  have r2 : (uh : ℝ) ≤ uc := by exact_mod_cast h2
  have r3 : (uc : ℝ) + uh ≤ 256 := by exact_mod_cast h3
  have r4 : (ld : ℝ) ≤ la := by exact_mod_cast h4
  have r5 : (la : ℝ) + 1 ≤ lb := by exact_mod_cast h5
  have r6 : 3 * (lb : ℝ) + 1 ≤ 4 * ld := by exact_mod_cast h6
  have a0 : 0 ≤ 2 * Real.pi * ((uc : ℝ) - uh) / NA := by rw [hN]; exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  have a1 : 2 * Real.pi * ((uc : ℝ) + uh) / NA ≤ Real.pi / 6 := by rw [hN, div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
  have a01 : 2 * Real.pi * ((uc : ℝ) - uh) / NA < 2 * Real.pi * ((uc : ℝ) + uh) / NA := by
    rw [hN]; exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) (by positivity)) (by norm_num)
  refine ⟨a0, a01, a1, (one_le_div d0).2 r4, div_lt_div_of_pos_right (by linarith) d0, (div_lt_iff₀ d0).2 (by linarith), ?_⟩
  obtain ⟨-, -, e3, -⟩ := ht (uc - uh) (by have : NA = 3072 := rfl; omega)
  rw [Nat.cast_sub h2] at e3
  change (lb : ℝ) / ld * Real.cos (2 * Real.pi * ((uc : ℝ) - uh) / NA) ^ 2 ≤ 1
  have c0 : 0 ≤ Real.cos (2 * Real.pi * ((uc : ℝ) - uh) / NA) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  generalize Real.cos (2 * Real.pi * ((uc : ℝ) - uh) / NA) = C at e3 c0 ⊢
  generalize entry tab (uc - uh) % 1073741824 = E at e3 h7
  obtain ⟨x, hx⟩ : ∃ x, x = E + 1 - 268435456 := ⟨_, rfl⟩
  rw [← hx] at h7
  have x1 : 2 ^ 28 * C ≤ x := by
    have : (E : ℝ) + 1 ≤ x + 268435456 := by exact_mod_cast (by omega : E + 1 ≤ x + 268435456)
    linarith [(abs_le.1 e3).1]
  have h7' : (lb : ℝ) * (x * x) ≤ ld * 72057594037927936 := by exact_mod_cast h7
  have x2 := mul_le_mul x1 x1 (by positivity) (Nat.cast_nonneg x)
  have x3 := mul_le_mul_of_nonneg_left x2 (Nat.cast_nonneg (α := ℝ) lb)
  rw [div_mul_eq_mul_div, div_le_one d0]
  linarith

/-- the polynomial with positive and negative parts of its coefficients, without `z` -/
def polC (p0 p1 p2 p3 p4 p5 n0 n1 n2 n3 n4 n5 : ℕ) : Pol := ⟨(p0 : ℤ) - n0, (p1 : ℤ) - n1, (p2 : ℤ) - n2, 0, (p3 : ℤ) - n3, (p4 : ℤ) - n4, (p5 : ℤ) - n5, 0, 0, 0⟩
theorem enc_aux (P1 P2 P3 P4 P5 P6 P7 P8 P9 : ℕ) (p0 p1 p2 p3 p4 p5 n0 n1 n2 n3 n4 n5 : ℕ) :
    ((p0 + p1 * P1 + p2 * P2 + p3 * P4 + p4 * P5 + p5 * P6 : ℕ) : ℤ) - ((n0 + n1 * P1 + n2 * P2 + n3 * P4 + n4 * P5 + n5 * P6 : ℕ) : ℤ) =
      ((p0 : ℤ) - n0) + ((p1 : ℤ) - n1) * (P1 : ℕ) + ((p2 : ℤ) - n2) * (P2 : ℕ) + 0 * (P3 : ℕ) + ((p3 : ℤ) - n3) * (P4 : ℕ) + ((p4 : ℤ) - n4) * (P5 : ℕ) +
        ((p5 : ℤ) - n5) * (P6 : ℕ) + 0 * (P7 : ℕ) + 0 * (P8 : ℕ) + 0 * (P9 : ℕ) := by push_cast; ring
theorem polC_enc (p0 p1 p2 p3 p4 p5 n0 n1 n2 n3 n4 n5 : ℕ) :
    ((pk p0 p1 p2 p3 p4 p5 : ℕ) : ℤ) - (pk n0 n1 n2 n3 n4 n5 : ℕ) = (polC p0 p1 p2 p3 p4 p5 n0 n1 n2 n3 n4 n5).enc := by
  have e : ∀ k : ℕ, ((2 ^ k : ℕ) : ℤ) = 2 ^ k := fun k => by push_cast; rfl
  have := enc_aux (2 ^ 1120) (2 ^ 1280) (2 ^ 1600) (2 ^ 2240) (2 ^ 2400) (2 ^ 2560) (2 ^ 2720) (2 ^ 2880) (2 ^ 3200) p0 p1 p2 p3 p4 p5 n0 n1 n2 n3 n4 n5
  rw [e, e, e, e, e, e, e, e, e] at this
  unfold pk polC Pol.enc
  rw [shl', shl', shl', shl', shl', shl', shl', shl', shl', shl']
  simp only [add']
  exact this
theorem repC_ok {a p0 p1 p2 p3 p4 p5 n0 n1 n2 n3 n4 n5 : ℕ} (h : repC a (pk p0 p1 p2 p3 p4 p5) (pk n0 n1 n2 n3 n4 n5) = true) :
    Rep a (polC p0 p1 p2 p3 p4 p5 n0 n1 n2 n3 n4 n5) := by
  unfold repC at h
  unfold Rep
  generalize PM = M at h ⊢
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, add', mod'] at h
  refine ⟨h.1, ?_⟩
  have h2 : (a : ℤ) + (pk n0 n1 n2 n3 n4 n5 : ℕ) ≡ (pk p0 p1 p2 p3 p4 p5 : ℕ) [ZMOD M] := by
    have := (Int.natCast_modEq_iff (n := M)).2 h.2
    rwa [Nat.cast_add] at this
  have h3 := h2.sub_right ((pk n0 n1 n2 n3 n4 n5 : ℕ) : ℤ)
  rw [add_sub_cancel_right] at h3
  rwa [← polC_enc]

/-- the half width of the directions -/
theorem step_near : |(STEP : ℝ) - 2 ^ 40 * (2 * Real.pi / NA)| ≤ 1 := by
  have a := Real.pi_gt_d20; have b := Real.pi_lt_d20
  rw [show (STEP : ℝ) = 2248839617 by norm_num [STEP], show (NA : ℝ) = 3072 by norm_num [NA], abs_le]
  constructor <;> linarith

theorem boxQ_ok {q0 q1 Q2 e la lb ld : ℕ} {y : ℝ} (hd : ld ≤ la) (h0 : 0 < ld) (hl : la ≤ lb) (hy : |y| ≤ 1) (h : boxQ q0 q1 Q2 e la lb ld = true) :
    |√(((la : ℝ) / ld + lb / ld) / 2 + ((lb : ℝ) / ld - la / ld) / 2 * y) - (q0 + q1 * y - Q2 * y ^ 2) / 2 ^ 28| ≤ (e : ℝ) / 2 ^ 28 ∧
      0 ≤ q0 + q1 * y - Q2 * y ^ 2 ∧ q0 + q1 * y - Q2 * y ^ 2 ≤ (q0 : ℝ) + q1 := by
  simp only [boxQ, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (q1 : ℝ) + Q2 ≤ q0 := by exact_mod_cast h1
  have d0 : (0 : ℝ) < ld := by exact_mod_cast h0
  have r4 : (ld : ℝ) ≤ la := by exact_mod_cast hd
  have r5 : (la : ℝ) ≤ lb := by exact_mod_cast hl
  have h2' := (Nat.cast_le (α := ℝ)).2 h2
  simp only [add', sub', mul'] at h2' h1
  push_cast [adist_cast, Nat.cast_sub h1, Nat.cast_sub hl] at h2'
  have y1 := abs_le.1 hy
  have L1 : 1 ≤ (la : ℝ) / ld := (one_le_div d0).2 r4
  have L2 : (la : ℝ) / ld ≤ lb / ld := div_le_div_of_nonneg_right r5 d0.le
  refine box_dist hy (by nlinarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1' ?_
  have D : (0 : ℝ) < 2 * ld := by positivity
  refine le_of_mul_le_mul_left ?_ D
  have ab : ∀ z : ℝ, 2 * (ld : ℝ) * |z| = |2 * (ld : ℝ) * z| := fun z => by rw [abs_mul, abs_of_pos D]
  have e1 : 2 * (ld : ℝ) * |(q0 : ℝ) ^ 2 - ((la : ℝ) / ld + lb / ld) / 2 * 2 ^ 56| = |2 * (ld : ℝ) * (q0 * q0) - (la + lb) * 72057594037927936| := by
    rw [ab]; congr 1; field_simp; ring
  have e2 : 2 * (ld : ℝ) * |2 * (q0 : ℝ) * q1 - ((lb : ℝ) / ld - la / ld) / 2 * 2 ^ 56| = |4 * (ld : ℝ) * (q0 * q1) - (lb - la) * 72057594037927936| := by
    rw [ab]; congr 1; field_simp; ring
  rw [mul_add, mul_add, mul_add, mul_add, e1, e2]
  refine le_trans (le_of_eq ?_) (h2'.trans (le_of_eq ?_))
  · ring_nf
  · ring

theorem devS_cast (q0 q1 Q2 c d L M z0 z1 z2 z3 z4 z5 : ℕ) : ((devS q0 q1 Q2 c d L M z0 z1 z2 z3 z4 z5 : ℕ) : ℝ) =
    |(q0 : ℝ) * c * 2 ^ 57 - 2 ^ 85 * z0| + |(q0 : ℝ) * d * L - 2 ^ 85 * z1| + |(q1 : ℝ) * c * 2 ^ 57 - 2 ^ 85 * z2| + |(q0 : ℝ) * c * M - 2 ^ 85 * z3| +
      |(q1 : ℝ) * d * L - 2 ^ 85 * z4| + |(Q2 : ℝ) * c * 2 ^ 57 - 2 ^ 85 * z5| + |(Q2 : ℝ) * d * L| + |(q1 : ℝ) * c * M| + |(Q2 : ℝ) * c * M| := by
  have a : ∀ x y z : ℕ, |(x : ℝ) * y * z| = x * y * z := fun x y z => abs_of_nonneg (by positivity)
  rw [a, a, a]
  simp only [devS, add', mul']
  push_cast [adist_cast, show (D57 : ℝ) = 2 ^ 57 by norm_num [D57], show (D85 : ℝ) = 2 ^ 85 by norm_num [D85]]
  ring

theorem boxP_ok {q0 q1 Q2 c s th e eY x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : ℕ} {q α t x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h : boxP q0 q1 Q2 c s th e eY x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 = true)
    (hq : |q - (q0 + q1 * y - Q2 * y ^ 2) / 2 ^ 28| ≤ (e : ℝ) / 2 ^ 28 ∧ 0 ≤ q0 + q1 * y - Q2 * y ^ 2 ∧ q0 + q1 * y - Q2 * y ^ 2 ≤ (q0 : ℝ) + q1)
    (hc : |(c : ℝ) - 2 ^ 28 * Real.cos α| ≤ 1) (hs : |(s : ℝ) - 2 ^ 28 * Real.sin α| ≤ 1) (h1 : th ≤ 2 ^ 26) (ht : |t - th / 2 ^ 28| ≤ 3 / 5 / 2 ^ 28) :
    (q * Real.cos (α + t * x) - (x0 - x1 * x + x2 * y - x3 * x ^ 2 - x4 * (x * y) - x5 * y ^ 2) / 2 ^ 28) ^ 2 +
      (q * Real.sin (α + t * x) - (y0 + y1 * x + y2 * y - y3 * x ^ 2 + y4 * (x * y) - y5 * y ^ 2) / 2 ^ 28) ^ 2 ≤ ((eY : ℝ) / 2 ^ 28) ^ 2 := by
  simp only [boxP, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h3⟩ := h
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 3 *' D57 +' ((th *' th) *' th /' 3 +' 1) +' ((th *' th) *' (th *' th) /' 2147483648 +' 1) := ⟨_, rfl⟩
  rw [← hZ] at h2 h3
  simp only [add', sub', mul', div'] at h2 h3 hZ
  have h1' : (th : ℝ) ≤ 2 ^ 26 := by exact_mod_cast h1
  have dir := box_dir hc hs (Nat.cast_nonneg th) h1' ht hx
  have fl : ∀ a b : ℕ, 0 < b → (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := fun a b hb => by
    rw [div_le_iff₀ (by exact_mod_cast hb), mul_comm]; exact_mod_cast (Nat.lt_mul_div_succ a hb).le
  have f1 := fl (th * th * th) 3 (by norm_num)
  have f2 := fl (th * th * (th * th)) 2147483648 (by norm_num)
  have Z1 : 3 * 2 ^ 57 + (th : ℝ) ^ 3 / 3 + (th : ℝ) ^ 4 / 2 ^ 31 ≤ Z := by
    rw [hZ]; push_cast [show (D57 : ℝ) = 2 ^ 57 by norm_num [D57]] at f1 f2 ⊢
    have : (th : ℝ) ^ 4 / 2 ^ 31 = th * th * (th * th) / 2147483648 := by ring
    have : (th : ℝ) ^ 3 / 3 = th * th * th / 3 := by ring
    linarith
  have h2' := (Nat.cast_le (α := ℝ)).2 h2
  have h3' := (Nat.cast_le (α := ℝ)).2 h3
  push_cast [Nat.cast_sub h2, devS_cast, show (D85 : ℝ) = 2 ^ 85 by norm_num [D85]] at h2' h3'
  refine box_point (E := 2 ^ 85 * eY - (2 ^ 85 * e + (q0 + q1) * Z)) hx hy rfl hq.1 hq.2.1 hq.2.2 (dir.trans (div_le_div_of_nonneg_right Z1 (by positivity))) (by linarith) ?_ (by linarith)
  refine le_trans (le_of_eq ?_) (h3'.trans (le_of_eq ?_))
  · norm_num only
    ring_nf
  · ring

theorem boxC_ok {b : Box} {uc uh la lb ld c s th q0 q1 Q2 x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : ℕ} (g3 : uc + uh ≤ 256) (g4 : ld ≤ la) (g5 : la + 1 ≤ lb) (g6 : 3 * lb + 1 ≤ 4 * ld)
    (hc : |(c : ℝ) - 2 ^ 28 * Real.cos (2 * Real.pi * uc / NA)| ≤ 1) (hs : |(s : ℝ) - 2 ^ 28 * Real.sin (2 * Real.pi * uc / NA)| ≤ 1)
    (h : boxC b uh la lb ld c s th q0 q1 Q2 x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 = true) : b.OK (regN uc uh la lb ld) := by
  simp only [boxC, le29, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, X0⟩, X1⟩, X2⟩, X3⟩, X4⟩, X5⟩, Y0⟩, Y1⟩, Y2⟩, Y3⟩, Y4⟩, Y5⟩, Z0⟩, Z1⟩, Z2⟩, a1⟩, a2⟩, a3⟩,
    a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, w1⟩, w2⟩, hQ⟩, hP⟩ := h
  simp only [add', mul'] at a1 a2 w2
  refine ⟨⟨_, _, _, repC_ok r1, repC_ok r2, ?_, ?_, repC_ok r3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, a4, a5, a6, a7, a8⟩
  · have := repC_ok r4
    have e : polC 0 x1 0 x3 x4 x5 x0 0 x2 0 0 0 = -polC x0 0 x2 0 0 0 0 x1 0 x3 x4 x5 := by
      change _ = Pol.mk _ _ _ _ _ _ _ _ _ _
      simp [polC]
    rwa [← e]
  · have := repC_ok r5
    have e : polC 0 0 0 y3 0 y5 y0 y1 y2 0 y4 0 = -polC y0 y1 y2 0 y4 0 0 0 0 y3 0 y5 := by
      change _ = Pol.mk _ _ _ _ _ _ _ _ _ _
      simp [polC]
    rwa [← e]
  · simp only [Pol.Bd, polC, abs_le]; omega
  · simp only [Pol.Bd, polC, abs_le]; omega
  · simp only [Pol.Bd, polC, abs_le]; omega
  · simp [Pol.s1, polC]; omega
  · simp [Pol.s2, polC]; omega
  · simp [Pol.s2, polC]; omega
  intro x y z hx hy
  have hN : (NA : ℝ) = 3072 := by norm_num [NA]
  have q := boxQ_ok g4 (by omega) (by omega) hy hQ
  have r3' : (uh : ℝ) ≤ 256 := by exact_mod_cast (by omega : uh ≤ 256)
  have r0 : (0 : ℝ) ≤ uh := Nat.cast_nonneg _
  have ht : |2 * Real.pi * uh / NA - th / 2 ^ 28| ≤ 3 / 5 / 2 ^ 28 := by
    have w := (Nat.cast_le (α := ℝ)).2 w2
    push_cast [adist_cast] at w
    have w := abs_le.1 w
    have s1 := abs_le.1 step_near
    obtain ⟨u, hu⟩ : ∃ u, u = 2 * Real.pi / NA := ⟨_, rfl⟩
    rw [← hu] at s1
    rw [show 2 * Real.pi * uh / NA = u * uh by rw [hu]; ring]
    have s2 := mul_le_mul_of_nonneg_left s1.1 r0
    have s3 := mul_le_mul_of_nonneg_left s1.2 r0
    rw [abs_le]; constructor <;> linarith [w.1, w.2]
  have P := boxP_ok hx hy hP q hc hs w1 ht
  have pt : (regN uc uh la lb ld).pt x y = circ √(((la : ℝ) / ld + lb / ld) / 2 + ((lb : ℝ) / ld - la / ld) / 2 * y) (2 * Real.pi * uc / NA + 2 * Real.pi * uh / NA * x) := by
    simp only [Reg.pt, regN]; congr 1; ring
  rw [pt, SectorAux.nsq_circ, Real.sqrt_sq (Real.sqrt_nonneg _)]
  generalize √(((la : ℝ) / ld + lb / ld) / 2 + ((lb : ℝ) / ld - la / ld) / 2 * y) = Q at q P ⊢
  constructor
  · refine le_trans (le_of_eq ?_) P
    simp only [circ, Pol.ev, polC]
    rw [mul_div_cancel₀ _ (by positivity : (√3 : ℝ) ≠ 0)]
    push_cast; ring
  · refine le_trans (le_of_eq ?_) q.1
    simp only [Pol.ev, polC]
    push_cast; congr 1; ring

theorem box_ok {tab : ℕ} {b : Box} {uc uh la lb ld : ℕ} (ht : TabOK tab) (hr : regChk tab uc uh la lb ld = true) (h : boxChk tab b uc uh la lb ld = true) :
    b.OK (regN uc uh la lb ld) := by
  simp only [regChk, Bool.and_eq_true, Nat.ble_eq, add', sub', mul', mod'] at hr
  obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, -⟩ := hr
  have hNA : NA = 3072 := rfl
  obtain ⟨-, -, t1, t2⟩ := ht uc (by omega)
  unfold boxChk at h
  generalize entry tab uc = E at h t1 t2
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨k1, k2⟩, h⟩ := h
  refine boxC_ok g3 g4 g5 g6 ?_ ?_ h
  · rw [sub', Nat.cast_sub k1]; refine le_trans (le_of_eq ?_) t1; norm_num
  · rw [sub', Nat.cast_sub k2]; refine le_trans (le_of_eq ?_) t2; norm_num
end
end SigmaFifteen.Num
