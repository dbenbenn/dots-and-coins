import Solutions.Sigma15R.PpSk
/-! # Polynomial side: from the local variables to the parameters of the cell -/
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace SigmaFifteen.FarR.Pair.Pp
open Finset

/-- `x` is a machine integer of size at most `N` that differs from `t` by at most `e` -/
def Ap (x : Int64) (N e t : ℝ) : Prop := |vr x| ≤ N ∧ |vr x - t| ≤ e
theorem Ap.add {x y : Int64} {M N e f s t : ℝ} (hx : Ap x M e s) (hy : Ap y N f t) (h : M + N < 9223372036854775808) : Ap (x + y) (M + N) (e + f) (s + t) := by
  obtain ⟨a, b⟩ := vr_add hx.1 hy.1 h
  refine ⟨b, ?_⟩
  rw [a, show vr x + vr y - (s + t) = (vr x - s) + (vr y - t) by ring]; exact (abs_add_le _ _).trans (add_le_add hx.2 hy.2)
theorem Ap.self {x : Int64} {N : ℝ} (h : |vr x| ≤ N) : Ap x N 0 (vr x) := ⟨h, by simp⟩
theorem Ap.m {x y : Int64} {M e t : ℝ} (hx : Ap x M e t) (hy : |vr y| ≤ 786432) (h : M * 786432 < 9223372036854775808) : Ap (m19 x y) (M * (3 / 2) + 1) (e * (3 / 2) + 1) (t * (vr y / 2 ^ 19)) := by
  obtain ⟨a, b⟩ := m19_v hx.1 hy h
  have e0 := (abs_nonneg _).trans hx.2
  have q : |vr y / 2 ^ 19| ≤ 3 / 2 := by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 19), div_le_iff₀ (by positivity)]; exact hy.trans (by norm_num)
  have c : |(vr x - t) * (vr y / 2 ^ 19)| ≤ e * (3 / 2) := by rw [abs_mul]; exact mul_le_mul hx.2 q (abs_nonneg _) e0
  have d : |vr x * vr y / 2 ^ 19| ≤ M * (3 / 2) := by rw [mul_div_assoc, abs_mul]; exact mul_le_mul hx.1 q (abs_nonneg _) ((abs_nonneg _).trans hx.1)
  have c := abs_le.1 c; have d := abs_le.1 d
  have i : (vr x - t) * (vr y / 2 ^ 19) = vr x * vr y / 2 ^ 19 - t * (vr y / 2 ^ 19) := by ring
  rw [i] at c
  constructor
  · rw [abs_le]; constructor <;> linarith [d.1, d.2]
  · rw [abs_le]; constructor <;> linarith [c.1, c.2]
theorem Ap.aa {x : Int64} {N e t : ℝ} (hx : Ap x N e t) (h : N < 9223372036854775808) : Ap (aa x) N 0 |vr x| := by
  have := aa_v hx.1 h
  exact ⟨by rw [this, abs_abs]; exact hx.1, by rw [this]; simp⟩

variable {p : J3}
/-- the sizes of the coefficients -/
structure JB (p : J3) : Prop where
  v : F42 p.v
  g1 : F42 p.g1
  g2 : F42 p.g2
  g3 : F42 p.g3
  h11 : F42 p.h11
  h12 : F42 p.h12
  h13 : F42 p.h13
  h22 : F42 p.h22
  h23 : F42 p.h23
  h33 : F42 p.h33
  r : F42 p.r
def Qf (p : J3) (x y z : ℝ) : ℝ := vr p.h11 * x ^ 2 + vr p.h12 * (x * y) + vr p.h13 * (x * z) + vr p.h22 * y ^ 2 + vr p.h23 * (y * z) + vr p.h33 * z ^ 2
def Qx (p : J3) (x y z x' y' z' : ℝ) : ℝ := vr p.h11 * (2 * x * x') + vr p.h12 * (x * y' + x' * y) + vr p.h13 * (x * z' + x' * z) + vr p.h22 * (2 * y * y') + vr p.h23 * (y * z' + y' * z) + vr p.h33 * (2 * z * z')

theorem ap42 {x : Int64} (h : F42 x) : Ap x ((1099511627776 : ℤ) : ℝ) 0 (vr x) := Ap.self (by push_cast; exact h)
abbrev B19 (x : Int64) : Prop := |vr x| ≤ 786432
theorem Ap.cast {x : Int64} {M N e f s t : ℝ} (h : Ap x M e s) (h1 : M ≤ N) (h2 : e ≤ f) (h3 : s = t) : Ap x N f t := by subst h3; exact ⟨h.1.trans h1, h.2.trans h2⟩
theorem y1_ap (q : JB p) {a b c : Int64} (ha : B19 a) (hb : B19 b) (hc : B19 c) : Ap (y1 p a b c) 4947802325000 3 (vr p.h11 * (vr a / 2 ^ 19) + vr p.h12 * (vr b / 2 ^ 19) + vr p.h13 * (vr c / 2 ^ 19)) :=
  ((((ap42 q.h11).m ha (by norm_num)).add ((ap42 q.h12).m hb (by norm_num)) (by norm_num)).add ((ap42 q.h13).m hc (by norm_num)) (by norm_num)).cast (by norm_num) (by norm_num) rfl
theorem y2_ap (q : JB p) {b c : Int64} (hb : B19 b) (hc : B19 c) : Ap (y2 p b c) 3298534883400 2 (vr p.h22 * (vr b / 2 ^ 19) + vr p.h23 * (vr c / 2 ^ 19)) :=
  (((ap42 q.h22).m hb (by norm_num)).add ((ap42 q.h23).m hc (by norm_num)) (by norm_num)).cast (by norm_num) (by norm_num) rfl
theorem y3_ap (q : JB p) {c : Int64} (hc : B19 c) : Ap (y3 p c) 1649267441700 1 (vr p.h33 * (vr c / 2 ^ 19)) :=
  ((ap42 q.h33).m hc (by norm_num)).cast (by norm_num) (by norm_num) rfl
theorem mq_ap (q : JB p) {a b c : Int64} (ha : B19 a) (hb : B19 b) (hc : B19 c) : Ap (mq p a b c) 14900000000000 12 (Qf p (vr a / 2 ^ 19) (vr b / 2 ^ 19) (vr c / 2 ^ 19)) :=
  ((((y1_ap q ha hb hc).m ha (by norm_num)).add ((y2_ap q hb hc).m hb (by norm_num)) (by norm_num)).add ((y3_ap q hc).m hc (by norm_num)) (by norm_num)).cast (by norm_num) (by norm_num) (by unfold Qf; ring)
theorem mx_ap (q : JB p) {a b c a' b' c' : Int64} (ha : B19 a) (hb : B19 b) (hc : B19 c) (ha' : B19 a') (hb' : B19 b') (hc' : B19 c') :
    Ap (mx p a b c a' b' c') 29700000000000 24 (Qx p (vr a / 2 ^ 19) (vr b / 2 ^ 19) (vr c / 2 ^ 19) (vr a' / 2 ^ 19) (vr b' / 2 ^ 19) (vr c' / 2 ^ 19)) :=
  (((((y1_ap q ha hb hc).m ha' (by norm_num)).add ((y1_ap q ha' hb' hc').m ha (by norm_num)) (by norm_num)).add
    (((y2_ap q hb hc).m hb' (by norm_num)).add ((y2_ap q hb' hc').m hb (by norm_num)) (by norm_num)) (by norm_num)).add
    (((y3_ap q hc).m hc' (by norm_num)).add ((y3_ap q hc').m hc (by norm_num)) (by norm_num)) (by norm_num)).cast (by norm_num) (by norm_num) (by unfold Qx; ring)
theorem lg_ap (q : JB p) {a b c : Int64} (ha : B19 a) (hb : B19 b) (hc : B19 c) : Ap (lg p a b c) 4947802325000 3 (vr p.g1 * (vr a / 2 ^ 19) + vr p.g2 * (vr b / 2 ^ 19) + vr p.g3 * (vr c / 2 ^ 19)) :=
  ((((ap42 q.g1).m ha (by norm_num)).add ((ap42 q.g2).m hb (by norm_num)) (by norm_num)).add ((ap42 q.g3).m hc (by norm_num)) (by norm_num)).cast (by norm_num) (by norm_num) rfl

/-! ### The remainders -/
theorem abA {x : Int64} (h : F42 x) : Ap (aa x) ((1099511627776 : ℤ) : ℝ) 0 |vr x| := (ap42 h).aa (by norm_num)
theorem m2_v {x s r : Int64} (hx : F42 x) (hs : B19 s) (hr : B19 r) : Ap (m19 (m19 (aa x) s) r) 2473901162600 (5 / 2) (|vr x| * (vr s / 2 ^ 19) * (vr r / 2 ^ 19)) :=
  (((abA hx).m hs (by norm_num)).m hr (by norm_num)).cast (by norm_num) (by norm_num) rfl
theorem two_v {r : Int64} (hr : B19 r) : vr (2 * r) = 2 * vr r ∧ |vr (2 * r)| ≤ 1572864 := by
  have t : vr 2 = 2 := by unfold vr; rw [show (2 : Int64).toInt = 2 by decide]; norm_num
  obtain ⟨a, b⟩ := vr_mul (x := 2) (M := 2) (by rw [t]; norm_num) hr (by norm_num)
  exact ⟨by rw [a, t], b.trans (by norm_num)⟩
theorem m3_v {x s r : Int64} (hx : F42 x) (hs : B19 s) (hr : B19 r) : Ap (m19 (m19 (aa x) s) (2 * r)) 4947802325000 4 (|vr x| * (vr s / 2 ^ 19) * (2 * (vr r / 2 ^ 19))) := by
  have h1 := ((abA hx).m hs (by norm_num))
  obtain ⟨t1, t2⟩ := two_v hr
  obtain ⟨a, b⟩ := m19_v h1.1 t2 (by norm_num)
  rw [t1] at a b t2
  have k : |vr r / 2 ^ 19| ≤ 3 / 2 := by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 19), div_le_iff₀ (by positivity)]; exact hr.trans (by norm_num)
  have h2 := h1.2; have h3 := h1.1; push_cast at h3
  set z := vr (m19 (aa x) s)
  have c : |(z - |vr x| * (vr s / 2 ^ 19)) * (2 * (vr r / 2 ^ 19))| ≤ (0 * (3 / 2) + 1) * (3) := by
    rw [abs_mul]; exact mul_le_mul h2 (by rw [abs_mul, abs_two]; linarith) (abs_nonneg _) (by norm_num)
  have c := abs_le.1 c
  have i : (z - |vr x| * (vr s / 2 ^ 19)) * (2 * (vr r / 2 ^ 19)) = z * (2 * vr r) / 2 ^ 19 - |vr x| * (vr s / 2 ^ 19) * (2 * (vr r / 2 ^ 19)) := by ring
  rw [i] at c
  refine ⟨floor_abs (vr_int _) ⟨4947802325000, by norm_num⟩ a b ?_, by rw [abs_le]; constructor <;> linarith [c.1, c.2]⟩
  rw [mul_div_assoc, show 2 * vr r / 2 ^ 19 = 2 * (vr r / 2 ^ 19) by ring, abs_mul]
  refine (mul_le_mul h3 (by rw [abs_mul, abs_two]; linarith : |2 * (vr r / 2 ^ 19)| ≤ 3) (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- the data of one variable: `2^19 u = c + ∑ l t ± r` -/
structure DvOK (d : Dv) (t : Fin 4 → ℝ) (u : ℝ) : Prop where
  l0 : B19 d.l0
  l1 : B19 d.l1
  l2 : B19 d.l2
  l3 : B19 d.l3
  r : B19 d.r
  r0 : 0 ≤ vr d.r
  s : vr d.s = |vr d.l0| + |vr d.l1| + |vr d.l2| + |vr d.l3| + vr d.r
  le : |vr d.c| + vr d.s ≤ 786432
  u : |2 ^ 19 * u - (vr d.c + (vr d.l0 * t 0 + vr d.l1 * t 1 + vr d.l2 * t 2 + vr d.l3 * t 3))| ≤ vr d.r
/-- the affine part -/
def Dv.A (d : Dv) (t : Fin 4 → ℝ) : ℝ := vr d.l0 / 2 ^ 19 * t 0 + vr d.l1 / 2 ^ 19 * t 1 + vr d.l2 / 2 ^ 19 * t 2 + vr d.l3 / 2 ^ 19 * t 3

theorem DvOK.s0 {d : Dv} {t : Fin 4 → ℝ} {u : ℝ} (h : DvOK d t u) : 0 ≤ vr d.s ∧ vr d.s ≤ 786432 ∧ B19 d.s ∧ |vr d.c| ≤ 786432 := by
  have a : 0 ≤ vr d.s := by rw [h.s]; have := h.r0; positivity
  have b : vr d.s ≤ 786432 := by linarith [abs_nonneg (vr d.c), h.le]
  exact ⟨a, b, by unfold B19; rw [abs_of_nonneg a]; exact b, by linarith [h.le]⟩
theorem DvOK.dl {d : Dv} {t : Fin 4 → ℝ} {u : ℝ} (h : DvOK d t u) (ht : Cube t) : |d.A t| ≤ vr d.s / 2 ^ 19 ∧ |u - vr d.c / 2 ^ 19| ≤ vr d.s / 2 ^ 19 ∧ |u - vr d.c / 2 ^ 19 - d.A t| ≤ vr d.r / 2 ^ 19 := by
  have l := TM.lin_le ht (vr d.l0) (vr d.l1) (vr d.l2) (vr d.l3)
  have eA : d.A t = (vr d.l0 * t 0 + vr d.l1 * t 1 + vr d.l2 * t 2 + vr d.l3 * t 3) / 2 ^ 19 := by unfold Dv.A; ring
  have p : (0 : ℝ) < 2 ^ 19 := by positivity
  have c : |u - vr d.c / 2 ^ 19 - d.A t| ≤ vr d.r / 2 ^ 19 := by
    rw [eA, show u - vr d.c / 2 ^ 19 - (vr d.l0 * t 0 + vr d.l1 * t 1 + vr d.l2 * t 2 + vr d.l3 * t 3) / 2 ^ 19 = (2 ^ 19 * u - (vr d.c + (vr d.l0 * t 0 + vr d.l1 * t 1 + vr d.l2 * t 2 + vr d.l3 * t 3))) / 2 ^ 19 by field_simp; ring, abs_div, abs_of_pos p]
    exact div_le_div_of_nonneg_right h.u p.le
  have a : |d.A t| ≤ (vr d.s - vr d.r) / 2 ^ 19 := by
    rw [eA, abs_div, abs_of_pos p]; refine div_le_div_of_nonneg_right ?_ p.le; rw [h.s]; linarith
  refine ⟨a.trans (div_le_div_of_nonneg_right (by linarith [h.r0]) p.le), ?_, c⟩
  have := (abs_add_le _ _).trans (add_le_add c a); rw [sub_add_cancel] at this
  refine this.trans (le_of_eq (by ring))

/-- the bound `rr` -/
theorem rr_ap (q : JB p) {a b c : Dv} (hac : B19 a.s ∧ B19 a.r) (hb : B19 b.s ∧ B19 b.r) (hc : B19 c.s ∧ B19 c.r) :
    Ap (rr p a b c) 35000000000000 30 (|vr p.g1| * (vr a.r / 2 ^ 19) + |vr p.g2| * (vr b.r / 2 ^ 19) + |vr p.g3| * (vr c.r / 2 ^ 19)
      + |vr p.h11| * (vr a.s / 2 ^ 19) * (2 * (vr a.r / 2 ^ 19)) + |vr p.h22| * (vr b.s / 2 ^ 19) * (2 * (vr b.r / 2 ^ 19)) + |vr p.h33| * (vr c.s / 2 ^ 19) * (2 * (vr c.r / 2 ^ 19))
      + |vr p.h12| * (vr a.s / 2 ^ 19) * (vr b.r / 2 ^ 19) + |vr p.h12| * (vr b.s / 2 ^ 19) * (vr a.r / 2 ^ 19) + |vr p.h13| * (vr a.s / 2 ^ 19) * (vr c.r / 2 ^ 19)
      + |vr p.h13| * (vr c.s / 2 ^ 19) * (vr a.r / 2 ^ 19) + |vr p.h23| * (vr b.s / 2 ^ 19) * (vr c.r / 2 ^ 19) + |vr p.h23| * (vr c.s / 2 ^ 19) * (vr b.r / 2 ^ 19)) :=
  (((((((((((((abA q.g1).m hac.2 (by norm_num)).add ((abA q.g2).m hb.2 (by norm_num)) (by norm_num)).add ((abA q.g3).m hc.2 (by norm_num)) (by norm_num)).add
    (m3_v q.h11 hac.1 hac.2) (by norm_num)).add (m3_v q.h22 hb.1 hb.2) (by norm_num)).add (m3_v q.h33 hc.1 hc.2) (by norm_num)).add
    (m2_v q.h12 hac.1 hb.2) (by norm_num)).add (m2_v q.h12 hb.1 hac.2) (by norm_num)).add (m2_v q.h13 hac.1 hc.2) (by norm_num)).add
    (m2_v q.h13 hc.1 hac.2) (by norm_num)).add (m2_v q.h23 hb.1 hc.2) (by norm_num)).add (m2_v q.h23 hc.1 hb.2) (by norm_num)).cast (by norm_num) (by norm_num) rfl

/-- the quadratic polynomial at `δ` and at the affine part of `δ` -/
theorem lin_change {g1 g2 g3 h11 h12 h13 h22 h23 h33 x y z X Y Z rx ry rz sx sy sz : ℝ} (hx : |x - X| ≤ rx) (hy : |y - Y| ≤ ry) (hz : |z - Z| ≤ rz)
    (kx : |x| ≤ sx) (ky : |y| ≤ sy) (kz : |z| ≤ sz) (jx : |X| ≤ sx) (jy : |Y| ≤ sy) (jz : |Z| ≤ sz) :
    |(g1 * x + g2 * y + g3 * z + (h11 * x ^ 2 + h12 * (x * y) + h13 * (x * z) + h22 * y ^ 2 + h23 * (y * z) + h33 * z ^ 2)) -
      (g1 * X + g2 * Y + g3 * Z + (h11 * X ^ 2 + h12 * (X * Y) + h13 * (X * Z) + h22 * Y ^ 2 + h23 * (Y * Z) + h33 * Z ^ 2))| ≤
    |g1| * rx + |g2| * ry + |g3| * rz + |h11| * sx * (2 * rx) + |h22| * sy * (2 * ry) + |h33| * sz * (2 * rz) + |h12| * sx * ry + |h12| * sy * rx + |h13| * sx * rz + |h13| * sz * rx + |h23| * sy * rz + |h23| * sz * ry := by
  have T : ∀ {g d r : ℝ}, |d| ≤ r → |g * d| ≤ |g| * r := fun h => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have W : ∀ {h a d s r : ℝ}, |a| ≤ s → |d| ≤ r → |h * a * d| ≤ |h| * s * r := fun {h a d s r} h1 h2 => by
    rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (abs_nonneg _) (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans h1))
  have S : ∀ {h x X s r : ℝ}, |x| ≤ s → |X| ≤ s → |x - X| ≤ r → |h * (x + X) * (x - X)| ≤ |h| * s * (2 * r) := fun {h x X s r} h1 h2 h3 => by
    have := W (h := h) ((abs_add_le x X).trans (add_le_add h1 h2)) h3
    exact this.trans (le_of_eq (by ring))
  have i : (g1 * x + g2 * y + g3 * z + (h11 * x ^ 2 + h12 * (x * y) + h13 * (x * z) + h22 * y ^ 2 + h23 * (y * z) + h33 * z ^ 2)) -
      (g1 * X + g2 * Y + g3 * Z + (h11 * X ^ 2 + h12 * (X * Y) + h13 * (X * Z) + h22 * Y ^ 2 + h23 * (Y * Z) + h33 * Z ^ 2)) =
      g1 * (x - X) + g2 * (y - Y) + g3 * (z - Z) + h11 * (x + X) * (x - X) + h22 * (y + Y) * (y - Y) + h33 * (z + Z) * (z - Z) + h12 * x * (y - Y) + h12 * Y * (x - X) + h13 * x * (z - Z) + h13 * Z * (x - X)
        + h23 * y * (z - Z) + h23 * Z * (y - Y) := by ring
  rw [i]
  have A : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → |a + b| ≤ A + B := fun h1 h2 => (abs_add_le _ _).trans (add_le_add h1 h2)
  exact A (A (A (A (A (A (A (A (A (A (A (T hx) (T hy)) (T hz)) (S kx jx hx)) (S ky jy hy)) (S kz jz hz)) (W kx hy)) (W jy hx)) (W kx hz)) (W jz hx)) (W ky hz)) (W jz hy)

theorem sq_half {M t : ℝ} (ht : |t| ≤ 1) : |M * t ^ 2 - M / 2| ≤ |M| / 2 := by
  have h0 : 0 ≤ t ^ 2 := sq_nonneg t
  have h1 : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ht
  rw [show M * t ^ 2 - M / 2 = M * (t ^ 2 - 1 / 2) by ring, abs_mul, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _); rw [abs_le]; constructor <;> linarith
theorem ap_mul {m M e t : ℝ} (h : |m - M| ≤ e) (ht : |t| ≤ 1) : |M * t - m * t| ≤ e := by
  rw [← sub_mul, abs_mul, abs_sub_comm]; exact (mul_le_mul h ht (abs_nonneg _) ((abs_nonneg _).trans h)).trans (by rw [mul_one])
end SigmaFifteen.FarR.Pair.Pp
