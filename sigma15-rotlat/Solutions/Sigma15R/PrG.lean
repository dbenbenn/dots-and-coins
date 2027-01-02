import Mathlib
import Solutions.Sigma15R.PrF
/-! # Affine forms: soundness -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64

/-- the cube -/
def Cube (t : Fin 4 → ℝ) : Prop := ∀ i, |t i| ≤ 1
namespace TM
def ev (T : TM) (t : Fin 4 → ℝ) : ℝ := T.c.z + (T.l0.z * t 0 + T.l1.z * t 1 + T.l2.z * t 2 + T.l3.z * t 3)
/-- the form contains the value `f` at the point `t` -/
def Mem (T : TM) (t : Fin 4 → ℝ) (f : ℝ) : Prop := T.ok = true → |2 ^ 26 * f - ev T t| ≤ (T.r.z : ℝ)

variable {t : Fin 4 → ℝ} {a b : TM} {f g : ℝ}

theorem abz {n : ℕ} (x : I64 n) (h) : ((ab x h).z : ℝ) = |(x.z : ℝ)| := by rw [z_ab, Int.natCast_natAbs, Int.cast_abs]
theorem z_L (a : TM) : ((L a).z : ℝ) = |(a.l0.z : ℝ)| + |(a.l1.z : ℝ)| + (|(a.l2.z : ℝ)| + |(a.l3.z : ℝ)|) + |(a.r.z : ℝ)| := by
  unfold L; simp only [z_add, Int.cast_add, abz]
theorem lin_le (ht : Cube t) (x0 x1 x2 x3 : ℝ) : |x0 * t 0 + x1 * t 1 + x2 * t 2 + x3 * t 3| ≤ |x0| + |x1| + (|x2| + |x3|) := by
  have k : ∀ (x : ℝ) i, |x * t i| ≤ |x| := fun x i => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (ht i)
  have a := abs_add_le (x0 * t 0 + x1 * t 1 + x2 * t 2) (x3 * t 3)
  have b := abs_add_le (x0 * t 0 + x1 * t 1) (x2 * t 2)
  have c := abs_add_le (x0 * t 0) (x1 * t 1)
  linarith [k x0 0, k x1 1, k x2 2, k x3 3]
/-- the value without the center -/
theorem Mem.dev (h : Mem a t f) (ht : Cube t) (ho : a.ok = true) : |2 ^ 26 * f - a.c.z| ≤ ((L a).z : ℝ) := by
  have h := h ho; unfold ev at h; rw [z_L]
  have l := lin_le ht a.l0.z a.l1.z a.l2.z a.l3.z
  have := abs_add_le (2 ^ 26 * f - (a.c.z + (a.l0.z * t 0 + a.l1.z * t 1 + a.l2.z * t 2 + a.l3.z * t 3))) (a.l0.z * t 0 + a.l1.z * t 1 + a.l2.z * t 2 + a.l3.z * t 3)
  rw [show 2 ^ 26 * f - (a.c.z + (a.l0.z * t 0 + a.l1.z * t 1 + a.l2.z * t 2 + a.l3.z * t 3)) + (a.l0.z * t 0 + a.l1.z * t 1 + a.l2.z * t 2 + a.l3.z * t 3) = 2 ^ 26 * f - a.c.z by ring] at this
  linarith [le_abs_self (a.r.z : ℝ)]
theorem Mem.le_hi (h : Mem a t f) (ht : Cube t) (ho : a.ok = true) : 2 ^ 26 * f ≤ ((hi a).z : ℝ) := by
  unfold hi; rw [z_add, Int.cast_add]; linarith [(abs_le.1 (h.dev ht ho)).2]
theorem Mem.lo_le (h : Mem a t f) (ht : Cube t) (ho : a.ok = true) : ((lo a).z : ℝ) ≤ 2 ^ 26 * f := by
  unfold lo; rw [z_sub, Int.cast_sub]; linarith [(abs_le.1 (h.dev ht ho)).1]
theorem L31_z {a : TM} (h : a.okL = true) : a.ok = true ∧ (L31 a).z = (L a).z := by
  unfold okL at h; rw [Bool.and_eq_true, decide_eq_true_iff] at h
  refine ⟨h.1, ?_⟩
  have n : (0 : Int64) ≤ (L a).v := by
    rw [Int64.le_iff_toInt_le]; show (0 : ℤ) ≤ (L a).z
    have : (0 : ℝ) ≤ ((L a).z : ℝ) := by rw [z_L]; positivity
    exact_mod_cast this
  unfold L31; simp only []; rw [dif_pos ⟨h.2, n⟩]; rfl

theorem fl {n : ℕ} (k : ℕ) (x : I64 n) (h) : (2 : ℝ) ^ k * ((shr k x h).z : ℝ) ≤ x.z ∧ (x.z : ℝ) < 2 ^ k * ((shr k x h).z : ℝ) + 2 ^ k := by
  rw [z_shr]
  have p : (0 : ℤ) < 2 ^ k := by positivity
  have a := Int.mul_ediv_self_le (x := x.z) p.ne'
  have b := Int.lt_mul_ediv_self_add (x := x.z) p
  constructor
  · exact_mod_cast a
  · exact_mod_cast b
theorem tdv {n m : ℕ} (x : I64 n) (y : I64 m) (hy) : |(x.z : ℝ) - y.z * (dv x y hy).z| < y.z := by
  rw [z_dv]
  have p := one_le_z y hy
  have e := Int.mul_tdiv_add_tmod x.z y.z
  have h1 := Int.tmod_lt_of_pos x.z (show 0 < y.z by omega)
  have h2 : -y.z < x.z.tmod y.z := by
    have := Int.tmod_lt_of_pos (-x.z) (show 0 < y.z by omega); rw [Int.neg_tmod] at this; omega
  have k : (x.z : ℝ) - y.z * (x.z.tdiv y.z : ℤ) = (x.z.tmod y.z : ℤ) := by
    have : x.z - y.z * x.z.tdiv y.z = x.z.tmod y.z := by omega
    exact_mod_cast this
  rw [k, abs_lt]; exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩

theorem mem_of {T : TM} (h : T.ok = true → |2 ^ 26 * f - ev T t| ≤ (T.r.z : ℝ)) : Mem T t f := h

theorem mk6_mem {n b0 b1 b2 b3 m : ℕ} {ok : Bool} {c : I64 n} {l0 : I64 b0} {l1 : I64 b1} {l2 : I64 b2} {l3 : I64 b3} {r : I64 m}
    (h : ok = true → |2 ^ 26 * f - (c.z + (l0.z * t 0 + l1.z * t 1 + l2.z * t 2 + l3.z * t 3))| ≤ (r.z : ℝ)) : Mem (mk6 ok c l0 l1 l2 l3 r) t f := fun k => by
  obtain ⟨ho, e, e0, e1, e2, e3, er⟩ := mk6_ok k
  unfold ev; rw [e, e0, e1, e2, e3, er]; exact h ho
theorem mem_cst (x : I64 BB) : Mem (cst x) t (x.z / 2 ^ 26) := fun _ => by
  unfold cst ev zz; simp [z]; ring
theorem Mem.add (ha : Mem a t f) (hb : Mem b t g) : Mem (add a b) t (f + g) := fun h => by
  unfold TM.add at h ⊢
  obtain ⟨ho, e, e0, e1, e2, e3, er⟩ := mk6_ok h
  rw [Bool.and_eq_true] at ho
  have ha := ha ho.1; have hb := hb ho.2
  unfold ev at *; rw [e, e0, e1, e2, e3, er]; simp only [z_add, Int.cast_add]
  have := abs_add_le _ _ |>.trans (add_le_add ha hb)
  refine le_trans (le_of_eq ?_) this; congr 1; ring
theorem Mem.sub (ha : Mem a t f) (hb : Mem b t g) : Mem (sub a b) t (f - g) := fun h => by
  unfold TM.sub at h ⊢
  obtain ⟨ho, e, e0, e1, e2, e3, er⟩ := mk6_ok h
  rw [Bool.and_eq_true] at ho
  have ha := ha ho.1; have hb := hb ho.2
  unfold ev at *; rw [e, e0, e1, e2, e3, er]; simp only [z_add, z_sub, Int.cast_add, Int.cast_sub]
  have := abs_sub _ _ |>.trans (add_le_add ha hb)
  refine le_trans (le_of_eq ?_) this; congr 1; ring
theorem Mem.addc (ha : Mem a t f) (k : I64 BB) : Mem (addc a k) t (f + k.z / 2 ^ 26) := fun h => by
  unfold TM.addc at h ⊢
  obtain ⟨ho, e, e0, e1, e2, e3, er⟩ := mk6_ok h
  have ha := ha ho
  unfold ev at *; rw [e, e0, e1, e2, e3, er]; simp only [z_add, Int.cast_add]
  refine le_trans (le_of_eq ?_) ha; congr 1; ring
theorem z_nw (x : I64 BB) : (nw x).z = -x.z := by
  have := z_sub (⟨0, by decide⟩ : I64 0) x (by decide)
  unfold nw; show (I64.sub (⟨0, by decide⟩ : I64 0) x).z = _
  rw [this]; show (0 : ℤ) - x.z = _; ring
theorem Mem.neg (ha : Mem a t f) : Mem (neg a) t (-f) := fun h => by
  have ha := ha h
  unfold ev TM.neg at *; simp only [z_nw, Int.cast_neg]
  rw [← abs_neg]; refine le_trans (le_of_eq ?_) ha; congr 1; ring
theorem Mem.muli (ha : Mem a t f) (k : I64 8) : Mem (muli a k) t (f * k.z) := fun h => by
  unfold TM.muli at h ⊢
  obtain ⟨ho, e, e0, e1, e2, e3, er⟩ := mk6_ok h
  have ha := ha ho
  unfold ev at *; rw [e, e0, e1, e2, e3, er]; simp only [z_mul, Int.cast_mul, abz]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ha (abs_nonneg (k.z : ℝ))); rw [← abs_mul]; congr 1; ring

/-- rounding of the five coefficients -/
theorem rnd (ht : Cube t) {P : ℝ} (hP : 0 < P) {c x0 x1 x2 x3 c' x0' x1' x2' x3' : ℝ} (hc : P * c' ≤ c ∧ c < P * c' + P) (h0 : P * x0' ≤ x0 ∧ x0 < P * x0' + P) (h1 : P * x1' ≤ x1 ∧ x1 < P * x1' + P)
    (h2 : P * x2' ≤ x2 ∧ x2 < P * x2' + P) (h3 : P * x3' ≤ x3 ∧ x3 < P * x3' + P) :
    |(c + (x0 * t 0 + x1 * t 1 + x2 * t 2 + x3 * t 3)) - P * (c' + (x0' * t 0 + x1' * t 1 + x2' * t 2 + x3' * t 3))| ≤ 5 * P := by
  have l := lin_le ht (x0 - P * x0') (x1 - P * x1') (x2 - P * x2') (x3 - P * x3')
  have k : ∀ {x y : ℝ}, P * y ≤ x ∧ x < P * y + P → |x - P * y| ≤ P := fun h => abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  have s := abs_add_le (c - P * c') ((x0 - P * x0') * t 0 + (x1 - P * x1') * t 1 + (x2 - P * x2') * t 2 + (x3 - P * x3') * t 3)
  calc _ = |(c - P * c') + ((x0 - P * x0') * t 0 + (x1 - P * x1') * t 1 + (x2 - P * x2') * t 2 + (x3 - P * x3') * t 3)| := by congr 1; ring
    _ ≤ _ := by linarith [k hc, k h0, k h1, k h2, k h3]

theorem Mem.mulk (ht : Cube t) (ha : Mem a t f) (s : ℕ) (k : I64 2147483648) (hs) : Mem (mulk s a k hs) t (f * (k.z / 2 ^ s)) := by
  unfold TM.mulk
  refine mk6_mem fun ho => ?_
  have ha := ha ho
  have p : (0 : ℝ) < 2 ^ s := by positivity
  have c := fl s (a.c.mul k) hs; have c0 := fl s (a.l0.mul k) hs; have c1 := fl s (a.l1.mul k) hs; have c2 := fl s (a.l2.mul k) hs; have c3 := fl s (a.l3.mul k) hs
  have cr := fl s (a.r.mul (ab k)) hs
  have o : ((⟨6, by decide⟩ : I64 6).z : ℝ) = 6 := by norm_num [z]; rfl
  unfold ev at *; simp only [z_mul, z_add, Int.cast_mul, Int.cast_add, abz, o] at *
  have R := rnd ht p c c0 c1 c2 c3
  have A : |2 ^ 26 * f * k.z - (a.c.z * k.z + (a.l0.z * k.z * t 0 + a.l1.z * k.z * t 1 + a.l2.z * k.z * t 2 + a.l3.z * k.z * t 3))| ≤ a.r.z * |(k.z : ℝ)| := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ha (abs_nonneg (k.z : ℝ))); rw [← abs_mul]; congr 1; ring
  have T := abs_add_le _ _ |>.trans (add_le_add A R)
  rw [← mul_le_mul_iff_right₀ p, ← abs_of_pos p, ← abs_mul, abs_of_pos p]
  refine le_trans (le_of_eq ?_) (T.trans ?_)
  · congr 1; field_simp; ring
  · nlinarith [cr.2]

theorem fin4 {P X V R Y B : ℝ} (hP : 0 < P) (T : |Y - P * V| ≤ B) (hY : Y = P * X) (hB : B ≤ P * R) : |X - V| ≤ R := by
  rw [← mul_le_mul_iff_right₀ hP]
  have : |Y - P * V| = P * |X - V| := by rw [hY, ← mul_sub, abs_mul, abs_of_pos hP]
  linarith
/-- the exact part of a product -/
theorem dev_mul {c1 c2 u v L1 L2 e1 e2 r1 r2 S : ℝ} (h1 : |u + e1| ≤ L1) (h2 : |v + e2| ≤ L2) (k1 : |e1| ≤ r1) (k2 : |e2| ≤ r2) (hS : S = (c1 + (u + e1)) * (c2 + (v + e2))) :
    |S - (c1 * c2 + (c1 * v + c2 * u))| ≤ |c1| * r2 + |c2| * r1 + L1 * L2 := by
  have e : S - (c1 * c2 + (c1 * v + c2 * u)) = c1 * e2 + c2 * e1 + (u + e1) * (v + e2) := by rw [hS]; ring
  rw [e]
  have a := abs_add_le (c1 * e2 + c2 * e1) ((u + e1) * (v + e2))
  have b := abs_add_le (c1 * e2) (c2 * e1)
  rw [abs_mul, abs_mul] at b; rw [abs_mul (u + e1)] at a
  have m := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  linarith [mul_le_mul_of_nonneg_left k2 (abs_nonneg c1), mul_le_mul_of_nonneg_left k1 (abs_nonneg c2)]

theorem Mem.mul (ht : Cube t) (ha : Mem a t f) (hb : Mem b t g) : Mem (mul a b) t (f * g) := by
  unfold TM.mul
  refine mk6_mem fun ho => ?_
  rw [Bool.and_eq_true] at ho
  obtain ⟨oa, La⟩ := L31_z ho.1; obtain ⟨ob, Lb⟩ := L31_z ho.2
  have da := ha.dev ht oa; have db := hb.dev ht ob
  have ha := ha oa; have hb := hb ob
  have p : (0 : ℝ) < 2 ^ 26 := by positivity
  have c := fl 26 (a.c.mul b.c) (by decide); have c0 := fl 26 ((a.c.mul b.l0).add (b.c.mul a.l0)) (by decide); have c1 := fl 26 ((a.c.mul b.l1).add (b.c.mul a.l1)) (by decide)
  have c2 := fl 26 ((a.c.mul b.l2).add (b.c.mul a.l2)) (by decide); have c3 := fl 26 ((a.c.mul b.l3).add (b.c.mul a.l3)) (by decide)
  have cr := fl 26 ((((ab a.c).mul b.r).add ((ab b.c).mul a.r)).add (a.L31.mul b.L31)) (by decide)
  have o : ((⟨6, by decide⟩ : I64 6).z : ℝ) = 6 := by norm_num [z]; rfl
  rw [← La] at da; rw [← Lb] at db
  unfold ev at *; simp only [z_mul, z_add, Int.cast_mul, Int.cast_add, abz, o] at *
  have R := rnd ht p c c0 c1 c2 c3
  set u := a.l0.z * t 0 + a.l1.z * t 1 + a.l2.z * t 2 + a.l3.z * t 3 with hu
  set v := b.l0.z * t 0 + b.l1.z * t 1 + b.l2.z * t 2 + b.l3.z * t 3 with hv
  have A := dev_mul (c1 := a.c.z) (c2 := b.c.z) (u := u) (v := v) (e1 := 2 ^ 26 * f - (a.c.z + u)) (e2 := 2 ^ 26 * g - (b.c.z + v)) (S := 2 ^ 26 * f * (2 ^ 26 * g))
    (by convert da using 2; ring) (by convert db using 2; ring) ha hb (by ring)
  have T := abs_add_le _ _ |>.trans (add_le_add A R)
  have h1 := cr.2
  refine fin4 p (le_trans (le_of_eq ?_) T) (Y := 2 ^ 26 * f * (2 ^ 26 * g)) (by ring) (by clear * - h1; linarith)
  congr 1; rw [hu, hv]; ring

theorem Mem.sqr (ht : Cube t) (ha : Mem a t f) : Mem (sqr a) t (f ^ 2) := by
  unfold TM.sqr
  refine mk6_mem fun ho => ?_
  obtain ⟨oa, La⟩ := L31_z ho
  have da := ha.dev ht oa
  have ha := ha oa
  have p : (0 : ℝ) < 2 ^ 27 := by positivity
  have c := fl 27 (((a.c.mul a.c).add (a.c.mul a.c)).add (a.L31.mul a.L31)) (by decide); have c0 := fl 25 (a.c.mul a.l0) (by decide); have c1 := fl 25 (a.c.mul a.l1) (by decide)
  have c2 := fl 25 (a.c.mul a.l2) (by decide); have c3 := fl 25 (a.c.mul a.l3) (by decide)
  have cr := fl 25 ((ab a.c).mul a.r) (by decide); have cq := fl 27 (a.L31.mul a.L31) (by decide)
  have o : ((⟨7, by decide⟩ : I64 7).z : ℝ) = 7 := by norm_num [z]; rfl
  rw [← La] at da
  unfold ev at *; simp only [z_mul, z_add, Int.cast_mul, Int.cast_add, abz, o] at *
  have q : ∀ {x y : ℝ}, 2 ^ 25 * y ≤ x ∧ x < 2 ^ 25 * y + 2 ^ 25 → 2 ^ 27 * y ≤ 4 * x ∧ 4 * x < 2 ^ 27 * y + 2 ^ 27 := fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have R := rnd ht p c (q c0) (q c1) (q c2) (q c3)
  set u := a.l0.z * t 0 + a.l1.z * t 1 + a.l2.z * t 2 + a.l3.z * t 3 with hu
  set l : ℝ := 2 ^ 26 * f - a.c.z with hl
  set Q : ℝ := (a.L31.z : ℝ) * a.L31.z with hQ
  have sq : l ^ 2 ≤ Q := by rw [hQ, ← sq, ← sq_abs l]; exact pow_le_pow_left₀ (abs_nonneg _) da 2
  have A : |2 * (2 ^ 26 * f) ^ 2 - (a.c.z * a.c.z + a.c.z * a.c.z + Q + 4 * a.c.z * u)| ≤ 4 * (|(a.c.z : ℝ)| * a.r.z) + Q := by
    have e : 2 * (2 ^ 26 * f) ^ 2 - (a.c.z * a.c.z + a.c.z * a.c.z + Q + 4 * a.c.z * u) = 4 * (a.c.z * (2 ^ 26 * f - (a.c.z + u))) + (2 * l ^ 2 - Q) := by rw [hl]; ring
    rw [e]
    have a1 := abs_add_le (4 * (a.c.z * (2 ^ 26 * f - (a.c.z + u)))) (2 * l ^ 2 - Q)
    have a2 : |2 * l ^ 2 - Q| ≤ Q := abs_le.2 ⟨by linarith [sq_nonneg l], by linarith⟩
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at a1
    linarith [mul_le_mul_of_nonneg_left ha (abs_nonneg (a.c.z : ℝ))]
  have T := abs_add_le _ _ |>.trans (add_le_add A R)
  have h1 := cr.2; have h2 := cq.2
  clear_value Q
  refine fin4 p (le_trans (le_of_eq ?_) T) (Y := 2 * (2 ^ 26 * f) ^ 2) (by ring) (by clear * - h1 h2; linarith)
  congr 1; rw [hu]; ring

theorem cap_z {n : ℕ} {x : I64 n} (h : ((cap x).v == x.v) = true) : (cap x).z = x.z := by
  rw [beq_iff_eq] at h; unfold z; rw [h]
theorem toR {n : ℕ} {x : I64 n} (h : (1 : Int64) ≤ x.v) : (1 : ℝ) ≤ x.z := by exact_mod_cast one_le_z x h

/-- the remainder of a quotient -/
theorem div_real {S A G ac la ea q lq bc lb eb m E F r : ℝ} (hm : 0 < m) (hG : m ≤ G) (eA : A = ac + la + ea) (eG : G = bc + lb + eb) {w0 w1 LQ LB ra rb : ℝ} (hS : 0 ≤ S)
    (h0 : |S * ac - q * bc| ≤ w0) (h1 : |S * la - (q * lb + bc * lq)| ≤ w1) (h2 : |ea| ≤ ra) (h3 : |eb| ≤ rb) (h4 : |lq| ≤ LQ) (h5 : |lb + eb| ≤ LB)
    (hE : w0 + w1 + S * ra ≤ E) (hF : |q| * rb + LQ * LB ≤ F) (hr : E + F ≤ m * r) : |S * (A / G) - (q + lq)| ≤ r := by
  have g : 0 < G := hm.trans_le hG
  have e : S * (A / G) - (q + lq) = ((S * ac - q * bc) + (S * la - (q * lb + bc * lq)) + S * ea + -(q * eb) + -(lq * (lb + eb))) / G := by
    rw [eq_div_iff g.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ g.ne', eA, eG]; ring
  rw [e, abs_div, abs_of_pos g, div_le_iff₀ g]
  have a1 := abs_add_le ((S * ac - q * bc) + (S * la - (q * lb + bc * lq)) + S * ea + -(q * eb)) (-(lq * (lb + eb)))
  have a2 := abs_add_le ((S * ac - q * bc) + (S * la - (q * lb + bc * lq)) + S * ea) (-(q * eb))
  have a3 := abs_add_le ((S * ac - q * bc) + (S * la - (q * lb + bc * lq))) (S * ea)
  have a4 := abs_add_le (S * ac - q * bc) (S * la - (q * lb + bc * lq))
  rw [abs_neg, abs_mul] at a1 a2; rw [abs_mul, abs_of_nonneg hS] at a3
  have m1 := mul_le_mul h4 h5 (abs_nonneg _) ((abs_nonneg _).trans h4)
  have m2 := mul_le_mul_of_nonneg_left h3 (abs_nonneg q)
  have m3 := mul_le_mul_of_nonneg_left h2 hS
  have tot : 0 ≤ m * r := by
    refine le_trans ?_ hr
    linarith [(abs_nonneg _).trans h0, (abs_nonneg _).trans h1, mul_nonneg hS ((abs_nonneg _).trans h2), mul_nonneg (abs_nonneg q) ((abs_nonneg _).trans h3), mul_nonneg ((abs_nonneg _).trans h4) ((abs_nonneg _).trans h5)]
  have r0 : 0 ≤ r := nonneg_of_mul_nonneg_right tot hm
  have := mul_le_mul_of_nonneg_left hG r0
  linarith

theorem dv_up {n m : ℕ} (x : I64 n) (y : I64 m) (hy) : (x.z : ℝ) ≤ y.z * ((dv x y hy).z + 1) := by linarith [(abs_lt.1 (tdv x y hy)).2]
theorem Mem.div (ht : Cube t) (ha : Mem a t f) (hb : Mem b t g) : Mem (div a b) t (f / g) := by
  unfold TM.div; simp only []
  split
  swap
  · exact fun h => by cases h
  rename_i hm
  generalize cutB (dv (a.c.mul S1) b.c hm.2).v = q
  generalize cutB (dv ((a.l0.mul S1).sub (q.mul b.l0)) b.c hm.2).v = q0
  generalize cutB (dv ((a.l1.mul S1).sub (q.mul b.l1)) b.c hm.2).v = q1
  generalize cutB (dv ((a.l2.mul S1).sub (q.mul b.l2)) b.c hm.2).v = q2
  generalize cutB (dv ((a.l3.mul S1).sub (q.mul b.l3)) b.c hm.2).v = q3
  generalize hQ : (⟨q, q0, q1, q2, q3, zz, true⟩ : TM) = Q
  refine mk6_mem fun ho => ?_
  simp only [Bool.and_eq_true] at ho
  obtain ⟨⟨⟨oa, ob⟩, oq⟩, ⟨⟨⟨o0, o1⟩, o2⟩, o3⟩, o4⟩ := ho
  have o0 := cap_z o0; have o1 := cap_z o1; have o2 := cap_z o2; have o3 := cap_z o3; have o4 := cap_z o4
  obtain ⟨ob, Lb⟩ := L31_z ob; obtain ⟨-, LQ⟩ := L31_z oq
  have db := hb.dev ht ob; have lb := hb.lo_le ht ob
  have ha := ha oa; have hb := hb ob
  have m1 := toR hm.1
  have o : ((⟨1, by decide⟩ : I64 1).z : ℝ) = 1 := by norm_num [z]; rfl
  have s1 : (S1.z : ℝ) = 2 ^ 26 := by norm_num [z]; rfl
  have zq := z_L Q
  have lq := lin_le ht q0.z q1.z q2.z q3.z
  rw [← LQ] at zq
  rw [← Lb] at db
  rw [show Q.l0 = q0 by rw [← hQ], show Q.l1 = q1 by rw [← hQ], show Q.l2 = q2 by rw [← hQ], show Q.l3 = q3 by rw [← hQ]] at zq
  have k0 := lin_le ht (2 ^ 26 * a.l0.z - (q.z * b.l0.z + q0.z * b.c.z)) (2 ^ 26 * a.l1.z - (q.z * b.l1.z + q1.z * b.c.z)) (2 ^ 26 * a.l2.z - (q.z * b.l2.z + q2.z * b.c.z)) (2 ^ 26 * a.l3.z - (q.z * b.l3.z + q3.z * b.c.z))
  have k1 : 2 ^ 26 * (a.l0.z * t 0 + a.l1.z * t 1 + a.l2.z * t 2 + a.l3.z * t 3) - (q.z * (b.l0.z * t 0 + b.l1.z * t 1 + b.l2.z * t 2 + b.l3.z * t 3) + b.c.z * (q0.z * t 0 + q1.z * t 1 + q2.z * t 2 + q3.z * t 3)) =
    (2 ^ 26 * a.l0.z - (q.z * b.l0.z + q0.z * b.c.z)) * t 0 + (2 ^ 26 * a.l1.z - (q.z * b.l1.z + q1.z * b.c.z)) * t 1 + (2 ^ 26 * a.l2.z - (q.z * b.l2.z + q2.z * b.c.z)) * t 2 + (2 ^ 26 * a.l3.z - (q.z * b.l3.z + q3.z * b.c.z)) * t 3 := by ring
  rw [show f / g = 2 ^ 26 * f / (2 ^ 26 * g) from (mul_div_mul_left _ _ (by norm_num)).symm]
  refine div_real (S := 2 ^ 26) (A := 2 ^ 26 * f) (G := 2 ^ 26 * g) (m := (b.lo.z : ℝ)) (ac := a.c.z) (la := a.l0.z * t 0 + a.l1.z * t 1 + a.l2.z * t 2 + a.l3.z * t 3)
    (ea := 2 ^ 26 * f - ev a t) (q := q.z) (bc := b.c.z) (lb := b.l0.z * t 0 + b.l1.z * t 1 + b.l2.z * t 2 + b.l3.z * t 3) (eb := 2 ^ 26 * g - ev b t) (LQ := Q.L31.z) (LB := b.L31.z) (ra := a.r.z) (rb := b.r.z)
    (by linarith) lb (by unfold ev; ring) (by unfold ev; ring) (by positivity) le_rfl
    (w1 := |(2 ^ 26 * a.l0.z - (q.z * b.l0.z + q0.z * b.c.z) : ℝ)| + |(2 ^ 26 * a.l1.z - (q.z * b.l1.z + q1.z * b.c.z) : ℝ)| + (|(2 ^ 26 * a.l2.z - (q.z * b.l2.z + q2.z * b.c.z) : ℝ)| + |(2 ^ 26 * a.l3.z - (q.z * b.l3.z + q3.z * b.c.z) : ℝ)|))
    ?_ ha hb (lq.trans ?_) ?_ le_rfl le_rfl ?_
  · rw [k1]; exact k0
  · rw [zq]; exact le_add_of_nonneg_right (abs_nonneg _)
  · have e : b.l0.z * t 0 + b.l1.z * t 1 + b.l2.z * t 2 + b.l3.z * t 3 + (2 ^ 26 * g - ev b t) = 2 ^ 26 * g - b.c.z := by unfold ev; ring
    rw [e]; exact db
  · rw [z_add _ (⟨1, by decide⟩ : I64 1), Int.cast_add, o]
    refine le_trans (le_of_eq ?_) (dv_up _ _ _)
    simp only [z_add, z_sub, z_mul, o0, o1, o2, o3, o4, Int.cast_add, Int.cast_sub, Int.cast_mul, abz, s1]
    ring_nf
end TM
end SigmaFifteen.FarR.Pair
