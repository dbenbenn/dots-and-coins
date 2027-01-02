import Solutions.Sigma14.PartG0
import Solutions.Sigma14.Tor
/-!
# Boxes of positions: conditions tested at the corners
-/
set_option autoImplicit false
namespace SigmaFourteen.PartG
open MeasureTheory Set PartC1 PartC2 Check PartD

noncomputable section
set_option maxRecDepth 20000

/-- the point of the box with the coordinates `s, t` -/
def pt (x0 w1 w2 : PQ) (s t : ℝ) : PQ := x0 + (s * w1.1 + t * w2.1, s * w1.2 + t * w2.2)
/-- the affine function with the values `f0, f1, f2` at the centre and at the corners `w1, w2` -/
def af (f0 f1 f2 s t : ℝ) : ℝ := f0 + s * (f1 - f0) + t * (f2 - f0)

lemma lin_le {s t e1 e2 R : ℝ} (hst : |s| + |t| ≤ 1) (h1 : |e1| ≤ R) (h2 : |e2| ≤ R) : |s * e1 + t * e2| ≤ R := by
  have hR : 0 ≤ R := (abs_nonneg _).trans h1
  calc _ ≤ |s * e1| + |t * e2| := abs_add_le _ _
    _ = |s| * |e1| + |t| * |e2| := by rw [abs_mul, abs_mul]
    _ ≤ |s| * R + |t| * R := by gcongr
    _ = (|s| + |t|) * R := by ring
    _ ≤ _ := mul_le_of_le_one_left hR hst

lemma nsq_box {w1 w2 : PQ} {s t M : ℝ} (hst : |s| + |t| ≤ 1) (h1 : nsq w1 = M) (h2 : nsq w2 = M) : nsq (s * w1.1 + t * w2.1, s * w1.2 + t * w2.2) ≤ M := by
  have hM : 0 ≤ M := h1 ▸ PartA1.nsq_nonneg _
  have e : nsq (s * w1.1 + t * w2.1, s * w1.2 + t * w2.2) = s ^ 2 * nsq w1 + t ^ 2 * nsq w2 + 2 * (s * t) * ip w1 w2 := by simp only [nsq, ip]; ring
  have hi : |ip w1 w2| ≤ M := by
    refine abs_le_of_sq_le_sq ?_ hM
    have : ip w1 w2 ^ 2 ≤ nsq w1 * nsq w2 := by simp only [nsq, ip]; nlinarith [sq_nonneg (w1.1 * w2.2 - w1.2 * w2.1)]
    rw [h1, h2] at this; nlinarith
  have a : 2 * (s * t) * ip w1 w2 ≤ 2 * (|s| * |t|) * M := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_two]; gcongr
  rw [e, h1, h2, ← sq_abs s, ← sq_abs t]
  have : (|s| + |t|) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hst
  nlinarith

variable {x0 w1 w2 l y : PQ} {s t M m ε : ℝ}

lemma nsq_pt (x0 w1 w2 l : PQ) (s t : ℝ) : nsq (pt x0 w1 w2 s t + l) = nsq (x0 + l) + s * (2 * ip (x0 + l) w1) + t * (2 * ip (x0 + l) w2) +
    nsq (s * w1.1 + t * w2.1, s * w1.2 + t * w2.2) := by simp only [pt, nsq, ip, Prod.fst_add, Prod.snd_add]; ring
lemma ip_pt (x0 w1 w2 l y : PQ) (s t : ℝ) : ip y (pt x0 w1 w2 s t + l) = ip y (x0 + l) + s * ip y w1 + t * ip y w2 := by
  simp only [pt, ip, Prod.fst_add, Prod.snd_add]; ring
lemma nsq_plus (a b : PQ) : nsq (a + b) = nsq a + 2 * ip a b + nsq b := by simp only [nsq, ip, Prod.fst_add, Prod.snd_add]; ring
lemma nsq_minus (a b : PQ) : nsq (a - b) = nsq a - 2 * ip a b + nsq b := by simp only [nsq, ip, Prod.fst_sub, Prod.snd_sub]; ring
lemma ip_plus (y a b : PQ) : ip y (a + b) = ip y a + ip y b := by simp only [ip, Prod.fst_add, Prod.snd_add]; ring
lemma ip_minus (y a b : PQ) : ip y (a - b) = ip y a - ip y b := by simp only [ip, Prod.fst_sub, Prod.snd_sub]; ring

/-- near at the four corners -/
lemma near_box (hst : |s| + |t| ≤ 1) (h1 : nsq w1 = M) (h2 : nsq w2 = M)
    (c1 : nsq (x0 + l + w1) + ε ≤ 2 * m * ip y (x0 + l + w1)) (c2 : nsq (x0 + l + w2) + ε ≤ 2 * m * ip y (x0 + l + w2))
    (c3 : nsq (x0 + l - w1) + ε ≤ 2 * m * ip y (x0 + l - w1)) (c4 : nsq (x0 + l - w2) + ε ≤ 2 * m * ip y (x0 + l - w2)) :
    nsq (pt x0 w1 w2 s t + l) + ε ≤ 2 * m * ip y (pt x0 w1 w2 s t + l) := by
  rw [nsq_plus, ip_plus] at c1 c2
  rw [nsq_minus, ip_minus] at c3 c4
  rw [nsq_pt, ip_pt]
  have hb := nsq_box (s := s) (t := t) hst h1 h2
  rw [h1] at c1 c3
  rw [h2] at c2 c4
  have := (abs_le.1 (lin_le (s := s) (t := t) (e1 := 2 * ip (x0 + l) w1 - 2 * m * ip y w1) (e2 := 2 * ip (x0 + l) w2 - 2 * m * ip y w2)
    (R := 2 * m * ip y (x0 + l) - nsq (x0 + l) - M - ε) hst (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩))).2
  linarith

/-- far at the four corners -/
lemma far_box (hst : |s| + |t| ≤ 1) (h1 : nsq w1 = M) (h2 : nsq w2 = M)
    (c1 : 2 * m * ip y (x0 + l + w1) + ε + M ≤ nsq (x0 + l + w1)) (c2 : 2 * m * ip y (x0 + l + w2) + ε + M ≤ nsq (x0 + l + w2))
    (c3 : 2 * m * ip y (x0 + l - w1) + ε + M ≤ nsq (x0 + l - w1)) (c4 : 2 * m * ip y (x0 + l - w2) + ε + M ≤ nsq (x0 + l - w2)) :
    2 * m * ip y (pt x0 w1 w2 s t + l) + ε ≤ nsq (pt x0 w1 w2 s t + l) := by
  rw [nsq_plus, ip_plus] at c1 c2
  rw [nsq_minus, ip_minus] at c3 c4
  rw [nsq_pt, ip_pt]
  have hb := PartA1.nsq_nonneg (s * w1.1 + t * w2.1, s * w1.2 + t * w2.2)
  rw [h1] at c1 c3
  rw [h2] at c2 c4
  have := (abs_le.1 (lin_le (s := s) (t := t) (e1 := 2 * ip (x0 + l) w1 - 2 * m * ip y w1) (e2 := 2 * ip (x0 + l) w2 - 2 * m * ip y w2)
    (R := nsq (x0 + l) - 2 * m * ip y (x0 + l) - ε) hst (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩))).1
  linarith

/-! ### The integers -/

/-- the integers of the box -/
structure BOK (b : Bp) (x0 w1 w2 : PQ) : Prop where
  e0 : xr b.p0 b.q0 = x0
  e1 : xr b.p1 b.q1 = x0 + w1
  e2 : xr b.p2 b.q2 = x0 + w2
  e3 : xr b.p3 b.q3 = x0 - w1
  e4 : xr b.p4 b.q4 = x0 - w2
  m1 : nsq w1 = (b.M : ℝ) / 2 ^ 80
  m2 : nsq w2 = (b.M : ℝ) / 2 ^ 80

/-- twice the bias -/
def B2 : ℕ := Nat.mul (nat_lit 2) B
lemma eB2 : ((B2 : ℕ) : ℝ) = 32 * 2 ^ 40 := by
  have : B2 = 35184372088832 := rfl
  rw [this]; norm_num
def e60 : ℕ := E60
lemma ee60 : ((e60 : ℕ) : ℝ) = 2 ^ 60 := by
  have : e60 = 1152921504606846976 := rfl
  rw [this]; norm_num

lemma nq_eq (Zp Zq : ℕ) : nq Zp Zq = absd Zp B2 * absd Zp B2 + 3 * (absd Zq B2 * absd Zq B2) := rfl
lemma ln_eq (V Zp Zq : ℕ) : ln V Zp Zq = 512 * Zp + V * Zq - B2 * (512 + V) := rfl
lemma nr1_eq (V m Zp Zq : ℕ) : nr1 V m Zp Zq = Nat.ble (512 * nq Zp Zq + e60) (2 * m * ln V Zp Zq) := rfl
lemma fr1_eq (M V m Zp Zq : ℕ) : fr1 M V m Zp Zq = Nat.ble (2 * m * ln V Zp Zq + e60 + 512 * M) (512 * nq Zp Zq) := rfl
lemma sf1_eq (M V Zp Zq : ℕ) : sf1 M V Zp Zq = sf2 (512 * nq Zp Zq - (512 * M + e60)) (ln V Zp Zq) := rfl
lemma absd_real (a b : ℕ) : ((absd a b : ℕ) : ℝ) = |(a : ℝ) - b| := absd_cast a b

lemma nq_real (P Q a b : ℕ) : (nq (P + a) (Q + b) : ℝ) = nsq (xr P Q + xr a b) * 2 ^ 80 := by
  rw [nq_eq]; push_cast
  rw [absd_real, absd_real, abs_mul_abs_self, abs_mul_abs_self, eB2]
  push_cast; simp only [nsq, xr, Prod.fst_add, Prod.snd_add]; ring

lemma ln_real (V P Q a b : ℕ) : (ln V (P + a) (Q + b) : ℝ) = max (ip (dV V) (xr P Q + xr a b)) 0 * 2 ^ 49 := by
  rw [ln_eq]
  refine Eq.trans (sub_cast_max _ _) (max_scale _ _ _ (by positivity) ?_)
  push_cast; rw [eB2]; simp only [ip, dV, dir, xr, Prod.fst_add, Prod.snd_add]; ring

lemma le_ln (V P Q a b : ℕ) : ip (dV V) (xr P Q + xr a b) * 2 ^ 49 ≤ (ln V (P + a) (Q + b) : ℝ) := by
  rw [ln_real]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

lemma cnd_eq (c : Bool) (a b : ℕ) : cnd c a b = if c = true then a else b := by cases c <;> rfl
lemma and2_iff {x y : Bool} : and2 x y = true ↔ x = true ∧ y = true := by cases x <;> simp [and2]
lemma and4_iff {x y z w : Bool} : and4 x y z w = true ↔ x = true ∧ y = true ∧ z = true ∧ w = true := by unfold and4; rw [and2_iff, and2_iff, and2_iff]
lemma sf2_spec {A L k : ℕ} (hk : k ≤ sf2 A L) (hk0 : 0 < k) : 2 * k * L ≤ A ∧ 0 < A := by
  unfold sf2 at hk
  rw [cnd_eq] at hk
  simp only [Nat.ble_eq] at hk
  split_ifs at hk with h1
  · have h2 : k ≤ A / (2 * L) := hk
    rw [Nat.le_div_iff_mul_le (by omega)] at h2
    have h3 : 0 < k * (2 * L) := by positivity
    have h4 : k * (2 * L) = 2 * k * L := by ring
    omega
  · have hL0 : L = 0 := by omega
    rw [cnd_eq] at hk; simp only [Nat.ble_eq] at hk
    split_ifs at hk with h2
    · rw [hL0]; omega
    · omega

lemma nr1_real {V m P Q a b : ℕ} (h : nr1 V m (P + a) (Q + b) = true) :
    nsq (xr P Q + xr a b) + 2 ^ (-(29 : ℤ)) ≤ 2 * ((m : ℝ) / 2 ^ 40) * ip (dV V) (xr P Q + xr a b) := by
  have h1 : 512 * nq (P + a) (Q + b) + e60 ≤ 2 * m * ln V (P + a) (Q + b) := by
    rw [nr1_eq, Nat.ble_eq] at h; exact h
  have h2 : 512 * (nq (P + a) (Q + b) : ℝ) + (e60 : ℝ) ≤ 2 * m * ln V (P + a) (Q + b) := by exact_mod_cast h1
  rw [nq_real, ln_real] at h2
  have hn := PartA1.nsq_nonneg (xr P Q + xr a b)
  generalize nsq (xr P Q + xr a b) = N at *
  generalize ip (dV V) (xr P Q + xr a b) = L at *
  have hL : 0 < L := by
    by_contra hh
    rw [max_eq_right (not_lt.1 hh)] at h2
    have : 0 ≤ N * 2 ^ 80 := by positivity
    have h60 := ee60
    have : (0 : ℝ) < 2 ^ 60 := by positivity
    linarith
  rw [max_eq_left hL.le] at h2
  have e : (2 : ℝ) ^ (-(29 : ℤ)) * 2 ^ 89 = (e60 : ℝ) := by rw [ee60]; norm_num
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 89)
  calc _ = 512 * (N * 2 ^ 80) + 2 ^ (-(29 : ℤ)) * 2 ^ 89 := by ring
    _ ≤ 2 * m * (L * 2 ^ 49) := by rw [e]; exact h2
    _ = _ := by ring

lemma fr1_real {M V m P Q a b : ℕ} (h : fr1 M V m (P + a) (Q + b) = true) :
    2 * ((m : ℝ) / 2 ^ 40) * ip (dV V) (xr P Q + xr a b) + 2 ^ (-(29 : ℤ)) + (M : ℝ) / 2 ^ 80 ≤ nsq (xr P Q + xr a b) := by
  have h1 : 2 * m * ln V (P + a) (Q + b) + e60 + 512 * M ≤ 512 * nq (P + a) (Q + b) := by
    rw [fr1_eq, Nat.ble_eq] at h; exact h
  have h2 : 2 * m * (ln V (P + a) (Q + b) : ℝ) + e60 + 512 * M ≤ 512 * nq (P + a) (Q + b) := by exact_mod_cast h1
  have h3 := mul_le_mul_of_nonneg_left (le_ln V P Q a b) (by positivity : (0 : ℝ) ≤ 2 * m)
  rw [nq_real] at h2
  generalize nsq (xr P Q + xr a b) = N at *
  generalize ip (dV V) (xr P Q + xr a b) = L at *
  have e : (2 : ℝ) ^ (-(29 : ℤ)) * 2 ^ 89 = (e60 : ℝ) := by rw [ee60]; norm_num
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 89)
  calc _ = 2 * m * (L * 2 ^ 49) + 2 ^ (-(29 : ℤ)) * 2 ^ 89 + 512 * M := by ring
    _ ≤ 512 * (N * 2 ^ 80) := by rw [e]; linarith
    _ = _ := by ring

variable {b : Bp} {c : Cp} {V k : ℕ}

lemma BOK.corner (h : BOK b x0 w1 w2) (l : PQ) : xr b.p1 b.q1 + l = x0 + l + w1 ∧ xr b.p2 b.q2 + l = x0 + l + w2 ∧
    xr b.p3 b.q3 + l = x0 + l - w1 ∧ xr b.p4 b.q4 + l = x0 + l - w2 := by
  rw [h.e1, h.e2, h.e3, h.e4]; exact ⟨by abel, by abel, by abel, by abel⟩

lemma nr_real (h : BOK b x0 w1 w2) (hn : nr b c V k = true) (hst : |s| + |t| ≤ 1) :
    nsq (pt x0 w1 w2 s t + cpv c) + 2 ^ (-(29 : ℤ)) ≤ 2 * ((k : ℝ) / 2 ^ 40) * ip (dV V) (pt x0 w1 w2 s t + cpv c) := by
  obtain ⟨n1, n2, n3, n4⟩ := and4_iff.1 hn
  have a1 := nr1_real (P := b.p1) (Q := b.q1) (a := c.a) (b := c.b) n1
  have a2 := nr1_real (P := b.p2) (Q := b.q2) (a := c.a) (b := c.b) n2
  have a3 := nr1_real (P := b.p3) (Q := b.q3) (a := c.a) (b := c.b) n3
  have a4 := nr1_real (P := b.p4) (Q := b.q4) (a := c.a) (b := c.b) n4
  obtain ⟨e1, e2, e3, e4⟩ := h.corner (xr c.a c.b)
  rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4
  exact near_box hst h.m1 h.m2 a1 a2 a3 a4

lemma fr_real (h : BOK b x0 w1 w2) (hn : fr b c V k = true) (hst : |s| + |t| ≤ 1) :
    2 * ((k : ℝ) / 2 ^ 40) * ip (dV V) (pt x0 w1 w2 s t + cpv c) + 2 ^ (-(29 : ℤ)) ≤ nsq (pt x0 w1 w2 s t + cpv c) := by
  obtain ⟨n1, n2, n3, n4⟩ := and4_iff.1 hn
  have a1 := fr1_real (P := b.p1) (Q := b.q1) (a := c.a) (b := c.b) n1
  have a2 := fr1_real (P := b.p2) (Q := b.q2) (a := c.a) (b := c.b) n2
  have a3 := fr1_real (P := b.p3) (Q := b.q3) (a := c.a) (b := c.b) n3
  have a4 := fr1_real (P := b.p4) (Q := b.q4) (a := c.a) (b := c.b) n4
  obtain ⟨e1, e2, e3, e4⟩ := h.corner (xr c.a c.b)
  rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4
  exact far_box hst h.m1 h.m2 a1 a2 a3 a4

/-! ### Safe distances -/

lemma sf1_real {M V P Q a b k : ℕ} (hk : k ≤ sf1 M V (P + a) (Q + b)) (hk0 : 0 < k) :
    2 * ((k : ℝ) / 2 ^ 40) * ip (dV V) (xr P Q + xr a b) + 2 ^ (-(29 : ℤ)) + (M : ℝ) / 2 ^ 80 ≤ nsq (xr P Q + xr a b) := by
  rw [sf1_eq] at hk
  have hL := le_ln V P Q a b
  have hN := nq_real P Q a b
  generalize ln V (P + a) (Q + b) = L at *
  generalize nq (P + a) (Q + b) = N at *
  have key : 2 * k * L + e60 + 512 * M ≤ 512 * N := by
    have := sf2_spec hk hk0
    omega
  have h2 : 2 * k * (L : ℝ) + e60 + 512 * M ≤ 512 * N := by exact_mod_cast key
  have h3 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 * k)
  rw [hN] at h2
  generalize nsq (xr P Q + xr a b) = N' at *
  generalize ip (dV V) (xr P Q + xr a b) = L' at *
  have e : (2 : ℝ) ^ (-(29 : ℤ)) * 2 ^ 89 = (e60 : ℝ) := by rw [ee60]; norm_num
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 89)
  calc _ = 2 * k * (L' * 2 ^ 49) + 2 ^ (-(29 : ℤ)) * 2 ^ 89 + 512 * M := by ring
    _ ≤ 512 * (N' * 2 ^ 80) := by rw [e]; linarith
    _ = _ := by ring

lemma sf_real (h : BOK b x0 w1 w2) (hk : k ≤ sf b c V) (hk0 : 0 < k) (hst : |s| + |t| ≤ 1) :
    2 * ((k : ℝ) / 2 ^ 40) * ip (dV V) (pt x0 w1 w2 s t + cpv c) + 2 ^ (-(29 : ℤ)) ≤ nsq (pt x0 w1 w2 s t + cpv c) := by
  unfold sf at hk
  rw [nmin_eq, nmin_eq, nmin_eq, le_min_iff, le_min_iff, le_min_iff] at hk
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hk
  have a1 := sf1_real (P := b.p1) (Q := b.q1) (a := c.a) (b := c.b) n1 hk0
  have a2 := sf1_real (P := b.p2) (Q := b.q2) (a := c.a) (b := c.b) n2 hk0
  have a3 := sf1_real (P := b.p3) (Q := b.q3) (a := c.a) (b := c.b) n3 hk0
  have a4 := sf1_real (P := b.p4) (Q := b.q4) (a := c.a) (b := c.b) n4 hk0
  obtain ⟨e1, e2, e3, e4⟩ := h.corner (xr c.a c.b)
  rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4
  exact far_box hst h.m1 h.m2 a1 a2 a3 a4

lemma sfs_safe (h : BOK b x0 w1 w2) (hst : |s| + |t| ≤ 1) (cs : List Cp) : ∀ m : ℕ, sfs b V cs m ≤ m ∧
    Safe (Cs (pt x0 w1 w2 s t) cs) (vr V) ((sfs b V cs m : ℝ) / 2 ^ 40) := by
  induction cs with
  | nil => intro m; exact ⟨le_rfl, fun z hz => by simp [Cs] at hz, fun hz => by simp [Cs] at hz⟩
  | cons c cs ih =>
    intro m
    have e : sfs b V (c :: cs) m = sfs b V cs (nmin m (sf b c V)) := rfl
    rw [e, nmin_eq]
    obtain ⟨h1, h2⟩ := ih (min m (sf b c V))
    generalize sfs b V cs (min m (sf b c V)) = k at *
    refine ⟨h1.trans (min_le_left _ _), ?_⟩
    have hp : (0 : ℝ) < 2 ^ (-(29 : ℤ)) := by positivity
    have key := fun hk0 => sf_real (k := k) h (h1.trans (min_le_right _ _)) hk0 hst
    constructor
    · rintro z ⟨d, hd, rfl⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · rcases Nat.eq_zero_or_pos k with rfl | h0
        · simpa using PartA1.nsq_nonneg _
        · rw [← dV_eq]; linarith [key h0]
      · exact h2.1 _ ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, e'⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · rcases Nat.eq_zero_or_pos k with rfl | h0
        · simp
        · have h3 := key h0
          rw [← e'] at h3; simp [nsq, ip] at h3; norm_num at h3
      · exact h2.2 ⟨d, hd, e'⟩

end
end SigmaFourteen.PartG
