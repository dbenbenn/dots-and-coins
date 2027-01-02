import Solutions.Sigma14.PartD2
/-!
# The integer tests in real numbers
-/
set_option autoImplicit false
namespace SigmaFourteen.PartD
open MeasureTheory Set PartC2 Check

noncomputable section

/-- the point with the integer coordinates `P`, `Q` (bias 16) -/
def xr (P Q : ℕ) : PQ := ((P : ℝ) / 2 ^ 40 - 16, (Q : ℝ) / 2 ^ 40 - 16)
/-- the direction number `V` -/
def dV (V : ℕ) : PQ := dir ((V : ℝ) / 1536)

lemma absd_cast (a b : ℕ) : ((Nat.add (Nat.sub a b) (Nat.sub b a) : ℕ) : ℝ) = |(a : ℝ) - b| := by
  change (((a - b) + (b - a) : ℕ) : ℝ) = _
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.2 (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.2 (by exact_mod_cast h)

lemma ifn (c : Bool) (a b : ℕ) : @Bool.rec (fun _ => ℕ) b a c = if c = true then a else b := by cases c <;> rfl

lemma sub_cast_max (a b : ℕ) : ((Nat.sub a b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  change ((a - b : ℕ) : ℝ) = _
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right]; · simp
    exact sub_nonpos.2 (by exact_mod_cast h)
  · rw [Nat.cast_sub h, max_eq_left]
    exact sub_nonneg.2 (by exact_mod_cast h)

/-- the values passed on by `cq` -/
structure CQ (P Q V1 V2 a b N T1 T2 W1 W2 L1 L2 : ℕ) : Prop where
  N : (N : ℝ) = nsq (xr P Q + xr a b) * 2 ^ 80
  T : (T1 : ℝ) - T2 = ip (xr P Q + xr a b) (Jv (xr P Q)) * 2 ^ 80
  W : (W1 : ℝ) - W2 = ip (xr P Q + xr a b) (xr P Q) * 2 ^ 80
  L1 : (L1 : ℝ) = max (ip (dV V1) (xr P Q + xr a b)) 0 * 2 ^ 49
  L2 : (L2 : ℝ) = max (ip (dV V2) (xr P Q + xr a b)) 0 * 2 ^ 49

lemma max_scale (x y c : ℝ) (hc : 0 ≤ c) (h : x = y * c) : max x 0 = max y 0 * c := by
  rw [h, max_mul_of_nonneg _ _ hc, zero_mul]

lemma cq_spec (P Q V1 V2 a b : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∃ N T1 T2 W1 W2 L1 L2, cq P Q V1 V2 a b k = k N T1 T2 W1 W2 L1 L2 ∧ CQ P Q V1 V2 a b N T1 T2 W1 W2 L1 L2 := by
  refine ⟨_, _, _, _, _, _, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 := absd_cast (P + a) (2 * 17592186044416)
    have e2 := absd_cast (Q + b) (2 * 17592186044416)
    set X := Nat.add (Nat.sub (P + a) (2 * 17592186044416)) (Nat.sub (2 * 17592186044416) (P + a)) with hX
    set Y := Nat.add (Nat.sub (Q + b) (2 * 17592186044416)) (Nat.sub (2 * 17592186044416) (Q + b)) with hY
    change ((X * X + 3 * (Y * Y) : ℕ) : ℝ) = _
    push_cast at e1 e2 ⊢
    rw [e1, e2, abs_mul_abs_self, abs_mul_abs_self]
    simp only [nsq, xr, Prod.fst_add, Prod.snd_add]; ring
  · change ((3 * (P * (Q + b) + 2 * 17592186044416 * Q + 17592186044416 * (P + a)) : ℕ) : ℝ) -
      ((3 * (Q * (P + a) + 2 * 17592186044416 * P + 17592186044416 * (Q + b)) : ℕ) : ℝ) = _
    push_cast; simp only [ip, Jv, xr, Prod.fst_add, Prod.snd_add]; ring
  · change ((P * (P + a) + 3 * (Q * (Q + b)) + 8 * (17592186044416 * 17592186044416) : ℕ) : ℝ) -
      ((2 * 17592186044416 * (P + 3 * Q) + 17592186044416 * ((P + a) + 3 * (Q + b)) : ℕ) : ℝ) = _
    push_cast; simp only [ip, xr, Prod.fst_add, Prod.snd_add]; ring
  · refine (sub_cast_max (512 * (P + a) + V1 * (Q + b)) (2 * 17592186044416 * (512 + V1))).trans ?_
    refine max_scale _ _ _ (by positivity) ?_
    push_cast; simp only [ip, dV, dir, xr, Prod.fst_add, Prod.snd_add]; ring
  · refine (sub_cast_max (512 * (P + a) + V2 * (Q + b)) (2 * 17592186044416 * (512 + V2))).trans ?_
    refine max_scale _ _ _ (by positivity) ?_
    push_cast; simp only [ip, dV, dir, xr, Prod.fst_add, Prod.snd_add]; ring

/-- the slack terms of the tests -/
def GG (x0 z y : PQ) (hu hw m : ℝ) : ℝ := 2 * (hu * |ip z (Jv x0) - m * ip y (Jv x0)| + hw * |ip z x0 - m * ip y x0|)

lemma abs_scale {x y c : ℝ} (hc : 0 ≤ c) (h : x = y * c) : |x| = |y| * c := by rw [h, abs_mul, abs_of_nonneg hc]

lemma gg_cast {P Q V a b T1 T2 W1 W2 : ℕ} (hu hw m : ℕ) (hT : (T1 : ℝ) - T2 = ip (xr P Q + xr a b) (Jv (xr P Q)) * 2 ^ 80)
    (hW : (W1 : ℝ) - W2 = ip (xr P Q + xr a b) (xr P Q) * 2 ^ 80) :
    (gg P Q hu hw T1 T2 W1 W2 V m : ℝ) = GG (xr P Q) (xr P Q + xr a b) (dV V) (hu / 2 ^ 40) (hw / 2 ^ 40) (m / 2 ^ 40) * 2 ^ 129 := by
  have e1 := absd_cast (512 * T1 + m * (1536 * Q + V * 17592186044416)) (512 * T2 + m * (V * P + 1536 * 17592186044416))
  have e2 := absd_cast (512 * W1 + m * (17592186044416 * (512 + V))) (512 * W2 + m * (512 * P + V * Q))
  set X := Nat.add (Nat.sub (512 * T1 + m * (1536 * Q + V * 17592186044416)) (512 * T2 + m * (V * P + 1536 * 17592186044416)))
    (Nat.sub (512 * T2 + m * (V * P + 1536 * 17592186044416)) (512 * T1 + m * (1536 * Q + V * 17592186044416))) with hX
  set Y := Nat.add (Nat.sub (512 * W1 + m * (17592186044416 * (512 + V))) (512 * W2 + m * (512 * P + V * Q)))
    (Nat.sub (512 * W2 + m * (512 * P + V * Q)) (512 * W1 + m * (17592186044416 * (512 + V)))) with hY
  change ((2 * (hu * X + hw * Y) : ℕ) : ℝ) = _
  push_cast at e1 e2 ⊢
  have a1 : |512 * (T1 : ℝ) + m * (1536 * Q + V * 17592186044416) - (512 * T2 + m * (V * P + 27021597764222976))| =
      |ip (xr P Q + xr a b) (Jv (xr P Q)) - m / 2 ^ 40 * ip (dV V) (Jv (xr P Q))| * 2 ^ 89 := by
    refine abs_scale (by positivity) ?_
    have : (512 : ℝ) * T1 - 512 * T2 = 512 * (ip (xr P Q + xr a b) (Jv (xr P Q)) * 2 ^ 80) := by rw [← hT]; ring
    have e : ip (dV V) (Jv (xr P Q)) = (V * P - 1536 * Q) / 2 ^ 49 - (V - 1536) / 32 := by simp only [ip, dV, dir, xr, Jv]; ring
    rw [e]; linear_combination this
  have a2 : |512 * (W1 : ℝ) + m * (17592186044416 * (512 + V)) - (512 * W2 + m * (512 * P + V * Q))| =
      |ip (xr P Q + xr a b) (xr P Q) - m / 2 ^ 40 * ip (dV V) (xr P Q)| * 2 ^ 89 := by
    refine abs_scale (by positivity) ?_
    have : (512 : ℝ) * W1 - 512 * W2 = 512 * (ip (xr P Q + xr a b) (xr P Q) * 2 ^ 80) := by rw [← hW]; ring
    have e : ip (dV V) (xr P Q) = (512 * P + V * Q) / 2 ^ 49 - (512 + V) / 32 := by simp only [ip, dV, dir, xr]; ring
    rw [e]; linear_combination this
  norm_num at e1 e2 ⊢
  norm_num at a1 a2
  rw [e1, e2, GG, a1, a2]; ring

lemma GG_nonneg (x0 z y : PQ) {hu hw : ℝ} (m : ℝ) (h1 : 0 ≤ hu) (h2 : 0 ≤ hw) : 0 ≤ GG x0 z y hu hw m := by unfold GG; positivity

variable {P Q V a b N T1 T2 W1 W2 L hu hw qd m : ℕ}

lemma shlE (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma shrE (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b

lemma nearB_eq : nearB P Q hu hw qd N T1 T2 W1 W2 L V m =
    Nat.ble (Nat.shiftLeft (512 * N + 2305843009213693952 + qd) 40 + gg P Q hu hw T1 T2 W1 W2 V m) (Nat.shiftLeft (2 * m * L) 40) := rfl
lemma farB_eq (Lm : ℕ) : farB P Q hu hw N T1 T2 W1 W2 L Lm V m =
    Nat.ble (Nat.shiftLeft (2 * m * L + 2305843009213693952) 40 + gg P Q hu hw T1 T2 W1 W2 V m) (Nat.shiftLeft (512 * N + 2 * m * Lm) 40) := rfl
lemma mlow2_eq (m0 Lh : ℕ) : mlow2 P Q hu hw N T1 T2 W1 W2 L V m0 Lh =
    @Bool.rec (fun _ => ℕ) 0 (m0 - ((gg P Q hu hw T1 T2 W1 W2 V m0 + Nat.shiftLeft 2305843009213693952 40) / (2 * (Nat.shiftLeft L 40 - Lh)) + 1))
      (Nat.blt Lh (Nat.shiftLeft L 40)) := by
  unfold mlow2
  generalize gg P Q hu hw T1 T2 W1 W2 V m0 = G
  generalize Nat.blt Lh (Nat.shiftLeft L 40) = c
  have hE : Nat.shiftLeft EC 40 = Nat.shiftLeft 2305843009213693952 40 := by rw [show EC = 2305843009213693952 from rfl]
  rw [hE]
  generalize Nat.shiftLeft 2305843009213693952 40 = Y
  generalize Nat.shiftLeft L 40 = X
  cases c <;> rfl

lemma nearB_real (hN : (N : ℝ) = nsq (xr P Q + xr a b) * 2 ^ 80) (hT : (T1 : ℝ) - T2 = ip (xr P Q + xr a b) (Jv (xr P Q)) * 2 ^ 80)
    (hW : (W1 : ℝ) - W2 = ip (xr P Q + xr a b) (xr P Q) * 2 ^ 80) (hL : (L : ℝ) = max (ip (dV V) (xr P Q + xr a b)) 0 * 2 ^ 49)
    (h : nearB P Q hu hw qd N T1 T2 W1 W2 L V m = true) :
    nsq (xr P Q + xr a b) + 2 ^ (-(28 : ℤ)) + qd / 2 ^ 89 + GG (xr P Q) (xr P Q + xr a b) (dV V) (hu / 2 ^ 40) (hw / 2 ^ 40) (m / 2 ^ 40) ≤
      2 * (m / 2 ^ 40) * ip (dV V) (xr P Q + xr a b) := by
  have h1 : (512 * N + 2305843009213693952 + qd) * 2 ^ 40 + gg P Q hu hw T1 T2 W1 W2 V m ≤ (2 * m * L) * 2 ^ 40 := by
    rw [nearB_eq, Nat.ble_eq, shlE, shlE] at h; exact h
  have h2 : ((512 * N + 2305843009213693952 + qd) * 2 ^ 40 + (gg P Q hu hw T1 T2 W1 W2 V m : ℝ) : ℝ) ≤ (2 * m * L) * 2 ^ 40 := by exact_mod_cast h1
  rw [gg_cast hu hw m hT hW, hN, hL] at h2
  have g := GG_nonneg (xr P Q) (xr P Q + xr a b) (dV V) (hu := hu / 2 ^ 40) (hw := hw / 2 ^ 40) (m / 2 ^ 40) (by positivity) (by positivity)
  have n := PartA1.nsq_nonneg (xr P Q + xr a b)
  have hq : (0 : ℝ) ≤ qd := by positivity
  have hm : (0 : ℝ) ≤ m := by positivity
  set l := ip (dV V) (xr P Q + xr a b)
  have hl : max l 0 = l := by
    refine max_eq_left ?_
    by_contra hn
    rw [max_eq_right (not_le.1 hn).le] at h2
    nlinarith
  rw [hl] at h2
  have e : (2 : ℝ) ^ (-(28 : ℤ)) = 2305843009213693952 / 2 ^ 89 := by norm_num
  rw [e]
  have : (0 : ℝ) < 2 ^ 129 := by positivity
  refine le_of_mul_le_mul_right ?_ this
  calc _ = (512 * (nsq (xr P Q + xr a b) * 2 ^ 80) + 2305843009213693952 + qd) * 2 ^ 40 +
        GG (xr P Q) (xr P Q + xr a b) (dV V) (hu / 2 ^ 40) (hw / 2 ^ 40) (m / 2 ^ 40) * 2 ^ 129 := by ring
    _ ≤ _ := h2
    _ = _ := by ring

lemma farB_real {Lm : ℕ} (hN : (N : ℝ) = nsq (xr P Q + xr a b) * 2 ^ 80) (hT : (T1 : ℝ) - T2 = ip (xr P Q + xr a b) (Jv (xr P Q)) * 2 ^ 80)
    (hW : (W1 : ℝ) - W2 = ip (xr P Q + xr a b) (xr P Q) * 2 ^ 80) (hL : (L : ℝ) - Lm = ip (dV V) (xr P Q + xr a b) * 2 ^ 49)
    (h : farB P Q hu hw N T1 T2 W1 W2 L Lm V m = true) :
    2 * (m / 2 ^ 40) * ip (dV V) (xr P Q + xr a b) + 2 ^ (-(28 : ℤ)) +
      GG (xr P Q) (xr P Q + xr a b) (dV V) (hu / 2 ^ 40) (hw / 2 ^ 40) (m / 2 ^ 40) ≤ nsq (xr P Q + xr a b) := by
  have h1 : (2 * m * L + 2305843009213693952) * 2 ^ 40 + gg P Q hu hw T1 T2 W1 W2 V m ≤ (512 * N + 2 * m * Lm) * 2 ^ 40 := by
    rw [farB_eq, Nat.ble_eq, shlE, shlE] at h; exact h
  have h2 : ((2 * m * L + 2305843009213693952) * 2 ^ 40 + (gg P Q hu hw T1 T2 W1 W2 V m : ℝ) : ℝ) ≤ (512 * N + 2 * m * Lm) * 2 ^ 40 := by exact_mod_cast h1
  rw [gg_cast hu hw m hT hW, hN] at h2
  have e : (2 : ℝ) ^ (-(28 : ℤ)) = 2305843009213693952 / 2 ^ 89 := by norm_num
  rw [e]
  have : (0 : ℝ) < 2 ^ 129 := by positivity
  refine le_of_mul_le_mul_right ?_ this
  have e2 : 2 * (m : ℝ) * L * 2 ^ 40 - 2 * m * Lm * 2 ^ 40 = 2 * m * (ip (dV V) (xr P Q + xr a b) * 2 ^ 49) * 2 ^ 40 := by rw [← hL]; ring
  linear_combination h2 - e2

/-- `mlow` is `0` or satisfies the hypotheses of `mlow_real` -/
lemma mlow_real' (hN : (N : ℝ) = nsq (xr P Q + xr a b) * 2 ^ 80) (hT : (T1 : ℝ) - T2 = ip (xr P Q + xr a b) (Jv (xr P Q)) * 2 ^ 80)
    (hW : (W1 : ℝ) - W2 = ip (xr P Q + xr a b) (xr P Q) * 2 ^ 80) (hL : (L : ℝ) = max (ip (dV V) (xr P Q + xr a b)) 0 * 2 ^ 49) :
    mlow P Q hu hw N T1 T2 W1 W2 L V = 0 ∨ ∃ m0 Δ : ℝ, (mlow P Q hu hw N T1 T2 W1 W2 L V : ℝ) / 2 ^ 40 ≤ m0 - Δ ∧
      hu / 2 ^ 40 * |ip (dV V) (Jv (xr P Q))| + hw / 2 ^ 40 * |ip (dV V) (xr P Q)| < ip (dV V) (xr P Q + xr a b) ∧
      2 * m0 * ip (dV V) (xr P Q + xr a b) ≤ nsq (xr P Q + xr a b) ∧
      2 ^ (-(28 : ℤ)) + GG (xr P Q) (xr P Q + xr a b) (dV V) (hu / 2 ^ 40) (hw / 2 ^ 40) m0 ≤
        Δ * (2 * (ip (dV V) (xr P Q + xr a b) - (hu / 2 ^ 40 * |ip (dV V) (Jv (xr P Q))| + hw / 2 ^ 40 * |ip (dV V) (xr P Q)|))) := by
  have e1 := absd_cast (V * P + 1536 * 17592186044416) (1536 * Q + V * 17592186044416)
  have e2 := absd_cast (512 * P + V * Q) (17592186044416 * (512 + V))
  set X := Nat.add (Nat.sub (V * P + 1536 * 17592186044416) (1536 * Q + V * 17592186044416))
    (Nat.sub (1536 * Q + V * 17592186044416) (V * P + 1536 * 17592186044416)) with hX
  set Y := Nat.add (Nat.sub (512 * P + V * Q) (17592186044416 * (512 + V))) (Nat.sub (17592186044416 * (512 + V)) (512 * P + V * Q)) with hY
  set m0 := N * 2 ^ 8 / L with hm0
  set Lh := hu * X + hw * Y with hLh
  set G := gg P Q hu hw T1 T2 W1 W2 V m0 with hG
  have hdef : mlow P Q hu hw N T1 T2 W1 W2 L V = if Lh < L * 2 ^ 40 then m0 - ((G + 2305843009213693952 * 2 ^ 40) / (2 * (L * 2 ^ 40 - Lh)) + 1) else 0 := by
    have h0 : mlow P Q hu hw N T1 T2 W1 W2 L V = mlow2 P Q hu hw N T1 T2 W1 W2 L V (Nat.shiftLeft N 8 / L) Lh := rfl
    rw [h0, mlow2_eq, ifn, shlE, shlE, shlE]
    simp only [Nat.blt_eq]
    rfl
  rw [hdef]
  split_ifs with hlt
  swap; · exact .inl rfl
  by_cases hz : m0 - ((G + 2305843009213693952 * 2 ^ 40) / (2 * (L * 2 ^ 40 - Lh)) + 1) = 0
  · exact .inl hz
  right
  set D := (G + 2305843009213693952 * 2 ^ 40) / (2 * (L * 2 ^ 40 - Lh)) + 1 with hD
  have hle : D ≤ m0 := by omega
  have hLpos : 0 < L := by by_contra hn; have : L = 0 := by omega
                           rw [this] at hlt; simp at hlt
  set z := xr P Q + xr a b with hzdef
  set l := ip (dV V) z with hl
  have hlpos : 0 < l := by
    by_contra hn
    rw [max_eq_right (not_lt.1 hn), zero_mul] at hL
    exact hLpos.ne' (by exact_mod_cast hL)
  rw [max_eq_left hlpos.le] at hL
  have hXr : (X : ℝ) = |ip (dV V) (Jv (xr P Q))| * 2 ^ 49 := by
    refine e1.trans (abs_scale (by positivity) ?_)
    push_cast; simp only [ip, dV, dir, xr, Jv]; ring
  have hYr : (Y : ℝ) = |ip (dV V) (xr P Q)| * 2 ^ 49 := by
    refine e2.trans (abs_scale (by positivity) ?_)
    push_cast; simp only [ip, dV, dir, xr]; ring
  have hLhr : (Lh : ℝ) = (hu / 2 ^ 40 * |ip (dV V) (Jv (xr P Q))| + hw / 2 ^ 40 * |ip (dV V) (xr P Q)|) * 2 ^ 89 := by
    rw [hLh]; push_cast; rw [hXr, hYr]; ring
  have hltr : (Lh : ℝ) < L * 2 ^ 40 := by exact_mod_cast hlt
  refine ⟨m0 / 2 ^ 40, D / 2 ^ 40, ?_, ?_, ?_, ?_⟩
  · rw [Nat.cast_sub hle, sub_div]
  · rw [hLhr, hL] at hltr
    refine lt_of_mul_lt_mul_right (a := (2 : ℝ) ^ 89) ?_ (by positivity)
    linarith
  · have h1 : m0 * L ≤ N * 2 ^ 8 := Nat.div_mul_le_self _ _
    have h2 : (m0 : ℝ) * L ≤ N * 2 ^ 8 := by exact_mod_cast h1
    rw [hL, hN] at h2
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 88)
    linear_combination h2
  · have hpos : 0 < 2 * (L * 2 ^ 40 - Lh) := by omega
    have h1 : G + 2305843009213693952 * 2 ^ 40 ≤ D * (2 * (L * 2 ^ 40 - Lh)) := by
      have := Nat.lt_div_mul_add hpos (a := G + 2305843009213693952 * 2 ^ 40)
      rw [hD, add_mul, one_mul]; omega
    have h2 : (G : ℝ) + 2305843009213693952 * 2 ^ 40 ≤ D * (2 * (L * 2 ^ 40 - Lh)) := by
      have : (((L * 2 ^ 40 - Lh : ℕ)) : ℝ) = L * 2 ^ 40 - Lh := by rw [Nat.cast_sub hlt.le]; push_cast; ring
      rw [← this]; exact_mod_cast h1
    rw [hG, gg_cast hu hw m0 hT hW, hLhr, hL] at h2
    have e : (2 : ℝ) ^ (-(28 : ℤ)) = 2305843009213693952 / 2 ^ 89 := by norm_num
    rw [e]
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 129)
    linear_combination h2

end
end SigmaFourteen.PartD
