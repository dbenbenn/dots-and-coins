import Solutions.Sigma15.NumEdge3
import Solutions.Sigma15.NumTab
/-!
# The check of the polynomial of the tangent
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num

theorem U80_cast : (U80 : ℝ) = 2 ^ 40 * 2 ^ 40 := by norm_num [U80]
theorem U40_cast : (U40 : ℝ) = 2 ^ 40 := by norm_num [U40]
/-- rounding up -/
theorem div_up {a : ℝ} {n d : ℕ} (hd : 0 < d) (h : a ≤ n) : a / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
  have p : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ p, mul_comm]
  exact h.trans (by exact_mod_cast (Nat.lt_mul_div_succ n hd).le)

/-- the half width -/
theorem atE_ok (k uh : ℕ) : |Real.arctan (k / 2 ^ 40) - 2 * Real.pi * uh / NA| ≤ (atE k uh : ℝ) / 2 ^ 40 := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2 ^ 40 := ⟨_, rfl⟩
  have u1 : 1 ≤ u := by rw [hu]; norm_num
  have u0 : 0 < u := by linarith
  have hU : (U80 : ℝ) = u * u := by rw [U80_cast, hu]
  have hN : 0 < U80 := by norm_num [U80]
  have a := arctan_five (k := (k : ℝ) / u) (by positivity)
  have s := step_near
  rw [← hu] at s ⊢
  have s := mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α := ℝ) uh)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) uh), ← abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) uh), one_mul] at s
  unfold atE
  simp only [add', mul', div']
  obtain ⟨B, hB⟩ : ∃ B, B = 3 * (k * k * k * k * k * k * k) / U80 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = adist (15 * k * (U80 * U80) + 3 * (k * k * k * k * k)) (5 * (k * k * k) * U80 + 15 * uh * STEP * (U80 * U80)) := ⟨_, rfl⟩
  have b1 := div_up (a := 3 * (k : ℝ) ^ 7) (n := 3 * (k * k * k * k * k * k * k)) hN (by push_cast; apply le_of_eq; ring)
  rw [← hB] at b1 ⊢
  rw [← hA]
  have a1 : (A : ℝ) = |15 * (k : ℝ) * u ^ 4 + 3 * (k : ℝ) ^ 5 - (5 * (k : ℝ) ^ 3 * u ^ 2 + 15 * uh * STEP * u ^ 4)| := by
    rw [hA, adist_cast]; push_cast; rw [hU]; congr 1; ring
  have c1 := div_up (a := (A : ℝ) + B) (n := A + B) (d := 15 * (U80 * U80)) (by positivity) (by push_cast; exact le_rfl)
  obtain ⟨C, hC⟩ : ∃ C, C = (A + B) / (15 * (U80 * U80)) := ⟨_, rfl⟩
  rw [← hC] at c1 ⊢
  push_cast at c1 ⊢
  rw [hU] at b1 c1
  have u4 : 1 ≤ u ^ 4 := one_le_pow₀ u1
  have d1 : (A : ℝ) + B ≤ (C + 1) * (15 * u ^ 4) := by
    rw [div_le_iff₀ (by positivity)] at c1; calc _ ≤ _ := c1
      _ = _ := by ring
  have b2 : 3 * (k : ℝ) ^ 7 / u ^ 2 ≤ B + 1 := by rw [show u ^ 2 = u * u from pow_two u]; exact b1
  -- everything times `15 u ^ 4`
  have e1 : (k : ℝ) / u - (k / u) ^ 3 / 3 + (k / u) ^ 5 / 5 - uh * STEP / u = (15 * (k : ℝ) * u ^ 4 + 3 * (k : ℝ) ^ 5 - (5 * (k : ℝ) ^ 3 * u ^ 2 + 15 * uh * STEP * u ^ 4)) / (15 * u ^ 4 * u) := by
    field_simp; ring
  have e2 : |(k : ℝ) / u - (k / u) ^ 3 / 3 + (k / u) ^ 5 / 5 - uh * STEP / u| = A / (15 * u ^ 4) / u := by
    rw [e1, abs_div, ← a1, abs_of_pos (by positivity : 0 < 15 * u ^ 4 * u), div_div]
  have e3 : ((k : ℝ) / u) ^ 7 / 7 ≤ (B + 1) / (15 * u ^ 4) / u := by
    have : ((k : ℝ) / u) ^ 7 / 7 = (3 * (k : ℝ) ^ 7 / u ^ 2) * (5 / 7) / (15 * u ^ 4) / u := by field_simp; ring
    rw [this]
    have p : 0 ≤ 3 * (k : ℝ) ^ 7 / u ^ 2 := by positivity
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) u0.le
    linarith
  have e4 : |uh * STEP / u - 2 * Real.pi * uh / NA| ≤ uh / u := by
    rw [show uh * STEP / u - 2 * Real.pi * uh / NA = (STEP - u * (2 * Real.pi / NA)) * uh / u by field_simp, abs_div, abs_of_pos u0]
    exact div_le_div_of_nonneg_right s u0.le
  have e5 : (A : ℝ) / (15 * u ^ 4) / u + (B + 1) / (15 * u ^ 4) / u ≤ (C + 2) / u := by
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ u0.le
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have t := abs_add_le (Real.arctan (k / u) - (k / u - (k / u) ^ 3 / 3 + (k / u) ^ 5 / 5)) ((k / u - (k / u) ^ 3 / 3 + (k / u) ^ 5 / 5 - uh * STEP / u) + (uh * STEP / u - 2 * Real.pi * uh / NA))
  have t2 := abs_add_le ((k : ℝ) / u - (k / u) ^ 3 / 3 + (k / u) ^ 5 / 5 - uh * STEP / u) (uh * STEP / u - 2 * Real.pi * uh / NA)
  rw [e2] at t2
  rw [show Real.arctan (k / u) - 2 * Real.pi * uh / NA = (Real.arctan (k / u) - (k / u - (k / u) ^ 3 / 3 + (k / u) ^ 5 / 5)) + ((k / u - (k / u) ^ 3 / 3 + (k / u) ^ 5 / 5 - uh * STEP / u) + (uh * STEP / u - 2 * Real.pi * uh / NA)) by ring]
  have : ((C : ℝ) + uh + 2) / u = (C + 2) / u + uh / u := by ring
  rw [this]
  linarith

theorem nmax_cast (a b : ℕ) : (a : ℝ) ≤ (nmax a b : ℕ) ∧ (b : ℝ) ≤ (nmax a b : ℕ) := by
  unfold nmax; simp only [add', sub']; constructor <;> norm_cast <;> omega
/-- one end: `s = 1` or `- 1` -/
theorem end_ok {T k α h u : ℝ} {v : ℤ} {d N M : ℕ} (u0 : 0 < u) (hd : (d : ℝ) = u * u - T * k) (hd0 : 0 < d) (hN : (N : ℝ) = |v * (d : ℝ) - (T + k) * (u * u)|) (hM : N / d ≤ M)
    {δ ε : ℝ} (ha : |Real.arctan (T / u) - α| ≤ δ) (hh : |Real.arctan (k / u) - h| ≤ ε) :
    |Real.arctan (v / u) - (α + h)| ≤ (M + 1) / u + δ + ε := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd0
  have e : Real.arctan (T / u) + Real.arctan (k / u) = Real.arctan ((T / u + k / u) / (1 - T / u * (k / u))) := Real.arctan_add (by
    rw [div_mul_div_comm, div_lt_one (by positivity)]; linarith)
  have f : (T / u + k / u) / (1 - T / u * (k / u)) = u * (T + k) / d := by
    have : 1 - T / u * (k / u) = d / (u * u) := by rw [hd]; field_simp
    rw [this]; field_simp
  have g : |v / u - u * (T + k) / d| ≤ (M + 1) / u := by
    have : v / u - u * (T + k) / d = (v * d - (T + k) * (u * u)) / d / u := by field_simp
    rw [this, abs_div, abs_div, ← hN, abs_of_pos u0, abs_of_pos d0]
    refine div_le_div_of_nonneg_right ((div_up hd0 le_rfl).trans ?_) u0.le
    have : ((N / d : ℕ) : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have l := (arctan_lip (v / u) (u * (T + k) / d)).trans g
  rw [← f, ← e] at l
  have l := abs_le.1 l; have ha := abs_le.1 ha; have hh := abs_le.1 hh
  rw [abs_le]; constructor <;> linarith
theorem endE_ok {T k uh : ℕ} {p q : ℤ} {α : ℝ} (hk : k ≤ T) (hk2 : 3 * k ≤ 2 * U40) (hT : 3 * T ≤ 2 * U40) (ha : |Real.arctan (T / 2 ^ 40) - α| ≤ 8192 / 2 ^ 40) :
    |Real.arctan (p / 2 ^ 40) - (α + 2 * Real.pi * uh / NA)| ≤ (endE T k uh p q : ℝ) / 2 ^ 40 ∧
    |Real.arctan (q / 2 ^ 40) - (α - 2 * Real.pi * uh / NA)| ≤ (endE T k uh p q : ℝ) / 2 ^ 40 := by
  have lt : T * k < U80 := by
    have a1 : T ≤ 733007751850 := by unfold U40 at hT; omega
    have a2 : k ≤ 733007751850 := by unfold U40 at hk2; omega
    exact (Nat.mul_le_mul a1 a2).trans_lt (by norm_num [U80])
  have hU := U80_cast
  have at1 := atE_ok k uh
  unfold endE
  simp only [add', sub', mul', div']
  obtain ⟨N1, hN1⟩ : ∃ N, N = Int.natAbs (Int.add (Int.mul p (Int.ofNat (U80 - T * k))) (Int.neg (Int.ofNat ((T + k) * U80)))) := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ N, N = Int.natAbs (Int.add (Int.mul q (Int.ofNat (U80 + T * k))) (Int.neg (Int.ofNat ((T - k) * U80)))) := ⟨_, rfl⟩
  rw [← hN1, ← hN2]
  obtain ⟨n1, n2⟩ := nmax_cast (N1 / (U80 - T * k)) (N2 / (U80 + T * k))
  obtain ⟨M, hM⟩ : ∃ M, M = nmax (N1 / (U80 - T * k)) (N2 / (U80 + T * k)) := ⟨_, rfl⟩
  rw [← hM] at n1 n2 ⊢
  have u0 : (0 : ℝ) < 2 ^ 40 := by positivity
  have a := end_ok (v := p) (N := N1) (M := M) (d := U80 - T * k) u0 (by rw [Nat.cast_sub lt.le, hU]; push_cast; ring) (by omega) (by
    rw [hN1, Nat.cast_natAbs]
    rw [show (Int.add (Int.mul p (Int.ofNat (U80 - T * k))) (Int.neg (Int.ofNat ((T + k) * U80))) : ℤ) = p * ((U80 - T * k : ℕ) : ℤ) + -(((T + k) * U80 : ℕ) : ℤ) from rfl]
    push_cast; rw [hU]; congr 1) (by exact_mod_cast n1) ha at1
  have b := end_ok (v := q) (N := N2) (M := M) (d := U80 + T * k) (T := T) (k := -(k : ℝ)) (h := -(2 * Real.pi * uh / NA)) (ε := atE k uh / 2 ^ 40) u0 (by rw [Nat.cast_add, hU]; push_cast; ring) (by omega) (by
    rw [hN2, Nat.cast_natAbs]
    rw [show (Int.add (Int.mul q (Int.ofNat (U80 + T * k))) (Int.neg (Int.ofNat ((T - k) * U80))) : ℤ) = q * ((U80 + T * k : ℕ) : ℤ) + -(((T - k) * U80 : ℕ) : ℤ) from rfl]
    push_cast [Nat.cast_sub hk]; rw [hU]; congr 1) (by exact_mod_cast n2) ha (by rw [neg_div, Real.arctan_neg, neg_sub_neg, abs_sub_comm]; exact at1)
  have e : ((M + 8193 + atE k uh : ℕ) : ℝ) / 2 ^ 40 = (M + 1) / 2 ^ 40 + 8192 / 2 ^ 40 + atE k uh / 2 ^ 40 := by push_cast; ring
  rw [e]
  exact ⟨a, by rw [sub_eq_add_neg α]; exact b⟩

/-- what the check of the tangent says -/
structure TanOK (V : List ℤ) (la ld : ℕ) (H : EdgeH) (u0 u1 : ℝ) : Prop where
  rng : ∀ x : ℝ, |x| ≤ 1 → (H.m0 : ℝ) / 2 ^ 40 ≤ ev V x / 2 ^ 40 ∧ ev V x / 2 ^ 40 ≤ H.m1 / 2 ^ 40
  m0 : (la : ℝ) / ld < 1 + (H.m0 / 2 ^ 40) ^ 2
  m1 : (H.m1 : ℝ) / 2 ^ 40 ≤ 2 / 3
  t0 : Real.arctan (H.m0 / 2 ^ 40) ≤ u0
  t1 : u1 ≤ Real.arctan (H.m1 / 2 ^ 40)
  near : ∀ u x : ℝ, u0 ≤ u → u ≤ u1 → |x| ≤ 1 → 2 * FF (la / ld) u = FF (la / ld) u0 + FF (la / ld) u1 + (FF (la / ld) u1 - FF (la / ld) u0) * x →
    |ev V x / 2 ^ 40 - Real.tan u| ≤ (H.et : ℝ) / 2 ^ 40

theorem ev_onep (V : List ℤ) (x : ℝ) : ev (onep V) x = (2 ^ 40) ^ 2 * (1 + (ev V x / 2 ^ 40) ^ 2) := by
  rw [onep, ev_addL, ev_mulL, ev_one, Int.ofNat_eq_natCast, Int.cast_natCast, U80_cast]; ring
theorem toNat_real {z : ℤ} (h : 1 ≤ z.toNat) : ((z.toNat : ℕ) : ℝ) = z := by
  have : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg (by omega)
  exact_mod_cast this

/-- **The polynomial of the tangent** -/
theorem tanChk_ok {V : List ℤ} {T uh la ld : ℕ} {H : EdgeH} {α : ℝ} (hld : 0 < ld) (ha : |Real.arctan (T / 2 ^ 40) - α| ≤ 8192 / 2 ^ 40)
    (h : tanChk V (onep V) T uh la ld H = true) : TanOK V la ld H (α - 2 * Real.pi * uh / NA) (α + 2 * Real.pi * uh / NA) := by
  simp only [tanChk, Bool.and_eq_true, Nat.ble_eq, add', sub', mul'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, k1⟩, k2⟩, k3⟩, k4⟩, r0⟩, r1⟩ := h
  have en := endE_ok (uh := uh) (p := valP V) (q := valM V) k1 k3 k2 ha
  obtain ⟨E, hE⟩ : ∃ E, E = endE T H.k uh (valP V) (valM V) := ⟨_, rfl⟩
  rw [← hE] at en h1 h2 h5
  have p1 := toNat_real h3
  have q1 := toNat_real (z := valM V) (by rcases Nat.eq_zero_or_pos E with e | e <;> [skip; omega]; rw [hE] at e; unfold endE at e; simp only [add'] at e; omega)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2 ^ 40 := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have hU : (U80 : ℝ) = u * u := by rw [U80_cast, hu]
  have hU4 : (U40 : ℝ) = u := by rw [U40_cast, hu]
  have l0 : (0 : ℝ) < ld := by exact_mod_cast hld
  have rg : ∀ x : ℝ, |x| ≤ 1 → (H.m0 : ℝ) / u ≤ ev V x / u ∧ ev V x / u ≤ H.m1 / u := fun x hx => by
    obtain ⟨a, b⟩ := ev_range hx r0 r1
    exact ⟨div_le_div_of_nonneg_right a u0.le, div_le_div_of_nonneg_right b u0.le⟩
  have m1 : (H.m1 : ℝ) / u ≤ 2 / 3 := by
    have : 3 * (H.m1 : ℝ) ≤ 2 * U40 := by exact_mod_cast k4
    rw [hU4] at this
    rw [div_le_iff₀ u0]; linarith
  obtain ⟨wl, hwl⟩ : ∃ w, w = ld * (U80 + H.m0 * H.m0) - la * U80 := ⟨_, rfl⟩
  obtain ⟨wh, hwh⟩ : ∃ w, w = ld * (U80 + H.m1 * H.m1) - la * U80 := ⟨_, rfl⟩
  rw [← hwl] at h4 h5; rw [← hwh] at h5
  have wl1 : (wl : ℝ) = ld * (u ^ 2 + H.m0 ^ 2) - la * u ^ 2 := by
    have : wl + la * U80 = ld * (U80 + H.m0 * H.m0) := by omega
    have : (wl : ℝ) + la * U80 = ld * (U80 + H.m0 * H.m0) := by exact_mod_cast this
    rw [hU] at this; linarith
  have wh1 : ld * (u ^ 2 + H.m1 ^ 2) - la * u ^ 2 ≤ (wh : ℝ) := by
    have : ld * (U80 + H.m1 * H.m1) ≤ wh + la * U80 := by omega
    have : (ld : ℝ) * (U80 + H.m1 * H.m1) ≤ wh + la * U80 := by exact_mod_cast this
    rw [hU] at this; linarith
  have wl0 : (0 : ℝ) < wl := by exact_mod_cast h4
  have m0 : (la : ℝ) / ld < 1 + (H.m0 / u) ^ 2 := by
    rw [div_pow, div_lt_iff₀ l0, show (1 + (H.m0 : ℝ) ^ 2 / u ^ 2) * ld = ld * (u ^ 2 + H.m0 ^ 2) / u ^ 2 by field_simp, lt_div_iff₀ (by positivity)]
    linarith
  have vp : ev V 1 / u = (valP V : ℤ) / u := by rw [valP_ok]
  have vm : ev V (-1) / u = (valM V : ℤ) / u := by rw [valM_ok]
  rw [← hu] at en
  have E0 : (0 : ℝ) ≤ E / u := by positivity
  have t0 : Real.arctan (H.m0 / u) ≤ α - 2 * Real.pi * uh / NA := by
    have a : (H.m0 : ℝ) + 2 * E ≤ valM V := by rw [← q1]; exact_mod_cast h1
    have b := (rg (-1) (by simp)).2
    rw [vm] at b
    have c : (H.m0 : ℝ) / u + 2 * (E / u) ≤ (valM V : ℤ) / u := by rw [mul_div_assoc', ← add_div]; exact div_le_div_of_nonneg_right a u0.le
    have g := arctan_gap (m := 1) (by positivity : 0 ≤ (H.m0 : ℝ) / u) (by linarith) (b.trans (by linarith))
    linarith [(abs_le.1 en.2).2]
  have t1 : α + 2 * Real.pi * uh / NA ≤ Real.arctan (H.m1 / u) := by
    have a : (valP V : ℤ) + 2 * (E : ℝ) ≤ H.m1 := by rw [← p1]; exact_mod_cast h2
    have c : (valP V : ℤ) / u + 2 * (E / u) ≤ (H.m1 : ℝ) / u := by rw [mul_div_assoc', ← add_div]; exact div_le_div_of_nonneg_right a u0.le
    have b := (rg 1 (by simp)).1
    rw [vp] at b
    have g := arctan_gap (m := 1) ((by positivity : 0 ≤ (H.m0 : ℝ) / u).trans b) (by linarith) (by linarith : (H.m1 : ℝ) / u ≤ 1)
    linarith [(abs_le.1 en.1).1]
  refine ⟨hu ▸ rg, hu ▸ m0, hu ▸ m1, hu ▸ t0, hu ▸ t1, fun w x w0 w1 hx hF => ?_⟩
  rw [← hu]
  obtain ⟨B, hB⟩ : ∃ B, B = bd1 (addL (mulL (derL V) (addL (smL ld (onep V)) [Int.neg (Int.ofNat (la * U80))])) (negL (smL (H.c * ld) (onep V)))) := ⟨_, rfl⟩
  have ode : ∀ x : ℝ, |x| ≤ 1 → |ev (derL V) x / u * (1 + (ev V x / u) ^ 2 - la / ld) - H.c / u * (1 + (ev V x / u) ^ 2)| ≤ B / (ld * u ^ 3) := fun x hx => by
    have b := bd1_ok hx (addL (mulL (derL V) (addL (smL ld (onep V)) [Int.neg (Int.ofNat (la * U80))])) (negL (smL (H.c * ld) (onep V))))
    rw [← hB, ev_addL, ev_mulL, ev_addL, ev_negL, ev_smL, ev_smL, ev_one, ev_onep, ← hu, show Int.neg (Int.ofNat (la * U80)) = -((la * U80 : ℕ) : ℤ) from rfl] at b
    push_cast at b
    rw [hU] at b
    rw [le_div_iff₀ (by positivity), ← abs_of_pos (by positivity : 0 < ld * u ^ 3), ← abs_mul]
    refine le_trans (le_of_eq ?_) b
    congr 1; field_simp; ring
  have key := tan_near (E := (E : ℝ) / u) (V := fun x => ev V x / u) (V' := fun x => ev (derL V) x / u) (fun x => (ev_der x V).div_const u) rg (by positivity) m0 ode
    (by rw [vp]; exact en.1) (by rw [vm]; exact en.2) t0 t1 ⟨w0, w1⟩ hx hF
  refine key.trans ?_
  have h5 : ((U80 : ℝ) + H.m1 * H.m1) * (B + wh * E) ≤ H.et * U80 * wl := by rw [← hB] at h5; exact_mod_cast h5
  rw [hU] at h5
  have s1 : 1 + ((H.m0 : ℝ) / u) ^ 2 - la / ld = wl / (ld * u ^ 2) := by rw [wl1]; field_simp
  have s2 : 1 + ((H.m1 : ℝ) / u) ^ 2 - la / ld ≤ wh / (ld * u ^ 2) := by
    rw [show 1 + ((H.m1 : ℝ) / u) ^ 2 - la / ld = (ld * (u ^ 2 + H.m1 ^ 2) - la * u ^ 2) / (ld * u ^ 2) by field_simp]
    exact div_le_div_of_nonneg_right wh1 (by positivity)
  rw [s1, div_le_iff₀ (by positivity)]
  have s3 := mul_le_mul_of_nonneg_right s2 E0
  calc _ ≤ (1 + ((H.m1 : ℝ) / u) ^ 2) * (B / (ld * u ^ 3) + wh / (ld * u ^ 2) * (E / u)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (u * u + H.m1 * H.m1) * (B + wh * E) / (ld * u ^ 5) := by field_simp
    _ ≤ H.et * (u * u) * wl / (ld * u ^ 5) := div_le_div_of_nonneg_right h5 (by positivity)
    _ = _ := by field_simp
end SigmaFifteen.Num
