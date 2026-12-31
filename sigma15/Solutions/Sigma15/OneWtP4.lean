import Solutions.Sigma15.OneWtP3
/-!
# Weights, part 4: `mkNode`, `mkMNode` make good nodes
-/
set_option autoImplicit false
set_option maxRecDepth 20000
open MeasureTheory SigmaFourteen Finset
namespace SigmaFifteen.One
open SigmaFifteen SigmaFifteen.OneArc
noncomputable section

/-- first atoms and widths of the boxes, in units `2^-25` -/
theorem gl_box {s k j : ℕ} (hk : s + k ≤ Dm) (hj : j < 4 * 2 ^ k) :
    55 / 64 ≤ gl (colJ s k j) ∧ gl (colJ s k (j + 1)) ≤ 1 ∧ gl (colJ s k (j + 1)) - gl (colJ s k j) ≤ 9 / 256 := by
  have a0 : (55 / 64 : ℝ) = gl 0 := by rw [gl_zero]; norm_num
  have p1 : 2 ^ (Dm - s) = 2 ^ k * 2 ^ (Dm - s - k) := by rw [← pow_add]; congr 1; omega
  have p2 : 2 ^ (Dm - s) ≤ 2 ^ Dm := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨a0 ▸ gl_mono (Nat.zero_le _), ?_, ?_⟩
  · rw [← gl_top]; apply gl_mono
    have : (j + 1) * 2 ^ (Dm - s - k) ≤ 4 * 2 ^ k * 2 ^ (Dm - s - k) := Nat.mul_le_mul_right _ hj
    unfold colJ; rw [mul_assoc, ← p1] at this; omega
  · have p3 : ((2 : ℝ) ^ (Dm - s - k)) ≤ 2 ^ Dm := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [← colJ_succ]; unfold gl; rw [← sub_div, div_le_iff₀ (by positivity), pow_add]; push_cast; linarith
theorem gw_box {k i : ℕ} (hk : k ≤ Dm) (hi : i < 16 * 2 ^ k) :
    gw ((i + 1) * 2 ^ (Dm - k)) ≤ 1 / 3 ∧ gw ((i + 1) * 2 ^ (Dm - k)) - gw (i * 2 ^ (Dm - k)) ≤ 1 / 48 := by
  rw [gw_scale hk, gw_scale hk, ← sub_div]
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h2 : ((i + 1 : ℕ) : ℝ) ≤ 16 * 2 ^ k := by exact_mod_cast hi
  constructor
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; push_cast; linarith

/-- a floor in units `2^-25` -/
theorem floor25 {a b : ℕ} {x : ℝ} (hb : 0 < b) (h : (a : ℝ) / b = x * 2 ^ 25) : ((a / b : ℕ) : ℝ) ≤ x * 2 ^ 25 ∧ x * 2 ^ 25 < (a / b : ℕ) + 1 := h ▸ div_bd a b hb
theorem max_bd (a b c : ℕ) : (a : ℝ) ≤ b + (max (a - b) (b - c) : ℕ) ∧ (b : ℝ) ≤ c + (max (a - b) (b - c) : ℕ) := by
  constructor
  · exact_mod_cast (by omega : a ≤ b + max (a - b) (b - c))
  · exact_mod_cast (by omega : b ≤ c + max (a - b) (b - c))
theorem max_le' {a b c : ℕ} {C : ℝ} (h0 : 0 ≤ C) (h1 : (a : ℝ) - b ≤ C) (h2 : (b : ℝ) - c ≤ C) : ((max (a - b) (b - c) : ℕ) : ℝ) ≤ C := by
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · rcases le_total b a with h | h
    · rwa [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h]; simpa using h0
  · rcases le_total c b with h | h
    · rwa [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h]; simpa using h0

/-- from the exact weight of its box, `mkNode` makes a good node -/
theorem mkNode_good {s k i j : ℕ} {w : Wt} (hk : s + k ≤ Dm) (hi : i < 16 * 2 ^ k) (hj : j < 4 * 2 ^ k) (h : HasW (bx s k i j) uD w) :
    NodeGood (mkNode s k i j w) (bx s k i j) uD := by
  have hk' : k ≤ Dm := by omega
  rw [bx_eq hk'] at h ⊢
  have MB := mean_bd uD_ok (i * 2 ^ (Dm - k)) (colJ s k j) (2 ^ (Dm - k)) (2 ^ (Dm - s - k))
  have SB := fun (g : PQ → ℝ) (hg : IsG g) c => int_sub_c uD_ok hg c (i * 2 ^ (Dm - k)) (colJ s k j) (2 ^ (Dm - k)) (2 ^ (Dm - s - k))
  have MM := fun y (hy : y ∈ Rc (i * 2 ^ (Dm - k)) (colJ s k j) (2 ^ (Dm - k)) (2 ^ (Dm - s - k))) => mem_Rc hy
  rw [colJ_succ, show i * 2 ^ (Dm - k) + 2 ^ (Dm - k) = (i + 1) * 2 ^ (Dm - k) by ring] at MB
  simp only [colJ_succ, show i * 2 ^ (Dm - k) + 2 ^ (Dm - k) = (i + 1) * 2 ^ (Dm - k) by ring] at MM
  obtain ⟨g1, g2, g3⟩ := gl_box hk hj
  obtain ⟨g5, g6⟩ := gw_box hk' hi
  have g4 := gw_nonneg (i * 2 ^ (Dm - k))
  have hW := h.W; have hM1 := h.M1; have hM2 := h.M2
  generalize hR : Rc (i * 2 ^ (Dm - k)) (colJ s k j) (2 ^ (Dm - k)) (2 ^ (Dm - s - k)) = R at *
  unfold mkNode
  split_ifs with h0
  · exact ⟨fun _ => by rw [hW, h0]; simp, fun h => absurd rfl h⟩
  · have W0 : (0 : ℝ) < w.W := by exact_mod_cast Nat.pos_of_ne_zero h0
    have w0 : 0 < ∫ y in R, uD y := by rw [hW]; exact div_pos W0 k0_pos
    have m0 : 0 < ∫ y in R, uD y * y.1 := (mul_pos (by linarith) w0).trans_le MB.1
    have M0 : (0 : ℝ) < w.M1 := by rw [hM1] at m0; exact (div_pos_iff_of_pos_right k1_pos).1 m0
    -- the four floors
    have F1 := floor25 (a := w.M1 * 2 * 2 ^ 25) (b := 3 * 2 ^ (8 + Dm) * w.W) (x := (∫ y in R, uD y * y.1) / ∫ y in R, uD y)
      (Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero h0)) (by rw [hW, hM1, k0, k1]; push_cast; field_simp; ring)
    have F2 := floor25 (a := w.M2 * 2 ^ 25) (b := 96 * 2 ^ Dm * w.M1) (x := (∫ y in R, uD y * y.2) / ∫ y in R, uD y * y.1)
      (Nat.mul_pos (by positivity) (by exact_mod_cast M0)) (by rw [hM2, hM1, k2, k1]; push_cast; field_simp; ring)
    have F3 : ∀ x, _ := fun x : ℕ => floor25 (a := (220 * 2 ^ Dm + 9 * x) * 2 ^ 25) (b := 2 ^ (8 + Dm)) (x := gl x) (by positivity)
      (by unfold gl bA; push_cast; ring)
    have F4 : ∀ x, _ := fun x : ℕ => floor25 (a := x * 2 ^ (Dm - k) * 2 ^ 25) (b := 48 * 2 ^ Dm) (x := gw (x * 2 ^ (Dm - k))) (by positivity)
      (by unfold gw; push_cast; ring)
    have F5 := div_bd (w.W * 2 ^ 50) (96 * 2 ^ (36 + 3 * Dm)) (by positivity)
    have e5 : ((w.W * 2 ^ 50 : ℕ) : ℝ) / (96 * 2 ^ (36 + 3 * Dm) : ℕ) = (∫ y in R, uD y) * 2 ^ 50 := by
      rw [hW, k0, show 36 + 3 * Dm = 36 + (Dm + Dm + Dm) by ring]; push_cast; simp only [pow_add]; field_simp; norm_num
    rw [e5] at F5
    clear e5
    unfold NodeGood
    dsimp only
    set lam := w.M1 * 2 * 2 ^ 25 / (3 * 2 ^ (8 + Dm) * w.W)
    set wv := w.M2 * 2 ^ 25 / (96 * 2 ^ Dm * w.M1)
    have L0 := F3 (colJ s k j); have L1 := F3 (colJ s k (j + 1))
    have V0 := F4 i; have V1 := F4 (i + 1)
    set l0 := (220 * 2 ^ Dm + 9 * colJ s k j) * 2 ^ 25 / 2 ^ (8 + Dm)
    set l1 := (220 * 2 ^ Dm + 9 * colJ s k (j + 1)) * 2 ^ 25 / 2 ^ (8 + Dm)
    set v0 := i * 2 ^ (Dm - k) * 2 ^ 25 / (48 * 2 ^ Dm)
    set v1 := (i + 1) * 2 ^ (Dm - k) * 2 ^ 25 / (48 * 2 ^ Dm)
    set W := w.W * 2 ^ 50 / (96 * 2 ^ (36 + 3 * Dm))
    clear_value lam wv l0 l1 v0 v1 W
    generalize gl (colJ s k j) = x0 at *; generalize gl (colJ s k (j + 1)) = x1 at *
    generalize gw (i * 2 ^ (Dm - k)) = z0 at *; generalize gw ((i + 1) * 2 ^ (Dm - k)) = z1 at *
    have I1 := SB _ .fst (lam / 2 ^ 25); have I2 := SB _ .snd (lam * wv / 2 ^ 50)
    generalize (∫ y in R, uD y) = ω at *; generalize (∫ y in R, uD y * y.1) = μ at *; generalize (∫ y in R, uD y * y.2) = ν at *
    have p25 : (0 : ℝ) < 2 ^ 25 := by positivity
    have r1 : x0 ≤ μ / ω ∧ μ / ω ≤ x1 := ⟨(le_div_iff₀ w0).2 MB.1, (div_le_iff₀ w0).2 MB.2.1⟩
    have r2 : z0 ≤ ν / μ ∧ ν / μ ≤ z1 := ⟨(le_div_iff₀ m0).2 MB.2.2.1, (div_le_iff₀ m0).2 MB.2.2.2.1⟩
    have eμ : μ = μ / ω * ω := by field_simp
    have eν : ν = ν / μ * (μ / ω) * ω := by field_simp
    generalize μ / ω = m at *; generalize ν / μ = n at *
    have q1 : x0 * 2 ^ 25 ≤ m * 2 ^ 25 ∧ m * 2 ^ 25 ≤ x1 * 2 ^ 25 := ⟨by gcongr; exact r1.1, by gcongr; exact r1.2⟩
    have q2 : z0 * 2 ^ 25 ≤ n * 2 ^ 25 ∧ n * 2 ^ 25 ≤ z1 * 2 ^ 25 := ⟨by gcongr; exact r2.1, by gcongr; exact r2.2⟩
    have B1 := max_bd (l1 + 1) lam l0; have B2 := max_bd (v1 + 1) wv v0
    have C1 : ((max (l1 + 1 - lam) (lam - l0) : ℕ) : ℝ) ≤ x1 * 2 ^ 25 - x0 * 2 ^ 25 + 2 :=
      max_le' (by linarith) (by push_cast; linarith [L1.1, F1.2]) (by linarith [L0.2, F1.1])
    have C2 : ((max (v1 + 1 - wv) (wv - v0) : ℕ) : ℝ) ≤ z1 * 2 ^ 25 - z0 * 2 ^ 25 + 2 :=
      max_le' (by linarith) (by push_cast; linarith [V1.1, F2.2]) (by linarith [V0.2, F2.1])
    generalize max (l1 + 1 - lam) (lam - l0) = el at *
    generalize max (v1 + 1 - wv) (wv - v0) = ev at *
    push_cast at B1 B2
    have lam_ge : 55 * 2 ^ 19 ≤ lam := by
      have : ((55 * 2 ^ 19 : ℕ) : ℝ) < ((lam + 1 : ℕ) : ℝ) := by push_cast; norm_num at q1 F1 ⊢; linarith [F1.2]
      have := Nat.cast_lt.1 this; omega
    obtain ⟨G1, G2⟩ := node_geo (W := W + 1) (lam := lam) (wv := wv) (el := el) (ev := ev)
      (l0 := x0 * 2 ^ 25) (l1 := x1 * 2 ^ 25) (w0 := z0 * 2 ^ 25) (w1 := z1 * 2 ^ 25) (by linarith) (by linarith) (by linarith) (by linarith) lam_ge (by linarith [F1.1]) (by linarith [F2.1])
      (by linarith [L1.2]) (by linarith [L0.1]) C1 (by linarith [V1.2]) (by linarith [V0.1]) C2
    refine ⟨fun h => absurd h (Nat.succ_ne_zero _), fun _ => ⟨w0, G1, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro y hy
      obtain ⟨p, a, b, c, d⟩ := MM y hy
      exact G2 y p (mul_le_mul_of_nonneg_right a p25.le) (mul_le_mul_of_nonneg_right b.le p25.le) (mul_le_mul_of_nonneg_right c p25.le) (mul_le_mul_of_nonneg_right d.le p25.le)
    · rw [le_div_iff₀ (by positivity)]; push_cast; linarith [F5.2]
    · rw [div_le_iff₀ (by positivity)]; push_cast; linarith [F5.1]
    · show |∫ y in R, uD y * (y.1 - lam / 2 ^ 25)| ≤ ((3 : ℕ) : ℝ) / 2 ^ 25 * ω
      have e : m * ω - lam / 2 ^ 25 * ω = (m * 2 ^ 25 - lam) / 2 ^ 25 * ω := by ring
      rw [I1, eμ, e, abs_mul, abs_of_pos w0, abs_div, abs_of_pos p25]; gcongr
      push_cast; exact abs_le.2 ⟨by linarith [F1.1], by linarith [F1.2]⟩
    · show |∫ y in R, uD y * (y.2 - lam * wv / 2 ^ 50)| ≤ ((3 : ℕ) : ℝ) / 2 ^ 25 * ω
      have e : n * m * ω - lam * wv / 2 ^ 50 * ω = (n * (m * 2 ^ 25 - lam) + (n * 2 ^ 25 - wv) * (lam / 2 ^ 25)) / 2 ^ 25 * ω := by ring
      have l1' : (lam : ℝ) / 2 ^ 25 ≤ 1 := by rw [div_le_one p25]; linarith [F1.1]
      have n0 : 0 ≤ n := g4.trans r2.1
      have n1 : n ≤ 1 := by linarith [r2.2]
      have x1' : 0 ≤ n * (m * 2 ^ 25 - lam) ∧ n * (m * 2 ^ 25 - lam) ≤ 1 * 1 :=
        ⟨mul_nonneg n0 (by linarith [F1.1]), mul_le_mul n1 (by linarith [F1.2]) (by linarith [F1.1]) zero_le_one⟩
      have x2' : 0 ≤ (n * 2 ^ 25 - wv) * (lam / 2 ^ 25) ∧ (n * 2 ^ 25 - wv) * (lam / 2 ^ 25) ≤ 1 * 1 :=
        ⟨mul_nonneg (by linarith [F2.1]) (by positivity), mul_le_mul (by linarith [F2.2]) l1' (by positivity) zero_le_one⟩
      rw [I2, eν, e, abs_mul, abs_of_pos w0, abs_div, abs_of_pos p25]; gcongr
      push_cast; exact abs_le.2 ⟨by linarith [x1'.1, x2'.1], by linarith [x1'.2, x2'.2]⟩

/-! ### Directions -/
/-- the direction computed by `mkMNode` -/
theorem dir_bd {wv q : ℕ} (h : q * q ≤ 2 ^ 100 + 3 * (wv * wv) * 2 ^ 50) (h' : 2 ^ 100 + 3 * (wv * wv) * 2 ^ 50 < (q + 1) * (q + 1)) (hw : 3 * wv ≤ 2 ^ 25) :
    |((2 ^ 100 / q : ℕ) : ℝ) / 2 ^ 50 - (dirw (wv / 2 ^ 25)).1| ≤ 2 / 2 ^ 50 ∧ |((2 ^ 75 * wv / q : ℕ) : ℝ) / 2 ^ 50 - (dirw (wv / 2 ^ 25)).2| ≤ 2 / 2 ^ 50 := by
  have q50 : 2 ^ 50 ≤ q := by
    by_contra hc
    have : (q + 1) * (q + 1) ≤ 2 ^ 50 * 2 ^ 50 := Nat.mul_le_mul (by omega) (by omega)
    rw [← pow_add] at this; omega
  have q0 : 0 < q := lt_of_lt_of_le (by positivity) q50
  have Q50 : (2 : ℝ) ^ 50 ≤ q := by exact_mod_cast q50
  have Q0 : (0 : ℝ) < q := by exact_mod_cast q0
  set x : ℝ := wv / 2 ^ 25 with hx
  have x0 : 0 ≤ x := by positivity
  have x1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]
    have : (3 : ℝ) * wv ≤ 2 ^ 25 := by exact_mod_cast hw
    have := (Nat.cast_nonneg wv : (0 : ℝ) ≤ wv); linarith
  have s2 := Real.sq_sqrt (by positivity : 0 ≤ 1 + 3 * x ^ 2)
  have s1 : 1 ≤ √(1 + 3 * x ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  unfold dirw
  set σ := √(1 + 3 * x ^ 2)
  have hN : ((2 ^ 100 + 3 * (wv * wv) * 2 ^ 50 : ℕ) : ℝ) = (2 ^ 50 * σ) ^ 2 := by
    rw [mul_pow, s2, hx]; push_cast; ring
  have a1 : (q : ℝ) ≤ 2 ^ 50 * σ := by
    refine le_of_sq_le_sq ?_ (by positivity) |> id
    rw [← hN]; have : ((q * q : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 h
    rw [Nat.cast_mul, ← pow_two] at this; exact this
  have a2 : 2 ^ 50 * σ ≤ q + 1 := by
    refine le_of_sq_le_sq ?_ (by positivity) |> id
    rw [← hN]; have : _ ≤ (((q + 1) * (q + 1) : ℕ) : ℝ) := Nat.cast_le.2 h'.le
    push_cast at this ⊢; linarith only [this]
  -- the quotient `2^100 y / q` for `0 ≤ y ≤ 1`
  have key : ∀ (U : ℕ) (y : ℝ), 0 ≤ y → y ≤ 1 → (U : ℝ) ≤ 2 ^ 100 * y / q → 2 ^ 100 * y / q < U + 1 → |(U : ℝ) / 2 ^ 50 - y * σ⁻¹| ≤ 2 / 2 ^ 50 := by
    intro U y y0 y1 u1 u2
    have b1 : 2 ^ 50 * (y * σ⁻¹) ≤ 2 ^ 100 * y / q := by
      rw [le_div_iff₀ Q0]
      calc 2 ^ 50 * (y * σ⁻¹) * q ≤ 2 ^ 50 * (y * σ⁻¹) * (2 ^ 50 * σ) := by gcongr
        _ = 2 ^ 100 * y := by field_simp; try norm_num
    have b2 : 2 ^ 100 * y / q ≤ 2 ^ 50 * (y * σ⁻¹) + 1 := by
      have c1 : y * σ⁻¹ ≤ 1 := mul_le_one₀ y1 (by positivity) (inv_le_one_of_one_le₀ s1)
      rw [div_le_iff₀ Q0]
      have c2 : 2 ^ 100 * y = 2 ^ 50 * (y * σ⁻¹) * (2 ^ 50 * σ) := by field_simp; try norm_num
      calc 2 ^ 100 * y = 2 ^ 50 * (y * σ⁻¹) * (2 ^ 50 * σ) := c2
        _ ≤ 2 ^ 50 * (y * σ⁻¹) * (q + 1) := by gcongr
        _ = 2 ^ 50 * (y * σ⁻¹) * q + 2 ^ 50 * (y * σ⁻¹) := by ring
        _ ≤ 2 ^ 50 * (y * σ⁻¹) * q + 2 ^ 50 * 1 := by gcongr
        _ ≤ _ := by linarith
    have e : (U : ℝ) / 2 ^ 50 - y * σ⁻¹ = (U - 2 ^ 50 * (y * σ⁻¹)) / 2 ^ 50 := by field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50)]; gcongr
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have d1 := div_bd (2 ^ 100) q q0; have d2 := div_bd (2 ^ 75 * wv) q q0
  have e1 : ((2 ^ 100 : ℕ) : ℝ) = 2 ^ 100 * 1 := by push_cast; ring
  have e2 : ((2 ^ 75 * wv : ℕ) : ℝ) = 2 ^ 100 * x := by rw [hx]; push_cast; ring
  rw [e1] at d1; rw [e2] at d2
  exact ⟨by simpa using key _ 1 zero_le_one le_rfl d1.1 d1.2, key _ x x0 x1 d2.1 d2.2⟩

theorem mkMNode_good {k i : ℕ} {w : Wm} (hk : k ≤ Dm) (hi : i < 16 * 2 ^ k) (h : HasM (bxM k i) vD w) : MNodeGood (mkMNode k i w) (bxM k i) vD := by
  rw [bxM_eq hk] at h ⊢
  have MB := (mean_bd vD_ok (i * 2 ^ (Dm - k)) 0 (2 ^ (Dm - k)) (4 * 2 ^ Dm)).2.2.2.2
  have SB := fun c => int_sub_c vD_ok .quo c (i * 2 ^ (Dm - k)) 0 (2 ^ (Dm - k)) (4 * 2 ^ Dm)
  have MM := fun y (hy : y ∈ Rc (i * 2 ^ (Dm - k)) 0 (2 ^ (Dm - k)) (4 * 2 ^ Dm)) => (mem_Rc hy).2.2.2
  rw [show i * 2 ^ (Dm - k) + 2 ^ (Dm - k) = (i + 1) * 2 ^ (Dm - k) by ring] at MB
  simp only [show i * 2 ^ (Dm - k) + 2 ^ (Dm - k) = (i + 1) * 2 ^ (Dm - k) by ring] at MM
  obtain ⟨g5, g6⟩ := gw_box hk hi
  have g4 := gw_nonneg (i * 2 ^ (Dm - k))
  have hW := h.a; have hM := h.aw
  generalize hR : Rc (i * 2 ^ (Dm - k)) 0 (2 ^ (Dm - k)) (4 * 2 ^ Dm) = R at *
  unfold mkMNode
  split_ifs with h0
  · exact fun h => absurd rfl h
  · have W0 : (0 : ℝ) < w.a := by exact_mod_cast Nat.pos_of_ne_zero h0
    have w0 : 0 < ∫ y in R, vD y := by rw [hW]; exact div_pos W0 k0_pos
    have F2 := floor25 (a := w.aw * 2 ^ 25) (b := 96 * 2 ^ Dm * w.a) (x := (∫ y in R, vD y * (y.2 / y.1)) / ∫ y in R, vD y)
      (Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero h0)) (by rw [hW, hM, k3]; have := k0_pos; push_cast; field_simp; ring)
    have F4 : ∀ x, _ := fun x : ℕ => floor25 (a := x * 2 ^ (Dm - k) * 2 ^ 25) (b := 48 * 2 ^ Dm) (x := gw (x * 2 ^ (Dm - k))) (by positivity)
      (by unfold gw; push_cast; ring)
    have F5 := div_bd (w.a * 2 ^ 50) (96 * 2 ^ (36 + 3 * Dm)) (by positivity)
    have e5 : ((w.a * 2 ^ 50 : ℕ) : ℝ) / (96 * 2 ^ (36 + 3 * Dm) : ℕ) = (∫ y in R, vD y) * 2 ^ 50 := by
      rw [hW, k0, show 36 + 3 * Dm = 36 + (Dm + Dm + Dm) by ring]; push_cast; simp only [pow_add]; field_simp; norm_num
    rw [e5] at F5
    clear e5
    unfold MNodeGood
    dsimp only
    set wv := w.aw * 2 ^ 25 / (96 * 2 ^ Dm * w.a)
    have V0 := F4 i; have V1 := F4 (i + 1)
    set v0 := i * 2 ^ (Dm - k) * 2 ^ 25 / (48 * 2 ^ Dm)
    set v1 := (i + 1) * 2 ^ (Dm - k) * 2 ^ 25 / (48 * 2 ^ Dm)
    set W := w.a * 2 ^ 50 / (96 * 2 ^ (36 + 3 * Dm))
    clear_value wv v0 v1 W
    generalize gw (i * 2 ^ (Dm - k)) = z0 at *; generalize gw ((i + 1) * 2 ^ (Dm - k)) = z1 at *
    have I1 := SB (wv / 2 ^ 25)
    generalize (∫ y in R, vD y) = ω at *; generalize (∫ y in R, vD y * (y.2 / y.1)) = μ at *
    have p25 : (0 : ℝ) < 2 ^ 25 := by positivity
    have r2 : z0 ≤ μ / ω ∧ μ / ω ≤ z1 := ⟨(le_div_iff₀ w0).2 MB.1, (div_le_iff₀ w0).2 MB.2⟩
    have eμ : μ = μ / ω * ω := by field_simp
    generalize μ / ω = n at *
    have q2 : z0 * 2 ^ 25 ≤ n * 2 ^ 25 ∧ n * 2 ^ 25 ≤ z1 * 2 ^ 25 := ⟨by gcongr; exact r2.1, by gcongr; exact r2.2⟩
    have B2 := max_bd (v1 + 1) wv v0
    have C2 : ((max (v1 + 1 - wv) (wv - v0) : ℕ) : ℝ) ≤ z1 * 2 ^ 25 - z0 * 2 ^ 25 + 2 :=
      max_le' (by linarith) (by push_cast; linarith [V1.1, F2.2]) (by linarith [V0.2, F2.1])
    generalize max (v1 + 1 - wv) (wv - v0) = ev at *
    push_cast at B2
    have wv3 : 3 * wv ≤ 2 ^ 25 := by
      have : ((3 * wv : ℕ) : ℝ) ≤ ((2 ^ 25 : ℕ) : ℝ) := by push_cast; linarith [F2.1]
      exact Nat.cast_le.1 this
    have ev1 : ev ≤ 2 ^ 21 := by
      have : (ev : ℝ) ≤ ((2 ^ 21 : ℕ) : ℝ) := by push_cast; linarith only [C2, g6]
      exact Nat.cast_le.1 this
    have ev2 : ev ≤ 1000000 := by
      have : (ev : ℝ) ≤ ((1000000 : ℕ) : ℝ) := by push_cast; linarith only [C2, g6]
      exact Nat.cast_le.1 this
    have rho2 : ev * 1732051 / 1000000 + 2 + (7 * (ev * ev) / 2 ^ 16 + 1) / 512 ≤ 2 ^ 22 := by
      calc _ ≤ 1000000 * 1732051 / 1000000 + 2 + (7 * (1000000 * 1000000) / 2 ^ 16 + 1) / 512 := by gcongr
        _ ≤ _ := by norm_num
    have S := slow_sq (2 ^ 100 + 3 * (wv * wv) * 2 ^ 50)
    have D := dir_bd S.1 S.2 wv3
    clear S
    have Z := div_bd (7 * (ev * ev)) (2 ^ 16) (by positivity)
    have Z2 := div_bd (7 * (ev * ev) / 2 ^ 16 + 1) 512 (by positivity)
    have Z3 := div_bd (ev * 1732051) 1000000 (by positivity)
    refine fun _ => ⟨⟨wv3, ev1, rho2, D.1, D.2, Nat.le_add_left 1 _, ?_, ?_, rfl⟩, ?_, ?_, ?_⟩
    · show 7 * ((ev : ℝ) / 2 ^ 25) ^ 2 ≤ ((7 * (ev * ev) / 2 ^ 16 + 1 : ℕ) : ℝ) / 2 ^ 34
      rw [le_div_iff₀ (by positivity)]; push_cast at Z ⊢
      have : 7 * ((ev : ℝ) / 2 ^ 25) ^ 2 * 2 ^ 34 = 7 * (ev * ev) / 2 ^ 16 := by ring
      rw [this]; norm_num at Z ⊢; linarith [Z.2]
    · show √3 * ((ev : ℝ) / 2 ^ 25) + 2 * (((7 * (ev * ev) / 2 ^ 16 + 1 : ℕ) : ℝ) / 2 ^ 35) ≤ ((ev * 1732051 / 1000000 + 2 + (7 * (ev * ev) / 2 ^ 16 + 1) / 512 : ℕ) : ℝ) / 2 ^ 25
      generalize 7 * (ev * ev) / 2 ^ 16 + 1 = ze at *
      have s3 : √3 ≤ 1.732051 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have : √3 * ev ≤ 1.732051 * ev := by gcongr
      have e : √3 * ((ev : ℝ) / 2 ^ 25) + 2 * ((ze : ℝ) / 2 ^ 35) = (√3 * ev + ze / 512) / 2 ^ 25 := by ring
      rw [e]; gcongr
      rw [Nat.cast_add, Nat.cast_add]; rw [Nat.cast_mul] at Z3; push_cast at Z2 Z3 ⊢
      linarith [Z2.2, Z3.2]
    · intro y hy
      obtain ⟨c, d⟩ := MM y hy
      refine ⟨rfl, ?_, g4.trans c, d.le.trans g5⟩
      show |y.2 / y.1 - wv / 2 ^ 25| ≤ (ev : ℝ) / 2 ^ 25
      have c' : z0 * 2 ^ 25 ≤ y.2 / y.1 * 2 ^ 25 := by gcongr
      have d' : y.2 / y.1 * 2 ^ 25 ≤ z1 * 2 ^ 25 := by gcongr
      have e : y.2 / y.1 - wv / 2 ^ 25 = (y.2 / y.1 * 2 ^ 25 - wv) / 2 ^ 25 := by field_simp
      rw [e, abs_div, abs_of_pos p25]; gcongr
      exact abs_le.2 ⟨by linarith [V0.1], by linarith [V1.2]⟩
    · show (W : ℝ) / 2 ^ 50 ≤ ω
      rw [div_le_iff₀ (by positivity)]; exact F5.1
    · show |∫ y in R, vD y * (y.2 / y.1 - wv / 2 ^ 25)| ≤ ((2 : ℕ) : ℝ) / 2 ^ 25 * ω
      have e : n * ω - wv / 2 ^ 25 * ω = (n * 2 ^ 25 - wv) / 2 ^ 25 * ω := by ring
      rw [I1, eμ, e, abs_mul, abs_of_pos w0, abs_div, abs_of_pos p25]; gcongr
      push_cast; exact abs_le.2 ⟨by linarith [F2.1], by linarith [F2.2]⟩
end
end SigmaFifteen.One
