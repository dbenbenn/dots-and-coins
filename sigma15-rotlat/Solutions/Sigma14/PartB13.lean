import Solutions.Sigma14.PartB12
/-! Part B13: soundness of the cap branch. -/
namespace SigmaFourteen.PartB
open Finset

abbrev YY : ℕ := 2 ^ 80
theorem dg80_eq (z s : ℕ) : dg80 z (Nat.mul 80 s) = z / YY ^ s % YY := by
  unfold dg80 YY
  rw [show ((nat_lit 0xffffffffffffffffffff : ℕ)) = 2 ^ 80 - 1 by norm_num, land_mask, nmul]
  change (z >>> (80 * s)) % _ = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul]

/-- `w` is the word of the caps `r q`, `q < 21` -/
def ROK (w : ℕ) (r : ℕ → ℤ) : Prop := ∃ q : ℕ → ℕ, (∀ i < 21, (q i : ℤ) = r i + 2 ^ 30 ∧ q i ≤ 2 ^ 31) ∧ w = pkg YY 21 q

theorem ZR_eq : ZR = pkg YY 21 (fun _ => 2 ^ 60) := by
  unfold pkg ZR YY
  decide +kernel

theorem dg_pkg (q : ℕ → ℕ) {i : ℕ} (hi : i < 21) (h : ∀ j ≤ i, q j < 2 ^ 80) : dg80 (pkg YY 21 q) (Nat.mul 80 i) = q i := by
  rw [dg80_eq, pkg, digit_sum (by norm_num) q 21 i hi h]

theorem combR_dig0 {q0 q1 q2 q3 : ℕ → ℕ} {r : ℕ → ℕ → ℤ} (e0 : ∀ i < 21, (q0 i : ℤ) = r 0 i + 2 ^ 30 ∧ q0 i ≤ 2 ^ 31)
    (e1 : ∀ i < 21, (q1 i : ℤ) = r 1 i + 2 ^ 30 ∧ q1 i ≤ 2 ^ 31) (e2 : ∀ i < 21, (q2 i : ℤ) = r 2 i + 2 ^ 30 ∧ q2 i ≤ 2 ^ 31)
    (e3 : ∀ i < 21, (q3 i : ℤ) = r 3 i + 2 ^ 30 ∧ q3 i ≤ 2 ^ 31)
    {a a' b b' : ℕ} (hx : a + a' ≤ 2965820) (hy : b + b' ≤ 2965820) {q : ℕ} (hq : q < 21) :
    (dg80 ((a' * (b' * pkg YY 21 q0 + b * pkg YY 21 q2) + a * (b' * pkg YY 21 q1 + b * pkg YY 21 q3))) (Nat.mul 80 q) : ℤ)
      = (a + a') * (b + b') * 2 ^ 30 + b0 (fun s => r s q) a a' b b' ∧
    (dg80 ((b' * pkg YY 21 q1 + b * pkg YY 21 q3) + ZR - (b' * pkg YY 21 q0 + b * pkg YY 21 q2)) (Nat.mul 80 q) : ℤ) = 2 ^ 60 + bx (fun s => r s q) b b' ∧
    (dg80 ((a' * pkg YY 21 q2 + a * pkg YY 21 q3) + ZR - (a' * pkg YY 21 q0 + a * pkg YY 21 q1)) (Nat.mul 80 q) : ℤ) = 2 ^ 60 + by' (fun s => r s q) a a' ∧
    (dg80 (pkg YY 21 q0 + pkg YY 21 q3 + ZR - (pkg YY 21 q1 + pkg YY 21 q2)) (Nat.mul 80 q) : ℤ) = 2 ^ 60 + bd (fun s => r s q) := by
  have two : ∀ (u v x y : ℕ), u + v ≤ 2965820 → x ≤ 2 ^ 31 → y ≤ 2 ^ 31 → u * x + v * y ≤ 2965820 * 2 ^ 31 := fun u v x y h hx hy =>
    calc u * x + v * y ≤ u * 2 ^ 31 + v * 2 ^ 31 := add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy)
      _ = (u + v) * 2 ^ 31 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
  have b0' : b' + b ≤ 2965820 := by omega
  have a0' : a' + a ≤ 2965820 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pk_mul, pk_add]
    rw [dg_pkg _ hq]
    · push_cast; rw [(e0 q hq).1, (e1 q hq).1, (e2 q hq).1, (e3 q hq).1]; simp only [b0]; ring
    · intro j hj
      have hj : j < 21 := by omega
      have h1 := two b' b _ _ b0' (e0 j hj).2 (e2 j hj).2; have h2 := two b' b _ _ b0' (e1 j hj).2 (e3 j hj).2
      calc _ ≤ a' * (2965820 * 2 ^ 31) + a * (2965820 * 2 ^ 31) := add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
        _ = (a' + a) * (2965820 * 2 ^ 31) := by ring
        _ ≤ 2965820 * (2965820 * 2 ^ 31) := Nat.mul_le_mul_right _ a0'
        _ < _ := by norm_num
  · simp only [pk_mul, pk_add, ZR_eq]
    have h1 : ∀ j < 21, b' * q0 j + b * q2 j ≤ b' * q1 j + b * q3 j + 2 ^ 60 := fun j hj => by
      have := two b' b _ _ b0' (e0 j hj).2 (e2 j hj).2; omega
    rw [pk_sub _ _ h1, dg_pkg _ hq, Nat.cast_sub (h1 q hq)]
    · push_cast; rw [(e0 q hq).1, (e1 q hq).1, (e2 q hq).1, (e3 q hq).1]; simp only [bx]; ring
    · intro j hj; have := two b' b _ _ b0' (e1 j (by omega)).2 (e3 j (by omega)).2; omega
  · simp only [pk_mul, pk_add, ZR_eq]
    have h1 : ∀ j < 21, a' * q0 j + a * q1 j ≤ a' * q2 j + a * q3 j + 2 ^ 60 := fun j hj => by
      have := two a' a _ _ a0' (e0 j hj).2 (e1 j hj).2; omega
    rw [pk_sub _ _ h1, dg_pkg _ hq, Nat.cast_sub (h1 q hq)]
    · push_cast; rw [(e0 q hq).1, (e1 q hq).1, (e2 q hq).1, (e3 q hq).1]; simp only [by']; ring
    · intro j hj; have := two a' a _ _ a0' (e2 j (by omega)).2 (e3 j (by omega)).2; omega
  · simp only [pk_add, ZR_eq]
    have h1 : ∀ j < 21, q1 j + q2 j ≤ q0 j + q3 j + 2 ^ 60 := fun j hj => by
      have := (e1 j hj).2; have := (e2 j hj).2; omega
    rw [pk_sub _ _ h1, dg_pkg _ hq, Nat.cast_sub (h1 q hq)]
    · push_cast; rw [(e0 q hq).1, (e1 q hq).1, (e2 q hq).1, (e3 q hq).1]; simp only [bd]; ring
    · intro j hj; have := (e0 j (by omega)).2; have := (e3 j (by omega)).2; omega

/-- the arc number `q` -/
def InCap (q : ℕ) (u : ℝ) : Prop := (1 ≤ q → q ≤ 10 → 1 - 1 / 2 ^ (q - 1) ≤ u) ∧ (11 ≤ q → u ≤ -1 + 1 / 2 ^ (q - 11))

theorem and'_iff {a b : Bool} : and' a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [and']
theorem or'_iff {a b : Bool} : or' a b = true ↔ a = true ∨ b = true := by cases a <;> cases b <;> simp [or']

theorem capok_sound {q xl xh yl yh wl wh : ℕ} (h : capok q xl xh yl yh wl wh = true) {x y w u : ℝ} (hx0 : 0 < x) (hy0 : 0 < y)
    (h1 : xl ≤ x) (h2 : x ≤ xh) (h3 : yl ≤ y) (h4 : y ≤ yh) (h5 : wl ≤ w) (h6 : w ≤ wh) (hu : u * (2 * x * y) = x ^ 2 + y ^ 2 - w ^ 2) :
    q < 21 ∧ InCap q u := by
  have hxl : (0:ℝ) ≤ xl := Nat.cast_nonneg _
  have hyl : (0:ℝ) ≤ yl := Nat.cast_nonneg _
  have hwl : (0:ℝ) ≤ wl := Nat.cast_nonneg _
  have hxy : 0 < 2 * x * y := by positivity
  have hp : (xl:ℝ) * yl ≤ x * y := mul_le_mul h1 h3 hyl hx0.le
  unfold capok at h
  cases h0 : Nat.beq q 0
  · rw [h0] at h
    have hq0 : q ≠ 0 := by rintro rfl; cases h0
    cases hq : Nat.ble q 10
    · rw [hq] at h
      obtain ⟨ha, hb⟩ := and'_iff.1 h
      have hq20 : q ≤ 20 := Nat.le_of_ble_eq_true ha
      have hq11 : 11 ≤ q := by
        by_contra h'; rw [Nat.ble_eq_true_of_le (by omega)] at hq; cases hq
      have hb := Nat.le_of_ble_eq_true hb
      change ((xh + yh) * (xh + yh)) <<< (q - 11) ≤ (wl * wl) <<< (q - 11) + 2 * (xl * yl) at hb
      rw [shl, shl] at hb
      have hb' : ((xh:ℝ) + yh) * (xh + yh) * 2 ^ (q - 11) ≤ wl * wl * 2 ^ (q - 11) + 2 * (xl * yl) := by exact_mod_cast hb
      refine ⟨by omega, fun _ h' => by omega, fun _ => ?_⟩
      have hs : (0:ℝ) < 2 ^ (q - 11) := by positivity
      have e1 : (x + y) * (x + y) ≤ (xh + yh) * (xh + yh) := mul_self_le_mul_self (by linarith) (by linarith)
      have e2 : (wl:ℝ) * wl ≤ w * w := mul_self_le_mul_self hwl h5
      have e3 : ((x + y) * (x + y) - w * w) * 2 ^ (q - 11) ≤ 2 * (x * y) := by
        have := mul_le_mul_of_nonneg_right e1 hs.le; have := mul_le_mul_of_nonneg_right e2 hs.le; linarith
      have e4 : (1 + u) * 2 ^ (q - 11) ≤ 1 := by
        refine le_of_mul_le_mul_right ?_ hxy
        have : (1 + u) * 2 ^ (q - 11) * (2 * x * y) = ((x + y) * (x + y) - w * w) * 2 ^ (q - 11) := by linear_combination (2 ^ (q - 11)) * hu
        linarith
      have := (le_div_iff₀ hs).2 e4
      linarith
    · rw [hq] at h
      have hq10 : q ≤ 10 := Nat.le_of_ble_eq_true hq
      have hb := Nat.le_of_ble_eq_true h
      change (wh * wh) <<< (q - 1) ≤ ((xl - yh + (yl - xh)) * (xl - yh + (yl - xh))) <<< (q - 1) + 2 * (xl * yl) at hb
      rw [shl, shl] at hb
      have hb' : (wh:ℝ) * wh * 2 ^ (q - 1) ≤ ((xl - yh + (yl - xh) : ℕ):ℝ) * ((xl - yh + (yl - xh) : ℕ):ℝ) * 2 ^ (q - 1) + 2 * (xl * yl) := by exact_mod_cast hb
      refine ⟨by omega, fun _ _ => ?_, fun h' => by omega⟩
      have hs : (0:ℝ) < 2 ^ (q - 1) := by positivity
      have e1 : w * w ≤ wh * wh := mul_self_le_mul_self (by linarith) h6
      have e2 : ((xl - yh + (yl - xh) : ℕ):ℝ) * ((xl - yh + (yl - xh) : ℕ):ℝ) ≤ (x - y) * (x - y) := by
        rw [← abs_mul_abs_self (x - y)]
        refine mul_self_le_mul_self (Nat.cast_nonneg _) ?_
        rcases Nat.le_total xl yh with g | g
        · rw [Nat.sub_eq_zero_of_le g, zero_add]
          rcases Nat.le_total yl xh with g2 | g2
          · rw [Nat.sub_eq_zero_of_le g2]; simp
          · rw [Nat.cast_sub g2]; have := neg_le_abs (x - y); linarith
        · have g2 : yl ≤ xh := by
            have g' : (yh:ℝ) ≤ xl := by exact_mod_cast g
            have : (yl:ℝ) ≤ xh := by linarith
            exact_mod_cast this
          rw [Nat.sub_eq_zero_of_le g2, add_zero, Nat.cast_sub g]; have := le_abs_self (x - y); linarith
      have e3 : (w * w - (x - y) * (x - y)) * 2 ^ (q - 1) ≤ 2 * (x * y) := by
        have := mul_le_mul_of_nonneg_right e1 hs.le; have := mul_le_mul_of_nonneg_right e2 hs.le; linarith
      have e4 : (1 - u) * 2 ^ (q - 1) ≤ 1 := by
        refine le_of_mul_le_mul_right ?_ hxy
        have : (1 - u) * 2 ^ (q - 1) * (2 * x * y) = (w * w - (x - y) * (x - y)) * 2 ^ (q - 1) := by linear_combination (-2 ^ (q - 1)) * hu
        linarith
      have := (le_div_iff₀ hs).2 e4
      linarith
  · have : q = 0 := Nat.eq_of_beq_eq_true h0
    subst this
    exact ⟨by norm_num, fun h' => by omega, fun h' => by omega⟩

/-- the caps `r` bound the polynomial of `M` on the arcs -/
def CapB (M r : ℕ → ℤ) : Prop := ∀ q < 21, ∀ u : ℝ, |u| ≤ 1 → InCap q u → ply M u ≤ r q

theorem cap_sound {R0 R1 R2 R3 a a' b b' N Hx Hy q : ℕ} {k : Out} {M r : ℕ → ℕ → ℤ}
    (h : cap R0 R1 R2 R3 (R0 + R3 + ZR - (R1 + R2)) a a' b b' N Hx Hy q k = true)
    (h0 : ROK R0 (r 0)) (h1 : ROK R1 (r 1)) (h2 : ROK R2 (r 2)) (h3 : ROK R3 (r 3)) (hC : ∀ s < 4, CapB (M s) (r s))
    (hx : a + a' ≤ 2965820) (hy : b + b' ≤ 2965820) (hN : N = (a + a') * (b + b')) (hN0 : 0 < N) (hq : q < 21) :
    ∃ c x y w : ℕ, k c x y w = true ∧ (0 < x → 0 < y → 0 < w → ∀ {ξ η ζ u Hw : ℝ}, |ξ| ≤ Hx → |η| ≤ Hy → |ζ| ≤ Hw →
      |u| ≤ 1 → InCap q u → 0 ≤ a + ξ → 0 ≤ a' - ξ → 0 ≤ b + η → 0 ≤ b' - η →
      156 / N * bil M (a + a') (b + b') (a + ξ) (b + η) u ≤ (c - cB) + (x - lB) * ξ + (y - lB) * η + (w - lB) * ζ + (Hx + Hy + Hw)) := by
  obtain ⟨q0, e0, w0⟩ := h0
  obtain ⟨q1, e1, w1⟩ := h1
  obtain ⟨q2, e2, w2⟩ := h2
  obtain ⟨q3, e3, w3⟩ := h3
  obtain ⟨g0, gx, gy, gd⟩ := combR_dig0 e0 e1 e2 e3 hx hy hq
  rw [← w0, ← w1, ← w2, ← w3] at g0 gx gy gd
  refine ⟨156 * (dg80 (a' * (b' * R0 + b * R2) + a * (b' * R1 + b * R3)) (Nat.mul 80 q) + absd (dg80 (R0 + R3 + ZR - (R1 + R2)) (Nat.mul 80 q)) 1152921504606846976 * (Hx * Hy)) / N + 23887109848255430657,
    (156 * dg80 (b' * R1 + b * R3 + ZR - (b' * R0 + b * R2)) (Nat.mul 80 q) + LB * N - 179855754718668128256) / N,
    (156 * dg80 (a' * R2 + a * R3 + ZR - (a' * R0 + a * R1)) (Nat.mul 80 q) + LB * N - 179855754718668128256) / N, LB, h, ?_⟩
  intro px py _ ξ η ζ u Hw hξ hη hζ hu1 hu x0 x1 y0 y1
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  have eLB : (LB:ℝ) = 2 ^ 44 := by unfold LB; norm_num
  have b1 : ∀ s < 4, ply (M s) u ≤ r s q := fun s hs => hC s hs q hq u hu1 hu
  have B : bil M (a + a') (b + b') (a + ξ) (b + η) u ≤ aff (b0 (fun s => r s q) a a' b b') (bx (fun s => r s q) b b') (by' (fun s => r s q) a a') (bd (fun s => r s q)) ξ η := by
    have p0 := mul_le_mul_of_nonneg_left (b1 0 (by norm_num)) (mul_nonneg x1 y1)
    have p1 := mul_le_mul_of_nonneg_left (b1 1 (by norm_num)) (mul_nonneg x0 y1)
    have p2 := mul_le_mul_of_nonneg_left (b1 2 (by norm_num)) (mul_nonneg x1 y0)
    have p3 := mul_le_mul_of_nonneg_left (b1 3 (by norm_num)) (mul_nonneg x0 y0)
    unfold bil
    refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add p0 p1) (add_le_add p2 p3)).trans (le_of_eq ?_))
    · ring
    · simp only [aff, b0, bx, by', bd]; push_cast; ring
  generalize dg80 (a' * (b' * R0 + b * R2) + a * (b' * R1 + b * R3)) (Nat.mul 80 q) = d0 at *
  generalize dg80 (b' * R1 + b * R3 + ZR - (b' * R0 + b * R2)) (Nat.mul 80 q) = dx at *
  generalize dg80 (a' * R2 + a * R3 + ZR - (a' * R0 + a * R1)) (Nat.mul 80 q) = dy at *
  generalize dg80 (R0 + R3 + ZR - (R1 + R2)) (Nat.mul 80 q) = dd at *
  generalize b0 (fun s => r s q) a a' b b' = v0 at *
  generalize bx (fun s => r s q) b b' = vx at *
  generalize by' (fun s => r s q) a a' = vy at *
  generalize bd (fun s => r s q) = vd at *
  have g0' : (d0:ℝ) = N * 2 ^ 30 + v0 := by rw [hN]; exact_mod_cast g0
  have gx' : (dx:ℝ) = 2 ^ 60 + vx := by exact_mod_cast gx
  have gy' : (dy:ℝ) = 2 ^ 60 + vy := by exact_mod_cast gy
  have gd' : (dd:ℝ) = 2 ^ 60 + vd := by exact_mod_cast gd
  have ax := slope hN0 rfl px (s := 156 / N * vx) (B := lB) (by push_cast; rw [gx', eLB]; field_simp; ring) hξ
  have ay := slope hN0 rfl py (s := 156 / N * vy) (B := lB) (by push_cast; rw [gy', eLB]; field_simp; ring) hη
  have hd := (le_abs_self _).trans (abs_mul_le (le_refl |(vd:ℝ)|) (abs_mul_le hξ hη))
  have f := fl_lt (156 * (d0 + absd dd 1152921504606846976 * (Hx * Hy))) N hN0
  have eab : (absd dd 1152921504606846976 : ℝ) = |(vd:ℝ)| := by rw [absd_cast, gd']; push_cast; norm_num
  have hHw := (abs_nonneg _).trans hζ
  have f2 : 156 / (N:ℝ) * (v0 + |(vd:ℝ)| * (Hx * Hy)) + 156 * 2 ^ 30 ≤ ((156 * (d0 + absd dd 1152921504606846976 * (Hx * Hy)) / N : ℕ) : ℝ) + 1 := by
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) f.le) hN'
    push_cast [eab]; rw [g0']; field_simp; ring
  have T := mul_le_mul_of_nonneg_left (B.trans (by unfold aff; linarith : _ ≤ (v0 + |(vd:ℝ)| * (Hx * Hy)) + vx * ξ + vy * η)) (by positivity : (0:ℝ) ≤ 156 / N)
  refine T.trans ?_
  rw [Nat.cast_add, eLB]
  have ec : ((23887109848255430657 : ℕ) : ℝ) = cB - 156 * 2 ^ 30 + 1 := by norm_num
  rw [ec]
  have e : 156 / (N:ℝ) * ((v0 + |(vd:ℝ)| * (Hx * Hy)) + vx * ξ + vy * η) = 156 / N * (v0 + |(vd:ℝ)| * (Hx * Hy)) + 156 / N * vx * ξ + 156 / N * vy * η := by ring
  rw [e]
  linarith
end SigmaFourteen.PartB
