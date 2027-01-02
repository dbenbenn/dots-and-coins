import Solutions.Sigma14.PartB9
/-! Part B10: soundness of the Taylor branch, continued. -/
namespace SigmaFourteen.PartB

/-- the third-order expansion with the remainder constant `K` -/
noncomputable def expn (v0 vx vy vd : ℕ → ℤ) (ξ η δ K : ℝ) (N : ℕ) : ℝ :=
  aff (v0 0) (vx 0) (vy 0) (vd 0) ξ η + aff (v0 1) (vx 1) (vy 1) (vd 1) ξ η * δ + aff (v0 2) (vx 2) (vy 2) (vd 2) ξ η * δ ^ 2 / 2
    + aff (v0 3) (vx 3) (vy 3) (vd 3) ξ η * δ ^ 3 / 6 + (N * 2 ^ 23 * K) * δ ^ 4 / 24 + N * 2 ^ 31

theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nshr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem nshl (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl

theorem Zc_le (a2 a3 u1 u2 u3 r K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (a2 + u2 : ℝ) + (a3 + u3) * (r / 2 ^ 30) / 3 + (K * 2 ^ 23) * (r / 2 ^ 30) ^ 2 / 12 ≤ C ∧
    C * (r / 2 ^ 30) / 2 + u1 ≤ zc a2 a3 u1 u2 u3 r K := by
  have q1 := fl_lt (K * (r * r)) (2 ^ 9) (by norm_num)
  have q2 := fl_lt ((a3 + u3) * r + K * (r * r) / 2 ^ 9) 3221225472 (by norm_num)
  refine ⟨((a2 + u2 + ((a3 + u3) * r + K * (r * r) / 2 ^ 9) / 3221225472 + 2 : ℕ) : ℝ), Nat.cast_nonneg _, ?_, ?_⟩
  · push_cast at q1 q2 ⊢
    generalize (((K * (r * r) / 2 ^ 9 : ℕ)) : ℝ) = x at *
    generalize ((((a3 + u3) * r + K * (r * r) / 2 ^ 9) / 3221225472 : ℕ) : ℝ) = y at *
    linarith
  · have q3 := fl_lt ((a2 + u2 + ((a3 + u3) * r + K * (r * r) / 2 ^ 9) / 3221225472 + 2) * r) (2 ^ 31) (by norm_num)
    unfold zc
    simp only [nadd, nmul, ndiv, nshr]
    rw [shr, shr]
    generalize a2 + u2 + ((a3 + u3) * r + K * (r * r) / 2 ^ 9) / 3221225472 + 2 = C at *
    push_cast at q3 ⊢
    linarith

section
variable {Hx Hy Hw X Y W N zx zy zd z0 r1 r2 r th cb Kc : ℕ} {k : Out} {v0 vx vy vd : ℕ → ℤ}

theorem tay4_sound {pq E cX cY Pp Pm K : ℕ}
    (h : tay4 Hx Hy (Hx * Hy) X Y N zx zy zd z0 (X * Y) pq r1 r2 r th E cX cY Pp Pm W K k = true)
    (hN : 0 < N) (hX : Hx < X) (hY : Hy < Y) (hcb : cb ≤ 2 ^ 31)
    (d0 : Digs zx zy zd z0 N 4352 (v0 0) (vx 0) (vy 0) (vd 0)) (d1 : Digs zx zy zd z0 N 8832 (v0 1) (vx 1) (vy 1) (vd 1))
    (d2 : Digs zx zy zd z0 N 13312 (v0 2) (vx 2) (vy 2) (vd 2)) (d3 : Digs zx zy zd z0 N 17792 (v0 3) (vx 3) (vy 3) (vd 3))
    (hpq : pq = (Hx + Hy) * (Hx + Hy) + Hw * Hw) (hE : E = (X + Y) * 2 ^ 30) (hcX : cX = cb * X) (hcY : cY = cb * Y)
    (hPp : Pp = E * (X + Y)) (hPm : Pm = (W * W) * 2 ^ 30 + 2 * cY * X) (hK : K = N * Kc) (hr1 : r1 ≤ r) (hr2 : r2 ≤ r) :
    ∃ c x y w : ℕ, k c x y w = true ∧ (0 < x → 0 < y → 0 < w → ∀ {ξ η ζ δ p : ℝ}, |ξ| ≤ Hx → |η| ≤ Hy → |ζ| ≤ Hw →
      δ * (2 * (X + ξ) * (Y + η)) = (X + ξ) ^ 2 + (Y + η) ^ 2 - (W + ζ) ^ 2 - 2 * ((cb:ℝ) / 2 ^ 30 - 1) * (X + ξ) * (Y + η) →
      -((r1:ℝ) / 2 ^ 30) ≤ δ → δ ≤ (r2:ℝ) / 2 ^ 30 → p ≤ expn v0 vx vy vd ξ η δ Kc N →
      156 / (N * 2 ^ 23) * p ≤ (c - cB) + (x - lB) * ξ + (y - lB) * η + (w - lB) * ζ + (Hx + Hy + Hw)) := by
  have h : tay6 Hx Hy (Hx * Hy) X Y N zx zy zd z0 (X * Y) pq r1 r2 r th (zc (dig z0 13312 - N * K0) (absd (dig z0 17792) (N * K0))
      (var zx zy zd Hx Hy (Hx * Hy) 8832) (var zx zy zd Hx Hy (Hx * Hy) 13312) (var zx zy zd Hx Hy (Hx * Hy) 17792) r K) E cX cY Pp Pm W k
      (8 * dig z0 8832 + zc (dig z0 13312 - N * K0) (absd (dig z0 17792) (N * K0))
      (var zx zy zd Hx Hy (Hx * Hy) 8832) (var zx zy zd Hx Hy (Hx * Hy) 13312) (var zx zy zd Hx Hy (Hx * Hy) 17792) r K * th)
      (8 * (N * K0 + zc (dig z0 13312 - N * K0) (absd (dig z0 17792) (N * K0))
      (var zx zy zd Hx Hy (Hx * Hy) 8832) (var zx zy zd Hx Hy (Hx * Hy) 13312) (var zx zy zd Hx Hy (Hx * Hy) 17792) r K)) = true := h
  have hxy : 0 < X * Y := Nat.mul_pos (by omega) (by omega)
  obtain ⟨c, x, y, w, hk, H⟩ := tay6_sound h hN hxy d0
  refine ⟨c, x, y, w, hk, fun px py pw ξ η ζ δ p hξ hη hζ hδ hl hu hp => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (H px py pw hξ hη hζ)
  clear H hk h
  have hX' : (Hx:ℝ) < X := by exact_mod_cast hX
  have hY' : (Hy:ℝ) < Y := by exact_mod_cast hY
  have hx0 : (0:ℝ) ≤ Hx := Nat.cast_nonneg _
  have hy0 : (0:ℝ) ≤ Hy := Nat.cast_nonneg _
  have hX0 : (0:ℝ) < X := by linarith
  have hY0 : (0:ℝ) < Y := by linarith
  have hcb' : (cb:ℝ) ≤ 2 ^ 31 := by exact_mod_cast hcb
  have hc : |(cb:ℝ) / 2 ^ 30 - 1| ≤ 1 := by
    have : (0:ℝ) ≤ cb := Nat.cast_nonneg _
    rw [abs_le]; constructor
    · have : (0:ℝ) ≤ cb / 2 ^ 30 := by positivity
      linarith
    · have : (cb:ℝ) / 2 ^ 30 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith
  have hpq' : (pq:ℝ) = (Hx + Hy) ^ 2 + Hw ^ 2 := by rw [hpq]; push_cast; ring
  have hr1' : (r1:ℝ) ≤ r := by exact_mod_cast hr1
  have hr2' : (r2:ℝ) ≤ r := by exact_mod_cast hr2
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have hdr : |δ| ≤ (r:ℝ) / 2 ^ 30 := by
    have a1 : (r1:ℝ) / 2 ^ 30 ≤ r / 2 ^ 30 := by gcongr
    have a2 : (r2:ℝ) / 2 ^ 30 ≤ r / 2 ^ 30 := by gcongr
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hxy' : (0:ℝ) < X * Y := by positivity
  have L := delta_lin (ν := (2 * r * (Hx * Y + Hy * X + Hx * Hy) + pq * 2 ^ 30) / (2 * (X * Y)) / 2 ^ 30) hX' hY' hc hξ hη hζ hδ hpq'.ge hdr
    (le_of_eq (by field_simp))
  -- the nonlinear part
  have w1 := var_cast (Hx := Hx) (Hy := Hy) (hh := Hx * Hy) d1
  have w2 := var_cast (Hx := Hx) (Hy := Hy) (hh := Hx * Hy) d2
  have w3 := var_cast (Hx := Hx) (Hy := Hy) (hh := Hx * Hy) d3
  have a1 := aff_var (v0 := v0 1) (vx := vx 1) (vy := vy 1) (vd := vd 1) hξ hη
  have a2 := aff_var (v0 := v0 2) (vx := vx 2) (vy := vy 2) (vd := vd 2) hξ hη
  have a3 := aff_var (v0 := v0 3) (vx := vx 3) (vy := vy 3) (vd := vd 3) hξ hη
  push_cast at w1 w2 w3
  rw [← w1] at a1; rw [← w2] at a2; rw [← w3] at a3
  have e1 : (dig z0 8832 : ℝ) = N * K0 + v0 1 := by exact_mod_cast d1.h0
  have e2 : (dig z0 13312 : ℝ) = N * K0 + v0 2 := by exact_mod_cast d2.h0
  have e3 : (dig z0 17792 : ℝ) = N * K0 + v0 3 := by exact_mod_cast d3.h0
  generalize var zx zy zd Hx Hy (Hx * Hy) 8832 = u1 at *
  generalize var zx zy zd Hx Hy (Hx * Hy) 13312 = u2 at *
  generalize var zx zy zd Hx Hy (Hx * Hy) 17792 = u3 at *
  have b2 : (v0 2 : ℝ) ≤ (dig z0 13312 - N * K0 : ℕ) := by
    have : dig z0 13312 ≤ dig z0 13312 - N * K0 + N * K0 := by omega
    have : (dig z0 13312 : ℝ) ≤ (dig z0 13312 - N * K0 : ℕ) + N * K0 := by exact_mod_cast this
    linarith
  have b3 : (absd (dig z0 17792) (N * K0) : ℝ) = |(v0 3 : ℝ)| := by rw [absd_cast, e3]; push_cast; rw [add_sub_cancel_left]
  obtain ⟨C, hC, hC1, hC2⟩ := Zc_le (dig z0 13312 - N * K0) (absd (dig z0 17792) (N * K0)) u1 u2 u3 r K
  generalize zc (dig z0 13312 - N * K0) (absd (dig z0 17792) (N * K0)) u1 u2 u3 r K = Z at *
  have hKc : (0:ℝ) ≤ N * 2 ^ 23 * Kc := by positivity
  have eA3 : |aff (v0 3) (vx 3) (vy 3) (vd 3) ξ η| ≤ absd (dig z0 17792) (N * K0) + u3 := by
    rw [b3]; have := abs_add_le (aff (v0 3) (vx 3) (vy 3) (vd 3) ξ η - v0 3) (v0 3); rw [sub_add_cancel] at this; linarith
  have eA2 := (abs_le.1 a2).2
  have hm : (0:ℝ) ≤ max (r1 * th : ℝ) (r2 * (16 - th : ℕ)) := le_max_of_le_left (by positivity)
  have T := taylor_bound (K := N * 2 ^ 23 * Kc) (ρ := N * 2 ^ 31) (Z := Z) (t := ((th:ℝ) - 8) / 8)
    (R := Z * max (r1 * th : ℝ) (r2 * (16 - th : ℕ)) / 2 ^ 33) hp hu hl
    (by gcongr) (by gcongr) a1 hC hKc (by
      refine le_trans ?_ hC1
      have : |aff (v0 3) (vx 3) (vy 3) (vd 3) ξ η| * ((r:ℝ) / 2 ^ 30) ≤ (absd (dig z0 17792) (N * K0) + u3) * (r / 2 ^ 30) := by gcongr
      rw [hK]; push_cast; linarith) hC2 (by have : (0:ℝ) ≤ th := Nat.cast_nonneg _
                                            linarith) (by positivity) (by
      have := mul_le_mul_of_nonneg_left (le_max_left (r1 * th : ℝ) (r2 * (16 - th : ℕ))) (Nat.cast_nonneg (α := ℝ) Z)
      linarith) (fun ht => by
      have h16 : th ≤ 16 := by
        have : (th:ℝ) ≤ 16 := by linarith
        exact_mod_cast this
      have := mul_le_mul_of_nonneg_left (le_max_right (r1 * th : ℝ) (r2 * (16 - th : ℕ))) (Nat.cast_nonneg (α := ℝ) Z)
      rw [Nat.cast_sub h16] at this ⊢
      push_cast at this ⊢
      linarith) L
  have eA0 : aff (v0 0) (vx 0) (vy 0) (vd 0) ξ η ≤ v0 0 + vx 0 * ξ + vy 0 * η + |(vd 0:ℝ)| * (Hx * Hy) := by
    have := (le_abs_self _).trans (abs_mul_le (le_refl |(vd 0:ℝ)|) (abs_mul_le hξ hη)); unfold aff; linarith
  have eD : ((8 * dig z0 8832 + Z * th : ℕ) : ℝ) - ((8 * (N * K0 + Z) : ℕ) : ℝ) = 8 * (v0 1 + Z * (((th:ℝ) - 8) / 8)) := by
    push_cast; rw [e1]; ring
  rw [eD]
  generalize (v0 1 + Z * (((th:ℝ) - 8) / 8) : ℝ) = D at *
  have eDa : |8 * D| = 8 * |D| := by rw [abs_mul]; norm_num
  have eL : (8 * D) * (((Pp:ℝ) - Pm) + 2 * ((E:ℝ) - cY) * ξ + 2 * ((E:ℝ) - cX) * η - 2 * (W * 2 ^ 30) * ζ) / (((X * Y : ℕ):ℝ) * 2 ^ 34)
      = D * (((X:ℝ) ^ 2 + Y ^ 2 - W ^ 2 - 2 * ((cb:ℝ) / 2 ^ 30 - 1) * X * Y + 2 * (X - ((cb:ℝ) / 2 ^ 30 - 1) * Y) * ξ
        + 2 * (Y - ((cb:ℝ) / 2 ^ 30 - 1) * X) * η - 2 * W * ζ) / (2 * (X * Y))) := by
    rw [hPp, hPm, hcX, hcY, hE]; push_cast; field_simp; ring
  rw [eL, eDa]
  refine T.trans ?_
  push_cast
  have eν : |D| * ((2 * r * (Hx * Y + Hy * X + Hx * Hy) + pq * 2 ^ 30) / (2 * (X * Y)) / 2 ^ 30 : ℝ)
      = 8 * |D| * ((2 * r * (Hx * Y + Hy * X + Hx * Hy) + pq * 2 ^ 30) / (2 * (X * Y))) / 2 ^ 33 := by ring
  linarith
end
end SigmaFourteen.PartB
