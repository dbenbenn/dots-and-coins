import Solutions.Sigma14.PartB6
import Solutions.Sigma14.PartB7
/-! Part B8: the numbers computed by `tay6` bound the angular term. -/
namespace SigmaFourteen.PartB

theorem fl_lt (n d : ℕ) (hd : 0 < d) : (n:ℝ) < ((n / d : ℕ) + 1) * d := by
  have := Nat.lt_div_mul_add (a := n) hd
  have h : n < (n / d + 1) * d := by linarith
  exact_mod_cast h
theorem fl_le (n d : ℕ) : ((n / d : ℕ) : ℝ) * d ≤ n := by exact_mod_cast Nat.div_mul_le_self n d

/-- a slope rounded down with bias -/
theorem slope {n m D x : ℕ} (hD : 0 < D) (hx : x = (n - m) / D) (h0 : 0 < x) {s ξ H B : ℝ} (hs : s * D = n - m - B * D) (hξ : |ξ| ≤ H) :
    s * ξ ≤ (x - B) * ξ + H := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hnm : m ≤ n := by
    by_contra h; rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_div] at hx; omega
  have h1 := fl_lt (n - m) D hD; have h2 := fl_le (n - m) D
  rw [← hx, Nat.cast_sub hnm] at h1 h2
  have h3 : (x:ℝ) ≤ s + B := by
    by_contra h; have := mul_lt_mul_of_pos_right (not_le.1 h) hD'; linarith
  have h4 : s + B ≤ x + 1 := by
    by_contra h; have := mul_lt_mul_of_pos_right (not_le.1 h) hD'; linarith
  have h5 : (s - (x - B)) * ξ ≤ 1 * H := (le_abs_self _).trans (abs_mul_le (abs_le.2 ⟨by linarith, by linarith⟩) hξ)
  linarith

/-- an upper bound rounded up with bias -/
theorem upper {n m D : ℕ} (hD : 0 < D) {s B : ℝ} (hs : s * D = n - m - B * D) : s + B ≤ ((n - m) / D : ℕ) + 1 := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have h1 := fl_lt (n - m) D hD
  have h2 : (n:ℝ) - m ≤ (n - m : ℕ) := by
    have : n ≤ n - m + m := by omega
    have : (n:ℝ) ≤ ((n - m : ℕ):ℝ) + m := by exact_mod_cast this
    linarith
  by_contra h; have := mul_lt_mul_of_pos_right (not_le.1 h) hD'; linarith

theorem absd_cast (a b : ℕ) : (absd a b : ℝ) = |(a:ℝ) - b| := by
  unfold absd
  change (((a - b) + (b - a) : ℕ) : ℝ) = _
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg]; have : (a:ℝ) ≤ b := by exact_mod_cast h
    linarith
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg]; have : (b:ℝ) ≤ a := by exact_mod_cast h
    linarith

noncomputable abbrev lB : ℝ := 2 ^ 44
/-- bias of the constants -/
noncomputable abbrev cB : ℝ := 156 * (2 ^ 80 + 2 ^ 76) / 2 ^ 23 + 2 ^ 44

theorem out_sound {Hx Hy hh X Y N zx zy z0 xy rs d ep em fp fm pp pm wp wm DN : ℕ} {k : Out}
    (h : out Hx Hy hh X Y N zx zy z0 xy rs d ep em fp fm pp pm wp wm k DN = true)
    (hN : 0 < N) (hxy : 0 < xy) (hDN : DN = xy * N * 2 ^ 56) {v0 vx vy : ℤ}
    (h0 : (dig z0 4352 : ℤ) = N * K0 + v0) (hx : (dig zx 4352 : ℤ) = K1 + vx) (hy : (dig zy 4352 : ℤ) = K1 + vy) :
    ∃ c x y w : ℕ, k c x y w = true ∧ (0 < x → 0 < y → 0 < w → ∀ {ξ η ζ hx hy hw : ℝ}, |ξ| ≤ hx → |η| ≤ hy → |ζ| ≤ hw →
      156 / (N * 2 ^ 23) * (v0 + rs + vx * ξ + vy * η + d * ((pp - pm) + 2 * (ep - em) * ξ + 2 * (fp - fm) * η + 2 * (wp - wm) * ζ) / (xy * 2 ^ 34))
        ≤ (c - cB) + (x - lB) * ξ + (y - lB) * η + (w - lB) * ζ + (hx + hy + hw)) := by
  refine ⟨(156 * (dig z0 4352 + rs)) / (N <<< 23) + (156 * (d * pp) + LB * (2 * DN) - 156 * (d * pm)) / (2 * DN) + 2,
    (156 * (dig zx 4352 * (xy <<< 33) + d * ep) + LB * DN - 156 * (K1 * (xy <<< 33) + d * em)) / DN,
    (156 * (dig zy 4352 * (xy <<< 33) + d * fp) + LB * DN - 156 * (K1 * (xy <<< 33) + d * fm)) / DN,
    (156 * (d * wp) + LB * DN - 156 * (d * wm)) / DN, h, ?_⟩
  intro px py pw ξ η ζ Hx' Hy' Hw' hξ hη hζ
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hxy' : (0:ℝ) < xy := by exact_mod_cast hxy
  have hD : 0 < DN := by rw [hDN]; positivity
  have h0' : (dig z0 4352 : ℝ) = N * K0 + v0 := by exact_mod_cast h0
  have hx' : (dig zx 4352 : ℝ) = K1 + vx := by exact_mod_cast hx
  have hy' : (dig zy 4352 : ℝ) = K1 + vy := by exact_mod_cast hy
  have eDN : (DN:ℝ) = xy * N * 2 ^ 56 := by rw [hDN]; push_cast; ring
  have eLB : (LB:ℝ) = 2 ^ 44 := by unfold LB; norm_num
  have eK0 : (K0:ℝ) = 2 ^ 80 + 2 ^ 76 := by unfold K0; norm_num
  have s1 : ∀ s : ℕ, s <<< 33 = s * 2 ^ 33 := fun s => Nat.shiftLeft_eq _ _
  have s2 : N <<< 23 = N * 2 ^ 23 := Nat.shiftLeft_eq _ _
  have ax := slope hD rfl px (s := 156 / (N * 2 ^ 23) * (vx + d * (2 * (ep - em)) / (xy * 2 ^ 34))) (B := lB) (by
    rw [s1]; push_cast; rw [hx', eDN, eLB]; field_simp; ring) hξ
  have ay := slope hD rfl py (s := 156 / (N * 2 ^ 23) * (vy + d * (2 * (fp - fm)) / (xy * 2 ^ 34))) (B := lB) (by
    rw [s1]; push_cast; rw [hy', eDN, eLB]; field_simp; ring) hη
  have aw := slope hD rfl pw (s := 156 / (N * 2 ^ 23) * (d * (2 * (wp - wm)) / (xy * 2 ^ 34))) (B := lB) (by
    push_cast; rw [eDN, eLB]; field_simp; ring) hζ
  have c2 := upper (n := 156 * (d * pp) + LB * (2 * DN)) (m := 156 * (d * pm)) (D := 2 * DN) (by omega)
    (s := 156 / (N * 2 ^ 23) * (d * (pp - pm) / (xy * 2 ^ 34))) (B := lB) (by
    push_cast; rw [eDN, eLB]; field_simp; ring)
  have c1 := fl_lt (156 * (dig z0 4352 + rs)) (N * 2 ^ 23) (by positivity)
  have c1' : 156 / (N * 2 ^ 23) * (v0 + rs) + 156 * (2 ^ 80 + 2 ^ 76) / 2 ^ 23 ≤ ((156 * (dig z0 4352 + rs) / (N * 2 ^ 23) : ℕ) : ℝ) + 1 := by
    have hp : (0:ℝ) < N * 2 ^ 23 := by positivity
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) c1.le |>.trans (le_of_eq ?_)) hp
    · push_cast; rw [h0', eK0]; field_simp; ring
    · push_cast; ring
  have hc : (((156 * (dig z0 4352 + rs)) / (N <<< 23) + (156 * (d * pp) + LB * (2 * DN) - 156 * (d * pm)) / (2 * DN) + 2 : ℕ) : ℝ)
      = ((156 * (dig z0 4352 + rs) / (N * 2 ^ 23) : ℕ) : ℝ) + (((156 * (d * pp) + LB * (2 * DN) - 156 * (d * pm)) / (2 * DN) : ℕ) : ℝ) + 2 := by
    rw [s2]; push_cast; rfl
  rw [hc]
  have e : 156 / ((N:ℝ) * 2 ^ 23) * (v0 + rs + vx * ξ + vy * η + d * ((pp - pm) + 2 * (ep - em) * ξ + 2 * (fp - fm) * η + 2 * (wp - wm) * ζ) / (xy * 2 ^ 34))
      = 156 / (N * 2 ^ 23) * (v0 + rs) + 156 / (N * 2 ^ 23) * (d * (pp - pm) / (xy * 2 ^ 34)) + 156 / (N * 2 ^ 23) * (vx + d * (2 * (ep - em)) / (xy * 2 ^ 34)) * ξ
        + 156 / (N * 2 ^ 23) * (vy + d * (2 * (fp - fm)) / (xy * 2 ^ 34)) * η + 156 / (N * 2 ^ 23) * (d * (2 * (wp - wm)) / (xy * 2 ^ 34)) * ζ := by ring
  rw [e]
  linarith
end SigmaFourteen.PartB
