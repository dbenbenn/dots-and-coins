import Solutions.Sigma14.PartB8
/-! Part B9: soundness of the Taylor branch `tay0`. -/
namespace SigmaFourteen.PartB

theorem nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; cases h
    change a = max a b; exact (max_eq_left (by omega)).symm
  · change b = max a b; exact (max_eq_right (Nat.le_of_ble_eq_true h)).symm
theorem nmin_eq (a b : ℕ) : nmin a b = min a b := by
  unfold nmin
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; cases h
    change b = min a b; exact (min_eq_right (by omega)).symm
  · change a = min a b; exact (min_eq_left (Nat.le_of_ble_eq_true h)).symm
theorem shr (a k : ℕ) : a >>> k = a / 2 ^ k := Nat.shiftRight_eq_div_pow a k
theorem shl (a k : ℕ) : a <<< k = a * 2 ^ k := Nat.shiftLeft_eq a k

/-- the digits of the four words at the functional `s` (a shift) -/
structure Digs (zx zy zd z0 N s : ℕ) (v0 vx vy vd : ℤ) : Prop where
  h0 : (dig z0 s : ℤ) = N * K0 + v0
  hx : (dig zx s : ℤ) = K1 + vx
  hy : (dig zy s : ℤ) = K1 + vy
  hd : (dig zd s : ℤ) = K1 + vd

theorem var_cast {zx zy zd z0 N s Hx Hy hh : ℕ} {v0 vx vy vd : ℤ} (h : Digs zx zy zd z0 N s v0 vx vy vd) :
    (var zx zy zd Hx Hy hh s : ℝ) = |(vx:ℝ)| * Hx + |(vy:ℝ)| * Hy + |(vd:ℝ)| * hh := by
  have hx : (dig zx s : ℝ) = K1 + vx := by exact_mod_cast h.hx
  have hy : (dig zy s : ℝ) = K1 + vy := by exact_mod_cast h.hy
  have hd : (dig zd s : ℝ) = K1 + vd := by exact_mod_cast h.hd
  unfold var
  change ((absd (dig zx s) K1 * Hx + absd (dig zy s) K1 * Hy + absd (dig zd s) K1 * hh : ℕ) : ℝ) = _
  push_cast; rw [absd_cast, absd_cast, absd_cast, hx, hy, hd]; simp only [add_sub_cancel_left]

/-- the value of a functional at the point `ξ, η` of the box -/
noncomputable def aff (v0 vx vy vd : ℤ) (ξ η : ℝ) : ℝ := v0 + vx * ξ + vy * η + vd * (ξ * η)

theorem aff_var {v0 vx vy vd : ℤ} {ξ η Hx Hy : ℝ} (hx : |ξ| ≤ Hx) (hy : |η| ≤ Hy) :
    |aff v0 vx vy vd ξ η - v0| ≤ |(vx:ℝ)| * Hx + |(vy:ℝ)| * Hy + |(vd:ℝ)| * (Hx * Hy) := by
  have e : aff v0 vx vy vd ξ η - v0 = vx * ξ + vy * η + vd * (ξ * η) := by unfold aff; ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_mul_le le_rfl hx) (abs_mul_le le_rfl hy)))
    (abs_mul_le le_rfl (abs_mul_le hx hy)))

section
variable {Hx Hy Hw X Y W N zx zy zd z0 r1 r2 r th cb Kc : ℕ} {k : Out} {v0 vx vy vd : ℕ → ℤ}

/-- the slope: `tay6` with the sign of `D = db - b8` decided -/
theorem tay6_sound {hh E cX cY Pp Pm Z xy pq db b8 : ℕ}
    (h : tay6 Hx Hy hh X Y N zx zy zd z0 xy pq r1 r2 r th Z E cX cY Pp Pm W k db b8 = true)
    (hN : 0 < N) (hxy : 0 < xy) (h0 : Digs zx zy zd z0 N 4352 (v0 0) (vx 0) (vy 0) (vd 0)) :
    ∃ c x y w : ℕ, k c x y w = true ∧ (0 < x → 0 < y → 0 < w → ∀ {ξ η ζ : ℝ}, |ξ| ≤ Hx → |η| ≤ Hy → |ζ| ≤ Hw →
      156 / (N * 2 ^ 23) * (v0 0 + vx 0 * ξ + vy 0 * η + (|(vd 0:ℝ)| * hh + Z * max (r1 * th) (r2 * (16 - th : ℕ)) / 2 ^ 33
          + |(db:ℝ) - b8| * ((2 * r * (Hx * Y + Hy * X + hh) + pq * 2 ^ 30) / (2 * xy)) / 2 ^ 33 + N * 2 ^ 31)
        + ((db:ℝ) - b8) * (((Pp:ℝ) - Pm) + 2 * ((E:ℝ) - cY) * ξ + 2 * ((E:ℝ) - cX) * η - 2 * (W * 2 ^ 30) * ζ) / (xy * 2 ^ 34))
        ≤ (c - cB) + (x - lB) * ξ + (y - lB) * η + (w - lB) * ζ + (Hx + Hy + Hw)) := by
  have hrs : ∀ d : ℕ, (|(vd 0:ℝ)| * hh + Z * max (r1 * th) (r2 * (16 - th : ℕ)) / 2 ^ 33
          + d * ((2 * r * (Hx * Y + Hy * X + hh) + pq * 2 ^ 30) / (2 * xy)) / 2 ^ 33 + N * 2 ^ 31) ≤
        ((absd (dig zd 4352) K1 * hh + ((Z * nmax (r1 * th) (r2 * (16 - th)) + d * ((2 * r * (Hx * Y + Hy * X + hh) + (pq <<< 30)) / (2 * xy) + 1)) >>> 33) + 1
          + (N <<< 31) : ℕ) : ℝ) := by
    intro d
    have hd : (dig zd 4352 : ℝ) = K1 + vd 0 := by exact_mod_cast h0.hd
    rw [nmax_eq, shr, shl, shl]
    have f1 := fl_lt (Z * max (r1 * th) (r2 * (16 - th)) + d * ((2 * r * (Hx * Y + Hy * X + hh) + pq * 2 ^ 30) / (2 * xy) + 1)) (2 ^ 33) (by norm_num)
    have f2 := fl_lt (2 * r * (Hx * Y + Hy * X + hh) + pq * 2 ^ 30) (2 * xy) (by omega)
    have hxy' : (0:ℝ) < xy := by exact_mod_cast hxy
    have f3 : (2 * r * (Hx * Y + Hy * X + hh) + pq * 2 ^ 30 : ℝ) / (2 * xy) ≤ (((2 * r * (Hx * Y + Hy * X + hh) + pq * 2 ^ 30) / (2 * xy) : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity)]; exact_mod_cast f2.le
    have f4 := mul_le_mul_of_nonneg_left f3 (Nat.cast_nonneg (α := ℝ) d)
    set Q := (2 * r * (Hx * Y + Hy * X + hh) + pq * 2 ^ 30) / (2 * xy)
    set mm := max (r1 * th) (r2 * (16 - th))
    have emm : (mm:ℝ) = max (r1 * th : ℝ) (r2 * (16 - th : ℕ)) := by simp only [mm]; push_cast; rfl
    push_cast [absd_cast] at f1 f2 f3 f4 ⊢
    rw [hd, add_sub_cancel_left]
    linarith
  have hxy' : (0:ℝ) < xy := by exact_mod_cast hxy
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hpos : (0:ℝ) ≤ 156 / (N * 2 ^ 23) := by positivity
  unfold tay6 at h
  cases hb : Nat.ble b8 db
  · rw [hb] at h
    have hle : db ≤ b8 := by
      by_contra h'; rw [Nat.ble_eq_true_of_le (by omega)] at hb; cases hb
    obtain ⟨c, x, y, w, hk, H⟩ := out_sound h hN hxy (by change (xy * N) <<< 56 = _; rw [shl]) h0.h0 h0.hx h0.hy
    refine ⟨c, x, y, w, hk, fun px py pw ξ η ζ hξ hη hζ => le_trans (mul_le_mul_of_nonneg_left ?_ hpos) (H px py pw hξ hη hζ)⟩
    have h2 := hrs (b8 - db)
    have e1 : ((b8 - db : ℕ):ℝ) = |(db:ℝ) - b8| := by
      rw [Nat.cast_sub hle, abs_sub_comm, abs_of_nonneg]; have : (db:ℝ) ≤ b8 := by exact_mod_cast hle
      linarith
    have e2 : ((Nat.sub b8 db : ℕ):ℝ) = b8 - db := Nat.cast_sub hle
    have e3 : ((Nat.shiftLeft W 30 : ℕ) : ℝ) = W * 2 ^ 30 := by
      change ((W <<< 30 : ℕ):ℝ) = _; rw [shl]; push_cast; ring
    rw [e1] at h2
    rw [e2, e3]
    refine le_trans (le_of_eq ?_) (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_right h2 _) _) _) _)
    push_cast; ring
  · rw [hb] at h
    have hle : b8 ≤ db := Nat.le_of_ble_eq_true hb
    obtain ⟨c, x, y, w, hk, H⟩ := out_sound h hN hxy (by change (xy * N) <<< 56 = _; rw [shl]) h0.h0 h0.hx h0.hy
    refine ⟨c, x, y, w, hk, fun px py pw ξ η ζ hξ hη hζ => le_trans (mul_le_mul_of_nonneg_left ?_ hpos) (H px py pw hξ hη hζ)⟩
    have h2 := hrs (db - b8)
    have e1 : ((db - b8 : ℕ):ℝ) = |(db:ℝ) - b8| := by
      rw [Nat.cast_sub hle, abs_of_nonneg]; have : (b8:ℝ) ≤ db := by exact_mod_cast hle
      linarith
    have e2 : ((Nat.sub db b8 : ℕ):ℝ) = db - b8 := Nat.cast_sub hle
    have e3 : ((Nat.shiftLeft W 30 : ℕ) : ℝ) = W * 2 ^ 30 := by
      change ((W <<< 30 : ℕ):ℝ) = _; rw [shl]; push_cast; ring
    rw [e1] at h2
    rw [e2, e3]
    refine le_trans (le_of_eq ?_) (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_right h2 _) _) _) _)
    push_cast; ring
end
end SigmaFourteen.PartB
