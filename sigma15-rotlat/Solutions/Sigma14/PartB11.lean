import Solutions.Sigma14.PartB10
/-! Part B11: soundness of the Taylor branch: the range of `δ` and the choice of the remainder constant. -/
namespace SigmaFourteen.PartB

def sgOf (sg : ℕ) : ℕ := Nat.land sg 0xffffffffffffffff
def lcOf (sg : ℕ) : ℕ := Nat.land (Nat.shiftRight sg 64) 0xffffffff

section
variable {Hx Hy Hw X Y W N zx zy zd z0 th cb KG KL sg : ℕ} {k : Out} {v0 vx vy vd : ℕ → ℤ}

theorem tay0_sound (h : tay0 Hx Hy X Y N KG KL th W Hw sg k cb zx zy zd z0 = true)
    (hN : 0 < N) (hcb : cb ≤ 2 ^ 31)
    (d0 : Digs zx zy zd z0 N 4352 (v0 0) (vx 0) (vy 0) (vd 0)) (d1 : Digs zx zy zd z0 N 8832 (v0 1) (vx 1) (vy 1) (vd 1))
    (d2 : Digs zx zy zd z0 N 13312 (v0 2) (vx 2) (vy 2) (vd 2)) (d3 : Digs zx zy zd z0 N 17792 (v0 3) (vx 3) (vy 3) (vd 3)) :
    ∃ c x y w : ℕ, k c x y w = true ∧ Hx < X ∧ Hy < Y ∧ (0 < x → 0 < y → 0 < w → ∀ {ξ η ζ δ p : ℝ}, |ξ| ≤ Hx → |η| ≤ Hy → |ζ| ≤ Hw →
      δ * (2 * (X + ξ) * (Y + η)) = (X + ξ) ^ 2 + (Y + η) ^ 2 - (W + ζ) ^ 2 - 2 * ((cb:ℝ) / 2 ^ 30 - 1) * (X + ξ) * (Y + η) →
      -((cb:ℝ) / 2 ^ 30) ≤ δ → δ ≤ 2 - (cb:ℝ) / 2 ^ 30 → p ≤ expn v0 vx vy vd ξ η δ KG N →
      (|δ| * 2 ^ 30 ≤ lcOf sg → p ≤ expn v0 vx vy vd ξ η δ ((KL * sgOf sg : ℕ) : ℝ) N) →
      156 / (N * 2 ^ 23) * p ≤ (c - cB) + (x - lB) * ξ + (y - lB) * η + (w - lB) * ζ + (Hx + Hy + Hw)) := by
  unfold tay0 tay1 tay2 at h
  cases hdn : Nat.beq (Nat.mul 2 (Nat.mul (Nat.sub X Hx) (Nat.sub Y Hy))) 0
  swap
  · rw [hdn] at h; cases h
  rw [hdn] at h
  have hdn' : 2 * ((X - Hx) * (Y - Hy)) ≠ 0 := fun h' => by
    change Nat.beq (2 * ((X - Hx) * (Y - Hy))) 0 = false at hdn
    rw [h'] at hdn; cases hdn
  have hX : Hx < X := by by_contra h'; rw [Nat.sub_eq_zero_of_le (by omega)] at hdn'; simp at hdn'
  have hY : Hy < Y := by by_contra h'; rw [Nat.sub_eq_zero_of_le (by omega : Y ≤ Hy)] at hdn'; simp at hdn'
  -- names of the numbers
  obtain ⟨E, hE⟩ : ∃ E, E = (X + Y) * 2 ^ 30 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 2 * (absd E (cb * Y) * Hx + absd E (cb * X) * Hy + (W * Hw) * 2 ^ 30) + ((Hx + Hy) * (Hx + Hy) + Hw * Hw) * 2 ^ 30 := ⟨_, rfl⟩
  obtain ⟨Pp, hPp⟩ : ∃ Pp, Pp = E * (X + Y) := ⟨_, rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ Pm, Pm = (W * W) * 2 ^ 30 + 2 * (cb * Y) * X := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = nmin ((S + Pm - Pp) / (2 * ((X - Hx) * (Y - Hy))) + 1) cb := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = nmin ((S + Pp - Pm) / (2 * ((X - Hx) * (Y - Hy))) + 1) (2147483648 - cb) := ⟨_, rfl⟩
  have h : tay2b Hx Hy (Hx * Hy) X Y N KG KL zx zy zd z0 (X * Y) ((Hx + Hy) * (Hx + Hy) + Hw * Hw) th E (cb * X) (cb * Y) Pp Pm W sg k r1 r2 = true := by
    rw [hr1, hr2, hS, hPp, hPm, hE]
    simp only [nadd, nmul, nsub, ndiv, nshl, shl] at h
    exact h
  unfold tay2b tay3 at h
  obtain ⟨r, hr⟩ : ∃ r, r = nmax r1 r2 := ⟨_, rfl⟩
  rw [← hr] at h
  have hr1r : r1 ≤ r := by rw [hr, nmax_eq]; exact le_max_left _ _
  have hr2r : r2 ≤ r := by rw [hr, nmax_eq]; exact le_max_right _ _
  rw [nmin_eq] at hr1 hr2
  -- the range
  have rng : ∀ {ξ η ζ δ : ℝ}, |ξ| ≤ Hx → |η| ≤ Hy → |ζ| ≤ Hw →
      δ * (2 * (X + ξ) * (Y + η)) = (X + ξ) ^ 2 + (Y + η) ^ 2 - (W + ζ) ^ 2 - 2 * ((cb:ℝ) / 2 ^ 30 - 1) * (X + ξ) * (Y + η) →
      -((cb:ℝ) / 2 ^ 30) ≤ δ → δ ≤ 2 - (cb:ℝ) / 2 ^ 30 → -((r1:ℝ) / 2 ^ 30) ≤ δ ∧ δ ≤ (r2:ℝ) / 2 ^ 30 := by
    intro ξ η ζ δ hξ hη hζ hδ hl hu
    have hX' : (Hx:ℝ) < X := by exact_mod_cast hX
    have hY' : (Hy:ℝ) < Y := by exact_mod_cast hY
    have hcb' : (cb:ℝ) ≤ 2 ^ 31 := by exact_mod_cast hcb
    have hcb0 : (0:ℝ) ≤ cb / 2 ^ 30 := by positivity
    have hcb2 : (cb:ℝ) / 2 ^ 30 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hc : |(cb:ℝ) / 2 ^ 30 - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hdnr : ((2 * ((X - Hx) * (Y - Hy)) : ℕ) : ℝ) = 2 * (X - Hx) * (Y - Hy) := by
      push_cast; rw [Nat.cast_sub hX.le, Nat.cast_sub hY.le]; ring
    have hdnp : 0 < 2 * ((X - Hx) * (Y - Hy)) := Nat.pos_of_ne_zero hdn'
    have eS : (S:ℝ) = 2 ^ 30 * (2 * |(X:ℝ) - ((cb:ℝ) / 2 ^ 30 - 1) * Y| * Hx + 2 * |(Y:ℝ) - ((cb:ℝ) / 2 ^ 30 - 1) * X| * Hy + 2 * W * Hw + ((Hx + Hy) ^ 2 + Hw ^ 2)) := by
      have a1 : |(E:ℝ) - (cb * Y : ℕ)| = 2 ^ 30 * |(X:ℝ) - ((cb:ℝ) / 2 ^ 30 - 1) * Y| := by
        rw [show (E:ℝ) - (cb * Y : ℕ) = 2 ^ 30 * ((X:ℝ) - ((cb:ℝ) / 2 ^ 30 - 1) * Y) by rw [hE]; push_cast; field_simp; ring, abs_mul]; norm_num
      have a2 : |(E:ℝ) - (cb * X : ℕ)| = 2 ^ 30 * |(Y:ℝ) - ((cb:ℝ) / 2 ^ 30 - 1) * X| := by
        rw [show (E:ℝ) - (cb * X : ℕ) = 2 ^ 30 * ((Y:ℝ) - ((cb:ℝ) / 2 ^ 30 - 1) * X) by rw [hE]; push_cast; field_simp; ring, abs_mul]; norm_num
      rw [hS]; push_cast [absd_cast]; push_cast at a1 a2; rw [a1, a2]; ring
    have eP : (Pp:ℝ) - Pm = 2 ^ 30 * ((X:ℝ) ^ 2 + Y ^ 2 - W ^ 2 - 2 * ((cb:ℝ) / 2 ^ 30 - 1) * X * Y) := by
      rw [hPp, hPm, hE]; push_cast; field_simp; ring
    have key : ∀ (s : ℝ) (A B r0 : ℕ), s = 1 ∨ s = -1 → r0 = (S + A - B) / (2 * ((X - Hx) * (Y - Hy))) + 1 → (A:ℝ) - B = s * (Pp - Pm) → s * δ ≤ r0 / 2 ^ 30 := by
      intro s A B r0 hs hr0 hAB
      refine delta_le hX' hY' hc hξ hη hζ (Nat.cast_nonneg _) hδ le_rfl hs (by positivity) ?_
      have f := fl_lt (S + A - B) (2 * ((X - Hx) * (Y - Hy))) hdnp
      have f2 : (S:ℝ) + A - B ≤ (S + A - B : ℕ) := by
        have : S + A ≤ S + A - B + B := by omega
        have : (S:ℝ) + A ≤ (S + A - B : ℕ) + B := by exact_mod_cast this
        linarith
      have e0 : (r0:ℝ) = ((S + A - B) / (2 * ((X - Hx) * (Y - Hy))) : ℕ) + 1 := by rw [hr0]; push_cast; rfl
      rw [← e0, hdnr] at f
      have f3 : 2 ^ 30 * (s * ((X:ℝ) ^ 2 + Y ^ 2 - W ^ 2 - 2 * ((cb:ℝ) / 2 ^ 30 - 1) * X * Y) + (2 * |(X:ℝ) - ((cb:ℝ) / 2 ^ 30 - 1) * Y| * Hx + 2 * |(Y:ℝ) - ((cb:ℝ) / 2 ^ 30 - 1) * X| * Hy + 2 * W * Hw + ((Hx + Hy) ^ 2 + Hw ^ 2)))
          ≤ r0 * (2 * (X - Hx) * (Y - Hy)) := by
        rw [mul_add, ← eS, mul_left_comm, ← eP]; linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have k1 := key (-1) Pm Pp _ (Or.inr rfl) rfl (by ring)
    have k2 := key 1 Pp Pm _ (Or.inl rfl) rfl (by ring)
    constructor
    · rw [hr1]
      rcases min_choice ((S + Pm - Pp) / (2 * ((X - Hx) * (Y - Hy))) + 1) cb with e | e <;> rw [e]
      · linarith
      · exact hl
    · rw [hr2]
      rcases min_choice ((S + Pp - Pm) / (2 * ((X - Hx) * (Y - Hy))) + 1) (2147483648 - cb) with e | e <;> rw [e]
      · linarith
      · rw [Nat.cast_sub (by omega)]; refine hu.trans (le_of_eq ?_); push_cast; field_simp; ring
  cases hlc : Nat.ble r (Nat.land (Nat.shiftRight sg 64) 0xffffffff)
  · rw [hlc] at h
    obtain ⟨c, x, y, w, hk, H⟩ := tay4_sound (Kc := KG) h hN hX hY hcb d0 d1 d2 d3 rfl hE rfl rfl hPp hPm rfl hr1r hr2r
    refine ⟨c, x, y, w, hk, hX, hY, fun px py pw ξ η ζ δ p hξ hη hζ hδ hl hu hp _ => ?_⟩
    obtain ⟨a, b⟩ := rng hξ hη hζ hδ hl hu
    exact H px py pw hξ hη hζ hδ a b hp
  · rw [hlc] at h
    obtain ⟨c, x, y, w, hk, H⟩ := tay4_sound (Kc := KL * sgOf sg) h hN hX hY hcb d0 d1 d2 d3 rfl hE rfl rfl hPp hPm (Nat.mul_assoc _ _ _) hr1r hr2r
    refine ⟨c, x, y, w, hk, hX, hY, fun px py pw ξ η ζ δ p hξ hη hζ hδ hl hu _ hp => ?_⟩
    obtain ⟨a, b⟩ := rng hξ hη hζ hδ hl hu
    refine H px py pw hξ hη hζ hδ a b (hp ?_)
    have h1 : r ≤ lcOf sg := Nat.le_of_ble_eq_true hlc
    have h2 : (r:ℝ) ≤ lcOf sg := by exact_mod_cast h1
    have a1 : (r1:ℝ) / 2 ^ 30 ≤ r / 2 ^ 30 := by gcongr
    have a2 : (r2:ℝ) / 2 ^ 30 ≤ r / 2 ^ 30 := by gcongr
    have h3 : |δ| ≤ (r:ℝ) / 2 ^ 30 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
end
end SigmaFourteen.PartB
