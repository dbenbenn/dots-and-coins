import Solutions.Sigma14.PartB1
import Solutions.Sigma14.PartB15
/-! Part B16: soundness of a leaf, continued. -/
namespace SigmaFourteen.PartB
open Finset

/-- the function bounded in a box, in the offsets `τ` of the three sides from the nodes `m` -/
noncomputable def Tot (KC : ℕ) (f0 f1 f2 : ℝ → ℝ → ℝ → ℝ) (s0 b0 s1 b1 s2 b2 : ℝ → ℝ) (m0 m1 m2 : ℕ) (τ0 τ1 τ2 : ℝ) : ℝ :=
  KC + s0 τ0 + s1 τ1 + s2 τ2 + f0 (2 * τ1) (2 * τ2) (cosl (m1 + τ1) (m2 + τ2) (m0 + τ0)) + f1 (2 * τ0) (2 * τ2) (cosl (m0 + τ0) (m2 + τ2) (m1 + τ1))
    + f2 (2 * τ0) (2 * τ1) (cosl (m0 + τ0) (m1 + τ1) (m2 + τ2)) + (min (b1 τ1) (b2 τ2) + min (b0 τ0) (b2 τ2) + min (b0 τ0) (b1 τ1))

theorem cosl_mul {x y w : ℝ} (hx : 0 < x) (hy : 0 < y) : cosl x y w * (2 * (2 * x) * (2 * y)) = (2 * x) ^ 2 + (2 * y) ^ 2 - (2 * w) ^ 2 := by
  unfold cosl; field_simp

/-- the use of one angle -/
theorem ang {F : PairF} {nx dx ny dy : ℕ} {f : ℝ → ℝ → ℝ → ℝ} (G : PGood F nx dx ny dy f) {h nw ax bx ay by_ aw bw : ℕ} {k : Out}
    (hF : F h (ax + bx) (ay + by_) (bx - ax) (by_ - ay) (2 * nx + (ax + bx)) (2 * ny + (ay + by_)) (2 * nw + (aw + bw)) (bw - aw) k = true)
    (hx : 2 * bx ≤ dx) (hy : 2 * by_ ≤ dy) {x y w : ℝ} (x0 : ax ≤ x) (x1 : x < bx) (y0 : ay ≤ y) (y1 : y < by_) (w0 : aw ≤ w) (w1 : w < bw)
    (px : 0 < nx + x) (py : 0 < ny + y) (pw : 0 < nw + w) (t1 : nw + w ≤ (nx + x) + (ny + y)) (t2 : nx + x ≤ (ny + y) + (nw + w)) (t3 : ny + y ≤ (nx + x) + (nw + w)) :
    ∃ c s t u : ℕ, k c s t u = true ∧ (0 < s → 0 < t → 0 < u →
      f (2 * x) (2 * y) (cosl (nx + x) (ny + y) (nw + w)) ≤ (c - cB) + (s - lB) * (2 * x - (ax + bx)) + (t - lB) * (2 * y - (ay + by_)) + (u - lB) * (2 * w - (aw + bw))
        + (((bx:ℝ) - ax) + (by_ - ay) + (bw - aw))) := by
  have ex : ax ≤ bx := by have : (ax:ℝ) ≤ bx := by linarith
                          exact_mod_cast this
  have ey : ay ≤ by_ := by have : (ay:ℝ) ≤ by_ := by linarith
                           exact_mod_cast this
  have ew : aw ≤ bw := by have : (aw:ℝ) ≤ bw := by linarith
                          exact_mod_cast this
  obtain ⟨c, s, t, u, hk, H⟩ := G _ _ _ _ _ _ _ _ hF (by omega) (by omega)
  refine ⟨c, s, t, u, hk, fun ps pt pu => ?_⟩
  have hdx : (2 * bx : ℝ) ≤ dx := by exact_mod_cast hx
  have hdy : (2 * by_ : ℝ) ≤ dy := by exact_mod_cast hy
  have hax : (0:ℝ) ≤ ax := Nat.cast_nonneg _
  have hay : (0:ℝ) ≤ ay := Nat.cast_nonneg _
  have hc := cosl_mul (w := nw + w) px py
  have := H ps pt pu (ξ := 2 * x - (ax + bx)) (η := 2 * y - (ay + by_)) (ζ := 2 * w - (aw + bw)) (u := cosl (nx + x) (ny + y) (nw + w))
    (by rw [Nat.cast_sub ex, abs_le]; constructor <;> linarith) (by rw [Nat.cast_sub ey, abs_le]; constructor <;> linarith)
    (by rw [Nat.cast_sub ew, abs_le]; constructor <;> linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast
        rw [show (2 * nx + (ax + bx) + (2 * x - (ax + bx)) : ℝ) = 2 * (nx + x) by ring, show (2 * ny + (ay + by_) + (2 * y - (ay + by_)) : ℝ) = 2 * (ny + y) by ring,
          show (2 * nw + (aw + bw) + (2 * w - (aw + bw)) : ℝ) = 2 * (nw + w) by ring]
        exact hc)
    (cos_range (x := 2 * (nx + x)) (y := 2 * (ny + y)) (w := 2 * (nw + w)) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hc)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  rw [show (((ax + bx : ℕ):ℝ) + (2 * x - (ax + bx)) : ℝ) = 2 * x by push_cast; ring, show (((ay + by_ : ℕ):ℝ) + (2 * y - (ay + by_)) : ℝ) = 2 * y by push_cast; ring,
    Nat.cast_sub ex, Nat.cast_sub ey, Nat.cast_sub ew] at this
  exact this

theorem land70 (x : ℕ) : Nat.land x 1180591620717411303423 < 2 ^ 70 := by
  rw [show (1180591620717411303423 : ℕ) = 2 ^ 70 - 1 by norm_num, land_mask]; exact Nat.mod_lt _ (by norm_num)
theorem land3 (x : ℕ) : Nat.land x 3 = x % 4 := by 
  rw [show (3 : ℕ) = 2 ^ 2 - 1 by norm_num, land_mask]; norm_num

variable {F0 F1 F2 : PairF} {KC S0 B0 P0 S1 B1 P1 S2 B2 P2 m0 m1 m2 D0 D1 D2 N0 N1 N2 : ℕ} {f0 f1 f2 : ℝ → ℝ → ℝ → ℝ} {s0 b0 s1 b1 s2 b2 : ℝ → ℝ}

theorem leaf_sound {h z0 n0 z1 n1 z2 n2 : ℕ}
    (G0 : PGood F0 m1 (2 * D1) m2 (2 * D2) f0) (G1 : PGood F1 m0 (2 * D0) m2 (2 * D2) f1) (G2 : PGood F2 m0 (2 * D0) m1 (2 * D1) f2)
    (H0 : Side S0 B0 P0 N0 D0 s0 b0) (H1 : Side S1 B1 P1 N1 D1 s1 b1) (H2 : Side S2 B2 P2 N2 D2 s2 b2)
    (e0 : z0 + n0 ≤ N0) (e1 : z1 + n1 ≤ N1) (e2 : z2 + n2 ≤ N2)
    (hh : leaf1 F0 F1 F2 KC S0 B0 S1 B1 S2 B2 m0 m1 m2 h z0 n0 z1 n1 z2 n2 (sub P0 z0 n0) (sub P1 z1 n1) (sub P2 z2 n2) = true)
    {τ0 τ1 τ2 : ℝ} (i0 : InPc P0 z0 n0 τ0) (i1 : InPc P1 z1 n1 τ1) (i2 : InPc P2 z2 n2 τ2)
    (p2 : 0 < m2 + τ2) (o1 : m2 + τ2 ≤ m1 + τ1) (o2 : m1 + τ1 ≤ m0 + τ0) (tr : m0 + τ0 ≤ (m1 + τ1) + (m2 + τ2)) :
    Tot KC f0 f1 f2 s0 b0 s1 b1 s2 b2 m0 m1 m2 τ0 τ1 τ2 < 0 := by
  obtain ⟨-, a0, c0, d0⟩ := pc_range H0 e0 i0
  obtain ⟨-, a1, c1, d1⟩ := pc_range H1 e1 i1
  obtain ⟨-, a2, c2, d2⟩ := pc_range H2 e2 i2
  obtain ⟨hcnt, hh⟩ := and'_iff.1 hh
  unfold leaf2 leaf3 at hh
  generalize qlo (sub P0 z0 n0) = q0 at *
  generalize qlo (sub P1 z1 n1) = q1 at *
  generalize qlo (sub P2 z2 n2) = q2 at *
  generalize qhi (sub P0 z0 n0) n0 = r0 at *
  generalize qhi (sub P1 z1 n1) n1 = r1 at *
  generalize qhi (sub P2 z2 n2) n2 = r2 at *
  obtain ⟨C0, x0, y0, w0, hh, T0⟩ := ang (nw := m0) (aw := q0) (bw := r0) (w := τ0) G0 hh (by omega) (by omega) a1 c1 a2 c2 a0 c0 (by linarith) p2 (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨C1, x1, y1, w1, hh, T1⟩ := ang (nw := m1) (aw := q1) (bw := r1) (w := τ1) G1 hh (by omega) (by omega) a0 c0 a2 c2 a1 c1 (by linarith) p2 (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨C2, x2, y2, w2, hh, T2⟩ := ang (nw := m2) (aw := q2) (bw := r2) (w := τ2) G2 hh (by omega) (by omega) a0 c0 a1 c1 a2 c2 (by linarith) (by linarith) p2 (by linarith) (by linarith) (by linarith)
  -- the final test
  have hlm : Nat.land (Nat.shiftRight h 57) 70368744177663 < 2 ^ 46 := by
    rw [show (70368744177663 : ℕ) = 2 ^ 46 - 1 by norm_num, land_mask]; exact Nat.mod_lt _ (by norm_num)
  have ecnt : Nat.land (Nat.shiftRight h 51) 63 = (h >>> 51) % 64 := by rw [show (63 : ℕ) = 2 ^ 6 - 1 by norm_num, land_mask]; rfl
  have k0 : Nat.land (Nat.shiftRight h 51) 3 = (h >>> 51) % 64 % 4 := by rw [land3]; change h >>> 51 % 4 = _; omega
  have k1 : Nat.land (Nat.shiftRight h 53) 3 = (h >>> 51) % 64 / 4 % 4 := by rw [land3]; change h >>> 53 % 4 = _; rw [shr, shr]; omega
  have k2 : Nat.land (Nat.shiftRight h 55) 3 = (h >>> 51) % 64 / 16 := by rw [land3]; change h >>> 55 % 4 = _; rw [shr, shr]; omega
  rw [k0, k1, k2] at hh
  rw [ecnt] at hcnt
  have hc64 : (h >>> 51) % 64 < 64 := Nat.mod_lt _ (by norm_num)
  generalize (h >>> 51) % 64 = cc at *
  unfold fin at hh
  generalize Nat.land (Nat.shiftRight h 57) 70368744177663 = lm at *
  have r0l := land70 (Nat.shiftRight h 103)
  have r1l := land70 (Nat.shiftRight (Nat.shiftRight h 103) 70)
  have r2l := land70 (Nat.shiftRight (Nat.shiftRight h 103) 140)
  generalize Nat.land (Nat.shiftRight h 103) 1180591620717411303423 = R0 at *
  generalize Nat.land (Nat.shiftRight (Nat.shiftRight h 103) 70) 1180591620717411303423 = R1 at *
  generalize Nat.land (Nat.shiftRight (Nat.shiftRight h 103) 140) 1180591620717411303423 = R2 at *
  obtain ⟨nz, hh⟩ := and'_iff.1 hh
  obtain ⟨hl, hh⟩ := and'_iff.1 hh
  obtain ⟨hs, hh⟩ := and'_iff.1 hh
  obtain ⟨v0, hh⟩ := and'_iff.1 hh
  obtain ⟨v1, v2⟩ := and'_iff.1 hh
  have nz := Nat.le_of_ble_eq_true nz
  change 0 < x0 * y0 * w0 * (x1 * y1 * w1) * (x2 * y2 * w2) at nz
  have q2' := Nat.pos_of_mul_pos_left nz
  have q01 := Nat.pos_of_mul_pos_right nz
  have q1' := Nat.pos_of_mul_pos_left q01
  have q0' := Nat.pos_of_mul_pos_right q01
  have T0 := T0 (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right q0')) (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right q0')) (Nat.pos_of_mul_pos_left q0')
  have T1 := T1 (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right q1')) (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right q1')) (Nat.pos_of_mul_pos_left q1')
  have T2 := T2 (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right q2')) (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right q2')) (Nat.pos_of_mul_pos_left q2')
  clear nz q2' q01 q1' q0'
  obtain ⟨l0, el0⟩ : ∃ l0, l0 = w0 + x1 + x2 + 70368744177664 - lm := ⟨_, rfl⟩
  obtain ⟨l1, el1⟩ : ∃ l1, l1 = x0 + w1 + y2 + 70368744177664 + lm := ⟨_, rfl⟩
  obtain ⟨l2, el2⟩ : ∃ l2, l2 = y0 + y1 + w2 + 70368744177664 + lm := ⟨_, rfl⟩
  have hl : Nat.lor l0 (Nat.lor l1 l2) < 2 ^ 48 := by
    rw [el0, el1, el2]; exact Nat.le_of_ble_eq_true hl
  have hl0 : l0 < 2 ^ 48 := lt_of_le_of_lt Nat.left_le_or hl
  have hl12 : Nat.lor l1 l2 < 2 ^ 48 := lt_of_le_of_lt Nat.right_le_or hl
  have hl1 : l1 < 2 ^ 48 := lt_of_le_of_lt Nat.left_le_or hl12
  have hl2 : l2 < 2 ^ 48 := lt_of_le_of_lt Nat.right_le_or hl12
  have hs : C0 + C1 + C2 + lm * ((2 * m1 + (q1 + r1)) + (2 * m2 + (q2 + r2))) + 3 * ((r0 - q0) + (r1 - q1) + (r2 - q2)) + KC + R0 + R1 + R2 + BL * ((q0 + r0) + (q1 + r1) + (q2 + r2))
      < l0 * (q0 + r0) + l1 * (q1 + r1) + l2 * (q2 + r2) + lm * (2 * m0 + (q0 + r0)) + 71661435600393732096 := by
    rw [el0, el1, el2]; exact Nat.le_of_ble_eq_true hs
  have v0 : lane (sub S0 z0 n0 + cc % 4 * sub B0 z0 n0) (sub P0 z0 n0) R0 l0 (ones n0) = true := by rw [el0]; exact v0
  have v1 : lane (sub S1 z1 n1 + cc / 4 % 4 * sub B1 z1 n1) (sub P1 z1 n1) R1 l1 (ones n1) = true := by rw [el1]; exact v1
  have v2 : lane (sub S2 z2 n2 + cc / 16 * sub B2 z2 n2) (sub P2 z2 n2) R2 l2 (ones n2) = true := by rw [el2]; exact v2
  have b0' := side_bound H0 e0 (by omega) hl0 r0l v0 i0
  have b1' := side_bound H1 e1 (by omega) hl1 r1l v1 i1
  have b2' := side_bound H2 e2 (by omega) hl2 r2l v2 i2
  have cn := cnt_le hcnt hc64 (b0 := b0 τ0) (b1 := b1 τ1) (b2 := b2 τ2)
  have g0 : q0 ≤ r0 := by have : (q0:ℝ) ≤ r0 := by linarith
                          exact_mod_cast this
  have g1 : q1 ≤ r1 := by have : (q1:ℝ) ≤ r1 := by linarith
                          exact_mod_cast this
  have g2 : q2 ≤ r2 := by have : (q2:ℝ) ≤ r2 := by linarith
                          exact_mod_cast this
  have hs' : (C0 + C1 + C2 + lm * ((2 * m1 + (q1 + r1)) + (2 * m2 + (q2 + r2))) + 3 * (((r0:ℝ) - q0) + (r1 - q1) + (r2 - q2)) + KC + R0 + R1 + R2 + BL * ((q0 + r0) + (q1 + r1) + (q2 + r2)) : ℝ)
      < l0 * (q0 + r0) + l1 * (q1 + r1) + l2 * (q2 + r2) + lm * (2 * m0 + (q0 + r0)) + 71661435600393732096 := by
    rw [← Nat.cast_sub g0, ← Nat.cast_sub g1, ← Nat.cast_sub g2]; exact_mod_cast hs
  have eBL : (BL:ℝ) = 3 * lB + 2 ^ 46 := by unfold BL; norm_num
  have el0' : (l0:ℝ) = w0 + x1 + x2 + 2 ^ 46 - lm := by rw [el0, Nat.cast_sub (by omega)]; push_cast; norm_num
  have el1' : (l1:ℝ) = x0 + w1 + y2 + 2 ^ 46 + lm := by rw [el1]; push_cast; norm_num
  have el2' : (l2:ℝ) = y0 + y1 + w2 + 2 ^ 46 + lm := by rw [el2]; push_cast; norm_num
  have tr' := mul_le_mul_of_nonneg_left tr (Nat.cast_nonneg (α := ℝ) lm)
  have eC : (71661435600393732096 : ℝ) = 3 * cB + 3 * 2 ^ 45 := by norm_num
  rw [eBL, eC] at hs'
  rw [eBL] at b0' b1' b2'
  rw [el0'] at hs' b0'
  rw [el1'] at hs' b1'
  rw [el2'] at hs' b2'
  unfold Tot
  generalize cB = cB' at *
  generalize lB = lB' at *
  linarith
end SigmaFourteen.PartB
