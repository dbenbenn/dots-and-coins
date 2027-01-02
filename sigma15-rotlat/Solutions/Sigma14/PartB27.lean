import Solutions.Sigma14.PartB26
/-! Part B27: the facts of a pair of nodes. -/
namespace SigmaFourteen.PartB
open Finset

variable {TG : TabF} {PD ga : ℕ}

theorem shr30 (k : ℕ) (hk : k ≤ 30) : ((1073741824 >>> k : ℕ) : ℝ) = 2 ^ 30 / 2 ^ k := by
  rw [shr, Nat.cast_div]
  · norm_num
  · rw [show 1073741824 = 2 ^ 30 by norm_num]; exact Nat.pow_dvd_pow 2 hk
  · positivity

structure SegF (TG : TabF) (ga : ℕ) : Prop where
  a : ∀ q < 9, lan ga q = lan ga (q + 1 + 32) ∧ cg TG (lan ga (q + 1 + 32)) ≤ 1 - 1 / 2 ^ (q + 1)
  b : ∀ q < 9, lan ga (q + 10 + 32) = lan ga (q + 11) ∧ -1 + 1 / 2 ^ (q + 1) ≤ cg TG (lan ga (q + 11))
  a9 : cg TG (lan ga 9) = 1
  b19 : cg TG (lan ga (19 + 32)) = -1
  a0 : cg TG (lan ga (0 + 32)) = 0
  b10 : cg TG (lan ga 10) = 0
  le : ∀ q < 20, lan ga q ≤ lan ga (q + 32) ∧ lan ga (q + 32) ≤ 512

theorem segF (h : segok TG ga = true) : SegF TG ga := by
  obtain ⟨h1, h⟩ := and'_iff.1 h
  obtain ⟨h2, h⟩ := and'_iff.1 h
  obtain ⟨h3, h⟩ := and'_iff.1 h
  obtain ⟨h4, h⟩ := and'_iff.1 h
  obtain ⟨h5, h6⟩ := and'_iff.1 h
  obtain ⟨a1, a2⟩ := and'_iff.1 h3
  obtain ⟨b1, b2⟩ := and'_iff.1 h4
  obtain ⟨c1, c2⟩ := and'_iff.1 h5
  have a1 : lan ga 9 = 0 := Nat.eq_of_beq_eq_true a1
  have a2 : cbF TG 0 = 2147483648 := Nat.eq_of_beq_eq_true a2
  have b1 : lan ga 51 = 512 := Nat.eq_of_beq_eq_true b1
  have b2 : cbF TG 512 = 0 := Nat.eq_of_beq_eq_true b2
  have c1 : lan ga 32 = lan ga 10 := Nat.eq_of_beq_eq_true c1
  have c2 : cbF TG (lan ga 10) = 1073741824 := Nat.eq_of_beq_eq_true c2
  refine ⟨fun q hq => ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, fun q hq => ?_⟩
  · obtain ⟨d1, d2⟩ := and'_iff.1 (allB_iff h1 q hq)
    have d2 : cbF TG (lan ga (q + 33)) + 1073741824 >>> (q + 1) ≤ 2147483648 := Nat.le_of_ble_eq_true d2
    refine ⟨Nat.eq_of_beq_eq_true d1, ?_⟩
    have d2 : (cbF TG (lan ga (q + 33)) : ℝ) + (1073741824 >>> (q + 1) : ℕ) ≤ 2147483648 := by exact_mod_cast d2
    rw [shr30 _ (by omega)] at d2
    unfold cg; change (cbF TG (lan ga (q + 33)) : ℝ) / 2 ^ 30 - 1 ≤ _
    have e : (2:ℝ) ^ 30 / 2 ^ (q + 1) = 2 ^ 30 * (1 / 2 ^ (q + 1)) := by ring
    rw [e] at d2; generalize (1:ℝ) / 2 ^ (q + 1) = z at *; linarith
  · obtain ⟨d1, d2⟩ := and'_iff.1 (allB_iff h2 q hq)
    have d2 : 1073741824 >>> (q + 1) ≤ cbF TG (lan ga (q + 11)) := Nat.le_of_ble_eq_true d2
    refine ⟨Nat.eq_of_beq_eq_true d1, ?_⟩
    have d2 : ((1073741824 >>> (q + 1) : ℕ) : ℝ) ≤ cbF TG (lan ga (q + 11)) := by exact_mod_cast d2
    rw [shr30 _ (by omega)] at d2
    unfold cg
    have e : (2:ℝ) ^ 30 / 2 ^ (q + 1) = 2 ^ 30 * (1 / 2 ^ (q + 1)) := by ring
    rw [e] at d2; generalize (1:ℝ) / 2 ^ (q + 1) = z at *; linarith
  · unfold cg; rw [a1, a2]; norm_num
  · unfold cg; rw [show 19 + 32 = 51 by norm_num, b1, b2]; norm_num
  · unfold cg; rw [show 0 + 32 = 32 by norm_num, c1, c2]; norm_num
  · unfold cg; rw [c2]; norm_num
  · obtain ⟨d1, d2⟩ := and'_iff.1 (allB_iff h6 q hq)
    exact ⟨Nat.le_of_ble_eq_true d1, Nat.le_of_ble_eq_true d2⟩

/-- bounds on the segments give the bounds of the caps -/
theorem capB_of (S : SegF TG ga) {M : ℕ → ℤ} {r : ℕ → ℤ} (hs : ∀ q < 20, ∀ u : ℝ, cg TG (lan ga (q + 32)) ≤ u → u ≤ cg TG (lan ga q) → ply M u ≤ r (q + 1))
    (m1 : ∀ q < 9, r (q + 2) ≤ r (q + 1)) (m2 : ∀ q < 9, r (q + 12) ≤ r (q + 11)) (m3 : r 1 ≤ r 0) (m4 : r 11 ≤ r 0) : CapB M r := by
  have cast : ∀ a b, r a ≤ r b → (r a : ℝ) ≤ r b := fun a b h => by exact_mod_cast h
  have P : ∀ n ≤ 9, ∀ u : ℝ, cg TG (lan ga (9 - n + 32)) ≤ u → u ≤ 1 → ply M u ≤ r (9 - n + 1) := by
    intro n
    induction n with
    | zero => intro _ u u0 u1; exact hs 9 (by norm_num) u u0 (by rw [S.a9]; exact u1)
    | succ n ih =>
      intro hn u u0 u1
      rcases le_total u (cg TG (lan ga (9 - (n + 1)))) with g | g
      · exact hs _ (by omega) u u0 g
      · rw [(S.a (9 - (n + 1)) (by omega)).1, show 9 - (n + 1) + 1 + 32 = 9 - n + 32 by omega] at g
        refine (ih (by omega) u g u1).trans (cast _ _ ?_)
        have := m1 (9 - (n + 1)) (by omega)
        rwa [show 9 - (n + 1) + 2 = 9 - n + 1 by omega] at this
  have Q : ∀ n ≤ 9, ∀ u : ℝ, -1 ≤ u → u ≤ cg TG (lan ga (19 - n)) → ply M u ≤ r (19 - n + 1) := by
    intro n
    induction n with
    | zero => intro _ u u0 u1; exact hs 19 (by norm_num) u (by rw [S.b19]; exact u0) u1
    | succ n ih =>
      intro hn u u0 u1
      rcases le_total (cg TG (lan ga (19 - (n + 1) + 32))) u with g | g
      · exact hs _ (by omega) u g u1
      · have e := (S.b (8 - n) (by omega)).1
        rw [show 8 - n + 10 + 32 = 19 - (n + 1) + 32 by omega, show 8 - n + 11 = 19 - n by omega] at e
        rw [e] at g
        refine (ih (by omega) u u0 g).trans (cast _ _ ?_)
        have := m2 (8 - n) (by omega)
        rwa [show 8 - n + 12 = 19 - n + 1 by omega, show 8 - n + 11 = 19 - (n + 1) + 1 by omega] at this
  intro q hq u hu hin
  obtain ⟨u0, u1⟩ := abs_le.1 hu
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · rcases le_total 0 u with g | g
    · exact (P 9 le_rfl u (by rw [show 9 - 9 + 32 = 0 + 32 by norm_num, S.a0]; exact g) u1).trans (cast _ _ m3)
    · exact (Q 9 le_rfl u u0 (by rw [show 19 - 9 = 10 by norm_num, S.b10]; exact g)).trans (cast _ _ m4)
  rcases Nat.lt_or_ge q 11 with g | g
  · have h := hin.1 hq0 (by omega)
    have := P (10 - q) (by omega) u (by
      rw [show 9 - (10 - q) + 32 = q - 1 + 32 by omega]
      rcases Nat.eq_or_lt_of_le hq0 with rfl | hq1
      · rw [show Nat.succ 0 - 1 + 32 = 0 + 32 by norm_num, S.a0]; norm_num at h; exact h
      · have := (S.a (q - 2) (by omega)).2
        rw [show q - 2 + 1 = q - 1 by omega] at this; exact this.trans h) u1
    rwa [show 9 - (10 - q) + 1 = q by omega] at this
  · have h := hin.2 g
    have := Q (20 - q) (by omega) u u0 (by
      rw [show 19 - (20 - q) = q - 1 by omega]
      rcases Nat.eq_or_lt_of_le g with rfl | hq1
      · rw [show 11 - 1 = 10 by norm_num, S.b10]; norm_num at h; exact h
      · have := (S.b (q - 12) (by omega)).2
        rw [show q - 12 + 1 = q - 11 by omega, show q - 12 + 11 = q - 1 by omega] at this; exact h.trans this)
    rwa [show 19 - (20 - q) + 1 = q by omega] at this

/-- what the tables say about one pair of nodes -/
structure PairF' (W R G : ℕ) (M : ℕ → ℤ) : Prop where
  w : WOK W M
  ll : ∀ m < 33, (lan W m : ℤ) = M m + 2 ^ 24
  R : ∃ r, ROK R r ∧ CapB M r
  h1 : ∑ m ∈ range 33, |M m| ≤ 2 ^ 26
  hG : ∑ m ∈ range 33, |M m| * G4 m ≤ lan G 0
  hL : ∑ m ∈ range 33, |M m| * (m:ℤ) ^ 4 ≤ lan G 1

theorem dg80_eq' (z i : ℕ) : dg80 z (80 * i) = z / YY ^ i % YY := dg80_eq z i

/-- the weights `WG`, `WL` -/
def wtok (PG PL : ℕ) : Prop := ∀ m < 33, 105 * lan PG m = m * m * ((m * m - 1) * ((m * m - 4) * (m * m - 9))) ∧ lan PL m = m * m * (m * m)

theorem pairok_sound {W R G PG PL sk KR i j : ℕ} {AF BR QF LN : TabF} {sg : List (List ℕ)} (gr : Grid TG PD ga) (hsg : lchks TG ga sg 0 = true) (hw : wtok PG PL)
    (h : pairok W (AF i) (BR j) (QF i) (QF j) R G PD PG PL sg = true) (hW : W < XX ^ 35) (hR : R < YY ^ 21)
    (hi : NodeOK (AF i) (BR i) (QF i) KR sk (LN i)) (hj : NodeOK (AF j) (BR j) (QF j) KR sk (LN j)) : PairF' W R G (Gram 144 (Lz AF) i j) := by
  obtain ⟨a1, h⟩ := and'_iff.1 h
  obtain ⟨a2, h⟩ := and'_iff.1 h
  obtain ⟨a3, h⟩ := and'_iff.1 h
  obtain ⟨a4, h⟩ := and'_iff.1 h
  obtain ⟨a5, h⟩ := and'_iff.1 h
  obtain ⟨a6, a7⟩ := and'_iff.1 h
  obtain ⟨w, l⟩ := wok_sound a1 hW hi hj
  have a2 : wsum W on33 ≤ 67108864 := Nat.le_of_ble_eq_true a2
  have a3 : wsum W PG ≤ lan G 0 := Nat.le_of_ble_eq_true a3
  have a4 : wsum W PL ≤ lan G 1 := Nat.le_of_ble_eq_true a4
  have a6 : wsum W PD ≤ 2 ^ 70 := (Nat.le_of_ble_eq_true a6).trans (by norm_num)
  obtain ⟨b1, b⟩ := and'_iff.1 a5
  obtain ⟨b2, b⟩ := and'_iff.1 b
  obtain ⟨b3, b⟩ := and'_iff.1 b
  obtain ⟨b4, b5⟩ := and'_iff.1 b
  refine ⟨w, l, ⟨fun q => (dg80 R (80 * q) : ℤ) - 2 ^ 30, ⟨fun q => dg80 R (80 * q), fun q hq => ⟨by ring, ?_⟩, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · exact (Nat.le_of_ble_eq_true (allB_iff b1 q hq)).trans (by norm_num)
  · unfold pkg
    conv_lhs => rw [sum_digits (X := YY) (by norm_num) R 21 hR]
    exact sum_congr rfl fun q _ => congrArg (· * _) (dg80_eq' R q).symm
  · refine capB_of (segF gr.seg) (fun q hq u u0 u1 => ?_) (fun q hq => ?_) (fun q hq => ?_) ?_ ?_
    · have S := (segF gr.seg).le q hq
      have := seg_le gr hsg w l a6 a7 hq S.1 S.2 u0 u1
      refine this.trans (le_of_eq ?_); push_cast; ring
    · have : dg80 R (80 * (q + 2)) ≤ dg80 R (80 * (q + 1)) := Nat.le_of_ble_eq_true (allB_iff b2 q hq)
      omega
    · have : dg80 R (80 * (q + 12)) ≤ dg80 R (80 * (q + 11)) := Nat.le_of_ble_eq_true (allB_iff b3 q hq)
      omega
    · have : dg80 R 80 ≤ dg80 R 0 := Nat.le_of_ble_eq_true b4
      change (dg80 R 80 : ℤ) - 2 ^ 30 ≤ (dg80 R 0 : ℤ) - 2 ^ 30
      omega
    · have : dg80 R 880 ≤ dg80 R 0 := Nat.le_of_ble_eq_true b5
      change (dg80 R 880 : ℤ) - 2 ^ 30 ≤ (dg80 R 0 : ℤ) - 2 ^ 30
      omega
  · have e := wsum_eq (w := on33) l
    have o : ∀ m < 33, lan on33 m = 1 := by decide +kernel
    rw [sum_congr rfl fun m hm => by rw [o m (mem_range.1 hm), Nat.cast_one, mul_one]] at e
    rw [← e]; exact_mod_cast a2.trans (by norm_num)
  · have e := wsum_eq (w := PG) l
    refine le_trans (le_of_eq ?_) ((le_of_eq e.symm).trans (by exact_mod_cast a3))
    refine sum_congr rfl fun m hm => ?_
    have hm := mem_range.1 hm
    congr 1
    have := (hw m hm).1
    have t : G4 m * 105 = ((m * m * ((m * m - 1) * ((m * m - 4) * (m * m - 9))) : ℕ) : ℤ) := by unfold G4; clear this; interval_cases m <;> norm_num
    rw [← this] at t; push_cast at t; omega
  · have e := wsum_eq (w := PL) l
    refine le_trans (le_of_eq ?_) ((le_of_eq e.symm).trans (by exact_mod_cast a4))
    refine sum_congr rfl fun m hm => ?_
    rw [(hw m (mem_range.1 hm)).2]; push_cast; ring

theorem mbok_sound {r g0 g1 g2 g3 i j : ℕ} {Mi : ℕ → ℕ → ℕ → ℤ} {w0 w1 w2 w3 r0 r1 r2 r3 : ℕ} (h : mbok r g0 g1 g2 g3 = true) (h0 : PairF' w0 r0 g0 (Mi i j)) (h1 : PairF' w1 r1 g1 (Mi (i + 1) j))
    (h2 : PairF' w2 r2 g2 (Mi i (j + 1))) (h3 : PairF' w3 r3 g3 (Mi (i + 1) (j + 1))) :
    ∀ s < 4, MB (corn Mi i j s) (dg80 r 1680) (Nat.land (r >>> 1760) 0xffffffffffffffffffff) := by
  obtain ⟨a, b⟩ := and'_iff.1 h
  obtain ⟨a0, a⟩ := and'_iff.1 a
  obtain ⟨a1, a⟩ := and'_iff.1 a
  obtain ⟨a2, a3⟩ := and'_iff.1 a
  obtain ⟨b0, b⟩ := and'_iff.1 b
  obtain ⟨b1, b⟩ := and'_iff.1 b
  obtain ⟨b2, b3⟩ := and'_iff.1 b
  have key : ∀ {w r' g : ℕ} {M : ℕ → ℤ} {a b : ℕ}, PairF' w r' g M → lan g 0 ≤ a → lan g 1 ≤ b → MB M a b := fun H ha hb =>
    ⟨H.h1, H.hG.trans (by exact_mod_cast ha), H.hL.trans (by exact_mod_cast hb)⟩
  intro s hs
  interval_cases s
  · exact key h0 (Nat.le_of_ble_eq_true a0) (Nat.le_of_ble_eq_true b0)
  · exact key h1 (Nat.le_of_ble_eq_true a1) (Nat.le_of_ble_eq_true b1)
  · exact key h2 (Nat.le_of_ble_eq_true a2) (Nat.le_of_ble_eq_true b2)
  · exact key h3 (Nat.le_of_ble_eq_true a3) (Nat.le_of_ble_eq_true b3)
end SigmaFourteen.PartB
