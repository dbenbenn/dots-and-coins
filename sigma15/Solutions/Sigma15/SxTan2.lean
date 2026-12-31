import Solutions.Sigma15.SxTan1
/-!
# Up to 16384 tiles: A tangent arc: `tanT` against real numbers
Copy of `NumTan2.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF
open SigmaFifteen.Num hiding sq
open SigmaFourteen Arcs Pol

theorem dv_le (a k : ℕ) : ((a /' k : ℕ) : ℝ) ≤ a / k := by rw [div']; exact Nat.cast_div_le
theorem dv_ge (a : ℕ) {k : ℕ} (hk : 0 < k) : (a : ℝ) / k ≤ ((a /' k : ℕ) : ℝ) + 1 := by
  rw [div', div_le_iff₀ (Nat.cast_pos.2 hk)]
  have h := (Nat.lt_div_mul_add (a := a) hk).le
  rw [← Nat.succ_mul] at h; exact_mod_cast h
theorem tan_nmax_cast (a b : ℕ) : ((nmax a b : ℕ) : ℝ) = max (a : ℝ) b := by
  rw [← Nat.cast_max]; congr 1; simp only [nmax, add', sub']; omega

theorem tanT_eq (z eg gm lc dl w fc df : ℕ) (ok : Bool) : ∃ X Y vz s6 cm W2 M P0 v C2 P m D : ℕ, X = adist (lane z 7) c0 ∧ Y = adist (lane z 8) c0 ∧ vz = adist (lane z 10) c0 ∧
    s6 = 26 *' c0 -' (6 *' lane z 0 +' 2 *' lane z 14 +' 2 *' lane z 16 +' 3 *' lane z 20) ∧ cm = (gm *' (lc +' dl)) >>' 28 +' (w *' w) >>' 39 +' 2 ∧
    W2 = (w *' w *' 65) >>' 7 +' 1 ∧ M = nmax X Y ∧ P0 = (M *' lc) >>' 100 ∧ v = (vz *' lc) >>' 100 ∧ C2 = (cm *' cm) /' 22 +' 1 ∧ P = nmax P0 (nmax (v /' 2) (1 <<' 44)) ∧
    m = (s6 *' lc) /' (6 <<' 100) +' W2 +' C2 ∧ D = absSum z -' adist (lane z 0) c0 -' M -' vz ∧
    tanT z eg gm lc dl w fc df ok = ⟨ok && Nat.ble cm (1 <<' 37), fc, df, cond (Nat.blt (lane z 10) c0) m (m +' 2 *' v), cond (Nat.blt (lane z 10) c0) (m +' 2 *' v) m,
      (13 *' c0 *' lc) /' (6 <<' 100) +' v, P, v,
      ((D *' lc) >>' 100) +' (eg *' (lc +' dl)) <<' 12 +' (gm *' dl) <<' 12 +' W2 +' C2 +' (P -' P0) +' cm <<' 11 +' 8⟩ := by
  unfold tanT
  generalize c0 = k
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section
variable {q : ℕ} {P : Pol} (h : Rq q P) (hP : P.n1 < 2 ^ 157)
include h hP
theorem lane7 : (lane (bias q) 7 : ℤ) = P.x + c0 := by rw [lane_eq h hP 7 (by norm_num)]; exact lane_cast hP _ P.le_n1.2.1
theorem lane8 : (lane (bias q) 8 : ℤ) = P.y + c0 := by rw [lane_eq h hP 8 (by norm_num)]; exact lane_cast hP _ P.le_n1.2.2.1
theorem lane10 : (lane (bias q) 10 : ℤ) = P.z + c0 := by rw [lane_eq h hP 10 (by norm_num)]; exact lane_cast hP _ P.le_n1.2.2.2.1
omit h hP in
theorem ad_lane {k : ℕ} {c : ℤ} (e : (lane (bias q) k : ℤ) = c + c0) : ((adist (lane (bias q) k) c0 : ℕ) : ℝ) = |(c : ℝ)| := by
  have a := geo_adist_cast (lane (bias q) k) c0
  rw [e, add_sub_cancel_right] at a
  have : (((adist (lane (bias q) k) c0 : ℕ) : ℤ) : ℝ) = ((|c| : ℤ) : ℝ) := by rw [a]
  rw [Int.cast_natCast, Int.cast_abs] at this; exact this

/-- **The numbers of `tanT`** for the polynomial `P` (scale `2 ^ 140`); `u` is the coordinate of `ev_mean`. -/
theorem tanT_spec {eg gm lc dl w fc df : ℕ} {ok : Bool} (hk : (tanT (bias q) eg gm lc dl w fc df ok).ok = true) :
    ok = true ∧ (tanT (bias q) eg gm lc dl w fc df ok).fc = fc ∧ (tanT (bias q) eg gm lc dl w fc df ok).df = df ∧
    ∃ cm : ℕ, (gm * (lc + dl) : ℝ) / 2 ^ 28 + (w : ℝ) ^ 2 / 2 ^ 39 ≤ cm ∧ (cm : ℝ) ≤ 2 ^ 37 ∧
      ∀ x y p u : ℝ, p ∈ Set.Icc (0 : ℝ) 1 → |u| ≤ 1 →
      |-P.ev x y (2 * p - 1) - (-(P.b + P.xx / 3 + P.yy / 3 + P.zz / 2) + -(P.z * (2 * p - 1)) + max |(P.x : ℝ)| |(P.y : ℝ)| * u)| ≤ (P.n1 : ℝ) - |(P.b : ℝ)| - max |(P.x : ℝ)| |(P.y : ℝ)| - |(P.z : ℝ)| →
      ∀ g Λ c o2 H κ : ℝ, |Λ - (lc : ℝ)| ≤ (dl : ℝ) → |g - P.ev x y (2 * p - 1) / 2 ^ 112| ≤ (eg : ℝ) → |P.ev x y (2 * p - 1) / 2 ^ 112| ≤ (gm : ℝ) → 0 ≤ Λ → 0 ≤ o2 → 2 ^ 80 * o2 ≤ (w : ℝ) ^ 2 → c = -(g * Λ / 2 ^ 68) + o2 →
        2 ^ 40 * |c| ≤ (cm : ℝ) → c ≤ H → H ≤ c + c ^ 2 / 11 → 1 ≤ κ → κ ≤ 1 + 7 / 10 ^ 10 →
        |H * (2 ^ 40 / κ) ^ 2 - ((1 - p) * (tanT (bias q) eg gm lc dl w fc df ok).m0 + p * (tanT (bias q) eg gm lc dl w fc df ok).m1 - (tanT (bias q) eg gm lc dl w fc df ok).o + (tanT (bias q) eg gm lc dl w fc df ok).P * u)| ≤
          ((tanT (bias q) eg gm lc dl w fc df ok).e : ℝ) := by
  obtain ⟨X, Y, vz, s6, cm, W2, M, P0, v, C2, Q, m, D, eX, eY, ez, e6, ecm, eW, eM, eP0, ev, eC, eQ, em, eD, e⟩ := tanT_eq (bias q) eg gm lc dl w fc df ok
  rw [e] at hk ⊢
  dsimp only at hk ⊢
  obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.1 hk
  have k2 := Nat.le_of_ble_eq_true k2
  have l0 := lane0 h hP; have l10 := lane10 h hP; have l14 := lane14 h hP; have l16 := lane16 h hP; have l20 := lane20 h hP
  have rX := ad_lane (lane7 h hP); have rY := ad_lane (lane8 h hP); have rz := ad_lane l10; have rb := ad_lane l0
  have rn := absSum_eq h hP
  rw [← eX] at rX; rw [← eY] at rY; rw [← ez] at rz
  have rM : (M : ℝ) = max |(P.x : ℝ)| |(P.y : ℝ)| := by rw [eM, tan_nmax_cast, rX, rY]
  have rD : (D : ℝ) = P.n1 - |(P.b : ℝ)| - max |(P.x : ℝ)| |(P.y : ℝ)| - |(P.z : ℝ)| := by
    have rn' : ((absSum (bias q) : ℕ) : ℝ) = P.n1 := by rw [← Int.cast_natCast, rn]
    have big : |(P.b : ℝ)| + max |(P.x : ℝ)| |(P.y : ℝ)| + |(P.z : ℝ)| ≤ P.n1 := by
      have : max |(P.x : ℝ)| |(P.y : ℝ)| ≤ |(P.x : ℝ)| + |(P.y : ℝ)| := max_le (by linarith [abs_nonneg (P.y : ℝ)]) (by linarith [abs_nonneg (P.x : ℝ)])
      have s2 : (0 : ℝ) ≤ P.s2 := by exact_mod_cast P.s2_nonneg
      unfold n1 Pol.s1; push_cast; linarith
    rw [← rM, ← rz, ← rb, ← rn'] at big ⊢
    have big : adist (lane (bias q) 0) c0 + M + vz ≤ absSum (bias q) := by exact_mod_cast big
    rw [eD]; simp only [sub']
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have r6 : (s6 : ℝ) = 13 * c0 + 6 * -(P.b + P.xx / 3 + P.yy / 3 + P.zz / 2) := by
    have hc : (P.n1 : ℤ) * 2 < c0 := by rw [show ((c0 : ℕ) : ℤ) = 2 ^ 158 by rw [show c0 = 2 ^ 158 from pow' 2 158]; norm_cast]; linarith [show (2 : ℤ) ^ 158 = 2 ^ 157 * 2 by norm_num]
    have b1 := abs_le.1 (P.le_n1.1); have b2 := abs_le.1 P.le_n1.2.2.2.2.1; have b3 := abs_le.1 P.le_n1.2.2.2.2.2.2.1; have b4 := abs_le.1 P.le_n1.2.2.2.2.2.2.2.2.2
    have : (s6 : ℤ) = 13 * c0 - (6 * P.b + 2 * P.xx + 2 * P.yy + 3 * P.zz) := by
      rw [e6]; simp only [add', mul', sub']
      generalize c0 = c at *
      omega
    have : ((s6 : ℤ) : ℝ) = ((13 * c0 - (6 * P.b + 2 * P.xx + 2 * P.yy + 3 * P.zz) : ℤ) : ℝ) := by rw [this]
    rw [Int.cast_natCast] at this; rw [this]; push_cast; ring
  have rcm : (gm * (lc + dl) : ℝ) / 2 ^ 28 + (w : ℝ) ^ 2 / 2 ^ 39 ≤ cm := by
    have a1 := shr_ge (gm *' (lc +' dl)) 28; have a2 := shr_ge (w *' w) 39
    rw [ecm]; simp only [add', mul'] at a1 a2 ⊢; push_cast at a1 a2 ⊢; rw [pow_two]; linarith
  have rcm2 : (cm : ℝ) ≤ 2 ^ 37 := by rw [shl', one_mul] at k2; exact_mod_cast k2
  refine ⟨k1, rfl, rfl, cm, rcm, rcm2, fun x y p u hp hu hE g Λ c o2 H κ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => ?_⟩
  have rW : (w : ℝ) ^ 2 / 2 ≤ W2 := by
    have a := shr_ge (w *' w *' 65) 7
    rw [eW]; simp only [add', mul'] at a ⊢; push_cast at a ⊢; rw [show (2 : ℝ) ^ 7 = 128 by norm_num] at a; linarith [sq_nonneg (w : ℝ), pow_two (w : ℝ)]
  have rC : (cm : ℝ) ^ 2 / 22 ≤ C2 := by
    have a := dv_ge (cm *' cm) (k := 22) (by norm_num)
    rw [eC]; simp only [add', mul'] at a ⊢; push_cast at a ⊢; rw [pow_two]; linarith
  have hc8 : |c| ≤ 1 / 8 := by
    have := h8.trans rcm2
    norm_num at this ⊢; linarith
  have T := tau_model h1 h2 h3 h4 h5 h6 h7 h8 hc8 h9 h10 h11 h12 rW rC
  set E := P.ev x y (2 * p - 1)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = lc / 2 ^ 100 := ⟨_, rfl⟩
  have k0 : 0 ≤ k := hk ▸ div_nonneg (Nat.cast_nonneg lc) (pow_nonneg zero_le_two _)
  have eE : -(E / 2 ^ 112 * lc * 2 ^ 12) = -E * k := by rw [hk]; ring
  rw [eE] at T
  set z := 2 * p - 1 with hz
  have z1 : |z| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hp.1, hp.2]
  rw [← rD, ← rM] at hE
  have hE := mul_le_mul_of_nonneg_right hE k0
  rw [← abs_of_nonneg k0, ← abs_mul, abs_of_nonneg k0] at hE
  -- the floors
  obtain ⟨f1, hf1⟩ : ∃ f1, f1 = (s6 *' lc) /' (6 <<' 100) := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f2, f2 = (13 *' c0 *' lc) /' (6 <<' 100) := ⟨_, rfl⟩
  obtain ⟨f3, hf3⟩ : ∃ f3, f3 = (D *' lc) >>' 100 := ⟨_, rfl⟩
  rw [← hf1] at em
  rw [← hf2, ← hf3]
  have six : 0 < 6 <<' 100 := by rw [shl']; positivity
  have six' : ((6 <<' 100 : ℕ) : ℝ) = 6 * 2 ^ 100 := by rw [shl', Nat.cast_mul, Nat.cast_pow]; norm_num
  have a1 := dv_le (s6 *' lc) (6 <<' 100); have a2 := dv_ge (s6 *' lc) six
  have a3 := dv_le (13 *' c0 *' lc) (6 <<' 100); have a4 := dv_ge (13 *' c0 *' lc) six
  rw [← hf1, six'] at a1 a2; rw [← hf2, six'] at a3 a4
  have a5 := shr_ge (D *' lc) 100; rw [← hf3] at a5
  have a6 := shr_le (M *' lc) 100; have a7 := shr_ge (M *' lc) 100; rw [← eP0] at a6 a7
  have a8 := shr_le (vz *' lc) 100; have a9 := shr_ge (vz *' lc) 100; rw [← ev] at a8 a9
  simp only [mul', Nat.cast_mul, mul_div_assoc, ← hk] at a5 a6 a7 a8 a9
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = -(P.b + P.xx / 3 + P.yy / 3 + P.zz / 2) := ⟨_, rfl⟩
  rw [← hB] at r6 hE
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = 13 * c0 * lc / (6 * 2 ^ 100) := ⟨_, rfl⟩
  have e1 : ((s6 *' lc : ℕ) : ℝ) / (6 * 2 ^ 100) = c' + B * k := by rw [mul', Nat.cast_mul, r6, hc', hk]; ring
  have e2 : ((13 *' c0 *' lc : ℕ) : ℝ) / (6 * 2 ^ 100) = c' := by rw [mul', mul', Nat.cast_mul, Nat.cast_mul, hc']; norm_num
  rw [e1] at a1 a2; rw [e2] at a3 a4
  have PQ : P0 ≤ Q := by rw [eQ]; simp only [nmax, add', sub']; omega
  have b1 : |(M * k - P0) * u| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) hu
  have b2 : |((Q : ℝ) - P0) * u| ≤ Q - P0 := by
    have : (0 : ℝ) ≤ Q - P0 := by rw [sub_nonneg]; exact_mod_cast PQ
    rw [abs_mul, abs_of_nonneg this]; exact mul_le_of_le_one_right this hu
  have b3 : |(vz * k - v) * z| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) z1
  -- the ends
  obtain ⟨sg, s1, s2⟩ : ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧ (P.z : ℝ) = -sg * vz ∧ (1 - p) * ((cond (Nat.blt (lane (bias q) 10) c0) m (m +' 2 *' v) : ℕ) : ℝ) + p * ((cond (Nat.blt (lane (bias q) 10) c0) (m +' 2 *' v) m : ℕ) : ℝ) = m + v + sg * (v * z) := by
    cases hb : Nat.blt (lane (bias q) 10) c0
    · have hge : c0 ≤ lane (bias q) 10 := by
        by_contra hc; rw [Nat.blt_eq.mpr (not_le.1 hc)] at hb; exact Bool.noConfusion hb
      have : 0 ≤ P.z := by generalize c0 = c at *; omega
      refine ⟨-1, Or.inr rfl, by rw [rz, abs_of_nonneg (by exact_mod_cast this)]; ring, ?_⟩
      simp only [cond_false, add', mul']; push_cast; rw [hz]; ring
    · have hlt := Nat.blt_eq.mp hb
      have : P.z ≤ 0 := by generalize c0 = c at *; omega
      refine ⟨1, Or.inl rfl, by rw [rz, abs_of_nonpos (by exact_mod_cast this)]; ring, ?_⟩
      simp only [cond_true, add', mul']; push_cast; rw [hz]; ring
  obtain ⟨s2, s3⟩ := s2
  rw [s3]
  rw [s2] at hE
  have b3' : |sg * ((vz * k - v) * z)| ≤ 1 := by rcases s1 with rfl | rfl <;> simpa using b3
  have em' : (m : ℝ) = f1 + W2 + C2 := by rw [em, add', add']; push_cast; rfl
  have eD' : ((Q -' P0 : ℕ) : ℝ) = Q - P0 := by rw [sub', Nat.cast_sub PQ]
  simp only [add', Nat.cast_add, eD', shl', mul', Nat.cast_mul, em']
  push_cast
  have t1 := abs_le.1 T; have t2 := abs_le.1 hE; have t3 := abs_le.1 b1; have t4 := abs_le.1 b2; have t5 := abs_le.1 b3'
  clear T hE b1 b2 b3 b3' h1 h2 h3
  rw [abs_le]; constructor <;> linarith
end
end SigmaFifteen.NF
