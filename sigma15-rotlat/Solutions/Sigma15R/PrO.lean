import Solutions.Sigma15R.PrOp
import Solutions.Sigma15R.PrNs
import Solutions.Sigma15R.PrT
import Solutions.Sigma15R.BesE
/-! # Pairs: soundness of the check of a box and of the recursion over boxes -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Pair
open MeasureTheory TM SigmaFourteen SigmaFifteen
open SigmaFifteen.FarR.OneB (I64)

/-- the point lies in the box (units `2^-32`; the third coordinate is `ψ / π`) -/
def InBx (b : Bx) (x : PQ) (ψ z : ℝ) : Prop :=
  |x.1 - (b.x1 : ℝ) / 2 ^ 32| ≤ (b.h1 : ℝ) / 2 ^ 32 ∧ |x.2 - (b.x2 : ℝ) / 2 ^ 32| ≤ (b.h2 : ℝ) / 2 ^ 32 ∧
  |ψ / Real.pi - (b.v : ℝ) / 2 ^ 32| ≤ (b.hv : ℝ) / 2 ^ 32 ∧ |z - (b.z : ℝ) / 2 ^ 32| ≤ (b.hz : ℝ) / 2 ^ 32

/-- what the polynomial program of a base cell gives: the function `F / 32` -/
def PSpec (bp : Pp.BP) (F : PQ → ℝ → ℝ) : Prop :=
  ∀ (X1 X2 Ps T : TM) (t : Fin 4 → ℝ) (x : PQ) (ψ : ℝ), Pp.tpTM bp X1 X2 Ps = some T → Cube t →
    Mem X1 t x.1 → Mem X2 t x.2 → Mem Ps t ψ → Mem T t (F x ψ / 32)

/-- one corner or three -/
def Gs (single : Bool) (x w : PQ) : ℝ := if single then Fp x w else Hs x w

theorem κ_bd : (kLo : ℝ) ≤ κ * 10 ^ 6 ∧ κ * 10 ^ 6 ≤ kHi := by
  have a : (1.7320508075 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have b : √3 ≤ 1.7320508076 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  unfold κ kLo kHi; push_cast; constructor <;> norm_num at a b ⊢ <;> linarith

/-- floor division, in the reals -/
theorem fdiv_bd (a : ℤ) {d : ℤ} (hd : 0 < d) : |(a : ℝ) / d - ((a / d : ℤ) : ℝ)| ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((d * (a / d) : ℤ) : ℝ) ≤ a := by exact_mod_cast Int.mul_ediv_self_le hd.ne'
  have h2 : (a : ℝ) ≤ ((d * (a / d) + d : ℤ) : ℝ) := by exact_mod_cast (Int.lt_mul_ediv_self_add hd).le
  push_cast at h1 h2
  rw [abs_le]; constructor
  · have : ((a / d : ℤ) : ℝ) ≤ a / d := by rw [le_div_iff₀ hd']; linarith
    linarith
  · have : (a : ℝ) / d ≤ ((a / d : ℤ) : ℝ) + 1 := by rw [div_le_iff₀ hd']; linarith
    linarith

theorem z_2BB : ((⟨2, by decide⟩ : I64 BB).z : ℝ) = 2 := by
  have : (⟨2, by decide⟩ : I64 BB).z = 2 := by decide
  rw [this]; norm_num

theorem sTM_mem {t : Fin 4 → ℝ} (ht : Cube t) (zc hz z0 z1 : ℤ) (hz01 : z0 < z1) :
    Mem (sTM zc hz z0 z1) t (((zc + hz * t 3) / 2 ^ 32 - z0 / 2 ^ 28) / ((z1 - z0) / 2 ^ 28)) := by
  unfold sTM; dsimp only
  split
  · rename_i h
    intro _
    have hd : (0 : ℝ) < (z1 : ℝ) - z0 := by have : (z0 : ℝ) < z1 := by exact_mod_cast hz01
                                            linarith
    have e1 := fdiv_bd (67108864 * (zc - 16 * z0)) h.1
    have e2 := fdiv_bd (67108864 * hz) h.1
    have e3 : |((67108864 * hz : ℤ) / ((16 * (z1 - z0) : ℤ) : ℝ) - ((67108864 * hz / (16 * (z1 - z0)) : ℤ) : ℝ)) * t 3| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ e2 (abs_nonneg _) (ht 3)
    have e := (abs_add_le _ _).trans (add_le_add e1 e3)
    unfold ev; dsimp only
    rw [z_ofR, z_ofR, z_zz, z_2BB]
    refine le_trans (le_of_eq ?_) (e.trans (by norm_num))
    congr 1
    generalize ((67108864 * (zc - 16 * z0) / (16 * (z1 - z0)) : ℤ) : ℝ) = A
    generalize ((67108864 * hz / (16 * (z1 - z0)) : ℤ) : ℝ) = B
    push_cast
    have := hd.ne'
    field_simp
    ring
  · exact mem_bad _

theorem geqK_le {L R : TM} {t : Fin 4 → ℝ} {k : ℤ} (hg : geqK L R k = true) (ht : Cube t) :
    (k : ℝ) * (ev R t + R.r.z) ≤ aK * (ev L t - L.r.z) := by
  unfold geqK at hg; dsimp only at hg
  have h := of_decide_eq_true hg
  have h : (0 : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_nonneg h
  push_cast [Nat.cast_natAbs, Int.cast_abs] at h
  have l := (abs_le.1 (lin_le ht ((aK : ℝ) * L.l0.z - k * R.l0.z) (aK * L.l1.z - k * R.l1.z) (aK * L.l2.z - k * R.l2.z) (aK * L.l3.z - k * R.l3.z))).1
  unfold ev
  nlinarith [h, l]

theorem geq_le {L R : TM} {t : Fin 4 → ℝ} {f : ℝ} (hg : geq L R = true) (ht : Cube t) (hL : Mem L t f) :
    κ / 6 * (R.up t / 2 ^ 8) ≤ 32 * f := by
  unfold geq at hg; simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨ho, _⟩, _⟩, g1⟩, g2⟩ := hg
  have g1 := geqK_le g1 ht
  have g2 := geqK_le g2 ht
  have f1 := (abs_le.1 (hL ho)).1
  obtain ⟨k1, k2⟩ := κ_bd
  have key : κ * 10 ^ 6 * (ev R t + R.r.z) ≤ aK * (ev L t - L.r.z) := by
    rcases le_total 0 (ev R t + R.r.z) with p | p
    · exact (mul_le_mul_of_nonneg_right k2 p).trans g2
    · exact (mul_le_mul_of_nonpos_right k1 p).trans g1
  unfold TM.up
  have a : (aK : ℝ) = 49152000000 := by unfold aK; norm_num
  rw [a] at key
  generalize ev R t + (R.r.z : ℝ) = U at *
  have : κ / 6 * (U / 2 ^ 26 / 2 ^ 8) = κ * 10 ^ 6 * U / (6 * 10 ^ 6 * 2 ^ 34) := by ring
  rw [this, div_le_iff₀ (by positivity)]
  norm_num at f1 key ⊢
  linarith

/-- a coordinate of the cube for one interval -/
theorem ex_t {p : ℝ} {c h : ℤ} (hp : |p - (c : ℝ) / 2 ^ 32| ≤ (h : ℝ) / 2 ^ 32) : ∃ s : ℝ, |s| ≤ 1 ∧ p = (c + h * s) / 2 ^ 32 := by
  have hh : (0 : ℝ) ≤ h := by
    have := (abs_nonneg _).trans hp
    rwa [le_div_iff₀ (by positivity), zero_mul] at this
  rcases hh.eq_or_lt with h0 | h0
  · refine ⟨0, by norm_num, ?_⟩
    rw [← h0, zero_div] at hp
    have := abs_nonpos_iff.1 hp
    rw [mul_zero, add_zero]; linarith
  · refine ⟨(p * 2 ^ 32 - c) / h, ?_, ?_⟩
    · rw [abs_div, abs_of_pos h0, div_le_one h0]
      have e : p * 2 ^ 32 - c = (p - (c : ℝ) / 2 ^ 32) * 2 ^ 32 := by ring
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 32)]
      rwa [le_div_iff₀ (by positivity)] at hp
    · field_simp; ring

theorem nsq_circ' (z ψ : ℝ) : nsq (circ z ψ) = z ^ 2 := by
  have s3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold nsq circ; dsimp only
  rw [div_pow, s3, mul_pow, mul_pow]
  linear_combination z ^ 2 * Real.sin_sq_add_cos_sq ψ

theorem lerp_mem {bp0 bp1 : Pp.BP} {F0 F1 : PQ → ℝ → ℝ} (h0 : PSpec bp0 F0) (h1 : PSpec bp1 F1) {z0 z1 : ℤ} (hz : z0 < z1) {b : Bx} {L : TM}
    (hL : lerp bp0 bp1 z0 z1 b = some L) {t : Fin 4 → ℝ} (ht : Cube t) {x : PQ} {ψ z : ℝ} (m1 : Mem b.X1 t x.1) (m2 : Mem b.X2 t x.2) (m3 : Mem b.Ps t ψ)
    (ez : z = (b.z + b.hz * t 3) / 2 ^ 32) :
    Mem L t (Bes.lin (z0 / 2 ^ 28) (z1 / 2 ^ 28) (F0 x ψ) (F1 x ψ) z / 32) := by
  unfold lerp at hL
  split at hL
  · rename_i T0 T1 e0 e1
    cases hL
    have a0 := h0 _ _ _ _ t x ψ e0 ht m1 m2 m3
    have a1 := h1 _ _ _ _ t x ψ e1 ht m1 m2 m3
    have hs := sTM_mem ht b.z b.hz z0 z1 hz
    rw [← ez] at hs
    have := a0.add (hs.mul ht (a1.sub a0))
    convert this using 1
    have hd : (z1 : ℝ) - z0 ≠ 0 := by have : (z0 : ℝ) < z1 := by exact_mod_cast hz
                                      linarith
    unfold Bes.lin
    rw [show (z1 : ℝ) / 2 ^ 28 - z0 / 2 ^ 28 = (z1 - z0) / 2 ^ 28 by ring]
    field_simp
    ring
  · cases hL

/-- **the check of one box** -/
theorem boxOK_sound (hC : OneB.Sm.CosOK) {bp0 bp1 : Pp.BP} {F0 F1 : PQ → ℝ → ℝ} (h0 : PSpec bp0 F0) (h1 : PSpec bp1 F1)
    {z0 z1 : ℤ} (hz : z0 < z1) {single : Bool} {tol : Float} {b : Bx}
    (hb : boxOK Pgen rules_gen p0_gen bp0 bp1 z0 z1 single tol b = true) {x : PQ} {ψ z : ℝ} (hin : InBx b x ψ z) :
    Gs single x (circ z ψ) ≤ Bes.lin (z0 / 2 ^ 28) (z1 / 2 ^ 28) (F0 x ψ) (F1 x ψ) z := by
  obtain ⟨i1, i2, i3, i4⟩ := hin
  obtain ⟨s0, a0, e0⟩ := ex_t i1
  obtain ⟨s1, a1, e1⟩ := ex_t i2
  obtain ⟨s2, a2, e2⟩ := ex_t i3
  obtain ⟨s3, a3, e3⟩ := ex_t i4
  have e2 : ψ = Real.pi * (b.v + b.hv * s2) / 2 ^ 32 := by
    rw [mul_div_assoc, ← e2]; field_simp
  let t : Fin 4 → ℝ := ![s0, s1, s2, s3]
  have ht : Cube t := by intro i; fin_cases i <;> assumption
  have m1 : Mem b.X1 t x.1 := by rw [e0]; exact mem_xTM ht 0 b.x1 b.h1
  have m2 : Mem b.X2 t x.2 := by rw [e1]; exact mem_xTM ht 1 b.x2 b.h2
  have m3 : Mem b.Ps t ψ := by rw [e2]; exact mem_psiTM ht b.v b.hv
  have m4 : Mem b.Z t z := by rw [e3]; exact mem_zTM ht b.z b.hz
  have m5 : Mem b.W.1 t (circ z ψ).1 ∧ Mem b.W.2 t (circ z ψ).2 := by rw [e2, e3]; exact mem_wTM hC ht b.v b.hv b.z b.hz
  unfold boxOK at hb
  split at hb
  · rename_i L eL
    split at hb
    · rename_i c ec
      have mL := lerp_mem h0 h1 hz eL ht m1 m2 m3 e3
      have hR : c.R.ok = true := by unfold geq at hb; simp only [Bool.and_eq_true] at hb; exact hb.1.1.1.2
      have r := cell_sound ec ht m1 m2 m5.1 m5.2 m4 (nsq_circ' z ψ) hR
      have g := geq_le hb ht mL
      unfold Gs
      linarith
    · cases hb
  · cases hb

/-- the two halves cover an interval -/
theorem half_cov {p : ℝ} {c h : ℤ} (hp : |p - (c : ℝ) / 2 ^ 32| ≤ (h : ℝ) / 2 ^ 32) :
    |p - ((c - (h + 1) / 2 : ℤ) : ℝ) / 2 ^ 32| ≤ (((h + 1) / 2 : ℤ) : ℝ) / 2 ^ 32 ∨
    |p - ((c + (h + 1) / 2 : ℤ) : ℝ) / 2 ^ 32| ≤ (((h + 1) / 2 : ℤ) : ℝ) / 2 ^ 32 := by
  have k : (h : ℝ) ≤ 2 * (((h + 1) / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : h ≤ 2 * ((h + 1) / 2))
  generalize (h + 1) / 2 = m at *
  push_cast
  simp only [abs_le] at hp ⊢
  obtain ⟨p1, p2⟩ := hp
  rcases le_total p ((c : ℝ) / 2 ^ 32) with q | q
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem halves_cov {b : Bx} (k : ℕ) {x : PQ} {ψ z : ℝ} (hin : InBx b x ψ z) : InBx (b.halves k).1 x ψ z ∨ InBx (b.halves k).2 x ψ z := by
  obtain ⟨i1, i2, i3, i4⟩ := hin
  unfold Bx.halves
  split
  · exact (half_cov i1).imp (fun h => ⟨h, i2, i3, i4⟩) (fun h => ⟨h, i2, i3, i4⟩)
  · exact (half_cov i2).imp (fun h => ⟨i1, h, i3, i4⟩) (fun h => ⟨i1, h, i3, i4⟩)
  · exact (half_cov i3).imp (fun h => ⟨i1, i2, h, i4⟩) (fun h => ⟨i1, i2, h, i4⟩)
  · exact (half_cov i4).imp (fun h => ⟨i1, i2, i3, h⟩) (fun h => ⟨i1, i2, i3, h⟩)

/-- **the recursion over boxes** -/
theorem chk_sound (hC : OneB.Sm.CosOK) {bp0 bp1 : Pp.BP} {F0 F1 : PQ → ℝ → ℝ} (h0 : PSpec bp0 F0) (h1 : PSpec bp1 F1)
    {z0 z1 : ℤ} (hz : z0 < z1) {single : Bool} {tol : Float} {sp : Bx → ℕ} {d : ℕ} {b : Bx}
    (hb : chk Pgen rules_gen p0_gen bp0 bp1 z0 z1 single tol sp d b = true) {x : PQ} {ψ z : ℝ} (hin : InBx b x ψ z) :
    Gs single x (circ z ψ) ≤ Bes.lin (z0 / 2 ^ 28) (z1 / 2 ^ 28) (F0 x ψ) (F1 x ψ) z := by
  induction d generalizing b with
  | zero => unfold chk at hb; exact boxOK_sound hC h0 h1 hz hb hin
  | succ d ih =>
    unfold chk at hb
    rcases Bool.or_eq_true_iff.1 hb with h | h
    · exact boxOK_sound hC h0 h1 hz h hin
    · have h := Bool.and_eq_true_iff.1 h
      rcases halves_cov (sp b) hin with i | i
      · exact ih h.1 i
      · exact ih h.2 i

end SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.Pair
#print axioms sTM_mem
#print axioms geq_le
#print axioms boxOK_sound
#print axioms chk_sound
