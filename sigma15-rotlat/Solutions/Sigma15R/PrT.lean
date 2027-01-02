import Mathlib
import Solutions.Sigma15R.PrG
import Solutions.Sigma15R.PrTp
import Solutions.Sigma15R.OneSumI
/-! # Affine forms of an angle and of the point `w = circ z ψ`: soundness -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace SigmaFifteen.FarR.Pair
open SigmaFourteen (circ)
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
open SigmaFifteen.FarR.OneB.Sm (CosOK tz tz_spec ct)
open TM

/-! ## Taylor -/
theorem cos_t2_pos (a : ℝ) {x : ℝ} (hx : 0 ≤ x) : |Real.cos (a + x) - (Real.cos a - x * Real.sin a)| ≤ x ^ 2 / 2 := by
  have key : ∀ σ : ℝ, |σ| = 1 → 0 ≤ x ^ 2 / 2 - σ * (Real.cos (a + x) - (Real.cos a - x * Real.sin a)) := fun σ hσ => by
    set g : ℝ → ℝ := fun y => y ^ 2 / 2 - σ * (Real.cos (a + y) - (Real.cos a - y * Real.sin a)) with hg
    have hd : ∀ y, HasDerivAt g (y - σ * (Real.sin a - Real.sin (a + y))) y := fun y => by
      have h1 := ((hasDerivAt_id y).const_add a).cos
      have h2 := ((hasDerivAt_id y).mul_const (Real.sin a)).const_sub (Real.cos a)
      have h3 := (((hasDerivAt_id y).pow 2).div_const 2).sub ((h1.sub h2).const_mul σ)
      exact HasDerivAt.congr_deriv (f := g) h3 (by simp only [id, Nat.cast_ofNat]; rw [show (2 - 1 : ℕ) = 1 from rfl]; ring)
    have mono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [interior_Ici] at hy; have hy : 0 < y := hy
      rw [(hd y).deriv]
      have l : |Real.sin a - Real.sin (a + y)| ≤ y := by
        have := Real.abs_sin_sub_sin_le a (a + y)
        rwa [show a - (a + y) = -y by ring, abs_neg, abs_of_pos hy] at this
      have : σ * (Real.sin a - Real.sin (a + y)) ≤ y := (le_abs_self _).trans (by rw [abs_mul, hσ, one_mul]; exact l)
      linarith
    have := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
    have g0 : g 0 = 0 := by simp [hg]
    rw [g0] at this; exact this
  have a1 := key 1 (by simp); have a2 := key (-1) (by simp)
  rw [abs_le]; constructor <;> linarith
theorem cos_t2 (a x : ℝ) : |Real.cos (a + x) - (Real.cos a - x * Real.sin a)| ≤ x ^ 2 / 2 := by
  rcases le_total 0 x with h | h
  · exact cos_t2_pos a h
  · have := cos_t2_pos (-a) (x := -x) (by linarith)
    rw [show -a + -x = -(a + x) by ring, Real.cos_neg, Real.cos_neg, Real.sin_neg] at this
    convert this using 1 <;> ring_nf
theorem sin_t2 (a x : ℝ) : |Real.sin (a + x) - (Real.sin a + x * Real.cos a)| ≤ x ^ 2 / 2 := by
  have := cos_t2 (a - Real.pi / 2) x
  rw [show a - Real.pi / 2 + x = a + x - Real.pi / 2 by ring, Real.cos_sub_pi_div_two, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two] at this
  convert this using 2; ring

/-! ## Integers -/
theorem pi_lo : 3373259426 ≤ 2 ^ 30 * Real.pi := by have := Real.pi_gt_d20; norm_num at this ⊢; linarith
theorem pi_hi : 2 ^ 30 * Real.pi ≤ 3373259426 + 3 / 10 := by have := Real.pi_lt_d20; norm_num at this ⊢; linarith
/-- the constant times an integer -/
theorem pi_mul (x : ℝ) : |2 ^ 30 * Real.pi * x - x * 3373259426| ≤ 3 / 10 * |x| := by
  rw [show 2 ^ 30 * Real.pi * x - x * 3373259426 = (2 ^ 30 * Real.pi - 3373259426) * x by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [pi_lo], by linarith [pi_hi]⟩) (abs_nonneg _)
theorem absR {N : ℕ} (x : I64 N) : |(x.z : ℝ)| ≤ N := by
  have := x.h; rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast this
theorem absN {N : ℕ} (x : I64 N) {b : ℝ} (hb : (N : ℝ) ≤ b := by norm_num) : |(x.z : ℝ)| ≤ b := (absR x).trans hb
theorem z_cutR {N : ℕ} {x lo hi : Int64} {h1 h2} (h : x.toInt.natAbs ≤ N) : (I64.cut N x lo hi h1 h2).z = x.toInt := by
  unfold I64.cut; rw [dif_pos]
  · rfl
  · rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le, h1, h2]; omega
theorem zPI : PI30.z = 3373259426 := by decide
/-- rounding to the nearest -/
theorem shr_nr {n : ℕ} (k : ℕ) (x : I64 n) (h) {b : ℝ} (hb : (x.z : ℝ) = b + 2 ^ k / 2) : |b / 2 ^ k - ((shr k x h).z : ℝ)| ≤ 1 / 2 := by
  have f := fl k x h
  have p : (0 : ℝ) < 2 ^ k := by positivity
  have e : b / 2 ^ k - ((shr k x h).z : ℝ) = (b - 2 ^ k * ((shr k x h).z : ℝ)) / 2 ^ k := by field_simp
  rw [e, abs_div, abs_of_pos p, div_le_iff₀ p, abs_le]; constructor <;> linarith [f.1, f.2]

/-! ## The table -/
theorem z_tab {a : ℕ} (hC : CosOK) (i : I64 a) (n : ℕ) (hn : i.z = n) : |(((tab i).z : ℤ) : ℝ) - 2 ^ 26 * Real.cos (Real.pi * i.z / 65536)| ≤ 5 / 4 := by
  have e : i.v.toNatClampNeg = n := by
    show i.v.toInt.toNat = n
    have : i.v.toInt = n := hn
    rw [this]; rfl
  obtain ⟨b, s⟩ := tz_spec hC n
  have z1 : (tab i).z = tz n := by
    unfold tab; rw [e]; exact z_cutR (by have b' := abs_le.1 (show |(ct n).toInt| ≤ 67108865 from b); omega)
  rw [z1, hn]
  have p : (0 : ℝ) < 2 ^ 26 := by positivity
  have := mul_le_mul_of_nonneg_left s p.le
  rw [← abs_of_pos p, ← abs_mul, abs_of_pos p] at this
  have k : ∀ T C : ℝ, 2 ^ 26 * (T / 2 ^ 26 - C) = T - 2 ^ 26 * C := fun T C => by ring
  rw [k] at this
  exact this.trans (by norm_num)

theorem z_jT (v : I64 VV) : (jT v).z = (v.z + 32768) / 65536 := by
  have : (⟨32768, by decide⟩ : I64 32768).z = 32768 := by decide
  unfold jT; rw [z_shr, z_add, this]; norm_num
theorem jT_bd (v : I64 VV) : -16384 ≤ (jT v).z ∧ (jT v).z ≤ 16384 ∧ (v.z - (jT v).z * 65536).natAbs ≤ 32768 := by
  have h : v.z.natAbs ≤ 1073741824 := v.h
  rw [z_jT]; omega
theorem c0_near (hC : CosOK) (v : I64 VV) : |((c0T v).z : ℝ) - 2 ^ 26 * Real.cos (Real.pi * (jT v).z / 65536)| ≤ 5 / 4 := by
  have b := jT_bd v
  have e : ((⟨131072, by decide⟩ : I64 131072).add (jT v)).z = 131072 + (jT v).z := by rw [z_add]; rfl
  have h := z_tab hC ((⟨131072, by decide⟩ : I64 131072).add (jT v)) (131072 + (jT v).z).toNat (by rw [e]; omega)
  rw [e] at h
  rwa [show Real.pi * ((131072 + (jT v).z : ℤ) : ℝ) / 65536 = Real.pi * (jT v).z / 65536 + 2 * Real.pi by push_cast; ring, Real.cos_add_two_pi] at h
theorem s0_near (hC : CosOK) (v : I64 VV) : |((s0T v).z : ℝ) - 2 ^ 26 * Real.sin (Real.pi * (jT v).z / 65536)| ≤ 5 / 4 := by
  have b := jT_bd v
  have e : ((⟨32768, by decide⟩ : I64 32768).sub (jT v)).z = 32768 - (jT v).z := by rw [z_sub]; rfl
  have h := z_tab hC ((⟨32768, by decide⟩ : I64 32768).sub (jT v)) (32768 - (jT v).z).toNat (by rw [e]; omega)
  rw [e] at h
  rwa [show Real.pi * ((32768 - (jT v).z : ℤ) : ℝ) / 65536 = Real.pi / 2 - Real.pi * (jT v).z / 65536 by push_cast; ring, Real.cos_pi_div_two_sub] at h

/-- the step from the point of the table -/
theorem dT_near (v : I64 VV) : |((dT v).z : ℝ) / 2 ^ 46 - Real.pi * (v.z - (jT v).z * 65536) / 2 ^ 32| ≤ 6 / 5 / 2 ^ 46 ∧ |Real.pi * (v.z - (jT v).z * 65536) / 2 ^ 32| ≤ 1 / 40000 := by
  have b := (jT_bd v).2.2
  have ec : (I64.cut 32768 (v.sub ((jT v).mul (⟨65536, by decide⟩ : I64 65536))).v (-32768) 32768).z = v.z - (jT v).z * 65536 := by
    have e : (v.sub ((jT v).mul (⟨65536, by decide⟩ : I64 65536))).v.toInt = v.z - (jT v).z * 65536 := by
      show (v.sub ((jT v).mul (⟨65536, by decide⟩ : I64 65536))).z = _
      rw [z_sub, z_mul]; rfl
    rw [z_cutR (by rw [e]; exact b), e]
  have f := fl 16 ((I64.cut 32768 (v.sub ((jT v).mul (⟨65536, by decide⟩ : I64 65536))).v (-32768) 32768).mul PI30) (by decide)
  rw [z_mul, ec, zPI] at f
  have hd : |((v.z - (jT v).z * 65536 : ℤ) : ℝ)| ≤ 32768 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast b
  have E : (dT v).z = (shr 16 ((I64.cut 32768 (v.sub ((jT v).mul (⟨65536, by decide⟩ : I64 65536))).v (-32768) 32768).mul PI30) (by decide)).z := rfl
  rw [← E] at f
  rw [show (v.z : ℝ) - (jT v).z * 65536 = ((v.z - (jT v).z * 65536 : ℤ) : ℝ) by push_cast; ring]
  rw [Int.cast_mul] at f
  generalize ((v.z - (jT v).z * 65536 : ℤ) : ℝ) = d at *
  have p := pi_mul d
  have p1 := abs_le.1 (p.trans (mul_le_mul_of_nonneg_left hd (by norm_num)))
  have p2 := p1.1; have p3 := p1.2
  push_cast at f
  constructor
  · rw [show ((dT v).z : ℝ) / 2 ^ 46 - Real.pi * d / 2 ^ 32 = (2 ^ 16 * (dT v).z - 2 ^ 30 * Real.pi * d) / 2 ^ 62 by ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62), div_le_iff₀ (by positivity), abs_le]
    constructor <;> norm_num at f p2 p3 ⊢ <;> linarith [f.1, f.2]
  · rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 32), div_le_iff₀ (by positivity)]
    have := mul_le_mul Real.pi_lt_d2.le hd (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num)

/-- one step from the table -/
theorem ctr {A p q δ D P Q e N : ℝ} (hA : |A - (p - δ * q)| ≤ δ ^ 2 / 2) (hP : |P - 2 ^ 26 * p| ≤ 5 / 4) (hQ : |Q - 2 ^ 26 * q| ≤ 5 / 4) (hQ' : |Q| ≤ 67108865)
    (hD : |D / 2 ^ 46 - δ| ≤ 6 / 5 / 2 ^ 46) (hδ : |δ| ≤ 1 / 40000) (he : |D * Q / 2 ^ 46 - e| ≤ 1 / 2) (hN : N = P - e) : |N - 2 ^ 26 * A| ≤ 178 / 100 := by
  have e1 : N - 2 ^ 26 * A = (P - 2 ^ 26 * p) + (D * Q / 2 ^ 46 - e) + -(2 ^ 26 * (A - (p - δ * q))) + -((D / 2 ^ 46 - δ) * Q) + -(δ * (Q - 2 ^ 26 * q)) := by rw [hN]; ring
  have d2 : δ ^ 2 ≤ (1 / 40000) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
  have m1 : |2 ^ 26 * (A - (p - δ * q))| ≤ 2 ^ 26 * ((1 / 40000) ^ 2 / 2) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 26)]; exact mul_le_mul_of_nonneg_left (hA.trans (by linarith)) (by positivity)
  have m2 : |(D / 2 ^ 46 - δ) * Q| ≤ 6 / 5 / 2 ^ 46 * 67108865 := by rw [abs_mul]; exact mul_le_mul hD hQ' (abs_nonneg _) (by positivity)
  have m3 : |δ * (Q - 2 ^ 26 * q)| ≤ 1 / 40000 * (5 / 4) := by rw [abs_mul]; exact mul_le_mul hδ hQ (abs_nonneg _) (by positivity)
  rw [e1]
  have hP := abs_le.1 hP; have he := abs_le.1 he; have m1 := abs_le.1 m1; have m2 := abs_le.1 m2; have m3 := abs_le.1 m3
  norm_num at m1 m2 m3
  rw [abs_le]; constructor <;> linarith [hP.1, hP.2, he.1, he.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2]

theorem ang (v : I64 VV) : Real.pi * v.z / 2 ^ 32 = Real.pi * (jT v).z / 65536 + Real.pi * (v.z - (jT v).z * 65536) / 2 ^ 32 := by ring
theorem h46z : (h46.z : ℝ) = 2 ^ 46 / 2 := by have : h46.z = 35184372088832 := by decide
                                              rw [this]; norm_num
theorem h40z : (h40.z : ℝ) = 2 ^ 40 / 2 := by have : h40.z = 549755813888 := by decide
                                              rw [this]; norm_num
theorem cT_near (hC : CosOK) (v : I64 VV) : |((cT v).z : ℝ) - 2 ^ 26 * Real.cos (Real.pi * v.z / 2 ^ 32)| ≤ 178 / 100 := by
  obtain ⟨d1, d2⟩ := dT_near v
  rw [ang v]
  refine ctr (cos_t2 _ _) (c0_near hC v) (s0_near hC v) (absN (s0T v)) d1 d2 (shr_nr 46 (((dT v).mul (s0T v)).add h46) (by decide) (by rw [z_add, z_mul, Int.cast_add, Int.cast_mul, h46z])) ?_
  unfold cT; rw [z_wk, z_sub, Int.cast_sub]
theorem sT_near (hC : CosOK) (v : I64 VV) : |((sT v).z : ℝ) - 2 ^ 26 * Real.sin (Real.pi * v.z / 2 ^ 32)| ≤ 178 / 100 := by
  obtain ⟨d1, d2⟩ := dT_near v
  rw [ang v]
  have s := sin_t2 (Real.pi * (jT v).z / 65536) (Real.pi * (v.z - (jT v).z * 65536) / 2 ^ 32)
  have r := shr_nr 46 (((dT v).mul (c0T v)).add h46) (by decide) (b := (dT v).z * (c0T v).z) (by rw [z_add, z_mul, Int.cast_add, Int.cast_mul, h46z])
  have c := c0_near hC v
  refine ctr (q := -Real.cos (Real.pi * (jT v).z / 65536)) (Q := -(c0T v).z) (e := -((shr 46 (((dT v).mul (c0T v)).add h46) (by decide)).z : ℝ)) (by rwa [mul_neg, sub_neg_eq_add]) (s0_near hC v)
    (by rw [← abs_neg]; refine le_trans (le_of_eq ?_) c; congr 1; ring) (by rw [abs_neg]; exact absN (c0T v)) d1 d2
    (by rw [← abs_neg]; refine le_trans (le_of_eq ?_) r; congr 1; ring) ?_
  unfold sT; rw [z_wk, z_add, Int.cast_add]; ring

/-! ## The forms of cosine and sine -/
theorem hT_near (h : I64 HH) : |((hT h).z : ℝ) / 2 ^ 40 - Real.pi * h.z / 2 ^ 32| ≤ 23 / 10 / 2 ^ 40 := by
  have f := fl 22 (h.mul PI30) (by decide)
  have E : (hT h).z = (shr 22 (h.mul PI30) (by decide)).z := rfl
  rw [← E, z_mul, zPI] at f
  have hh : |(h.z : ℝ)| ≤ 16777216 := absN h
  have p := pi_mul h.z
  have p1 := abs_le.1 (p.trans (mul_le_mul_of_nonneg_left hh (by norm_num)))
  have p2 := p1.1; have p3 := p1.2
  push_cast at f
  rw [show ((hT h).z : ℝ) / 2 ^ 40 - Real.pi * h.z / 2 ^ 32 = (2 ^ 22 * (hT h).z - 2 ^ 30 * Real.pi * h.z) / 2 ^ 62 by ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62), div_le_iff₀ (by positivity), abs_le]
  constructor <;> norm_num at f p2 p3 ⊢ <;> linarith [f.1, f.2]
theorem rT_le (h : I64 HH) : (Real.pi * h.z / 2 ^ 32) ^ 2 * 2 ^ 25 + 3 ≤ ((rT h).z : ℝ) := by
  have n := abs_le.1 (hT_near h)
  have f := (fl 6 (ab (hT h)) (by decide)).2
  set e := (shr 6 (ab (hT h)) (by decide)).add (⟨2, by decide⟩ : I64 2) with he
  have ez : (e.z : ℝ) = (shr 6 (ab (hT h)) (by decide)).z + 2 := by rw [he, z_add, Int.cast_add]; rfl
  have g := (fl 43 (e.mul e) (by decide)).2
  have rz : ((rT h).z : ℝ) = (shr 43 (e.mul e) (by decide)).z + 4 := by unfold rT; simp only [z_wk]; rw [z_add, Int.cast_add]; rfl
  rw [abz] at f
  have f' : |((hT h).z : ℝ)| ≤ 64 * e.z - 65 := by
    have i : ((ab (hT h)).z : ℤ) < 64 * (shr 6 (ab (hT h)) (by decide)).z + 64 := by rw [z_shr]; omega
    have i' : ((ab (hT h)).z : ℝ) ≤ 64 * (shr 6 (ab (hT h)) (by decide)).z + 63 := by
      have : (ab (hT h)).z ≤ 64 * (shr 6 (ab (hT h)) (by decide)).z + 63 := by omega
      exact_mod_cast this
    rw [abz] at i'; rw [ez]; linarith
  have k : |Real.pi * h.z / 2 ^ 32| ≤ (e.z : ℝ) / 2 ^ 34 := by
    have a := abs_le.1 f'
    rw [abs_le]; constructor <;> norm_num at n ⊢ <;> linarith [n.1, n.2, a.1, a.2]
  have k2 := pow_le_pow_left₀ (abs_nonneg _) k 2
  rw [sq_abs] at k2
  rw [z_mul, Int.cast_mul] at g
  rw [rz]
  have : (Real.pi * h.z / 2 ^ 32) ^ 2 * 2 ^ 25 ≤ (e.z : ℝ) * e.z / 2 ^ 43 := by
    refine (mul_le_mul_of_nonneg_right k2 (by positivity)).trans (le_of_eq ?_); ring
  have g' : (e.z : ℝ) * e.z / 2 ^ 43 ≤ (shr 43 (e.mul e) (by decide)).z + 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-- the form of first order; `A`, `B` the value and minus the derivative at the center -/
theorem lin1 {f A B θ t N M H l R : ℝ} (ht : |t| ≤ 1) (hB : |M| ≤ 67110475) (hf : |f - (A - θ * t * B)| ≤ (θ * t) ^ 2 / 2) (hN : |N - 2 ^ 26 * A| ≤ 178 / 100) (hM : |M - 2 ^ 26 * B| ≤ 178 / 100)
    (hH : |H / 2 ^ 40 - θ| ≤ 23 / 10 / 2 ^ 40) (hθ : |θ| ≤ 1 / 50) (hl : |H * M / 2 ^ 40 - l| ≤ 1 / 2) (hR : θ ^ 2 * 2 ^ 25 + 3 ≤ R) : |2 ^ 26 * f - (N + -l * t)| ≤ R := by
  have e : 2 ^ 26 * f - (N + -l * t) = 2 ^ 26 * (f - (A - θ * t * B)) + -(N - 2 ^ 26 * A) + -((H * M / 2 ^ 40 - l) * t) + (H / 2 ^ 40 - θ) * M * t + θ * (M - 2 ^ 26 * B) * t := by ring
  have m : ∀ {x b : ℝ}, |x| ≤ b → |x * t| ≤ b := fun h => by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans h
  have t2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ht
  have m1 : |2 ^ 26 * (f - (A - θ * t * B))| ≤ θ ^ 2 * 2 ^ 25 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 26)]
    have : (θ * t) ^ 2 ≤ θ ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) t2
    linarith
  have m2 : |(H / 2 ^ 40 - θ) * M| ≤ 23 / 10 / 2 ^ 40 * 67110475 := by rw [abs_mul]; exact mul_le_mul hH hB (abs_nonneg _) (by positivity)
  have m3 : |θ * (M - 2 ^ 26 * B)| ≤ 1 / 50 * (178 / 100) := by rw [abs_mul]; exact mul_le_mul hθ hM (abs_nonneg _) (by positivity)
  have m1 := abs_le.1 m1; have m2 := abs_le.1 (m m2); have m3 := abs_le.1 (m m3); have m4 := abs_le.1 (m hl); have m5 := abs_le.1 hN
  norm_num at m2 m3
  rw [e, abs_le]; constructor <;> linarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2]

theorem th_le (h : I64 HH) : |Real.pi * h.z / 2 ^ 32| ≤ 1 / 50 := by
  have hh : |(h.z : ℝ)| ≤ 16777216 := absN h
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 32), div_le_iff₀ (by positivity)]
  exact (mul_le_mul Real.pi_lt_d2.le hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
theorem z_zz : (TM.zz.z : ℝ) = 0 := by have : TM.zz.z = 0 := by decide
                                       rw [this]; simp
theorem z_0 {n : ℕ} (h) : ((⟨0, h⟩ : I64 n).z : ℝ) = 0 := by have : (⟨0, h⟩ : I64 n).z = 0 := by show (0 : Int64).toInt = 0; decide
                                                             rw [this]; simp

variable {t : Fin 4 → ℝ}
theorem mem_cosI (hC : CosOK) (ht : Cube t) (v : I64 VV) (h : I64 HH) : Mem (cosI v h) t (Real.cos (Real.pi * (v.z + h.z * t 2) / 2 ^ 32)) := by
  unfold cosI
  refine mk6_mem fun _ => ?_
  have := lin1 (ht 2) (absN (sT v)) (cos_t2 (Real.pi * v.z / 2 ^ 32) (Real.pi * h.z / 2 ^ 32 * t 2)) (cT_near hC v) (sT_near hC v) (hT_near h) (th_le h)
    (shr_nr 40 (((hT h).mul (sT v)).add h40) (by decide) (by rw [z_add, z_mul, Int.cast_add, Int.cast_mul, h40z])) (rT_le h)
  rw [show Real.pi * (v.z + h.z * t 2) / 2 ^ 32 = Real.pi * v.z / 2 ^ 32 + Real.pi * h.z / 2 ^ 32 * t 2 by ring, z_sub, Int.cast_sub, z_zz, z_0]
  refine le_trans (le_of_eq ?_) this; congr 1; ring
theorem mem_sinI (hC : CosOK) (ht : Cube t) (v : I64 VV) (h : I64 HH) : Mem (sinI v h) t (Real.sin (Real.pi * (v.z + h.z * t 2) / 2 ^ 32)) := by
  unfold sinI
  refine mk6_mem fun _ => ?_
  have c := cT_near hC v
  have r := shr_nr 40 (((hT h).mul (cT v)).add h40) (by decide) (b := (hT h).z * (cT v).z) (by rw [z_add, z_mul, Int.cast_add, Int.cast_mul, h40z])
  have := lin1 (B := -Real.cos (Real.pi * v.z / 2 ^ 32)) (M := -(cT v).z) (l := -((shr 40 (((hT h).mul (cT v)).add h40) (by decide)).z : ℝ)) (ht 2) (by rw [abs_neg]; exact absN (cT v))
    (by rw [mul_neg, sub_neg_eq_add]; exact sin_t2 (Real.pi * v.z / 2 ^ 32) (Real.pi * h.z / 2 ^ 32 * t 2)) (sT_near hC v)
    (by rw [← abs_neg]; refine le_trans (le_of_eq ?_) c; congr 1; ring) (hT_near h) (th_le h) (by rw [← abs_neg]; refine le_trans (le_of_eq ?_) r; congr 1; ring) (rT_le h)
  rw [show Real.pi * (v.z + h.z * t 2) / 2 ^ 32 = Real.pi * v.z / 2 ^ 32 + Real.pi * h.z / 2 ^ 32 * t 2 by ring, z_zz]
  refine le_trans (le_of_eq ?_) this; congr 1; ring

/-! ## The angle, the coordinates -/
theorem mem_psiI (ht : Cube t) (v : I64 VV) (h : I64 HH) : Mem (psiI v h) t (Real.pi * (v.z + h.z * t 2) / 2 ^ 32) := by
  unfold psiI
  refine mk6_mem fun _ => ?_
  have o : ((⟨34359738368, by decide⟩ : I64 34359738368).z : ℝ) = 2 ^ 36 / 2 := by
    have : (⟨34359738368, by decide⟩ : I64 34359738368).z = 34359738368 := by decide
    rw [this]; norm_num
  have p : (PI30.z : ℝ) = 3373259426 := by rw [zPI]; norm_num
  have a := shr_nr 36 ((v.mul PI30).add (⟨34359738368, by decide⟩ : I64 34359738368)) (by decide) (b := v.z * 3373259426) (by rw [z_add, z_mul, Int.cast_add, Int.cast_mul, o, p])
  have b := shr_nr 36 ((h.mul PI30).add (⟨34359738368, by decide⟩ : I64 34359738368)) (by decide) (b := h.z * 3373259426) (by rw [z_add, z_mul, Int.cast_add, Int.cast_mul, o, p])
  have hv : |(v.z : ℝ)| ≤ 1073741824 := absN v
  have hh : |(h.z : ℝ)| ≤ 16777216 := absN h
  have pv := (pi_mul v.z).trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  have ph := (pi_mul h.z).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  have t2 := ht 2
  have m : ∀ {x b : ℝ}, |x| ≤ b → |x * t 2| ≤ b := fun h => by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) t2).trans h
  have o2 : ((⟨2, by decide⟩ : I64 2).z : ℝ) = 2 := by have : (⟨2, by decide⟩ : I64 2).z = 2 := by decide
                                                       rw [this]; norm_num
  rw [z_zz, o2]
  have b := abs_le.1 (m b); have ph := abs_le.1 (m ph); have a := abs_le.1 a; have pv := abs_le.1 pv
  norm_num at a b pv ph
  rw [abs_le]; constructor <;> norm_num <;> linarith [a.1, a.2, b.1, b.2, pv.1, pv.2, ph.1, ph.2]

theorem r6_near (x : I64 ZZ) : |(x.z : ℝ) / 2 ^ 6 - (r6 x).z| ≤ 1 / 2 := by
  refine shr_nr 6 (x.add (⟨32, by decide⟩ : I64 32)) (by decide) ?_
  have : (⟨32, by decide⟩ : I64 32).z = 32 := by decide
  rw [z_add, this]; push_cast; norm_num
theorem co_near {s : ℝ} (hs : |s| ≤ 1) (c h : I64 ZZ) : |2 ^ 26 * ((c.z + h.z * s) / 2 ^ 32) - ((r6 c).z + (r6 h).z * s)| ≤ 1 := by
  have a := r6_near c; have b := r6_near h
  have b' : |((h.z : ℝ) / 2 ^ 6 - (r6 h).z) * s| ≤ 1 / 2 := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hs).trans b
  have := (abs_add_le _ _).trans (add_le_add a b')
  refine le_trans (le_of_eq ?_) (this.trans (by norm_num)); congr 1; ring
theorem z_1 : ((⟨1, by decide⟩ : I64 1).z : ℝ) = 1 := by have : (⟨1, by decide⟩ : I64 1).z = 1 := by decide
                                                         rw [this]; norm_num
theorem mem_zI (ht : Cube t) (c h : I64 ZZ) : Mem (zI c h) t ((c.z + h.z * t 3) / 2 ^ 32) := by
  unfold zI
  refine mk6_mem fun _ => ?_
  rw [z_zz, z_1]; refine le_trans (le_of_eq ?_) (co_near (ht 3) c h); congr 1; ring
theorem mem_xI (ht : Cube t) (k : Fin 4) (c h : I64 ZZ) : Mem (xI k c h) t ((c.z + h.z * t k) / 2 ^ 32) := by
  unfold xI
  refine mk6_mem fun _ => ?_
  rw [z_1]; refine le_trans (le_of_eq ?_) (co_near (ht k) c h); congr 1
  fin_cases k <;> simp [z_0] 

/-! ## The point -/
theorem sq3_near : |1 / √3 - 1239850262 / 2 ^ 31| ≤ 1 / 2 ^ 31 := by
  have p : (0 : ℝ) < √3 := by positivity
  have a : (17320508075 : ℝ) / 10 ^ 10 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have b : √3 ≤ (17320508076 : ℝ) / 10 ^ 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [abs_le]; constructor
  · have : (1239850261 : ℝ) / 2 ^ 31 ≤ 1 / √3 := by rw [le_div_iff₀ p]; norm_num at b ⊢; linarith
    norm_num at this ⊢; linarith
  · have : 1 / √3 ≤ (1239850263 : ℝ) / 2 ^ 31 := by rw [div_le_iff₀ p]; norm_num at a ⊢; linarith
    norm_num at this ⊢; linarith
theorem Mem.wid {T : TM} {f g : ℝ} (h : Mem T t f) (hg : |2 ^ 26 * g - 2 ^ 26 * f| ≤ 1) : Mem T.wid t g := by
  unfold TM.wid
  refine mk6_mem fun ho => ?_
  have h := h ho
  rw [z_add, Int.cast_add, z_1]
  have := (abs_add_le _ _).trans (add_le_add h hg)
  refine le_trans (le_of_eq ?_) this; congr 1; unfold ev; ring
theorem Mem.dsq3 (ht : Cube t) {T : TM} {f : ℝ} (h : Mem T t f) (hf : |f| ≤ 32) : Mem T.dsq3 t (f / √3) := by
  unfold TM.dsq3
  refine Mem.wid (h.mulk ht 31 (⟨1239850262, by decide⟩ : I64 2147483648) (by decide)) ?_
  have e : (⟨1239850262, by decide⟩ : I64 2147483648).z = 1239850262 := by decide
  rw [e, show 2 ^ 26 * (f / √3) - 2 ^ 26 * (f * (((1239850262 : ℤ) : ℝ) / 2 ^ 31)) = 2 ^ 26 * (f * (1 / √3 - 1239850262 / 2 ^ 31)) by push_cast; ring, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 26)]
  have := mul_le_mul hf sq3_near (abs_nonneg _) (by norm_num)
  exact (mul_le_mul_of_nonneg_left this (by positivity)).trans (by norm_num)
theorem mem_wI (hC : CosOK) (ht : Cube t) (v : I64 VV) (h : I64 HH) (c k : I64 ZZ) :
    Mem (wI v h c k).1 t (circ ((c.z + k.z * t 3) / 2 ^ 32) (Real.pi * (v.z + h.z * t 2) / 2 ^ 32)).1 ∧ Mem (wI v h c k).2 t (circ ((c.z + k.z * t 3) / 2 ^ 32) (Real.pi * (v.z + h.z * t 2) / 2 ^ 32)).2 := by
  have e : wI v h c k = ((zI c k).mul (cosI v h), ((zI c k).mul (sinI v h)).dsq3) := by unfold wI; rfl
  rw [e]; simp only [circ]
  have h1 := (mem_zI ht c k).mul ht (mem_cosI hC ht v h)
  have h2 := (mem_zI ht c k).mul ht (mem_sinI hC ht v h)
  refine ⟨h1, Mem.dsq3 ht h2 ?_⟩
  have hc : |(c.z : ℝ)| ≤ 17179869184 := absN c
  have hk : |(k.z : ℝ)| ≤ 17179869184 := absN k
  have hk' : |(k.z : ℝ) * t 3| ≤ 17179869184 := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (ht 3)).trans hk
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 32), div_le_iff₀ (by positivity)]
  exact ((abs_add_le _ _).trans (add_le_add hc hk')).trans (by norm_num)

/-! ## With integers -/
theorem mem_bad (f : ℝ) : Mem TM.bad t f := fun h => by cases h
theorem with2_mem {N M : ℕ} {x y : ℤ} {F : I64 N → I64 M → TM} {hN hM} {f : ℝ → ℝ → ℝ} (h : ∀ a b, Mem (F a b) t (f a.z b.z)) : Mem (with2 N M x y F hN hM) t (f x y) := by
  unfold with2; split
  · rename_i k; have := h (ofR x k.1 hN) (ofR y k.2 hM); rwa [z_ofR, z_ofR] at this
  · exact mem_bad _

theorem mem_psiTM (ht : Cube t) (vc hv : ℤ) : Mem (psiTM vc hv) t (Real.pi * (vc + hv * t 2) / 2 ^ 32) :=
  with2_mem (f := fun a b => Real.pi * (a + b * t 2) / 2 ^ 32) (mem_psiI ht)
theorem mem_cosTM (hC : CosOK) (ht : Cube t) (vc hv : ℤ) : Mem (cosTM vc hv) t (Real.cos (Real.pi * (vc + hv * t 2) / 2 ^ 32)) :=
  with2_mem (f := fun a b => Real.cos (Real.pi * (a + b * t 2) / 2 ^ 32)) (mem_cosI hC ht)
theorem mem_sinTM (hC : CosOK) (ht : Cube t) (vc hv : ℤ) : Mem (sinTM vc hv) t (Real.sin (Real.pi * (vc + hv * t 2) / 2 ^ 32)) :=
  with2_mem (f := fun a b => Real.sin (Real.pi * (a + b * t 2) / 2 ^ 32)) (mem_sinI hC ht)
theorem mem_zTM (ht : Cube t) (zc hz : ℤ) : Mem (zTM zc hz) t ((zc + hz * t 3) / 2 ^ 32) :=
  with2_mem (f := fun a b => (a + b * t 3) / 2 ^ 32) (mem_zI ht)
theorem mem_xTM (ht : Cube t) (k : Fin 4) (c h : ℤ) : Mem (xTM k c h) t ((c + h * t k) / 2 ^ 32) :=
  with2_mem (f := fun a b => (a + b * t k) / 2 ^ 32) (mem_xI ht k)
theorem mem_wTM (hC : CosOK) (ht : Cube t) (vc hv zc hz : ℤ) :
    Mem (wTM vc hv zc hz).1 t (circ ((zc + hz * t 3) / 2 ^ 32) (Real.pi * (vc + hv * t 2) / 2 ^ 32)).1 ∧
    Mem (wTM vc hv zc hz).2 t (circ ((zc + hz * t 3) / 2 ^ 32) (Real.pi * (vc + hv * t 2) / 2 ^ 32)).2 := by
  unfold wTM; split
  · rename_i k; have := mem_wI hC ht (ofR vc k.1.1) (ofR hv k.1.2) (ofR zc k.2.1) (ofR hz k.2.2); rwa [z_ofR, z_ofR, z_ofR, z_ofR] at this
  · exact ⟨mem_bad _, mem_bad _⟩
end SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.Pair
#print axioms mem_psiTM
#print axioms mem_cosTM
#print axioms mem_sinTM
#print axioms mem_zTM
#print axioms mem_xTM
#print axioms mem_wTM
