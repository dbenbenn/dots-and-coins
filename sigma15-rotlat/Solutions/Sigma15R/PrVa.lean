import Solutions.Sigma15R.PrVp
import Solutions.Sigma15R.PrO
import Solutions.Sigma15R.PrQ
import Solutions.Sigma15R.PrU
/-! # Pairs: the forms of the boxes of several kinds hold the point, and the check of one box (helpers of `PrV.lean`) -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Pair
open MeasureTheory TM SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen
open SigmaFifteen.FarR.OneB (I64)

variable {t : Fin 4 → ℝ}

/-! ### Exchange of two variables, quarter turns, constants -/
def sw (t : Fin 4 → ℝ) : Fin 4 → ℝ := ![t 0, t 2, t 1, t 3]
theorem cube_sw (ht : Cube t) : Cube (sw t) := by
  intro i; fin_cases i
  · exact ht 0
  · exact ht 2
  · exact ht 1
  · exact ht 3
theorem mem_sw12 {T : TM} {f : ℝ} (h : Mem T (sw t) f) : Mem T.sw12 t f := fun ho => by
  have := h ho
  have e : ev T.sw12 t = ev T (sw t) := by unfold ev TM.sw12 sw; simp; ring
  rw [e]; exact this
theorem mem_cos1 (hC : OneB.Sm.CosOK) (ht : Cube t) (c h : ℤ) : Mem (cosTM c h).sw12 t (Real.cos (Real.pi * (c + h * t 1) / 2 ^ 32)) :=
  mem_sw12 (mem_cosTM hC (cube_sw ht) c h)
theorem mem_sin1 (hC : OneB.Sm.CosOK) (ht : Cube t) (c h : ℤ) : Mem (sinTM c h).sw12 t (Real.sin (Real.pi * (c + h * t 1) / 2 ^ 32)) :=
  mem_sw12 (mem_sinTM hC (cube_sw ht) c h)

theorem rotQ_mem {C S : TM} {a : ℝ} (hC : Mem C t (Real.cos a)) (hS : Mem S t (Real.sin a)) (q : ℕ) :
    Mem (rotQ q C S).1 t (Real.cos (a + q * (Real.pi / 2))) ∧ Mem (rotQ q C S).2 t (Real.sin (a + q * (Real.pi / 2))) := by
  have e : (q : ℝ) = 4 * ((q / 4 : ℕ) : ℝ) + ((q % 4 : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod q 4).symm
  have e2 : a + q * (Real.pi / 2) = (a + ((q % 4 : ℕ) : ℝ) * (Real.pi / 2)) + ((q / 4 : ℕ) : ℝ) * (2 * Real.pi) := by rw [e]; ring
  rw [e2, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hq : q % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold rotQ
  generalize q % 4 = r at hq
  interval_cases r
  · simpa using ⟨hC, hS⟩
  · refine ⟨hS.neg.to ?_, hC.to ?_⟩
    · rw [Nat.cast_one, one_mul, Real.cos_add_pi_div_two]
    · rw [Nat.cast_one, one_mul, Real.sin_add_pi_div_two]
  · have k : a + ((2 : ℕ) : ℝ) * (Real.pi / 2) = a + Real.pi := by push_cast; ring
    rw [k, Real.cos_add_pi, Real.sin_add_pi]; exact ⟨hC.neg, hS.neg⟩
  · have k : a + ((3 : ℕ) : ℝ) * (Real.pi / 2) = (a + Real.pi / 2) + Real.pi := by push_cast; ring
    rw [k, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_neg]; exact ⟨hS, hC.neg⟩

theorem mem_cstQ (k : ℤ) : Mem (cstQ k) t ((k : ℝ) / 2 ^ 28) := by
  unfold cstQ
  split
  · refine mk6_mem fun _ => ?_
    rw [z_ofR, z_zz, z_1]
    have := fdiv_bd k (show (0 : ℤ) < 4 by norm_num)
    refine le_trans (le_of_eq ?_) this
    congr 1; push_cast; ring
  · exact mem_bad _

/-- a coordinate of the cube, units `2^-32` -/
theorem ex_t' {u : ℝ} {c h : ℤ} (hu : |u - c| ≤ h) : ∃ s : ℝ, |s| ≤ 1 ∧ u = c + h * s := by
  have : |u / 2 ^ 32 - (c : ℝ) / 2 ^ 32| ≤ (h : ℝ) / 2 ^ 32 := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 32)]; exact div_le_div_of_nonneg_right hu (by positivity)
  obtain ⟨s, hs, e⟩ := ex_t this
  exact ⟨s, hs, by rwa [div_left_inj' (by positivity)] at e⟩

/-! ### The polar part -/
/-- forms of `ρ`, `cos α`, `sin α / √3` -/
structure PolM (R C1 C2 : TM) (t : Fin 4 → ℝ) (ρ α : ℝ) : Prop where
  hR : Mem R t ρ
  h1 : Mem C1 t (Real.cos α)
  h2 : Mem C2 t (Real.sin α / √3)

theorem PolM.m1 {R C1 C2 : TM} {ρ α : ℝ} (h : PolM R C1 C2 t ρ α) (ht : Cube t) : Mem (R.mul C1) t (circ ρ α).1 := h.hR.mul ht h.h1
theorem PolM.m2 {R C1 C2 : TM} {ρ α : ℝ} (h : PolM R C1 C2 t ρ α) (ht : Cube t) : Mem (R.mul C2) t (circ ρ α).2 :=
  (h.hR.mul ht h.h2).to (by unfold circ; dsimp only; ring)
theorem PolM.sing {R C1 C2 : TM} {ρ α : ℝ} (h : PolM R C1 C2 t ρ α) (hρ : 0 < ρ) (d1 d2 : I64 BB) {p : PQ}
    (hp : p - ((d1.z : ℝ) / 2 ^ 26, (d2.z : ℝ) / 2 ^ 26) = circ ρ α) : SOK (some ⟨(d1, d2), R, C1, C2⟩) t p := by
  intro S hS
  cases hS
  have e : p - dP ⟨(d1, d2), R, C1, C2⟩ = circ ρ α := hp
  refine ⟨ρ⁻¹, inv_pos.2 hρ, ?_, ?_, ?_⟩ <;> rw [e]
  · exact h.hR.to (by rw [nsq_circ']; field_simp)
  · exact h.h1.to (by unfold circ; dsimp only; field_simp)
  · exact h.h2.to (by unfold circ; dsimp only; field_simp)

theorem ang_eq (u : ℝ) (q : ℕ) : Real.pi * (u / 2 ^ 32 + q / 2) = Real.pi * u / 2 ^ 32 + q * (Real.pi / 2) := by ring
theorem abs_sin_32 (a : ℝ) : |Real.sin a| ≤ 32 := (Real.abs_sin_le_one a).trans (by norm_num)

theorem polM_of {R C S : TM} {ρ u : ℝ} {q : ℕ} (ht : Cube t) (hR : Mem R t ρ) (h1 : Mem C t (Real.cos (Real.pi * u / 2 ^ 32 + q * (Real.pi / 2))))
    (h2 : Mem S t (Real.sin (Real.pi * u / 2 ^ 32 + q * (Real.pi / 2)))) : PolM R C S.dsq3 t ρ (Real.pi * (u / 2 ^ 32 + q / 2)) := by
  rw [ang_eq]
  exact ⟨hR, h1, Pair.Mem.dsq3 ht h2 (abs_sin_32 _)⟩
theorem polF_eq (b : Bv) (q : ℕ) : polF b q = (xTM 0 b.c0 b.h0, (rotQ q (cosTM b.c1 b.h1).sw12 (sinTM b.c1 b.h1).sw12).1, (rotQ q (cosTM b.c1 b.h1).sw12 (sinTM b.c1 b.h1).sw12).2.dsq3) := by
  exact Eq.refl (polF b q)
/-- (the kernel must not compare projections of the triple with those of `rotQ`) -/
theorem PolM.trip {R C S : TM} {ρ α : ℝ} {P : TM × TM × TM} (e : P = (R, C, S)) (h : PolM R C S t ρ α) : PolM P.1 P.2.1 P.2.2 t ρ α := by subst e; exact h
/-- the polar part in the variables 0 and 1 -/
theorem polF_mem (hC : OneB.Sm.CosOK) (ht : Cube t) (b : Bv) (q : ℕ) :
    PolM (polF b q).1 (polF b q).2.1 (polF b q).2.2 t ((b.c0 + b.h0 * t 0) / 2 ^ 32) (Real.pi * ((b.c1 + b.h1 * t 1) / 2 ^ 32 + q / 2)) := by
  have r := rotQ_mem (mem_cos1 hC ht b.c1 b.h1) (mem_sin1 hC ht b.c1 b.h1) q
  exact PolM.trip (polF_eq b q) (polM_of ht (mem_xTM ht 0 b.c0 b.h0) r.1 r.2)
/-- the polar part in the variables 3 and 2 -/
theorem polW_mem (hC : OneB.Sm.CosOK) (ht : Cube t) (b : Bv) (q : ℕ) :
    PolM (zTM b.c3 b.h3) (rotQ q (cosTM b.c2 b.h2) (sinTM b.c2 b.h2)).1 (rotQ q (cosTM b.c2 b.h2) (sinTM b.c2 b.h2)).2.dsq3 t
      ((b.c3 + b.h3 * t 3) / 2 ^ 32) (Real.pi * ((b.c2 + b.h2 * t 2) / 2 ^ 32 + q / 2)) := by
  have r := rotQ_mem (mem_cosTM hC ht b.c2 b.h2) (mem_sinTM hC ht b.c2 b.h2) q
  exact polM_of ht (mem_zTM ht b.c3 b.h3) r.1 r.2

/-- the polar coordinates of a point with positive first coordinate -/
theorem circ_arctan {w : PQ} (hw : 0 < w.1) : circ (√(nsq w)) (Real.arctan (√3 * w.2 / w.1)) = w := by
  have s3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s0 : (√3 : ℝ) ≠ 0 := by positivity
  have e : √(nsq w) = w.1 * √(1 + (√3 * w.2 / w.1) ^ 2) := by
    rw [show nsq w = w.1 ^ 2 * (1 + (√3 * w.2 / w.1) ^ 2) by unfold nsq; rw [div_pow, mul_pow, s3]; field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw.le]
  have p : 0 < √(1 + (√3 * w.2 / w.1) ^ 2) := by positivity
  unfold circ
  rw [Real.cos_arctan, Real.sin_arctan, e]
  ext <;> dsimp only <;> field_simp

/-! ### The skips -/
/-- a box that `outS` skips has no point in the region -/
theorem outS_false (ht : Cube t) {S : Sing} {a1 b1 a2 b2 : ℤ} (h : outS S a1 b1 a2 b2 = true) {ρ c1 c2 p1 p2 : ℝ} (hρ : 0 < ρ)
    (hN : Mem S.N t ρ) (h1 : Mem S.C1 t c1) (h2 : Mem S.C2 t c2) (e1 : p1 = ρ * c1) (e2 : p2 = ρ * c2)
    (k1 : (a1 : ℝ) / 2 ^ 32 ≤ p1) (k2 : p1 ≤ (b1 : ℝ) / 2 ^ 32) (k3 : (a2 : ℝ) / 2 ^ 32 ≤ p2) (k4 : p2 ≤ (b2 : ℝ) / 2 ^ 32) : False := by
  have one : ∀ {C : TM} {c p : ℝ} {a b : ℤ}, Mem C t c → p = ρ * c → (a : ℝ) / 2 ^ 32 ≤ p → p ≤ (b : ℝ) / 2 ^ 32 →
      ((S.N.mul C).ok = true → ¬ (64 * (S.N.mul C).hi.z < a) ∧ ¬ (b < 64 * (S.N.mul C).lo.z)) ∧
      (C.ok = true → ¬ (C.hi.z < 0 ∧ 0 ≤ a) ∧ ¬ (0 < C.lo.z ∧ b ≤ 0)) := by
    intro C c p a b hc e ha hb
    rw [div_le_iff₀ (by positivity)] at ha
    rw [le_div_iff₀ (by positivity)] at hb
    refine ⟨fun ho => ?_, fun ho => ?_⟩
    · have m := hN.mul ht hc
      rw [← e] at m
      have u := m.le_hi ht ho; have l := m.lo_le ht ho
      constructor
      · intro k; have k : (64 : ℝ) * ((S.N.mul C).hi.z : ℝ) < a := by exact_mod_cast k
        linarith
      · intro k; have k : (b : ℝ) < 64 * ((S.N.mul C).lo.z : ℝ) := by exact_mod_cast k
        linarith
    · have u := hc.le_hi ht ho; have l := hc.lo_le ht ho
      constructor
      · rintro ⟨k, k'⟩
        have k : (C.hi.z : ℝ) < 0 := by exact_mod_cast k
        have k' : (0 : ℝ) ≤ a := by exact_mod_cast k'
        have : c < 0 := by linarith
        have := mul_neg_of_pos_of_neg hρ this
        linarith
      · rintro ⟨k, k'⟩
        have k : (0 : ℝ) < C.lo.z := by exact_mod_cast k
        have k' : (b : ℝ) ≤ 0 := by exact_mod_cast k'
        have : 0 < c := by linarith
        have := mul_pos hρ this
        linarith
  obtain ⟨x1, x2⟩ := one h1 e1 k1 k2
  obtain ⟨y1, y2⟩ := one h2 e2 k3 k4
  unfold outS at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((⟨o, h⟩ | ⟨o, h⟩) | ⟨o, h⟩) | ⟨o, h⟩
  · exact h.elim (x1 o).1 (x1 o).2
  · exact h.elim (y1 o).1 (y1 o).2
  · exact h.elim (x2 o).1 (x2 o).2
  · exact h.elim (y2 o).1 (y2 o).2

/-- at `p = d` nothing is skipped if the region contains `0` in its interior -/
theorem outS_false0 (ht : Cube t) {S : Sing} {a1 b1 a2 b2 : ℤ} (h : outS S a1 b1 a2 b2 = true) {c1 c2 : ℝ}
    (hN : Mem S.N t 0) (h1 : Mem S.C1 t c1) (h2 : Mem S.C2 t c2) (k1 : a1 < 0) (k2 : 0 < b1) (k3 : a2 < 0) (k4 : 0 < b2) : False := by
  have one : ∀ {C : TM} {c : ℝ}, Mem C t c → (S.N.mul C).ok = true → 0 ≤ (S.N.mul C).hi.z ∧ (S.N.mul C).lo.z ≤ 0 := by
    intro C c hc ho
    have m := hN.mul ht hc
    rw [zero_mul] at m
    have u := m.le_hi ht ho; have l := m.lo_le ht ho
    rw [mul_zero] at u l
    exact ⟨by exact_mod_cast u, by exact_mod_cast l⟩
  unfold outS at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((⟨o, h⟩ | ⟨o, h⟩) | ⟨o, h⟩) | ⟨o, h⟩
  · have := one h1 o; omega
  · have := one h2 o; omega
  · omega
  · omega

/-- the forms hold the point; with one corner (`sg = true`) the disc of `x - w` is not used -/
structure FmOK (sg : Bool) (f : Fm) (t : Fin 4 → ℝ) (z0 z1 : ℤ) (x w : PQ) (ψ z : ℝ) : Prop where
  x1 : Mem f.X1 t x.1
  x2 : Mem f.X2 t x.2
  w1 : Mem f.W1 t w.1
  w2 : Mem f.W2 t w.2
  hz : Mem f.Z t z
  hp : Mem f.Ps t ψ
  hs : Mem f.S t ((z - z0 / 2 ^ 28) / ((z1 - z0) / 2 ^ 28))
  sX : SOK f.sX t x
  sW : SOK f.sW t w
  sY : sg = false → SOK f.sY t (x - w)

theorem outDom_false (ht : Cube t) {f : Fm} {z0 z1 : ℤ} {x w : PQ} {ψ z : ℝ} {sg : Bool} (h : FmOK sg f t z0 z1 x w ψ z) (ho : outDom f z0 z1 = true)
    (hz0 : (z0 : ℝ) / 2 ^ 28 ≤ z) (hz1 : z ≤ (z1 : ℝ) / 2 ^ 28) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ Real.pi / 6) : False := by
  rw [div_le_iff₀ (by positivity)] at hz0
  rw [le_div_iff₀ (by positivity)] at hz1
  unfold outDom at ho
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ho
  rcases ho with ⟨o, k⟩ | ⟨o, k⟩
  · have u := h.hz.le_hi ht o; have l := h.hz.lo_le ht o
    rcases k with k | k
    · have k : (4 : ℝ) * (f.Z.hi.z : ℝ) < z0 := by exact_mod_cast k
      linarith
    · have k : (z1 : ℝ) < 4 * (f.Z.lo.z : ℝ) := by exact_mod_cast k
      linarith
  · have u := h.hp.le_hi ht o; have l := h.hp.lo_le ht o
    rcases k with k | k
    · have k : (f.Ps.hi.z : ℝ) < 0 := by exact_mod_cast k
      linarith
    · have k : ((35139299 : ℤ) : ℝ) < f.Ps.lo.z := by exact_mod_cast k
      push_cast at k
      linarith [Real.pi_lt_d6]

/-- `cellQ_sound`; with one corner the disc of `x - w` is not used -/
theorem cellQ_sound' {X1 X2 W1 W2 Z : TM} {sX sW sY : Option Sing} {single : Bool} {tol : Float} {c : CellG Pgen X1 X2 W1 W2 Z sX sW sY single}
    (h : cellQ Pgen rules_gen p0_gen X1 X2 W1 W2 Z sX sW sY single tol = some c) (ht : Cube t) {x w : PQ} {z : ℝ}
    (hx1 : Mem X1 t x.1) (hx2 : Mem X2 t x.2) (hw1 : Mem W1 t w.1) (hw2 : Mem W2 t w.2) (hz : Mem Z t z) (hzw : nsq w = z ^ 2)
    (hsX : SOK sX t x) (hsW : SOK sW t w) (hsY : single = false → SOK sY t (x - w)) (hR : c.R.ok = true) :
    (if single then Fp x w else Hs x w) ≤ κ / 6 * (c.R.up t / 2 ^ 8) := by
  cases single
  · exact cellQ_sound h ht hx1 hx2 hw1 hw2 hz hzw hsX hsW (hsY rfl) hR
  · have zz : Mem Z.sqr t (nsq w) := (hz.sqr ht).to hzw.symm
    obtain ⟨x', i1, j1, σ1, ex, nx, kx⟩ := parG_spec ht c.hX hx1 hx2 (fun h => by cases h) hsX
    obtain ⟨w', i2, j2, σ2, ew, nw, kw⟩ := parG_spec ht c.hW hw1 hw2 (fun _ => zz) hsW
    have e := c.hR
    rw [if_pos rfl] at e ⊢
    rw [e] at hR ⊢
    exact cornerG_le ht ex ew nx nw kx kw c.ha hR

/-- **the check of one box**, at a point that the forms hold -/
theorem boxV_core {bp0 bp1 : Pp.BP} {F0 F1 : PQ → ℝ → ℝ} (h0 : PSpec bp0 F0) (h1 : PSpec bp1 F1) {z0 z1 : ℤ} (hz : z0 < z1) {single : Bool} {tol : Float} {b : Bv}
    (hb : boxV Pgen rules_gen p0_gen bp0 bp1 z0 z1 single tol b = true) (ht : Cube t) {x : PQ} {ψ z : ℝ}
    (h : FmOK single (b.fm z0 z1) t z0 z1 x (circ z ψ) ψ z) (hout : b.out (b.fm z0 z1) = true → False)
    (hz0 : (z0 : ℝ) / 2 ^ 28 ≤ z) (hz1 : z ≤ (z1 : ℝ) / 2 ^ 28) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ Real.pi / 6) :
    Gs single x (circ z ψ) ≤ Bes.lin (z0 / 2 ^ 28) (z1 / 2 ^ 28) (F0 x ψ) (F1 x ψ) z := by
  unfold boxV at hb
  simp only [Bool.or_eq_true] at hb
  generalize b.fm z0 z1 = f at *
  rcases hb with (hb | hb) | hb
  · exact (hout hb).elim
  · exact (outDom_false ht h hb hz0 hz1 hψ0 hψ1).elim
  split at hb
  · rename_i T0 T1 e0 e1
    split at hb
    · rename_i c ec
      have a0 := h0 _ _ _ _ t x ψ e0 ht h.x1 h.x2 h.hp
      have a1 := h1 _ _ _ _ t x ψ e1 ht h.x1 h.x2 h.hp
      have mL := a0.add (h.hs.mul ht (a1.sub a0))
      have hR : c.R.ok = true := by unfold geq at hb; simp only [Bool.and_eq_true] at hb; exact hb.1.1.1.2
      have r := cellQ_sound' ec ht h.x1 h.x2 h.w1 h.w2 h.hz (nsq_circ' z ψ) h.sX h.sW h.sY hR
      have g := geq_le hb ht mL
      have e : Bes.lin (z0 / 2 ^ 28) (z1 / 2 ^ 28) (F0 x ψ) (F1 x ψ) z = 32 * (F0 x ψ / 32 + (z - z0 / 2 ^ 28) / ((z1 - z0) / 2 ^ 28) * (F1 x ψ / 32 - F0 x ψ / 32)) := by
        have hd : (z1 : ℝ) - z0 ≠ 0 := by have : (z0 : ℝ) < z1 := by exact_mod_cast hz
                                          linarith
        unfold Bes.lin
        rw [show (z1 : ℝ) / 2 ^ 28 - z0 / 2 ^ 28 = (z1 - z0) / 2 ^ 28 by ring]
        field_simp
        ring
      rw [e]; unfold Gs
      linarith
    · cases hb
  · cases hb
end SigmaFifteen.FarR.Pair
