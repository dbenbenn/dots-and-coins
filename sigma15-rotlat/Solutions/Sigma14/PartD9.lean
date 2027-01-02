import Solutions.Sigma14.PartD8
import Mathlib.Analysis.Real.Pi.Bounds
/-!
# The boxes of the machine: constants of a level, and the splitting of the arc
-/
set_option autoImplicit false
namespace SigmaFourteen.PartD
open MeasureTheory Set PartC1 PartC2 Check

noncomputable section
set_option maxRecDepth 20000

/-- half the width of the arc at level `j` -/
def th (j : ℕ) : ℝ := Real.pi / 6 / 2 ^ j
lemma th_pos (j : ℕ) : 0 < th j := by unfold th; have := Real.pi_pos; positivity
lemma th_succ (j : ℕ) : th j = 2 * th (j + 1) := by unfold th; rw [pow_succ]; field_simp

/-- the constants of a radius cell, for one radius `r = ρ r₀` -/
structure RcOK (rc : Rc) (r0 r ρ : ℝ) : Prop where
  hr : r = ρ * r0
  r0p : 0 ≤ r0
  r0b : r0 ≤ 10
  ρp : 9 / 10 ≤ ρ
  ρb : ρ ≤ 21 / 20
  eta : |ρ - 1| ≤ (rc.eta : ℝ) / 2 ^ 40
  h0a : (rc.h0 : ℝ) + 100 ≤ Real.pi / 6 / √3 * 2 ^ 40
  hu : (1 + (rc.eta : ℝ) / 2 ^ 40) * (Real.pi / 6 / √3 * 2 ^ 40) ≤ rc.hu
  etab : (rc.eta : ℝ) / 2 ^ 40 ≤ 1 / 10
  R2 : (r0 + 2 ^ (-(33 : ℤ))) ^ 2 ≤ (rc.R2 : ℝ) / 2 ^ 40

/-- the centre of the box -/
def Ctr (r0 : ℝ) (P Q j : ℕ) (α0 : ℝ) : Prop := nsq (circ r0 α0 - xr P Q) ≤ (3 * ((j : ℝ) + 1) / 2 ^ 40) ^ 2

def lhu (rc : Rc) (j : ℕ) : ℕ := rc.hu / 2 ^ j + 1
def lhw (rc : Rc) (j : ℕ) : ℕ := rc.eta + TH2 / 2 ^ (2 * j) + 1
def lh0 (rc : Rc) (j : ℕ) : ℕ := rc.h0 / 2 ^ j
def lqd (rc : Rc) (j : ℕ) : ℕ := rc.R2 * (3 * (lhu rc j * lhu rc j) + lhw rc j * lhw rc j) / 2 ^ 31 + 1
def ldu (rc : Rc) (j : ℕ) : ℕ := lhu rc j - lh0 rc j + lh0 rc j * (TH2 / 2 ^ (2 * j)) / 2 ^ 41 + 1

lemma lev_eq (rc : Rc) (j : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ) : lev rc j k = k (lhu rc j) (lhw rc j) (lh0 rc j) (lqd rc j) := by
  cases rc
  simp only [lhu, lhw, lh0, lqd, ← shrE]
  rfl

lemma nsq_circ (r α : ℝ) : nsq (circ r α) = r ^ 2 := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [nsq, circ]
  have : 3 * (r * Real.sin α / √3) ^ 2 = (r * Real.sin α) ^ 2 := by rw [div_pow, h3]; ring
  rw [this]; linear_combination r ^ 2 * Real.cos_sq_add_sin_sq α

/-- triangle inequality -/
lemma nsq_tri {a b : PQ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : nsq a ≤ s ^ 2) (hb : nsq b ≤ t ^ 2) : nsq (a + b) ≤ (s + t) ^ 2 := by
  have h := (abs_le.1 (ip_abs_le hs ht ha hb)).2
  have e : nsq (a + b) = nsq a + nsq b + 2 * ip a b := by simp only [nsq, ip, Prod.fst_add, Prod.snd_add]; ring
  rw [e]; nlinarith

lemma nsq_neg' (a : PQ) : nsq (-a) = nsq a := by simp [nsq]

variable {rc : Rc} {r0 r ρ α0 : ℝ} {P Q j : ℕ}

lemma Ctr.eps (hj : j ≤ 25) : 3 * ((j : ℝ) + 1) / 2 ^ 40 ≤ 78 / 2 ^ 40 := by
  have : (j : ℝ) ≤ 25 := by exact_mod_cast hj
  gcongr; linarith

lemma Ctr.nsq_le (h : Ctr r0 P Q j α0) (h0 : 0 ≤ r0) (hj : j ≤ 25) : nsq (xr P Q) ≤ (r0 + 2 ^ (-(33 : ℤ))) ^ 2 := by
  have e : xr P Q = circ r0 α0 + -(circ r0 α0 - xr P Q) := by abel
  rw [e]
  refine nsq_tri h0 (by positivity) (nsq_circ _ _).le ?_
  rw [nsq_neg']
  refine h.trans (pow_le_pow_left₀ (by positivity) ((Ctr.eps hj).trans (by norm_num)) 2)

lemma TH2_ge : (Real.pi / 6) ^ 2 / 2 * 2 ^ 40 ≤ (TH2 : ℝ) := by
  have h := Real.pi_lt_d20
  have h0 := Real.pi_pos
  have : Real.pi ^ 2 ≤ 3.14159265358979323847 ^ 2 := by gcongr
  have e : ((TH2 : ℕ) : ℝ) = 150718677786 := by unfold TH2; norm_num
  rw [e]; norm_num at this ⊢; linarith

lemma floor_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have := (Nat.lt_div_mul_add (a := a) hb).le
  have : a ≤ (a / b + 1) * b := by linarith
  exact_mod_cast this

lemma sq_th (j : ℕ) : th j ^ 2 / 2 * 2 ^ 40 ≤ (TH2 : ℝ) / 2 ^ (2 * j) := by
  have := TH2_ge
  have e : th j ^ 2 / 2 * 2 ^ 40 = (Real.pi / 6) ^ 2 / 2 * 2 ^ 40 / 2 ^ (2 * j) := by unfold th; rw [pow_mul']; field_simp
  rw [e]; gcongr

set_option maxHeartbeats 1000000 in
/-- the constants of the level describe the box -/
lemma bx_ok (h : RcOK rc r0 r ρ) (hc : Ctr r0 P Q j α0) (hj : j ≤ 25) :
    Bx P Q (lhu rc j) (lhw rc j) (lh0 rc j) (ldu rc j) (lqd rc j) r α0 (th j) ρ := by
  have hθ := th_pos j
  have h3 : (0 : ℝ) < √3 := by positivity
  have ρ0 : 0 < ρ := by linarith [h.ρp]
  have he := abs_le.1 h.eta
  set η := (rc.eta : ℝ) / 2 ^ 40 with hη
  have η0 : 0 ≤ η := by positivity
  set k := Real.pi / 6 / √3 * 2 ^ 40 with hk
  have pj : (0 : ℝ) < 2 ^ j := by positivity
  -- half widths
  have tk : th j / √3 * 2 ^ 40 = k / 2 ^ j := by rw [hk, th]; field_simp
  have hu1 : (1 + η) * (th j / √3 * 2 ^ 40) ≤ (lhu rc j : ℝ) := by
    have := floor_ge rc.hu (2 ^ j) (by positivity)
    rw [tk]
    refine le_trans ?_ (this.trans (le_of_eq rfl))
    push_cast
    rw [← mul_div_assoc]; gcongr; exact h.hu
  have T1 : th j ^ 2 / 2 * 2 ^ 40 ≤ ((TH2 / 2 ^ (2 * j) + 1 : ℕ) : ℝ) := by
    refine (sq_th j).trans ?_
    have := floor_ge TH2 (2 ^ (2 * j)) (by positivity)
    push_cast at this ⊢; exact this
  have hw1 : η * 2 ^ 40 + th j ^ 2 / 2 * 2 ^ 40 ≤ (lhw rc j : ℝ) := by
    have : ((lhw rc j : ℕ) : ℝ) = rc.eta + ((TH2 / 2 ^ (2 * j) + 1 : ℕ) : ℝ) := by unfold lhw; push_cast; ring
    rw [this, hη]
    have : (rc.eta : ℝ) / 2 ^ 40 * 2 ^ 40 = rc.eta := by field_simp
    linarith
  have hh0 : (lh0 rc j : ℝ) + 100 / 2 ^ j ≤ th j / √3 * 2 ^ 40 := by
    have : ((rc.h0 / 2 ^ j : ℕ) : ℝ) ≤ rc.h0 / ((2 ^ j : ℕ) : ℝ) := Nat.cast_div_le
    rw [tk]; unfold lh0
    calc _ ≤ (rc.h0 : ℝ) / 2 ^ j + 100 / 2 ^ j := by push_cast at this; linarith
      _ = (rc.h0 + 100) / 2 ^ j := by ring
      _ ≤ _ := by gcongr; exact h.h0a
  have th1 : th j ≤ 53 / 100 := by
    unfold th
    have := Real.pi_lt_d2
    calc _ ≤ Real.pi / 6 := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ _ := by norm_num at this ⊢; linarith
  refine ⟨hθ, ⟨ρ * (3 * ((j : ℝ) + 1) / 2 ^ 40), by positivity, ?_, fun φ _ => dec_circ h.hr (by positivity) ρ0.le hc⟩, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ 21 / 20 * (78 / 2 ^ 40 : ℝ) := mul_le_mul h.ρb (Ctr.eps hj) (by positivity) (by norm_num)
      _ ≤ _ := by norm_num
  · intro φ hφ
    rw [abs_div, abs_mul, abs_of_pos ρ0, abs_of_pos h3, div_le_div_iff₀ h3 (by positivity)]
    have s1 : |Real.sin φ| ≤ th j := (Real.abs_sin_le_abs).trans hφ
    have : ρ * |Real.sin φ| ≤ (1 + η) * th j := mul_le_mul (by linarith) s1 (abs_nonneg _) (by linarith)
    have e : (1 + η) * (th j / √3 * 2 ^ 40) * √3 = (1 + η) * th j * 2 ^ 40 := by field_simp
    calc _ ≤ (1 + η) * th j * 2 ^ 40 := by gcongr
      _ = _ := e.symm
      _ ≤ _ := by gcongr
  · intro φ hφ
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hw1
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have c1 := Real.cos_le_one φ
    have c2 := Real.one_sub_sq_div_two_le_cos (x := φ)
    have c3 : φ ^ 2 ≤ th j ^ 2 := sq_mono_abs hφ
    have c0 : 0 ≤ Real.cos φ := by nlinarith
    rw [abs_le]; constructor
    · nlinarith
    · nlinarith
  · intro φ hφ
    -- by oddness φ ≥ 0
    have main : ∀ φ : ℝ, 0 ≤ φ → φ ≤ th j → |ρ * Real.sin φ / √3 - (lh0 rc j : ℝ) / 2 ^ 40 * (φ / th j)| ≤ (ldu rc j : ℝ) / 2 ^ 40 := by
      intro φ p0 p1
      set τ := φ / th j with hτ
      have t0 : 0 ≤ τ := by positivity
      have t1 : τ ≤ 1 := (div_le_one hθ).2 p1
      have eφ : φ = τ * th j := by rw [hτ]; field_simp
      set H := (lh0 rc j : ℝ) with hH
      have H0 : 0 ≤ H := by positivity
      set K := th j / √3 * 2 ^ 40 with hK
      have K0 : 0 < K := by positivity
      have d1 : (lhu rc j : ℝ) - H ≤ ((lhu rc j - lh0 rc j : ℕ) : ℝ) := sub_cast_ge _ _
      have d2 : (ldu rc j : ℝ) = ((lhu rc j - lh0 rc j : ℕ) : ℝ) + ((lh0 rc j * (TH2 / 2 ^ (2 * j)) / 2 ^ 41 + 1 : ℕ) : ℝ) := by unfold ldu; push_cast; ring
      have d3 : H * ((TH2 / 2 ^ (2 * j) : ℕ) : ℝ) / 2 ^ 41 ≤ ((lh0 rc j * (TH2 / 2 ^ (2 * j)) / 2 ^ 41 + 1 : ℕ) : ℝ) := by
        have := floor_ge (lh0 rc j * (TH2 / 2 ^ (2 * j))) (2 ^ 41) (by positivity)
        refine le_trans (le_of_eq ?_) this
        rw [hH, Nat.cast_mul]; norm_num
      have d30 : (0 : ℝ) ≤ ((lh0 rc j * (TH2 / 2 ^ (2 * j)) / 2 ^ 41 + 1 : ℕ) : ℝ) := by positivity
      have s1 : Real.sin φ ≤ φ := Real.sin_le p0
      have s0 : φ - φ ^ 3 / 6 ≤ Real.sin φ := by
        have := Real.sin_ge_sub_cube p0
        linarith
      have e1 : ρ * φ / √3 * 2 ^ 40 = ρ * K * τ := by rw [eφ, hK]; field_simp
      rw [abs_le]
      have scale : ∀ a : ℝ, a * 2 ^ 40 ≤ (ldu rc j : ℝ) → a ≤ (ldu rc j : ℝ) / 2 ^ 40 := fun a ha => (le_div_iff₀ (by positivity)).2 ha
      constructor
      · rw [neg_le]
        refine scale _ ?_
        have low : ρ * K * τ * (1 - th j ^ 2 / 6) ≤ ρ * Real.sin φ / √3 * 2 ^ 40 := by
          have : ρ * K * τ * (1 - th j ^ 2 / 6) ≤ ρ * (φ - φ ^ 3 / 6) / √3 * 2 ^ 40 := by
            have e2 : ρ * (φ - φ ^ 3 / 6) / √3 * 2 ^ 40 = ρ * K * τ * (1 - φ ^ 2 / 6) := by rw [← e1]; ring
            rw [e2]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : φ ^ 2 ≤ th j ^ 2 := pow_le_pow_left₀ p0 p1 2
            linarith
          refine this.trans ?_
          gcongr
        have e3 : -(ρ * Real.sin φ / √3 - H / 2 ^ 40 * τ) * 2 ^ 40 = H * τ - ρ * Real.sin φ / √3 * 2 ^ 40 := by ring
        rw [e3]
        -- the coefficient of τ
        set θ2 := th j ^ 2 with hθ2
        have θ20 : 0 ≤ θ2 := sq_nonneg _
        have θ21 : θ2 ≤ 3 / 10 := by rw [hθ2]; nlinarith
        have c1 : (1 - η) * (H + 100 / 2 ^ j) * (1 - θ2 / 6) ≤ ρ * K * (1 - θ2 / 6) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact mul_le_mul (by linarith) hh0 (by positivity) ρ0.le
        have slack : H / 2 ^ 41 ≤ (1 - η) * (100 / 2 ^ j) * (1 - θ2 / 6) := by
          have hH1 : H ≤ 2 ^ 40 / 2 ^ j := by
            have : H ≤ k / 2 ^ j := by rw [← tk]; have : (0 : ℝ) < 100 / 2 ^ j := by positivity
                                       linarith
            refine this.trans ?_
            gcongr
            rw [hk]
            have h31 : 1 ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
            have := Real.pi_lt_d2
            have : Real.pi / 6 / √3 ≤ 1 := by
              rw [div_le_one h3]; norm_num at this ⊢; linarith
            nlinarith
          have h1 : H / 2 ^ 41 ≤ 1 / 2 ^ j := by
            have e6 : ∀ y : ℝ, (2 : ℝ) ^ 40 / y / 2 ^ 41 = 1 / y / 2 := fun y => by ring
            refine (div_le_div_of_nonneg_right hH1 (by positivity)).trans ?_
            rw [e6]; exact half_le_self (by positivity)
          have h2 : (9 / 10) * (100 / 2 ^ j) * (9 / 10) ≤ (1 - η) * (100 / 2 ^ j) * (1 - θ2 / 6) := by
            have he1 : η ≤ 1 / 10 := h.etab
            have : (0 : ℝ) < 100 / 2 ^ j := by positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) this.le) (by linarith) (by norm_num) (mul_nonneg (by linarith) this.le)
          have h4 : (9 / 10 : ℝ) * (100 / 2 ^ j) * (9 / 10) = 81 * (1 / 2 ^ j) := by ring
          have h5 : (0 : ℝ) < 1 / 2 ^ j := by positivity
          linarith
        have d4 : H * (θ2 / 4) - H / 2 ^ 41 ≤ ((lh0 rc j * (TH2 / 2 ^ (2 * j)) / 2 ^ 41 + 1 : ℕ) : ℝ) := by
          refine le_trans ?_ d3
          have : θ2 / 2 * 2 ^ 40 - 1 ≤ ((TH2 / 2 ^ (2 * j) : ℕ) : ℝ) := by push_cast at T1 ⊢; linarith
          calc _ = H * (θ2 / 2 * 2 ^ 40 - 1) / 2 ^ 41 := by ring
            _ ≤ _ := by gcongr
        have hl : η * H ≤ (lhu rc j : ℝ) - H := by
          have : (1 + η) * H ≤ (1 + η) * K := by
            have : (0 : ℝ) < 100 / 2 ^ j := by positivity
            exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          linarith
        have top : H - ρ * K * (1 - θ2 / 6) ≤ ldu rc j := by
          rw [d2]
          have : H * (θ2 / 6) ≤ H * (θ2 / 4) := by gcongr; norm_num
          have : 0 ≤ η * (H * (θ2 / 6)) := by positivity
          have e5 : (1 - η) * (H + 100 / 2 ^ j) * (1 - θ2 / 6) = H - η * H - H * (θ2 / 6) + η * (H * (θ2 / 6)) + (1 - η) * (100 / 2 ^ j) * (1 - θ2 / 6) := by ring
          linarith
        have l0 : (0 : ℝ) ≤ ldu rc j := by positivity
        calc _ ≤ H * τ - ρ * K * τ * (1 - θ2 / 6) := by linarith
          _ = τ * (H - ρ * K * (1 - θ2 / 6)) := by ring
          _ ≤ τ * ldu rc j := mul_le_mul_of_nonneg_left top t0
          _ ≤ _ := mul_le_of_le_one_left l0 t1
      · refine scale _ ?_
        have up : ρ * Real.sin φ / √3 * 2 ^ 40 ≤ ρ * K * τ := by rw [← e1]; gcongr
        have : ρ * K ≤ lhu rc j := le_trans (mul_le_mul_of_nonneg_right (by linarith) K0.le) hu1
        have l1 : 0 ≤ (lhu rc j : ℝ) - H := by
          have : (0 : ℝ) < 100 / 2 ^ j := by positivity
          have : 0 ≤ η * K := by positivity
          linarith
        calc _ = ρ * Real.sin φ / √3 * 2 ^ 40 - H * τ := by ring
          _ ≤ τ * (lhu rc j - H) := by nlinarith
          _ ≤ lhu rc j - H := mul_le_of_le_one_left l1 t1
          _ ≤ _ := by rw [d2]; linarith
    have hφ' := abs_le.1 hφ
    rcases le_total 0 φ with p | p
    · exact main φ p hφ'.2
    · have := main (-φ) (by linarith) (by linarith)
      rw [Real.sin_neg, ← abs_neg] at this
      refine le_trans (le_of_eq ?_) this
      congr 1; ring
  · have h1 := hc.nsq_le h.r0p hj
    have h2 := h1.trans h.R2
    have h4 := floor_ge (rc.R2 * (3 * (lhu rc j * lhu rc j) + lhw rc j * lhw rc j)) (2 ^ 31) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ h4
    have : (0 : ℝ) ≤ 3 * ((lhu rc j : ℝ) / 2 ^ 40) ^ 2 + ((lhw rc j : ℝ) / 2 ^ 40) ^ 2 := by positivity
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 this) (by positivity)).trans (le_of_eq ?_)
    push_cast; ring

end
end SigmaFourteen.PartD
