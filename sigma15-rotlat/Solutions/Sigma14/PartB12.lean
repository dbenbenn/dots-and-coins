import Solutions.Sigma14.PartB5
import Solutions.Sigma14.PartB11
import Mathlib.Algebra.BigOperators.Field
/-! Part B12: the Taylor branch bounds the kernel polynomial. -/
namespace SigmaFourteen.PartB
open Finset

/-- a certified row of the trigonometric table -/
structure TRow (TV : ℕ) (t : ℕ → ℕ → ℤ) (cb sg : ℕ) : Prop where
  tok : TOK TV t
  cb_eq : Nat.land (TV >>> 17920) M128 = cb
  cb_le : cb ≤ 2 ^ 31
  sg_eq : TV >>> 18048 = sg
  acc : ∀ f < 4, ∀ m < 33, |(t f m : ℝ) - 2 ^ 23 * DT m f ((cb:ℝ) / 2 ^ 30 - 1)| ≤ 4
  loc : ∀ m < 33, ∀ d : ℝ, |d| * 2 ^ 30 ≤ lcOf sg → |DT m 4 ((cb:ℝ) / 2 ^ 30 - 1 + d)| ≤ sgOf sg * (m:ℝ) ^ 4

/-- the global bound of the fourth derivative -/
def G4 (m : ℕ) : ℤ := (m:ℤ) ^ 2 * (m ^ 2 - 1) * (m ^ 2 - 4) * (m ^ 2 - 9) / 105

theorem G4_cast (m : ℕ) (hm : m < 33) : (G4 m : ℝ) = (m:ℝ) ^ 2 * (m ^ 2 - 1) * (m ^ 2 - 4) * (m ^ 2 - 9) / 105 := by
  have h : G4 m * 105 = (m:ℤ) ^ 2 * (m ^ 2 - 1) * (m ^ 2 - 4) * (m ^ 2 - 9) := by
    unfold G4; interval_cases m <;> norm_num
  have h' : (G4 m : ℝ) * 105 = (m:ℝ) ^ 2 * (m ^ 2 - 1) * (m ^ 2 - 4) * (m ^ 2 - 9) := by exact_mod_cast h
  rw [← h']; ring

/-- the kernel polynomial of the coefficients `M` -/
noncomputable def ply (M : ℕ → ℤ) (u : ℝ) : ℝ := ∑ m ∈ range 33, (M m : ℝ) * DT m 0 u

theorem ply_le {TV cb sg : ℕ} {t : ℕ → ℕ → ℤ} (hT : TRow TV t cb sg) (M : ℕ → ℤ) {δ K : ℝ} (k4 : ℕ → ℝ)
    (hd1 : |δ| ≤ 2) (hM : ∑ m ∈ range 33, |(M m : ℝ)| ≤ 2 ^ 26) (hk : ∑ m ∈ range 33, |(M m:ℝ)| * k4 m ≤ K)
    (h4 : ∀ m < 33, ∀ s ∈ Set.Icc (0:ℝ) 1, |DT m 4 ((cb:ℝ) / 2 ^ 30 - 1 + s * δ)| ≤ k4 m) :
    2 ^ 23 * ply M ((cb:ℝ) / 2 ^ 30 - 1 + δ) ≤ ip M (t 0) + ip M (t 1) * δ + ip M (t 2) * δ ^ 2 / 2 + ip M (t 3) * δ ^ 3 / 6 + 2 ^ 23 * K * δ ^ 4 / 24 + 2 ^ 31 := by
  have h2 : |δ ^ 2| ≤ 4 := by rw [abs_pow]; nlinarith [abs_nonneg δ]
  have h3 : |δ ^ 3| ≤ 8 := by rw [abs_pow]; calc |δ| ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hd1 3
                                            _ = 8 := by norm_num
  have hδ4 : 0 ≤ δ ^ 4 := by positivity
  have key : ∀ m ∈ range 33, 2 ^ 23 * ((M m : ℝ) * DT m 0 ((cb:ℝ) / 2 ^ 30 - 1 + δ)) ≤
      (M m * t 0 m + M m * t 1 m * δ + M m * t 2 m * δ ^ 2 / 2 + M m * t 3 m * δ ^ 3 / 6) + 2 ^ 23 * (|(M m:ℝ)| * k4 m) * δ ^ 4 / 24 + |(M m:ℝ)| * 32 := by
    intro m hm
    have hm := mem_range.1 hm
    have T := DT_taylor m ((cb:ℝ) / 2 ^ 30 - 1) δ (k4 m) (h4 m hm)
    have a0 := hT.acc 0 (by norm_num) m hm
    have a1 := abs_mul_le (hT.acc 1 (by norm_num) m hm) hd1
    have a2 := abs_mul_le (hT.acc 2 (by norm_num) m hm) h2
    have a3 := abs_mul_le (hT.acc 3 (by norm_num) m hm) h3
    set c := (cb:ℝ) / 2 ^ 30 - 1
    have e : |2 ^ 23 * DT m 0 (c + δ) - (t 0 m + t 1 m * δ + t 2 m * δ ^ 2 / 2 + t 3 m * δ ^ 3 / 6)| ≤ 2 ^ 23 * k4 m * δ ^ 4 / 24 + 32 := by
      rw [abs_le] at T a0 a1 a2 a3 ⊢
      constructor <;> linarith [T.1, T.2, a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
    have := (le_abs_self _).trans (abs_mul_le (le_refl |(M m:ℝ)|) e)
    linarith
  unfold ply ip
  rw [mul_sum]
  refine (sum_le_sum key).trans ?_
  simp only [sum_add_distrib]
  have e1 : ∑ m ∈ range 33, 2 ^ 23 * (|(M m:ℝ)| * k4 m) * δ ^ 4 / 24 ≤ 2 ^ 23 * K * δ ^ 4 / 24 := by
    have : ∑ m ∈ range 33, 2 ^ 23 * (|(M m:ℝ)| * k4 m) * δ ^ 4 / 24 = 2 ^ 23 * (∑ m ∈ range 33, |(M m:ℝ)| * k4 m) * δ ^ 4 / 24 := by
      rw [mul_sum, sum_mul, sum_div]
    rw [this]; gcongr
  have e2 : ∑ m ∈ range 33, |(M m:ℝ)| * 32 ≤ 2 ^ 31 := by rw [← sum_mul]; linarith
  push_cast
  simp only [sum_mul, sum_div]
  linarith

/-- bounds of the coefficients of a word -/
structure MB (M : ℕ → ℤ) (KG KL : ℕ) : Prop where
  h1 : ∑ m ∈ range 33, |M m| ≤ 2 ^ 26
  hG : ∑ m ∈ range 33, |M m| * G4 m ≤ KG
  hL : ∑ m ∈ range 33, |M m| * (m:ℤ) ^ 4 ≤ KL

/-- bilinear interpolation of the four corner polynomials, weights `α, dx - α` and `β, dy - β` -/
noncomputable def bil (M : ℕ → ℕ → ℤ) (dx dy α β u : ℝ) : ℝ :=
  (dy - β) * ((dx - α) * ply (M 0) u + α * ply (M 1) u) + β * ((dx - α) * ply (M 2) u + α * ply (M 3) u)

theorem bil_le {TV cb sg : ℕ} {t : ℕ → ℕ → ℤ} (hT : TRow TV t cb sg) {M : ℕ → ℕ → ℤ} {a a' b b' : ℕ} {ξ η δ K : ℝ} (k4 : ℕ → ℝ)
    (hd1 : |δ| ≤ 2) (hM : ∀ s < 4, ∑ m ∈ range 33, |(M s m : ℝ)| ≤ 2 ^ 26) (hk : ∀ s < 4, ∑ m ∈ range 33, |(M s m:ℝ)| * k4 m ≤ K)
    (h4 : ∀ m < 33, ∀ s ∈ Set.Icc (0:ℝ) 1, |DT m 4 ((cb:ℝ) / 2 ^ 30 - 1 + s * δ)| ≤ k4 m)
    (x0 : 0 ≤ a + ξ) (x1 : 0 ≤ a' - ξ) (y0 : 0 ≤ b + η) (y1 : 0 ≤ b' - η) :
    2 ^ 23 * bil M (a + a') (b + b') (a + ξ) (b + η) ((cb:ℝ) / 2 ^ 30 - 1 + δ) ≤
      expn (fun f => b0 (cv M t f) a a' b b') (fun f => bx (cv M t f) b b') (fun f => by' (cv M t f) a a') (fun f => bd (cv M t f)) ξ η δ K ((a + a') * (b + b')) := by
  have p0 := mul_le_mul_of_nonneg_left (ply_le hT (M 0) k4 hd1 (hM 0 (by norm_num)) (hk 0 (by norm_num)) h4) (mul_nonneg x1 y1)
  have p1 := mul_le_mul_of_nonneg_left (ply_le hT (M 1) k4 hd1 (hM 1 (by norm_num)) (hk 1 (by norm_num)) h4) (mul_nonneg x0 y1)
  have p2 := mul_le_mul_of_nonneg_left (ply_le hT (M 2) k4 hd1 (hM 2 (by norm_num)) (hk 2 (by norm_num)) h4) (mul_nonneg x1 y0)
  have p3 := mul_le_mul_of_nonneg_left (ply_le hT (M 3) k4 hd1 (hM 3 (by norm_num)) (hk 3 (by norm_num)) h4) (mul_nonneg x0 y0)
  unfold bil
  generalize ply (M 0) ((cb:ℝ) / 2 ^ 30 - 1 + δ) = q0 at *
  generalize ply (M 1) ((cb:ℝ) / 2 ^ 30 - 1 + δ) = q1 at *
  generalize ply (M 2) ((cb:ℝ) / 2 ^ 30 - 1 + δ) = q2 at *
  generalize ply (M 3) ((cb:ℝ) / 2 ^ 30 - 1 + δ) = q3 at *
  refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add p0 p1) (add_le_add p2 p3)).trans (le_of_eq ?_))
  · ring
  · simp only [expn, aff, b0, bx, by', bd, cv]
    push_cast; ring

theorem tay_sound {W0 W1 W2 W3 TV KG KL a a' b b' N Hx Hy X Y th W Hw cb sg : ℕ} {k : Out} {M : ℕ → ℕ → ℤ} {t : ℕ → ℕ → ℤ}
    (h : tay W0 W1 W2 W3 (W0 + W3 + ZW - (W1 + W2)) KG KL a a' b b' N Hx Hy X Y th W Hw k TV = true)
    (h0 : WOK W0 (M 0)) (h1 : WOK W1 (M 1)) (h2 : WOK W2 (M 2)) (h3 : WOK W3 (M 3)) (hM : ∀ s < 4, MB (M s) KG KL) (hT : TRow TV t cb sg)
    (hx : a + a' ≤ 2965820) (hy : b + b' ≤ 2965820) (hN : N = (a + a') * (b + b')) (hN0 : 0 < N) :
    ∃ c x y w : ℕ, k c x y w = true ∧ (0 < x → 0 < y → 0 < w → ∀ {ξ η ζ u : ℝ}, |ξ| ≤ Hx → |η| ≤ Hy → |ζ| ≤ Hw →
      u * (2 * (X + ξ) * (Y + η)) = (X + ξ) ^ 2 + (Y + η) ^ 2 - (W + ζ) ^ 2 → |u| ≤ 1 → 0 ≤ a + ξ → 0 ≤ a' - ξ → 0 ≤ b + η → 0 ≤ b' - η →
      156 / N * bil M (a + a') (b + b') (a + ξ) (b + η) u ≤ (c - cB) + (x - lB) * ξ + (y - lB) * η + (w - lB) * ζ + (Hx + Hy + Hw)) := by
  have D : ∀ f < 4, Digs _ _ _ _ N (128 * (35 * f + 34)) (b0 (cv M t f) a a' b b') (bx (cv M t f) b b') (by' (cv M t f) a a') (bd (cv M t f)) := fun f hf => by
    obtain ⟨g0, gx, gy, gd⟩ := comb_dig h0 h1 h2 h3 hT.tok hx hy hf
    exact ⟨by rw [g0, hN]; push_cast; rfl, gx, gy, gd⟩
  have h' : tay0 Hx Hy X Y N KG KL th W Hw (TV >>> 18048) k (Nat.land (TV >>> 17920) M128) (((b' * W1 + b * W3) + ZW - (b' * W0 + b * W2)) * TV)
      (((a' * W2 + a * W3) + ZW - (a' * W0 + a * W1)) * TV) ((W0 + W3 + ZW - (W1 + W2)) * TV) ((a' * (b' * W0 + b * W2) + a * (b' * W1 + b * W3)) * TV) = true := h
  rw [hT.cb_eq, hT.sg_eq] at h'
  obtain ⟨c, x, y, w, hk, hX, hY, H⟩ := tay0_sound (v0 := fun f => b0 (cv M t f) a a' b b') (vx := fun f => bx (cv M t f) b b')
    (vy := fun f => by' (cv M t f) a a') (vd := fun f => bd (cv M t f)) h' hN0 hT.cb_le (D 0 (by norm_num)) (D 1 (by norm_num)) (D 2 (by norm_num)) (D 3 (by norm_num))
  refine ⟨c, x, y, w, hk, fun px py pw ξ η ζ u hξ hη hζ hu hu1 x0 x1 y0 y1 => ?_⟩
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  have hu2 := abs_le.1 hu1
  have hcb : (cb:ℝ) ≤ 2 ^ 31 := by exact_mod_cast hT.cb_le
  have c0 : (0:ℝ) ≤ cb / 2 ^ 30 := by positivity
  have c2 : (cb:ℝ) / 2 ^ 30 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hd : |u - ((cb:ℝ) / 2 ^ 30 - 1)| ≤ 2 := abs_le.2 ⟨by linarith [hu2.1], by linarith [hu2.2]⟩
  have eu : (cb:ℝ) / 2 ^ 30 - 1 + (u - ((cb:ℝ) / 2 ^ 30 - 1)) = u := by ring
  have hM1 : ∀ s < 4, ∑ m ∈ range 33, |(M s m : ℝ)| ≤ 2 ^ 26 := fun s hs => by exact_mod_cast (hM s hs).h1
  have := H (ξ := ξ) (η := η) (ζ := ζ) (δ := u - ((cb:ℝ) / 2 ^ 30 - 1)) (p := 2 ^ 23 * bil M (a + a') (b + b') (a + ξ) (b + η) u) px py pw hξ hη hζ (by
    rw [sub_mul, hu]; ring) (by linarith [hu2.1]) (by linarith [hu2.2]) (by
      have := bil_le hT (K := KG) (fun m => (G4 m : ℝ)) hd hM1 (fun s hs => by exact_mod_cast (hM s hs).hG) (fun m hm s hs => by
        rw [G4_cast m hm]
        refine DT4_le m _ (abs_le.2 ?_)
        have e : (cb:ℝ) / 2 ^ 30 - 1 + s * (u - ((cb:ℝ) / 2 ^ 30 - 1)) = (1 - s) * ((cb:ℝ) / 2 ^ 30 - 1) + s * u := by ring
        rw [e]
        have s0 := hs.1; have s1 : 0 ≤ 1 - s := by linarith [hs.2]
        have a1 := mul_nonneg s1 c0; have a2 := mul_nonneg s1 (sub_nonneg.2 c2)
        have a3 := mul_nonneg s0 (by linarith [hu2.1] : 0 ≤ u + 1); have a4 := mul_nonneg s0 (by linarith [hu2.2] : 0 ≤ 1 - u)
        constructor <;> linarith) x0 x1 y0 y1
      rw [eu, ← hN] at this; exact this) (fun hl => by
      have := bil_le hT (K := ((KL * sgOf sg : ℕ) : ℝ)) (fun m => sgOf sg * (m:ℝ) ^ 4) hd hM1 (fun s hs => by
        have h5 : ∑ m ∈ range 33, |(M s m:ℝ)| * (m:ℝ) ^ 4 ≤ KL := by exact_mod_cast (hM s hs).hL
        have h6 : ∑ m ∈ range 33, |(M s m:ℝ)| * (sgOf sg * (m:ℝ) ^ 4) = (∑ m ∈ range 33, |(M s m:ℝ)| * (m:ℝ) ^ 4) * sgOf sg := by
          rw [sum_mul]; exact sum_congr rfl fun m _ => by ring
        rw [h6]; push_cast; gcongr) (fun m hm s hs => hT.loc m hm _ (by
          refine le_trans ?_ hl
          rw [abs_mul, abs_of_nonneg hs.1]
          have := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg (u - ((cb:ℝ) / 2 ^ 30 - 1)))
          linarith)) x0 x1 y0 y1
      rw [eu, ← hN] at this; exact this)
  refine le_trans (le_of_eq ?_) this
  field_simp
end SigmaFourteen.PartB
