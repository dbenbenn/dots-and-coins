import Solutions.Sigma14.PartB2
import Solutions.Sigma14.PartB19
/-! Part B20: the side functions, and `Neg` from the rows of boxes. -/
namespace SigmaFourteen.PartB
open Finset

theorem DT_one (m : ℕ) : DT m 0 1 = 1 := by unfold DT; simp

/-- diagonal part at the fraction `w` of the interval `i`, times `4096` -/
noncomputable def dgq (RR : ℕ) (L : ℕ → ℕ → ℕ → ℤ) (kap : ℕ → ℤ) (i : ℕ) (w : ℝ) : ℝ :=
  (1 - w) ^ 2 * (∑ m ∈ range 33, Gram RR L i i m : ℤ) + 2 * w * (1 - w) * (∑ m ∈ range 33, Gram RR L i (i + 1) m : ℤ)
    + w ^ 2 * (∑ m ∈ range 33, Gram RR L (i + 1) (i + 1) m : ℤ) + 2 * ((1 - w) * (∑ r ∈ range RR, kap r * L 0 i r : ℤ) + w * (∑ r ∈ range RR, kap r * L 0 (i + 1) r : ℤ))

theorem dg_at {NF : TabF} {NI RR i : ℕ} {L : ℕ → ℕ → ℕ → ℤ} {kap : ℕ → ℤ} (hm : ∀ i < NI, NF i < NF (i + 1)) (hi : i < NI)
    {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < len NF i) :
    4096 * (icert NF NI RR L kap).dg ((NF i + τ) / 65536) = dgq RR L kap i (τ / len NF i) := by
  have l1 : (0:ℝ) < len NF i := by linarith
  unfold Cert.dg Cert.P icert dgq Gram
  simp only [hat_at hm hi _ h0 h1]
  generalize τ / (len NF i : ℝ) = w
  have e : ∀ m, (Polynomial.Chebyshev.T ℝ (m:ℤ)).eval 1 = 1 := fun m => by simp
  push_cast
  rw [mul_add, mul_sum, mul_sum, mul_sum]
  simp only [e, mul_one, mul_sum, ← sum_add_distrib, mul_add]
  congr 1
  · refine sum_congr rfl fun m _ => sum_congr rfl fun r _ => ?_
    ring
  · refine sum_congr rfl fun r _ => ?_
    ring

/-- convexity of the diagonal part -/
theorem dgq_convex (RR : ℕ) (L : ℕ → ℕ → ℕ → ℤ) (kap : ℕ → ℤ) (i : ℕ) {w0 w1 v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    dgq RR L kap i ((1 - v) * w0 + v * w1) ≤ (1 - v) * dgq RR L kap i w0 + v * dgq RR L kap i w1 := by
  have h : (0:ℤ) ≤ (∑ m ∈ range 33, Gram RR L i i m) + (∑ m ∈ range 33, Gram RR L (i + 1) (i + 1) m) - 2 * (∑ m ∈ range 33, Gram RR L i (i + 1) m) := by
    unfold Gram
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_nonneg fun m _ => sum_nonneg fun r _ => ?_
    have := sq_nonneg (L m i r - L m (i + 1) r); linarith
  have h' : (0:ℝ) ≤ ((∑ m ∈ range 33, Gram RR L i i m : ℤ):ℝ) + ((∑ m ∈ range 33, Gram RR L (i + 1) (i + 1) m : ℤ):ℝ) - 2 * ((∑ m ∈ range 33, Gram RR L i (i + 1) m : ℤ):ℝ) := by
    exact_mod_cast h
  unfold dgq
  have p := mul_nonneg h' (mul_nonneg (mul_nonneg hv0 (sub_nonneg.2 hv1)) (sq_nonneg (w0 - w1)))
  nlinarith [p]

/-- data of the pieces of a node interval: `x p` the start of the piece `p`, `G p` and `e p` the table values -/
structure Pcs (S B P n D : ℕ) (x : ℕ → ℕ) (G : ℕ → ℤ) (e : ℕ → ℕ) (q : ℝ → ℝ) (A Bc : ℝ → ℝ) : Prop where
  hS : ∀ i, dl S i < 2 ^ 60
  hB : ∀ i, dl B i < 2 ^ 58
  hP : ∀ i, dl P i ≤ D
  hD : D ≤ 1482910
  x0 : x 0 = 0
  xn : x n = D
  xm : ∀ p < n, x p < x (p + 1)
  p0 : ∀ p < n, dl P (2 * p) = x p
  p1 : ∀ p < n, dl P (2 * p + 1) = x (p + 1)
  s0 : ∀ p < n, 2 ^ 45 + (53248 * (G p - A (e p)) + 13 * q (x p / D)) ≤ dl S (2 * p)
  s1 : ∀ p < n, 2 ^ 45 + (53248 * (G p - A (e p)) + 13 * q (x (p + 1) / D)) ≤ dl S (2 * p + 1)
  b0 : ∀ p < n, 319488 * Bc (e p) ≤ dl B (2 * p)
  b1 : ∀ p < n, 319488 * Bc (e p) ≤ dl B (2 * p + 1)

/-- the table value at the offset `τ` -/
noncomputable def pcv (n : ℕ) (x : ℕ → ℕ) (e : ℕ → ℝ) (τ : ℝ) : ℝ := e (iv x n (τ / 65536))

theorem pcv_eq {n p : ℕ} {x : ℕ → ℕ} (hm : ∀ p < n, x p < x (p + 1)) (hp : p < n) (e : ℕ → ℝ) {τ : ℝ} (h1 : x p ≤ τ) (h2 : τ < x (p + 1)) :
    pcv n x e τ = e p := by
  unfold pcv
  rw [iv_eq hm hp (by linarith) (by linarith)]

theorem Pcs.side {S B P n D : ℕ} {x : ℕ → ℕ} {G : ℕ → ℤ} {e : ℕ → ℕ} {q A Bc : ℝ → ℝ} (H : Pcs S B P n D x G e q A Bc)
    (hq : ∀ {w0 w1 v : ℝ}, 0 ≤ v → v ≤ 1 → q ((1 - v) * w0 + v * w1) ≤ (1 - v) * q w0 + v * q w1) :
    Side S B P n D (fun τ => 53248 * (pcv n x (fun p => G p) τ - A (pcv n x (fun p => e p) τ)) + 13 * q (τ / D)) (fun τ => 319488 * Bc (pcv n x (fun p => e p) τ)) where
  hS := H.hS
  hB := H.hB
  hP := H.hP
  hD := H.hD
  mono0 p q h1 h2 := by rw [H.p0 p (by omega), H.p0 q h2]; exact nod_mono H.xm p q h1 (by omega)
  mono1 p q h1 h2 := by rw [H.p1 p (by omega), H.p1 q h2]; exact nod_mono H.xm (p + 1) (q + 1) (by omega) (by omega)
  pc p hp τ h1 h2 := by
    have s0 := H.s0 p hp; have s1 := H.s1 p hp
    rw [H.p0 p hp] at h1 ⊢; rw [H.p1 p hp] at h2 ⊢
    rw [pcv_eq H.xm hp _ h1 h2, pcv_eq H.xm hp _ h1 h2]
    have hl : (0:ℝ) < x (p + 1) - x p := by linarith
    have ev : τ = (1 - (τ - x p) / (x (p + 1) - x p)) * x p + (τ - x p) / (x (p + 1) - x p) * x (p + 1) := by field_simp; ring
    have v0 : 0 ≤ (τ - x p) / ((x (p + 1) : ℝ) - x p) := div_nonneg (by linarith) hl.le
    have v1 : (τ - x p) / ((x (p + 1) : ℝ) - x p) ≤ 1 := by rw [div_le_one hl]; linarith
    generalize (τ - x p) / ((x (p + 1) : ℝ) - x p) = v at *
    refine ⟨v, v0, v1, ev, ?_, H.b0 p hp, H.b1 p hp⟩
    have := hq (w0 := x p / D) (w1 := x (p + 1) / D) v0 v1
    rw [show (1 - v) * ((x p : ℝ) / D) + v * (x (p + 1) / D) = τ / D by rw [ev]; ring] at this
    have a0 := mul_le_mul_of_nonneg_left s0 (by linarith : 0 ≤ 1 - v)
    have a1 := mul_le_mul_of_nonneg_left s1 v0
    linarith
end SigmaFourteen.PartB
