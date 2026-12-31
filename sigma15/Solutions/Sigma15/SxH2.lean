import Solutions.Sigma15.SxH1
import Solutions.Sigma15.SxB4
import Solutions.Sigma15.SxPHalf
/-! # The box of a half of a piece -/
set_option autoImplicit false
set_option exponentiation.threshold 5000
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num hiding Fmt posE endP endOK
open MeasureTheory SigmaFourteen
namespace H6
def pol (p : H6) : Pol := ⟨p.a, p.b, p.c, 0, p.d, p.e, p.f, 0, 0, 0⟩
theorem pk_rep (p : H6) : Rep p.pk p.pol := by
  have h0 : (0 : ℤ) < (Num.PM : ℤ) := by exact_mod_cast Nat.pow_pos (n := 3360) (show 0 < 2 by norm_num)
  have e : p.pol.enc = p.a + p.b * 2 ^ 1120 + p.c * 2 ^ 1280 + p.d * 2 ^ 2240 + p.e * 2 ^ 2400 + p.f * 2 ^ 2560 := by simp only [pol, Pol.enc]; ring
  have c : ((p.pk : ℕ) : ℤ) = p.pol.enc % (Num.PM : ℤ) := by rw [e]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')
  refine ⟨?_, ?_⟩
  · have := Int.emod_lt_of_pos p.pol.enc h0; rw [← c] at this; exact_mod_cast this
  · rw [c]; exact Int.mod_modEq _ _
theorem neg_pol (p : H6) : p.neg.pol = -p.pol := by
  show _ = (⟨_, _, _, _, _, _, _, _, _, _⟩ : Pol); simp only [pol, neg, neg_zero]
theorem s1_pol (p : H6) : p.pol.s1 = p.s1 := by simp only [pol, Pol.s1, s1]; push_cast; simp
theorem s2_pol (p : H6) : p.pol.s2 = p.s2 := by simp only [pol, Pol.s2, s2]; push_cast; simp
theorem sm_bd {p : H6} (h : p.sm = true) : p.pol.Bd (2 ^ 29) := by
  unfold H6.sm H6.s1 H6.s2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have g : ∀ z : ℤ, z.natAbs ≤ 536870912 → |z| ≤ 2 ^ 29 := fun z hz => by
    have : (z.natAbs : ℤ) ≤ 536870912 := by exact_mod_cast hz
    rw [Int.abs_eq_natAbs]; linarith
  exact ⟨g p.a h1, g p.b (by omega), g p.c (by omega), by simp [pol], g p.d (by omega), g p.e (by omega), g p.f (by omega), by simp [pol], by simp [pol], by simp [pol]⟩
theorem pol_ev (p : H6) (x y z : ℝ) : p.pol.ev x y z = p.a + p.b * x + p.c * y + p.d * x ^ 2 + p.e * (x * y) + p.f * y ^ 2 := by simp only [Pol.ev, pol]; push_cast; ring
end H6
theorem P6_ev (p : P6) (x y z : ℝ) : p.pol.ev x y z = p.a.v + p.b.v * x + p.c.v * y + p.d.v * x ^ 2 + p.e.v * (x * y) + p.f.v * y ^ 2 := by simp only [Pol.ev, P6.pol]; push_cast; ring
theorem rdv_ok (z : ℤ) {k : ℤ} (hk : 0 < k) : |(rdv z k : ℝ) - z / k| ≤ 1 / 2 := by
  have h1 := Int.emod_nonneg (2 * z + k) (show 2 * k ≠ 0 by omega); have h2 := Int.emod_lt_of_pos (2 * z + k) (show 0 < 2 * k by omega); have h3 := Int.emod_add_mul_ediv (2 * z + k) (2 * k)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold rdv
  generalize (2 * z + k) / (2 * k) = q at *
  have g1 : (2 * k * q : ℝ) ≤ 2 * z + k := by exact_mod_cast (by linarith : 2 * k * q ≤ 2 * z + k)
  have g2 : (2 * z + k : ℝ) ≤ 2 * k * q + 2 * k := by exact_mod_cast (by linarith : 2 * z + k ≤ 2 * k * q + 2 * k)
  rw [show (q : ℝ) - z / k = (k * q - z) / k by field_simp, abs_div, abs_of_pos hk', div_le_iff₀ hk', abs_le]
  constructor <;> linarith
/-- six rounded coefficients cost at most `3` -/
theorem six {a b c d e f a' b' c' d' e' f' x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h1 : |a - a'| ≤ 1 / 2) (h2 : |b - b'| ≤ 1 / 2) (h3 : |c - c'| ≤ 1 / 2) (h4 : |d - d'| ≤ 1 / 2) (h5 : |e - e'| ≤ 1 / 2) (h6 : |f - f'| ≤ 1 / 2) :
    |(a + b * x + c * y + d * x ^ 2 + e * (x * y) + f * y ^ 2) - (a' + b' * x + c' * y + d' * x ^ 2 + e' * (x * y) + f' * y ^ 2)| ≤ 3 := by
  have m : ∀ {u v : ℝ}, |u| ≤ 1 / 2 → |v| ≤ 1 → |u * v| ≤ 1 / 2 := fun {u v} hu hv => by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hu
  have x2 : |x ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx
  have y2 : |y ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hy
  have xy : |x * y| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hx (abs_nonneg _) hy
  have k2 := abs_le.1 (m h2 hx); have k3 := abs_le.1 (m h3 hy); have k4 := abs_le.1 (m h4 x2); have k5 := abs_le.1 (m h5 xy); have k6 := abs_le.1 (m h6 y2); have k1 := abs_le.1 h1
  rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, k5.1, k5.2, k6.1, k6.2]
theorem hf6_ok (d s : Bool) (p : P6) {x y : ℝ} (z z' : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |(hf6 d s p).pol.ev x y z - p.pol.ev (hh d s x y).1 (hh d s x y).2 z'| ≤ 3 := by
  have k0 : ∀ v : ℤ, |(v : ℝ) - v| ≤ 1 / 2 := fun v => by rw [sub_self, abs_zero]; norm_num
  have r : ∀ (v k : ℤ) (t : ℝ), 0 < k → (v : ℝ) / k = t → |(rdv v k : ℝ) - t| ≤ 1 / 2 := fun v k t h e => e ▸ rdv_ok v h
  rw [H6.pol_ev, P6_ev]
  cases d <;> cases s <;> simp only [hf6, hh, sd, if_true, if_false, Bool.false_eq_true]
  · refine (congrArg abs (congrArg _ ?_)).trans_le (six hx hy (r (4 * p.a.v - 2 * p.c.v + p.f.v) 4 (p.a.v - p.c.v / 2 + p.f.v / 4) (by norm_num) (by push_cast; ring))
      (r (2 * p.b.v - p.e.v) 2 (p.b.v - p.e.v / 2) (by norm_num) (by push_cast; ring)) (r (p.c.v - p.f.v) 2 (p.c.v / 2 - p.f.v / 2) (by norm_num) (by push_cast; ring)) (k0 _)
      (r p.e.v 2 (p.e.v / 2) (by norm_num) (by push_cast; ring)) (r p.f.v 4 (p.f.v / 4) (by norm_num) (by push_cast; ring)))
    ring
  · refine (congrArg abs (congrArg _ ?_)).trans_le (six hx hy (r (4 * p.a.v + 2 * p.c.v + p.f.v) 4 (p.a.v + p.c.v / 2 + p.f.v / 4) (by norm_num) (by push_cast; ring))
      (r (2 * p.b.v + p.e.v) 2 (p.b.v + p.e.v / 2) (by norm_num) (by push_cast; ring)) (r (p.c.v + p.f.v) 2 (p.c.v / 2 + p.f.v / 2) (by norm_num) (by push_cast; ring)) (k0 _)
      (r p.e.v 2 (p.e.v / 2) (by norm_num) (by push_cast; ring)) (r p.f.v 4 (p.f.v / 4) (by norm_num) (by push_cast; ring)))
    ring
  · refine (congrArg abs (congrArg _ ?_)).trans_le (six hx hy (r (4 * p.a.v - 2 * p.b.v + p.d.v) 4 (p.a.v - p.b.v / 2 + p.d.v / 4) (by norm_num) (by push_cast; ring))
      (r (p.b.v - p.d.v) 2 (p.b.v / 2 - p.d.v / 2) (by norm_num) (by push_cast; ring)) (r (2 * p.c.v - p.e.v) 2 (p.c.v - p.e.v / 2) (by norm_num) (by push_cast; ring))
      (r p.d.v 4 (p.d.v / 4) (by norm_num) (by push_cast; ring)) (r p.e.v 2 (p.e.v / 2) (by norm_num) (by push_cast; ring)) (k0 _))
    ring
  · refine (congrArg abs (congrArg _ ?_)).trans_le (six hx hy (r (4 * p.a.v + 2 * p.b.v + p.d.v) 4 (p.a.v + p.b.v / 2 + p.d.v / 4) (by norm_num) (by push_cast; ring))
      (r (p.b.v + p.d.v) 2 (p.b.v / 2 + p.d.v / 2) (by norm_num) (by push_cast; ring)) (r (2 * p.c.v + p.e.v) 2 (p.c.v + p.e.v / 2) (by norm_num) (by push_cast; ring))
      (r p.d.v 4 (p.d.v / 4) (by norm_num) (by push_cast; ring)) (r p.e.v 2 (p.e.v / 2) (by norm_num) (by push_cast; ring)) (k0 _))
    ring
/-- two coordinates with errors `3` cost `5` in the distance -/
theorem dist_add {u v p q p' q' e : ℝ} (e0 : 0 ≤ e) (h : (u - p) ^ 2 + (v - q) ^ 2 ≤ e ^ 2) (h1 : |p' - p| ≤ 3) (h2 : |q' - q| ≤ 3) : (u - p') ^ 2 + (v - q') ^ 2 ≤ (e + 5) ^ 2 := by
  have a1 : (p' - p) ^ 2 ≤ 3 ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h1).1]) (abs_le.1 h1).2
  have a2 : (q' - q) ^ 2 ≤ 3 ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h2).1]) (abs_le.1 h2).2
  have cs : ((u - p) * (p' - p) + (v - q) * (q' - q)) ^ 2 ≤ (e * 5) ^ 2 := by
    have l : ((u - p) * (p' - p) + (v - q) * (q' - q)) ^ 2 ≤ ((u - p) ^ 2 + (v - q) ^ 2) * ((p' - p) ^ 2 + (q' - q) ^ 2) := by nlinarith [sq_nonneg ((u - p) * (q' - q) - (v - q) * (p' - p))]
    refine l.trans ?_
    have := mul_le_mul h (show (p' - p) ^ 2 + (q' - q) ^ 2 ≤ 18 by linarith) (by positivity) (by positivity)
    nlinarith [sq_nonneg e]
  have := (abs_le.1 (abs_le_of_sq_le_sq cs (by positivity))).1
  nlinarith
theorem HS_yof {d s : Bool} {S : Set (PQ × ℝ × ℝ)} : Num.Rg.Yof (HS d s S) ⊆ Num.Rg.Yof S := fun η ⟨x, y, h⟩ => ⟨_, _, h.2.2⟩
/-- **the box of a half** -/
theorem half_ok {b : Box} {B B' : Bx} {S : Set (PQ × ℝ × ℝ)} (hb : b.OKS S) (hB : Bx.of b = some B) {d s : Bool} (h : half d s B = some B') : ∃ b', b'.OKS (HS d s S) ∧ Bx.of b' = some B' := by
  unfold half at h
  extract_lets X Y Q a1 a2 q2 eY eq at h
  split_ifs at h with c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := c
  refine ⟨_, ?_, h⟩
  obtain ⟨Px, Py, Pq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hb.pol
  obtain ⟨eb, ex, ey, eq'⟩ := Bx_of h1 h2 h5 h6 h7 h8 hB
  have n : ∀ {x : ℝ}, |x| ≤ 1 → ∀ s, |(sd s + x) / 2| ≤ 1 := fun {x} hx s => by
    have := abs_le.1 hx; rw [abs_le]; cases s <;> simp only [sd, if_true, if_false, Bool.false_eq_true] <;> constructor <;> linarith
  refine ⟨⟨X.pol, Y.pol, Q.pol, X.pk_rep, Y.pk_rep, ?_, ?_, Q.pk_rep, H6.sm_bd c1, H6.sm_bd c2, H6.sm_bd c3, ?_, ?_, ?_, ?_⟩, ⟨c4, c5, c6, c7, c8⟩, ?_⟩
  · rw [← H6.neg_pol]; exact H6.pk_rep _
  · rw [← H6.neg_pol]; exact H6.pk_rep _
  · rw [H6.s1_pol, H6.s1_pol]; exact_mod_cast le_rfl
  · rw [H6.s2_pol, H6.s2_pol]; exact_mod_cast le_rfl
  · rw [H6.s2_pol]
  · rintro η x y ⟨hx, hy, hS⟩ z
    obtain ⟨g1, g2⟩ := h12 η _ _ hS z
    have k1 := hf6_ok d s B.X z z hx hy; have k2 := hf6_ok d s B.Y z z hx hy; have k3 := hf6_ok d s B.Q z z hx hy
    rw [ex] at k1; rw [ey] at k2; rw [eq'] at k3
    have p : (0 : ℝ) < 2 ^ 28 := by positivity
    constructor
    · have t : ∀ u v P Q e : ℝ, (u - P / 2 ^ 28) ^ 2 + (v - Q / 2 ^ 28) ^ 2 ≤ (e / 2 ^ 28) ^ 2 ↔ (2 ^ 28 * u - P) ^ 2 + (2 ^ 28 * v - Q) ^ 2 ≤ e ^ 2 := fun u v P Q e => by
        rw [show (u - P / 2 ^ 28) ^ 2 + (v - Q / 2 ^ 28) ^ 2 = ((2 ^ 28 * u - P) ^ 2 + (2 ^ 28 * v - Q) ^ 2) / (2 ^ 28) ^ 2 by field_simp, div_pow, div_le_div_iff_of_pos_right (by positivity)]
      rw [t] at g1 ⊢
      have := dist_add (Nat.cast_nonneg _) g1 k1 k2
      show _ ≤ ((B.b.eY + 5 : ℕ) : ℝ) ^ 2
      rw [eb]; push_cast; exact this
    · show _ ≤ ((B.b.eq + 3 : ℕ) : ℝ) / 2 ^ 28
      rw [eb]; push_cast; rw [add_div]
      have k3' : |Q.pol.ev x y z / 2 ^ 28 - Pq.ev (hh d s x y).1 (hh d s x y).2 z / 2 ^ 28| ≤ 3 / 2 ^ 28 := by
        rw [← sub_div, abs_div, abs_of_pos p]; exact div_le_div_of_nonneg_right k3 p.le
      exact (abs_sub_le _ _ _).trans (add_le_add g2 (by rw [abs_sub_comm]; exact k3'))
  · rintro η x y ⟨hx, hy, hS⟩
    exact ⟨hx, hy, (hb.pts η _ _ hS).2.2⟩
#print axioms half_ok
end SigmaFifteen.Sx
