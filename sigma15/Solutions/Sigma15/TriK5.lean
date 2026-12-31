import Solutions.Sigma15.TriK4
/-! # Triangles, tables: the sides -/
set_option autoImplicit false
namespace SigmaFifteen.Tri.K
open Finset SigmaFourteen Real

/-! ## The fine points -/
/-- number of fine cells -/
def gn (X : Array ℕ) : ℕ := 4096 * (X.size - 1)
/-- a fine point -/
noncomputable def zr (X : Array ℕ) (g : ℕ) : ℝ := (zf X g : ℝ) / 2 ^ 40
/-- **the one-side bound that belongs to `V`**: values `V / 2^16` at the fine points, linear between them, constant outside -/
noncomputable def Sv (X : Array ℕ) (V : Array ℤ) : ℝ → ℝ := pl (gn X) (zr X) fun g => (V[g]! : ℝ) / 2 ^ 16

theorem getD_eq (X : Array ℕ) (i : ℕ) : X.getD i 0 = X[i]! := (Array.getElem!_eq_getD).symm
theorem zf_eq (X : Array ℕ) (i : ℕ) {e : ℕ} (h : e ≤ 4096) : zf X (4096 * i + e) = X[i]! * (4096 - e) + X[i + 1]! * e := by
  unfold zf; rw [getD_eq]
  rcases Nat.lt_or_eq_of_le h with h | h
  · rw [show (4096 * i + e) / 4096 = i by omega, show (4096 * i + e) % 4096 = e by omega]
  · subst h
    rw [show (4096 * i + 4096) / 4096 = i + 1 by omega, show (4096 * i + 4096) % 4096 = 0 by omega]; simp
theorem zr_eq (X : Array ℕ) (i : ℕ) {e : ℕ} (h : e ≤ 4096) : zr X (4096 * i + e) = (1 - (e : ℝ) / 4096) * nd X i + (e : ℝ) / 4096 * nd X (i + 1) := by
  unfold zr nd; rw [zf_eq X i h]; push_cast [Nat.cast_sub h]; ring
theorem zf_lt {X : Array ℕ} (hX : Inc X) : ∀ g < gn X, zf X g < zf X (g + 1) := fun g hg => by
  unfold gn at hg
  have e : g = 4096 * (g / 4096) + g % 4096 := (Nat.div_add_mod g 4096).symm
  have r : g % 4096 < 4096 := Nat.mod_lt _ (by norm_num)
  have m := hX.2 (g / 4096) (by omega)
  rw [e, add_assoc, zf_eq X _ r.le, zf_eq X _ (by omega)]
  generalize g % 4096 = q at *; generalize g / 4096 = i at *
  obtain ⟨d, hd⟩ : ∃ d, 4096 = q + 1 + d := ⟨4096 - (q + 1), by omega⟩
  rw [show 4096 - q = d + 1 by omega, show 4096 - (q + 1) = d by omega]
  nlinarith
theorem zr_lt {X : Array ℕ} (hX : Inc X) : ∀ g < gn X, zr X g < zr X (g + 1) := fun g hg => by
  have := zf_lt hX g hg; unfold zr; gcongr
theorem Sv_clamp {X : Array ℕ} (h0 : X[0]! = 0) (hX : Inc X) {V : Array ℤ} (hV : ∀ g < 4096, V[g]! = V[4096]!) (p : ℝ) : Sv X V p = Sv X V (max p (nd X 1)) := by
  have hz := zr_lt hX
  have h2 := hX.1
  have z1 : zr X 4096 = nd X 1 := by have := zr_eq X 0 (e := 4096) le_rfl; norm_num at this; exact this
  rcases le_total (nd X 1) p with h | h
  · rw [max_eq_left h]
  rw [max_eq_right h]
  have c : ∀ q ≤ nd X 1, Sv X V q = (V[4096]! : ℝ) / 2 ^ 16 := fun q hq => by
    unfold Sv
    rcases le_or_gt q (zr X 0) with a | a
    · rw [pl_left hz a, hV 0 (by norm_num)]
    · rcases lt_or_eq_of_le hq with b | b
      · obtain ⟨g, hg, g0, g1⟩ := cell_ex 4096 a.le (by rwa [z1])
        rw [pl_cell hz (by unfold gn; omega) g0 g1, hV g hg]
        have : V[g + 1]! = V[4096]! := by
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hg) with e | e
          · exact hV _ e
          · rw [show g + 1 = 4096 from e]
        rw [this]; ring
      · have := pl_cell (n := gn X) (z := zr X) (v := fun g => (V[g]! : ℝ) / 2 ^ 16) (x := q) (c := 4095) hz (by unfold gn; omega) (by rw [b, ← z1]; exact (hz 4095 (by unfold gn; omega)).le) (by rw [b, ← z1])
        rw [this, hV 4095 (by norm_num)]; ring
  rw [c p h, c _ le_rfl]

/-! ## The diagonal part of the certificate -/
theorem msum_eq (c : Cer) (k l : ℕ) : ∀ (n : ℕ) (z : ℤ), msum c k l n z = z + ∑ m ∈ range n, c.mat m k l
  | 0, z => by simp [msum]
  | n + 1, z => by rw [msum, msum_eq c k l n, sum_range_succ]; ring
theorem msum_cast (c : Cer) (k l : ℕ) : (msum c k l c.NM 0 : ℝ) = 2 ^ 32 * ∑ m ∈ range c.NM, ∑ r ∈ range c.R, c.ell m r k * c.ell m r l := by
  rw [msum_eq, zero_add]; push_cast; rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [← mat_eq]; field_simp
theorem lin_cast (c : Cer) (k : ℕ) : (c.lin k : ℝ) = 2 ^ 32 * (2 * ∑ r ∈ range c.R, (c.kap[r]! : ℝ) / 2 ^ 16 * c.ell 0 r k) := by
  unfold Cer.lin Cer.ell; rw [dot_eq, zero_add]; push_cast; rw [mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun r _ => by ring
theorem dg_eq (c : Cer) (x : ℝ) : c.cert.dg x = ∑ m ∈ range c.NM, ∑ r ∈ range c.R, c.cert.φ m r x * c.cert.φ m r x + 2 * ∑ r ∈ range c.R, (c.kap[r]! : ℝ) / 2 ^ 16 * c.cert.φ 0 r x := by
  unfold PartB.Cert.dg PartB.Cert.P
  simp only [Polynomial.Chebyshev.T_eval_one, mul_one]; rfl
/-- at the place `a` of the cell `k` of the certificate -/
theorem dg_at (c : Cer) {x : ℝ} {k : ℕ} {a : ℝ} (h : At (c.N.size - 1) (nd c.N) x k a) :
    2 ^ 32 * c.cert.dg x = (1 - a) ^ 2 * msum c k k c.NM 0 + 2 * (a * (1 - a)) * msum c k (k + 1) c.NM 0 + a ^ 2 * msum c (k + 1) (k + 1) c.NM 0 + ((1 - a) * c.lin k + a * c.lin (k + 1)) := by
  rw [dg_eq, msum_cast, msum_cast, msum_cast, lin_cast, lin_cast]
  have e : ∀ m r, c.cert.φ m r x = (1 - a) * c.ell m r k + a * c.ell m r (k + 1) := fun m r => h.2.2 _
  simp only [e]
  have e1 : ∑ m ∈ range c.NM, ∑ r ∈ range c.R, ((1 - a) * c.ell m r k + a * c.ell m r (k + 1)) * ((1 - a) * c.ell m r k + a * c.ell m r (k + 1)) =
      (1 - a) ^ 2 * ∑ m ∈ range c.NM, ∑ r ∈ range c.R, c.ell m r k * c.ell m r k + 2 * (a * (1 - a)) * ∑ m ∈ range c.NM, ∑ r ∈ range c.R, c.ell m r k * c.ell m r (k + 1) +
        a ^ 2 * ∑ m ∈ range c.NM, ∑ r ∈ range c.R, c.ell m r (k + 1) * c.ell m r (k + 1) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => sum_congr rfl fun r _ => by ring
  have e2 : ∑ r ∈ range c.R, (c.kap[r]! : ℝ) / 2 ^ 16 * ((1 - a) * c.ell 0 r k + a * c.ell 0 r (k + 1)) =
      (1 - a) * ∑ r ∈ range c.R, (c.kap[r]! : ℝ) / 2 ^ 16 * c.ell 0 r k + a * ∑ r ∈ range c.R, (c.kap[r]! : ℝ) / 2 ^ 16 * c.ell 0 r (k + 1) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => by ring
  rw [e1, e2]; ring
theorem dg_clamp (c : Cer) (hN : Inc c.N) {X : Array ℕ} (h : c.N[0]! = X[1]!) (p : ℝ) : c.cert.dg p = c.cert.dg (max p (nd X 1)) := by
  rw [dg_eq, dg_eq]; simp only [← cert_clamp c hN h]
/-- **convex on a cell of the certificate** -/
theorem dg_conv (c : Cer) (hN : Inc c.N) {k : ℕ} (hk : k < c.N.size - 1) {x0 x1 s : ℝ} (h0 : nd c.N k ≤ x0) (h1 : x1 ≤ nd c.N (k + 1)) (h01 : x0 ≤ x1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    c.cert.dg ((1 - s) * x0 + s * x1) ≤ (1 - s) * c.cert.dg x0 + s * c.cert.dg x1 := by
  have e : ∀ m r, c.cert.φ m r ((1 - s) * x0 + s * x1) = (1 - s) * c.cert.φ m r x0 + s * c.cert.φ m r x1 := fun m r => pl_sub hN.ord.2 hk h0 h1 h01 hs
  rw [dg_eq, dg_eq, dg_eq]; simp only [e]
  have a : ∑ m ∈ range c.NM, ∑ r ∈ range c.R, ((1 - s) * c.cert.φ m r x0 + s * c.cert.φ m r x1) * ((1 - s) * c.cert.φ m r x0 + s * c.cert.φ m r x1) ≤
      (1 - s) * ∑ m ∈ range c.NM, ∑ r ∈ range c.R, c.cert.φ m r x0 * c.cert.φ m r x0 + s * ∑ m ∈ range c.NM, ∑ r ∈ range c.R, c.cert.φ m r x1 * c.cert.φ m r x1 := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun m _ => sum_le_sum fun r _ => ?_
    nlinarith [mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 hs.2)) (sq_nonneg (c.cert.φ m r x0 - c.cert.φ m r x1))]
  have b : ∑ r ∈ range c.R, (c.kap[r]! : ℝ) / 2 ^ 16 * ((1 - s) * c.cert.φ 0 r x0 + s * c.cert.φ 0 r x1) =
      (1 - s) * ∑ r ∈ range c.R, (c.kap[r]! : ℝ) / 2 ^ 16 * c.cert.φ 0 r x0 + s * ∑ r ∈ range c.R, (c.kap[r]! : ℝ) / 2 ^ 16 * c.cert.φ 0 r x1 := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => by ring
  rw [b]; linarith
theorem dgU_ge {W a d0 d1 d2 l0 l1 : ℤ} (hW : 0 < W) {p : ℝ} (hp : p = (a : ℝ) / W) {y : ℝ}
    (hy : 2 ^ 32 * y = (1 - p) ^ 2 * d0 + 2 * (p * (1 - p)) * d1 + p ^ 2 * d2 + ((1 - p) * l0 + p * l1)) : 2 ^ 16 * y ≤ dgU d0 d1 d2 l0 l1 W a := by
  unfold dgU
  have k := Int.lt_ediv_add_one_mul_self ((W - a) * (W - a) * d0 + 2 * (a * (W - a)) * d1 + a * a * d2 + W * ((W - a) * l0 + a * l1)) (show 0 < 65536 * (W * W) by positivity)
  generalize ((W - a) * (W - a) * d0 + 2 * (a * (W - a)) * d1 + a * a * d2 + W * ((W - a) * l0 + a * l1)) / (65536 * (W * W)) = z at *
  have k : ((W - a) * (W - a) * d0 + 2 * (a * (W - a)) * d1 + a * a * d2 + W * ((W - a) * l0 + a * l1) : ℝ) < (z + 1) * (65536 * (W * W)) := by exact_mod_cast k
  have W0 : (0 : ℝ) < W := by exact_mod_cast hW
  have e : (2 ^ 32 * y) * (W * W) = (W - a) * (W - a) * d0 + 2 * (a * (W - a)) * d1 + a * a * d2 + W * ((W - a) * l0 + a * l1) := by rw [hy, hp]; field_simp
  rw [← e] at k
  have := lt_of_mul_lt_mul_right (by linarith : (2 ^ 16 * y) * (65536 * ((W : ℝ) * W)) < ((z : ℝ) + 1) * (65536 * (W * W))) (by positivity)
  push_cast; exact this.le

/-! ## The majorant at the fine points -/
/-- the clamped fine point `e` of the cell `i` -/
noncomputable def xe (X : Array ℕ) (i e : ℕ) : ℝ := (1 - (e : ℝ) / 4096) * xc X i + (e : ℝ) / 4096 * xc X (i + 1)
theorem mkU_ge (c : Cer) {X lN : Array ℕ} {V : Array ℤ} (hX : Inc X) (hN : Inc c.N) (cN : Cells X c.N lN) {D0 D1 Dl : Array ℤ}
    (h0 : ∀ k < c.N.size, D0[k]! = msum c k k c.NM 0) (h1 : ∀ k < c.N.size - 1, D1[k]! = msum c k (k + 1) c.NM 0) (hl : ∀ k < c.N.size, Dl[k]! = c.lin k)
    {i e : ℕ} (hi : i + 1 < X.size) (he : e ≤ 4096) :
    ((V[4096 * i + e]! : ℝ) + 2 ^ 16 * c.cert.dg (xe X i e)) / 13 + 2 ^ 26 ≤ ((mkU c.N X lN D0 D1 Dl V i)[e]! : ℕ) := by
  obtain ⟨n1, n2, n3⟩ := cN.cell i hi
  unfold mkU; dsimp only
  rw [map_range_get _ (by omega)]
  generalize lN[i]! = k at *
  rw [h0 k (by omega), h1 k (by omega), h0 (k + 1) (by omega), hl k (by omega), hl (k + 1) (by omega)]
  have hd := hN.2 k n1
  have hcl : cl X i ≤ cl X (i + 1) := max_le_max_right _ (hX.2 i hi).le
  have w1 : 0 < (c.N[k + 1]! - c.N[k]!) * 4096 := by omega
  have g1 : c.N[k]! * 4096 ≤ cl X i * (4096 - e) + cl X (i + 1) * e := by
    calc _ = c.N[k]! * (4096 - e) + c.N[k]! * e := by rw [← mul_add]; congr 1; omega
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ n2) (Nat.mul_le_mul_right _ (n2.trans hcl))
  have eN : (4096 : ℝ) ≠ 0 := by norm_num
  have q : (e : ℝ) / 4096 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by norm_num)).2 (by exact_mod_cast he)⟩
  have xl := xc_le hX hi
  have hxe : nd c.N k ≤ xe X i e ∧ xe X i e ≤ nd c.N (k + 1) := by
    have a := cl_node n2; have b := cl_node' n3
    unfold xe; constructor <;> nlinarith [mul_nonneg q.1 (sub_nonneg.2 xl), mul_nonneg (sub_nonneg.2 q.2) (sub_nonneg.2 xl)]
  have at' := at_cell hN.ord.2 (by omega : k < c.N.size - 1) hxe.1 hxe.2
  have hp : (xe X i e - nd c.N k) / (nd c.N (k + 1) - nd c.N k) = (((cl X i * (4096 - e) + cl X (i + 1) * e - c.N[k]! * 4096 : ℕ) : ℤ) : ℝ) / (((c.N[k + 1]! - c.N[k]!) * 4096 : ℕ) : ℤ) := by
    have d' : (c.N[k]! : ℝ) < c.N[k + 1]! := by exact_mod_cast hd
    have d'' := (sub_pos.2 d').ne'
    unfold xe xc nd
    rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_sub g1]; push_cast [Nat.cast_sub hd.le, Nat.cast_sub he]
    rw [div_eq_div_iff (by rw [← sub_div]; exact div_ne_zero d'' (by norm_num)) (mul_ne_zero d'' eN)]
    field_simp
  have key := dgU_ge (by exact_mod_cast w1) hp (dg_at c at')
  generalize dgU _ _ _ _ _ _ _ = z at *
  have k1 := Int.lt_ediv_add_one_mul_self (V[4096 * i + e]! + z) (show (0 : ℤ) < 13 by norm_num)
  have k2 := Int.self_le_toNat ((V[4096 * i + e]! + z) / 13 + 67108865)
  generalize (V[4096 * i + e]! + z) / 13 = y at *
  have k1 : (V[4096 * i + e]! + z : ℝ) < (y + 1) * 13 := by exact_mod_cast k1
  have k2 : (y : ℝ) + 67108865 ≤ ((y + 67108865).toNat : ℕ) := by exact_mod_cast k2
  refine le_trans ?_ k2
  rw [← le_sub_iff_add_le, div_le_iff₀ (by norm_num)]
  linarith

/-! ## The lines -/
theorem exc_ge (u : Array ℕ) (k0 n A B : ℕ) : ∀ (s z : ℕ), z ≤ exc u k0 n A B s z ∧ ∀ i < s, (u[k0 + i]! * n - (A * (n - i) + B * i) + (n - 1)) / n ≤ exc u k0 n A B s z
  | 0, z => ⟨le_rfl, fun i h => by omega⟩
  | s + 1, z => by
    obtain ⟨a, b⟩ := exc_ge u k0 n A B s (max z ((u[k0 + s]! * n - (A * (n - s) + B * s) + (n - 1)) / n))
    refine ⟨(le_max_left _ _).trans a, fun i h => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with e | e
    · exact b i e
    · subst e; exact (le_max_right _ _).trans a
theorem exc_ok (u : Array ℕ) (k0 : ℕ) {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    (u[k0 + i]! : ℝ) ≤ (1 - (i : ℝ) / n) * u[k0]! + (i : ℝ) / n * u[k0 + n]! + exc u k0 n u[k0]! u[k0 + n]! n 0 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases Nat.lt_or_eq_of_le hi with h | h
  · have a := (exc_ge u k0 n u[k0]! u[k0 + n]! n 0).2 i h
    generalize exc u k0 n u[k0]! u[k0 + n]! n 0 = E at *
    have b : u[k0 + i]! * n ≤ E * n + (u[k0]! * (n - i) + u[k0 + n]! * i) := by
      have := Nat.lt_div_mul_add (a := u[k0 + i]! * n - (u[k0]! * (n - i) + u[k0 + n]! * i) + (n - 1)) hn
      have := Nat.mul_le_mul_right n a
      omega
    have b : (u[k0 + i]! : ℝ) * n ≤ E * n + (u[k0]! * (n - i) + u[k0 + n]! * i) := by rw [← Nat.cast_sub hi]; exact_mod_cast b
    refine le_of_mul_le_mul_right (b.trans (le_of_eq ?_)) n0
    field_simp; ring
  · subst h
    rw [div_self n0.ne']; have : (0 : ℝ) ≤ exc u k0 i u[k0]! u[k0 + i]! i 0 := Nat.cast_nonneg _
    linarith
theorem ent_eq (u : Array ℕ) {l j e : ℕ} (hj : j < 2 ^ l) (he : e < 2) :
    ent u (2 * (2 ^ l + j) + e) = (if e = 0 then u[j * 2 ^ (12 - l)]! else u[j * 2 ^ (12 - l) + 2 ^ (12 - l)]!) +
      exc u (j * 2 ^ (12 - l)) (2 ^ (12 - l)) u[j * 2 ^ (12 - l)]! u[j * 2 ^ (12 - l) + 2 ^ (12 - l)]! (2 ^ (12 - l)) 0 := by
  unfold ent
  have h : (2 * (2 ^ l + j) + e) / 2 = 2 ^ l + j := by omega
  have g : Nat.log2 (2 ^ l + j) = l := (Nat.log2_eq_iff (by positivity)).2 ⟨by omega, by rw [pow_succ]; omega⟩
  dsimp only
  rw [h, g, Nat.add_sub_cancel_left, show (2 * (2 ^ l + j) + e) % 2 = e by omega]

theorem sing_get {α : Type} [Inhabited α] (a : α) : (#[a])[0]! = a := rfl
theorem mkM_get (c : Cer) (X lN : Array ℕ) (V : Array ℤ) (hN : 2 ≤ c.N.size) {i : ℕ} (hi : i + 1 < X.size) :
    ∃ D0 D1 Dl : Array ℤ, (∀ k < c.N.size, D0[k]! = msum c k k c.NM 0) ∧ (∀ k < c.N.size - 1, D1[k]! = msum c k (k + 1) c.NM 0) ∧ (∀ k < c.N.size, Dl[k]! = c.lin k) ∧
      ∀ q < 16384, ((mkM c X lN V)[i]!)[q]! = ent (mkU c.N X lN D0 D1 Dl V i) q := by
  refine ⟨_, _, _, fun k hk => map_range_get (fun k => msum c k k c.NM 0) hk, fun k hk => map_range_get (fun k => msum c k (k + 1) c.NM 0) hk, fun k hk => map_range_get (fun k => c.lin k) hk, fun q hq => ?_⟩
  unfold mkM; dsimp only
  rw [tri_one (fun _ _ => by simp) (by omega)]
  rw [sing_get]
  exact map_range_get _ hq

/-- **a side of the computed tables** -/
theorem side_M (c : Cer) {X lN : Array ℕ} {V : Array ℤ} (h0 : X[0]! = 0) (h3 : 3 ≤ X.size) (hX : Inc X) (hN : Inc c.N) (hN0 : c.N[0]! = X[1]!) (cN : Cells X c.N lN)
    {A : Iv} (hA : A.good X.size) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    2 ^ 16 * ((Sv X V (pt X A s) + c.cert.dg (pt X A s)) / 13) + 2 ^ 26 ≤
      (1 - s) * (((mkM c X lN V)[A.i]!)[2 * (2 ^ A.l + A.j)]! : ℕ) + s * (((mkM c X lN V)[A.i]!)[2 * (2 ^ A.l + A.j) + 1]! : ℕ) := by
  obtain ⟨hi, hl, hj⟩ := id hA
  obtain ⟨D0, D1, Dl, d0, d1, dl, hM⟩ := mkM_get c X lN V hN.1 hi
  have p1 : 2 ^ A.l ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hl
  rw [hM _ (by omega), hM _ (by omega), show 2 * (2 ^ A.l + A.j) = 2 * (2 ^ A.l + A.j) + 0 from rfl, ent_eq _ hj (by norm_num), add_zero, ent_eq _ hj (by norm_num), if_pos rfl, if_neg (by norm_num)]
  have hu := fun e (he : e ≤ 4096) => mkU_ge c (V := V) hX hN cN d0 d1 dl hi he
  generalize mkU c.N X lN D0 D1 Dl V A.i = u at *
  have e1 : 2 ^ A.l * 2 ^ (12 - A.l) = 4096 := by rw [← pow_add, show A.l + (12 - A.l) = 12 by omega]; norm_num
  have e1' : (2 : ℝ) ^ A.l * 2 ^ (12 - A.l) = 4096 := by exact_mod_cast e1
  have n0 : 0 < 2 ^ (12 - A.l) := by positivity
  have k4 : A.j * 2 ^ (12 - A.l) + 2 ^ (12 - A.l) ≤ 4096 := by
    rw [← e1, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  have hpl : A.pl s = (((A.j * 2 ^ (12 - A.l) : ℕ) : ℝ) + s * ((2 ^ (12 - A.l) : ℕ) : ℝ)) / 4096 := by
    unfold Iv.pl; rw [← e1']; push_cast; field_simp
  generalize A.j * 2 ^ (12 - A.l) = k0 at *; generalize 2 ^ (12 - A.l) = n at *
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  -- the fine cell
  obtain ⟨q, w, hq, hw, hsw⟩ : ∃ (q : ℕ) (w : ℝ), q + 1 ≤ n ∧ w ∈ Set.Icc (0 : ℝ) 1 ∧ s * n = q + w := by
    have sn0 : 0 ≤ s * n := mul_nonneg hs.1 n0'.le
    rcases lt_or_eq_of_le hs.2 with h | h
    · have : s * n < n := by nlinarith
      exact ⟨⌊s * n⌋₊, s * n - ⌊s * n⌋₊, Nat.succ_le_of_lt ((Nat.floor_lt sn0).2 this), ⟨sub_nonneg.2 (Nat.floor_le sn0), by linarith [Nat.lt_floor_add_one (s * n)]⟩, by ring⟩
    · exact ⟨n - 1, 1, by omega, by simp, by rw [h, Nat.cast_sub n0]; push_cast; ring⟩
  have hsw' : s = (1 - w) * ((q : ℝ) / n) + w * (((q + 1 : ℕ) : ℝ) / n) := by push_cast; field_simp; linarith
  have hx : pt X A s = (1 - w) * zr X (4096 * A.i + (k0 + q)) + w * zr X (4096 * A.i + (k0 + q) + 1) := by
    rw [add_assoc (4096 * A.i), zr_eq X _ (by omega), zr_eq X _ (by omega)]
    unfold pt; rw [hpl, hsw]; push_cast; ring
  have hx' : max (pt X A s) (nd X 1) = (1 - w) * xe X A.i (k0 + q) + w * xe X A.i (k0 + q + 1) := by
    have := max_pt h0 hX h3 hi (pl_mem hA hs)
    change max (pt X A s) (nd X 1) = _ at this
    rw [this]; unfold xe; rw [hpl, hsw]; push_cast; ring
  have hG : 4096 * A.i + (k0 + q) < gn X := by unfold gn; omega
  have hS : Sv X V (pt X A s) = (1 - w) * ((V[4096 * A.i + (k0 + q)]! : ℝ) / 2 ^ 16) + w * ((V[4096 * A.i + (k0 + q + 1)]! : ℝ) / 2 ^ 16) := by
    have hz := zr_lt hX
    unfold Sv
    rw [hx, pl_sub hz hG le_rfl le_rfl (hz _ hG).le hw]
    have a1 := pl_cell (v := fun g => (V[g]! : ℝ) / 2 ^ 16) hz hG le_rfl (hz _ hG).le
    have a2 := pl_cell (v := fun g => (V[g]! : ℝ) / 2 ^ 16) hz hG (hz _ hG).le le_rfl
    rw [a1, a2, div_self (sub_pos.2 (hz _ hG)).ne', sub_self, zero_div, show 4096 * A.i + (k0 + q + 1) = 4096 * A.i + (k0 + q) + 1 from rfl]; ring
  obtain ⟨n1, n2, n3⟩ := cN.cell A.i hi
  have xl := xc_le hX hi
  have hbd : ∀ e ≤ 4096, nd c.N lN[A.i]! ≤ xe X A.i e ∧ xe X A.i e ≤ nd c.N (lN[A.i]! + 1) := fun e he => by
    have a := cl_node n2; have b := cl_node' n3
    have q : (e : ℝ) / 4096 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by norm_num)).2 (by exact_mod_cast he)⟩
    unfold xe; constructor <;> nlinarith [mul_nonneg q.1 (sub_nonneg.2 xl), mul_nonneg (sub_nonneg.2 q.2) (sub_nonneg.2 xl)]
  have hD : c.cert.dg (pt X A s) ≤ (1 - w) * c.cert.dg (xe X A.i (k0 + q)) + w * c.cert.dg (xe X A.i (k0 + q + 1)) := by
    rw [dg_clamp c hN hN0, hx']
    refine dg_conv c hN (by omega : lN[A.i]! < c.N.size - 1) (hbd _ (by omega)).1 (hbd _ (by omega)).2 ?_ hw
    unfold xe; push_cast; nlinarith
  have u1 := mul_le_mul_of_nonneg_left (hu (k0 + q) (by omega)) (sub_nonneg.2 hw.2)
  have u2 := mul_le_mul_of_nonneg_left (hu (k0 + q + 1) (by omega)) hw.1
  have v1 := mul_le_mul_of_nonneg_left (exc_ok u k0 n0 (by omega : q ≤ n)) (sub_nonneg.2 hw.2)
  have v2 := mul_le_mul_of_nonneg_left (exc_ok u k0 n0 hq) hw.1
  rw [← add_assoc] at v2
  rw [Nat.cast_add, Nat.cast_add]
  generalize ((exc u k0 n u[k0]! u[k0 + n]! n 0 : ℕ) : ℝ) = E at *
  have fin : (1 - w) * ((1 - (q : ℝ) / n) * (u[k0]! : ℝ) + (q : ℝ) / n * u[k0 + n]! + E) + w * ((1 - ((q + 1 : ℕ) : ℝ) / n) * u[k0]! + ((q + 1 : ℕ) : ℝ) / n * u[k0 + n]! + E) =
      (1 - s) * ((u[k0]! : ℝ) + E) + s * (u[k0 + n]! + E) := by rw [hsw']; ring
  rw [← fin, hS]
  linarith
end SigmaFifteen.Tri.K
