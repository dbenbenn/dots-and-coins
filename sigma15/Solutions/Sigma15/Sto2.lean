import Solutions.Sigma15.Sto1
/-! # The pair table T: `TOK` -/
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Real Tri Tri.K

theorem mxx_le (f : ℕ → ℕ) : ∀ k a z : ℕ, z ≤ mxx f k a z ∧ ∀ i, a ≤ i → i < a + k → f i ≤ mxx f k a z
  | 0, a, z => ⟨le_rfl, fun i h1 h2 => by omega⟩
  | k + 1, a, z => by
    obtain ⟨h1, h2⟩ := mxx_le f k (a + 1) (max z (f a))
    refine ⟨(le_max_left _ _).trans h1, fun i x y => ?_⟩
    rcases Nat.eq_or_lt_of_le x with e | e
    · rw [← e]; exact (le_max_right _ _).trans h1
    · exact h2 i e (by omega)

theorem parts_ok {y w s lo hi : ℕ} (hw : 0 < w) (hs : 1 ≤ s) (hy : y ≤ lo) {x : ℝ} (h0 : (lo : ℝ) ≤ x) (h1 : x ≤ hi) (h2 : x ≤ y + w) :
    ∃ a, (parts y w s lo hi).1 ≤ a ∧ a ≤ (parts y w s lo hi).2 ∧ a < s ∧ (a : ℝ) ≤ (x - y) / w * s ∧ (x - y) / w * s ≤ a + 1 := by
  have w0 : (0 : ℝ) < w := by exact_mod_cast hw
  have s0 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have y0 : (y : ℝ) ≤ lo := by exact_mod_cast hy
  have hlh : lo ≤ hi := by exact_mod_cast h0.trans h1
  set v := (x - y) / w * s with hv
  have v0 : 0 ≤ v := by rw [hv]; exact mul_nonneg (div_nonneg (by linarith) w0.le) (by linarith)
  have v1 : v ≤ s := by
    have : (x - y) / w ≤ 1 := (div_le_one w0).2 (by linarith)
    rw [hv]; nlinarith
  have l0 : (((lo - y) * s / w : ℕ) : ℝ) ≤ v := by
    refine Nat.cast_div_le.trans ?_
    push_cast [Nat.cast_sub hy]
    rw [hv, div_mul_eq_mul_div]; gcongr
  have l1 : v ≤ ((((hi - y) * s + (w - 1)) / w : ℕ) : ℝ) := by
    have a : (hi - y) * s ≤ ((hi - y) * s + (w - 1)) / w * w := by
      have := Nat.lt_div_mul_add (a := (hi - y) * s + (w - 1)) hw
      omega
    have a : (((hi - y) * s : ℕ) : ℝ) ≤ (((hi - y) * s + (w - 1)) / w : ℕ) * w := by exact_mod_cast a
    rw [hv, div_mul_eq_mul_div, div_le_iff₀ w0]
    refine le_trans ?_ a
    push_cast [Nat.cast_sub (hy.trans hlh)]
    gcongr
  unfold parts
  dsimp only
  set A := (lo - y) * s / w
  set B := ((hi - y) * s + (w - 1)) / w
  have f0 := Nat.floor_le v0
  have f1 := (Nat.lt_floor_add_one v).le
  have fA : A ≤ ⌊v⌋₊ := Nat.le_floor l0
  rcases le_or_gt ⌊v⌋₊ (max (min (s - 1) A) (min (s - 1) (B - 1))) with c | c
  · refine ⟨⌊v⌋₊, (min_le_right _ _).trans fA, c, ?_, f0, f1⟩
    have := le_max_iff.1 c; omega
  · refine ⟨max (min (s - 1) A) (min (s - 1) (B - 1)), le_max_left _ _, le_rfl, by omega, (Nat.cast_le.2 c.le).trans f0, ?_⟩
    have z : ⌊v⌋₊ ≤ s := Nat.floor_le_of_le v1
    have fB : ⌊v⌋₊ ≤ B := Nat.floor_le_of_le l1
    rcases le_total s B with k | k
    · have : s ≤ max (min (s - 1) A) (min (s - 1) (B - 1)) + 1 := by omega
      exact v1.trans (by exact_mod_cast this)
    · have : B ≤ max (min (s - 1) A) (min (s - 1) (B - 1)) + 1 := by omega
      exact l1.trans (by exact_mod_cast this)

theorem uniq {Q : Tab} (hQ : Q.OK) {c k : ℕ} (hc : c + 1 < Q.Y.size) (hk : k + 1 < Q.Y.size) {x0 x1 : ℕ} (h : x0 < x1 ∨ x0 = x1 ∧ x0 = Q.Y[0]!)
    (a0 : Q.Y[c]! ≤ x0) (a1 : x1 ≤ Q.Y[c + 1]!) (b0 : Q.Y[k]! ≤ x0) (b1 : x1 ≤ Q.Y[k + 1]!) : c = k := by
  have m : ∀ i j, i ≤ j → j < Q.Y.size → Q.Y[i]! ≤ Q.Y[j]! := fun i j h => by
    induction j, h using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih => intro h; exact (ih (by omega)).trans (hQ.inc.2 j h).le
  have aux : ∀ c k, c + 1 < Q.Y.size → k + 1 < Q.Y.size → x1 ≤ Q.Y[c + 1]! → Q.Y[k]! ≤ x0 → ¬ c < k := fun c k hc hk a1 b0 l => by
    have q := m (c + 1) k l (by omega)
    rcases h with h | ⟨h, h'⟩
    · omega
    · have := m 1 (c + 1) (by omega) hc
      have := hQ.inc.2 0 (by omega)
      simp only [zero_add] at this
      omega
  have := aux c k hc hk a1 b0
  have := aux k c hk hc b1 a0
  omega

section
variable {Q : Tab} {X lT : Array ℕ}
theorem ptn_cast {A : Iv} (hA : A.good X.size) {e : ℕ} (he : e < 2) : (ptn X A.i A.l A.j e : ℝ) = 2 ^ 40 * max ((1 - A.pl e) * nd X A.i + A.pl e * nd X (A.i + 1)) (nd X 1) := by
  obtain ⟨h1, h2, h3⟩ := hA
  have e1 : 2 ^ A.l * 2 ^ (12 - A.l) = 4096 := by rw [← pow_add, show A.l + (12 - A.l) = 12 by omega]; norm_num
  have le : (A.j + e) * 2 ^ (12 - A.l) ≤ 4096 := by rw [← e1]; exact Nat.mul_le_mul_right _ (by omega)
  have c : (((A.j + e) * 2 ^ (12 - A.l) : ℕ) : ℝ) = 4096 * A.pl e := by
    have e2 : (2 : ℝ) ^ A.l * 2 ^ (12 - A.l) = 4096 := by exact_mod_cast e1
    unfold Iv.pl; push_cast; rw [← e2]; field_simp
  unfold ptn; dsimp only
  rw [Nat.cast_max, mul_max_of_nonneg _ _ (by positivity)]
  congr 1
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub le, c]; unfold nd; push_cast; ring
  · unfold nd; push_cast; ring
theorem pt_ptn (hX : Inc X) {A : Iv} (hA : A.good X.size) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (ptn X A.i A.l A.j 0 : ℝ) ≤ 2 ^ 40 * max (pt X A s) (nd X 1) ∧ 2 ^ 40 * max (pt X A s) (nd X 1) ≤ ptn X A.i A.l A.j 1 := by
  have m : nd X A.i ≤ nd X (A.i + 1) := by have := (hX.2 _ hA.1).le; unfold nd; gcongr
  have p : (0 : ℝ) < 2 ^ A.l := by positivity
  have p0 : A.pl (0 : ℕ) ≤ A.pl s := by unfold Iv.pl; gcongr; simpa using hs.1
  have p1 : A.pl s ≤ A.pl (1 : ℕ) := by unfold Iv.pl; gcongr; simpa using hs.2
  rw [ptn_cast hA (by norm_num), ptn_cast hA (by norm_num)]
  unfold pt
  constructor <;> gcongr 2 ^ 40 * max ?_ _
  · nlinarith [mul_nonneg (sub_nonneg.2 p0) (sub_nonneg.2 m)]
  · nlinarith [mul_nonneg (sub_nonneg.2 p1) (sub_nonneg.2 m)]

/-- a part found by the program contains the point -/
theorem parts_pt (hQ : Q.OK) (h0 : Q.Y[0]! = X[1]!) (hX : Inc X) {A : Iv} (hA : A.good X.size) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {c : ℕ} (hc : c + 1 < Q.Y.size)
    (a0 : Q.Y[c]! ≤ cl X A.i) (a1 : cl X (A.i + 1) ≤ Q.Y[c + 1]!) {k : ℕ} (hk : 1 ≤ k) :
    nd Q.Y c ≤ max (pt X A s) (nd X 1) ∧ max (pt X A s) (nd X 1) ≤ nd Q.Y (c + 1) ∧
    ∃ a, (parts (Q.Y[c]! * 4096) ((Q.Y[c + 1]! - Q.Y[c]!) * 4096) k (ptn X A.i A.l A.j 0) (ptn X A.i A.l A.j 1)).1 ≤ a ∧
      a ≤ (parts (Q.Y[c]! * 4096) ((Q.Y[c + 1]! - Q.Y[c]!) * 4096) k (ptn X A.i A.l A.j 0) (ptn X A.i A.l A.j 1)).2 ∧ a < k ∧
      (a : ℝ) ≤ plc Q.Y c (max (pt X A s) (nd X 1)) * k ∧ plc Q.Y c (max (pt X A s) (nd X 1)) * k ≤ a + 1 := by
  have lt := hQ.inc.2 c hc
  obtain ⟨b0, b1⟩ := pt_ptn hX hA hs
  have pm := pl_mem hA hs
  have m : nd X A.i ≤ nd X (A.i + 1) := by have := (hX.2 _ hA.1).le; unfold nd; gcongr
  have c0 : ∀ i, (cl X i : ℝ) / 2 ^ 28 = max (nd X i) (nd X 1) := fun i => by
    unfold cl nd; rw [Nat.cast_max, max_div_div_right (by positivity)]
  have d0 : nd Q.Y c ≤ max (nd X A.i) (nd X 1) := by rw [← c0]; unfold nd; gcongr
  have d1 : max (nd X (A.i + 1)) (nd X 1) ≤ nd Q.Y (c + 1) := by rw [← c0]; unfold nd; gcongr
  have e0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, nd X A.i ≤ (1 - u) * nd X A.i + u * nd X (A.i + 1) := fun u hu => by nlinarith [mul_nonneg hu.1 (sub_nonneg.2 m)]
  have f0 : nd Q.Y c ≤ max (pt X A s) (nd X 1) := d0.trans (max_le_max_right _ (e0 _ pm))
  have f1 : max (pt X A s) (nd X 1) ≤ nd Q.Y (c + 1) := le_trans (max_le_max_right _ (by unfold pt; nlinarith [mul_nonneg (sub_nonneg.2 pm.2) (sub_nonneg.2 m)])) d1
  refine ⟨f0, f1, ?_⟩
  set x := max (pt X A s) (nd X 1)
  have ylo : Q.Y[c]! * 4096 ≤ ptn X A.i A.l A.j 0 := by
    have : ((Q.Y[c]! * 4096 : ℕ) : ℝ) ≤ ptn X A.i A.l A.j 0 := by
      rw [ptn_cast hA (by norm_num)]
      have q := d0.trans (max_le_max_right (nd X 1) (e0 _ (pl_mem hA (s := ((0 : ℕ) : ℝ)) (by simp))))
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left q (by positivity : (0 : ℝ) ≤ 2 ^ 40))
      unfold nd; push_cast; ring
    exact_mod_cast this
  have wc : (((Q.Y[c + 1]! - Q.Y[c]!) * 4096 : ℕ) : ℝ) = 2 ^ 40 * (nd Q.Y (c + 1) - nd Q.Y c) := by unfold nd; push_cast [Nat.cast_sub lt.le]; ring
  have yc : ((Q.Y[c]! * 4096 : ℕ) : ℝ) = 2 ^ 40 * nd Q.Y c := by unfold nd; push_cast; ring
  obtain ⟨a, r0, r1, r2, r3, r4⟩ := parts_ok (y := Q.Y[c]! * 4096) (w := (Q.Y[c + 1]! - Q.Y[c]!) * 4096) (s := k) (by omega) hk ylo b0 b1 (by rw [yc, wc]; linarith)
  have pe : (2 ^ 40 * x - ((Q.Y[c]! * 4096 : ℕ) : ℝ)) / (((Q.Y[c + 1]! - Q.Y[c]!) * 4096 : ℕ) : ℝ) = plc Q.Y c x := by
    rw [wc, yc]; unfold plc; rw [← mul_sub, mul_div_mul_left _ _ (by positivity)]
  rw [pe] at r3 r4
  exact ⟨a, r0, r1, r2, r3, r4⟩

theorem val_tok {c c' a b t : ℕ} {u v g : ℝ} {R : ℕ} (h : Q.rz c c' a b t ≤ R) :
    2 ^ 16 * Q.val c c' a b t u v g + 2 * Q.oT ≤ (1 - g) * bl (tvv Q.tv t) c c' u v + g * bl (tvv Q.tv (t + 1)) c c' u v + 2 * R := by
  have : (Q.rz c c' a b t : ℝ) ≤ R := by exact_mod_cast h
  unfold Tab.val
  rw [mul_div_cancel₀ _ (by positivity)]; linarith

/-- **The table is what the triangle check needs.** -/
theorem tok (hQ : Q.OK) (h00 : X[0]! = 0) (h0 : Q.Y[0]! = X[1]!) (hX : Inc X) (hl : cells X Q.Y lT = true) : TOK X Q.Y Q.oT Q.tv (Q.raise X lT) Q.T := by
  have n0 : nd Q.Y 0 = nd X 1 := by unfold nd; rw [h0]
  have p1 : 0 < nd X 1 := by
    have := hX.2 0 (by have := hX.1; omega)
    rw [h00] at this; unfold nd; simp only [zero_add] at this; positivity
  refine ⟨fun p q θ _ _ => ?_, ?_⟩
  · unfold Tab.T; rw [n0]; simp only [max_assoc, max_self]
  intro A B hA hB hBA s hs s' hs' hq hqp t0 t t1 ht0 ht1 ht2 g hg c c' hc hc' a0 a1 b0 b1
  -- the cells of the program
  unfold cells at hl
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq, Nat.ble_eq] at hl
  have L : ∀ {i c : ℕ}, i + 1 < X.size → c + 1 < Q.Y.size → Q.Y[c]! ≤ cl X i → cl X (i + 1) ≤ Q.Y[c + 1]! → lT[i]! = c := fun {i c} hi hc a0 a1 => by
    obtain ⟨⟨k1, k2⟩, k3⟩ := hl.1.2 i (by omega)
    refine (uniq hQ hc k1 ?_ a0 a1 k2 k3).symm
    have := hX.2 i hi
    rcases Nat.eq_zero_or_pos i with e | e
    · subst e; right; unfold cl; rw [h00, h0]; simp
    · left
      have m : X[1]! ≤ X[i]! := by
        clear a0 a1 k1 k2 k3 this
        induction i, e using Nat.le_induction with
        | base => exact le_rfl
        | succ i _ ih => exact (ih (by omega)).trans (hX.2 i (by omega)).le
      unfold cl; rw [max_eq_left m, max_eq_left (m.trans this.le)]; exact this
  have lA := L hA.1 hc a0 a1; have lB := L hB.1 hc' b0 b1
  have hcc : c' ≤ c := by
    have := hl.2 A.i (by have := hA.1; omega) |>.2 B.i (by omega)
    rw [lA, lB] at this; exact this
  have sp1 := hQ.sp c c'
  obtain ⟨u0, u1, a, ha0, ha1, ha2, ha3, ha4⟩ := parts_pt hQ h0 hX hA hs hc a0 a1 sp1
  obtain ⟨v0, v1, b, hb0, hb1, hb2, hb3, hb4⟩ := parts_pt hQ h0 hX hB hs' hc' b0 b1 sp1
  set p := max (pt X A s) (nd X 1) with hp
  set q := max (pt X B s') (nd X 1) with hqd
  have hqp' : q ≤ p := max_le_max_right _ hqp
  have t2 : t < 1024 := by omega
  have mz := fun a b => hQ.mz c c' a b t0 t t1 ht0 ht1 ht2
  have R : Q.mzs c c' a b t0 t1 ≤ Q.raise X lT A.i A.l A.j B.i B.l B.j t0 t1 := by
    unfold Tab.raise
    rw [lA, lB]
    dsimp only
    split_ifs with hs1
    · have : a = 0 := by omega
      have : b = 0 := by omega
      subst a b; unfold Tab.mzs; simp
    · refine le_trans ?_ ((mxx_le _ _ _ _).2 a ha0 (by omega))
      exact (mxx_le (fun b => Q.mzs c c' a b t0 t1) _ _ _).2 b hb0 (by omega)
  have done : ∀ a b, Q.Rep p q ((t + g) * π / 1024) c c' a b t g → Q.mz c c' a b t0 t1 ≤ Q.raise X lT A.i A.l A.j B.i B.l B.j t0 t1 → _ := fun a b h hr => by
    have k := Q.T_le (p := pt X A s) (q := pt X B s') (by rw [n0]; exact h)
    rw [n0] at k
    exact (add_le_add (mul_le_mul_of_nonneg_left k (by positivity : (0 : ℝ) ≤ 2 ^ 16)) le_rfl).trans (val_tok ((mz a b).trans hr))
  by_cases hab : c = c' ∧ a < b
  · -- only at a common end
    obtain ⟨rfl, hab⟩ := hab
    have k0 : (0 : ℝ) ≤ Q.sp c c := Nat.cast_nonneg _
    have pq : plc Q.Y c q * Q.sp c c ≤ plc Q.Y c p * Q.sp c c := by
      refine mul_le_mul_of_nonneg_right ?_ k0
      unfold plc; exact div_le_div_of_nonneg_right (by linarith) (by linarith [nd_lt hQ hc])
    have ab : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    refine done b a ⟨le_rfl, hc, hb2, ha2, fun _ => hab.le, t2, hg, rfl, ⟨hb3.trans pq, ?_⟩, ⟨?_, pq.trans ha4⟩⟩ ?_
    · linarith
    · linarith
    · unfold Tab.mzs at R; simpa [hab] using R
  · refine done a b ⟨hcc, hc, ha2, hb2, fun h => ?_, t2, hg, rfl, ⟨ha3, ha4⟩, ⟨hb3, hb4⟩⟩ ?_
    · by_contra k; exact hab ⟨h, by omega⟩
    · unfold Tab.mzs at R
      rwa [if_neg (by simpa using hab)] at R
end
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.tok
