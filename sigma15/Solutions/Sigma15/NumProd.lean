import Solutions.Sigma15.NumRevB
import Solutions.Sigma15.NumPair
/-!
# The integer checker: products in one direction, proof
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs

variable {F : Fmt} {W : ℕ}
/-- lanes of the sums in one direction -/
def PT.P1 (F : Fmt) (a b : Der → ℕ) (x : PT) (k : ℤ) : ℕ := if x.1.neg then 0 else x.1.up * cc F.n (ln F (a x.2.1)) (ln F (b x.2.2)) k
def PT.N1 (F : Fmt) (a b : Der → ℕ) (x : PT) (k : ℤ) : ℕ := if x.1.neg then x.1.dn * cc F.n (ln F (a x.2.1)) (ln F (b x.2.2)) k else 0
def PT.L1 (F : Fmt) (x : PT) (k : ℤ) : ℕ :=
  x.1.up * ((cc F.n (ln F x.2.1.dl) (ln F x.2.2.gr0) k + cc F.n (ln F x.2.1.rs) (ln F x.2.2.up) k + cc F.n (ln F x.2.1.up) (ln F x.2.2.rs) k) * 2 ^ 6 +
    cc F.n (ln F x.2.1.gr) (ln F x.2.2.dv) k)
def PT.C1 (F : Fmt) (x : PT) (k : ℤ) : ℕ := x.1.up * cc F.n (ln F x.2.1.w) (ln F x.2.2.wt) k
theorem PT.P_eq (a b : Der → ℕ) (x : PT) (k : ℤ) : x.P F a b k = x.P1 F a b k + x.P1 F a b (-k) := by unfold PT.P PT.P1 c2; split_ifs <;> ring
theorem PT.N_eq (a b : Der → ℕ) (x : PT) (k : ℤ) : x.N F a b k = x.N1 F a b k + x.N1 F a b (-k) := by unfold PT.N PT.N1 c2; split_ifs <;> ring
theorem PT.L_eq (x : PT) (k : ℤ) : x.L F k = x.L1 F k + x.L1 F (-k) := by unfold PT.L PT.L1 c2; ring
theorem PT.C_eq (x : PT) (k : ℤ) : x.C F k = x.C1 F k + x.C1 F (-(k + 1)) := by unfold PT.C PT.C1; ring

/-- one product -/
theorem mul1 (hF : F.OKw) {m : ℕ} (hm : F.n = 2 ^ m) {a b M N : ℕ} (h : LaneBd F a M) (hM : M < 2 ^ 63) (h' : LaneBd F b N) (hN : N < 2 ^ 63) :
    CgS hF ((revB F m a) <<' F.w *' b) (cc F.n (ln F a) (ln F b)) := by
  have e : revB F m a = rev F F.n a 0 := by
    obtain ⟨f, rfl, hf⟩ := h
    have hb : ∀ i < F.n, f i < 2 ^ F.w := fun i hi => (hf i hi).trans_lt (by have := hF.big' hM; omega)
    rw [revB_val hF hm hb, rev_val F.n f 0 hb, zero_mul, zero_add]
    unfold val
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    dsimp only
    rw [← pow_mul, show F.n - 1 - (F.n - 1 - i) = i by omega]
  rw [e, mul', shl']; exact (h.ln hF hM).mul_revS hF hM (h'.ln hF hN)

theorem Inv.add1 (hF : F.OKw) (hW : W ≤ 2 ^ 15 + 1) {m : ℕ} (hm : F.n = 2 ^ m) {t : Prods} {p n : Fin 4 → ℤ → ℕ} {l c : ℤ → ℕ} (h : Inv hF t p n l c) {x : PT} (hX : x.2.1.BdW F W) (hY : x.2.2.BdW F W) :
    Inv hF (t.add1 x.1 (x.2.1.revB F m) x.2.2) (fun q k => p q k + x.P1 F (cA q) (cB q) k) (fun q k => n q k + x.N1 F (cA q) (cB q) k)
      (fun k => l k + x.L1 F k) (fun k => c k + x.C1 F k) := by
  obtain ⟨K, X, Y⟩ := x
  dsimp only at hX hY ⊢
  have hT := hF.T12
  have t1 : F.T < 2 ^ 63 := by omega
  have t2 : W < 2 ^ 63 := by omega
  have hl := h.l.add ((((((mul1 hF hm hX.dl (by norm_num) hY.gr0 t1).add (mul1 hF hm hX.rs (by norm_num) hY.up t1)).add
    (mul1 hF hm hX.up t1 hY.rs (by norm_num))).smul (2 ^ 6)).add (mul1 hF hm hX.gr t1 hY.dv (by norm_num))).smul' K.up)
  have hc := h.c.add ((mul1 hF hm hX.w t2 hY.wt t2).smul' K.up)
  have s00 := mul1 hF hm hX.m0 t1 hY.m0 t1
  have s01 := mul1 hF hm hX.m0 t1 hY.m1 t1
  have s10 := mul1 hF hm hX.m1 t1 hY.m0 t1
  have s11 := mul1 hF hm hX.m1 t1 hY.m1 t1
  have hl' : CgS hF (t.l +' K.up *' (((X.revB F m).dl *' Y.gr0 +' (X.revB F m).rs *' Y.up +' (X.revB F m).up *' Y.rs) <<' 6 +' (X.revB F m).gr *' Y.dv)) (fun k => l k + PT.L1 F (K, X, Y) k) := by
    rw [shl' _ 6]; exact hl
  have hc' : CgS hF (t.c +' K.up *' ((X.revB F m).w *' Y.wt)) (fun k => c k + PT.C1 F (K, X, Y) k) := hc
  have z : ∀ {a : ℕ} {f : ℤ → ℕ}, CgS hF a f → CgS hF a fun k => f k + 0 := fun h => h
  unfold Prods.add1
  cases e : K.neg
  · refine ⟨h.p00.add (s00.smul' K.up) |>.congr fun k => ?_, h.p01.add (s01.smul' K.up) |>.congr fun k => ?_, h.p10.add (s10.smul' K.up) |>.congr fun k => ?_,
      h.p11.add (s11.smul' K.up) |>.congr fun k => ?_, (z h.n00).congr fun k => ?_, (z h.n01).congr fun k => ?_, (z h.n10).congr fun k => ?_, (z h.n11).congr fun k => ?_, hl', hc'⟩
    all_goals simp [PT.P1, PT.N1, e, cA, cB]
  · refine ⟨(z h.p00).congr fun k => ?_, (z h.p01).congr fun k => ?_, (z h.p10).congr fun k => ?_, (z h.p11).congr fun k => ?_, h.n00.add (s00.smul' K.dn) |>.congr fun k => ?_,
      h.n01.add (s01.smul' K.dn) |>.congr fun k => ?_, h.n10.add (s10.smul' K.dn) |>.congr fun k => ?_, h.n11.add (s11.smul' K.dn) |>.congr fun k => ?_, hl', hc'⟩
    all_goals simp [PT.P1, PT.N1, e, cA, cB]
theorem Inv.prods1 (hF : F.OKw) (hW : W ≤ 2 ^ 15 + 1) {m : ℕ} (hm : F.n = 2 ^ m) (S : List PT) (hS : ∀ x ∈ S, x.2.1.BdW F W ∧ x.2.2.BdW F W) {t : Prods} {p n : Fin 4 → ℤ → ℕ} {l c : ℤ → ℕ}
    (h : Inv hF t p n l c) :
    Inv hF (prods1 (S.map fun x => (x.1, x.2.1.revB F m, x.2.2)) t) (fun q k => p q k + (S.map fun x => x.P1 F (cA q) (cB q) k).sum) (fun q k => n q k + (S.map fun x => x.N1 F (cA q) (cB q) k).sum)
      (fun k => l k + (S.map fun x => x.L1 F k).sum) (fun k => c k + (S.map fun x => x.C1 F k).sum) := by
  induction S generalizing t p n l c with
  | nil => exact h.congr (by simp) (by simp) (by simp) (by simp)
  | cons x S ih =>
    have hx := hS x (by simp)
    refine (ih (fun y hy => hS y (by simp [hy])) (h.add1 hF hW hm hx.1 hx.2)).congr ?_ ?_ ?_ ?_ <;> intros <;> simp only [List.map_cons, List.sum_cons, add_assoc]

theorem CgS.symB {hF : F.OKw} {m : ℕ} (hm : F.n = 2 ^ m) {a M : ℕ} {f : ℤ → ℕ} (h : CgS hF a f) (hf : ∀ i, f i ≤ M) (hM : M < 2 ^ 63) : CgS hF (Num.symB F m a) fun k => f k + f (-k) := by
  have p := h.pk hf hM
  have q := ((p.revB hF hm hM).cgS hF).rot 1 (-1) ⟨0, by norm_num⟩
  have := (p.cgS hF).add q
  simp only [Num.symB, add', mod', shl']
  rw [mul_one] at this
  exact this.congr fun k => by congr 2; ring
theorem CgS.bothC {hF : F.OKw} {m : ℕ} (hm : F.n = 2 ^ m) {a M : ℕ} {f : ℤ → ℕ} (h : CgS hF a f) (hf : ∀ i, f i ≤ M) (hM : M < 2 ^ 63) : CgS hF ((fun b => b +' Num.revB F m b) (a %' F.BN)) fun k => f k + f (-(k + 1)) := by
  have p := h.pk hf hM
  exact (p.cgS hF).add ((p.revB hF hm hM).cgS hF)
/-- the sums in both directions -/
theorem prods1_both (hF : F.OKw) (hW : W ≤ 2 ^ 15 + 1) {m : ℕ} (hm : F.n = 2 ^ m) (L : List PT) (hL : ∀ x ∈ L, x.2.1.BdW F W ∧ x.2.2.BdW F W) (hup : (L.map fun x => x.1.up).sum ≤ 2 ^ 16)
    (hd : ∀ x ∈ L, x.1.neg = true → x.1.dn ≤ x.1.up) :
    Inv hF ((Num.prods1 (L.map fun x => (x.1, x.2.1.revB F m, x.2.2)) Prods.zero).both F m) (fun q k => (L.map fun x => x.P F (cA q) (cB q) k).sum) (fun q k => (L.map fun x => x.N F (cA q) (cB q) k).sum)
      (fun k => (L.map fun x => x.L F k).sum) (fun k => (L.map fun x => x.C F k).sum) := by
  have I := ((Inv.zero hF).prods1 hF hW hm L hL).congr (fun q k => Nat.zero_add _) (fun q k => Nat.zero_add _) (fun k => Nat.zero_add _) (fun k => Nat.zero_add _)
  have bP : ∀ q k, (L.map fun x => x.P1 F (cA q) (cB q) k).sum ≤ 2 ^ 16 * (3072 * 2 ^ 24) := fun q k => list_le (fun x hx => le_trans (by rw [x.P_eq]; omega) (PT.P_le hF (hL x hx).1 (hL x hx).2 q k)) hup
  have bN : ∀ q k, (L.map fun x => x.N1 F (cA q) (cB q) k).sum ≤ 2 ^ 16 * (3072 * 2 ^ 24) := fun q k => list_le (fun x hx => le_trans (by rw [x.N_eq]; omega) (PT.N_le hF (hL x hx).1 (hL x hx).2 (hd x hx) q k)) hup
  have bL : ∀ k, (L.map fun x => x.L1 F k).sum ≤ 2 ^ 16 * (3072 * 1638400 * 2 ^ 12) := fun k => list_le (fun x hx => le_trans (by rw [x.L_eq]; omega) (PT.L_le hF (hL x hx).1 (hL x hx).2 k)) hup
  have bC : ∀ k, (L.map fun x => x.C1 F k).sum ≤ 2 ^ 16 * (3073 * 2 ^ 30) := fun k => list_le (fun x hx => le_trans (by rw [x.C_eq]; omega) (PT.C_le hF hW (hL x hx).1 (hL x hx).2 k)) hup
  have eP : ∀ (f g : PT → ℤ → ℕ) (k k' : ℤ), (∀ x : PT, f x k = g x k + g x k') → (L.map fun x => g x k).sum + (L.map fun x => g x k').sum = (L.map fun x => f x k).sum := fun f g k k' h => by
    rw [← List.sum_map_add]; exact congrArg _ (List.map_congr_left fun x _ => (h x).symm)
  have n1 : 2 ^ 16 * (3072 * 2 ^ 24) < 2 ^ 63 := by norm_num
  exact ⟨(I.p00.symB hm (bP 0) n1).congr fun k => eP _ _ _ _ fun x => x.P_eq _ _ k, (I.p01.symB hm (bP 1) n1).congr fun k => eP _ _ _ _ fun x => x.P_eq _ _ k,
    (I.p10.symB hm (bP 2) n1).congr fun k => eP _ _ _ _ fun x => x.P_eq _ _ k, (I.p11.symB hm (bP 3) n1).congr fun k => eP _ _ _ _ fun x => x.P_eq _ _ k,
    (I.n00.symB hm (bN 0) n1).congr fun k => eP _ _ _ _ fun x => x.N_eq _ _ k, (I.n01.symB hm (bN 1) n1).congr fun k => eP _ _ _ _ fun x => x.N_eq _ _ k,
    (I.n10.symB hm (bN 2) n1).congr fun k => eP _ _ _ _ fun x => x.N_eq _ _ k, (I.n11.symB hm (bN 3) n1).congr fun k => eP _ _ _ _ fun x => x.N_eq _ _ k,
    (I.l.symB hm bL (by norm_num)).congr fun k => eP _ _ _ _ fun x => x.L_eq k, (I.c.bothC hm bC (by norm_num)).congr fun k => eP _ _ _ _ fun x => x.C_eq k⟩

/-- **All products of a pair of cells against the table**: as `tabOK_sound`, products in one direction. -/
theorem tabOK1_sound {F : Fmt} (hF : F.OKs) {m : ℕ} (hm : F.n = 2 ^ m) (L : List (Coef × Der × Der)) (hL : ∀ x ∈ L, x.2.1.BdS F ∧ x.2.2.BdS F) (hup : (L.map fun x => x.1.up).sum ≤ 2 ^ 16)
    {o t00 t01 t10 t11 : ℕ} (ho : o ≤ 2 ^ 61)
    (ht : LaneBd F t00 (2 ^ 62) ∧ LaneBd F t01 (2 ^ 62) ∧ LaneBd F t10 (2 ^ 62) ∧ LaneBd F t11 (2 ^ 62))
    (h : tabOK F ((prods1 (L.map fun x => (x.1, x.2.1.revB F m, x.2.2)) Prods.zero).both F m) o t00 t01 t10 t11 = true) {u : ℝ} (hu : 0 ≤ u)
    (K : ℕ → ℝ) (hK : ∀ j (hj : j < L.length), (L[j]).1.For u (K j)) {p p' g : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    ∑ j : Fin L.length, two F.n ((L[j]).2.1.strS F) ((L[j]).2.2.strS F) (K j) p p' k g ≤
      u * ((1 - p) * (1 - p') * ang (tabR F o t00) k g + (1 - p) * p' * ang (tabR F o t01) k g + p * (1 - p') * ang (tabR F o t10) k g + p * p' * ang (tabR F o t11) k g) := by
  have hF' := hF.okw.1
  have hTr : (0 : ℝ) < F.T := by exact_mod_cast hF'.T_pos
  have hnr : (0 : ℝ) < F.n := by have := hF.n64; exact_mod_cast (show 0 < F.n by omega)
  rcases hu.eq_or_lt with rfl | hu0
  · -- all coefficients vanish
    rw [zero_mul]
    refine (sum_eq_zero fun j _ => ?_).le
    have : K j = 0 := by
      rcases hK j j.2 with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> rw [mul_zero] at * <;> linarith
    rw [two, this]; simp
  have hd : ∀ x ∈ L, x.1.neg = true → x.1.dn ≤ x.1.up := by
    intro x hx hn
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rcases hK j hj with ⟨e, -⟩ | ⟨-, a, b⟩
    · rw [hn] at e; cases e
    · exact_mod_cast le_of_mul_le_mul_right (a.trans b) hu0
  have I := prods1_both hF' le_rfl hm L hL hup hd
  have bP : ∀ q k, (L.map fun x => PT.P F (cA q) (cB q) x k).sum ≤ 2 ^ 16 * (3072 * 2 ^ 24) := fun q k => list_le (fun x hx => PT.P_le hF' (hL x hx).1 (hL x hx).2 q k) hup
  have bN : ∀ q k, (L.map fun x => PT.N F (cA q) (cB q) x k).sum ≤ 2 ^ 16 * (3072 * 2 ^ 24) := fun q k => list_le (fun x hx => PT.N_le hF' (hL x hx).1 (hL x hx).2 (hd x hx) q k) hup
  have bL : ∀ k, (L.map fun x => PT.L F x k).sum ≤ 2 ^ 16 * (3072 * 1638400 * 2 ^ 12) := fun k => list_le (fun x hx => PT.L_le hF' (hL x hx).1 (hL x hx).2 k) hup
  have bC : ∀ k, (L.map fun x => PT.C F x k).sum ≤ 2 ^ 16 * (3073 * 2 ^ 30) := fun k => list_le (fun x hx => PT.C_le hF' le_rfl (hL x hx).1 (hL x hx).2 k) hup
  obtain ⟨t0, t1, t2, t3⟩ := ht
  simp only [tabOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have c0 := corner hF' I.p00 I.n00 I.l I.c (bP 0) (bN 0) bL bC ho t0 h0 k
  have c1 := corner hF' I.p01 I.n01 I.l I.c (bP 1) (bN 1) bL bC ho t1 h1 k
  have c2 := corner hF' I.p10 I.n10 I.l I.c (bP 2) (bN 2) bL bC ho t2 h2 k
  have c3 := corner hF' I.p11 I.n11 I.l I.c (bP 3) (bN 3) bL bC ho t3 h3 k
  have cr : ∀ {P L' C N t : ℕ}, 256 * P + 4 * L' + C + o ≤ t + 256 * N → (256 * (P : ℝ) - 256 * N + 4 * L' + C) ≤ t - o := fun {P L' C N t} h => by
    have : (256 * (P : ℝ) + 4 * L' + C + o) ≤ t + 256 * N := by exact_mod_cast h
    linarith
  have key : ∑ j : Fin L.length, two F.n ((L[j]).2.1.strS F) ((L[j]).2.2.strS F) (K j) p p' k g ≤
      ∑ j : Fin L.length, u / (2 ^ 8 * F.n * (F.T : ℝ) ^ 2) * wz p p' g (PT.z F L[j] k k) (PT.z F L[j] k (k + 1)) :=
    sum_le_sum fun j _ => two_le hF' L[j] hu (hK j j.2) hp hp' hg k
  refine key.trans ?_
  rw [← mul_sum, show ∑ j : Fin L.length, wz p p' g (PT.z F L[j] k k) (PT.z F L[j] k (k + 1)) = _ from
    Fin.sum_univ_fun_getElem L fun x : PT => wz p p' g (PT.z F x k k) (PT.z F x k (k + 1)), wz_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (wz_mono hp hp' hg (t := fun q => ln F (![t00, t01, t10, t11] q) k - o) (t' := fun q => ln F (![t00, t01, t10, t11] q) (k + 1) - o)
    (fun | 0 => cr c0.1 | 1 => cr c1.1 | 2 => cr c2.1 | 3 => cr c3.1) (fun | 0 => cr c0.2 | 1 => cr c1.2 | 2 => cr c2.2 | 3 => cr c3.2)) (by positivity)) (le_of_eq ?_)
  have el : ∀ t j, lan F t j * F.T = ln F t j := fun t j => div_mul_cancel₀ _ hTr.ne'
  simp only [ang, tabR, el, wz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring
end SigmaFifteen.Num
