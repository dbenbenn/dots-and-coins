import Solutions.Sigma15.NumPair2
/-!
# The integer checker: the sums of products, lane by lane
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open Finset Tile

/-- a product and its coefficient -/
abbrev PT := Coef × Der × Der
/-- the element of the kernel's list -/
def PT.k (F : Fmt) (x : PT) : Coef × (Der × Der) × Der × Der := (x.1, (x.2.1, x.2.1.rev F), x.2.2, x.2.2.rev F)
/-- lanes of the main terms (plus, minus), of the losses, of the covariances -/
def PT.P (F : Fmt) (a b : Der → ℕ) (x : PT) (k : ℤ) : ℕ := if x.1.neg then 0 else x.1.up * c2 F.n (ln F (a x.2.1)) (ln F (b x.2.2)) k
def PT.N (F : Fmt) (a b : Der → ℕ) (x : PT) (k : ℤ) : ℕ := if x.1.neg then x.1.dn * c2 F.n (ln F (a x.2.1)) (ln F (b x.2.2)) k else 0
def PT.L (F : Fmt) (x : PT) (k : ℤ) : ℕ :=
  x.1.up * ((c2 F.n (ln F x.2.1.dl) (ln F x.2.2.gr0) k + c2 F.n (ln F x.2.1.rs) (ln F x.2.2.up) k + c2 F.n (ln F x.2.1.up) (ln F x.2.2.rs) k) * 2 ^ 6 +
    c2 F.n (ln F x.2.1.gr) (ln F x.2.2.dv) k)
def PT.C (F : Fmt) (x : PT) (k : ℤ) : ℕ := x.1.up * (cc F.n (ln F x.2.1.w) (ln F x.2.2.wt) k + cc F.n (ln F x.2.1.w) (ln F x.2.2.wt) (-(k + 1)))

theorem CgS.congr {F : Fmt} {hF : F.OKw} {a : ℕ} {x y : ℤ → ℕ} (h : CgS hF a x) (e : ∀ i, x i = y i) : CgS hF a y := (funext e : x = y) ▸ h
theorem CgS.smul' {F : Fmt} {hF : F.OKw} {a : ℕ} {x : ℤ → ℕ} (h : CgS hF a x) (c : ℕ) : CgS hF (c * a) fun i => c * x i := by
  rw [mul_comm]; exact (h.smul c).congr fun i => mul_comm _ _

/-- the state of the sums -/
structure Inv {F : Fmt} (hF : F.OKw) (t : Prods) (p n : Fin 4 → ℤ → ℕ) (l c : ℤ → ℕ) : Prop where
  p00 : CgS hF t.p00 (p 0)
  p01 : CgS hF t.p01 (p 1)
  p10 : CgS hF t.p10 (p 2)
  p11 : CgS hF t.p11 (p 3)
  n00 : CgS hF t.n00 (n 0)
  n01 : CgS hF t.n01 (n 1)
  n10 : CgS hF t.n10 (n 2)
  n11 : CgS hF t.n11 (n 3)
  l : CgS hF t.l l
  c : CgS hF t.c c
/-- the nodes of the corners `00, 01, 10, 11` -/
def cA : Fin 4 → Der → ℕ := ![Der.m0, Der.m0, Der.m1, Der.m1]
def cB : Fin 4 → Der → ℕ := ![Der.m0, Der.m1, Der.m0, Der.m1]

variable {F : Fmt} {W : ℕ}
theorem Inv.add (hF : F.OKw) (hW : W ≤ 2 ^ 15 + 1) {t : Prods} {p n : Fin 4 → ℤ → ℕ} {l c : ℤ → ℕ} (h : Inv hF t p n l c) {x : PT} (hX : x.2.1.BdW F W) (hY : x.2.2.BdW F W) :
    Inv hF (t.add F x.1 x.2.1 (x.2.1.rev F) x.2.2 (x.2.2.rev F)) (fun q k => p q k + x.P F (cA q) (cB q) k) (fun q k => n q k + x.N F (cA q) (cB q) k)
      (fun k => l k + x.L F k) (fun k => c k + x.C F k) := by
  obtain ⟨K, X, Y⟩ := x
  dsimp only at hX hY ⊢
  have hT := hF.T12
  have hn := hF.n1536
  have t1 : F.T < 2 ^ 63 := by omega
  have t2 : W < 2 ^ 63 := by omega
  have m0 := hX.m0.ln hF t1
  have m1 := hX.m1.ln hF t1
  have m0' := hY.m0.ln hF t1
  have m1' := hY.m1.ln hF t1
  have w := hX.w.ln hF t2
  have wt := hY.wt.ln hF t2
  have hl := h.l.add ((((((((hX.dl.ln hF (by norm_num)).symS hF (by norm_num) (hY.gr0.ln hF t1) t1).add ((hX.rs.ln hF (by norm_num)).symS hF (by norm_num) (hY.up.ln hF t1) t1)).add
    ((hX.up.ln hF t1).symS hF t1 (hY.rs.ln hF (by norm_num)) (by norm_num))).smul (2 ^ 6)).add ((hX.gr.ln hF t1).symS hF t1 (hY.dv.ln hF (by norm_num)) (by norm_num))).smul' K.up :))
  have cb : ∀ k, cc F.n (ln F Y.wt) (ln F X.w) k ≤ 2 ^ 42 := fun k => (cc_le wt.le w.le k).trans
    ((Nat.mul_le_mul hn (Nat.mul_le_mul hW hW)).trans (by norm_num))
  have hc := h.c.add ((((w.mul_revS hF t2 wt).pk (M := 2 ^ 42) (fun k => by have b := cb (-k); rwa [cc_comm w.per wt.per, neg_neg] at b) (by norm_num) |>.cgS hF).add
    (((wt.mul_revS hF t2 w).pk cb (by norm_num)).rotUS hF (by norm_num) |>.cgS hF)).smul' K.up)
  have s00 : CgS hF (Num.sym X.m0 (X.rev F).m0 Y.m0 (Y.rev F).m0) (fun k => cc F.n (ln F X.m0) (ln F Y.m0) k + cc F.n (ln F X.m0) (ln F Y.m0) (-k)) := by
    simp only [Der.rev, Der.map, shl']; exact m0.symS hF t1 m0' t1
  have s01 : CgS hF (Num.sym X.m0 (X.rev F).m0 Y.m1 (Y.rev F).m1) (fun k => cc F.n (ln F X.m0) (ln F Y.m1) k + cc F.n (ln F X.m0) (ln F Y.m1) (-k)) := by
    simp only [Der.rev, Der.map, shl']; exact m0.symS hF t1 m1' t1
  have s10 : CgS hF (Num.sym X.m1 (X.rev F).m1 Y.m0 (Y.rev F).m0) (fun k => cc F.n (ln F X.m1) (ln F Y.m0) k + cc F.n (ln F X.m1) (ln F Y.m0) (-k)) := by
    simp only [Der.rev, Der.map, shl']; exact m1.symS hF t1 m0' t1
  have s11 : CgS hF (Num.sym X.m1 (X.rev F).m1 Y.m1 (Y.rev F).m1) (fun k => cc F.n (ln F X.m1) (ln F Y.m1) k + cc F.n (ln F X.m1) (ln F Y.m1) (-k)) := by
    simp only [Der.rev, Der.map, shl']; exact m1.symS hF t1 m1' t1
  have hl' : CgS hF (t.l +' K.up *' linS X (X.rev F) Y (Y.rev F)) (fun k => l k + PT.L F (K, X, Y) k) := by
    simp only [linS, Der.rev, Der.map, add', shl', mul']
    exact hl
  have hc' : CgS hF (t.c +' K.up *' (((X.rev F).w *' Y.wt) %' F.BN +' rotU F (((Y.rev F).wt *' X.w) %' F.BN))) (fun k => c k + PT.C F (K, X, Y) k) := by
    simp only [Der.rev, Der.map, add', shl', mul', mod']
    exact hc.congr fun k => by rw [PT.C, cc_comm w.per wt.per (k + 1)]
  have z : ∀ {a : ℕ} {f : ℤ → ℕ}, CgS hF a f → CgS hF a fun k => f k + 0 := fun h => h
  unfold Prods.add
  cases e : K.neg
  · refine ⟨h.p00.add (s00.smul' K.up) |>.congr fun k => ?_, h.p01.add (s01.smul' K.up) |>.congr fun k => ?_, h.p10.add (s10.smul' K.up) |>.congr fun k => ?_,
      h.p11.add (s11.smul' K.up) |>.congr fun k => ?_, (z h.n00).congr fun k => ?_, (z h.n01).congr fun k => ?_, (z h.n10).congr fun k => ?_, (z h.n11).congr fun k => ?_, hl', hc'⟩
    all_goals simp [PT.P, PT.N, e, cA, cB, c2]
  · refine ⟨(z h.p00).congr fun k => ?_, (z h.p01).congr fun k => ?_, (z h.p10).congr fun k => ?_, (z h.p11).congr fun k => ?_, h.n00.add (s00.smul' K.dn) |>.congr fun k => ?_,
      h.n01.add (s01.smul' K.dn) |>.congr fun k => ?_, h.n10.add (s10.smul' K.dn) |>.congr fun k => ?_, h.n11.add (s11.smul' K.dn) |>.congr fun k => ?_, hl', hc'⟩
    all_goals simp [PT.P, PT.N, e, cA, cB, c2]
theorem Inv.congr {hF : F.OKw} {t : Prods} {p n p' n' : Fin 4 → ℤ → ℕ} {l c l' c' : ℤ → ℕ} (h : Inv hF t p n l c) (e1 : ∀ q k, p q k = p' q k) (e2 : ∀ q k, n q k = n' q k)
    (e3 : ∀ k, l k = l' k) (e4 : ∀ k, c k = c' k) : Inv hF t p' n' l' c' := by
  rwa [← funext₂ e1, ← funext₂ e2, ← funext e3, ← funext e4]
theorem Inv.prods (hF : F.OKw) (hW : W ≤ 2 ^ 15 + 1) (S : List PT) (hS : ∀ x ∈ S, x.2.1.BdW F W ∧ x.2.2.BdW F W) {t : Prods} {p n : Fin 4 → ℤ → ℕ} {l c : ℤ → ℕ} (h : Inv hF t p n l c) :
    Inv hF (prods F (S.map (PT.k F)) t) (fun q k => p q k + (S.map fun x => x.P F (cA q) (cB q) k).sum) (fun q k => n q k + (S.map fun x => x.N F (cA q) (cB q) k).sum)
      (fun k => l k + (S.map fun x => x.L F k).sum) (fun k => c k + (S.map fun x => x.C F k).sum) := by
  induction S generalizing t p n l c with
  | nil => exact h.congr (by simp) (by simp) (by simp) (by simp)
  | cons x S ih =>
    have hx := hS x (by simp)
    refine (ih (fun y hy => hS y (by simp [hy])) (h.add hF hW hx.1 hx.2)).congr ?_ ?_ ?_ ?_ <;> intros <;> simp only [List.map_cons, List.sum_cons, add_assoc]
theorem Inv.zero (hF : F.OKw) : Inv hF Prods.zero (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) := by
  have : CgS hF 0 fun _ => 0 := ⟨fun _ => rfl, by simp⟩
  constructor <;> exact this

/-! ### Bounds of the lanes -/
theorem cc_le2 {n S N : ℕ} {x x' y y' : ℤ → ℕ} (hx : ∑ i ∈ range n, (x i + x' i) ≤ S) (hy : ∀ i, y i ≤ N) (hy' : ∀ i, y' i ≤ N) (k : ℤ) : cc n x y k + cc n x' y' k ≤ S * N := by
  unfold cc
  rw [← sum_add_distrib]
  refine le_trans ?_ (Nat.mul_le_mul_right N hx)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [add_mul]; exact add_le_add (Nat.mul_le_mul_left _ (hy _)) (Nat.mul_le_mul_left _ (hy' _))
theorem cc_smul {n : ℕ} {x y : ℤ → ℕ} (c : ℕ) (k : ℤ) : cc n (fun i => c * x i) y k = c * cc n x y k := by
  unfold cc; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring

variable {x : PT}
theorem c2_nodes (hF : F.OKw) (hX : x.2.1.BdW F W) (hY : x.2.2.BdW F W) (q : Fin 4) (k : ℤ) : c2 F.n (ln F (cA q x.2.1)) (ln F (cB q x.2.2)) k ≤ 3072 * 2 ^ 24 := by
  have hT := hF.T12
  have t1 : F.T < 2 ^ 63 := by omega
  have a : ∀ i, ln F (cA q x.2.1) i ≤ F.T := by fin_cases q <;> [exact (hX.m0.ln hF t1).le; exact (hX.m0.ln hF t1).le; exact (hX.m1.ln hF t1).le; exact (hX.m1.ln hF t1).le]
  have b : ∀ i, ln F (cB q x.2.2) i ≤ F.T := by fin_cases q <;> [exact (hY.m0.ln hF t1).le; exact (hY.m1.ln hF t1).le; exact (hY.m0.ln hF t1).le; exact (hY.m1.ln hF t1).le]
  have := (c2_le (n := F.n) a b k).trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hF.n1536 (Nat.mul_le_mul hT hT)))
  omega
theorem PT.P_le (hF : F.OKw) (hX : x.2.1.BdW F W) (hY : x.2.2.BdW F W) (q : Fin 4) (k : ℤ) : x.P F (cA q) (cB q) k ≤ x.1.up * (3072 * 2 ^ 24) := by
  unfold PT.P; split_ifs
  · exact Nat.zero_le _
  · exact Nat.mul_le_mul_left _ (c2_nodes hF hX hY q k)
theorem PT.N_le (hF : F.OKw) (hX : x.2.1.BdW F W) (hY : x.2.2.BdW F W) (hd : x.1.neg = true → x.1.dn ≤ x.1.up) (q : Fin 4) (k : ℤ) : x.N F (cA q) (cB q) k ≤ x.1.up * (3072 * 2 ^ 24) := by
  unfold PT.N; split_ifs with h
  · exact Nat.mul_le_mul (hd h) (c2_nodes hF hX hY q k)
  · exact Nat.zero_le _
theorem PT.C_le (hF : F.OKw) (hW : W ≤ 2 ^ 15 + 1) (hX : x.2.1.BdW F W) (hY : x.2.2.BdW F W) (k : ℤ) : x.C F k ≤ x.1.up * (3073 * 2 ^ 30) := by
  have t2 : W < 2 ^ 63 := by omega
  have h : ∀ k, cc F.n (ln F x.2.1.w) (ln F x.2.2.wt) k ≤ 1536 * ((2 ^ 15 + 1) * (2 ^ 15 + 1)) := fun k =>
    (cc_le (hX.w.ln hF t2).le (hY.wt.ln hF t2).le k).trans (Nat.mul_le_mul hF.n1536 (Nat.mul_le_mul hW hW))
  refine Nat.mul_le_mul_left _ ?_
  have := h k; have := h (-(k + 1)); omega
theorem PT.L_le (hF : F.OKw) (hX : x.2.1.BdW F W) (hY : x.2.2.BdW F W) (k : ℤ) : x.L F k ≤ x.1.up * (3072 * 1638400 * 2 ^ 12) := by
  have hT := hF.T12
  have t1 : F.T < 2 ^ 63 := by omega
  have up := hX.up.ln hF t1
  have gr := hX.gr.ln hF t1
  have dv := hY.dv.ln hF (by norm_num)
  have rs := hY.rs.ln hF (by norm_num)
  have b1 : ∀ k, cc F.n (ln F x.2.1.dl) (ln F x.2.2.gr0) k + cc F.n (ln F x.2.1.rs) (ln F x.2.2.up) k ≤ 1536 * 12288 * 2 ^ 12 := fun k =>
    (cc_le2 hX.dlrs (hY.gr0.ln hF t1).le (hY.up.ln hF t1).le k).trans (Nat.mul_le_mul_left _ hT)
  have b2 : ∀ k, cc F.n (ln F x.2.1.gr) (ln F x.2.2.dv) k + 64 * cc F.n (ln F x.2.1.up) (ln F x.2.2.rs) k ≤ 1536 * (64 * 12288 + 2 ^ 16) * 2 ^ 12 := fun k => by
    rw [cc_comm dv.per gr.per, cc_comm rs.per up.per, ← cc_smul]
    exact (cc_le2 hY.dvrs gr.le up.le _).trans (Nat.mul_le_mul_left _ hT)
  refine Nat.mul_le_mul_left _ ?_
  have := b1 k; have := b1 (-k); have := b2 k; have := b2 (-k)
  unfold c2; omega
theorem list_le {f : PT → ℕ} {S : List PT} {B : ℕ} (h : ∀ x ∈ S, f x ≤ x.1.up * B) (hup : (S.map fun x => x.1.up).sum ≤ 2 ^ 16) : (S.map f).sum ≤ 2 ^ 16 * B := by
  refine le_trans ?_ (Nat.mul_le_mul_right B hup)
  rw [← List.sum_map_mul_right]; exact List.sum_le_sum h
end SigmaFifteen.Num
