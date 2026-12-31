import Solutions.Sigma15.TriK3
/-! # Triangles, tables: the bound of a corner -/
set_option autoImplicit false
namespace SigmaFifteen.Tri.K
open Finset SigmaFourteen Real

/-- the point at the place `s` of a part of a merged cell -/
noncomputable def pt (X : Array ℕ) (A : Iv) (s : ℝ) : ℝ := (1 - A.pl s) * nd X A.i + A.pl s * nd X (A.i + 1)
/-- the place of `x` in the cell `c` -/
noncomputable def plc (Y : Array ℕ) (c : ℕ) (x : ℝ) : ℝ := (x - nd Y c) / (nd Y (c + 1) - nd Y c)

/-- **What is assumed of the pair bound**: `T` between two angles is at most the interpolation of `tv` plus `raise`.
`c`, `c'` are the cells of `Y` that contain the (clamped) merged cells `A.i`, `B.i`; units `2^-16`, `tv` with the constant `2 oT`, `raise` for `T / 2`. -/
structure TOK (X Y : Array ℕ) (oT : ℕ) (tv : ℕ → ℕ → ℕ → ℕ) (raise : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (T : ℝ → ℝ → ℝ → ℝ) : Prop where
  clamp : ∀ p q θ, 0 < q → q ≤ p → T p q θ = T (max p (nd X 1)) (max q (nd X 1)) θ
  bound : ∀ A B : Iv, A.good X.size → B.good X.size → B.i ≤ A.i → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, 0 < pt X B s' → pt X B s' ≤ pt X A s →
    ∀ t0 t t1 : ℕ, t0 ≤ t → t < t1 → t1 ≤ 1024 → ∀ g ∈ Set.Icc (0 : ℝ) 1,
    ∀ c c' : ℕ, c + 1 < Y.size → c' + 1 < Y.size → Y[c]! ≤ cl X A.i → cl X (A.i + 1) ≤ Y[c + 1]! → Y[c']! ≤ cl X B.i → cl X (B.i + 1) ≤ Y[c' + 1]! →
    2 ^ 16 * T (pt X A s) (pt X B s') ((t + g) * π / 1024) + 2 * oT ≤
      (1 - g) * bl (tvv tv t) c c' (plc Y c (max (pt X A s) (nd X 1))) (plc Y c' (max (pt X B s') (nd X 1))) +
        g * bl (tvv tv (t + 1)) c c' (plc Y c (max (pt X A s) (nd X 1))) (plc Y c' (max (pt X B s') (nd X 1))) +
        2 * raise A.i A.l A.j B.i B.l B.j t0 t1

theorem pl_mem {A : Iv} {m : ℕ} (h : A.good m) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : A.pl s ∈ Set.Icc (0 : ℝ) 1 := by
  have h2 : (A.j : ℝ) + 1 ≤ 2 ^ A.l := by exact_mod_cast h.2.2
  exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hs.1) (by positivity), (div_le_one (by positivity)).2 (by linarith [hs.2])⟩

/-- clamping on a merged cell -/
theorem max_pt {X : Array ℕ} (h0 : X[0]! = 0) (hX : Inc X) (h3 : 3 ≤ X.size) {i : ℕ} (hi : i + 1 < X.size) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    max ((1 - a) * nd X i + a * nd X (i + 1)) (nd X 1) = (1 - a) * xc X i + a * xc X (i + 1) := by
  have m : ∀ j, 1 ≤ j → j < X.size → X[1]! ≤ X[j]! := fun j => by
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ h
      rcases Nat.eq_zero_or_pos j with e | e
      · subst e; exact le_rfl
      · exact (ih e (by omega)).trans (hX.2 j h).le
  have u : ∀ j, 1 ≤ j → j < X.size → xc X j = nd X j := fun j a b => by unfold xc nd cl; rw [max_eq_left (m j a b)]
  have a0 := ha.1; have a1 := sub_nonneg.2 ha.2
  rcases Nat.eq_zero_or_pos i with e | e
  · subst e
    have u0 : xc X 0 = nd X 1 := by unfold xc nd cl; rw [h0, max_eq_right (Nat.zero_le _)]
    have n0 : nd X 0 = 0 := by unfold nd; rw [h0]; simp
    have p : 0 ≤ nd X 1 := by unfold nd; positivity
    rw [u0, u 1 le_rfl (by omega), n0, max_eq_right (by nlinarith)]; ring
  · have n1 : nd X 1 ≤ nd X i := by have := m i e (by omega); unfold nd; gcongr
    have n2 : nd X 1 ≤ nd X (i + 1) := by have := m (i + 1) (by omega) hi; unfold nd; gcongr
    rw [u i e (by omega), u (i + 1) (by omega) hi, max_eq_left (by nlinarith)]
theorem xc_le {X : Array ℕ} (hX : Inc X) {i : ℕ} (hi : i + 1 < X.size) : xc X i ≤ xc X (i + 1) := by
  have := hX.2 i hi
  have : cl X i ≤ cl X (i + 1) := max_le_max_right _ this.le
  unfold xc; gcongr
theorem cl_node {X Y : Array ℕ} {i k : ℕ} (h : Y[k]! ≤ cl X i) : nd Y k ≤ xc X i := by unfold nd xc; gcongr
theorem cl_node' {X Y : Array ℕ} {i k : ℕ} (h : cl X i ≤ Y[k]!) : xc X i ≤ nd Y k := by unfold nd xc; gcongr

theorem pl_clamp {n : ℕ} {z v : ℕ → ℝ} (h : ∀ g < n, z g < z (g + 1)) (x : ℝ) : pl n z v x = pl n z v (max x (z 0)) := by
  rcases le_total x (z 0) with e | e
  · rw [max_eq_right e, pl_left h e, pl_left h le_rfl]
  · rw [max_eq_left e]
theorem cert_clamp (c : Cer) (hN : Inc c.N) {X : Array ℕ} (h : c.N[0]! = X[1]!) (m r : ℕ) (p : ℝ) : c.cert.φ m r p = c.cert.φ m r (max p (nd X 1)) := by
  have e : nd X 1 = nd c.N 0 := by unfold nd; rw [h]
  rw [e]; exact pl_clamp hN.ord.2 p

/-- the points of a cell under the interpolations -/
theorem Gt_cell (c : Cer) (o : ℕ) {X Y lN lT : Array ℕ} (tv : ℕ → ℕ → ℕ → ℕ) (hX : Inc X) (hN : Inc c.N) (hY : Inc Y) (cN : Cells X c.N lN) (cT : Cells X Y lT) (t : ℕ)
    {i j : ℕ} (hi : i + 1 < X.size) (hj : j + 1 < X.size) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    Gt c o Y tv t ((1 - a) * xc X i + a * xc X (i + 1)) ((1 - b) * xc X j + b * xc X (j + 1)) =
      (1 - a) * (1 - b) * Gt c o Y tv t (xc X i) (xc X j) + (1 - a) * b * Gt c o Y tv t (xc X i) (xc X (j + 1)) +
        a * (1 - b) * Gt c o Y tv t (xc X (i + 1)) (xc X j) + a * b * Gt c o Y tv t (xc X (i + 1)) (xc X (j + 1)) := by
  obtain ⟨n1, n2, n3⟩ := cN.cell i hi; obtain ⟨n1', n2', n3'⟩ := cN.cell j hj
  obtain ⟨t1, t2, t3⟩ := cT.cell i hi; obtain ⟨t1', t2', t3'⟩ := cT.cell j hj
  unfold Gt
  rw [pl2_sub (kv c o t) hN.ord.1 hN.ord.2 (by omega : lN[i]! < c.N.size - 1) (by omega : lN[j]! < c.N.size - 1) (cl_node n2) (cl_node' n3) (xc_le hX hi) ha (cl_node n2') (cl_node' n3') (xc_le hX hj) hb,
    pl2_sub (tvv tv t) hY.ord.1 hY.ord.2 (by omega : lT[i]! < Y.size - 1) (by omega : lT[j]! < Y.size - 1) (cl_node t2) (cl_node' t3) (xc_le hX hi) ha (cl_node t2') (cl_node' t3') (xc_le hX hj) hb]
  ring

/-- **The bound of a corner** by the interpolation of what the table bounds -/
theorem corner_Gt (c : Cer) {oT : ℕ} (ho : oT ≤ 67108864) {X Y lN lT : Array ℕ} {tv : ℕ → ℕ → ℕ → ℕ} {raise : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {T : ℝ → ℝ → ℝ → ℝ}
    (h0 : X[0]! = 0) (h3 : 3 ≤ X.size) (hX : Inc X) (hN : Inc c.N) (hN0 : c.N[0]! = X[1]!) (hY : Inc Y) (cN : Cells X c.N lN) (cT : Cells X Y lT) (hT : TOK X Y oT tv raise T)
    {A B : Iv} (hA : A.good X.size) (hB : B.good X.size) (hAB : B.i ≤ A.i) {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1) {t0 t t1 : ℕ} (h01 : t0 ≤ t) (h12 : t < t1)
    (h2 : t1 ≤ 1024) {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) (hp : 0 < pt X B s') (hpq : pt X B s' ≤ pt X A s) :
    2 ^ 16 * cornerF c.cert T (pt X A s) (pt X B s') ((t + g) * π / 1024) + 2 ^ 26 ≤
      (1 - g) * Gt c (67108864 - oT) Y tv t (max (pt X A s) (nd X 1)) (max (pt X B s') (nd X 1)) +
        g * Gt c (67108864 - oT) Y tv (t + 1) (max (pt X A s) (nd X 1)) (max (pt X B s') (nd X 1)) + raise A.i A.l A.j B.i B.l B.j t0 t1 := by
  obtain ⟨t1, t2, t3⟩ := cT.cell A.i hA.1; obtain ⟨t1', t2', t3'⟩ := cT.cell B.i hB.1
  have b := hT.bound A B hA hB hAB s hs s' hs' hp hpq t0 t _ h01 h12 h2 g hg _ _ t1 t1' t2 t3 t2' t3'
  have ma := max_pt h0 hX h3 hA.1 (pl_mem hA hs); have mb := max_pt h0 hX h3 hB.1 (pl_mem hB hs')
  change max (pt X A s) (nd X 1) = _ at ma; change max (pt X B s') (nd X 1) = _ at mb
  have hP : c.cert.P (pt X A s) (pt X B s') (cos ((t + g) * π / 1024)) = c.cert.P (max (pt X A s) (nd X 1)) (max (pt X B s') (nd X 1)) (cos ((t + g) * π / 1024)) := by
    unfold PartB.Cert.P
    simp only [← cert_clamp c hN hN0]
  have pa := pl_mem hA hs; have pb := pl_mem hB hs'
  have ia := xc_le hX hA.1; have ib := xc_le hX hB.1
  have wa : ∀ {u v a : ℝ}, u ≤ v → a ∈ Set.Icc (0 : ℝ) 1 → u ≤ (1 - a) * u + a * v ∧ (1 - a) * u + a * v ≤ v := fun h ha => by
    constructor <;> nlinarith [mul_nonneg ha.1 (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 h)]
  have qa := wa ia pa; have qb := wa ib pb
  rw [← ma] at qa; rw [← mb] at qb
  have a1 := at_cell hY.ord.2 (by omega : lT[A.i]! < Y.size - 1) ((cl_node t2).trans qa.1) (qa.2.trans (cl_node' t3))
  have a2 := at_cell hY.ord.2 (by omega : lT[B.i]! < Y.size - 1) ((cl_node t2').trans qb.1) (qb.2.trans (cl_node' t3'))
  unfold plc at b
  rw [← pl2_at a1 a2, ← pl2_at a1 a2] at b
  unfold cornerF
  rw [hP]
  generalize max (pt X A s) (nd X 1) = x at *; generalize max (pt X B s') (nd X 1) = y at *
  have k : 2 ^ 16 * c.cert.P x y (cos ((t + g) * π / 1024)) + ((67108864 - oT : ℕ) : ℝ) ≤
      (1 - g) * pl2 (c.N.size - 1) (nd c.N) (kv c (67108864 - oT) t) x y + g * pl2 (c.N.size - 1) (nd c.N) (kv c (67108864 - oT) (t + 1)) x y := by
    rw [cert_P c hN.ord]
    have e1 := pl2_lin hN.ord.1 hN.ord.2 (c.Pn (cos ((t + g) * π / 1024))) (fun _ _ => 0) (2 ^ 16) 0 ((67108864 - oT : ℕ) : ℝ) x y
    have e2 := pl2_lin hN.ord.1 hN.ord.2 (kv c (67108864 - oT) t) (kv c (67108864 - oT) (t + 1)) (1 - g) g 0 x y
    simp only [zero_mul, add_zero] at e1 e2
    rw [← e1, ← e2]
    refine pl2_mono hN.ord.1 hN.ord.2 (fun k _ l _ => ?_) x y
    exact krow_lin c _ k l (by omega) hg
  rw [Nat.cast_sub ho] at k
  unfold Gt
  push_cast at k ⊢
  linarith

/-- **a corner of the computed tables** -/
theorem corner_F (c : Cer) {oT : ℕ} (ho : oT ≤ 67108864) {X Y lN lT : Array ℕ} {tv : ℕ → ℕ → ℕ → ℕ} {raise : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {T : ℝ → ℝ → ℝ → ℝ}
    (h0 : X[0]! = 0) (h3 : 3 ≤ X.size) (hX : Inc X) (hN : Inc c.N) (hN0 : c.N[0]! = X[1]!) (hY : Inc Y) (cN : Cells X c.N lN) (cT : Cells X Y lT) (hT : TOK X Y oT tv raise T)
    {f : ℕ → ℕ → ℕ → ℝ} (hf : ∀ i j t : ℕ, i < X.size → j < X.size → t ≤ 1024 → Gt c (67108864 - oT) Y tv t (xc X i) (xc X j) ≤ f i j t)
    {A B : Iv} (hA : A.good X.size) (hB : B.good X.size) (hAB : B.i ≤ A.i) {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1) {t0 t t1 : ℕ} (h01 : t0 ≤ t) (h12 : t < t1)
    (h2 : t1 ≤ 1024) {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) (hp : 0 < pt X B s') (hpq : pt X B s' ≤ pt X A s) :
    2 ^ 16 * cornerF c.cert T (pt X A s) (pt X B s') ((t + g) * π / 1024) + 2 ^ 26 ≤
      (1 - g) * bl (fun i j => f i j t) A.i B.i (A.pl s) (B.pl s') + g * bl (fun i j => f i j (t + 1)) A.i B.i (A.pl s) (B.pl s') + raise A.i A.l A.j B.i B.l B.j t0 t1 := by
  refine (corner_Gt c ho h0 h3 hX hN hN0 hY cN cT hT hA hB hAB hs hs' h01 h12 h2 hg hp hpq).trans ?_
  have pa := pl_mem hA hs; have pb := pl_mem hB hs'
  have ma := max_pt h0 hX h3 hA.1 pa; have mb := max_pt h0 hX h3 hB.1 pb
  change max (pt X A s) (nd X 1) = _ at ma; change max (pt X B s') (nd X 1) = _ at mb
  have k : ∀ t ≤ 1024, Gt c (67108864 - oT) Y tv t (max (pt X A s) (nd X 1)) (max (pt X B s') (nd X 1)) ≤ bl (fun i j => f i j t) A.i B.i (A.pl s) (B.pl s') := fun t ht => by
    rw [ma, mb, Gt_cell c _ tv hX hN hY cN cT t hA.1 hB.1 pa pb]
    have := hA.1; have := hB.1
    exact bl_mono (v := fun i j => Gt c (67108864 - oT) Y tv t (xc X i) (xc X j)) pa pb fun i hi j hj => hf i j t (by omega) (by omega) ht
  have k0 := mul_le_mul_of_nonneg_left (k t (by omega)) (sub_nonneg.2 hg.2)
  have k1 := mul_le_mul_of_nonneg_left (k (t + 1) (by omega)) hg.1
  linarith
end SigmaFifteen.Tri.K
