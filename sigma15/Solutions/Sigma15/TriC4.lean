import Solutions.Sigma15.TriC3
/-! # Triangles: thin cells, scaling, and `Facts.tri` from the runs -/
set_option autoImplicit false
namespace SigmaFifteen.Tri
open Real SigmaFourteen

/-- all triangles of a thin box satisfy `Φ` -/
def Dat.NegT (D : Dat) (Φ : ℝ → ℝ → ℝ → Prop) (b : Tb) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x y z : ℝ, x = D.at b.I.i (b.I.pl s) → y = D.at b.J.i (b.J.pl t) → z = D.at b.K.i (b.K.pl u) →
    0 < z → z ≤ y → y ≤ x → x ≤ y + z → b.t0 * st ≤ arccos (PartB.cosl x z y) → arccos (PartB.cosl x z y) < b.t1 * st → Φ x y z
/-- a box as the program makes them -/
def BoxT (m : ℕ) (b : Tb) : Prop := Box m b.I b.J b.K ∧ 1 ≤ b.I.i ∧ b.t0 < b.t1 ∧ b.t1 ≤ 512

theorem pickT_mem : ∀ {l : List CandT} {c : CandT}, pickT l = some c → c ∈ l
  | [], _, h => by simp [pickT] at h
  | a :: l, c, h => by
    rw [pickT] at h
    split at h
    · simp only [Option.some.injEq] at h; rw [h]; exact List.mem_cons_self
    · rename_i d e
      split_ifs at h
      · simp only [Option.some.injEq] at h; rw [← h]; exact List.mem_cons_of_mem _ (pickT_mem e)
      · simp only [Option.some.injEq] at h; rw [h]; exact List.mem_cons_self

theorem goT_ok {D : Dat} {Φ : ℝ → ℝ → ℝ → Prop} (hb : ∀ b, BoxT D.m b → D.tbd b ≤ D.T → D.NegT Φ b) :
    ∀ (n : ℕ) (b : Tb) (s : ℕ), BoxT D.m b → (s ≤ D.T → D.NegT Φ b) → D.goT n b s = true → D.NegT Φ b
  | 0, b, s, _, h, g => h (by simpa [Dat.goT] using g)
  | n + 1, b, s, B, h, g => by
    rw [Dat.goT] at g
    by_cases c : s ≤ D.T
    · exact h c
    rw [if_neg c] at g
    extract_lets w m f l1 l2 l3 tm l4 at g
    split at g
    · exact absurd g (by simp)
    rename_i d e
    have hd := pickT_mem e
    have ih : ∀ b, BoxT D.m b → D.goT n b (D.tbd b) = true → D.NegT Φ b := fun b k => goT_ok hb n b _ k (hb b k)
    rw [Bool.and_eq_true] at g
    obtain ⟨g1, g2⟩ := g
    obtain ⟨⟨BI, BJ, BK, b1, b2⟩, b3, b4, b5⟩ := B
    have hf : ∀ I, f I = true → I.l < 12 := fun I h => by simp only [f, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    rw [List.mem_append, List.mem_append, List.mem_append] at hd
    rcases hd with ((hd | hd) | hd) | hd
    · obtain ⟨hl, rfl⟩ := mem_if hd
      have k0 := ih { b with I := b.I.kid 0 } ⟨⟨Iv.kid_good BI (hf _ hl) (e := 0) (by norm_num), BJ, BK, b1, b2⟩, b3, b4, b5⟩ g1
      have k1 := ih { b with I := b.I.kid 1 } ⟨⟨Iv.kid_good BI (hf _ hl) (e := 1) (by norm_num), BJ, BK, b1, b2⟩, b3, b4, b5⟩ g2
      intro s hs t ht u hu x y z hx
      obtain ⟨e, he, s', hs', q⟩ := b.I.kid_pl hs
      rw [← q] at hx
      interval_cases e
      exacts [k0 s' hs' t ht u hu x y z hx, k1 s' hs' t ht u hu x y z hx]
    · obtain ⟨hl, rfl⟩ := mem_if hd
      have k0 := ih { b with J := b.J.kid 0 } ⟨⟨BI, Iv.kid_good BJ (hf _ hl) (e := 0) (by norm_num), BK, b1, b2⟩, b3, b4, b5⟩ g1
      have k1 := ih { b with J := b.J.kid 1 } ⟨⟨BI, Iv.kid_good BJ (hf _ hl) (e := 1) (by norm_num), BK, b1, b2⟩, b3, b4, b5⟩ g2
      intro s hs t ht u hu x y z hx hy
      obtain ⟨e, he, s', hs', q⟩ := b.J.kid_pl ht
      rw [← q] at hy
      interval_cases e
      exacts [k0 s hs s' hs' u hu x y z hx hy, k1 s hs s' hs' u hu x y z hx hy]
    · obtain ⟨hl, rfl⟩ := mem_if hd
      have k0 := ih { b with K := b.K.kid 0 } ⟨⟨BI, BJ, Iv.kid_good BK (hf _ hl) (e := 0) (by norm_num), b1, b2⟩, b3, b4, b5⟩ g1
      have k1 := ih { b with K := b.K.kid 1 } ⟨⟨BI, BJ, Iv.kid_good BK (hf _ hl) (e := 1) (by norm_num), b1, b2⟩, b3, b4, b5⟩ g2
      intro s hs t ht u hu x y z hx hy hz
      obtain ⟨e, he, s', hs', q⟩ := b.K.kid_pl hu
      rw [← q] at hz
      interval_cases e
      exacts [k0 s hs t ht s' hs' x y z hx hy hz, k1 s hs t ht s' hs' x y z hx hy hz]
    · have hd' : (decide (b.t0 < tm) && decide (tm < b.t1)) = true ∧ d = D.candT { b with t1 := tm } { b with t0 := tm } := mem_if hd
      obtain ⟨hl, rfl⟩ := hd'
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hl
      have k0 := ih { b with t1 := tm } ⟨⟨BI, BJ, BK, b1, b2⟩, b3, hl.1, hl.2.le.trans b5⟩ g1
      have k1 := ih { b with t0 := tm } ⟨⟨BI, BJ, BK, b1, b2⟩, b3, hl.2, b5⟩ g2
      intro s hs t ht u hu x y z hx hy hz h0 h1 h2 h3 q0 q1
      rcases lt_or_ge (arccos (PartB.cosl x z y)) (tm * st) with c | c
      · exact k0 s hs t ht u hu x y z hx hy hz h0 h1 h2 h3 q0 c
      · exact k1 s hs t ht u hu x y z hx hy hz h0 h1 h2 h3 c q1

section
variable {D : Dat} {n : ℕ} {c : PartB.Cert} {C0 : ℝ} {S : ℝ → ℝ} {T : ℝ → ℝ → ℝ → ℝ} (H : D.OK n c C0 S T)
include H
theorem Dat.OK.pos {I : Iv} (h : I.good D.m) (h1 : 1 ≤ I.i) : 0 < D.pt I 0 := by
  have a := D.pt_cast h (e := 0) (by norm_num)
  have m := H.x_mono h1 (by have := h.1; omega)
  have m' := H.x_mono (Nat.le_succ I.i) h.1
  have p : 0 < D.x 1 := by
    have := H.mono 0 (by have := H.size; omega)
    rw [H.zero] at this
    unfold Dat.x; have : (0 : ℝ) < D.X[1]! := by exact_mod_cast this
    positivity
  have q : I.pl (0 : ℕ) ∈ Set.Icc (0 : ℝ) 1 := by
    unfold Iv.pl
    refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
    push_cast; rw [add_zero]; exact_mod_cast h.2.2.le
  have : (0 : ℝ) < D.pt I 0 := by
    rw [a]; unfold Dat.at
    have := mul_le_mul_of_nonneg_left m' q.1
    refine mul_pos (by norm_num) ?_
    linarith
  exact_mod_cast this

theorem cellT_ok {i j k : ℕ} (hi : i + 1 < D.m) (h1i : 1 ≤ i) (hji : j ≤ i) (hkj : k ≤ j) {x y z : ℝ} (hx : D.x i ≤ x) (hy' : y ≤ D.x (j + 1)) (hz' : z ≤ D.x (k + 1))
    {s t u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (ex : x = D.at i s) (ey : y = D.at j t) (ez : z = D.at k u) (h0 : 0 < z) (h1 : z ≤ y) (h2 : y ≤ x) (h3 : x ≤ y + z)
    (h : D.cellT i j k = true) : Phi n c C0 S T x y z < 0 := by
  unfold Dat.cellT at h
  rw [H.far hx hy' hz' h3, Bool.false_or, List.all_eq_true] at h
  obtain ⟨-, b0, b1, -, -, -⟩ := geom h0 h1 h2 h3 (α := arccos (PartB.cosl x y z)) rfl rfl rfl
  have hst := st_pos
  have e1 : π / 2 = 512 * st := by unfold st; ring
  rw [e1] at b1
  set β := arccos (PartB.cosl x z y) with hβ
  have b0' : 0 ≤ β / (32 * st) := by positivity
  have r : ⌊β / (32 * st)⌋₊ < 16 := by
    rw [Nat.floor_lt b0', div_lt_iff₀ (by positivity)]; push_cast; linarith
  have r0 := Nat.floor_le b0'
  have r1 := Nat.lt_floor_add_one (β / (32 * st))
  rw [le_div_iff₀ (by positivity)] at r0
  rw [div_lt_iff₀ (by positivity)] at r1
  have g := h _ (List.mem_range.2 r)
  set a := ⌊β / (32 * st)⌋₊
  have hb : ∀ b, BoxT D.m b → D.tbd b ≤ D.T → D.NegT (fun x y z => Phi n c C0 S T x y z < 0) b := fun b B hle s hs t ht u hu x y z hx hy hz h0 h1 h2 h3 q0 q1 =>
    tbd_ok H B.1.1 B.1.2.1 B.1.2.2.1 B.1.2.2.2.1 B.1.2.2.2.2 (H.pos B.1.1 B.2.1) B.2.2.2 B.2.2.1 hs ht hu hx hy hz h0 h1 h2 h3 q0 q1 hle
  have B : BoxT D.m ⟨⟨i, 0, 0⟩, ⟨j, 0, 0⟩, ⟨k, 0, 0⟩, 32 * a, 32 * a + 32⟩ :=
    ⟨⟨good0 hi, good0 (by omega), good0 (by omega), hji, hkj⟩, h1i, by simp, by change 32 * a + 32 ≤ 512; omega⟩
  exact goT_ok hb 40 _ _ B (hb _ B) g s hs t ht u hu x y z (by rw [pl0]; exact ex) (by rw [pl0]; exact ey) (by rw [pl0]; exact ez) h0 h1 h2 h3
    (by push_cast; linarith) (by push_cast; linarith)
omit H in
theorem runT_cell {k0 i0 i1 : ℕ} (h : D.runT k0 i0 i1 = true) {i j k : ℕ} (h0 : i0 ≤ i) (h1 : i < i1) (hj : j ≤ i) (hk : k < k0) (hkj : k ≤ j) : D.cellT i j k = true := by
  unfold Dat.runT at h
  dsimp only at h
  rw [List.all_eq_true] at h
  have a := h (Task.spawn fun _ => (List.range (min k0 (j + 1))).all fun k => D.cellT (i0 + (i - i0)) j k)
    (List.mem_flatMap.2 ⟨i - i0, List.mem_range.2 (by omega), List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩⟩)
  have a : ((List.range (min k0 (j + 1))).all fun k => D.cellT (i0 + (i - i0)) j k) = true := a
  rw [List.all_eq_true] at a
  have := a k (List.mem_range.2 (by omega))
  rwa [Nat.add_sub_cancel' h0] at this

/-- below the first node only the shape counts -/
theorem Phi_scale {x y z l : ℝ} (hl : 0 < l) (h0 : 0 < z) (h1 : z ≤ y) (h2 : y ≤ x) (hx : x ≤ D.x 1) (hx' : l * x ≤ D.x 1) :
    Phi n c C0 S T (l * x) (l * y) (l * z) = Phi n c C0 S T x y z := by
  have hy := h0.trans_le h1
  have hx0 := hy.trans_le h2
  have cs : ∀ p q w : ℝ, PartB.cosl (l * p) (l * q) (l * w) = PartB.cosl p q w := fun p q w => by
    unfold PartB.cosl
    rw [show (l * p) ^ 2 + (l * q) ^ 2 - (l * w) ^ 2 = l ^ 2 * (p ^ 2 + q ^ 2 - w ^ 2) by ring, show 2 * (l * p) * (l * q) = l ^ 2 * (2 * p * q) by ring, mul_div_mul_left _ _ (by positivity)]
  have ly : l * y ≤ D.x 1 := (mul_le_mul_of_nonneg_left h2 hl.le).trans hx'
  have lz : l * z ≤ D.x 1 := (mul_le_mul_of_nonneg_left h1 hl.le).trans ly
  have fφ : ∀ m r p, 0 < p → p ≤ D.x 1 → c.φ m r p = c.φ m r (D.x 1) := fun m r p a b => by rw [H.clampP m r p a, max_eq_right b]
  have fP : ∀ p q v, 0 < p → p ≤ D.x 1 → 0 < q → q ≤ D.x 1 → c.P p q v = c.P (D.x 1) (D.x 1) v := fun p q v a b a' b' => by
    unfold PartB.Cert.P; simp only [fφ _ _ p a b, fφ _ _ q a' b']
  have fd : ∀ p, 0 < p → p ≤ D.x 1 → c.dg p = c.dg (D.x 1) := fun p a b => by
    unfold PartB.Cert.dg; rw [fP p p 1 a b a b]; simp only [fφ _ _ p a b]
  have fS : ∀ p, 0 < p → p ≤ D.x 1 → S p = S (D.x 1) := fun p a b => by rw [H.clampS p a, max_eq_right b]
  have fT : ∀ p q θ, 0 < q → q ≤ p → p ≤ D.x 1 → T p q θ = T (D.x 1) (D.x 1) θ := fun p q θ a b d => by rw [H.clampT p q θ a b, max_eq_right d, max_eq_right (b.trans d)]
  have p1 := mul_pos hl hx0; have p2 := mul_pos hl hy; have p3 := mul_pos hl h0
  have q1 := mul_le_mul_of_nonneg_left h2 hl.le; have q2 := mul_le_mul_of_nonneg_left h1 hl.le
  unfold Phi
  rw [cs, cs, cs, fS _ p1 hx', fS _ p2 ly, fS _ p3 lz, fS _ hx0 hx, fS _ hy (h2.trans hx), fS _ h0 (h1.trans (h2.trans hx)),
    fd _ p1 hx', fd _ p2 ly, fd _ p3 lz, fd _ hx0 hx, fd _ hy (h2.trans hx), fd _ h0 (h1.trans (h2.trans hx)),
    fP _ _ _ p1 hx' p2 ly, fP _ _ _ p1 hx' p3 lz, fP _ _ _ p2 ly p3 lz, fP _ _ _ hx0 hx hy (h2.trans hx), fP _ _ _ hx0 hx h0 (h1.trans (h2.trans hx)), fP _ _ _ hy (h2.trans hx) h0 (h1.trans (h2.trans hx)),
    fT _ _ _ p2 q1 hx', fT _ _ _ p3 (q2.trans q1) hx', fT _ _ _ p3 q2 ly, fT _ _ _ hy h2 hx, fT _ _ _ h0 (h1.trans h2) hx, fT _ _ _ h0 h1 (h2.trans hx)]

/-- **`Facts.tri` from the runs**: `is` lists ranges of cells for the largest side. -/
theorem tri_of_runs (hT : D.T < 2 ^ 62) (k0 : ℕ) (h0 : ∀ i, 1 ≤ i → i + 1 < D.m → ∃ i0 i1, i0 ≤ i ∧ i < i1 ∧ D.run k0 i0 i1 = true)
    (h1 : ∀ i, 1 ≤ i → i + 1 < D.m → ∃ i0 i1, i0 ≤ i ∧ i < i1 ∧ D.runT k0 i0 i1 = true) :
    ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → x ≤ 4 * (n - 1) → x ≤ y + z → Phi n c C0 S T x y z < 0 := by
  have cells : ∀ {i j k : ℕ}, i + 1 < D.m → 1 ≤ i → j ≤ i → k ≤ j → ∀ {x y z : ℝ}, D.x i ≤ x → y ≤ D.x (j + 1) → z ≤ D.x (k + 1) →
      ∀ {s t u : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → u ∈ Set.Icc (0 : ℝ) 1 → x = D.at i s → y = D.at j t → z = D.at k u → 0 < z → z ≤ y → y ≤ x → x ≤ y + z →
      Phi n c C0 S T x y z < 0 := by
    intro i j k hi h1i hji hkj x y z a1 a2 a3 s t u hs ht hu ex ey ez b0 b1 b2 b3
    rcases lt_or_ge k k0 with hk | hk
    · obtain ⟨i0, i1, r0, r1, r⟩ := h1 i h1i hi
      exact cellT_ok H hi h1i hji hkj a1 a2 a3 hs ht hu ex ey ez b0 b1 b2 b3 (runT_cell r r0 r1 hji hk hkj)
    · obtain ⟨i0, i1, r0, r1, r⟩ := h0 i h1i hi
      exact cell_ok H hT hi hji hkj a1 a2 a3 hs ht hu ex ey ez b0 b1 b2 b3 (run_cell r r0 r1 hji hk hkj)
  have sz := H.size
  intro x y z p0 p1 p2 p3 p4
  have hy := p0.trans_le p1
  have hx := hy.trans_le p2
  have tp := p3.trans H.top
  rcases le_total x (D.x 1) with small | big
  · -- scaled so that the largest side is the first node
    have q0 : 0 < D.x 1 / x := div_pos (hx.trans_le small) hx
    have e : D.x 1 / x * x = D.x 1 := div_mul_cancel₀ _ hx.ne'
    have q1 := mul_le_mul_of_nonneg_left p2 q0.le; have q2 := mul_le_mul_of_nonneg_left p1 q0.le
    have q3 := mul_le_mul_of_nonneg_left p4 q0.le
    rw [← Phi_scale H q0 p0 p1 p2 small e.le]
    have r1 := q1; rw [e] at r1
    have m1 := H.x_mono (i := 1) (j := D.m - 1) (by omega) (by omega)
    obtain ⟨j, hj, j0, j1, t, ht, ey⟩ := H.loc (mul_pos q0 hy) (r1.trans m1)
    obtain ⟨k, hk, k0', k1, u, hu, ez⟩ := H.loc (mul_pos q0 p0) ((q2.trans r1).trans m1)
    have hj0 : j ≤ 0 := H.loc_le (i := 0) (by omega) hj le_rfl r1 j0
    have hkj : k ≤ j := H.loc_le hj hk q2 j1 k0'
    exact cells (i := 1) (by omega) le_rfl (by omega) hkj e.ge j1 k1 (s := 0) ⟨le_rfl, zero_le_one⟩ ht hu (by rw [e]; unfold Dat.at; ring) ey ez (mul_pos q0 p0) q2 q1 (by linarith)
  · rcases big.eq_or_lt with eq | big
    · obtain ⟨j, hj, j0, j1, t, ht, ey⟩ := H.loc hy (p2.trans tp)
      obtain ⟨k, hk, k0', k1, u, hu, ez⟩ := H.loc p0 ((p1.trans p2).trans tp)
      have hj0 : j ≤ 0 := H.loc_le (i := 0) (by omega) hj p2 eq.ge j0
      exact cells (i := 1) (by omega) le_rfl (by omega) (H.loc_le hj hk p1 j1 k0') eq.le j1 k1 (s := 0) ⟨le_rfl, zero_le_one⟩ ht hu (by rw [← eq]; unfold Dat.at; ring) ey ez p0 p1 p2 p4
    · obtain ⟨i, hi, i0, i1, s, hs, ex⟩ := H.loc hx tp
      obtain ⟨j, hj, j0, j1, t, ht, ey⟩ := H.loc hy (p2.trans tp)
      obtain ⟨k, hk, k0', k1, u, hu, ez⟩ := H.loc p0 ((p1.trans p2).trans tp)
      have h1i : 1 ≤ i := by
        by_contra q
        have : i = 0 := by omega
        subst this
        exact absurd i1 (not_le.2 big)
      exact cells hi h1i (H.loc_le hi hj p2 i1 j0) (H.loc_le hj hk p1 j1 k0') i0.le j1 k1 hs ht hu ex ey ez p0 p1 p2 p4
end
end SigmaFifteen.Tri
#print axioms SigmaFifteen.Tri.tri_of_runs
