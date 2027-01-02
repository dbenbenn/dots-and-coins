import Solutions.Sigma15R.TriG
/-! # Triangles with far sides: the trees, the loops, and all triangles with a far side -/
set_option autoImplicit false
namespace SigmaFifteen.FarR
open SigmaFourteen SigmaFifteen SigmaFifteen.Tri Real

section
variable {D : Dat} {c : PartB.Cert} {C0 : ℝ} {S : ℝ → ℝ} {T : ℝ → ℝ → ℝ → ℝ} (H : D.OK 15 c C0 S T)
  {P : Array ℤ} {t : ℕ → ℝ} (hP : ∀ i, i + 1 < D.m → ∀ a ∈ Set.Icc (0 : ℝ) 1, 2 ^ 16 * Pf c t (D.at i a) ≤ (1 - a) * P[i]! + a * P[i + 1]!)
include H hP

theorem box2_ok {C : FarC} (F : FarBounds C.t1 C.t2 C.t3 C.B C.E C.J) {K : ℤ} (hK : 2 ^ 16 * (base c C0 + 2 * dgf c t + 2 * ff c t) - 2 * 2 ^ 26 ≤ K)
    {J : Iv} (hJ : J.good D.m) (h : box2 D P C K J = true) {s x y : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hz : 0 < D.at J.i (J.pl s))
    (hy : 56 < y) (hyx : y ≤ x) (hxs : x ≤ y + D.at J.i (J.pl s)) :
    base c C0 + 2 * dgf c t + 2 * ff c t + (s3 x + s3 y + v3 x (D.at J.i (J.pl s)) (ang x (D.at J.i (J.pl s)) y) + v3 y (D.at J.i (J.pl s)) (ang y (D.at J.i (J.pl s)) x) + v3 x y (ang x y (D.at J.i (J.pl s)))) +
      2 * sideF 15 c S (D.at J.i (J.pl s)) + 4 * Pf c t (D.at J.i (J.pl s)) < 0 := by
  unfold box2 at h; dsimp only at h
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have far := far_two F hyx hy hxs (at_cov C.E H hJ hs) (at_cov C.J H hJ hs)
  generalize gTwo C.t2 C.t3 C.B (cov C.E (D.pt J 0) (D.pt J 1)) (cov C.J (D.pt J 0) (D.pt J 1)) = G at *
  obtain ⟨b1, b2⟩ := ends_ok H hP hJ hs hz
  have key : a1 (fun e => 2 * (2 ^ 24 * (sde D J e : ℝ)) + 4 * lnv P J e + (K + G) * 2 ^ 24) s ≤ a1 (fun _ => -1) s := by
    refine a1_mono hs fun e he => ?_
    have v := h e he
    have v' : 2 * (((sde D J e <<< 24 : ℕ) : ℤ)) + 4 * lnv P J e + (K + G) * 16777216 ≤ -1 := by omega
    rw [Nat.shiftLeft_eq] at v'
    have v'' : 2 * (((sde D J e * 2 ^ 24 : ℕ) : ℝ)) + 4 * lnv P J e + (K + G) * 16777216 ≤ -1 := by exact_mod_cast v'
    push_cast at v''; norm_num at v'' ⊢; linarith
  rw [le_div_iff₀ (by positivity)] at far
  simp only [a1] at key b1 b2
  nlinarith

omit H hP in
theorem go1_ok {C : FarC} {K : ℤ} {Q : ℝ → ℝ → Prop}
    (hb : ∀ I J : Iv, I.good D.m → J.good D.m → J.i ≤ I.i → box1 D P C K I J = true → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, Q (D.at I.i (I.pl s)) (D.at J.i (J.pl s'))) :
    ∀ (n : ℕ) (I J : Iv), I.good D.m → J.good D.m → J.i ≤ I.i → go1 D P C K n I J = true → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, Q (D.at I.i (I.pl s)) (D.at J.i (J.pl s'))
  | 0, _, _, _, _, _, h => by simp [go1] at h
  | n + 1, I, J, hI, hJ, hji, h => by
    intro s hs s' hs'
    rw [go1, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hb I J hI hJ hji h s hs s' hs'
    dsimp only at h
    have ih := go1_ok hb n
    obtain ⟨e, he, u, hu, q⟩ := I.kid_pl hs
    obtain ⟨e', he', u', hu', q'⟩ := J.kid_pl hs'
    split_ifs at h with a b b
    · have la : I.l < 12 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at a; exact a.1
      have lb : J.l < 12 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at b; exact b.1
      simp only [Bool.and_eq_true] at h
      have := ih (I.kid e) (J.kid e') (Iv.kid_good hI la he) (Iv.kid_good hJ lb he') hji (by
        interval_cases e <;> interval_cases e'
        · exact h.1.1.1
        · exact h.1.1.2
        · exact h.1.2
        · exact h.2) u hu u' hu'
      rw [q, q'] at this; exact this
    · have la : I.l < 12 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at a; exact a.1
      simp only [Bool.and_eq_true] at h
      have := ih (I.kid e) J (Iv.kid_good hI la he) hJ hji (by interval_cases e; exacts [h.1, h.2]) u hu s' hs'
      rw [q] at this; exact this
    · have lb : J.l < 12 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at b; exact b.1
      simp only [Bool.and_eq_true] at h
      have := ih I (J.kid e') hI (Iv.kid_good hJ lb he') hji (by interval_cases e'; exacts [h.1, h.2]) s hs u' hu'
      rw [q'] at this; exact this
omit H hP in
theorem go2_ok {C : FarC} {K : ℤ} {Q : ℝ → Prop} (hb : ∀ J : Iv, J.good D.m → box2 D P C K J = true → ∀ s ∈ Set.Icc (0 : ℝ) 1, Q (D.at J.i (J.pl s))) :
    ∀ (n : ℕ) (J : Iv), J.good D.m → go2 D P C K n J = true → ∀ s ∈ Set.Icc (0 : ℝ) 1, Q (D.at J.i (J.pl s))
  | 0, _, _, h => by simp [go2] at h
  | n + 1, J, hJ, h => by
    intro s hs
    rw [go2, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨l, h⟩
    · exact hb J hJ h s hs
    obtain ⟨e, he, u, hu, q⟩ := J.kid_pl hs
    have := go2_ok hb n (J.kid e) (Iv.kid_good hJ l he) (by interval_cases e; exacts [h.1, h.2]) u hu
    rw [q] at this; exact this
end

/-! ## The numbers of the certificate -/
open Tri.K Finset
/-- the row of the certificate beyond 56 -/
noncomputable def FarC.t (C : FarC) (r : ℕ) : ℝ := (C.tf[r]! : ℝ) / 2 ^ 16
theorem dot0 (a b : Array ℤ) (n : ℕ) : (dot a b n 0 : ℝ) / 2 ^ 32 = ∑ r ∈ range n, (a[r]! : ℝ) / 2 ^ 16 * ((b[r]! : ℝ) / 2 ^ 16) := by
  rw [dot_eq, zero_add]; push_cast; rw [sum_div]; exact sum_congr rfl fun r _ => by ring
theorem up_div (a : ℤ) {b : ℤ} (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℤ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  exact_mod_cast (Int.lt_ediv_add_one_mul_self a hb).le
theorem C_dot (c : Cer) : c.cert.C = (dot c.kap c.kap c.R 0 : ℝ) / 2 ^ 32 := C_cast c
theorem kb_ok (C : FarC) (I : Inp) : 2 ^ 16 * base I.c.cert (I.c0 / 2 ^ 32) ≤ C.kb I := by
  refine le_trans (le_of_eq ?_) (up_div _ (by norm_num))
  unfold base; rw [C_dot]; push_cast; ring
theorem ff_eq (C : FarC) (I : Inp) : ff I.c.cert C.t = (dot C.tf C.tf I.c.R 0 : ℝ) / 2 ^ 32 := (dot0 _ _ _).symm
theorem kf_eq (C : FarC) (I : Inp) : kf I.c.cert C.t = (dot I.c.kap C.tf I.c.R 0 : ℝ) / 2 ^ 32 := (dot0 _ _ _).symm
theorem kd_ok (C : FarC) (I : Inp) : 2 ^ 16 * dgf I.c.cert C.t ≤ C.kd I := by
  refine le_trans (le_of_eq ?_) (up_div _ (by norm_num))
  unfold dgf; rw [ff_eq, kf_eq]; push_cast; ring
theorem kf_ok (C : FarC) (I : Inp) : 2 ^ 16 * ff I.c.cert C.t ≤ C.kf I := by
  refine le_trans (le_of_eq ?_) (up_div _ (by norm_num))
  rw [ff_eq]; push_cast; ring

theorem Pf_pl (C : FarC) (c : Cer) (h : Inc c.N) {k : ℕ} (hk : k + 1 < c.N.size) {x : ℝ} (h0 : nd c.N k ≤ x) (h1 : x ≤ nd c.N (k + 1)) :
    Pf c.cert C.t x = (1 - (x - nd c.N k) / (nd c.N (k + 1) - nd c.N k)) * ((C.pf c k : ℝ) / 2 ^ 32) + (x - nd c.N k) / (nd c.N (k + 1) - nd c.N k) * ((C.pf c (k + 1) : ℝ) / 2 ^ 32) := by
  have e : ∀ k, (C.pf c k : ℝ) / 2 ^ 32 = ∑ r ∈ range c.R, C.t r * c.ell 0 r k := fun k => dot0 _ _ _
  rw [e, e, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  change C.t r * pl (c.N.size - 1) (nd c.N) (c.ell 0 r) x = _
  rw [pl_cell h.ord.2 (by omega : k < c.N.size - 1) h0 h1]; ring

/-- the entry of a node -/
theorem mkPn_ge (C : FarC) {I : Inp} (G : I.Good) {i : ℕ} (hi : i < I.X.size) : 2 ^ 16 * Pf I.c.cert C.t (xc I.X i) ≤ (C.mkPn I)[i]! := by
  obtain ⟨n1, n2, n3⟩ := G.cN.node i hi
  have hw := G.incN.2 _ n1
  rw [Pf_pl C I.c G.incN n1 (cl_node n2) (cl_node' n3)]
  unfold FarC.mkPn; dsimp only
  rw [get_map _ hi]
  generalize I.lN[i]! = k at *
  have w0 : (0 : ℤ) < 65536 * ((I.c.N[k + 1]! - I.c.N[k]! : ℕ) : ℤ) := by push_cast [Nat.cast_sub hw.le]; omega
  refine le_trans (le_of_eq ?_) (up_div _ w0)
  have w2 : (I.c.N[k]! : ℝ) < I.c.N[k + 1]! := by exact_mod_cast hw
  have w1 : (0 : ℝ) < (I.c.N[k + 1]! : ℝ) - I.c.N[k]! := sub_pos.2 w2
  unfold xc nd; push_cast [Nat.cast_sub hw.le, Nat.cast_sub n2]
  field_simp; ring

theorem mkPn_ok (C : FarC) {I : Inp} (G : I.Good) {i : ℕ} (hi : i + 1 < I.X.size) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    2 ^ 16 * Pf I.c.cert C.t ((1 - a) * nd I.X i + a * nd I.X (i + 1)) ≤ (1 - a) * (C.mkPn I)[i]! + a * (C.mkPn I)[i + 1]! := by
  obtain ⟨n1, n2, n3⟩ := G.cN.cell i hi
  have e : Pf I.c.cert C.t ((1 - a) * nd I.X i + a * nd I.X (i + 1)) = (1 - a) * Pf I.c.cert C.t (xc I.X i) + a * Pf I.c.cert C.t (xc I.X (i + 1)) := by
    unfold Pf; rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [cert_clamp I.c G.incN G.first, max_pt G.zero G.incX G.size hi ha]
    change C.t r * pl (I.c.N.size - 1) (nd I.c.N) (I.c.ell 0 r) _ = (1 - a) * (C.t r * pl (I.c.N.size - 1) (nd I.c.N) (I.c.ell 0 r) _) + a * (C.t r * pl (I.c.N.size - 1) (nd I.c.N) (I.c.ell 0 r) _)
    rw [pl_sub G.incN.ord.2 (by omega : I.lN[i]! < I.c.N.size - 1) (cl_node n2) (cl_node' n3) (xc_le G.incX hi) ha]; ring
  rw [e]
  have u := mul_le_mul_of_nonneg_left (mkPn_ge C G (i := i) (by omega)) (sub_nonneg.2 ha.2)
  have v := mul_le_mul_of_nonneg_left (mkPn_ge C G hi) ha.1
  linarith

/-! ## All triangles with a far side -/
theorem far1_go {D : Dat} {I : Inp} {C : FarC} {i0 i1 : ℕ} (h : far1 D I C i0 i1 = true) {i j : ℕ} (h0 : i0 ≤ i) (h1 : i < i1) (hj : j ≤ i) :
    go1 D (C.mkPn I) C (C.k1 I) 24 ⟨i, 0, 0⟩ ⟨j, 0, 0⟩ = true := by
  unfold far1 at h; dsimp only at h
  rw [List.all_eq_true] at h
  have a := h _ (List.mem_map.2 ⟨i - i0, List.mem_range.2 (by omega), rfl⟩)
  have a : ((List.range (i0 + (i - i0) + 1)).all fun j => go1 D (C.mkPn I) C (C.k1 I) 24 ⟨i0 + (i - i0), 0, 0⟩ ⟨j, 0, 0⟩) = true := a
  rw [List.all_eq_true] at a
  have := a j (List.mem_range.2 (by omega))
  rwa [Nat.add_sub_cancel' h0] at this

/-- **All triangles with a side beyond 56**, from the checks of the program -/
theorem far_neg {I : Inp} (hc : I.chk = true) (hn : 0 < I.c.NM) {tv : ℕ → ℕ → ℕ → ℕ} {raise : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {T : ℝ → ℝ → ℝ → ℝ} (hT : TOK I.X I.Y I.oT tv raise T)
    {C : FarC} (F : FarBounds C.t1 C.t2 C.t3 C.B C.E C.J) (h2 : far23 (mkDat I tv raise) I C = true)
    (h1 : ∀ i, i + 1 < (mkDat I tv raise).m → ∃ i0 i1, i0 ≤ i ∧ i < i1 ∧ far1 (mkDat I tv raise) I C i0 i1 = true)
    (hS : ∀ r, 0 < r → r ≤ 56 → S15 r ≤ Sv I.X I.V r) (hT' : ∀ r s θ, 0 < s → s ≤ r → r ≤ 56 → 0 ≤ θ → θ ≤ π → T15 r s θ ≤ T r s θ) :
    ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → x ≤ y + z → 56 < x → Phi 15 (cut I.c.cert C.t) (I.c0 / 2 ^ 32) S15 T15 x y z < 0 := by
  have H := mkDat_ok hc hT
  have G := I.chk_ok hc
  set D := mkDat I tv raise with hD
  have hm : D.m = I.X.size := rfl
  have hP : ∀ i, i + 1 < D.m → ∀ a ∈ Set.Icc (0 : ℝ) 1, 2 ^ 16 * Pf I.c.cert C.t (D.at i a) ≤ (1 - a) * (C.mkPn I)[i]! + a * (C.mkPn I)[i + 1]! :=
    fun i hi a ha => mkPn_ok C G hi ha
  have kb := kb_ok C I; have kd := kd_ok C I; have kf := kf_ok C I
  unfold far23 at h2; dsimp only at h2
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h2
  obtain ⟨h3, h2⟩ := h2
  have top : (56 : ℝ) ≤ D.x (D.m - 1) := by have := H.top; norm_num at this; exact this
  have NM : 0 < I.c.cert.NM := hn
  intro x y z hz hzy hyx hxs hx
  have hy := hz.trans_le hzy
  rcases le_or_gt y 56 with y56 | y56
  · -- one far side
    have z56 := hzy.trans y56
    obtain ⟨A1, A2, -⟩ := Tri.angle hy hz (by linarith) (by linarith) (by linarith) hxs
    have := phi_one (t := C.t) (C0 := (I.c0 : ℝ) / 2 ^ 32) NM hx y56 z56 (hS y hy y56) (hS z hz z56) (hT' y z (ang y z x) hz hzy y56 A1.1 A1.2)
    obtain ⟨i, hi, i0, i1, s, hs, ey⟩ := H.loc hy (y56.trans top)
    obtain ⟨j, hj, j0, j1, u, hu, ez⟩ := H.loc hz (z56.trans top)
    have hji := H.loc_le hi hj hzy i1 j0
    obtain ⟨a, b, ha, hb, h⟩ := h1 i hi
    have g := go1_ok (P := C.mkPn I) (C := C) (K := C.k1 I)
      (Q := fun y z => 0 < z → z ≤ y → y ≤ x → x ≤ y + z → base I.c.cert (I.c0 / 2 ^ 32) + dgf I.c.cert C.t + (s3 x + v3 x y (ang x y z) + v3 x z (ang x z y)) + 2 * sideF 15 I.c.cert (Sv I.X I.V) y + 2 * sideF 15 I.c.cert (Sv I.X I.V) z +
        2 * Pf I.c.cert C.t y + 2 * Pf I.c.cert C.t z + 2 * cornerF I.c.cert T y z (ang y z x) < 0)
      (fun A B hA hB hAB k s hs s' hs' q0 q1 q2 q3 => box1_ok H hP F (by unfold FarC.k1; push_cast; linarith) hA hB hAB k hs hs' q0 q1 hx q2 q3 _ _)
      24 ⟨i, 0, 0⟩ ⟨j, 0, 0⟩ (good0 hi) (good0 hj) hji (far1_go h ha hb hji) s hs u hu
    simp only [pl0] at g
    rw [← ey, ← ez] at g
    have g := g hz hzy hyx hxs
    unfold cornerF sideF at g
    rw [show cos (ang y z x) = PartB.cosl y z x from A2, show (((15 : ℕ) : ℝ) - 2) = 13 by norm_num] at g
    linarith
  · rcases le_or_gt z 56 with z56 | z56
    · have := phi_two (t := C.t) (C0 := (I.c0 : ℝ) / 2 ^ 32) NM hx y56 z56 (hS z hz z56)
      obtain ⟨j, hj, j0, j1, u, hu, ez⟩ := H.loc hz (z56.trans top)
      have g := go2_ok (P := C.mkPn I) (C := C) (K := C.k2 I)
        (Q := fun z => 0 < z → x ≤ y + z → base I.c.cert (I.c0 / 2 ^ 32) + 2 * dgf I.c.cert C.t + 2 * ff I.c.cert C.t + (s3 x + s3 y + v3 x z (ang x z y) + v3 y z (ang y z x) + v3 x y (ang x y z)) +
          2 * sideF 15 I.c.cert (Sv I.X I.V) z + 4 * Pf I.c.cert C.t z < 0)
        (fun B hB k s hs q0 q1 => box2_ok H hP F (by unfold FarC.k2; push_cast; linarith) hB k hs q0 y56 hyx q1)
        13 ⟨j, 0, 0⟩ (good0 hj) (h2 j (by omega)) u hu
      simp only [pl0] at g
      rw [← ez] at g
      have g := g hz hxs
      unfold sideF at g
      rw [show (((15 : ℕ) : ℝ) - 2) = 13 by norm_num] at g
      linarith
    · have := phi_three (t := C.t) (C0 := (I.c0 : ℝ) / 2 ^ 32) NM hx y56 z56
      have f := far_three F hx y56 z56 (ang x y z) (ang x z y) (ang y z x)
      have h3' : (C.kb I : ℝ) + 3 * C.kd I + 6 * C.kf I + 3 * C.t3 < 0 := by exact_mod_cast h3
      have f' : 2 ^ 16 * (s3 x + s3 y + s3 z + v3 x y (ang x y z) + v3 x z (ang x z y) + v3 y z (ang y z x)) ≤ 3 * C.t3 := by
        have : (3 : ℝ) * (C.t3 / 2 ^ 16) = 3 * C.t3 / 2 ^ 16 := by ring
        rw [this, le_div_iff₀ (by positivity)] at f; linarith
      linarith
end SigmaFifteen.FarR
#print axioms SigmaFifteen.FarR.far_neg
