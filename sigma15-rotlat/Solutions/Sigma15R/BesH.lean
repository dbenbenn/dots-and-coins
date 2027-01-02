import Solutions.Sigma15R.BesG
/-! # Scans of Bessel series: the values of the pair series at a node -/
set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
namespace SigmaFifteen.Bes
open SigmaFourteen.Rotlat SigmaFifteen.FarR Finset

/-- the series at the node `z` as a list -/
def L2 (P : Pr) (co : ℕ → ℕ → ℕ → ℤ) (z : ℕ) : List (ℕ × ℕ × ℝ) :=
  (List.range P.sh.length).flatMap fun s => (List.range (P.NM + 1)).map fun m => ((P.sh.getD s default).N, m, (co s m z : ℝ) / 2 ^ 24)

/-- what is needed of the data of the pair series; `co s m z`: coefficients, `c z`: constants, unit `2^-24` -/
structure PrR (P : Pr) (co : ℕ → ℕ → ℕ → ℤ) (c : ℕ → ℤ) : Prop where
  NM : P.NM ≤ 60
  sh : ∀ s ∈ P.sh, ShR s
  cp : P.cp = (List.range P.sh.length).map fun s => (List.range (P.NM + 1)).map fun m => PZ 72 P.n (co s m)
  small : ∀ m ≤ P.NM, ∀ z < P.n, ∑ s ∈ range P.sh.length, |co s m z| ≤ 2 ^ 34
  c0 : P.c0 = (List.range P.n).map c
  er : ∃ ef : ℕ → ℕ, P.er = (List.range P.n).map ef ∧ ∀ z < P.n, (∑ m ∈ range (P.NM + 1), ∑ s ∈ range P.sh.length, |(co s m z : ℝ)|) / 2 ^ 24 * (3 / 10 ^ 6) + 61 / 2 ^ 30 ≤ (ef z : ℝ) / 2 ^ 30
  dd : ∀ z < P.n, sum2 (L2 P co z) ≤ ((P.dd.getD z 0 : ℕ) : ℝ)

theorem sum_flat {α : Type*} (f : α → ℝ) (g : ℕ → List α) : ∀ n, (((List.range n).flatMap g).map f).sum = ∑ i ∈ range n, ((g i).map f).sum
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, sum_flat f g n, sum_range_succ]; simp
theorem sum_lr (f : ℕ → ℝ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- the series as a trigonometric polynomial -/
theorem ser2_L2 (P : Pr) (co : ℕ → ℕ → ℕ → ℤ) (z : ℕ) (c0 r φ : ℝ) :
    ser2 c0 (L2 P co z) r φ = c0 + ∑ m ∈ range (P.NM + 1), (∑ s ∈ range P.sh.length, (co s m z : ℝ) / 2 ^ 24 * BI m (wn (P.sh.getD s default).N * r)) * Real.cos (m * φ) := by
  unfold ser2 L2; rw [sum_flat, sum_congr rfl fun s _ => by rw [List.map_map, sum_lr], sum_comm]
  congr 1; refine sum_congr rfl fun m _ => ?_
  rw [sum_mul]; refine sum_congr rfl fun s _ => ?_
  simp only [Function.comp, BJ_eq]
theorem PrR.N4 {P : Pr} {co : ℕ → ℕ → ℕ → ℤ} {c : ℕ → ℤ} (h : PrR P co c) (z : ℕ) : ∀ t ∈ L2 P co z, 4 ≤ t.1 ∧ t.2.1 ≤ 60 := fun t ht => by
  unfold L2 at ht
  obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ht
  have hs := List.mem_range.1 hs; have hm := List.mem_range.1 hm; have := h.NM
  refine ⟨?_, by simp only; omega⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
  exact (h.sh _ (List.getElem_mem hs)).N4

/-- the program's Bessel values -/
theorem Vs_near {s : Sh} (hs : ShR s) {e j : ℕ} {w q : ℤ} (hr : RR e j w q) {m : ℕ} (hm : m ≤ 60) :
    |(Vs e j w q s m : ℝ) / 2 ^ 33 - BI m (wn s.N * (j / 2 ^ e))| ≤ 3 / 10 ^ 6 ∧ |Vs e j w q s m| ≤ 2 ^ 30 := by
  obtain ⟨x1, h0, h1, hI⟩ := j01_near hs hr
  have a := vv_near x1 h0 h1 (dl_near x1 hI) m hm
  refine ⟨a, ?_⟩
  have b : |BI m (wn s.N * (j / 2 ^ e))| ≤ 83 / 1000 := by
    refine (BI_amp62 (X := 201) (by norm_num) x1 (by omega)).trans ?_
    have : (1417 / 100 : ℝ) ≤ √(wn s.N * (j / 2 ^ e)) := Real.le_sqrt_of_sq_le (by linarith)
    calc _ ≤ 7997 / 10000 / (1417 / 100) * (201 / (201 - 63) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have a' : |(Vs e j w q s m : ℝ) / 2 ^ 33 - BI m (wn s.N * (j / 2 ^ e))| ≤ 3 / 10 ^ 6 := a
  set V := Vs e j w q s m
  have c : |(V : ℝ)| ≤ 2 ^ 30 := by
    have a := abs_le.1 a'; have b := abs_le.1 b
    rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith [a.1, a.2, b.1, b.2]
  exact_mod_cast c

def tt (T : Array (ℤ × ℤ)) (a0 m a : ℕ) : ℤ := (T[(4 * m * (a0 + a)) % 4096]!).1
def TabC (T : Array (ℤ × ℤ)) : Prop := ∀ i : ℕ, i < 4096 → |((T[i]!).1 : ℝ) / 2 ^ 30 - Real.cos (i * th0)| ≤ 1001 / 1000 / 2 ^ 30
theorem tt_near {T : Array (ℤ × ℤ)} (hT : TabC T) (a0 m a : ℕ) :
      |(tt T a0 m a : ℝ) / 2 ^ 30 - Real.cos (m * (Real.pi * ((a0 + a : ℕ) : ℝ) / 512))| ≤ 1001 / 1000 / 2 ^ 30 := by
    have h := hT ((4 * m * (a0 + a)) % 4096) (Nat.mod_lt _ (by norm_num))
    have e : (m : ℝ) * (Real.pi * ((a0 + a : ℕ) : ℝ) / 512) = ((4 * m * (a0 + a) % 4096 : ℕ) : ℝ) * th0 + ((4 * m * (a0 + a) / 4096 : ℕ) : ℝ) * (2 * Real.pi) := by
      have : ((4 * m * (a0 + a) : ℕ) : ℝ) = 4096 * ((4 * m * (a0 + a) / 4096 : ℕ) : ℝ) + ((4 * m * (a0 + a) % 4096 : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod _ 4096).symm
      have e2 : (m : ℝ) * (Real.pi * ((a0 + a : ℕ) : ℝ) / 512) = ((4 * m * (a0 + a) : ℕ) : ℝ) * th0 := by unfold th0; push_cast; ring
      rw [e2, this]; unfold th0; ring
    rw [e, Real.cos_add_nat_mul_two_pi]; exact h
theorem ex_tab (a0 n : ℕ) : ∃ T, TabC T ∧ (List.range n).map (cosP tab a0) = (List.range n).map (cosP T a0) := ⟨tab, fun _ hi => (tab_near hi).1, rfl⟩
theorem cosP_eq (T : Array (ℤ × ℤ)) (a0 m : ℕ) : cosP T a0 m = PZ 96 (513 - a0) (tt T a0 m) := pack_eq _ _ _
theorem tt_le {T : Array (ℤ × ℤ)} (hT : TabC T) (a0 m a : ℕ) : |tt T a0 m a| ≤ 2 ^ 31 := by
  have h := abs_le.1 (tt_near hT a0 m a); have b := abs_le.1 (Real.abs_cos_le_one (m * (Real.pi * ((a0 + a : ℕ) : ℝ) / 512)))
  generalize Real.cos (m * (Real.pi * ((a0 + a : ℕ) : ℝ) / 512)) = x at h b
  have : |(tt T a0 m a : ℝ)| ≤ 2 ^ 31 := by rw [abs_le]; norm_num at h ⊢; constructor <;> linarith [h.1, h.2, b.1, b.2]
  exact_mod_cast this

/-- the angles of the nodes -/
def ph (a : ℕ) : ℝ := Real.pi * (a : ℝ) / 512

theorem mkPre_tb (P : Pr) (a0 : ℕ) : (mkPre P a0).tb = tab := by unfold mkPre; rfl
theorem mkPre_a0 (P : Pr) (a0 : ℕ) : (mkPre P a0).a0 = a0 := by unfold mkPre; rfl
theorem mkPre_o1 (P : Pr) (a0 : ℕ) : (mkPre P a0).o1 = ones 72 P.n := by unfold mkPre; rfl
theorem mkPre_o2 (P : Pr) (a0 : ℕ) : (mkPre P a0).o2 = ones 96 (513 - a0) := by unfold mkPre; rfl
theorem mkPre_C (P : Pr) (a0 : ℕ) : (mkPre P a0).C = (List.range (P.NM + 1)).map (cosP tab a0) := by unfold mkPre; rfl

set_option maxHeartbeats 4000000 in
/-- **the values at a node** -/
theorem valsP_sound {P : Pr} {co : ℕ → ℕ → ℕ → ℤ} {c : ℕ → ℤ} (h : PrR P co c) {a0 e j : ℕ} (jm : j ≤ 2 ^ 24) (r0 : 111 / 2 ≤ (j : ℝ) / 2 ^ e) {vs : List (List ℤ)}
    (hv : valsP P (mkPre P a0) e j = some vs) :
    ∃ v : ℕ → ℕ → ℤ, vs = ((List.range P.n).map fun z => (List.range (513 - a0)).map (v z)) ∧
      ∀ z < P.n, ∀ a < 512 - a0, ∀ φ ∈ Set.Icc (ph (a0 + a)) (ph (a0 + a + 1)), ser2 (c z / 2 ^ 24) (L2 P co z) (j / 2 ^ e) φ ≤ lin (ph (a0 + a)) (ph (a0 + a + 1)) (v z a / 2 ^ 30) (v z (a + 1) / 2 ^ 30) φ := by
  unfold valsP at hv; dsimp only at hv
  rw [mkPre_tb, mkPre_a0, mkPre_o1, mkPre_o2, mkPre_C] at hv
  obtain ⟨T, hT, eT⟩ := ex_tab a0 (P.NM + 1)
  rw [eT] at hv
  split_ifs at hv with hw
  have hr := RR_of jm r0 hw
  have hv := Option.some.inj hv
  set w : ℤ := (wOf e j : ℤ)
  set q : ℤ := Int.ofNat (2 ^ (36 + e) / j)
  obtain ⟨ef, he1, he2⟩ := h.er
  set M := P.NM + 1 with hM
  set nS := P.sh.length with hnS
  set F : ℕ → ℕ → ℤ := fun m z => 0 + ∑ s ∈ range nS, co s m z * Vs e j w q (P.sh.getD s default) m with hF
  have shs : ∀ s < nS, ShR (P.sh.getD s default) := fun s hs => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]; exact h.sh _ (List.getElem_mem hs)
  have m60 : ∀ m < M, m ≤ 60 := fun m hm => by have := h.NM; omega
  have Fb : ∀ m < M, ∀ z < P.n, |F m z| ≤ 2 ^ 64 := fun m hm z hz => by
    simp only [hF, zero_add]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ s ∈ range nS, |co s m z| * 2 ^ 30 := sum_le_sum fun s hs => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Vs_near (shs s (mem_range.1 hs)) hr (m60 m hm)).2 (abs_nonneg _)
      _ = (∑ s ∈ range nS, |co s m z|) * 2 ^ 30 := (sum_mul _ _ _).symm
      _ ≤ 2 ^ 34 * 2 ^ 30 := mul_le_mul_of_nonneg_right (h.small m (by omega) z hz) (by norm_num)
      _ = _ := by norm_num
  have eA : accs tab e j w q P.sh P.cp (List.replicate (P.NM + 1) 0) = (List.range M).map fun m => PZ 72 P.n (F m) := by
    have : List.replicate (P.NM + 1) (0 : ℤ) = (List.range M).map fun m => PZ 72 P.n (fun _ => 0) := by simp [PZ, hM]
    rw [this, h.cp]; exact accs_eq e j w q M P.n P.sh co fun _ _ => 0
  have eR : List.replicate P.n ((0 : ℤ), (0 : ℕ)) = (List.range P.n).map fun _ => ((0 : ℤ), (0 : ℕ)) := by simp
  set g : ℕ → ℕ → ℤ := fun z m => F m z >>> 27 with hg
  set G : ℕ → ℕ → ℤ := fun z a => ∑ m ∈ range M, g z m * tt T a0 m a with hG
  have gb : ∀ z < P.n, ∀ m < M, |g z m| ≤ 2 ^ 38 := fun z hz m hm => by
    have b := abs_le.1 (Fb m hm z hz); have s := shr_real (F m z) 27
    have b1 : (-(2 ^ 64) : ℝ) ≤ F m z := by exact_mod_cast b.1
    have b2 : (F m z : ℝ) ≤ 2 ^ 64 := by exact_mod_cast b.2
    have : |((g z m : ℤ) : ℝ)| ≤ 2 ^ 38 := by
      simp only [hg]; rw [abs_le]; norm_num at s b1 b2 ⊢; constructor <;> linarith [s.1, s.2]
    exact_mod_cast this
  have Mle : (M : ℤ) ≤ 61 := by have := h.NM; exact_mod_cast (by omega : M ≤ 61)
  have Gb : ∀ z < P.n, ∀ a < 513 - a0, |G z a| < 2 ^ 95 := fun z hz a _ => by
    refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
    calc _ ≤ ∑ m ∈ range M, (2 ^ 38 * 2 ^ 31 : ℤ) := sum_le_sum fun m hm => by
          rw [abs_mul]; exact mul_le_mul (gb z hz m (mem_range.1 hm)) (tt_le hT _ _ _) (abs_nonneg _) (by norm_num)
      _ = M * (2 ^ 38 * 2 ^ 31) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ 61 * (2 ^ 38 * 2 ^ 31) := mul_le_mul_of_nonneg_right Mle (by norm_num)
      _ < _ := by norm_num
  rw [eA, eR, modes_eq P.n M 0 _ F _ (fun m hm z hz => (Fb m hm z hz).trans_lt (by norm_num)), h.c0, he1,
    vals_eq (513 - a0) P.n _ G c ef (fun z hz => by
      simp only [hG, zero_add]; unfold PZ
      simp only [cosP_eq, PZ, mul_sum, sum_mul]; rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun m _ => by ring) Gb] at hv
  refine ⟨_, hv.symm, fun z hz a ha φ hφ => ?_⟩
  -- the real side
  have pi0 := Real.pi_pos
  set r := (j : ℝ) / 2 ^ e
  rw [ser2_L2]
  set gr : ℕ → ℝ := fun m => (g z m : ℝ) / 2 ^ 30 with hgr
  have near1 : ∀ m < M, |∑ s ∈ range nS, (co s m z : ℝ) / 2 ^ 24 * BI m (wn (P.sh.getD s default).N * r) - gr m| ≤ (∑ s ∈ range nS, |(co s m z : ℝ)|) / 2 ^ 24 * (3 / 10 ^ 6) + 1 / 2 ^ 30 := fun m hm => by
    have a1 : |∑ s ∈ range nS, (co s m z : ℝ) / 2 ^ 24 * BI m (wn (P.sh.getD s default).N * r) - (F m z : ℝ) / 2 ^ 57| ≤ (∑ s ∈ range nS, |(co s m z : ℝ)|) / 2 ^ 24 * (3 / 10 ^ 6) := by
      have : (F m z : ℝ) / 2 ^ 57 = ∑ s ∈ range nS, (co s m z : ℝ) / 2 ^ 24 * ((Vs e j w q (P.sh.getD s default) m : ℝ) / 2 ^ 33) := by
        simp only [hF, zero_add]; push_cast; rw [sum_div]; exact sum_congr rfl fun s _ => by ring
      rw [this, ← sum_sub_distrib, sum_div, sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
      rw [← mul_sub, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 24), abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (Vs_near (shs s (mem_range.1 hs)) hr (m60 m hm)).1 (by positivity)
    have a2 : |(F m z : ℝ) / 2 ^ 57 - gr m| ≤ 1 / 2 ^ 30 := by
      have s := shr_real (F m z) 27
      simp only [hgr, hg]
      rw [show (F m z : ℝ) / 2 ^ 57 = (F m z : ℝ) / 2 ^ 27 / 2 ^ 30 by ring, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30)]
      exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [s.2], by linarith [s.1]⟩) (by positivity)
    have := (abs_add_le _ _).trans (add_le_add a1 a2)
    rwa [sub_add_sub_cancel] at this
  set Pt : ℝ → ℝ := fun φ => ((List.range M).map fun m => gr m * Real.cos ((m : ℝ) * φ)).sum with hPt
  have near2 : ∑ m ∈ range M, (∑ s ∈ range nS, (co s m z : ℝ) / 2 ^ 24 * BI m (wn (P.sh.getD s default).N * r)) * Real.cos (m * φ) ≤ Pt φ + (ef z : ℝ) / 2 ^ 30 := by
    have e4 : Pt φ = ∑ m ∈ range M, gr m * Real.cos ((m : ℝ) * φ) := sum_lr _ _
    rw [e4, ← sub_le_iff_le_add', ← sum_sub_distrib]
    refine le_trans ?_ (he2 z hz)
    calc _ ≤ ∑ m ∈ range M, ((∑ s ∈ range nS, |(co s m z : ℝ)|) / 2 ^ 24 * (3 / 10 ^ 6) + 1 / 2 ^ 30) := sum_le_sum fun m hm => by
          rw [← sub_mul]; refine (le_abs_self _).trans ?_
          rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (near1 m (mem_range.1 hm))
      _ = (∑ m ∈ range M, ∑ s ∈ range nS, |(co s m z : ℝ)|) / 2 ^ 24 * (3 / 10 ^ 6) + M / 2 ^ 30 := by
          rw [sum_add_distrib, sum_div, sum_mul, sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := by
          have : (M : ℝ) ≤ 61 := by exact_mod_cast Mle
          have : (M : ℝ) / 2 ^ 30 ≤ 61 / 2 ^ 30 := div_le_div_of_nonneg_right this (by positivity)
          linarith
  have hab : ph (a0 + a) < ph (a0 + a + 1) := by
    unfold ph; push_cast; have : 0 < Real.pi / 512 := by positivity
    rw [show Real.pi * ((a0 : ℝ) + a + 1) / 512 = Real.pi * (a0 + a) / 512 + Real.pi / 512 by ring]; linarith
  have gap : ph (a0 + a + 1) - ph (a0 + a) = Real.pi / 512 := by unfold ph; push_cast; ring
  have S0 : ((List.range M).map fun m => |gr m| * (m : ℝ) ^ 2).sum = (∑ m ∈ range M, (m : ℝ) ^ 2 * |(g z m : ℝ)|) / 2 ^ 30 := by
    rw [sum_lr, sum_div]; refine sum_congr rfl fun m _ => ?_
    simp only [hgr]; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30)]; ring
  have nP := (Near.sum (F := fun (m : ℕ) φ => gr m * Real.cos ((m : ℝ) * φ)) (K := fun m => |gr m| * (m : ℝ) ^ 2) hab (List.range M) fun m _ => (near_cos m hab).const_mul (gr m)).le
    (List.sum_nonneg fun x hx => by obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx; positivity) hφ
  rw [S0, gap] at nP
  set A2 := ∑ m ∈ range M, (m : ℝ) ^ 2 * |(g z m : ℝ)| with hA2
  set A1 := ∑ m ∈ range M, |(g z m : ℝ)| with hA1
  have A20 : 0 ≤ A2 := sum_nonneg fun m _ => by positivity
  have A10 : 0 ≤ A1 := sum_nonneg fun m _ => by positivity
  -- values at the angles
  have node : ∀ b, Pt (ph (a0 + b)) ≤ (((G z b) >>> 30 : ℤ) : ℝ) / 2 ^ 30 + 1 / 2 ^ 30 + A1 / 2 ^ 30 * (1001 / 1000 / 2 ^ 30) := fun b => by
    have e4 : Pt (ph (a0 + b)) = ∑ m ∈ range M, gr m * Real.cos ((m : ℝ) * ph (a0 + b)) := sum_lr _ _
    have e5 : (G z b : ℝ) / 2 ^ 60 = ∑ m ∈ range M, gr m * ((tt T a0 m b : ℝ) / 2 ^ 30) := by
      simp only [hG, hgr]; push_cast; rw [sum_div]; exact sum_congr rfl fun m _ => by ring
    have e6 : Pt (ph (a0 + b)) ≤ (G z b : ℝ) / 2 ^ 60 + A1 / 2 ^ 30 * (1001 / 1000 / 2 ^ 30) := by
      rw [e4, e5, ← sub_le_iff_le_add', ← sum_sub_distrib, hA1, sum_div, sum_mul]
      refine sum_le_sum fun m _ => ?_
      rw [← mul_sub]; refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm]
      simp only [hgr]; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30)]
      exact mul_le_mul_of_nonneg_left (tt_near hT a0 m b) (by positivity)
    have s := (shr_real (G z b) 30).1
    have : (G z b : ℝ) / (2 : ℝ) ^ 60 ≤ (((G z b) >>> 30 : ℤ) : ℝ) / 2 ^ 30 + 1 / 2 ^ 30 := by
      rw [show (G z b : ℝ) / 2 ^ 60 = (G z b : ℝ) / 2 ^ 30 / 2 ^ 30 by ring, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  set S2 := ∑ m ∈ range M, ((0 + m) * (0 + m) + 1) * (F m z >>> 27).natAbs with hS2
  have eS : (S2 : ℝ) = A2 + A1 := by
    rw [hS2, hA2, hA1, ← sum_add_distrib]; push_cast
    refine sum_congr rfl fun m _ => ?_
    have := natAbs_real (F m z >>> 27)
    simp only [hg]; push_cast at this; rw [this]; ring
  have fl := div_up (S2 * 5054) (2 ^ 30) (by positivity)
  obtain ⟨Qn, hQn⟩ : ∃ q : ℕ, q = S2 * 5054 / 2 ^ 30 := ⟨_, rfl⟩
  rw [← hQn] at fl
  push_cast at fl; rw [eS] at fl
  have pisq : Real.pi ^ 2 ≤ 987 / 100 := pi_sq_bd'.2.trans (by norm_num)
  -- everything that is added
  set K : ℝ := (c z : ℝ) / 2 ^ 24 + (ef z : ℝ) / 2 ^ 30 + A2 / 2 ^ 30 * (Real.pi / 512) ^ 2 / 8 + 1 / 2 ^ 30 + A1 / 2 ^ 30 * (1001 / 1000 / 2 ^ 30) with hK
  have fin : ∀ b, (((G z b) >>> 30 : ℤ) : ℝ) / 2 ^ 30 + K ≤ (((G z b) >>> 30 + (c z * 64 + ((ef z + (0 + S2) * 5054 / 2 ^ 30 + 2 : ℕ) : ℤ)) : ℤ) : ℝ) / 2 ^ 30 := fun b => by
    have q1 : A2 / 2 ^ 30 * (Real.pi / 512) ^ 2 / 8 ≤ A2 * 5054 / 2 ^ 30 / 2 ^ 30 := by
      rw [show A2 / 2 ^ 30 * (Real.pi / 512) ^ 2 / 8 = A2 / 2 ^ 30 * (Real.pi ^ 2 / 2097152) by ring, show A2 * 5054 / 2 ^ 30 / 2 ^ 30 = A2 / 2 ^ 30 * (5054 / 2 ^ 30) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := pi_sq_bd'.2; norm_num at this ⊢; linarith
    have q2 : A1 / 2 ^ 30 * (1001 / 1000 / 2 ^ 30) ≤ A1 * 5054 / 2 ^ 30 / 2 ^ 30 := by
      rw [show A1 * 5054 / 2 ^ 30 / 2 ^ 30 = A1 / 2 ^ 30 * (5054 / 2 ^ 30) by ring]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    have fl' := div_le_div_of_nonneg_right fl (by positivity : (0 : ℝ) ≤ 2 ^ 30)
    rw [zero_add, ← hQn]; push_cast
    set Q := (Qn : ℝ)
    have e7 : ∀ g c e Q : ℝ, (g + (c * 64 + (e + Q + 2))) / 2 ^ 30 = g / 2 ^ 30 + c / 2 ^ 24 + e / 2 ^ 30 + (Q + 1) / 2 ^ 30 + 1 / 2 ^ 30 := fun g c e Q => by ring
    have e8 : (A2 + A1) * 5054 / 1073741824 / 2 ^ 30 = A2 * 5054 / 2 ^ 30 / 2 ^ 30 + A1 * 5054 / 2 ^ 30 / 2 ^ 30 := by ring
    rw [e8] at fl'
    rw [e7, hK]; linarith
  have l1 := lin_mono hφ hab (node a) (node (a + 1))
  rw [show a0 + (a + 1) = a0 + a + 1 by ring] at l1
  refine le_trans ?_ (lin_mono hφ hab (fin a) (fin (a + 1)))
  rw [lin_add_const hab]
  have l2 := lin_add_const (x := φ) (u := (((G z a) >>> 30 : ℤ) : ℝ) / 2 ^ 30) (v := (((G z (a + 1)) >>> 30 : ℤ) : ℝ) / 2 ^ 30) (c := 1 / 2 ^ 30 + A1 / 2 ^ 30 * (1001 / 1000 / 2 ^ 30)) hab
  simp only [← add_assoc] at l2
  rw [l2] at l1
  have nP' : Pt φ ≤ lin (ph (a0 + a)) (ph (a0 + a + 1)) (Pt (ph (a0 + a))) (Pt (ph (a0 + a + 1))) φ + A2 / 2 ^ 30 * (Real.pi / 512) ^ 2 / 8 := nP
  rw [hK]; linarith
end SigmaFifteen.Bes
