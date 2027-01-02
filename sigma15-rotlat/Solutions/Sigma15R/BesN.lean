import Solutions.Sigma15R.BesM
import Solutions.Sigma15R.BesWR
/-! # From the waves of part C to the series of the scans -/
set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
namespace SigmaFifteen.Bes
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen.FarR Finset

/-! ### Waves grouped by shell and mode -/

theorem BJ_bd {N m : ℕ} (hN : 4 ≤ N) (hm : m ≤ 60) {r : ℝ} (hr : 111 / 2 ≤ r) : |BJ m (wn N * r)| ≤ 83 / 1000 := by
  have k0 := wn_lo hN
  have x1 : 201 ≤ wn N * r := by nlinarith
  rw [BJ_eq]
  refine (BI_amp62 (X := 201) (by norm_num) x1 (by omega)).trans ?_
  have : (1417 / 100 : ℝ) ≤ √(wn N * r) := Real.le_sqrt_of_sq_le (by linarith)
  calc _ ≤ 7997 / 10000 / (1417 / 100) * (201 / (201 - 63) : ℝ) := by gcongr
    _ ≤ _ := by norm_num
theorem BJ_zero {m : ℕ} (hm : 1 ≤ m) : BJ m 0 = 0 := by
  have m0 : (m : ℝ) ≠ 0 := by positivity
  unfold BJ; simp only [zero_mul, sub_zero]
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) m0, integral_cos]
  have : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    have := Real.sin_nat_mul_pi (2 * m); push_cast at this; rw [← this]; congr 1; ring
  simp [this]

/-- the wave function of a place -/
def wt (Ns : List ℕ) (M : ℕ) (r φ : ℝ) (k : ℕ) : ℝ := BJ (k % M) (wn (Ns.getD (k / M) 0) * r) * Real.cos ((k % M : ℕ) * φ)
def asum (W : ℕ → ℝ) (G : Array ℤ) : ℝ := ∑ k ∈ range G.size, (G[k]! : ℤ) * W k

theorem asum_modify (W : ℕ → ℝ) (G : Array ℤ) (i : ℕ) (c : ℤ) (hi : i < G.size) : asum W (G.modify i (· + c)) = asum W G + c * W i := by
  have e : ∀ k ∈ range G.size, (((G.modify i (· + c))[k]! : ℤ) : ℝ) * W k = (G[k]! : ℤ) * W k + if k = i then c * W i else 0 := fun k hk => by
    have hk := mem_range.1 hk
    rw [getElem!_pos _ k (by simpa using hk), getElem!_pos _ k hk, Array.getElem_modify]
    by_cases h : i = k
    · subst h; simp; ring
    · simp [h, Ne.symm h]
  unfold asum; rw [Array.size_modify, sum_congr rfl e, sum_add_distrib, sum_ite_eq' (range G.size) i]; simp [hi]

theorem grp_sum {Ns : List ℕ} {ps : Array ℕ} {M : ℕ} (r φ : ℝ) : ∀ (l : List WD) (G : Array ℤ), G.size = Ns.length * M → (∀ w ∈ l, wok Ns.toArray ps M w = true) →
    (grp ps M l G).size = G.size ∧ asum (wt Ns M r φ) (grp ps M l G) = asum (wt Ns M r φ) G + (l.map fun w => (w.C : ℝ) * (BJ w.m (wn w.N * r) * Real.cos (w.m * φ))).sum
  | [], G, _, _ => by simp [grp]
  | w :: l, G, hG, h => by
    have hw := h w List.mem_cons_self
    have hl := fun v hv => h v (List.mem_cons_of_mem _ hv)
    unfold wok at hw; dsimp only at hw
    rw [grp]
    by_cases h0 : w.N = 0
    · rw [if_pos h0] at hw ⊢
      obtain ⟨a, b⟩ := grp_sum r φ l G hG hl
      refine ⟨a, ?_⟩
      rw [b, List.map_cons, List.sum_cons, h0]
      have : wn 0 = 0 := by unfold wn; simp
      rcases Bool.or_eq_true _ _ ▸ hw with hw | hw
      · rw [this, zero_mul, BJ_zero (of_decide_eq_true hw)]; ring
      · rw [beq_iff_eq.1 hw]; simp
    · rw [if_neg h0] at hw ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.size_toArray] at hw
      obtain ⟨⟨h1, h2⟩, h3⟩ := hw
      set s := ps.getD w.N 0
      have hs : s * M + w.m < G.size := by
        rw [hG]; calc _ < s * M + M := by omega
          _ = (s + 1) * M := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ h1
      obtain ⟨a, b⟩ := grp_sum r φ l (G.modify (s * M + w.m) (· + w.C)) (by rw [Array.size_modify, hG]) hl
      refine ⟨by rw [a, Array.size_modify], ?_⟩
      have e : wt Ns M r φ (s * M + w.m) = BJ w.m (wn w.N * r) * Real.cos (w.m * φ) := by
        have M0 : 0 < M := by omega
        have d : (s * M + w.m) / M = s := by rw [mul_comm, Nat.mul_add_div M0, Nat.div_eq_of_lt h3, add_zero]
        have q : (s * M + w.m) % M = w.m := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h3]
        have n : Ns.getD s 0 = w.N := by rw [← h2]; simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
        unfold wt; rw [d, q, n]
      rw [b, asum_modify _ _ _ _ hs, e, List.map_cons, List.sum_cons]; ring

theorem sum_mul_range (f : ℕ → ℝ) (M : ℕ) : ∀ n, ∑ k ∈ range (n * M), f k = ∑ s ∈ range n, ∑ m ∈ range M, f (s * M + m)
  | 0 => by simp
  | n + 1 => by rw [Nat.add_mul, one_mul, sum_range_add, sum_mul_range f M n, sum_range_succ]
theorem serA_sum (NM : ℕ) (Ns : List ℕ) (A : Array ℤ) (r φ : ℝ) :
    ((serA NM Ns A).map fun t => t.2.2 * BJ t.2.1 (wn t.1 * r) * Real.cos (t.2.1 * φ)).sum = ∑ k ∈ range (Ns.length * (NM + 1)), (A[k]! : ℤ) / 2 ^ 24 * wt Ns (NM + 1) r φ k := by
  unfold serA; rw [sum_flat, sum_mul_range]
  refine sum_congr rfl fun s _ => ?_
  rw [List.map_map, sum_lr]
  refine sum_congr rfl fun m hm => ?_
  have hm := mem_range.1 hm
  have d : (s * (NM + 1) + m) / (NM + 1) = s := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm, add_zero]
  have q : (s * (NM + 1) + m) % (NM + 1) = m := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  simp only [Function.comp, wt, d, q]; ring
theorem dif_eq (G A : Array ℤ) : ∀ n, ((dif G A n : ℕ) : ℝ) = ∑ k ∈ range n, |((G[k]! : ℤ) : ℝ) - 64 * (A[k]! : ℤ)|
  | 0 => by simp [dif]
  | n + 1 => by rw [dif, Nat.cast_add, dif_eq G A n, sum_range_succ, natAbs_real]; push_cast; rfl

/-- **the bridge**: the waves of a node are below the grouped series of the scan -/
theorem wd_le {NM : ℕ} {Ns : List ℕ} {P0 : ℤ} {l : List WD} {p : ℤ} {A : Array ℤ} (h : wdOK NM Ns P0 l p A = true) {r : ℝ} (hr : 56 < r) (φ : ℝ) :
    ser2 (P0 / 2 ^ 30) (tser (wavesR l)) r φ ≤ ser2 (p / 2 ^ 24) (serA NM Ns A) r φ := by
  unfold wdOK at h; dsimp only at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  set M := NM + 1 with hM
  set n := Ns.length * M with hn
  have hsz : (Array.replicate n (0 : ℤ)).size = Ns.length * M := by simp [hn]
  obtain ⟨g1, g2⟩ := grp_sum (Ns := Ns) (ps := posT Ns) (M := M) r φ l (Array.replicate n 0) hsz (List.all_eq_true.1 h3)
  set G := grp (posT Ns) M l (Array.replicate n 0)
  rw [hsz, ← hn] at g1
  have z : asum (wt Ns M r φ) (Array.replicate n 0) = 0 := sum_eq_zero fun k hk => by
    have hk := mem_range.1 hk
    rw [getElem!_pos _ k hk]; simp
  rw [z, zero_add] at g2
  unfold asum at g2; rw [g1] at g2
  have eL : ((tser (wavesR l)).map fun t => t.2.2 * BJ t.2.1 (wn t.1 * r) * Real.cos (t.2.1 * φ)).sum = (∑ k ∈ range n, ((G[k]! : ℤ) : ℝ) * wt Ns M r φ k) / 2 ^ 30 := by
    rw [g2, div_eq_mul_inv, ← list_mul]; unfold tser wavesR; rw [List.map_map, List.map_map]
    refine congrArg _ (List.map_congr_left fun w _ => ?_)
    show (w.C : ℝ) / 2 ^ 30 * BJ w.m (wn (shN w.a w.b) * r) * Real.cos (w.m * φ) = _
    rw [show shN w.a w.b = w.N from rfl]; ring
  have W : ∀ k ∈ range n, |wt Ns M r φ k| ≤ 83 / 1000 := fun k hk => by
    have hk : k < Ns.length * M := mem_range.1 hk
    have M0 : 0 < M := by omega
    have a : k / M < Ns.length := (Nat.div_lt_iff_lt_mul M0).2 hk
    have b : k % M < M := Nat.mod_lt _ M0
    have N4 : 4 ≤ Ns.getD (k / M) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a]
      exact of_decide_eq_true (List.all_eq_true.1 h2 _ (List.getElem_mem a))
    unfold wt; rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (BJ_bd N4 (by omega) (by linarith))
  have D : ∑ k ∈ range n, ((G[k]! : ℤ) : ℝ) * wt Ns M r φ k - ∑ k ∈ range n, 64 * ((A[k]! : ℤ) : ℝ) * wt Ns M r φ k ≤ (dif G A n : ℕ) * (83 / 1000) := by
    rw [dif_eq, ← sum_sub_distrib, sum_mul]
    refine sum_le_sum fun k hk => ?_
    rw [← sub_mul]; refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (W k hk) (abs_nonneg _)
  have h4 : 83 * ((dif G A n : ℕ) : ℝ) ≤ 1000 * (64 * p - P0) := by rw [Int.ofNat_eq_natCast] at h4; exact_mod_cast h4
  unfold ser2; rw [eL, serA_sum]
  have e : ∑ k ∈ range (Ns.length * (NM + 1)), ((A[k]! : ℤ) : ℝ) / 2 ^ 24 * wt Ns (NM + 1) r φ k = (∑ k ∈ range n, 64 * ((A[k]! : ℤ) : ℝ) * wt Ns M r φ k) / 2 ^ 30 := by
    rw [sum_div]; exact sum_congr rfl fun k _ => by ring
  rw [e]
  have q : (P0 : ℝ) / 2 ^ 30 + (∑ k ∈ range n, ((G[k]! : ℤ) : ℝ) * wt Ns M r φ k) / 2 ^ 30 ≤ (64 * p + ∑ k ∈ range n, 64 * ((A[k]! : ℤ) : ℝ) * wt Ns M r φ k) / 2 ^ 30 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine q.trans (le_of_eq ?_); ring

/-! ### The mean, between two nodes -/
def scW (s : ℝ) (l : List Wave) : List Wave := l.map fun t => { t with c := s * t.c, d := s * t.d }
theorem TP_comb (s t p0 p1 : ℝ) (l0 l1 : List Wave) (x : PQ) (ψ : ℝ) : TP (s * p0 + t * p1) (scW s l0 ++ scW t l1) x ψ = s * TP p0 l0 x ψ + t * TP p1 l1 x ψ := by
  have k : ∀ (s : ℝ) (l : List Wave), ((scW s l).map fun t => t.c * Real.cos (phs t.a t.b t.m x ψ) + t.d * Real.sin (phs t.a t.b t.m x ψ)).sum = s * (l.map fun t => t.c * Real.cos (phs t.a t.b t.m x ψ) + t.d * Real.sin (phs t.a t.b t.m x ψ)).sum := fun s l => by
    induction l with
    | nil => simp [scW]
    | cons t l ih => simp only [scW, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
  unfold TP; rw [List.map_append, List.sum_append, k, k]; ring
theorem ser2_comb (s t p0 p1 : ℝ) (l0 l1 : List Wave) (r φ : ℝ) : ser2 (s * p0 + t * p1) (tser (scW s l0 ++ scW t l1)) r φ = s * ser2 p0 (tser l0) r φ + t * ser2 p1 (tser l1) r φ := by
  have k : ∀ (s : ℝ) (l : List Wave), ((tser (scW s l)).map fun t => t.2.2 * BJ t.2.1 (wn t.1 * r) * Real.cos (t.2.1 * φ)).sum = s * ((tser l).map fun t => t.2.2 * BJ t.2.1 (wn t.1 * r) * Real.cos (t.2.1 * φ)).sum := fun s l => by
    induction l with
    | nil => simp [scW, tser]
    | cons t l ih => simp only [scW, tser, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
  have a : tser (scW s l0 ++ scW t l1) = tser (scW s l0) ++ tser (scW t l1) := by unfold tser; rw [List.map_append]
  unfold ser2; rw [a, List.map_append, List.sum_append, k, k]; ring

variable {z0 z1 : ℕ} {p0 p1 : ℝ} {l0 l1 : List Wave}
theorem cell_real (h0 : 0 < z0) (h1 : z0 < z1) {z : ℝ} (hz : z ∈ Set.Icc ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28)) :
    0 < z ∧ ∃ s t : ℝ, ∀ u v, lin ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28) u v z = s * u + t * v := by
  obtain ⟨s, t, -, -, -, h⟩ := lin_conv hz (div_lt_div_of_pos_right (Nat.cast_lt.2 h1) (by positivity))
  exact ⟨lt_of_lt_of_le (div_pos (Nat.cast_pos.2 h0) (by positivity)) hz.1, s, t, h⟩
theorem opp_pos {r z : ℝ} (φ : ℝ) (hr : 4 < r) (z0 : 0 < z) (z4 : z ≤ 4) : 0 < opp r z φ := by
  unfold opp; refine Real.sqrt_pos.2 ?_
  have := mul_le_mul_of_nonneg_left (Real.cos_le_one φ) (by positivity : 0 ≤ 2 * r * z)
  nlinarith [sq_pos_of_pos (by linarith : 0 < r - z)]

/-- **all three corners**: from part C's inequality on torus x angle for the `z` of a cell -/
theorem two_hyp (h0 : 0 < z0) (h1 : z0 < z1) (h4 : z1 ≤ 2 ^ 30)
    (H : ∀ z ∈ Set.Icc ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), ¬ isLat x → ¬ isLat (circ z ψ) → ¬ isLat (x - circ z ψ) →
      FarR.Hs x (circ z ψ) ≤ lin ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28) (TP p0 l0 x ψ) (TP p1 l1 x ψ) z) : TwoHyp z0 z1 p0 p1 (tser l0) (tser l1) := by
  intro z hz r φ hr _ _
  obtain ⟨zp, s, t, hl⟩ := cell_real h0 h1 hz
  have z4 : z ≤ 4 := hz.2.trans (by
    rw [div_le_iff₀ (by positivity)]; have : (z1 : ℝ) ≤ 2 ^ 30 := by exact_mod_cast h4
    linarith)
  have := two_of_le (p0 := s * p0 + t * p1) (l := scW s l0 ++ scW t l1) zp (fun x ψ a b c => by rw [TP_comb, ← hl]; exact H z hz x ψ a b c) (by linarith : 0 < r) (opp_pos φ (by linarith) zp z4)
  rw [ser2_comb, ← hl] at this; exact this
/-- **one corner** -/
theorem one_hyp (h0 : 0 < z0) (h1 : z0 < z1)
    (H : ∀ z ∈ Set.Icc ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), ¬ isLat x → ¬ isLat (circ z ψ) →
      Fp x (circ z ψ) ≤ lin ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28) (TP p0 l0 x ψ) (TP p1 l1 x ψ) z) : OneHyp z0 z1 p0 p1 (tser l0) (tser l1) := by
  intro z hz r φ hr _ _
  obtain ⟨zp, s, t, hl⟩ := cell_real h0 h1 hz
  have := one_of_le (p0 := s * p0 + t * p1) (l := scW s l0 ++ scW t l1) (φ := φ) zp (fun x ψ a b => by rw [TP_comb, ← hl]; exact H z hz x ψ a b) (by linarith : 0 < r)
  rw [ser2_comb, ← hl] at this; exact this

section
variable {q0 q1 q0' q1' : ℝ} {m0 m1 m0' m1' : List (ℕ × ℕ × ℝ)}
theorem TwoHyp.mono (h1 : z0 < z1) (h : TwoHyp z0 z1 q0 q1 m0 m1) (a : ∀ r φ, 56 < r → ser2 q0 m0 r φ ≤ ser2 q0' m0' r φ) (b : ∀ r φ, 56 < r → ser2 q1 m1 r φ ≤ ser2 q1' m1' r φ) : TwoHyp z0 z1 q0' q1' m0' m1' :=
  fun z hz r φ hr f0 f1 => (h z hz r φ hr f0 f1).trans (lin_mono hz (div_lt_div_of_pos_right (Nat.cast_lt.2 h1) (by positivity)) (a r φ hr) (b r φ hr))
theorem OneHyp.mono (h1 : z0 < z1) (h : OneHyp z0 z1 q0 q1 m0 m1) (a : ∀ r φ, 56 < r → ser2 q0 m0 r φ ≤ ser2 q0' m0' r φ) (b : ∀ r φ, 56 < r → ser2 q1 m1 r φ ≤ ser2 q1' m1' r φ) : OneHyp z0 z1 q0' q1' m0' m1' :=
  fun z hz r φ hr f0 f1 => (h z hz r φ hr f0 f1).trans (lin_mono hz (div_lt_div_of_pos_right (Nat.cast_lt.2 h1) (by positivity)) (a r φ hr) (b r φ hr))
end

/-- **a cell of J**, from the waves of part C at its two nodes to the series of the scan -/
theorem two_cell {NM : ℕ} {Ns : List ℕ} {P0 P1 a0 a1 : ℤ} {w0 w1 : List WD} {A0 A1 : Array ℤ} (h0 : 0 < z0) (h1 : z0 < z1) (h4 : z1 ≤ 2 ^ 30)
    (k0 : wdOK NM Ns P0 w0 a0 A0 = true) (k1 : wdOK NM Ns P1 w1 a1 A1 = true)
    (H : ∀ z ∈ Set.Icc ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), ¬ isLat x → ¬ isLat (circ z ψ) → ¬ isLat (x - circ z ψ) →
      FarR.Hs x (circ z ψ) ≤ lin ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28) (TP (P0 / 2 ^ 30) (wavesR w0) x ψ) (TP (P1 / 2 ^ 30) (wavesR w1) x ψ) z) :
    TwoHyp z0 z1 (a0 / 2 ^ 24) (a1 / 2 ^ 24) (serA NM Ns A0) (serA NM Ns A1) :=
  (two_hyp h0 h1 h4 H).mono h1 (fun _ φ hr => wd_le k0 hr φ) (fun _ φ hr => wd_le k1 hr φ)
/-- **a cell of E** -/
theorem one_cell {NM : ℕ} {Ns : List ℕ} {P0 P1 a0 a1 : ℤ} {w0 w1 : List WD} {A0 A1 : Array ℤ} (h0 : 0 < z0) (h1 : z0 < z1)
    (k0 : wdOK NM Ns P0 w0 a0 A0 = true) (k1 : wdOK NM Ns P1 w1 a1 A1 = true)
    (H : ∀ z ∈ Set.Icc ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28), ∀ (x : PQ) (ψ : ℝ), ¬ isLat x → ¬ isLat (circ z ψ) →
      Fp x (circ z ψ) ≤ lin ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28) (TP (P0 / 2 ^ 30) (wavesR w0) x ψ) (TP (P1 / 2 ^ 30) (wavesR w1) x ψ) z) :
    OneHyp z0 z1 (a0 / 2 ^ 24) (a1 / 2 ^ 24) (serA NM Ns A0) (serA NM Ns A1) :=
  (one_hyp h0 h1 H).mono h1 (fun _ φ hr => wd_le k0 hr φ) (fun _ φ hr => wd_le k1 hr φ)
end SigmaFifteen.Bes
