import Solutions.Sigma15R.PpSe
/-! # Polynomial side: the programs `prep`, `slice`, `row`, `base` compute the coefficients -/
set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
namespace SigmaFifteen.FarR.Pair.Pp
open Finset
open SigmaFifteen.Bes (WD)

def fil (gs : List Gr) (a : ℕ) : List Gr := gs.filter fun g => g.a.natAbs = a

theorem prep_spec {hs : ℕ} {P0 : ℤ} {l : List WD} {nd : ND} (h : prep hs P0 l = some nd) :
    7 ≤ hs ∧ hs ≤ 12 ∧ P0.natAbs ≤ 549755813888 ∧ (∀ g ∈ group l, g.ok = true) ∧ (group l).flatMap Gr.fl = l ∧ nd.hs = hs ∧ nd.P0 = P0 ∧ nd.err = errN hs (group l).length l ∧ nd.ag.size = 49 ∧
    ∀ a < 49, nd.ag[a]! = mkAG (fil (group l) a) ∧ ∀ p < (fil (group l) a).length, lim (mkAG (fil (group l) a)).gr (mkAG (fil (group l) a)).gi (61 * p) 61 = true := by
  unfold prep at h; dsimp only at h
  split_ifs at h with k
  obtain rfl := Option.some.inj h
  simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at k
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := k
  refine ⟨k1, k2, k3, k4, k5, rfl, rfl, rfl, by simp, fun a ha => ?_⟩
  have e : ((Array.range 49).map fun a => mkAG ((group l).filter fun g => g.a.natAbs = a))[a]! = mkAG (fil (group l) a) := by
    rw [getElem!_pos _ a (by simpa using ha), Array.getElem_map, Array.getElem_range]; rfl
  refine ⟨e, fun p hp => ?_⟩
  rw [Array.all_eq_true] at k6
  have := k6 a (by simpa using ha)
  rw [Array.getElem_map, Array.getElem_range, List.all_eq_true] at this
  exact this p (List.mem_range.2 hp)

theorem slice_spec {nd : ND} {J : ℕ} {sl : SL} (h : slice nd J = some sl) : sl.nd = nd ∧ sl.J = J ∧ ∀ a < nd.ag.size, let g := nd.ag[a]!;
    sl.v[a]! = ⟨g.n, Array.ofFn (n := 8 * g.n) fun t => rs 28 (dot2 g.gr g.gi (tab3 nd.hs J 0 false) (tab3 nd.hs J 3 true) (61 * (t.1 % g.n)) (61 * (t.1 / g.n)) 61 0),
      Array.ofFn (n := 8 * g.n) fun t => let x := rs 28 (dot2 g.gr g.gi (tab3 nd.hs J 3 false) (tab3 nd.hs J 0 false) (61 * (t.1 % g.n)) (61 * (t.1 / g.n)) 61 0); if g.fl[t.1 % g.n]! then 0 - x else x⟩ ∧
    ∀ k < 8, lim (sl.v[a]!).re (sl.v[a]!).im (k * g.n) g.n = true := by
  unfold slice at h; dsimp only at h
  split_ifs at h with k
  obtain rfl := Option.some.inj h
  refine ⟨rfl, rfl, fun a ha => ?_⟩
  dsimp only
  rw [Array.all_eq_true] at k
  have := k a (by simpa using ha)
  rw [Array.getElem_map, List.all_eq_true] at this
  have e : nd.ag[a]! = nd.ag[a] := getElem!_pos _ a ha
  constructor
  · rw [getElem!_pos _ a (by simpa using ha), Array.getElem_map, e]
  · intro q hq
    rw [getElem!_pos _ a (by simpa using ha), Array.getElem_map, e]; exact this q (List.mem_range.2 hq)

theorem row_spec {sl : SL} {i2 : ℤ} {rw' : RW} (h : row sl i2 = some rw') : rw'.nd = sl.nd ∧ rw'.J = sl.J ∧ rw'.i2 = i2 ∧ (∀ t < 64, lim rw'.re rw'.im (49 * t) 49 = true) ∧
    ∀ t < 64, ∀ a < 49, t / 8 + t % 8 ≤ 7 → let g := sl.v[a]!; let bi := (sl.nd.ag[a]!).bi; let r := (i2 % 512).toNat;
      rw'.re[49 * t + a]! = rs 30 (dot2 g.re g.im (gath T2C r g.n bi) (gath T2N r g.n bi) (t / 8 * g.n) (t % 8 * g.n) g.n 0) ∧
      rw'.im[49 * t + a]! = rs 30 (dot2 g.re g.im (gath T2S r g.n bi) (gath T2C r g.n bi) (t / 8 * g.n) (t % 8 * g.n) g.n 0) := by
  unfold row at h; dsimp only at h
  split_ifs at h with k
  obtain rfl := Option.some.inj h
  rw [List.all_eq_true] at k
  refine ⟨rfl, rfl, rfl, fun t ht => k t (List.mem_range.2 ht), fun t ht a ha h7 => ?_⟩
  dsimp only
  have h1 : 49 * t + a < 3136 := by omega
  have h2 : (49 * t + a) % 49 = a := by omega
  have h3 : (49 * t + a) / 49 = t := by omega
  constructor
  all_goals
    rw [getElem!_pos _ _ (by simpa using h1), Array.getElem_ofFn]; dsimp only
    simp only [h2, h3]
    rw [getElem!_pos _ a (by simpa using ha), Array.getElem_ofFn]; dsimp only
    rw [getElem!_pos _ t (by simpa using ht), Array.getElem_ofFn]; dsimp only
    rw [if_pos h7]

/-! ### Stage 2 -/
def tb (i2 : ℤ) (g : Gr) (j : ℕ) : ℂ := tau (Real.pi * sb g / 512) (Real.pi * sb g * ((2 * i2 + 1) / 512)) j
/-- the sum over `b` -/
def Rg (hs J : ℕ) (i2 : ℤ) (L : List Gr) (k j : ℕ) : ℂ := ∑ p ∈ range L.length, cj L[p]! (Vg hs J L[p]! k) * tb i2 L[p]! j
def E2 (L : List Gr) (k j : ℕ) : ℝ := (tj j + ep) * ∑ p ∈ range L.length, E1 L[p]! k + ep * ∑ p ∈ range L.length, Ag L[p]! * tk k + 3 / 4 / 2 ^ 26

theorem sb_le {g : Gr} (h : g.ok = true) : (sb g).natAbs ≤ 83 := by have := (ok_spec h).2.2.1; unfold sb; split_ifs <;> omega
theorem tb_le {g : Gr} (h : g.ok = true) (i2 : ℤ) (j : ℕ) : ‖tb i2 g j‖ ≤ tj j := by
  refine tau_le ?_ j
  have := pi_b (sb_le h)
  rwa [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 512), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
theorem mem_get {L : List Gr} {p : ℕ} (hp : p < L.length) : L[p]! ∈ L := by rw [getElem!_pos L p hp]; exact List.getElem_mem hp

theorem gath_get (T : Array Int64) {r n : ℕ} {bi : Array ℕ} {j p : ℕ} (hj : j < 8) (hp : p < n) : (gath T r n bi)[j * n + p]! = T[(r * 8 + j) * 167 + bi[p]!]! := by
  have hidx : j * n + p < 8 * n := by nlinarith
  unfold gath; rw [getElem!_pos _ _ (by simpa using hidx), Array.getElem_ofFn]; dsimp only
  rw [show (j * n + p) % n = p by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hp, show (j * n + p) / n = j by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp, add_zero]]

theorem r_near {L : List Gr} (hL : ∀ g ∈ L, g.ok = true) {hs J : ℕ} (h7 : 7 ≤ hs) (i2 : ℤ) {re im : Array Int64} {k j : ℕ} (hj : j < 8)
    (hv : ∀ p < L.length, ‖cx 30 re im (k * L.length + p) - cj L[p]! (Vg hs J L[p]! k)‖ ≤ E1 L[p]! k) (hlim : lim re im (k * L.length) L.length = true) :
    ‖(⟨((rs 30 (dot2 re im (gath T2C (i2 % 512).toNat L.length (mkAG L).bi) (gath T2N (i2 % 512).toNat L.length (mkAG L).bi) (k * L.length) (j * L.length) L.length 0)).toInt : ℝ) / 2 ^ 26,
      ((rs 30 (dot2 re im (gath T2S (i2 % 512).toNat L.length (mkAG L).bi) (gath T2C (i2 % 512).toNat L.length (mkAG L).bi) (k * L.length) (j * L.length) L.length 0)).toInt : ℝ) / 2 ^ 26⟩ : ℂ) - Rg hs J i2 L k j‖ ≤ E2 L k j := by
  have tt : ∀ p < L.length, TabOK (gath T2C (i2 % 512).toNat L.length (mkAG L).bi) (gath T2S (i2 % 512).toNat L.length (mkAG L).bi) (gath T2N (i2 % 512).toNat L.length (mkAG L).bi) (j * L.length + p) (tb i2 L[p]! j) := fun p hp => by
    have o := hL _ (mem_get hp)
    have sl := sb_le o
    have hb : (sb L[p]! + 83).toNat < 167 := by omega
    have eb : (((sb L[p]! + 83).toNat : ℕ) : ℝ) - 83 = sb L[p]! := by
      have : (((sb L[p]! + 83).toNat : ℕ) : ℤ) = sb L[p]! + 83 := Int.toNat_of_nonneg (by omega)
      have : (((sb L[p]! + 83).toNat : ℕ) : ℝ) = sb L[p]! + 83 := by exact_mod_cast this
      rw [this]; ring
    have T := tab2_ok i2 hj hb
    rw [eb] at T
    have b := (mkAG_get hL hp).2.1
    constructor
    · rw [gath_get _ hj hp, b]; exact T.c
    · rw [gath_get _ hj hp, b]; exact T.s
    · rw [gath_get _ hj hp, gath_get _ hj hp, b]; exact T.n
    · unfold cx; rw [gath_get _ hj hp, gath_get _ hj hp, b]; exact T.e
  obtain ⟨s1, s2⟩ := stage (sv := 30) (s := 30) (so := 26) (by norm_num) (by norm_num) (by norm_num) hlim (fun m hm => (tt m hm).c) (fun m hm => (tt m hm).s) (fun m hm => (tt m hm).n)
  have a1 := (nrm (z := (⟨((rs 30 (dot2 re im (gath T2C (i2 % 512).toNat L.length (mkAG L).bi) (gath T2N (i2 % 512).toNat L.length (mkAG L).bi) (k * L.length) (j * L.length) L.length 0)).toInt : ℝ) / 2 ^ 26,
      ((rs 30 (dot2 re im (gath T2S (i2 % 512).toNat L.length (mkAG L).bi) (gath T2C (i2 % 512).toNat L.length (mkAG L).bi) (k * L.length) (j * L.length) L.length 0)).toInt : ℝ) / 2 ^ 26⟩ : ℂ) - _) s1 s2).trans (by norm_num : 3 / 2 * (1 / 2 / 2 ^ 26 : ℝ) ≤ 3 / 4 / 2 ^ 26)
  have a2 := sum_est (n := L.length) (V := fun p => cj L[p]! (Vg hs J L[p]! k)) (T := fun p => tb i2 L[p]! j) (e := fun p => E1 L[p]! k) (v := fun p => Ag L[p]! * tk k) (q := tj j + ep) (ε := ep) hv
    (fun p hp => near_le (tt p hp).e (tb_le (hL _ (mem_get hp)) i2 j)) (fun p hp => by rw [cj_norm]; exact Vg_le h7 _ k) (fun p hp => (tt p hp).e)
  have := (norm_add_le _ _).trans (add_le_add a1 a2); rw [sub_add_sub_cancel] at this
  refine this.trans (le_of_eq ?_); unfold E2; ring

theorem tk_nn (k : ℕ) : 0 ≤ tk k := by unfold tk; positivity
theorem tj_nn (k : ℕ) : 0 ≤ tj k := by unfold tj; positivity
theorem ti_nn (k : ℕ) : 0 ≤ ti k := by unfold ti; positivity
theorem Rg_le {L : List Gr} (hL : ∀ g ∈ L, g.ok = true) {hs J : ℕ} (h7 : 7 ≤ hs) (i2 : ℤ) (k j : ℕ) : ‖Rg hs J i2 L k j‖ ≤ (∑ p ∈ range L.length, Ag L[p]!) * tk k * tj j := by
  unfold Rg; rw [sum_mul, sum_mul]
  refine norm_sum_le_of_le _ fun p hp => ?_
  have hp := mem_range.1 hp
  rw [norm_mul, cj_norm]
  exact mul_le_mul (Vg_le h7 _ k) (tb_le (hL _ (mem_get hp)) i2 j) (norm_nonneg _) (mul_nonneg (Ag_nn _) (tk_nn k))

/-! ### Stage 3 -/
def ta (i1 : ℤ) (a i : ℕ) : ℂ := tau (Real.pi * a / 256) (Real.pi * a * ((2 * i1 + 1) / 256)) i
/-- the exact coefficient of `u^i v^j w^k` -/
def Cf (hs J : ℕ) (i2 i1 : ℤ) (gs : List Gr) (k j i : ℕ) : ℝ := (∑ a ∈ range 49, Rg hs J i2 (fil gs a) k j * ta i1 a i).re
def E3 (gs : List Gr) (k j i : ℕ) : ℝ := (ti i + ep) * ∑ a ∈ range 49, E2 (fil gs a) k j + ep * ∑ a ∈ range 49, (∑ p ∈ range (fil gs a).length, Ag (fil gs a)[p]!) * tk k * tj j + 1 / 2 / 2 ^ 28

theorem fil_ok {gs : List Gr} (h : ∀ g ∈ gs, g.ok = true) (a : ℕ) : ∀ g ∈ fil gs a, g.ok = true := fun g hg => h g (List.mem_filter.1 hg).1

/-- **the coefficients** -/
theorem base_near {hs J : ℕ} {P0 i2 i1 : ℤ} {l : List WD} {nd : ND} {sl : SL} {rw' : RW} {bp : BP} (h1 : prep hs P0 l = some nd) (h2 : slice nd J = some sl) (h3 : row sl i2 = some rw') (h4 : base rw' i1 = some bp)
    {k j i : ℕ} (hd : i + j + k ≤ 7) : |(bp.c[64 * k + 8 * j + i]!.toInt : ℝ) / 2 ^ 28 - Cf hs J i2 i1 (group l) k j i| ≤ E3 (group l) k j i := by
  obtain ⟨h7, h12, -, ok, -, ehs, -, -, sz, ag⟩ := prep_spec h1
  obtain ⟨e1, e2, sv⟩ := slice_spec h2
  obtain ⟨-, -, -, l3, rv⟩ := row_spec h3
  subst ehs
  have hR : ∀ a < 49, ‖cx 26 rw'.re rw'.im (49 * (8 * k + j) + a) - Rg nd.hs J i2 (fil (group l) a) k j‖ ≤ E2 (fil (group l) a) k j := fun a ha => by
    obtain ⟨v1, v2⟩ := sv a (by omega)
    obtain ⟨g1, g2⟩ := ag a ha
    obtain ⟨r1, r2⟩ := rv (8 * k + j) (by omega) a ha (by omega)
    rw [show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega, e1, g1] at r1 r2
    rw [g1] at v1 v2
    have n1 : (sl.v[a]!).n = (fil (group l) a).length := by rw [v1]; rfl
    have n2 : (mkAG (fil (group l) a)).n = (fil (group l) a).length := rfl
    rw [n1] at r1 r2; rw [n2] at v2
    have hv := fun p (hp : p < (fil (group l) a).length) => v_near (fil_ok ok a) (J := J) h7 h12 g2 (re := (sl.v[a]!).re) (im := (sl.v[a]!).im) (by rw [v1]; rfl) (by rw [v1]; rfl) (k := k) (by omega) hp
    unfold cx; rw [r1, r2]
    exact r_near (fil_ok ok a) h7 i2 (by omega) hv (v2 k (by omega))
  unfold base at h4; dsimp only at h4
  split_ifs at h4
  obtain rfl := Option.some.inj h4
  dsimp only
  have tt : ∀ a < 49, TabOK (tab1 0 false) (tab1 3 false) (tab1 3 true) (((i1 % 256).toNat * 8 + i) * 49 + a) (ta i1 a i) := fun a ha => tab1_ok i1 (by omega) ha
  obtain ⟨s1, -⟩ := stage (sv := 26) (s := 24) (so := 28) (oa := 49 * (8 * k + j)) (oc := ((i1 % 256).toNat * 8 + i) * 49) (n := 49) (by norm_num) (by norm_num) (by norm_num) (l3 (8 * k + j) (by omega))
    (fun a ha => (tt a ha).c) (fun a ha => (tt a ha).s) (fun a ha => (tt a ha).n)
  have a2 := sum_est (n := 49) (V := fun a => Rg nd.hs J i2 (fil (group l) a) k j) (T := fun a => ta i1 a i) (e := fun a => E2 (fil (group l) a) k j) (v := fun a => (∑ p ∈ range (fil (group l) a).length, Ag (fil (group l) a)[p]!) * tk k * tj j) (q := ti i + ep) (ε := ep) hR
    (fun a ha => near_le (tt a ha).e (tau_le (by rw [abs_of_nonneg (by positivity)]; exact pi_a (by omega)) i)) (fun a ha => Rg_le (fil_ok ok a) h7 i2 k j) (fun a ha => (tt a ha).e)
  have a2 := (Complex.abs_re_le_norm _).trans a2
  rw [Complex.sub_re] at a2
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_ofFn]; dsimp only
  rw [show (64 * k + 8 * j + i) % 8 = i by omega, show (64 * k + 8 * j + i) / 8 = 8 * k + j by omega, show (8 * k + j) % 8 = j by omega, show (8 * k + j) / 8 = k by omega, if_pos (by omega)]
  have := (abs_add_le _ _).trans (add_le_add s1 a2); rw [sub_add_sub_cancel] at this
  refine this.trans (le_of_eq ?_); unfold E3; ring
end SigmaFifteen.FarR.Pair.Pp
