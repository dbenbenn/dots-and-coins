import Solutions.Sigma15.SxE1
import Solutions.Sigma15.SxPMrg
/-!
# From the accumulators to the strings, weights with a factor `M`
The proofs of `SxE1` with `16 T M` instead of `16 T`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num hiding Fmt posE endP endOK
open MeasureTheory SigmaFourteen Tile
open SigmaFifteen.NF (Fmt)
open SigmaFifteen.Pr (tab gi Fs pl pl_lt pl_sub pl_cast zi zi_tab tab_lt lp Fine FineOK lp_abs0)

section
variable {F : Fmt} (hF : F.OK) {X : Array ℕ} {A : NF.Acc} (hE : Eqv F.n X A)
include hF hE
/-- the digits in units -/
theorem digsM_ok (M : ℕ) {sg : Bool} {e : ℕ} {U V : ℤ → ℤ} (hU : ∀ i, U i = ent F.n X i e - ent F.n X i (2 + e)) (hV : ∀ i, V i = ent F.n X i (4 + e) - ent F.n X i (6 + e)) (i : ℤ)
    (h : 0 < (digsM F.n F.T M sg X (suf F.n X 10) (suf F.n X 11) e)[pl F.n i]!) :
    ((digsM F.n F.T M sg X (suf F.n X 10) (suf F.n X 11) e)[pl F.n i]! : ℤ) = sgz sg * NF.digZ F A U V i + 131072 * F.T * M := by
  have hn : 0 < F.n := by have := hF.n64; omega
  have hr := hE.r i
  unfold digsM at h ⊢
  rw [tabN _ (pl_lt hn i)] at h ⊢
  dsimp only at h ⊢
  rw [suf_ok X 10 (pl_lt hn i), suf_ok X 11 (pl_lt hn i), pl_sub hn i] at h ⊢
  unfold NF.digZ
  rw [hU, hV, hV, show ∀ x : ℤ, x + F.T * A.R i + F.T * A.C = x + F.T * (A.R i + A.C) from fun x => by ring, hr, Finset.sum_sub_distrib]
  unfold ent
  change _ = sgz sg * (((X[12 * pl F.n i + e]! : ℕ) : ℤ) - (X[12 * pl F.n i + (2 + e)]! : ℕ) + (((X[12 * pl F.n (i - 1) + (4 + e)]! : ℕ) : ℤ) - (X[12 * pl F.n (i - 1) + (6 + e)]! : ℕ)) -
    (((X[12 * pl F.n i + (4 + e)]! : ℕ) : ℤ) - (X[12 * pl F.n i + (6 + e)]! : ℕ)) + F.T * (∑ t ∈ Finset.Ioo (pl F.n i) F.n, ((X[12 * t + 10]! : ℕ) : ℤ) - ∑ t ∈ Finset.Ioo (pl F.n i) F.n, ((X[12 * t + 11]! : ℕ) : ℤ) + (((X[12 * F.n]! : ℕ) : ℤ) - (X[12 * F.n + 1]! : ℕ)))) + 131072 * F.T * M
  simp only [Nat.add_assoc] at h ⊢
  cases sg <;> simp only [sgz, if_true, if_false, Bool.false_eq_true] at h ⊢ <;> rw [Nat.cast_sub (by omega)] <;> push_cast <;> ring

/-- **The finishing step**: `a` are the digits of the accumulators (weights of sum `2 ^ 16`), `d` the digits of the bin, off by the errors of the weights -/
theorem finM_ok {M : ℕ} (hM : 0 < M) {N : ℕ} {a : ℝ → ℤ → ℝ} (hG : NF.Good F N A a) {sg : Bool} {ew et : ℕ} {G : Fs} (h : finM F.n F.T M sg ew et X = (G, true)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {d : ℤ → ℝ}
    (h1 : ∀ i, |d i - sgn sg * a p i / (2 ^ 16 * (M : ℝ))| ≤ (ew : ℝ) / 2 ^ 30) (h2 : ∀ i, |d i - sgn sg * a p i / (2 ^ 16 * (M : ℝ))| ≤ (et : ℝ) / 2 ^ 30 * (sgn sg * a p i / (2 ^ 16 * (M : ℝ))))
    (h3 : ∀ i, |d i - sgn sg * a p i / (2 ^ 16 * (M : ℝ))| ≤ (et : ℝ) / 2 ^ 30 * (1 - sgn sg * a p i / (2 ^ 16 * (M : ℝ)))) : ∃ E ρ, Fine F.n 4096 G p d E ρ := by
  have hn : 0 < F.n := by have := hF.n64; omega
  have T0 : 0 < F.T := by
    have := hF.dvd; by_contra h; rw [Nat.eq_zero_of_not_pos h] at this; revert this; norm_num [NF.TU, NF.STEP, Num.NA, mul']
  have T0' : (0 : ℝ) < F.T := by exact_mod_cast T0
  obtain ⟨E, ρ, pE, hE'⟩ := hG.2 p hp
  unfold finM at h
  dsimp only at h
  obtain ⟨h, hy⟩ := Prod.mk.inj h
  rw [List.all_eq_true] at hy
  set y0 := digsM F.n F.T M sg X (suf F.n X 10) (suf F.n X 11) 0 with ey0
  set y1 := digsM F.n F.T M sg X (suf F.n X 10) (suf F.n X 11) 1 with ey1
  have hy0 : ∀ i : ℤ, 0 < y0[pl F.n i]! ∧ 0 < y1[pl F.n i]! := fun i => by simpa using hy _ (List.mem_range.2 (pl_lt hn i))
  set S := 16 * F.T * M with hS
  have M0' : (0 : ℝ) < M := by exact_mod_cast hM
  have S0 : 0 < S := by positivity
  have S0' : (0 : ℝ) < S := by exact_mod_cast S0
  have eS : (S : ℝ) = 16 * F.T * M := by rw [hS]; push_cast; ring
  have z0 := fun i => digsM_ok hF hE M (sg := sg) (e := 0) (U := A.U0) (V := A.V0) hE.u0 hE.v0 i (hy0 i).1
  have z1 := fun i => digsM_ok hF hE M (sg := sg) (e := 1) (U := A.U1) (V := A.V1) hE.u1 hE.v1 i (hy0 i).2
  rw [← ey0] at z0; rw [← ey1] at z1
  set q0 := tab F.n fun i => (y0[i]! + 8 * F.T * M) / S with eq0
  set q1 := tab F.n fun i => (y1[i]! + 8 * F.T * M) / S with eq1
  set dl := tab F.n fun i => cdN X[12 * i + 8]! S with edl
  -- names for the tile
  let k := fun i : ℤ => pl F.n i
  let δ0 := fun i : ℤ => (y0[k i]! : ℝ) - S * q0[k i]!
  let δ1 := fun i : ℤ => (y1[k i]! : ℝ) - S * q1[k i]!
  have s2 : sgn sg * sgn sg = 1 := by cases sg <;> simp [sgn]
  have s1 : |sgn sg| = 1 := by cases sg <;> simp [sgn]
  have x0 : ∀ i, sgn sg * (NF.digZ F A A.U0 A.V0 i : ℝ) / S = ((q0[k i]! : ℝ) - 8192) + δ0 i / S := fun i => by
    have h : ((y0[k i]! : ℕ) : ℝ) = sgn sg * NF.digZ F A A.U0 A.V0 i + 131072 * F.T * M := by rw [← sgz_cast]; exact_mod_cast z0 i
    simp only [δ0]; rw [h, eS]; field_simp; ring
  have x1 : ∀ i, sgn sg * (NF.digZ F A A.U1 A.V1 i : ℝ) / S = ((q1[k i]! : ℝ) - 8192) + δ1 i / S := fun i => by
    have h : ((y1[k i]! : ℕ) : ℝ) = sgn sg * NF.digZ F A A.U1 A.V1 i + 131072 * F.T * M := by rw [← sgz_cast]; exact_mod_cast z1 i
    simp only [δ1]; rw [h, eS]; field_simp; ring
  -- the mixture
  let r := fun i : ℤ => X[12 * k i + 9]! + max (dst y0[k i]! (S * q0[k i]!)) (dst y1[k i]! (S * q1[k i]!))
  let E' := fun i => sgn sg * E i / (16 * (M : ℝ))
  let ρ' := fun i => lp p (δ0 i) (δ1 i) / S + sgn sg * ρ i / (16 * (M : ℝ))
  have mix : ∀ i, 4096 * (sgn sg * a p i / (2 ^ 16 * (M : ℝ))) = lp p ((q0[k i]! : ℝ) - 8192) ((q1[k i]! : ℝ) - 8192) + (E' i - E' (i - 1)) + ρ' i := fun i => by
    have e0 := x0 i; have e1 := x1 i
    rw [(hE' i).1]
    have : sgn sg * (((1 - p) * (NF.digZ F A A.U0 A.V0 i : ℝ) + p * NF.digZ F A A.U1 A.V1 i) / F.T) / (16 * (M : ℝ)) = (1 - p) * (sgn sg * (NF.digZ F A A.U0 A.V0 i : ℝ) / S) + p * (sgn sg * (NF.digZ F A A.U1 A.V1 i : ℝ) / S) := by
      rw [eS]; field_simp
    rw [e0, e1] at this
    simp only [E', ρ', lp]
    have t : 4096 * (sgn sg * (((1 - p) * (NF.digZ F A A.U0 A.V0 i : ℝ) + p * NF.digZ F A A.U1 A.V1 i) / F.T + (E i - E (i - 1)) + ρ i) / (2 ^ 16 * (M : ℝ))) =
        sgn sg * (((1 - p) * (NF.digZ F A A.U0 A.V0 i : ℝ) + p * NF.digZ F A A.U1 A.V1 i) / F.T) / (16 * (M : ℝ)) + sgn sg * (E i - E (i - 1)) / (16 * (M : ℝ)) + sgn sg * ρ i / (16 * (M : ℝ)) := by ring
    rw [t, this]; ring
  have bE : ∀ i, |E' i| ≤ dl[k i]! := fun i => by
    have h := (hE' i).2.1
    beta_reduce at h; rw [hE.dl i] at h
    have h' := cdN_ok (x := X[12 * k i + 8]!) S0
    rw [edl, tabN _ (pl_lt hn i)]
    refine le_trans ?_ h'
    simp only [E']
    rw [abs_div, abs_mul, s1, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 16 * M), eS, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 16 * F.T * M by positivity)
    refine this.trans (le_of_eq ?_)
    show ((X[12 * k i + 8]! : ℕ) : ℤ) / (F.T : ℝ) * (16 * F.T * M) = _
    push_cast; field_simp
  have bρ : ∀ i, |ρ' i| ≤ r i / S := fun i => by
    have h := (hE' i).2.2
    beta_reduce at h; rw [hE.rs i] at h
    have h4 : |lp p (δ0 i) (δ1 i)| ≤ max |δ0 i| |δ1 i| := lp_abs0 hp (le_max_left _ _) (le_max_right _ _)
    have h5 : ((r i : ℕ) : ℝ) = X[12 * k i + 9]! + max |δ0 i| |δ1 i| := by
      simp only [r, δ0, δ1]; push_cast [dst_ok]; rfl
    rw [h5, add_div, add_comm]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos S0']; exact div_le_div_of_nonneg_right h4 S0'.le
    · rw [abs_div, abs_mul, s1, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 16 * M), eS, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 16 * F.T * M by positivity)
      refine this.trans (le_of_eq ?_)
      show ((X[12 * k i + 9]! : ℕ) : ℤ) / (F.T : ℝ) * (16 * F.T * M) = _
      push_cast; field_simp
  -- the errors of the weights
  let u := fun i : ℤ => dl[k i]! + dl[k (i - 1)]! + cdN (r i) S
  let hh := fun i : ℤ => min (max q0[k i]! q1[k i]! + u i - 8192) (12288 + u i - min q0[k i]! q1[k i]!)
  let x := fun i : ℤ => min (ew * 4096) (et * hh i)
  have bh : ∀ i, |E' i - E' (i - 1) + ρ' i| ≤ (u i : ℝ) := fun i => by
    have a1 := bE i; have a2 := bE (i - 1); have a3 := (bρ i).trans (cdN_ok S0)
    simp only [u]; push_cast
    rw [abs_le] at *
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have bx : ∀ i, 4096 * |d i - sgn sg * a p i / (2 ^ 16 * (M : ℝ))| ≤ (x i : ℝ) / 2 ^ 30 := fun i => by
    set m := sgn sg * a p i / (2 ^ 16 * (M : ℝ))
    have hm := mix i
    have b := abs_le.1 (bh i)
    have p1 := sub_nonneg.2 hp.2; have p0 := hp.1
    set qa := q0[k i]!; set qb := q1[k i]!
    set t1 := max qa qb + u i - 8192 with ht1
    set t2 := 12288 + u i - min qa qb with ht2
    have n1 : max qa qb + u i ≤ t1 + 8192 := by omega
    have n2 : 12288 + u i ≤ t2 + min qa qb := by omega
    have n1 : max (qa : ℝ) qb + u i ≤ t1 + 8192 := by exact_mod_cast n1
    have n2 : 12288 + (u i : ℝ) ≤ t2 + min (qa : ℝ) qb := by exact_mod_cast n2
    have l1 : lp p ((qa : ℝ) - 8192) (qb - 8192) ≤ max (qa : ℝ) qb - 8192 := by
      have := mul_le_mul_of_nonneg_left (le_max_left (qa : ℝ) qb) p1; have := mul_le_mul_of_nonneg_left (le_max_right (qa : ℝ) qb) p0
      unfold lp; linarith
    have l2 : min (qa : ℝ) qb - 8192 ≤ lp p ((qa : ℝ) - 8192) (qb - 8192) := by
      have := mul_le_mul_of_nonneg_left (min_le_left (qa : ℝ) qb) p1; have := mul_le_mul_of_nonneg_left (min_le_right (qa : ℝ) qb) p0
      unfold lp; linarith
    obtain ⟨b1, b2⟩ := b
    have hm : 4096 * m = lp p ((qa : ℝ) - 8192) (qb - 8192) + (E' i - E' (i - 1)) + ρ' i := hm
    generalize lp p ((qa : ℝ) - 8192) (qb - 8192) = z at hm l1 l2
    have c1 : 4096 * m ≤ t1 := by clear_value m E' ρ' t1 t2 u; linarith only [b2, hm, l1, n1]
    have c2 : 4096 * (1 - m) ≤ t2 := by clear_value m E' ρ' t1 t2 u; linarith only [b1, hm, l2, n2]
    have e0 : (0 : ℝ) ≤ (et : ℝ) / 2 ^ 30 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have d1 := h1 i; have d2 := h2 i; have d3 := h3 i
    have g1 := mul_le_mul_of_nonneg_left c1 e0; have g2 := mul_le_mul_of_nonneg_left c2 e0
    show _ ≤ ((min (ew * 4096) (et * min t1 t2) : ℕ) : ℝ) / 2 ^ 30
    rw [le_div_iff₀ (by norm_num)]
    push_cast
    refine le_min ?_ ?_
    · have := mul_le_mul_of_nonneg_right d1 (show (0 : ℝ) ≤ 4096 * 2 ^ 30 by norm_num)
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
    · rcases min_choice (t1 : ℝ) t2 with h | h <;> rw [h]
      · have := mul_le_mul_of_nonneg_right g1 (show (0 : ℝ) ≤ 2 ^ 30 by norm_num)
        have d := mul_le_mul_of_nonneg_right d2 (show (0 : ℝ) ≤ 4096 * 2 ^ 30 by norm_num)
        refine le_trans (le_of_eq ?_) (d.trans (le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)))) <;> ring
      · have := mul_le_mul_of_nonneg_right g2 (show (0 : ℝ) ≤ 2 ^ 30 by norm_num)
        have d := mul_le_mul_of_nonneg_right d3 (show (0 : ℝ) ≤ 4096 * 2 ^ 30 by norm_num)
        refine le_trans (le_of_eq ?_) (d.trans (le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)))) <;> ring
  refine ⟨E', fun i => ρ' i + 4096 * (d i - sgn sg * a p i / (2 ^ 16 * (M : ℝ))), fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · simp only [E']; rw [pE]
  · rw [← h]
    beta_reduce
    rw [zi_tab hn, zi_tab hn]
    push_cast
    have := mix i
    simp only [k] at this
    linarith
  · rw [← h]
    beta_reduce
    rw [zi_tab hn]
    exact_mod_cast bE i
  · rw [← h]
    beta_reduce
    rw [zi_tab hn, tabN _ (pl_lt hn i), pl_sub hn i]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4096)]
    have c1 := bρ i; have c2 := bx i
    show _ ≤ (((if x i = 0 then cdN (r i) S else cdN (r i + (x i / 4096 + 1) * (S / 262144 + 1)) S : ℕ) : ℤ) : ℝ)
    rw [Int.cast_natCast]
    split_ifs with hx
    · rw [hx] at c2
      refine le_trans ?_ (cdN_ok S0)
      simp only [Nat.cast_zero, zero_div] at c2
      linarith
    · refine le_trans ?_ (cdN_ok S0)
      have e1 : (x i : ℝ) / 4096 ≤ ((x i / 4096 + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        have : x i ≤ (x i / 4096 + 1) * 4096 := by omega
        exact_mod_cast this
      have e2 : (S : ℝ) / 262144 ≤ ((S / 262144 + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        have : S ≤ (S / 262144 + 1) * 262144 := by omega
        exact_mod_cast this
      have e3 := mul_le_mul e1 e2 (by positivity) (by positivity)
      have e4 : (x i : ℝ) / 2 ^ 30 ≤ (((x i / 4096 + 1) * (S / 262144 + 1) : ℕ) : ℝ) / S := by
        rw [le_div_iff₀ S0']
        push_cast at e3 ⊢
        refine le_trans (le_of_eq ?_) e3
        ring
      rw [Nat.cast_add, add_div]
      linarith
#print axioms finM_ok
end
end SigmaFifteen.Sx
