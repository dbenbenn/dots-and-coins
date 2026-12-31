import Solutions.Sigma15.NumRg10
/-!
# The integer checker: one region, for a random point with uniform coordinates
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs
namespace Rg
attribute [local irreducible] TU STEP PM noarc annIn annLo dstep pstep
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {S : Set (PQ × ℝ × ℝ)} {φ : Ω → ℝ × ℝ} {Y : Set PQ}
variable {tab : ℕ} {b : Box} {C : Cell} {F : Fmt}

theorem _root_.SigmaFifteen.Num.S4.Spec.congr {F : Fmt} {s : S4} {a a' : ℝ → ℤ → ℝ} (h : s.Spec F a) (e : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i, a' p i = a p i) : s.Spec F a' :=
  ⟨h.m0, h.m1, h.dl, h.rs, fun p hp => by rw [show a' p = a p from funext (e p hp)]; exact h.dec p hp⟩

/-- **The two passes together**: from the invariants of the loops and the numbers of flags to the digits of `N`. -/
theorem core (hR : Pts μ E Y) (hF : F.OK) (hC : C.OK) {K : ℕ} {s : DS} {t : PS} (I : Inv1 F C μ E Y K s) (J : Inv2 F C μ E Y s.X s.RG s.A (3 * K) t)
    (hA : ∀ j < K, annIn C (gi (gk s.RG j)) = true) (hE : s.nE = t.nc) (hS : s.nS = t.nc)
    (hcov : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Y, ∀ α, ∀ l : ℤ × ℤ, nsq (circ (C.rr p) α + latPt l.1 l.2 - y) ≤ nsq y → ∃ i, s.X.testBit i = true ∧ ptI i = l) :
    ∃ a : ℝ → ℤ → ℝ, Good F (K * (2 * (F.n + 2)) + 3 * K * (2 * (F.n + 2))) t.A a ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i, dN μ F.n E (C.rr p) i = 1 + a p i := by
  classical
  obtain ⟨g1, g2⟩ := I.geo hA
  obtain ⟨v, v1, v2⟩ := J.good
  refine ⟨_, v1 _ _ g2, fun p hp i => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℕ, D = gk s.RG := ⟨_, rfl⟩
  obtain ⟨ib, hib⟩ : ∃ ib : ℕ → ℕ, ib = fun m => kp (m % 3) (ma s.RG m) := ⟨_, rfl⟩
  have ea : ∀ m, ma s.RG m = D (m / 3) := fun m => by rw [hD]; rfl
  have eb : ∀ m, mb s.RG m = D (ib m) := fun m => by rw [hD, hib]; rfl
  have ei : ∀ m, mi s.RG m = nb (m % 3) (gi (D (m / 3))) := fun m => by rw [hD]; rfl
  have J2 := J.pt; have J1 := J.nc; have I1 := I.nE; have I2 := I.nS; have I3 := I.one; have I4 := I.bit; have I5 := I.mono; have I6 := I.RG
  have v3 := v2 p hp i
  simp only [ea, eb, ei] at J1 J2 v3
  have z0 : ∀ j, K ≤ j → gi (D j) = 0 := fun j hj => by
    have : D j = 0 := by rw [hD]; exact lane_zero I6 hj
    rw [this]; unfold gi; rw [rf_eq, Nat.zero_div, Nat.zero_mod]
  rw [← hD] at I1 I2 I3 I4 I5 g1 hA
  have hm : ∀ j < K, ∀ j' < K, gi (D j) = gi (D j') → j = j' := fun j hj j' hj' e => by
    rcases lt_trichotomy j j' with h | h | h
    · have := I5 j j' h hj'; omega
    · exact h
    · have := I5 j' j h hj; omega
  obtain ⟨PK, hPK⟩ : ∃ PK : Finset ℕ, PK = (range (3 * K)).filter fun m => s.X.testBit (nb (m % 3) (gi (D (m / 3)))) = true := ⟨_, rfl⟩
  have mPK : ∀ m, m ∈ PK ↔ m < 3 * K ∧ s.X.testBit (nb (m % 3) (gi (D (m / 3)))) = true := fun m => by rw [hPK, mem_filter, mem_range]
  have ibK : ∀ m ∈ PK, ib m < K ∧ gi (D (ib m)) = nb (m % 3) (gi (D (m / 3))) := fun m h => by
    obtain ⟨a1, a2⟩ := (mPK m).1 h
    have a3 := (J2 m a1 a2).1
    refine ⟨?_, a3⟩
    by_contra hc
    rw [z0 _ (not_lt.1 hc)] at a3
    obtain ⟨j, hj, e⟩ := (I4 _).1 a2
    have := (I3 j hj).1; omega
  have H := dN_records hR hF hC (K := K) (D := D) (ib := ib) (T := mt s.RG) g1 hm hA (PK := PK)
    (fun m => by rw [mPK, I4]) ibK (fun m h => (J2 m ((mPK m).1 h).1 ((mPK m).1 h).2).2) hp (fun y hy α l h => by
      obtain ⟨k, hk, e⟩ := hcov p hp y hy α l h
      obtain ⟨j, hj, e'⟩ := (I4 k).1 hk
      exact ⟨j, hj, by rw [e', e]⟩) i
  obtain ⟨CE, hCE⟩ : ∃ CE : Finset ℕ, CE = PK.filter fun m => ct (m % 3) (D (m / 3)) (D (ib m)) ≠ 0 := ⟨_, rfl⟩
  have cCE : CE.card = t.nc := by
    rw [J1, hCE, hPK, filter_filter, card_filter]
  have cF : ∀ fl : ℕ → ℕ, ((range K).filter fun j => fl (D j) ≠ 0).card = ∑ j ∈ range K, if fl (D j) = 0 then 0 else 1 := fun fl => by
    rw [card_filter]; exact sum_congr rfl fun j _ => by by_cases h : fl (D j) = 0 <;> simp [h]
  have base : ∀ m ∈ CE, m < 3 * K ∧ ib m < K ∧ gi (D (ib m)) = nb (m % 3) (gi (D (m / 3))) ∧ 1 ≤ gi (D (ib m)) ∧ ct (m % 3) (D (m / 3)) (D (ib m)) ≠ 0 := fun m h => by
    rw [hCE, mem_filter] at h
    obtain ⟨a1, a2⟩ := ibK m h.1
    exact ⟨((mPK m).1 h.1).1, a1, a2, (I3 _ a1).1, h.2⟩
  have fE := flags (fl := gfE) hm (fun m h => by obtain ⟨a1, a2, a3, a4, a5⟩ := base m h; exact ⟨a1, a2, a3, a4, (ct_fl a5).1⟩) (by rw [cCE, cF, ← I1, hE]) (fun g => dE F C μ E g p i)
  have fS := flags (fl := gfS) hm (fun m h => by obtain ⟨a1, a2, a3, a4, a5⟩ := base m h; exact ⟨a1, a2, a3, a4, (ct_fl a5).2⟩) (by rw [cCE, cF, ← I2, hS]) (fun g => dB F C μ E g p i)
  have s1 : ∑ m ∈ PK, CC F C μ E (m % 3) (D (m / 3)) (D (ib m)) p i = (∑ j ∈ range K, if gfE (D j) = 0 then 0 else dE F C μ E (D j) p i) - ∑ j ∈ range K, if gfS (D j) = 0 then 0 else dB F C μ E (D j) p i := by
    rw [← fE, ← fS, ← sum_sub_distrib, hCE, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    unfold CC eE eS
    by_cases h : ct (m % 3) (D (m / 3)) (D (ib m)) = 0
    · rw [if_pos h, if_neg (not_not.2 h)]
    · rw [if_neg h, if_pos h]
  have s2 : v p i = ∑ m ∈ PK, LS F C μ E (D (m / 3)) (D (ib m)) (mt s.RG m).1 (mt s.RG m).2 p i - ∑ m ∈ PK, CC F C μ E (m % 3) (D (m / 3)) (D (ib m)) p i := by
    rw [v3, ← sum_sub_distrib, hPK, sum_filter]
  have s3 : ∑ j ∈ range K, DD F C μ E (D j) p i = -(∑ j ∈ range K, (dE F C μ E (D j) p i - dB F C μ E (D j) p i)) + (∑ j ∈ range K, if gfE (D j) = 0 then 0 else dE F C μ E (D j) p i) -
      ∑ j ∈ range K, if gfS (D j) = 0 then 0 else dB F C μ E (D j) p i := by
    rw [← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold DD
    by_cases h1 : gfE (D j) = 0 <;> by_cases h2 : gfS (D j) = 0 <;> (simp only [h1, h2, if_true, if_false, sgn]; simp; try ring)
  rw [H, s2, s1, ← hD, s3]; ring

theorem weight {K n : ℕ} (hK : K ≤ 512) (hn : n ≤ 1536) : K * (2 * (n + 2)) + 3 * K * (2 * (n + 2)) ≤ 2 ^ 24 := by
  have h : K * (n + 2) ≤ 512 * 1538 := Nat.mul_le_mul hK (by omega)
  have e : K * (2 * (n + 2)) + 3 * K * (2 * (n + 2)) = 8 * (K * (n + 2)) := by ring
  rw [e]; omega
end Rg

open Rg in
/-- **One region on one cell of distances**, for a random point `E` with uniform coordinates in the box. -/
theorem region_sound' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {tab : ℕ} {b : Box} {C : Cell} {S : Set (PQ × ℝ × ℝ)} {E : Ω → PQ} {φ : Ω → ℝ × ℝ}
    {F : Fmt} {AN : ℕ} {H : RegH} (ht : TabOK tab) (hb : b.OKS S) (hL : Law μ S E φ) (hC : C.OK) (hF : F.OK)
    (hA : annOK C AN 16384 0 = true) (hcnt : H.cnt ≤ 512) (h : regionOK tab b C F AN H = true) (h4 : s4OK F (region tab b C F H) = true) :
    (region tab b C F H).Spec F fun p i => dN μ F.n E (C.rr p) i := by
  have hR := pts hb hL
  obtain ⟨s, hs⟩ : ∃ s, s = pass1 tab b C F H := ⟨_, rfl⟩
  obtain ⟨t, htt⟩ : ∃ t, t = pass2 F H s := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = noarcs b C H.recs' H.cnt' 0 0 := ⟨_, rfl⟩
  have e1 : regionOK tab b C F AN H = (s.ok && t.ok && q.1 && Nat.beq (Nat.lor s.X q.2) AN && Nat.beq s.nE t.nc && Nat.beq s.nS t.nc &&
      Nat.beq (t.A.Rp +' (t.A.Rm -' t.A.Rp) /' (1 <<' F.w -' 1) *' (1 <<' F.w -' 1)) t.A.Rm) := by rw [hq, htt, hs]; rfl
  have e2 : region tab b C F H = finish F t.A := by rw [htt, hs]; rfl
  rw [e1] at h; rw [e2] at h4 ⊢
  simp only [Bool.and_eq_true, beq_iff _ AN, beq_iff s.nE, beq_iff s.nS] at h
  obtain ⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩ := h
  have e3 : s = dS tab b C F H.recs H.cnt := by
    rw [hs]; have := disks_eq (tab := tab) (b := b) (C := C) (F := F) H.recs H.cnt 0; rw [Nat.zero_add] at this; exact this
  have e4 : t = tS F s.X s.RG s.A (3 * H.cnt) := by
    rw [htt]; have := pairs_eq (F := F) s.X s.RG s.A H.cnt 0; rw [Nat.zero_add] at this; exact this
  have I : Inv1 F C μ E (Yof S) H.cnt s := by rw [e3] at k1 ⊢; exact inv1 ht hb hL hC hF H.recs H.cnt k1
  have hX : AN = s.X ||| q.2 := k4.symm
  have hann : ∀ j < H.cnt, annIn C (gi (gk s.RG j)) = true := fun j hj => by
    have hx := (I.bit _).2 ⟨j, hj, rfl⟩
    have hlt : gi (gk s.RG j) < 16384 := rf_lt _ 176 14
    exact (ann_spec 16384 0 hA _ (Nat.zero_le _) (by omega)).1 (by rw [hX, Nat.testBit_or, hx, Bool.true_or])
  have hX0 : s.X.testBit 0 = false := by
    rw [← Bool.not_eq_true, I.bit]; rintro ⟨j, hj, e⟩; have := (I.one j hj).1; omega
  have J : Inv2 F C μ E (Yof S) s.X s.RG s.A (3 * H.cnt) t := by
    rw [e4] at k2 ⊢; exact inv2 hR hF (I.geo hann).1 I.RG hX0 _ le_rfl k2
  obtain ⟨a, a1, a2⟩ := core hR hF hC I J hann k5 k6 fun p hp y hy α l h => cover hb hC hA hX (fun i hi => by
    rw [hq] at k3 hi
    exact (noarcs_spec _ _ _ k3 i hi).resolve_left (by simp)) hy hp h
  exact (a1.finish hF (weight hcnt hF.n1536) k7 h4).congr a2
end SigmaFifteen.Num
