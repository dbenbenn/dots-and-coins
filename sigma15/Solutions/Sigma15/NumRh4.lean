import Solutions.Sigma15.NumRh3
import Solutions.Sigma15.NumRg11
import Solutions.Sigma15.NumMix
/-!
# The integer checker, better units: the two loops, one region
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs
namespace Rg
attribute [local irreducible] STEP TU PM noarc annIn annLo ucrude uend endP Num.utan Num.ugap endOK dstep2 pstep2 pair2
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {S : Set (PQ × ℝ × ℝ)} {φ : Ω → ℝ × ℝ}
variable {tab : ℕ} {b : Box} {C : Cell} {F : Fmt} {Y : Set PQ}

/-! ### First pass -/
/-- disk record `j` -/
def hk (H j : ℕ) : ℕ := rf H (320 * j) 320
def dS2 (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (H : ℕ) : ℕ → DS
  | 0 => ⟨true, 0, 0, 0, Acc.zero, 0, 0⟩
  | k + 1 => dstep2 tab b C F k (hk H k) (dS2 tab b C F H k)
theorem disks2_eq (H : ℕ) : ∀ fuel k, disks2 tab b C F H fuel k (dS2 tab b C F H k) = dS2 tab b C F H (k + fuel)
  | 0, _ => rfl
  | fuel + 1, k => (disks2_eq H fuel (k + 1)).trans (by rw [show k + 1 + fuel = k + (fuel + 1) by ring])

theorem inv1' (ht : TabOK tab) (hb : b.OKS S) (hL : Law μ S E φ) (hC : C.OK) (hF : F.OK) (H : ℕ) :
    ∀ k, (dS2 tab b C F H k).ok = true → Inv1 F C μ E (Yof S) k (dS2 tab b C F H k) ∧ ∀ j < k, Mk F C S (gk (dS2 tab b C F H k).RG j) (hk H j)
  | 0, _ => by
    refine ⟨⟨by simp [dS2], fun i => by simp [dS2], by simp [dS2], by simp, by simp, by simp [dS2], by simp [dS2], fun _ => ⟨by simp, ?_⟩⟩, by simp⟩
    simpa [dS2] using good_zero hF
  | k + 1, h => by
    obtain ⟨g, -, M, T⟩ := dstep2_step ht hb hL hC hF h
    obtain ⟨I, J⟩ := inv1' ht hb hL hC hF H k T.ok
    change Inv1 F C μ E (Yof S) (k + 1) (dstep2 tab b C F k (hk H k) (dS2 tab b C F H k)) ∧ ∀ j < k + 1, Mk F C S (gk (dstep2 tab b C F k (hk H k) (dS2 tab b C F H k)).RG j) (hk H j)
    generalize dstep2 tab b C F k (hk H k) (dS2 tab b C F H k) = s' at *
    generalize dS2 tab b C F H k = s at *
    refine ⟨inv1_step I T, fun j hj => ?_⟩
    rcases (by omega : j < k ∨ j = k) with hj | rfl
    · have old : gk s'.RG j = gk s.RG j := by unfold gk; rw [T.RG]; exact lane_old hj
      rw [old]; exact J j hj
    · have new : gk s'.RG j = g := by unfold gk; rw [T.RG]; exact lane_new I.RG T.bd
      rw [new]; exact M

/-! ### Second pass -/
theorem pairT2_eq (F : Fmt) (d ha hb ea eb : ℕ) (s : PS) : pairT2 F d ha hb ea eb s = pair2 F d ha hb ea eb ((tr ea eb).1 * TU) ((tr ea eb).2 * TU) s := by
  have e : pairT2 F d ha hb ea eb s = cond (Nat.blt (gsl eb + geh eb + TU) (gsl ea + geh ea)) (pair2 F d ha hb ea eb 0 TU s)
      (cond (Nat.blt (gsl ea + geh ea + TU) (gsl eb + geh eb)) (pair2 F d ha hb ea eb TU 0 s) (pair2 F d ha hb ea eb 0 0 s)) := rfl
  have c : ∀ (a b : ℕ) (X Y : PS), cond (Nat.blt a b) X Y = if a < b then X else Y := fun a b X Y => by
    split_ifs with h
    · rw [(blt_iff a b).2 h]; rfl
    · rw [show Nat.blt a b = false by rw [← Bool.not_eq_true, blt_iff]; exact h]; rfl
  rw [e, c, c, tr]
  split_ifs <;> simp only [zero_mul, one_mul]

section
attribute [local semireducible] pstep2
theorem pstep2_eq (F : Fmt) (H X RG d i kb ha ea : ℕ) (s : PS) :
    pstep2 F H X RG d i kb ha ea s = cond (Nat.beq (rf X i 1) 0) s (chk i (gk RG kb) (pairT2 F d ha (hk H kb) ea (gk RG kb) s)) := rfl
end

def tS2 (F : Fmt) (H X R : ℕ) (A : Acc) : ℕ → PS
  | 0 => ⟨true, A, 0⟩
  | m + 1 => pstep2 F H X R (m % 3) (mi R m) (kp (m % 3) (ma R m)) (hk H (m / 3)) (ma R m) (tS2 F H X R A m)

theorem pairs2_eq (H X R : ℕ) (A : Acc) : ∀ fuel k, pairs2 F H X R fuel k (tS2 F H X R A (3 * k)) = tS2 F H X R A (3 * (k + fuel))
  | 0, _ => rfl
  | fuel + 1, k => by
    rw [show 3 * (k + (fuel + 1)) = 3 * ((k + 1) + fuel) by ring, ← pairs2_eq H X R A fuel (k + 1)]
    have e : ∀ m, tS2 F H X R A (m + 1) = pstep2 F H X R (m % 3) (mi R m) (kp (m % 3) (ma R m)) (hk H (m / 3)) (ma R m) (tS2 F H X R A m) := fun _ => rfl
    have q0 : (3 * k) / 3 = k := by omega
    have q1 : (3 * k + 1) / 3 = k := by omega
    have q2 : (3 * k + 1 + 1) / 3 = k := by omega
    have r0 : (3 * k) % 3 = 0 := by omega
    have r1 : (3 * k + 1) % 3 = 1 := by omega
    have r2 : (3 * k + 1 + 1) % 3 = 2 := by omega
    have e3 : tS2 F H X R A (3 * (k + 1)) = pstep2 F H X R 2 (gi (gk R k) - 127) (rf (gk R k) 214 9) (hk H k) (gk R k) (pstep2 F H X R 1 (gi (gk R k) + 128) (rf (gk R k) 205 9) (hk H k) (gk R k)
        (pstep2 F H X R 0 (gi (gk R k) + 1) (rf (gk R k) 196 9) (hk H k) (gk R k) (tS2 F H X R A (3 * k)))) := by
      rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring, e, e, e]
      simp only [mi, ma, q0, q1, q2, r0, r1, r2, kp, nb]; rfl
    rw [e3]; rfl

theorem inv2' (hL : Law μ S E φ) (hR : Pts μ E Y) (hF : F.OK) {H X R K : ℕ} {A : Acc} (hg : ∀ j < K, GR F C Y (gk R j)) (hM : ∀ j < K, rf (gk R j) 223 1 = 1 → LR F C S (gk R j) (hk H j))
    (hR0 : R < 2 ^ (224 * K)) (hX0 : X.testBit 0 = false) : ∀ m ≤ 3 * K, (tS2 F H X R A m).ok = true → Inv2 F C μ E Y X R A m (tS2 F H X R A m)
  | 0, _, _ => ⟨by simp [tS2], by simp, fun _ _ => 0, fun N a h => by simpa [tS2] using h, by simp⟩
  | m + 1, hm, h => by
    have hb' : X.testBit (mi R m) = true → gi (mb R m) = mi R m → kp (m % 3) (ma R m) < K := by
      intro hx hi
      by_contra hc
      have : mb R m = 0 := lane_zero hR0 (not_lt.1 hc)
      rw [this] at hi
      have h0 : gi 0 = 0 := by unfold gi; rw [rf_eq, Nat.zero_div, Nat.zero_mod]
      rw [← hi, h0, hX0] at hx; exact absurd hx (by simp)
    have e : tS2 F H X R A (m + 1) = pstep2 F H X R (m % 3) (mi R m) (kp (m % 3) (ma R m)) (hk H (m / 3)) (ma R m) (tS2 F H X R A m) := rfl
    have P : (X.testBit (mi R m) = false ∧ tS2 F H X R A (m + 1) = tS2 F H X R A m) ∨ (X.testBit (mi R m) = true ∧ gi (mb R m) = mi R m ∧
        PairOK F C μ E Y (m % 3) (ma R m) (mb R m) (mt R m).1 (mt R m).2 (tS2 F H X R A m) (tS2 F H X R A (m + 1))) := by
      rw [pstep2_eq] at e
      change _ = cond _ _ (chk _ (mb R m) (pairT2 F _ _ _ _ (mb R m) _)) at e
      obtain ⟨s'', es⟩ : ∃ s'', s'' = pairT2 F (m % 3) (hk H (m / 3)) (hk H (kp (m % 3) (ma R m))) (ma R m) (mb R m) (tS2 F H X R A m) := ⟨_, rfl⟩
      rw [← es] at e
      rcases pstep_out e h with T | ⟨hx, hi, o, a1, a2⟩
      · exact Or.inl T
      · obtain ⟨t1, t2, t3⟩ := tr_le (ma R m) (mb R m)
        have k := hb' hx hi
        have P := pair2_step (C := C) hL hR hF (hg _ (by omega : m / 3 < K)) (hg _ k) (hM _ (by omega : m / 3 < K)) (hM _ k) t1 t2 t3 (es.trans (pairT2_eq F _ _ _ _ _ _)) o
        exact Or.inr ⟨hx, hi, ⟨P.ok, P.f, by rw [a2]; exact P.nc, by rw [a1]; exact P.good⟩⟩
    have ok : (tS2 F H X R A m).ok = true := by
      rcases P with ⟨-, e⟩ | ⟨-, -, P⟩
      · rw [← e]; exact h
      · exact P.ok
    exact inv2_step (inv2' hL hR hF hg hM hR0 hX0 m (by omega) ok) P
end Rg

/-- `N` at a random point -/
theorem indN (r : ℝ) {Ω : Type*} [MeasurableSpace Ω] {E : Ω → PQ} (hE : Measurable E) : Ind fun t ω => fN (circ r (2 * Real.pi * t)) (E ω) where
  meas := SectorAux.measurable_fN.comp (((circ_meas r).comp measurable_fst).prodMk (hE.comp measurable_snd))
  nonneg t ω := by unfold fN; split <;> norm_num
  le_one t ω := by unfold fN; split <;> norm_num
  per t ω := by rw [show circ r (2 * Real.pi * (t + 1)) = circ r (2 * Real.pi * t) by simp only [circ, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]]

open Rg in
/-- **One region on one cell of distances, with the better units** -/
theorem region2_sound' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {tab : ℕ} {b : Box} {C : Cell} {S : Set (PQ × ℝ × ℝ)} {E : Ω → PQ} {φ : Ω → ℝ × ℝ}
    {F : Fmt} {AN : ℕ} {H : RegH} (ht : TabOK tab) (hb : b.OKS S) (hL : Law μ S E φ) (hC : C.OK) (hF : F.OK)
    (hA : annOK C AN 16384 0 = true) (hcnt : H.cnt ≤ 512) (h : region2OK tab b C F AN H = true) (h4 : s4OK F (region2 tab b C F H) = true) :
    (region2 tab b C F H).Spec F fun p i => dN μ F.n E (C.rr p) i := by
  cases h0 : Nat.beq (H.cnt +' H.cnt') 0
  swap
  · have e : region2 tab b C F H = S4.triv F := by unfold region2; rw [h0]; rfl
    rw [e]; exact triv_spec hF fun p _ i => dig_mem μ (indN _ hL.meas) i
  have e0 : region2 tab b C F H = finish2 F (pass2' F H (pass1' tab b C F H)).A := by unfold region2; rw [h0]; rfl
  unfold region2OK at h; rw [h0, cond_false] at h
  have hR := pts hb hL
  obtain ⟨s, hs⟩ : ∃ s, s = pass1' tab b C F H := ⟨_, rfl⟩
  obtain ⟨t, htt⟩ : ∃ t, t = pass2' F H s := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = noarcs b C H.recs' H.cnt' 0 0 := ⟨_, rfl⟩
  replace h : (s.ok && t.ok && q.1 && Nat.beq (Nat.lor s.X q.2) AN && Nat.beq s.nE t.nc && Nat.beq s.nS t.nc && runOK F t.A) = true := by rw [hq, htt, hs]; exact h
  have e2 : region2 tab b C F H = finish2 F t.A := by rw [htt, hs]; exact e0
  rw [e2] at h4 ⊢
  simp only [Bool.and_eq_true, beq_iff _ AN, beq_iff s.nE, beq_iff s.nS] at h
  obtain ⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩ := h
  have e3 : s = dS2 tab b C F H.recs H.cnt := by
    rw [hs]; have := disks2_eq (tab := tab) (b := b) (C := C) (F := F) H.recs H.cnt 0; rw [Nat.zero_add] at this; exact this
  have e4 : t = tS2 F H.recs s.X s.RG s.A (3 * H.cnt) := by
    rw [htt]; have := pairs2_eq (F := F) H.recs s.X s.RG s.A H.cnt 0; rw [Nat.zero_add] at this; exact this
  obtain ⟨I, M⟩ : Inv1 F C μ E (Yof S) H.cnt s ∧ ∀ j < H.cnt, Mk F C S (gk s.RG j) (hk H.recs j) := by rw [e3] at k1 ⊢; exact inv1' ht hb hL hC hF H.recs H.cnt k1
  have hX : AN = s.X ||| q.2 := k4.symm
  have hann : ∀ j < H.cnt, annIn C (gi (gk s.RG j)) = true := fun j hj => by
    have hx := (I.bit _).2 ⟨j, hj, rfl⟩
    have hlt : gi (gk s.RG j) < 16384 := rf_lt _ 176 14
    exact (ann_spec 16384 0 hA _ (Nat.zero_le _) (by omega)).1 (by rw [hX, Nat.testBit_or, hx, Bool.true_or])
  have hX0 : s.X.testBit 0 = false := by
    rw [← Bool.not_eq_true, I.bit]; rintro ⟨j, hj, e⟩; have := (I.one j hj).1; omega
  have J : Inv2 F C μ E (Yof S) s.X s.RG s.A (3 * H.cnt) t := by
    rw [e4] at k2 ⊢; exact inv2' hL hR hF (I.geo hann).1 (fun j hj => M j hj (hann j hj)) I.RG hX0 _ le_rfl k2
  obtain ⟨a, a1, a2⟩ := core hR hF hC I J hann k5 k6 fun p hp y hy α l h => cover hb hC hA hX (fun i hi => by
    rw [hq] at k3 hi
    exact (noarcs_spec _ _ _ k3 i hi).resolve_left (by simp)) hy hp h
  exact (a1.finish2 hF (weight hcnt hF.n1536) k7 h4).congr a2
end SigmaFifteen.Num
