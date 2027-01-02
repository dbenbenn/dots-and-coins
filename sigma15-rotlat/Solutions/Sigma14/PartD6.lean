import Solutions.Sigma14.PartD5
/-!
# The half-plane leaf, II: the integers
-/
set_option autoImplicit false
namespace SigmaFourteen.PartD
open MeasureTheory Set PartC2 Check

noncomputable section
set_option maxRecDepth 20000

lemma absd_real (a b : ℕ) : (absd a b : ℝ) = |(a : ℝ) - b| := absd_cast a b
lemma nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax; rw [ifn]; simp only [Nat.ble_eq]; split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (not_le.1 h).le).symm

lemma div_succ_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have h : a ≤ (a / b + 1) * b := by
    have := Nat.lt_div_mul_add hb (a := a)
    rw [add_mul, one_mul]; exact this.le
  rw [div_le_iff₀ (by exact_mod_cast hb)]; exact_mod_cast h

lemma vH3_eq (s X A Bb : ℕ) : vH3 s X A Bb = if 2 * Bb ≤ X then min (X - Bb) (2 * A) * s / (2 * A) + 1 else X * X * s / (8 * A * Bb) + 1 := by
  have : vH3 s X A Bb = @Bool.rec (fun _ => ℕ) (X * X * s / (8 * A * Bb) + 1) (nmin (X - Bb) (2 * A) * s / (2 * A) + 1) (Nat.ble (2 * Bb) X) := rfl
  rw [this, ifn, nmin_eq]; simp only [Nat.ble_eq]

/-- the average of the clamped function in integers -/
lemma vH2_spec {s Sp Sm A Bb : ℕ} (hA : 0 < A) (hB : 0 < Bb) {C : ℝ} (hC : C ≤ (Sp : ℝ) - Sm) :
    s * ∫ τ in (-1 : ℝ)..1, cl ((C + A * τ + Bb) / (2 * Bb)) ≤ 2 * (vH2 s Sp Sm A Bb : ℝ) := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hB' : (0 : ℝ) < Bb := by exact_mod_cast hB
  have hs : (0 : ℝ) ≤ s := by positivity
  set X := A + Bb + Sp - Sm with hXdef
  have hX : (A : ℝ) + Bb + C ≤ X := by
    have := sub_cast_ge (A + Bb + Sp) Sm
    push_cast at this; rw [hXdef]; linarith
  have e : vH2 s Sp Sm A Bb = if Bb ≤ A then vH3 s X A Bb else vH3 s X Bb A := by
    have : vH2 s Sp Sm A Bb = @Bool.rec (fun _ => ℕ) (vH3 s X Bb A) (vH3 s X A Bb) (Nat.ble Bb A) := rfl
    rw [this, ifn]; simp only [Nat.ble_eq]
  set J := ∫ τ in (-1 : ℝ)..1, cl ((C + A * τ + Bb) / (2 * Bb)) with hJ
  have corner : (s : ℝ) * J ≤ 2 * ((X * X * s : ℕ) / (8 * A * Bb : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left (clInt_corner hA' hB' hX (by positivity)) hs
    refine this.trans (le_of_eq ?_); push_cast; ring
  have mid : ∀ D : ℕ, 0 < D → ∀ F : ℕ, F ≤ X → J ≤ 2 * (((X : ℝ) - F) / (2 * D)) →
      (s : ℝ) * J ≤ 2 * ((min (X - F) (2 * D) * s : ℕ) / (2 * D : ℕ) : ℝ) := by
    intro D hD F hF h
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have h1 : J ≤ 2 * ((min (X - F) (2 * D) : ℕ) / (2 * D : ℕ) : ℝ) := by
      rcases le_total (X - F) (2 * D) with hh | hh
      · rw [min_eq_left hh, Nat.cast_sub hF]; push_cast; exact h
      · rw [min_eq_right hh, div_self (by positivity)]; simpa using clInt_one
    refine (mul_le_mul_of_nonneg_left h1 hs).trans (le_of_eq ?_); push_cast; ring
  rw [e]
  split_ifs with hab
  · rw [vH3_eq]; split_ifs with h2
    · refine (mid A hA Bb (by omega) (clInt_mid1 hA' hB' hX (by exact_mod_cast h2))).trans ?_
      have := div_succ_ge (min (X - Bb) (2 * A) * s) (2 * A) (by omega)
      linarith
    · have := div_succ_ge (X * X * s) (8 * A * Bb) (by positivity)
      linarith
  · rw [vH3_eq]; split_ifs with h2
    · refine (mid Bb hB A (by omega) (clInt_mid2 hA' hB' hX (by exact_mod_cast h2))).trans ?_
      have := div_succ_ge (min (X - A) (2 * Bb) * s) (2 * Bb) (by omega)
      linarith
    · have := div_succ_ge (X * X * s) (8 * Bb * A) (by positivity)
      rw [show 8 * Bb * A = 8 * A * Bb by ring] at this ⊢
      linarith

variable {P Q hu hw h0 du qd V1 V2 s1 s2 r2 z1 z2 a b N T1 T2 W1 W2 L1 L2 : ℕ}

/-- the integers of the half-plane leaf -/
structure HS (P Q hu hw h0 du qd V1 V2 s1 s2 r2 z1 z2 a b sup Sp Sm A Bb : ℕ) : Prop where
  sup : ((max z1 z2 : ℕ) / 2 ^ 40 : ℝ) ^ 2 - ((r2 : ℝ) / 2 ^ 40) ^ 2 ≤ sup / 2 ^ 80
  A : (A : ℝ) = 2 * h0 * |(ip (xr P Q + xr a b) (Jv (xr P Q)) * (s1 / 2 ^ 40) - ip (dV V1) (Jv (xr P Q))) +
    (ip (xr P Q + xr a b) (Jv (xr P Q)) * (s2 / 2 ^ 40) - ip (dV V2) (Jv (xr P Q)))| * 2 ^ 120 + 1
  Bb : (Bb : ℝ) = |(nsq (xr P Q + xr a b) * (s1 / 2 ^ 40) - 2 * ip (dV V1) (xr P Q + xr a b)) -
    (nsq (xr P Q + xr a b) * (s2 / 2 ^ 40) - 2 * ip (dV V2) (xr P Q + xr a b))| * 2 ^ 160 + 1
  C : ((nsq (xr P Q + xr a b) * (s1 / 2 ^ 40) - 2 * ip (dV V1) (xr P Q + xr a b)) +
      (nsq (xr P Q + xr a b) * (s2 / 2 ^ 40) - 2 * ip (dV V2) (xr P Q + xr a b))) * 2 ^ 160 +
      2 * (qd / 2 ^ 89) * (s2 / 2 ^ 40) * 2 ^ 160 + 2 ^ 134 +
      4 * hw * max |ip (xr P Q + xr a b) (xr P Q) * (s1 / 2 ^ 40) - ip (dV V1) (xr P Q)|
        |ip (xr P Q + xr a b) (xr P Q) * (s2 / 2 ^ 40) - ip (dV V2) (xr P Q)| * 2 ^ 120 +
      2 * h0 * |(ip (xr P Q + xr a b) (Jv (xr P Q)) * (s1 / 2 ^ 40) - ip (dV V1) (Jv (xr P Q))) -
        (ip (xr P Q + xr a b) (Jv (xr P Q)) * (s2 / 2 ^ 40) - ip (dV V2) (Jv (xr P Q)))| * 2 ^ 120 +
      4 * du * max |ip (xr P Q + xr a b) (Jv (xr P Q)) * (s1 / 2 ^ 40) - ip (dV V1) (Jv (xr P Q))|
        |ip (xr P Q + xr a b) (Jv (xr P Q)) * (s2 / 2 ^ 40) - ip (dV V2) (Jv (xr P Q))| * 2 ^ 120 + 2 ≤ (Sp : ℝ) - Sm

seal Nat.shiftLeft Nat.shiftRight absd nmax vH2 in
/-- `vH1` without the machine names -/
lemma vH1_eq (sup N ap1 am1 ap2 am2 o1 o2 : ℕ) : vH1 sup hw h0 du qd N s1 s2 L1 L2 ap1 am1 ap2 am2 o1 o2 =
    vH2 sup ((N * (s1 + s2) + qd * s2 / 2 ^ 8 + 2305843009213693952 * 2 ^ 34) * 2 ^ 40 + 4 * (hw * nmax o1 o2) + 2 * h0 * absd (ap1 + am2) (ap2 + am1) +
      4 * du * nmax (absd ap1 am1) (absd ap2 am2) + 2) ((L1 + L2) * 2 ^ 112) (2 * h0 * absd (ap1 + ap2) (am1 + am2) + 1)
      (absd (N * s1 + L2 * 2 ^ 72) (N * s2 + L1 * 2 ^ 72) * 2 ^ 40 + 1) := by
  have e : vH1 sup hw h0 du qd N s1 s2 L1 L2 ap1 am1 ap2 am2 o1 o2 =
    vH2 sup (Nat.shiftLeft (N * (s1 + s2) + Nat.shiftRight (qd * s2) 8 + Nat.shiftLeft EC 34) 40 + 4 * (hw * nmax o1 o2) + 2 * h0 * absd (ap1 + am2) (ap2 + am1) +
      4 * du * nmax (absd ap1 am1) (absd ap2 am2) + 2) (Nat.shiftLeft (L1 + L2) 112) (2 * h0 * absd (ap1 + ap2) (am1 + am2) + 1)
      (Nat.shiftLeft (absd (N * s1 + Nat.shiftLeft L2 72) (N * s2 + Nat.shiftLeft L1 72)) 40 + 1) := by
    unfold vH1; rfl
  rw [e, show EC = 2305843009213693952 from rfl]
  simp only [shlE, shrE]

lemma vH_eq (h : 1 ≤ L1 * L2) : vH P Q hu hw h0 du qd V1 V2 s1 s2 r2 z1 z2 N T1 T2 W1 W2 L1 L2 =
    vH1 (max z1 z2 * max z1 z2 - r2 * r2) hw h0 du qd N s1 s2 L1 L2
      (T1 * s1 + (1536 * Q + V1 * 17592186044416) * 2 ^ 71) (T2 * s1 + (V1 * P + 1536 * 17592186044416) * 2 ^ 71)
      (T1 * s2 + (1536 * Q + V2 * 17592186044416) * 2 ^ 71) (T2 * s2 + (V2 * P + 1536 * 17592186044416) * 2 ^ 71)
      (absd (W1 * s1 + 17592186044416 * (512 + V1) * 2 ^ 71) (W2 * s1 + (512 * P + V1 * Q) * 2 ^ 71))
      (absd (W1 * s2 + 17592186044416 * (512 + V2) * 2 ^ 71) (W2 * s2 + (512 * P + V2 * Q) * 2 ^ 71)) := by
  have e : vH P Q hu hw h0 du qd V1 V2 s1 s2 r2 z1 z2 N T1 T2 W1 W2 L1 L2 = @Bool.rec (fun _ => ℕ) BIG
      (vH1 (nmax z1 z2 * nmax z1 z2 - r2 * r2) hw h0 du qd N s1 s2 L1 L2
      (T1 * s1 + Nat.shiftLeft (1536 * Q + V1 * 17592186044416) 71) (T2 * s1 + Nat.shiftLeft (V1 * P + 1536 * 17592186044416) 71)
      (T1 * s2 + Nat.shiftLeft (1536 * Q + V2 * 17592186044416) 71) (T2 * s2 + Nat.shiftLeft (V2 * P + 1536 * 17592186044416) 71)
      (absd (W1 * s1 + Nat.shiftLeft (17592186044416 * (512 + V1)) 71) (W2 * s1 + Nat.shiftLeft (512 * P + V1 * Q) 71))
      (absd (W1 * s2 + Nat.shiftLeft (17592186044416 * (512 + V2)) 71) (W2 * s2 + Nat.shiftLeft (512 * P + V2 * Q) 71))) (Nat.ble 1 (L1 * L2)) := rfl
  rw [e, ifn, if_pos (by rw [Nat.ble_eq]; exact h), nmax_eq]
  simp only [shlE]

lemma HS_core {ap1 am1 ap2 am2 O1 O2 : ℕ} (hN : (N : ℝ) = nsq (xr P Q + xr a b) * 2 ^ 80)
    (l1 : (L1 : ℝ) = ip (dV V1) (xr P Q + xr a b) * 2 ^ 49) (l2 : (L2 : ℝ) = ip (dV V2) (xr P Q + xr a b) * 2 ^ 49)
    (a1 : (ap1 : ℝ) - am1 = (ip (xr P Q + xr a b) (Jv (xr P Q)) * (s1 / 2 ^ 40) - ip (dV V1) (Jv (xr P Q))) * 2 ^ 120)
    (a2 : (ap2 : ℝ) - am2 = (ip (xr P Q + xr a b) (Jv (xr P Q)) * (s2 / 2 ^ 40) - ip (dV V2) (Jv (xr P Q))) * 2 ^ 120)
    (o1 : (O1 : ℝ) = |ip (xr P Q + xr a b) (xr P Q) * (s1 / 2 ^ 40) - ip (dV V1) (xr P Q)| * 2 ^ 120)
    (o2 : (O2 : ℝ) = |ip (xr P Q + xr a b) (xr P Q) * (s2 / 2 ^ 40) - ip (dV V2) (xr P Q)| * 2 ^ 120) :
    HS P Q hu hw h0 du qd V1 V2 s1 s2 r2 z1 z2 a b (max z1 z2 * max z1 z2 - r2 * r2)
      ((N * (s1 + s2) + qd * s2 / 2 ^ 8 + 2305843009213693952 * 2 ^ 34) * 2 ^ 40 + 4 * (hw * nmax O1 O2) + 2 * h0 * absd (ap1 + am2) (ap2 + am1) +
        4 * du * nmax (absd ap1 am1) (absd ap2 am2) + 2) ((L1 + L2) * 2 ^ 112) (2 * h0 * absd (ap1 + ap2) (am1 + am2) + 1)
      (absd (N * s1 + L2 * 2 ^ 72) (N * s2 + L1 * 2 ^ 72) * 2 ^ 40 + 1) := by
  set z := xr P Q + xr a b with hz
  set t := ip z (Jv (xr P Q)) with ht
  set w := ip z (xr P Q) with hw'
  constructor
  · have := sub_cast_ge (max z1 z2 * max z1 z2) (r2 * r2)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) this
    push_cast; ring
  · rw [Nat.cast_add, Nat.cast_mul, absd_real]
    have : ((ap1 + ap2 : ℕ) : ℝ) - ((am1 + am2 : ℕ) : ℝ) = ((t * (s1 / 2 ^ 40) - ip (dV V1) (Jv (xr P Q))) + (t * (s2 / 2 ^ 40) - ip (dV V2) (Jv (xr P Q)))) * 2 ^ 120 := by
      push_cast; linear_combination a1 + a2
    rw [abs_scale (by positivity) this]; push_cast; ring
  · rw [Nat.cast_add, Nat.cast_mul, absd_real]
    have : ((N * s1 + L2 * 2 ^ 72 : ℕ) : ℝ) - ((N * s2 + L1 * 2 ^ 72 : ℕ) : ℝ) =
        ((nsq z * (s1 / 2 ^ 40) - 2 * ip (dV V1) z) - (nsq z * (s2 / 2 ^ 40) - 2 * ip (dV V2) z)) * 2 ^ 120 := by
      push_cast; rw [hN, l1, l2]; ring
    rw [abs_scale (by positivity) this]; push_cast; ring
  · have e1 : (absd (ap1 + am2) (ap2 + am1) : ℝ) = |(t * (s1 / 2 ^ 40) - ip (dV V1) (Jv (xr P Q))) - (t * (s2 / 2 ^ 40) - ip (dV V2) (Jv (xr P Q)))| * 2 ^ 120 := by
      rw [absd_real]; refine abs_scale (by positivity) ?_; push_cast; linear_combination a1 - a2
    have e2 : (absd ap1 am1 : ℝ) = |t * (s1 / 2 ^ 40) - ip (dV V1) (Jv (xr P Q))| * 2 ^ 120 := by
      rw [absd_real]; exact abs_scale (by positivity) a1
    have e3 : (absd ap2 am2 : ℝ) = |t * (s2 / 2 ^ 40) - ip (dV V2) (Jv (xr P Q))| * 2 ^ 120 := by
      rw [absd_real]; exact abs_scale (by positivity) a2
    have e4 : (qd : ℝ) * s2 / 2 ^ 8 - 1 ≤ ((qd * s2 / 2 ^ 8 : ℕ) : ℝ) := by
      have := div_succ_ge (qd * s2) (2 ^ 8) (by positivity)
      push_cast at this ⊢; linarith
    rw [nmax_eq, nmax_eq]
    push_cast
    rw [e1, e2, e3, o1, o2, hN, l1, l2, ← max_mul_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ 120), ← max_mul_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ 120)]
    generalize ((qd * s2 / 2 ^ 8 : ℕ) : ℝ) = q at e4 ⊢
    push_cast at e4
    linarith


lemma vH_spec (hq : CQ P Q V1 V2 a b N T1 T2 W1 W2 L1 L2) (h : 1 ≤ L1 * L2) :
    ∃ sup Sp Sm A Bb : ℕ, vH P Q hu hw h0 du qd V1 V2 s1 s2 r2 z1 z2 N T1 T2 W1 W2 L1 L2 = vH2 sup Sp Sm A Bb ∧ 0 < A ∧ 0 < Bb ∧
      HS P Q hu hw h0 du qd V1 V2 s1 s2 r2 z1 z2 a b sup Sp Sm A Bb := by
  have hL1 : 0 < L1 := Nat.pos_of_ne_zero fun e => by rw [e] at h; simp at h
  have hL2 : 0 < L2 := Nat.pos_of_ne_zero fun e => by rw [e] at h; simp at h
  obtain ⟨hN, hT, hW, l1, l2⟩ := hq
  have pos : ∀ {L : ℕ} {l : ℝ}, 0 < L → (L : ℝ) = max l 0 * 2 ^ 49 → (L : ℝ) = l * 2 ^ 49 := by
    intro L l hL e
    have : 0 < l := by
      by_contra hn
      rw [max_eq_right (not_lt.1 hn), zero_mul] at e
      exact hL.ne' (by exact_mod_cast e)
    rwa [max_eq_left this.le] at e
  have l1 := pos hL1 l1
  have l2 := pos hL2 l2
  rw [vH_eq h, vH1_eq]
  refine ⟨_, _, _, _, _, rfl, by omega, by omega, ?_⟩
  set z := xr P Q + xr a b with hz
  set t := ip z (Jv (xr P Q)) with ht
  set w := ip z (xr P Q) with hw'
  -- the building blocks
  have q1 : ∀ V s : ℕ, ((T1 * s + (1536 * Q + V * 17592186044416) * 2 ^ 71 : ℕ) : ℝ) - ((T2 * s + (V * P + 1536 * 17592186044416) * 2 ^ 71 : ℕ) : ℝ) =
      (t * (s / 2 ^ 40) - ip (dV V) (Jv (xr P Q))) * 2 ^ 120 := by
    intro V s
    have e : ip (dV V) (Jv (xr P Q)) = (V * P - 1536 * Q) / 2 ^ 49 - (V - 1536) / 32 := by simp only [ip, dV, dir, xr, Jv]; ring
    rw [e]; push_cast; linear_combination (s : ℝ) * hT
  have q2 : ∀ V s : ℕ, (absd (W1 * s + 17592186044416 * (512 + V) * 2 ^ 71) (W2 * s + (512 * P + V * Q) * 2 ^ 71) : ℝ) =
      |w * (s / 2 ^ 40) - ip (dV V) (xr P Q)| * 2 ^ 120 := by
    intro V s
    rw [absd_real]
    refine abs_scale (by positivity) ?_
    have e : ip (dV V) (xr P Q) = (512 * P + V * Q) / 2 ^ 49 - (512 + V) / 32 := by simp only [ip, dV, dir, xr]; ring
    rw [e]; push_cast; linear_combination (s : ℝ) * hW
  exact HS_core hN l1 l2 (q1 V1 s1) (q1 V2 s2) (q2 V1 s1) (q2 V2 s2)

end
end SigmaFourteen.PartD
