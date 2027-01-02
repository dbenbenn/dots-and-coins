import Solutions.Sigma14.PartD3
import Solutions.Sigma14.PartD1
/-!
# The leaves that hold for each rotation: disc, zero, chord; dropping a copy
-/
set_option autoImplicit false
namespace SigmaFourteen.PartD
open MeasureTheory Set PartC2 Check

noncomputable section

/-- the translation of a listed copy -/
def cpv (c : Cp) : PQ := xr c.a c.b
/-- the listed copies of `x` -/
def Cs (x : PQ) (cs : List Cp) : Set PQ := {z | ∃ c ∈ cs, z = x + cpv c}

/-- the list is sound and complete for the cone `[v1, v2]` -/
structure Lst (x : PQ) (v1 v2 : ℝ) (cs : List Cp) : Prop where
  lat : ∀ c ∈ cs, ∃ i j : ℤ, cpv c = latPt i j
  bd : ∀ c ∈ cs, nsq (x + cpv c) ≤ 4 ^ 2
  cmp : ∀ y ∈ Core ∩ Cone v1 v2, ∀ i j : ℤ, nsq (x + latPt i j) ≤ 2 * ip y (x + latPt i j) → ∃ c ∈ cs, cpv c = latPt i j

lemma Lst.sub {x : PQ} {v1 v2 : ℝ} {cs : List Cp} (h : Lst x v1 v2 cs) : KSet x ∩ Cone v1 v2 ⊆ KD (Cs x cs) ∩ Cone v1 v2 := by
  rintro y ⟨⟨hc, h1, h2, h3⟩, hy⟩
  refine ⟨⟨hc, h1, ?_, ?_⟩, hy⟩
  · rintro z ⟨c, hcs, rfl⟩
    obtain ⟨i, j, e⟩ := h.lat c hcs
    rw [e]; exact h2 i j
  · simp only [W, Set.mem_ofPred_eq, not_forall, not_lt] at h3
    obtain ⟨i, j, hij⟩ := h3
    obtain ⟨c, hcs, e⟩ := h.cmp y ⟨hc, hy⟩ i j hij
    exact ⟨x + cpv c, ⟨c, hcs, rfl⟩, by rw [e]; exact hij⟩

lemma Lst.SK_le {x : PQ} {v1 v2 : ℝ} {cs : List Cp} (h : Lst x v1 v2 cs) : SK v1 v2 x ≤ volume.real (KD (Cs x cs) ∩ Cone v1 v2) :=
  measureReal_mono h.sub (ne_top_of_le_ne_top (volume_KD_ne _) (measure_mono inter_subset_left))

/-- the direction numbers as reals -/
def vr (V : ℕ) : ℝ := (V : ℝ) / 1536
lemma dV_eq (V : ℕ) : dV V = dir (vr V) := rfl

/-- the constants of a cell of directions -/
structure VOK (V1 V2 s1 s2 r1 r2 z1 z2 : ℕ) : Prop where
  lt : V1 < V2
  le : V2 ≤ 512
  hs1 : nsq (dV V1) ≤ ((s1 : ℝ) / 2 ^ 40) ^ 2
  hs2 : nsq (dV V2) ≤ ((s2 : ℝ) / 2 ^ 40) ^ 2
  hr1 : ((r1 : ℝ) / 2 ^ 40) ^ 2 * nsq (dV V1) ≤ 1
  hr2 : ((r2 : ℝ) / 2 ^ 40) ^ 2 * nsq (dV V2) ≤ 1
  hz : ZOK (vr V1) (vr V2) ((z1 : ℝ) / 2 ^ 40) ((z2 : ℝ) / 2 ^ 40)
  hz1 : (z1 : ℝ) / 2 ^ 40 ≤ 11 / 10
  hz2 : (z2 : ℝ) / 2 ^ 40 ≤ 11 / 10
  h12 : s1 ≤ s2
  hs : (s2 : ℝ) / 2 ^ 40 ≤ 2

lemma vr_nonneg (V : ℕ) : 0 ≤ vr V := by unfold vr; positivity
lemma vr_lt {V W : ℕ} (h : V < W) : vr V < vr W := by
  unfold vr; have : (V : ℝ) < W := by exact_mod_cast h
  linarith
lemma vr_le {V : ℕ} (h : V ≤ 512) : vr V ≤ 1 / 3 := by
  unfold vr; have : (V : ℝ) ≤ 512 := by exact_mod_cast h
  linarith
lemma nsq_dV_ge (V : ℕ) : 1 ≤ nsq (dV V) := by rw [dV_eq, nsq_dir']; nlinarith [sq_nonneg (vr V)]
lemma nsq_dV_le {V : ℕ} (h : V ≤ 512) : nsq (dV V) ≤ 4 / 3 := by
  rw [dV_eq, nsq_dir']; nlinarith [vr_le h, vr_nonneg V]

/-- the unit point of a ray of the sector lies in the core -/
lemma unit_core {v k : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1 / 3) (hk : 0 < k) (h : k ^ 2 * nsq (dir v) = 1) : ((k, k * v) : PQ) ∈ Core := by
  rw [nsq_dir'] at h
  refine ⟨mem_Hex_of (by positivity) (by simp only; nlinarith) (by simp only; nlinarith [sq_nonneg (k * v)]), ?_⟩
  simp only [nsq, cap]; nlinarith

lemma sub_cast_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  have := sub_cast_max a b
  change ((a - b : ℕ) : ℝ) = _ at this
  rw [this]; exact le_max_left _ _

variable {V1 V2 s1 s2 r1 r2 z1 z2 : ℕ}

lemma VOK.unit (h : VOK V1 V2 s1 s2 r1 r2 z1 z2) : ∃ k1 k2 : ℝ, 0 < k1 ∧ 0 < k2 ∧ k1 ^ 2 * nsq (dir (vr V1)) = 1 ∧ k2 ^ 2 * nsq (dir (vr V2)) = 1 ∧
    k1 ≤ (z1 : ℝ) / 2 ^ 40 ∧ k2 ≤ (z2 : ℝ) / 2 ^ 40 ∧ (r1 : ℝ) / 2 ^ 40 ≤ k1 ∧ (r2 : ℝ) / 2 ^ 40 ≤ k2 := by
  have n1 := nsq_dV_ge V1
  have n2 := nsq_dV_ge V2
  have hr1 := h.hr1
  have hr2 := h.hr2
  rw [dV_eq] at n1 n2 hr1 hr2
  have mk : ∀ n : ℝ, 1 ≤ n → 0 < 1 / √n ∧ (1 / √n) ^ 2 * n = 1 := fun n hn => by
    have : 0 < √n := Real.sqrt_pos.2 (by linarith)
    exact ⟨by positivity, by rw [div_pow, Real.sq_sqrt (by linarith)]; field_simp⟩
  obtain ⟨p1, e1⟩ := mk _ n1
  obtain ⟨p2, e2⟩ := mk _ n2
  have le_of : ∀ {r k n : ℝ}, 0 ≤ r → 0 < k → 1 ≤ n → r ^ 2 * n ≤ 1 → k ^ 2 * n = 1 → r ≤ k := by
    intro r k n h0 hk hn a b
    refine le_of_sq_le_sq ?_ hk.le
    exact le_of_mul_le_mul_right (a.trans b.ge) (by linarith)
  refine ⟨_, _, p1, p2, e1, e2, ?_, ?_, le_of (by positivity) p1 n1 hr1 e1, le_of (by positivity) p2 n2 hr2 e2⟩
  · have hc := unit_core (vr_nonneg _) (vr_le (h.lt.le.trans h.le)) p1 e1
    have := h.hz.2.2 _ 0 p1.le le_rfl (by rw [L_apply]; simpa using hc)
    have h3 := this.2.2
    simp only [zero_mul, add_zero] at h3
    exact le_of_mul_le_mul_right h3 h.hz.2.1
  · have hc := unit_core (vr_nonneg _) (vr_le h.le) p2 e2
    have := h.hz.2.2 0 _ le_rfl p2.le (by rw [L_apply]; simpa using hc)
    have h3 := this.2.2
    simp only [zero_mul, zero_add] at h3
    rw [mul_comm] at h3
    exact le_of_mul_le_mul_left h3 h.hz.1

/-- disc leaf -/
lemma leafD {x : PQ} {cs : List Cp} (h : VOK V1 V2 s1 s2 r1 r2 z1 z2) (hl : Lst x (vr V1) (vr V2) cs) :
    SK (vr V1) (vr V2) x ≤ (vr V2 - vr V1) / 2 * (((z1 * z2 - r1 * r2 : ℕ) : ℝ) / 2 ^ 80) := by
  obtain ⟨k1, k2, p1, p2, e1, e2, l1, l2, q1, q2⟩ := h.unit
  refine hl.SK_le.trans ((cellK_unit (vr_lt h.lt) h.hz e1 e2 p1 p2 l1 l2).trans ?_)
  have hv := vr_lt h.lt
  have a := sub_cast_ge (z1 * z2) (r1 * r2)
  have b : (r1 : ℝ) / 2 ^ 40 * (r2 / 2 ^ 40) ≤ k1 * k2 := mul_le_mul q1 q2 (by positivity) p1.le
  have c : (z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - k1 * k2 ≤ ((z1 * z2 - r1 * r2 : ℕ) : ℝ) / 2 ^ 80 := by
    rw [le_div_iff₀ (by positivity)]
    push_cast at a
    have : (r1 : ℝ) * r2 ≤ k1 * k2 * 2 ^ 80 := by
      calc (r1 : ℝ) * r2 = r1 / 2 ^ 40 * (r2 / 2 ^ 40) * 2 ^ 80 := by ring
        _ ≤ _ := by gcongr
    calc _ = (z1 : ℝ) * z2 - k1 * k2 * 2 ^ 80 := by ring
      _ ≤ (z1 : ℝ) * z2 - r1 * r2 := by linarith
      _ ≤ _ := a
  calc _ = (vr V2 - vr V1) / 2 * ((z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - k1 * k2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left c (by linarith)

/-- `x` lies in the box of rotations and radii around the centre `(P, Q)` -/
structure InBox (P Q hu hw qd : ℕ) (x : PQ) : Prop where
  ex : ∃ u w δ : ℝ, Dec (xr P Q) u w δ x ∧ 0 ≤ δ ∧ δ ≤ 2 ^ (-(33 : ℤ)) ∧ |u| ≤ hu / 2 ^ 40 ∧ |w| ≤ hw / 2 ^ 40
  hq : nsq (xr P Q) * (3 * ((hu : ℝ) / 2 ^ 40) ^ 2 + ((hw : ℝ) / 2 ^ 40) ^ 2) ≤ qd / 2 ^ 89

variable {P Q hu hw qd a b N T1 T2 W1 W2 L1 L2 L V m : ℕ} {x : PQ}

lemma near_leaf (hb : InBox P Q hu hw qd x) (hN : (N : ℝ) = nsq (xr P Q + xr a b) * 2 ^ 80)
    (hT : (T1 : ℝ) - T2 = ip (xr P Q + xr a b) (Jv (xr P Q)) * 2 ^ 80) (hW : (W1 : ℝ) - W2 = ip (xr P Q + xr a b) (xr P Q) * 2 ^ 80)
    (hL : (L : ℝ) = max (ip (dV V) (xr P Q + xr a b)) 0 * 2 ^ 49) (hV : V ≤ 512) (hm : (m : ℝ) / 2 ^ 40 ≤ 11 / 10)
    (hbd : nsq (x + xr a b) ≤ 4 ^ 2) (h : nearB P Q hu hw qd N T1 T2 W1 W2 L V m = true) :
    nsq (x + xr a b) + 2 ^ (-(29 : ℤ)) ≤ 2 * (m / 2 ^ 40) * ip (dV V) (x + xr a b) := by
  obtain ⟨u, w, δ, hd, h0, h1, hu', hw'⟩ := hb.ex
  refine near_real hd h0 h1 hbd (nsq_dV_le hV) (by positivity) hm hu' hw' ?_
  have := nearB_real hN hT hW hL h
  have := hb.hq
  unfold GG at *
  linarith

lemma far_leaf {Lm : ℕ} (hb : InBox P Q hu hw qd x) (hN : (N : ℝ) = nsq (xr P Q + xr a b) * 2 ^ 80)
    (hT : (T1 : ℝ) - T2 = ip (xr P Q + xr a b) (Jv (xr P Q)) * 2 ^ 80) (hW : (W1 : ℝ) - W2 = ip (xr P Q + xr a b) (xr P Q) * 2 ^ 80)
    (hL : (L : ℝ) - Lm = ip (dV V) (xr P Q + xr a b) * 2 ^ 49) (hV : V ≤ 512) (hm : (m : ℝ) / 2 ^ 40 ≤ 11 / 10)
    (hbd : nsq (x + xr a b) ≤ 4 ^ 2) (h : farB P Q hu hw N T1 T2 W1 W2 L Lm V m = true) :
    2 * (m / 2 ^ 40) * ip (dV V) (x + xr a b) + 2 ^ (-(29 : ℤ)) ≤ nsq (x + xr a b) := by
  obtain ⟨u, w, δ, hd, h0, h1, hu', hw'⟩ := hb.ex
  refine far_real hd h0 h1 hbd (nsq_dV_le hV) (by positivity) hm hu' hw' ?_
  have := farB_real hN hT hW hL h
  unfold GG at *
  linarith

private lemma auxZ {r V : ℕ} {z : PQ} (hr : ((r : ℝ) / 2 ^ 40) ^ 2 * nsq (dV V) ≤ 1) (n : nsq z + 2 ^ (-(29 : ℤ)) ≤ 2 * (r / 2 ^ 40) * ip (dV V) z) :
    √(nsq (dV V)) * nsq z < 2 * ip (dV V) z := by
  have hn := PartA1.nsq_nonneg z
  have hp : (0 : ℝ) < 2 ^ (-(29 : ℤ)) := by positivity
  have hr0 : (0 : ℝ) ≤ r / 2 ^ 40 := by positivity
  have hi : 0 < ip (dV V) z := by
    by_contra hh
    nlinarith [mul_nonneg hr0 (neg_nonneg.2 (not_lt.1 hh))]
  have hs : √(nsq (dV V)) * (r / 2 ^ 40) ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, Real.sq_sqrt (PartA1.nsq_nonneg _)]; linarith
  have hsp : 0 < √(nsq (dV V)) := Real.sqrt_pos.2 (by linarith [nsq_dV_ge V])
  calc √(nsq (dV V)) * nsq z < √(nsq (dV V)) * (2 * (r / 2 ^ 40) * ip (dV V) z) := by
        refine mul_lt_mul_of_pos_left ?_ hsp; linarith
    _ = (√(nsq (dV V)) * (r / 2 ^ 40)) * (2 * ip (dV V) z) := by ring
    _ ≤ 1 * (2 * ip (dV V) z) := by gcongr
    _ = _ := one_mul _

/-- zero leaf -/
lemma leafZ {cs : List Cp} {c : Cp} (h : VOK V1 V2 s1 s2 r1 r2 z1 z2) (hl : Lst x (vr V1) (vr V2) cs) (hc : c ∈ cs)
    (n1 : nsq (x + cpv c) + 2 ^ (-(29 : ℤ)) ≤ 2 * (r1 / 2 ^ 40) * ip (dV V1) (x + cpv c))
    (n2 : nsq (x + cpv c) + 2 ^ (-(29 : ℤ)) ≤ 2 * (r2 / 2 ^ 40) * ip (dV V2) (x + cpv c)) : SK (vr V1) (vr V2) x ≤ 0 := by
  refine hl.SK_le.trans (le_of_eq (cellK_zero (vr_lt h.lt) ⟨c, hc, rfl⟩ ?_ ?_))
  all_goals rw [← dV_eq]
  · exact auxZ h.hr1 n1
  · exact auxZ h.hr2 n2
/-- a copy that is far on both rays does not reach the core in the cone -/
lemma far_out {v1 v2 k1 k2 : ℝ} (hv : v1 < v2) (hz : ZOK v1 v2 k1 k2) {z : PQ} {ε : ℝ} (hε : 0 < ε) (n1 : 2 * k1 * ip (dir v1) z + ε ≤ nsq z)
    (n2 : 2 * k2 * ip (dir v2) z + ε ≤ nsq z) {y : PQ} (hy : y ∈ Core ∩ Cone v1 v2) : 2 * ip y z < nsq z := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := (mem_Cone_iff hv y).1 hy.2
  have hs := hz.2.2 a b ha hb hy.1
  have h1 := (sc_iff hz.1 hz.2.1 _ _).1 hs.2.2
  rw [ip_L]
  have hn := PartA1.nsq_nonneg z
  have p1 := hz.1
  have p2 := hz.2.1
  rcases hn.eq_or_lt with h0 | hpos
  · have i1 : ip (dir v1) z < 0 := by by_contra hh; nlinarith [mul_nonneg p1.le (not_lt.1 hh)]
    have i2 : ip (dir v2) z < 0 := by by_contra hh; nlinarith [mul_nonneg p2.le (not_lt.1 hh)]
    rw [← h0]
    rcases ha.eq_or_lt with rfl | ha'
    · nlinarith
    · nlinarith
  have e : 2 * (a * ip (dir v1) z + b * ip (dir v2) z) = a / k1 * (2 * k1 * ip (dir v1) z) + b / k2 * (2 * k2 * ip (dir v2) z) := by
    field_simp
  have q1 : 0 ≤ a / k1 := by positivity
  have q2 : 0 ≤ b / k2 := by positivity
  rw [e]
  have t1 := mul_le_mul_of_nonneg_left (show 2 * k1 * ip (dir v1) z ≤ nsq z - ε by linarith) q1
  have t2 := mul_le_mul_of_nonneg_left (show 2 * k2 * ip (dir v2) z ≤ nsq z - ε by linarith) q2
  have hq : 0 < a / k1 + b / k2 := by
    rcases ha.eq_or_lt with rfl | ha'
    · have : 0 < b := by linarith
      positivity
    · positivity
  nlinarith

lemma Lst.drop {v1 v2 k1 k2 : ℝ} {c : Cp} {cs : List Cp} (h : Lst x v1 v2 (c :: cs)) (hv : v1 < v2) (hz : ZOK v1 v2 k1 k2)
    (n1 : 2 * k1 * ip (dir v1) (x + cpv c) + 2 ^ (-(29 : ℤ)) ≤ nsq (x + cpv c))
    (n2 : 2 * k2 * ip (dir v2) (x + cpv c) + 2 ^ (-(29 : ℤ)) ≤ nsq (x + cpv c)) : Lst x v1 v2 cs := by
  refine ⟨fun d hd => h.lat d (.tail _ hd), fun d hd => h.bd d (.tail _ hd), fun y hy i j hij => ?_⟩
  obtain ⟨d, hd, e⟩ := h.cmp y hy i j hij
  rcases List.mem_cons.1 hd with rfl | hd
  · have := far_out hv hz (by positivity) n1 n2 hy
    rw [e] at this; linarith
  · exact ⟨d, hd, e⟩

lemma Lst.cone {v1 v2 w1 w2 : ℝ} {cs : List Cp} (h : Lst x v1 v2 cs) (h1 : v1 ≤ w1) (h2 : w2 ≤ v2) : Lst x w1 w2 cs := by
  refine ⟨h.lat, h.bd, fun y hy => h.cmp y ⟨hy.1, hy.2.1, ?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right h1 hy.2.1.le).trans hy.2.2.1
  · exact hy.2.2.2.trans (mul_le_mul_of_nonneg_right h2 hy.2.1.le)

lemma Lst.perm {v1 v2 : ℝ} {cs ds : List Cp} (h : Lst x v1 v2 cs) (hm : ∀ c, c ∈ ds ↔ c ∈ cs) : Lst x v1 v2 ds :=
  ⟨fun c hc => h.lat c ((hm c).1 hc), fun c hc => h.bd c ((hm c).1 hc), fun y hy i j hij => by
    obtain ⟨c, hc, e⟩ := h.cmp y hy i j hij; exact ⟨c, (hm c).2 hc, e⟩⟩

/-! ### The chord leaf -/

lemma nmin_eq (a b : ℕ) : nmin a b = min a b := by
  unfold nmin; rw [ifn]; simp only [Nat.ble_eq]; split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (not_le.1 h).le).symm

private lemma auxC {V L N T1 T2 W1 W2 k : ℕ} {c : Cp} {cs : List Cp} (hV : V ≤ 512) (hb : InBox P Q hu hw qd x) (hbd : nsq (x + cpv c) ≤ 4 ^ 2)
    (hN : (N : ℝ) = nsq (xr P Q + xr c.a c.b) * 2 ^ 80)
    (hT : (T1 : ℝ) - T2 = ip (xr P Q + xr c.a c.b) (Jv (xr P Q)) * 2 ^ 80) (hW : (W1 : ℝ) - W2 = ip (xr P Q + xr c.a c.b) (xr P Q) * 2 ^ 80)
    (hL : (L : ℝ) = max (ip (dV V) (xr P Q + xr c.a c.b)) 0 * 2 ^ 49) (hk : k ≤ mlow P Q hu hw N T1 T2 W1 W2 L V)
    (hk' : (k : ℝ) / 2 ^ 40 ≤ 11 / 10) (hs : Safe (Cs x cs) (vr V) ((k : ℝ) / 2 ^ 40)) : Safe (Cs x (c :: cs)) (vr V) ((k : ℝ) / 2 ^ 40) := by
  have key : k = 0 ∨ 2 * ((k : ℝ) / 2 ^ 40) * ip (dV V) (x + cpv c) + 2 ^ (-(29 : ℤ)) ≤ nsq (x + cpv c) := by
    have hM := mlow_real' (hu := hu) (hw := hw) hN hT hW hL
    generalize mlow P Q hu hw N T1 T2 W1 W2 L V = M at hM hk
    rcases hM with h | ⟨m0, Δ, b1, b2, b3, b4⟩
    · left; rw [h] at hk; exact Nat.le_zero.1 hk
    right
    obtain ⟨u, w, δ, hd, h0, h1, hu', hw'⟩ := hb.ex
    have hk2 : (k : ℝ) / 2 ^ 40 ≤ m0 - Δ := by
      refine le_trans ?_ b1
      have : (k : ℝ) ≤ M := by exact_mod_cast hk
      exact div_le_div_of_nonneg_right this (by positivity)
    unfold GG at b4
    have hbd' : nsq (x + xr c.a c.b) ≤ 4 ^ 2 := hbd
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / 2 ^ 40 := by positivity
    change 2 * ((k : ℝ) / 2 ^ 40) * ip (dV V) (x + xr c.a c.b) + 2 ^ (-(29 : ℤ)) ≤ nsq (x + xr c.a c.b)
    have hy := nsq_dV_le hV
    clear hk hN hT hW hL hs hbd
    generalize (k : ℝ) / 2 ^ 40 = K at *
    generalize (hu : ℝ) / 2 ^ 40 = HU at *
    generalize (hw : ℝ) / 2 ^ 40 = HW at *
    generalize xr P Q = x0 at *
    generalize xr c.a c.b = l at *
    generalize dV V = y at *
    exact mlow_real hd h0 h1 hbd' hy hu' hw' hk0 hk' hk2 b2 b3 b4
  have hp : (0 : ℝ) < 2 ^ (-(29 : ℤ)) := by positivity
  constructor
  · rintro z ⟨d, hd, rfl⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · rcases key with rfl | h
      · simpa using PartA1.nsq_nonneg _
      · rw [← dV_eq]; linarith
    · exact hs.1 _ ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, e⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · rcases key with rfl | h
      · simp
      · rw [← e] at h; simp [nsq, ip] at h; norm_num at h
    · exact hs.2 ⟨d, hd, e⟩

/-- the fold of `vC` -/
lemma vC_spec (hV1 : V1 ≤ 512) (hV2 : V2 ≤ 512) (hb : InBox P Q hu hw qd x) (cs : List Cp) (hbd : ∀ c ∈ cs, nsq (x + cpv c) ≤ 4 ^ 2) :
    ∀ m1 m2 : ℕ, (m1 : ℝ) / 2 ^ 40 ≤ 11 / 10 → (m2 : ℝ) / 2 ^ 40 ≤ 11 / 10 → ∃ k1 k2 : ℕ, k1 ≤ m1 ∧ k2 ≤ m2 ∧
      vC P Q hu hw V1 V2 z1 z2 cs m1 m2 = z1 * z2 - k1 * k2 ∧ Safe (Cs x cs) (vr V1) ((k1 : ℝ) / 2 ^ 40) ∧ Safe (Cs x cs) (vr V2) ((k2 : ℝ) / 2 ^ 40) := by
  induction cs with
  | nil =>
    intro m1 m2 _ _
    have h : ∀ v k : ℝ, Safe (Cs x []) v k := fun v k => ⟨fun z hz => by simp [Cs] at hz, fun hz => by simp [Cs] at hz⟩
    exact ⟨m1, m2, le_rfl, le_rfl, rfl, h _ _, h _ _⟩
  | cons c cs ih =>
    intro m1 m2 h1 h2
    obtain ⟨N, T1, T2, W1, W2, L1, L2, e, hq⟩ := cq_spec P Q V1 V2 c.a c.b (fun N T1 T2 W1 W2 L1 L2 =>
      vC P Q hu hw V1 V2 z1 z2 cs (nmin m1 (mlow P Q hu hw N T1 T2 W1 W2 L1 V1)) (nmin m2 (mlow P Q hu hw N T1 T2 W1 W2 L2 V2)))
    have e0 : vC P Q hu hw V1 V2 z1 z2 (c :: cs) m1 m2 = cq P Q V1 V2 c.a c.b (fun N T1 T2 W1 W2 L1 L2 =>
      vC P Q hu hw V1 V2 z1 z2 cs (nmin m1 (mlow P Q hu hw N T1 T2 W1 W2 L1 V1)) (nmin m2 (mlow P Q hu hw N T1 T2 W1 W2 L2 V2))) := rfl
    rw [e0, e, nmin_eq, nmin_eq]
    have l1 : ((min m1 (mlow P Q hu hw N T1 T2 W1 W2 L1 V1) : ℕ) : ℝ) / 2 ^ 40 ≤ 11 / 10 := by
      refine le_trans ?_ h1; gcongr; exact min_le_left _ _
    have l2 : ((min m2 (mlow P Q hu hw N T1 T2 W1 W2 L2 V2) : ℕ) : ℝ) / 2 ^ 40 ≤ 11 / 10 := by
      refine le_trans ?_ h2; gcongr; exact min_le_left _ _
    obtain ⟨k1, k2, a1, a2, a3, a4, a5⟩ := ih (fun d hd => hbd d (.tail _ hd)) _ _ l1 l2
    refine ⟨k1, k2, a1.trans (min_le_left _ _), a2.trans (min_le_left _ _), a3, ?_, ?_⟩
    · exact auxC hV1 hb (hbd c (.head _)) hq.N hq.T hq.W hq.L1 (a1.trans (min_le_right _ _))
        (le_trans (by gcongr) (l1)) a4
    · exact auxC hV2 hb (hbd c (.head _)) hq.N hq.T hq.W hq.L2 (a2.trans (min_le_right _ _))
        (le_trans (by gcongr) (l2)) a5
/-- chord leaf -/
lemma leafC {cs : List Cp} (h : VOK V1 V2 s1 s2 r1 r2 z1 z2) (hl : Lst x (vr V1) (vr V2) cs) (hb : InBox P Q hu hw qd x) :
    SK (vr V1) (vr V2) x ≤ (vr V2 - vr V1) / 2 * ((vC P Q hu hw V1 V2 z1 z2 cs z1 z2 : ℝ) / 2 ^ 80) := by
  obtain ⟨k1, k2, a1, a2, a3, a4, a5⟩ := vC_spec (z1 := z1) (z2 := z2) (h.lt.le.trans h.le) h.le hb cs hl.bd z1 z2 h.hz1 h.hz2
  refine hl.SK_le.trans ((cellK_safe (vr_lt h.lt) h.hz a4 a5 (by positivity) (by positivity) (by gcongr) (by gcongr)).trans ?_)
  have hv := vr_lt h.lt
  have a := sub_cast_ge (z1 * z2) (k1 * k2)
  rw [a3]
  push_cast at a
  have c : (z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - k1 / 2 ^ 40 * (k2 / 2 ^ 40) ≤ ((z1 * z2 - k1 * k2 : ℕ) : ℝ) / 2 ^ 80 := by
    rw [le_div_iff₀ (by positivity)]
    calc _ = (z1 : ℝ) * z2 - k1 * k2 := by ring
      _ ≤ _ := a
  calc _ = (vr V2 - vr V1) / 2 * ((z1 : ℝ) / 2 ^ 40 * (z2 / 2 ^ 40) - k1 / 2 ^ 40 * (k2 / 2 ^ 40)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left c (by linarith)

end
end SigmaFourteen.PartD
