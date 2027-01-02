import Solutions.Sigma15R.OneItf
import Solutions.Sigma15R.OneNd
import Solutions.Sigma15R.OneSemC
import Solutions.Sigma15R.TriV
/-! # One far partner: assembly of the interval bounds to bounds of the two functions

`recG_ok`, `boxG_ok`: the recursion over the intervals and the sum over the twelve frames, for any sound interval program. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open MeasureTheory SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen I64 Finset

/-! ### Corner values -/
theorem add?_z {x y r : I64 1152921504606846976} (h : add? x y = some r) : r.z = x.z + y.z := by
  unfold add? at h
  have := z_cut? h
  unfold z; rw [this]; exact add_ok x y (by norm_num)
theorem R4.add_z {x y r : R4} (h : x.add y = some r) :
    r.va.z = x.va.z + y.va.z ∧ r.vb.z = x.vb.z + y.vb.z ∧ r.vc.z = x.vc.z + y.vc.z ∧ r.vd.z = x.vd.z + y.vd.z := by
  unfold R4.add at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := h
  exact ⟨add?_z ha, add?_z hb, add?_z hc, add?_z hd⟩
theorem bilR_add {b : Bx} {p q r : R4} (h : p.add q = some r) (x : PQ) : bilR b r x = bilR b p x + bilR b q x := by
  obtain ⟨h1, h2, h3, h4⟩ := R4.add_z h
  unfold bilR bil; rw [h1, h2, h3, h4]; push_cast; ring
theorem bilR_zero (b : Bx) (x : PQ) : bilR b .zero x = 0 := by
  have e : (c 0 1152921504606846976 (by decide)).z = 0 := rfl
  unfold bilR R4.zero bil; simp only [e]; simp

/-! ### The recursion -/
section rec
variable {T : Array (Option Nd)} {iv : IvProg} {Φ : PQ → ℝ → ℝ} {Sc : ℝ} {Ω : Set PQ} {Pm : ℕ → ℤ → ℤ → UInt8 → Prop} {b : Bx}

/-- the recursion, with the interval `id = 2^lev + i` of length `2^f`, `lev + f = 10` -/
theorem recG_ok' (hT : heapOK T) (hiv : IvSound Φ Sc Ω Pm iv b)
    (hPm : ∀ k (j0 j1 j0' j1' : ℤ) m, Pm k j0 j1 m → j0 ≤ j0' → j1' ≤ j1 → Pm k j0' j1' m)
    (hΦ : ∀ x ∈ Ω, ∀ k < 12, IntervalIntegrable (Φ (gF k x)) volume 0 (1 / 3)) {k : ℕ} (hk : k < 12) :
    ∀ (f lev i : ℕ) (m : UInt8) (r : R4), lev + f = 10 → i < 2 ^ lev → Pm k ((i * 2 ^ f : ℕ) : ℤ) (((i + 1) * 2 ^ f : ℕ) : ℤ) m →
      recG iv T (frm k) b f (2 ^ lev + i) m = some r → ∀ x ∈ Ω, ∫ t in (((i * 2 ^ f : ℕ) : ℝ) / 3072)..((((i + 1) * 2 ^ f : ℕ) : ℝ) / 3072), Φ (gF k x) t ≤ bilR b r x / Sc := by
  intro f
  induction f with
  | zero =>
    intro lev i m r hl hi hm h x hx
    have hid : 2 ^ lev + i < 2048 := by have : lev = 10 := by omega
                                        subst this; omega
    have pl : 1 ≤ 2 ^ lev := Nat.one_le_two_pow
    obtain ⟨n, hn, ok, e0, e1⟩ := hT (2 ^ lev + i) (by omega) hid
    have lg : Nat.log2 (2 ^ lev + i) = lev := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by rw [pow_succ]; omega⟩
    rw [lg, Nat.add_sub_cancel_left, show 10 - lev = 0 by omega] at e0 e1
    rw [recG, hn] at h
    dsimp only at h
    rw [← e0, ← e1] at hm
    have key := hiv k hk n (10 - 0) m
    split at h
    · cases h
    · rename_i r' hr
      obtain rfl := Option.some.inj h
      have := (key _ ok hm hr).1 _ rfl x hx
      rw [e0, e1, Int.cast_natCast, Int.cast_natCast] at this; exact this
    · cases h
  | succ f ih =>
    intro lev i m r hl hi hm h x hx
    have pl : 1 ≤ 2 ^ lev := Nat.one_le_two_pow
    have hid : 2 ^ lev + i < 2048 := by
      have : 2 ^ (lev + 1) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at this; omega
    obtain ⟨n, hn, ok, e0, e1⟩ := hT (2 ^ lev + i) (by omega) hid
    have lg : Nat.log2 (2 ^ lev + i) = lev := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by rw [pow_succ]; omega⟩
    rw [lg, Nat.add_sub_cancel_left, show 10 - lev = f + 1 by omega] at e0 e1
    rw [recG, hn] at h
    dsimp only at h
    rw [← e0, ← e1] at hm
    have key := hiv k hk n (10 - (f + 1)) m
    split at h
    · cases h
    · rename_i r' hr
      obtain rfl := Option.some.inj h
      have := (key _ ok hm hr).1 _ rfl x hx
      rw [e0, e1, Int.cast_natCast, Int.cast_natCast] at this; exact this
    · rename_i m' hr
      have hm' := (key _ ok hm hr).2 _ rfl
      rw [e0, e1] at hm'
      split at h
      · cases h
      · rename_i p hp
        split at h
        · cases h
        · rename_i q hq
          have a0 : (2 * i) * 2 ^ f = i * 2 ^ (f + 1) := by ring
          have a1 : (2 * i + 1 + 1) * 2 ^ f = (i + 1) * 2 ^ (f + 1) := by ring
          have c1 : (2 * i) * 2 ^ f ≤ (2 * i + 1) * 2 ^ f := Nat.mul_le_mul_right _ (by omega)
          have c2 : (2 * i + 1) * 2 ^ f ≤ (2 * i + 1 + 1) * 2 ^ f := Nat.mul_le_mul_right _ (by omega)
          rw [show 2 * (2 ^ lev + i) = 2 ^ (lev + 1) + 2 * i by ring] at hp
          rw [show 2 * (2 ^ lev + i) + 1 = 2 ^ (lev + 1) + (2 * i + 1) by ring] at hq
          rw [← a0, ← a1] at hm' ⊢
          have hp' := ih (lev + 1) (2 * i) m' p (by omega) (by rw [pow_succ]; omega) (hPm _ _ _ _ _ _ hm' le_rfl (by exact_mod_cast c2)) hp x hx
          have hq' := ih (lev + 1) (2 * i + 1) m' q (by omega) (by rw [pow_succ]; omega) (hPm _ _ _ _ _ _ hm' (by exact_mod_cast c1) le_rfl) hq x hx
          have top : (2 * i + 1 + 1) * 2 ^ f ≤ 1024 := by
            have : (2 * i + 1 + 1) * 2 ^ f ≤ 2 ^ (lev + 1) * 2 ^ f := Nat.mul_le_mul_right _ (by rw [pow_succ]; omega)
            rw [← pow_add, show lev + 1 + f = 10 by omega] at this; exact this
          have c1' : (((2 * i) * 2 ^ f : ℕ) : ℝ) ≤ ((2 * i + 1) * 2 ^ f : ℕ) := by exact_mod_cast c1
          have c2' : (((2 * i + 1) * 2 ^ f : ℕ) : ℝ) ≤ ((2 * i + 1 + 1) * 2 ^ f : ℕ) := by exact_mod_cast c2
          have top' : (((2 * i + 1 + 1) * 2 ^ f : ℕ) : ℝ) ≤ 1024 := by exact_mod_cast top
          have bot : (0 : ℝ) ≤ ((2 * i) * 2 ^ f : ℕ) := Nat.cast_nonneg _
          generalize (((2 * i) * 2 ^ f : ℕ) : ℝ) = A at *
          generalize (((2 * i + 1) * 2 ^ f : ℕ) : ℝ) = B at *
          generalize (((2 * i + 1 + 1) * 2 ^ f : ℕ) : ℝ) = C at *
          have ii : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1024 → IntervalIntegrable (Φ (gF k x)) volume (u / 3072) (v / 3072) := fun u v h0 h1 h2 =>
            (hΦ x hx k hk).mono_set (by
              rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by norm_num)]
              exact Set.Icc_subset_Icc (by positivity) (by linarith))
          rw [← intervalIntegral.integral_add_adjacent_intervals (ii A B bot c1' (by linarith)) (ii B C (by linarith) c2' top'), bilR_add h x, add_div]
          exact add_le_add hp' hq'

theorem recG_ok (hT : heapOK T) (hiv : IvSound Φ Sc Ω Pm iv b)
    (hPm : ∀ k (j0 j1 j0' j1' : ℤ) m, Pm k j0 j1 m → j0 ≤ j0' → j1' ≤ j1 → Pm k j0' j1' m)
    (hΦ : ∀ x ∈ Ω, ∀ k < 12, IntervalIntegrable (Φ (gF k x)) volume 0 (1 / 3)) {k : ℕ} (hk : k < 12)
    {f id : ℕ} {m : UInt8} {r : R4} (hf : f ≤ 10) (h1 : 2 ^ (10 - f) ≤ id) (h2 : id < 2 ^ (11 - f))
    (hm : Pm k (((id - 2 ^ (10 - f)) * 2 ^ f : ℕ) : ℤ) (((id - 2 ^ (10 - f) + 1) * 2 ^ f : ℕ) : ℤ) m) (h : recG iv T (frm k) b f id m = some r) :
    ∀ x ∈ Ω, ∫ t in ((((id - 2 ^ (10 - f)) * 2 ^ f : ℕ) : ℝ) / 3072)..((((id - 2 ^ (10 - f) + 1) * 2 ^ f : ℕ) : ℝ) / 3072), Φ (gF k x) t ≤ bilR b r x / Sc := by
  refine recG_ok' hT hiv hPm hΦ hk f (10 - f) (id - 2 ^ (10 - f)) m r (by omega) ?_ hm (by rwa [Nat.add_sub_cancel' h1])
  rw [show 11 - f = 10 - f + 1 by omega, pow_succ] at h2; omega

theorem sumF_ok {g : Fr → Option R4} {I : ℕ → ℝ} {x : PQ} : ∀ (ks : List ℕ) (r0 r : R4), (∀ k ∈ ks, ∀ r', g (frm k) = some r' → I k ≤ bilR b r' x / Sc) →
    sumF g (ks.map frm) r0 = some r → bilR b r0 x / Sc + (ks.map I).sum ≤ bilR b r x / Sc
  | [], r0, r, _, h => by obtain rfl := Option.some.inj h; simp
  | k :: ks, r0, r, hg, h => by
    rw [List.map_cons, sumF] at h
    split at h
    · cases h
    · rename_i p hp
      split at h
      · cases h
      · rename_i q hq
        have a := hg k (by simp) p hp
        have b := sumF_ok ks q r (fun k hk => hg k (List.mem_cons_of_mem _ hk)) h
        rw [bilR_add hq x, add_div] at b
        rw [List.map_cons, List.sum_cons]; linarith

theorem frs_list : frs.toList = (List.range 12).map frm := rfl

theorem boxG_ok (hT : heapOK T) (hiv : IvSound Φ Sc Ω Pm iv b)
    (hPm : ∀ k (j0 j1 j0' j1' : ℤ) m, Pm k j0 j1 m → j0 ≤ j0' → j1' ≤ j1 → Pm k j0' j1' m)
    (hΦ : ∀ x ∈ Ω, ∀ k < 12, IntervalIntegrable (Φ (gF k x)) volume 0 (1 / 3)) (h0 : ∀ k < 12, Pm k 0 1024 127)
    {r : R4} (h : boxG iv T b = some r) : ∀ x ∈ Ω, ∑ k ∈ range 12, ∫ t in (0 : ℝ)..(1 / 3), Φ (gF k x) t ≤ bilR b r x / Sc := by
  intro x hx
  unfold boxG at h; rw [frs_list] at h
  have := sumF_ok (b := b) (Sc := Sc) (I := fun k => ∫ t in (0 : ℝ)..(1 / 3), Φ (gF k x) t) (x := x) (List.range 12) .zero r (fun k hk r' hr => by
    have hk := List.mem_range.1 hk
    have := recG_ok hT hiv hPm hΦ hk (f := 10) (id := 1) (by norm_num) (by norm_num) (by norm_num) (by simpa using h0 k hk) hr x hx
    norm_num at this ⊢; exact this) h
  rw [bilR_zero, zero_div, zero_add] at this
  have e : ∀ I : ℕ → ℝ, ∑ k ∈ range 12, I k = ((List.range 12).map I).sum := fun I => rfl
  rw [e]; exact this
end rec

/-! ### The predicates of the masks -/
theorem PmS_mono (Ω : Set PQ) : ∀ k (j0 j1 j0' j1' : ℤ) m, PmS Ω k j0 j1 m → j0 ≤ j0' → j1' ≤ j1 → PmS Ω k j0' j1' m := by
  intro k j0 j1 j0' j1' m h h0 h1 x hx t t0 t1
  have h0' : (j0 : ℝ) ≤ j0' := by exact_mod_cast h0
  have h1' : (j1' : ℝ) ≤ j1 := by exact_mod_cast h1
  exact h x hx t (le_trans (by linarith) t0) (t1.trans (by linarith))
theorem PmS_all (Ω : Set PQ) (k : ℕ) (j0 j1 : ℤ) : PmS Ω k j0 j1 127 := by
  intro x _ t _ _ j hj h
  exact absurd h ((by decide : ∀ j < 7, (127 : UInt8) &&& bitJ j ≠ 0) j hj)
theorem PmT_mono : ∀ k (j0 j1 j0' j1' : ℤ) m, PmT k j0 j1 m → j0 ≤ j0' → j1' ≤ j1 → PmT k j0' j1' m := fun _ _ _ _ _ _ _ _ _ => trivial
theorem PmT_all (k : ℕ) (j0 j1 : ℤ) : PmT k j0 j1 127 := trivial

/-! ### The functions -/
theorem FF_frames (p q : ℕ → ℝ) (x : PQ) : FF p q x = κ * ∑ k ∈ range 12, ∫ t in (0 : ℝ)..(1 / 3), Gd p q (gF k x) t := by
  rw [FF_dir, sum_add_distrib, show 12 = 6 + 6 from rfl, sum_range_add]
  congr 2

/-- a sound program for the density bounds the function -/
theorem FF_le_of_iv {p q : ℕ → ℝ} {Sc D : ℝ} (hSc : 0 < Sc) (hD : 0 < D) {Ω : Set PQ} {Pm : ℕ → ℤ → ℤ → UInt8 → Prop} {iv : IvProg} {b : Bx}
    (hiv : IvSound (Gd p q) Sc Ω Pm iv b) (hPm : ∀ k (j0 j1 j0' j1' : ℤ) m, Pm k j0 j1 m → j0 ≤ j0' → j1' ≤ j1 → Pm k j0' j1' m) (h0 : ∀ k < 12, Pm k 0 1024 127)
    {r : R4} (h : boxG iv mkTab b = some r) {x : PQ} (hx : x ∈ Ω) : FF p q x / D ≤ κ * bilR b r x / (D * Sc) := by
  have := boxG_ok mkTab_ok hiv hPm (fun x _ k _ => Gd_int p q (gF k x)) h0 h x hx
  rw [FF_frames, show κ * bilR b r x / (D * Sc) = κ * (bilR b r x / Sc) / D by field_simp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this κ_pos.le) hD.le

theorem coneG_cases {iv : I64 1024 → I64 1024 → IvProg} {T : Array (Option Nd)} {b : Bx} {k : ℕ} {r : R4} (h : coneG iv T b k = some r) :
    ∃ k0 k1 : I64 1024, k0.z = k ∧ k1.z = k + 1 ∧ boxG (iv k0 k1) T b = some r := by
  unfold coneG at h
  split at h
  · rename_i k0 k1 h0 h1
    exact ⟨k0, k1, z_ofI? h0, by rw [z_ofI? h1]; push_cast; rfl, h⟩
  · cases h

theorem boxOK_S (hS : ∀ b : Bx, b.x0.z < b.x1.z → b.y0.z < b.y1.z → IvSound (Gd pS qS) (12 * 2 ^ 34) (OmB b) (PmS (OmB b)) (fun n l V1 V2 U1 U2 b m => ival parS n l V1 V2 U1 U2 b m .init) b) :
    BoxOK FS (156 * 2 ^ 54) cvS := by
  intro b r h hx hy x h1 h2 h3
  have := FF_le_of_iv (D := 13 * 2 ^ 20) (by norm_num) (by norm_num) (hS b hx hy) (PmS_mono _) (fun k _ => PmS_all _ k _ _) h (x := x) ⟨h1, h2, h3⟩
  unfold FS; convert this using 2; norm_num
theorem coneOK_S (hC : ∀ (b : Bx) (k : ℕ) (k0 k1 : I64 1024), k0.z = k → k1.z = k + 1 → b.x0.z < b.x1.z → b.y0.z < b.y1.z →
    IvSound (Gd pS qS) (12 * 2 ^ 34) (OmC b k) (PmS (OmC b k)) (coneS parS k0 k1) b) : ConeOK FS (156 * 2 ^ 54) ccS := by
  intro b k r h hx hy x h1 hk h2 h3
  obtain ⟨k0, k1, e0, e1, h⟩ := coneG_cases h
  have := FF_le_of_iv (D := 13 * 2 ^ 20) (by norm_num) (by norm_num) (hC b k k0 k1 e0 e1 hx hy) (PmS_mono _) (fun k _ => PmS_all _ k _ _) h (x := x) ⟨h1, hk, h2, h3⟩
  unfold FS; convert this using 2; norm_num
theorem boxOK_B (hB : ∀ b : Bx, b.x0.z < b.x1.z → b.y0.z < b.y1.z → IvSound (Gd 0 kB) (12 * 2 ^ 38) (OmB b) PmT (ivalB parB) b) :
    BoxOK FB (12 * 2 ^ 58) cvB := by
  intro b r h hx hy x h1 h2 h3
  have := FF_le_of_iv (D := 2 ^ 20) (by norm_num) (by norm_num) (hB b hx hy) PmT_mono (fun k _ => PmT_all k _ _) h (x := x) ⟨h1, h2, h3⟩
  unfold FB; convert this using 2; norm_num
theorem coneOK_B (hC : ∀ (b : Bx) (k : ℕ) (k0 k1 : I64 1024), k0.z = k → k1.z = k + 1 → b.x0.z < b.x1.z → b.y0.z < b.y1.z →
    IvSound (Gd 0 kB) (12 * 2 ^ 38) (OmC b k) PmT (coneB parB k0 k1) b) : ConeOK FB (12 * 2 ^ 58) ccB := by
  intro b k r h hx hy x h1 hk h2 h3
  obtain ⟨k0, k1, e0, e1, h⟩ := coneG_cases h
  have := FF_le_of_iv (D := 2 ^ 20) (by norm_num) (by norm_num) (hC b k k0 k1 e0 e1 hx hy) PmT_mono (fun k _ => PmT_all k _ _) h (x := x) ⟨h1, hk, h2, h3⟩
  unfold FB; convert this using 2; norm_num
end SigmaFifteen.FarR.OneB
#print axioms SigmaFifteen.FarR.OneB.recG_ok
#print axioms SigmaFifteen.FarR.OneB.boxG_ok
#print axioms SigmaFifteen.FarR.OneB.boxOK_S
#print axioms SigmaFifteen.FarR.OneB.coneOK_S
