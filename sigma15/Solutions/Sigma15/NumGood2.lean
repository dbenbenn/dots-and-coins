import Solutions.Sigma15.NumGood1
/-!
# The integer checker: from the accumulators to the four strings
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

variable {F : Fmt}
theorem Fmt.OK.T_le37 (hF : F.OK) : F.T ≤ 2 ^ 37 := by
  have h1 := hF.dvd
  have h2 : TU ≤ 2 ^ 43 := by norm_num [TU, NA, STEP]
  have h3 := Nat.mul_le_mul_left F.T hF.n64
  omega
theorem Fmt.OK.w_le (hF : F.OK) : 2 ^ 128 ≤ 2 ^ F.w := Nat.pow_le_pow_right (by norm_num) hF.w

theorem ps_const (hF : F.OK) (c : ℤ) : PStr F |c| (c * F.J) fun _ => c := by
  refine ⟨fun _ => rfl, fun _ => le_rfl, ?_⟩
  rw [hF.J, sval, val, ← mul_sum]; push_cast; simp only [one_mul, mul_sum]; exact Int.ModEq.refl _

/-- a string without negative entries is the packed string of its entries -/
theorem mod_eq_str (hF : F.OK) {M : ℤ} {a : ℕ} {f : ℤ → ℤ} (h : PStr F M a f) (h0 : ∀ i, 0 ≤ f i) (hM : ∀ i, f i < 2 ^ 100) :
    a % F.BN = val F.w F.n fun k => (f k).toNat := by
  refine mod_eq_val hF (Int.natCast_modEq_iff.1 (h.eq.trans (by
    have : sval F f = (val F.w F.n fun k => (f k).toNat : ℕ) := by
      rw [sval, val]; push_cast
      exact sum_congr rfl fun k _ => by rw [Int.toNat_of_nonneg (h0 k)]
    rw [this]))) fun i _ => ?_
  have h1 := hM i; have h2 := hF.w_le
  have h3 : (f i).toNat < 2 ^ 100 := by have := h0 i; zify; rw [Int.toNat_of_nonneg this]; exact_mod_cast h1
  have h4 : 2 ^ 100 + 1 ≤ 2 ^ 128 := by norm_num
  omega

/-- the lanes of `digits` -/
theorem digits_val (hF : F.OK) {N U V D : ℕ} {A : Acc} (hN : N ≤ 2 ^ 24) {u v r : ℤ → ℤ} {E : ℤ} (hu : PStr F (N * 2 ^ 48) U u) (hv : PStr F (N * 2 ^ 48) V v)
    (hr : PStr F (N * 2 ^ 13) E r) (hcp : A.Cp ≤ N) (hcm : A.Cm ≤ N) (hD : (D : ℤ) ≡ -E [ZMOD F.BN]) (hD' : D ≤ F.BN) :
    (∀ i, |digZ F A u v r i| ≤ 2 ^ 77) ∧ (∀ i, digZ F A u v r (i + F.n) = digZ F A u v r i) ∧
      digits F D A.Cp A.Cm U V = val F.w F.n fun k => (2 ^ 80 + F.T + digZ F A u v r k).toNat := by
  have hT := hF.T_le37
  have hTC : ∀ C ≤ N, F.T * C ≤ 2 ^ 61 := fun C hC => (Nat.mul_le_mul hT (hC.trans hN)).trans (by norm_num)
  have h1 := hTC _ hcp
  have h2 := hTC _ hcm
  have hN' : (N : ℤ) ≤ 2 ^ 24 := by exact_mod_cast hN
  have hT' : (F.T : ℤ) ≤ 2 ^ 37 := by exact_mod_cast hT
  have hT0 : (0 : ℤ) ≤ F.T := Int.natCast_nonneg _
  have bd : ∀ i, |digZ F A u v r i| ≤ 2 ^ 77 := fun i => by
    have a1 := abs_le.1 (hu.bd i); have a2 := abs_le.1 (hv.bd i); have a3 := abs_le.1 (hv.bd (i - 1))
    have a4 : |(F.T : ℤ) * r i| ≤ 2 ^ 74 := by
      rw [abs_mul, abs_of_nonneg hT0]
      calc _ ≤ (2 ^ 37 : ℤ) * 2 ^ 37 := mul_le_mul hT' ((hr.bd i).trans (by linarith)) (abs_nonneg _) (by norm_num)
        _ = _ := by norm_num
    have a4 := abs_le.1 a4
    have a5 : (F.T : ℤ) * A.Cp ≤ 2 ^ 61 := by exact_mod_cast h1
    have a6 : (F.T : ℤ) * A.Cm ≤ 2 ^ 61 := by exact_mod_cast h2
    have a7 : (0 : ℤ) ≤ (F.T : ℤ) * A.Cp := by positivity
    have a8 : (0 : ℤ) ≤ (F.T : ℤ) * A.Cm := by positivity
    rw [digZ, abs_le]; constructor <;> linarith
  have str := (((((ps_const hF (2 ^ 80 + F.T + F.T * ((A.Cp : ℤ) - A.Cm))).add hu).add (hv.shift hF)).add (hv.smul (-1))).add (hr.smul F.T)).congr
    (g := fun i => 2 ^ 80 + F.T + digZ F A u v r i) fun i => by simp only [digZ]; ring
  refine ⟨bd, fun i => ?_, ?_⟩
  · have := str.per i
    linarith
  · have hB : 0 < F.BN := by
      rw [hF.BN]
      have : 2 ^ 1 ≤ 2 ^ (F.w * F.n) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_pos (by have := hF.w; omega) (by have := hF.n64; omega))
      omega
    simp only [digits, add', sub', mul', mod', shl', one_mul]
    refine mod_eq_str hF (a := (F.T * (1 + A.Cp) + 2 ^ 80 - F.T * A.Cm) * F.J + F.BN * 2 ^ 64 - F.T * D + U % F.BN + V % F.BN * 2 ^ F.w - V % F.BN)
      ⟨str.per, str.bd, Int.ModEq.trans ?_ str.eq⟩ (fun i => ?_) (fun i => ?_)
    · have s1 : F.T * A.Cm ≤ F.T * (1 + A.Cp) + 2 ^ 80 := h2.trans ((by norm_num : 2 ^ 61 ≤ 2 ^ 80).trans (Nat.le_add_left _ _))
      have s2 : F.T * D ≤ (F.T * (1 + A.Cp) + 2 ^ 80 - F.T * A.Cm) * F.J + F.BN * 2 ^ 64 := by
        refine le_trans ?_ (Nat.le_add_left _ _)
        rw [mul_comm F.BN]; exact Nat.mul_le_mul (hT.trans (by norm_num)) hD'
      have s3 : V % F.BN ≤ (F.T * (1 + A.Cp) + 2 ^ 80 - F.T * A.Cm) * F.J + F.BN * 2 ^ 64 - F.T * D + U % F.BN + V % F.BN * 2 ^ F.w :=
        le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.le_add_left _ _)
      rw [Nat.cast_sub s3, Nat.cast_add, Nat.cast_add, Nat.cast_sub s2, Nat.cast_add, Nat.cast_mul, Nat.cast_sub s1]
      have mU : ((U % F.BN : ℕ) : ℤ) ≡ U [ZMOD F.BN] := by push_cast; exact Int.mod_modEq _ _
      have mV : ((V % F.BN : ℕ) : ℤ) ≡ V [ZMOD F.BN] := by push_cast; exact Int.mod_modEq _ _
      have m0 : (F.BN : ℤ) * 2 ^ 64 ≡ 0 [ZMOD F.BN] := Int.modEq_zero_iff_dvd.2 ⟨_, rfl⟩
      have := (((((Int.ModEq.refl (((2 : ℤ) ^ 80 + F.T + F.T * ((A.Cp : ℤ) - A.Cm)) * F.J)).add m0).sub (hD.mul_left F.T)).add mU).add (mV.mul_right (2 ^ F.w))).sub mV
      convert this.trans ?_ using 1
      · push_cast; ring
      · exact Int.ModEq.refl _ |>.trans (by rw [show (2 ^ 80 + (F.T : ℤ) + F.T * ((A.Cp : ℤ) - A.Cm)) * F.J + 0 - F.T * -E + U + V * 2 ^ F.w - V =
          (2 ^ 80 + (F.T : ℤ) + F.T * ((A.Cp : ℤ) - A.Cm)) * F.J + U + 2 ^ F.w * V + -1 * V + F.T * E by ring])
    · have := abs_le.1 (bd i); linarith
    · have := abs_le.1 (bd i); linarith

theorem str_mod {n : ℕ} {g : ℤ → ℤ} (h : ∀ i, g (i + n) = g i) (i : ℤ) : g (i % n) = g i := by
  have h1 := (Function.Periodic.int_mul (f := g) (c := (n : ℤ)) h (i / n)) (i % n)
  rw [← h1]; congr 1
  have := Int.emod_add_mul_ediv i n
  rw [mul_comm] at this; simpa using this

theorem lan_val (hF : F.OK) {f : ℕ → ℕ} (hf : ∀ i < F.n, f i < 2 ^ 100) (i : ℤ) : lan F (val F.w F.n f) i = f (i % F.n).toNat / F.T := by
  have hn := hF.n64
  have h1 := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < F.n)
  have h2 := Int.emod_nonneg i (by omega : (F.n : ℤ) ≠ 0)
  rw [lan, val_lane (fun i hi => (hf i hi).trans_le ((by norm_num : 2 ^ 100 ≤ 2 ^ 128).trans hF.w_le)) (by omega)]

theorem lane_le (hF : F.OK) {f : ℕ → ℕ} (hf : ∀ i < F.n, f i < 2 ^ 100)
    (h : Nat.beq (monus (F.w -' 1) (F.J <<' (F.w -' 1)) (val F.w F.n f) (F.J <<' 48)) 0 = true) : ∀ i < F.n, f i ≤ 2 ^ 48 := by
  have hw : 2 ^ 127 ≤ 2 ^ (F.w - 1) := Nat.pow_le_pow_right (by norm_num) (by have := hF.w; omega)
  have e : F.J <<' 48 = val F.w F.n fun _ => 2 ^ 48 := by rw [shl', hF.J, mul_comm, val_mul]; simp
  have h1 := Nat.eq_of_beq_eq_true h
  rw [e, ← fmonus, fmonus_val hF (fun i hi => (hf i hi).trans_le ((by norm_num : 2 ^ 100 ≤ 2 ^ 127).trans hw))
    (fun i _ => lt_of_lt_of_le (by norm_num : 2 ^ 48 < 2 ^ 127) hw), val, sum_eq_zero_iff] at h1
  intro i hi
  have := h1 i (mem_range.2 hi)
  have : f i - 2 ^ 48 = 0 := by simpa using this
  omega

/-- `digits` minus `2 ^ 80`, cut to `[0, T]`, and what was cut off -/
theorem cut_val (hF : F.OK) {f : ℕ → ℕ} (hf : ∀ i < F.n, f i < 2 ^ 100) :
    clampLo F (val F.w F.n f) = (val F.w F.n fun k => f k - 2 ^ 80) ∧ cutLo F (val F.w F.n f) = (val F.w F.n fun k => 2 ^ 80 - f k) ∧
      cutHi F (val F.w F.n f) = val F.w F.n fun k => f k - F.T := by
  have hw : 2 ^ 127 ≤ 2 ^ (F.w - 1) := Nat.pow_le_pow_right (by norm_num) (by have := hF.w; omega)
  have e : F.J <<' 80 = val F.w F.n fun _ => 2 ^ 80 := by rw [shl', hF.J, mul_comm, val_mul]; simp
  have e' : F.T *' F.J = val F.w F.n fun _ => F.T := by rw [mul', hF.J, val_mul]; simp
  have hf' : ∀ i < F.n, f i < 2 ^ (F.w - 1) := fun i hi => (hf i hi).trans_le ((by norm_num : 2 ^ 100 ≤ 2 ^ 127).trans hw)
  have h8 : ∀ i < F.n, 2 ^ 80 < 2 ^ (F.w - 1) := fun i _ => lt_of_lt_of_le (by norm_num) hw
  refine ⟨?_, ?_, ?_⟩
  · rw [clampLo, e, ← fmonus, fmonus_val hF hf' h8]
  · rw [cutLo, e, ← fmonus, fmonus_val hF h8 hf']
  · rw [cutHi, e', ← fmonus, fmonus_val hF hf' fun i _ => hF.T_le37.trans_lt (lt_of_lt_of_le (by norm_num) hw)]

theorem cut_est {p T ρ m3 w1 w2 w3 w4 w5 w6 : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hT0 : 0 < T) (e3 : |ρ| ≤ m3 / T) (k0 : |w3| ≤ w1 + w5) (k1 : |w4| ≤ w2 + w6) :
    |ρ + ((1 - p) * w3 + p * w4) / T| ≤ (m3 + w1 + w2 + w5 + w6) / T := by
  have j : |(1 - p) * w3 + p * w4| ≤ w1 + w2 + w5 + w6 := by
    have a1 := abs_nonneg w3; have a2 := abs_nonneg w4
    calc _ ≤ |(1 - p) * w3| + |p * w4| := abs_add_le _ _
      _ = (1 - p) * |w3| + p * |w4| := by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hp.2] : 0 ≤ 1 - p), abs_of_nonneg hp.1]
      _ ≤ |w3| + |w4| := add_le_add (mul_le_of_le_one_left a1 (by linarith [hp.1])) (mul_le_of_le_one_left a2 hp.2)
      _ ≤ _ := by linarith
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos hT0]
  have := div_le_div_of_nonneg_right j hT0.le
  refine (add_le_add e3 this).trans (le_of_eq ?_)
  ring

/-- **The four strings** of the digits `1 + a`. -/
theorem Good.finish (hF : F.OK) {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (h : Good F N A a) (hN : N ≤ 2 ^ 24)
    (hR : Nat.beq (A.Rp +' (A.Rm -' A.Rp) /' (1 <<' F.w -' 1) *' (1 <<' F.w -' 1)) A.Rm = true) (h4 : s4OK F (finish F A) = true) :
    (finish F A).Spec F fun p i => 1 + a p i := by
  obtain ⟨u0, u1, v0, v1, dl, rs, r, E, d, h, hd⟩ := h
  have hTp := hF.tile_pos
  have hTl := hF.T_le37
  have hw := hF.w_le
  have hN' : (N : ℤ) ≤ 2 ^ 24 := by exact_mod_cast hN
  -- the runs
  have hR := Nat.eq_of_beq_eq_true hR
  simp only [add', sub', mul', div', shl', one_mul] at hR
  set q := (A.Rm - A.Rp) / (2 ^ F.w - 1) with hq
  have hE : E = -q := by
    have h1 := h.hrun
    have h2 : (A.Rp : ℤ) + q * (2 ^ F.w - 1) = A.Rm := by
      rw [← hR]; push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := F.w))]; ring
    have h3 : ((2 : ℤ) ^ F.w - 1) * (E + q) = -d := by linarith
    have hw' : (2 : ℤ) ^ 128 ≤ 2 ^ F.w := by exact_mod_cast hw
    have h4 : -d = 0 := Int.eq_zero_of_abs_lt_dvd ⟨_, h3.symm⟩ (by rw [abs_neg]; exact lt_of_le_of_lt (h.hd.trans hN') (by linarith))
    rw [h4] at h3
    rcases mul_eq_zero.1 h3 with h5 | h5 <;> linarith
  have hB : 0 < F.BN := by
    rw [hF.BN]
    have : 2 ^ 1 ≤ 2 ^ (F.w * F.n) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_pos (by have := hF.w; omega) (by have := hF.n64; omega))
    omega
  have hD : ((q % F.BN : ℕ) : ℤ) ≡ -E [ZMOD F.BN] := by rw [hE, neg_neg]; push_cast; exact Int.mod_modEq _ _
  have hD' := (Nat.mod_lt q hB).le
  obtain ⟨b0, p0, x0⟩ := digits_val hF hN h.hu0 h.hv0 h.hr h.hcp h.hcm hD hD'
  obtain ⟨b1, p1, x1⟩ := digits_val hF hN h.hu1 h.hv1 h.hr h.hcp h.hcm hD hD'
  have hs : ∀ {a : ℕ} {f : ℤ → ℤ}, PStr F (N * 2 ^ 48) a f → (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 2 ^ 72) ∧ a % F.BN = val F.w F.n fun k => (f k).toNat := by
    intro a f hf h0
    have hb : ∀ i, f i ≤ 2 ^ 72 := fun i => (le_abs_self _).trans ((hf.bd i).trans (by linarith))
    exact ⟨hb, mod_eq_str hF hf h0 fun i => (hb i).trans_lt (by norm_num)⟩
  obtain ⟨bdl, hdl⟩ := hs h.hdl h.hdl0
  obtain ⟨brs, hrs⟩ := hs h.hrs h.hrs0
  set g0 := digZ F A u0 v0 r with hg0
  set g1 := digZ F A u1 v1 r with hg1
  set f0 : ℕ → ℕ := fun k => (2 ^ 80 + F.T + g0 k).toNat with hf0
  set f1 : ℕ → ℕ := fun k => (2 ^ 80 + F.T + g1 k).toNat with hf1
  have hT' : (F.T : ℤ) ≤ 2 ^ 37 := by exact_mod_cast hTl
  have c0 : ∀ k : ℕ, (f0 k : ℤ) = 2 ^ 80 + F.T + g0 k ∧ f0 k < 2 ^ 90 := fun k => by
    have := abs_le.1 (b0 k)
    have e : (f0 k : ℤ) = 2 ^ 80 + F.T + g0 k := Int.toNat_of_nonneg (by linarith)
    exact ⟨e, by zify; rw [e]; linarith⟩
  have c1 : ∀ k : ℕ, (f1 k : ℤ) = 2 ^ 80 + F.T + g1 k ∧ f1 k < 2 ^ 90 := fun k => by
    have := abs_le.1 (b1 k)
    have e : (f1 k : ℤ) = 2 ^ 80 + F.T + g1 k := Int.toNat_of_nonneg (by linarith)
    exact ⟨e, by zify; rw [e]; linarith⟩
  have lt100 : ∀ {x : ℕ}, x < 2 ^ 90 → x < 2 ^ 100 := fun hx => hx.trans (by norm_num)
  obtain ⟨y0, l0, -⟩ := cut_val hF (f := f0) fun i _ => lt100 (c0 i).2
  obtain ⟨y1, l1, -⟩ := cut_val hF (f := f1) fun i _ => lt100 (c1 i).2
  have z0 := (cut_val hF (f := fun k => f0 k - 2 ^ 80) fun i _ => (Nat.sub_le _ _).trans_lt (lt100 (c0 i).2)).2.2
  have z1 := (cut_val hF (f := fun k => f1 k - 2 ^ 80) fun i _ => (Nat.sub_le _ _).trans_lt (lt100 (c1 i).2)).2.2
  have hfin : Num.finish F A = ⟨val F.w F.n fun k => f0 k - 2 ^ 80 - (f0 k - 2 ^ 80 - F.T), val F.w F.n fun k => f1 k - 2 ^ 80 - (f1 k - 2 ^ 80 - F.T),
      val F.w F.n fun k => (dl k).toNat, val F.w F.n fun k => (rs k).toNat + (2 ^ 80 - f0 k) + (2 ^ 80 - f1 k) + (f0 k - 2 ^ 80 - F.T) + (f1 k - 2 ^ 80 - F.T)⟩ := by
    have hDe : ((A.Rm -' A.Rp) /' (1 <<' F.w -' 1)) %' F.BN = q % F.BN := by simp only [sub', div', shl', one_mul, mod', hq]
    simp only [Num.finish]
    rw [hDe, x0, x1, y0, y1, l0, l1, z0, z1]
    simp only [mod', hdl, hrs, add', sub', val_add]
    rw [val_sub fun i _ => Nat.sub_le _ _, val_sub fun i _ => Nat.sub_le _ _]
  rw [hfin] at h4 ⊢
  obtain ⟨o1, o2⟩ := Bool.and_eq_true_iff.1 h4
  have bdl' : ∀ k : ℕ, (dl k).toNat < 2 ^ 90 := fun k => by have := bdl k; have := h.hdl0 k; zify; rw [Int.toNat_of_nonneg this]; linarith
  have brs' : ∀ k : ℕ, (rs k).toNat < 2 ^ 90 := fun k => by have := brs k; have := h.hrs0 k; zify; rw [Int.toNat_of_nonneg this]; linarith
  have brs2 : ∀ k < F.n, (rs k).toNat + (2 ^ 80 - f0 k) + (2 ^ 80 - f1 k) + (f0 k - 2 ^ 80 - F.T) + (f1 k - 2 ^ 80 - F.T) < 2 ^ 100 := fun k _ => by
    have := brs' k; have := (c0 k).2; have := (c1 k).2; omega
  refine ⟨⟨_, rfl, fun i _ => by omega⟩, ⟨_, rfl, fun i _ => by omega⟩, ⟨_, rfl, lane_le hF (fun i _ => lt100 (bdl' i)) o1⟩, ⟨_, rfl, lane_le hF brs2 o2⟩, fun p hp => ?_⟩
  obtain ⟨X, ρ, hX, hx⟩ := hd p hp
  have hT0 : (0 : ℝ) < F.T := by exact_mod_cast hTp
  refine ⟨X, fun i => ρ i + (((1 - p) * ((F.T + g0 i) - (f0 (i % F.n).toNat - 2 ^ 80 - (f0 (i % F.n).toNat - 2 ^ 80 - F.T) : ℕ)) +
      p * ((F.T + g1 i) - (f1 (i % F.n).toNat - 2 ^ 80 - (f1 (i % F.n).toNat - 2 ^ 80 - F.T) : ℕ))) / F.T : ℝ), hX, fun i => ?_⟩
  have hk : (((i % F.n).toNat : ℕ) : ℤ) = i % F.n := Int.toNat_of_nonneg (Int.emod_nonneg i (by have := hF.n64; omega))
  simp only
  rw [lan_val hF (fun i _ => lt_of_le_of_lt (Nat.sub_le _ _) ((Nat.sub_le _ _).trans_lt (lt100 (c0 i).2))),
    lan_val hF (fun i _ => lt_of_le_of_lt (Nat.sub_le _ _) ((Nat.sub_le _ _).trans_lt (lt100 (c1 i).2))),
    lan_val hF (fun i _ => lt100 (bdl' i)), lan_val hF brs2]
  have q0 := (c0 (i % F.n).toNat).1
  have q1 := (c1 (i % F.n).toNat).1
  rw [hk, str_mod p0] at q0
  rw [hk, str_mod p1] at q1
  have q2 : (((dl ((i % F.n).toNat : ℕ)).toNat : ℕ) : ℤ) = dl i := by rw [Int.toNat_of_nonneg (h.hdl0 _), hk, str_mod h.hdl.per]
  have q3 : (((rs ((i % F.n).toNat : ℕ)).toNat : ℕ) : ℤ) = rs i := by rw [Int.toNat_of_nonneg (h.hrs0 _), hk, str_mod h.hrs.per]
  generalize f0 (i % F.n).toNat = m0 at *
  generalize f1 (i % F.n).toNat = m1 at *
  generalize (dl ((i % F.n).toNat : ℕ)).toNat = m2 at *
  generalize (rs ((i % F.n).toNat : ℕ)).toNat = m3 at *
  obtain ⟨e1, e2, e3⟩ := hx i
  simp only at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; field_simp; ring
  · rw [show (m2 : ℝ) = dl i by exact_mod_cast q2]; exact e2
  · have k0 : |((F.T : ℝ) + g0 i) - (m0 - 2 ^ 80 - (m0 - 2 ^ 80 - F.T) : ℕ)| ≤ (2 ^ 80 - m0 : ℕ) + (m0 - 2 ^ 80 - F.T : ℕ) := by
      have : |((F.T : ℤ) + g0 i) - (m0 - 2 ^ 80 - (m0 - 2 ^ 80 - F.T) : ℕ)| ≤ (2 ^ 80 - m0 : ℕ) + (m0 - 2 ^ 80 - F.T : ℕ) := by rw [abs_le]; omega
      exact_mod_cast this
    have k1 : |((F.T : ℝ) + g1 i) - (m1 - 2 ^ 80 - (m1 - 2 ^ 80 - F.T) : ℕ)| ≤ (2 ^ 80 - m1 : ℕ) + (m1 - 2 ^ 80 - F.T : ℕ) := by
      have : |((F.T : ℤ) + g1 i) - (m1 - 2 ^ 80 - (m1 - 2 ^ 80 - F.T) : ℕ)| ≤ (2 ^ 80 - m1 : ℕ) + (m1 - 2 ^ 80 - F.T : ℕ) := by rw [abs_le]; omega
      exact_mod_cast this
    rw [← show (m3 : ℝ) = rs i by exact_mod_cast q3] at e3
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add]
    exact cut_est hp hT0 e3 k0 k1

end SigmaFifteen.Num
