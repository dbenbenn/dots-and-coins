import Solutions.Sigma14.PartB23
/-! Part B24: soundness of the checks of the constant row and of the trigonometric rows. -/
namespace SigmaFourteen.PartB
open Finset

theorem blt_shl {K s : ℕ} (h : Nat.blt K (Nat.shiftLeft 1 s) = true) : K < 2 ^ s := by
  have : K < 1 <<< s := Nat.le_of_ble_eq_true h
  rwa [shl, one_mul] at this

structure KapOK (K KR sk KC : ℕ) : Prop where
  lt : ∀ r < 144, l40 K r < 32768
  rlt : KR < Y40 ^ 144
  rev : ∀ r < 144, l40 KR r = l40 K (143 - r)
  s : sk = ∑ r ∈ range 144, l40 K r
  kc : (KC : ℤ) = 3 * ∑ r ∈ range 144, kz K r ^ 2

theorem kapok_sound {K KR sk KC : ℕ} (h : kapok K KR sk KC = true) : KapOK K KR sk KC := by
  obtain ⟨h1, h⟩ := and'_iff.1 h
  obtain ⟨h2, h⟩ := and'_iff.1 h
  obtain ⟨h3, h⟩ := and'_iff.1 h
  obtain ⟨h4, h5⟩ := and'_iff.1 h
  have hK : K < Y40 ^ 144 := by
    rw [← show (2:ℕ) ^ 5760 = Y40 ^ 144 from pow_mul 2 40 144]; exact blt_shl h2
  have lt : ∀ r < 144, l40 K r < 32768 := fun r hr => Nat.le_of_ble_eq_true (allB_iff h1 r hr)
  obtain ⟨r1, r2⟩ := rvok_sound h3 hK
  have h4 : dot K (on40 144) = sk := Nat.eq_of_beq_eq_true h4
  have h5 : 3 * (dot K KR + 38654705664) = KC + 98304 * sk := Nat.eq_of_beq_eq_true h5
  rw [sum_ent lt hK] at h4
  refine ⟨lt, r1, r2, h4.symm, ?_⟩
  have d : dot K KR = ∑ r ∈ range 144, l40 K r * l40 K r := by
    rw [dot_eq hK r1 lt (fun r hr => by rw [r2 r hr]; exact lt _ (by omega))]
    refine sum_congr rfl fun r hr => ?_
    have hr := mem_range.1 hr
    rw [r2 _ (by omega), show 143 - (143 - r) = r by omega]
  rw [d, ← h4] at h5
  have h5 : 3 * (((∑ r ∈ range 144, l40 K r * l40 K r : ℕ) : ℤ) + 38654705664) = KC + 98304 * ((∑ r ∈ range 144, l40 K r : ℕ) : ℤ) := by exact_mod_cast h5
  have e : ∑ r ∈ range 144, kz K r ^ 2 = ((∑ r ∈ range 144, l40 K r * l40 K r : ℕ) : ℤ) - 32768 * ((∑ r ∈ range 144, l40 K r : ℕ) : ℤ) + 38654705664 := by
    push_cast
    have : (38654705664 : ℤ) = ∑ r ∈ range 144, (16384 ^ 2 : ℤ) := by simp
    rw [this, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => by unfold kz; ring
  rw [e]; linarith

theorem lin_sound {K sk KC : ℕ} {KR : ℕ} {AF : TabF} {B Q ln i : ℕ} (hK : KapOK K KR sk KC) (h : NodeOK (AF i) B Q KR sk ln) :
    (ln : ℤ) = ∑ r ∈ range 144, kz K r * Lz AF 0 i r + 2 ^ 30 := by
  have l := h.lin
  rw [lan_q h (by norm_num), hK.s, dot_eq (rowm_lt _ _) hK.rlt (fun r hr => (h.lt 0 (by norm_num) r hr).trans (by norm_num)) (fun r hr => by rw [hK.rev r hr]; exact hK.lt _ (by omega))] at l
  have e0 : ∑ r ∈ range 144, l40 (rowm (AF i) 0) r * l40 KR (143 - r) = ∑ r ∈ range 144, ent (AF i) 0 r * l40 K r := by
    refine sum_congr rfl fun r hr => ?_
    have hr := mem_range.1 hr
    rw [hK.rev _ (by omega), show 143 - (143 - r) = r by omega]; rfl
  rw [e0] at l
  have l : ((∑ r ∈ range 144, ent (AF i) 0 r * l40 K r : ℕ) : ℤ) + 10737418240 = ln + 16384 * ((∑ r ∈ range 144, ent (AF i) 0 r : ℕ) : ℤ) + 4096 * ((∑ r ∈ range 144, l40 K r : ℕ) : ℤ) := by exact_mod_cast l
  have e : ∑ r ∈ range 144, kz K r * Lz AF 0 i r = ((∑ r ∈ range 144, ent (AF i) 0 r * l40 K r : ℕ) : ℤ) - 16384 * ((∑ r ∈ range 144, ent (AF i) 0 r : ℕ) : ℤ)
      - 4096 * ((∑ r ∈ range 144, l40 K r : ℕ) : ℤ) + 9663676416 := by
    push_cast
    have : (9663676416 : ℤ) = ∑ r ∈ range 144, (16384 * 4096 : ℤ) := by simp
    rw [this, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => by unfold kz Lz; ring
  rw [e]; linarith

/-! trigonometric rows -/
open Polynomial in
theorem X_mul_iter (c : ℝ) : ∀ (f : ℕ) (p : ℝ[X]), (derivative^[f] (X * p)).eval c = c * (derivative^[f] p).eval c + f * (derivative^[f - 1] p).eval c
  | 0, p => by simp
  | f + 1, p => by
    rw [Function.iterate_succ_apply, derivative_mul, derivative_X, one_mul, iterate_map_add, eval_add, X_mul_iter c f (derivative p), ← Function.iterate_succ_apply derivative f]
    rcases f with _ | f
    · simp; ring
    · rw [show f + 1 - 1 = f by omega, ← Function.iterate_succ_apply derivative f, show f + 1 + 1 - 1 = f + 1 by omega]
      push_cast; ring
open Polynomial in
theorem DT_rec (m f : ℕ) (c : ℝ) : DT (m + 2) f c = 2 * (c * DT (m + 1) f c + f * DT (m + 1) (f - 1) c) - DT m f c := by
  unfold DT
  have h : Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) = C 2 * (X * Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)) - Chebyshev.T ℝ (m : ℤ) := by
    push_cast; rw [Chebyshev.T_add_two, map_ofNat]; ring
  rw [h, iterate_derivative_sub, iterate_derivative_C_mul, eval_sub, eval_mul, eval_C, X_mul_iter]

/-- `P - N` is the scaled value -/
def Tv (cb m f P N : ℕ) : Prop := (P : ℝ) - N = 2 ^ (30 * m) * DT m f ((cb:ℝ) / 2 ^ 30 - 1)

theorem Tv_nx {cb m f a b c d p q : ℕ} (h0 : Tv cb m f a b) (h1 : Tv cb (m + 1) f c d) (h2 : f = 0 ∨ Tv cb (m + 1) (f - 1) p q) :
    Tv cb (m + 2) f (nx cb c d f p q b a) (nx cb d c f q p a b) := by
  unfold Tv at *
  have e : ((nx cb c d f p q b a : ℕ) : ℝ) - (nx cb d c f q p a b : ℕ) = (2 * cb - 2 ^ 31) * ((c:ℝ) - d) + 2 ^ 31 * (f * ((p:ℝ) - q)) - 2 ^ 60 * ((a:ℝ) - b) := by
    unfold nx; simp only [nadd, nmul]; push_cast; ring
  have h2 : (f:ℝ) * ((p:ℝ) - q) = f * (2 ^ (30 * (m + 1)) * DT (m + 1) (f - 1) ((cb:ℝ) / 2 ^ 30 - 1)) := by
    rcases h2 with rfl | h2
    · simp
    · rw [h2]
  rw [e, h0, h1, h2, DT_rec, show 30 * (m + 1) = 30 * m + 30 by ring, show 30 * (m + 2) = 30 * m + 60 by ring, pow_add, pow_add]
  ring

theorem acc1_sound {cb m f P N u : ℕ} (hT : Tv cb m f P N) (h : acc1 (Nat.shiftLeft 1 (Nat.mul 30 m)) P N u = true) :
    u ≤ 2 ^ 51 ∧ |((u : ℤ) - 2 ^ 50 : ℤ) - 2 ^ 23 * DT m f ((cb:ℝ) / 2 ^ 30 - 1)| ≤ 4 := by
  obtain ⟨h1, h⟩ := and'_iff.1 h
  obtain ⟨h2, h3⟩ := and'_iff.1 h
  have eS : Nat.shiftLeft 1 (Nat.mul 30 m) = 2 ^ (30 * m) := by change 1 <<< (30 * m) = _; rw [shl, one_mul]
  rw [eS] at h2 h3
  have h2 : 8388608 * P + 1125899906842624 * 2 ^ (30 * m) ≤ (u + 4) * 2 ^ (30 * m) + 8388608 * N := Nat.le_of_ble_eq_true h2
  have h3 : u * 2 ^ (30 * m) + 8388608 * N ≤ 8388608 * P + 1125899906842628 * 2 ^ (30 * m) := Nat.le_of_ble_eq_true h3
  have h2 : (8388608 * P + 1125899906842624 * 2 ^ (30 * m) : ℝ) ≤ (u + 4) * 2 ^ (30 * m) + 8388608 * N := by exact_mod_cast h2
  have h3 : (u * 2 ^ (30 * m) + 8388608 * N : ℝ) ≤ 8388608 * P + 1125899906842628 * 2 ^ (30 * m) := by exact_mod_cast h3
  unfold Tv at hT
  have hp : (0:ℝ) < 2 ^ (30 * m) := by positivity
  refine ⟨(Nat.le_of_ble_eq_true h1).trans (by norm_num), ?_⟩
  push_cast
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_right ?_ hp
    linarith
  · refine le_of_mul_le_mul_right ?_ hp
    linarith

/-- the statement of the loop for one entry -/
def Ent (TV cb m f : ℕ) : Prop := lan TV (35 * f + 34 - m) ≤ 2 ^ 51 ∧ |((lan TV (35 * f + 34 - m) : ℤ) - 2 ^ 50 : ℤ) - 2 ^ 23 * DT m f ((cb:ℝ) / 2 ^ 30 - 1)| ≤ 4

theorem tloop_sound {TV cb : ℕ} : ∀ (n m a0 b0 a1 b1 a2 b2 a3 b3 c0 d0 c1 d1 c2 d2 c3 d3 : ℕ),
    tloop TV cb n m a0 b0 a1 b1 a2 b2 a3 b3 c0 d0 c1 d1 c2 d2 c3 d3 = true →
    Tv cb m 0 a0 b0 → Tv cb m 1 a1 b1 → Tv cb m 2 a2 b2 → Tv cb m 3 a3 b3 →
    Tv cb (m + 1) 0 c0 d0 → Tv cb (m + 1) 1 c1 d1 → Tv cb (m + 1) 2 c2 d2 → Tv cb (m + 1) 3 c3 d3 →
    ∀ k, m ≤ k → k < m + n → ∀ f < 4, Ent TV cb k f
  | 0 => by intros; omega
  | n + 1 => by
    intro m a0 b0 a1 b1 a2 b2 a3 b3 c0 d0 c1 d1 c2 d2 c3 d3 h h0 h1 h2 h3 g0 g1 g2 g3 k hk1 hk2 f hf
    obtain ⟨h, h'⟩ := and'_iff.1 h
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk1
    · obtain ⟨e0, h⟩ := and'_iff.1 h
      obtain ⟨e1, h⟩ := and'_iff.1 h
      obtain ⟨e2, e3⟩ := and'_iff.1 h
      unfold Ent
      interval_cases f
      · exact acc1_sound h0 e0
      · exact acc1_sound h1 e1
      · exact acc1_sound h2 e2
      · exact acc1_sound h3 e3
    · exact tloop_sound n (m + 1) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h' g0 g1 g2 g3
        (Tv_nx h0 g0 (Or.inl rfl)) (Tv_nx h1 g1 (Or.inr g0)) (Tv_nx h2 g2 (Or.inr g1)) (Tv_nx h3 g3 (Or.inr g2)) k hk1 (by omega) f hf

open Polynomial in
theorem DT_zero (f : ℕ) (c : ℝ) : DT 0 f c = if f = 0 then 1 else 0 := by
  unfold DT
  rcases f with _ | f
  · simp
  · simp [Function.iterate_succ_apply]
open Polynomial in
theorem DT_one' (f : ℕ) (c : ℝ) : DT 1 f c = if f = 0 then c else if f = 1 then 1 else 0 := by
  unfold DT
  rcases f with _ | _ | f
  · simp
  · simp
  · simp [Function.iterate_succ_apply]

theorem absd_eq (a b : ℕ) : ((absd a b : ℕ) : ℝ) = |(a:ℝ) - b| := by
  change (((a - b) + (b - a) : ℕ) : ℝ) = _
  rcases Nat.le_total a b with h | h
  · have h' : (a:ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]; ring
  · have h' : (b:ℝ) ≤ a := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]

theorem loc1_sound {σ p m : ℕ} (hm : m < 33) (h : loc1 σ p m = true) {u : ℝ} (hu : |u| ≤ 1) (hs : ((p:ℝ) / 4096) ^ 2 ≤ 1 - u ^ 2) :
    |DT m 4 u| ≤ σ * (m:ℝ) ^ 4 := by
  rcases or'_iff.1 h with h | h
  · have h : m * m * ((m * m - 1) * ((m * m - 4) * (m * m - 9))) ≤ 105 * (σ * (m * m * (m * m))) := Nat.le_of_ble_eq_true h
    have e : ((m * m * ((m * m - 1) * ((m * m - 4) * (m * m - 9))) : ℕ) : ℝ) = (m:ℝ) ^ 2 * (m ^ 2 - 1) * (m ^ 2 - 4) * (m ^ 2 - 9) := by
      clear h; interval_cases m <;> norm_num
    have h : ((m * m * ((m * m - 1) * ((m * m - 4) * (m * m - 9))) : ℕ) : ℝ) ≤ ((105 * (σ * (m * m * (m * m))) : ℕ) : ℝ) := by exact_mod_cast h
    rw [e] at h
    refine (DT4_le m u hu).trans ?_
    rw [div_le_iff₀ (by norm_num)]
    refine h.trans (le_of_eq ?_); push_cast; ring
  · have h : 281474976710656 * ((m * m * m) * (p * p * p)) + 6917529027641081856 * ((m * m) * (p * p)) + 70835497243044678205440 * (m * p) + 290142196707511001929482240
        ≤ σ * (m * m * m) * (p * p * p * (p * p * p) * p) := Nat.le_of_ble_eq_true h
    have hp : 0 < p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp at h
      · exact hp
    have hp' : (0:ℝ) < p := by exact_mod_cast hp
    have h : (281474976710656 * ((m * m * m) * (p * p * p)) + 6917529027641081856 * ((m * m) * (p * p)) + 70835497243044678205440 * (m * p) + 290142196707511001929482240 : ℝ)
        ≤ σ * (m * m * m) * (p * p * p * (p * p * p) * p) := by exact_mod_cast h
    have L := DT4_loc m u (p / 4096) (by positivity) hs
    have s7 : (0:ℝ) < ((p:ℝ) / 4096) ^ 7 := by positivity
    refine le_of_mul_le_mul_right (L.trans ?_) s7
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ m / 2 ^ 84)
    calc (m:ℝ) ^ 4 * (p / 4096) ^ 3 + 6 * m ^ 3 * (p / 4096) ^ 2 + 15 * m ^ 2 * (p / 4096) + 15 * m
        = m / 2 ^ 84 * (281474976710656 * ((m * m * m) * (p * p * p)) + 6917529027641081856 * ((m * m) * (p * p)) + 70835497243044678205440 * (m * p) + 290142196707511001929482240) := by ring
      _ ≤ _ := h'
      _ = _ := by ring

theorem trow_sound {TV p : ℕ} (h : trow TV p = true) :
    TRow TV (fun f m => (lan TV (35 * f + 34 - m) : ℤ) - 2 ^ 50) (Nat.land (TV >>> 17920) M128) (TV >>> 18048) := by
  obtain ⟨h1, h⟩ := and'_iff.1 h
  obtain ⟨h2, h⟩ := and'_iff.1 h
  obtain ⟨h3, h⟩ := and'_iff.1 h
  obtain ⟨h4, h⟩ := and'_iff.1 h
  obtain ⟨h5, h6⟩ := and'_iff.1 h
  change tloop TV (Nat.land (TV >>> 17920) M128) 33 0 1 0 0 0 0 0 0 0 (Nat.land (TV >>> 17920) M128) 1073741824 1073741824 0 0 0 0 0 = true at h2
  change allB 33 (loc1 (sgOf (TV >>> 18048)) p) = true at h6
  have h1 : Nat.land (TV >>> 17920) M128 ≤ 2147483648 := Nat.le_of_ble_eq_true h1
  have h4 : absd (Nat.land (TV >>> 17920) M128) 1073741824 + lcOf (TV >>> 18048) ≤ 1073741824 := Nat.le_of_ble_eq_true h4
  have h5 : 68719476736 * (p * p) + (absd (Nat.land (TV >>> 17920) M128) 1073741824 + lcOf (TV >>> 18048)) * (absd (Nat.land (TV >>> 17920) M128) 1073741824 + lcOf (TV >>> 18048))
    ≤ 1152921504606846976 := Nat.le_of_ble_eq_true h5
  generalize hcb : Nat.land (TV >>> 17920) M128 = cb at *
  generalize hsg : TV >>> 18048 = sg at *
  have E := tloop_sound 33 0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 (by unfold Tv; rw [DT_zero]; simp) (by unfold Tv; rw [DT_zero]; simp) (by unfold Tv; rw [DT_zero]; simp) (by unfold Tv; rw [DT_zero]; simp)
    (by unfold Tv; rw [DT_one']; simp; ring) (by unfold Tv; rw [DT_one']; norm_num) (by unfold Tv; rw [DT_one']; simp) (by unfold Tv; rw [DT_one']; simp)
  have S : ∀ f < 4, lan TV (35 * f + 1) = 2 ^ 50 ∧ lan TV (35 * f) ≤ TB ∧ lan TV (35 * f) + ∑ m ∈ range 33, lan TV (35 * f + 34 - m) = 73183493944770560 := by
    intro f hf
    obtain ⟨a, b⟩ := and'_iff.1 (allB_iff h3 f hf)
    obtain ⟨b, c⟩ := and'_iff.1 b
    rw [sumB_eq] at c
    exact ⟨Nat.eq_of_beq_eq_true a, Nat.le_of_ble_eq_true b, Nat.eq_of_beq_eq_true c⟩
  refine ⟨⟨lan TV, ?_, ?_, TV + 140, by omega, ?_⟩, hcb, h1.trans (by norm_num), hsg, ?_, ?_⟩
  · intro f hf i hi
    unfold tl
    split_ifs with a b
    · norm_num [tT]
    · subst b; rw [show 35 * f + 34 - 33 = 35 * f + 1 by omega, (S f hf).1]; norm_num
    · have : i = 34 := by omega
      subst this
      rw [show 35 * f + 34 - 34 = 35 * f by omega, sum_sub_distrib]
      have := (S f hf).2.2
      have : (lan TV (35 * f) : ℤ) + ∑ m ∈ range 33, (lan TV (35 * f + 34 - m) : ℤ) = 73183493944770560 := by exact_mod_cast this
      simp only [sum_const, card_range]; norm_num; linarith
  · intro j hj
    obtain ⟨f, i, hf, hi, rfl⟩ : ∃ f i, f < 4 ∧ i < 35 ∧ j = 35 * f + i := ⟨j / 35, j % 35, by omega, by omega, by omega⟩
    rcases Nat.lt_or_ge i 2 with g | g
    · interval_cases i
      · exact (S f hf).2.1
      · rw [(S f hf).1]; norm_num
    · have := (E (34 - i) (by omega) (by omega) f hf).1
      rw [show 35 * f + 34 - (34 - i) = 35 * f + i by omega] at this
      exact this.trans (by norm_num)
  · have hlt : TV < XX ^ (TV + 140) := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (by omega : TV ≤ TV + 140))
    conv_lhs => rw [sum_digits (X := XX) (by norm_num) TV (TV + 140) hlt]
    exact sum_congr rfl fun j _ => by rw [lan_eq]
  · intro f hf m hm
    exact (E m (by omega) (by omega) f hf).2
  · intro m hm d hd
    have h4' : |(cb:ℝ) - 1073741824| + lcOf sg ≤ 1073741824 := by have := absd_eq cb 1073741824; push_cast at this; rw [← this]; exact_mod_cast h4
    have h5' : (68719476736 * (p * p) + (|(cb:ℝ) - 1073741824| + lcOf sg) * (|(cb:ℝ) - 1073741824| + lcOf sg) : ℝ) ≤ 1152921504606846976 := by
      have := absd_eq cb 1073741824; push_cast at this; rw [← this]; exact_mod_cast h5
    have hu : |(cb:ℝ) / 2 ^ 30 - 1 + d| * 1073741824 ≤ |(cb:ℝ) - 1073741824| + lcOf sg := by
      have e : ((cb:ℝ) / 2 ^ 30 - 1 + d) * 1073741824 = ((cb:ℝ) - 1073741824) + d * 2 ^ 30 := by ring
      have := congrArg abs e
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1073741824)] at this
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2 ^ 30)]; linarith
    refine loc1_sound hm (allB_iff h6 m hm) ?_ ?_
    · refine le_of_mul_le_mul_right (hu.trans (h4'.trans ?_)) (by norm_num : (0:ℝ) < 1073741824); norm_num
    · have hq := mul_self_le_mul_self (by positivity) hu
      rw [← sq_abs ((cb:ℝ) / 2 ^ 30 - 1 + d)]
      generalize |(cb:ℝ) / 2 ^ 30 - 1 + d| = v at *
      have : (68719476736 * (p * p) : ℝ) + (v * 1073741824) * (v * 1073741824) ≤ 1152921504606846976 := by linarith
      nlinarith
end SigmaFourteen.PartB
