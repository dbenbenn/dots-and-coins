import Solutions.Sigma15.SxDef
/-!
# Up to 16384 tiles: deposits of a function of tails
Copy of `NumGood3.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF
open SigmaFifteen.Num hiding sq
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

variable {F : Fmt}
/-! ### Whole turns -/
/-- deposits at the grid angles `i + 1, …, i + m`, given as functions of the angle -/
def Acc.loop (F : Fmt) (sg : Bool) (g0 g1 h κ : ℕ → ℕ) : ℕ → ℕ → Acc → Acc
  | 0, _, A => A
  | m + 1, i, A => Acc.loop F sg g0 g1 h κ m (i + 1) (A.inner F sg i (g0 (i + 1)) (g1 (i + 1)) (h (i + 1)) (κ (i + 1)))

theorem Acc.loop_eq (F : Fmt) (sg : Bool) (g0 g1 h κ : ℕ → ℕ) (m i : ℕ) (A : Acc) : Acc.loop F sg g0 g1 h κ m i A =
    ⟨A.U0, A.U1, A.V0 + ∑ j ∈ range m, sput F sg (g0 (i + j + 1)) (h (i + j + 1)) (i + j), A.V1 + ∑ j ∈ range m, sput F sg (g1 (i + j + 1)) (h (i + j + 1)) (i + j),
      A.DL + ∑ j ∈ range m, put F (κ (i + j + 1)) (i + j), A.RS, A.R, A.C⟩ := by
  induction m generalizing i A with
  | zero => simp [Acc.loop]
  | succ m ih =>
    have e : ∀ j, i + 1 + j = i + (j + 1) := fun j => by omega
    rw [Acc.loop, ih]
    simp only [Acc.inner, add', sum_range_succ', e, add_zero]
    congr 1 <;> ring

/-- the first deposit, with or without a run of full tiles -/
def Acc.start (F : Fmt) (sg run : Bool) (i0 t0 t1 k0 : ℕ) (A : Acc) : Acc := cond run ((A.first F sg i0 t0 t1 k0).run F sg i0) (A.first F sg i0 t0 t1 k0)

/-- **Deposits of a function of tails** `T p`: for the tiles up to `i0` it is `t + δ` plus full tiles (`run`), it vanishes after `i0 + m`, and in between it is near `g - h`.
The error of the length is released in the first tile, so only the tails after a grid angle matter. -/
theorem good_tails1 (hF : F.OK) (sg run : Bool) {i0 m : ℕ} (hm : m ≤ F.n) (him : i0 + m ≤ 4 * F.n) {t0 t1 k0 : ℕ} {g0 g1 h κ : ℕ → ℕ}
    (bt0 : t0 ≤ 2 ^ 48) (bt1 : t1 ≤ 2 ^ 48) (bk : k0 ≤ 2 ^ 48) (bg : ∀ x, i0 < x → x ≤ i0 + m → g0 x ≤ 2 ^ 48 ∧ g1 x ≤ 2 ^ 48 ∧ h x ≤ 2 ^ 48 ∧ κ x ≤ 2 ^ 48)
    {D : ℝ → ℤ → ℝ} {T : ℝ → ℝ → ℝ} (hT : ∀ p ∈ Set.Icc (0 : ℝ) 1, (∀ i : ℤ, D p i = (T p i - T p (i + 1)) / F.T) ∧ (∀ x : ℤ, (i0 + m : ℤ) < x → T p x = 0) ∧
      ∃ δ : ℝ, |δ| ≤ k0 ∧ (∀ x : ℤ, x ≤ i0 → T p x = (1 - p) * t0 + p * t1 + (if run then ((i0 : ℝ) - x) * F.T else 0) + δ) ∧
        ∀ x : ℕ, i0 < x → x ≤ i0 + m → |T p x - ((1 - p) * ((g0 x : ℝ) - h x) + p * ((g1 x : ℝ) - h x))| ≤ κ x) :
    Good F (m + 2) (Acc.loop F sg g0 g1 h κ m i0 (Acc.zero.start F sg run i0 t0 t1 k0)) fun p i => sgn sg * (turns F.n MW (D p) i - if run then 5 else 0) := by
  have hn : 0 < F.n := by have := hF.n64; omega
  have hTp : (0 : ℝ) < F.T := by exact_mod_cast hF.tile_pos
  rw [Acc.loop_eq]
  have z0 : ∀ i, (Acc.zero.start F sg run i0 t0 t1 k0).U0 i = sgz sg * ((t0 : ℤ) - (0 : ℕ)) * tat F.n i0 i := fun i => by cases run <;> simp [Acc.start, Acc.zero, Acc.first, Acc.run, sput]
  have z1 : ∀ i, (Acc.zero.start F sg run i0 t0 t1 k0).U1 i = sgz sg * ((t1 : ℤ) - (0 : ℕ)) * tat F.n i0 i := fun i => by cases run <;> simp [Acc.start, Acc.zero, Acc.first, Acc.run, sput]
  have z2 : ∀ i, (Acc.zero.start F sg run i0 t0 t1 k0).RS i = k0 * tat F.n i0 i := fun i => by cases run <;> simp [Acc.start, Acc.zero, Acc.first, Acc.run, put]
  have z3 : ∀ i, (Acc.zero.start F sg run i0 t0 t1 k0).R i = (if run then sgz sg else 0) * ∑ j ∈ range i0, tat F.n j i := fun i => by
    cases run <;> simp [Acc.start, Acc.zero, Acc.first, Acc.run, runs]
  have z4 : (Acc.zero.start F sg run i0 t0 t1 k0).V0 = 0 ∧ (Acc.zero.start F sg run i0 t0 t1 k0).V1 = 0 ∧ (Acc.zero.start F sg run i0 t0 t1 k0).DL = 0 ∧ (Acc.zero.start F sg run i0 t0 t1 k0).C = 0 := by
    cases run <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨y0, y1, y2, y3⟩ := z4
  have v0 : ∀ (g : ℕ → ℕ) (i : ℤ), (0 + ∑ j ∈ range m, sput F sg (g (i0 + j + 1)) (h (i0 + j + 1)) (i0 + j)) i = ∑ j ∈ range m, sgz sg * ((g (i0 + j + 1) : ℤ) - h (i0 + j + 1)) * tat F.n (i0 + j) i := fun g i => by
    simp [sput, Finset.sum_apply]
  have v1 : ∀ i : ℤ, (0 + ∑ j ∈ range m, put F (κ (i0 + j + 1)) (i0 + j)) i = ∑ j ∈ range m, (κ (i0 + j + 1) : ℤ) * tat F.n (i0 + j) i := fun i => by
    simp [put, Finset.sum_apply]
  rw [y0, y1, y2, y3]
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩, fun p hp => ?_⟩
  · dsimp only; simp only [z0, tat_per]
  · dsimp only; simp only [z1, tat_per]
  · dsimp only; simp only [v0, tat_per]
  · dsimp only; simp only [v0, tat_per]
  · dsimp only; simp only [v1, tat_per]
  · dsimp only; simp only [z2, tat_per]
  · dsimp only; simp only [z3, tat_per]
  · dsimp only; rw [v1]; exact sum_nonneg fun j _ => mul_nonneg (Int.natCast_nonneg _) (tat_nonneg _ _ _)
  · dsimp only; rw [z2]; exact mul_nonneg (Int.natCast_nonneg _) (tat_nonneg _ _ _)
  · simp only [digZ, z0, z1, z2, z3, v0, v1]
    obtain ⟨hD, h1, δ, hδ, h0, hκ⟩ := hT p hp
    set τ : ℕ → ℝ := fun x => (1 - p) * ((g0 x : ℝ) - h x) + p * ((g1 x : ℝ) - h x) with hτ
    set tp : ℝ := (1 - p) * t0 + p * t1 with htp
    set R : ℝ := if run then 1 else 0 with hR
    have hR' : ∀ x : ℝ, (if run then x else 0) = R * x := fun x => by rw [hR]; split_ifs <;> simp
    set T' : ℝ → ℝ := fun x => if x ≤ i0 then tp + R * ((i0 - x) * F.T) else if x ≤ i0 + m then τ ⌊x⌋₊ else 0 with hT'
    have c1 : ∀ x : ℤ, x ≤ i0 → T' x = tp + R * ((i0 - x) * F.T) := fun x hx => by
      simp only [hT']; rw [if_pos (by exact_mod_cast hx)]
    have c2 : ∀ x : ℕ, i0 < x → x ≤ i0 + m → T' x = τ x := fun x hx hx' => by
      simp only [hT']; rw [if_neg (by rw [not_le]; exact_mod_cast hx), if_pos (by exact_mod_cast hx'), Nat.floor_natCast]
    have c3 : ∀ x : ℤ, (i0 + m : ℤ) < x → T' x = 0 := fun x hx => by
      simp only [hT']; rw [if_neg (by rw [not_le]; exact_mod_cast (by omega : (i0 : ℤ) < x)), if_neg (by rw [not_le]; exact_mod_cast hx)]
    obtain ⟨X, ρ, hx⟩ := tails_dec1 (T := T p) (T' := T') (δ := δ) (κ₁ := k0) (lo := i0) (hi := i0 + m + 1) (κ := fun x => κ x.toNat) (j := i0) (by push_cast; rfl)
      (fun x hx => by
        have hx : x ≤ i0 := by exact_mod_cast hx
        rw [h0 x hx, c1 x hx, hR']; ring)
      (fun x hx => by
        have hx : (i0 : ℤ) + m + 1 ≤ x := by exact_mod_cast hx
        rw [h1 x (by omega), c3 x (by omega), sub_zero])
      (fun x hx hx' => by
        have hx : (i0 : ℤ) < x := by exact_mod_cast hx
        have hx' : x < (i0 : ℤ) + m + 1 := by exact_mod_cast hx'
        obtain ⟨y, rfl⟩ : ∃ y : ℕ, x = y := ⟨x.toNat, by omega⟩
        have := hκ y (by omega) (by omega)
        rw [Int.cast_natCast, c2 y (by omega) (by omega), Int.toNat_natCast]
        exact this)
      hδ
    -- the model string
    have hy : ∀ i : ℤ, T' i - T' (i + 1) = (tp * sng i0 i + ∑ j ∈ range m, τ (i0 + j + 1) * sng (i0 + j + 1 : ℕ) i) - ∑ j ∈ range m, τ (i0 + j + 1) * sng (i0 + j : ℕ) i +
        R * F.T * blw i0 i := fun i => by
      have s1 := sum_sng (i0 + 1) m τ i
      have s2 := sum_sng i0 m (fun x => τ (x + 1)) i
      simp only [show ∀ j, i0 + 1 + j = i0 + j + 1 from fun j => by omega] at s1
      rw [s1, s2]
      have ec : ((i : ℝ) + 1) = ((i + 1 : ℤ) : ℝ) := by push_cast; ring
      unfold sng blw
      rw [ec]
      simp only [Nat.cast_add, Nat.cast_one]
      rcases lt_trichotomy i i0 with h | h | h
      · rw [c1 _ h.le, c1 (i + 1) (by omega), if_neg (show ¬ (i = (i0 : ℤ)) by omega), if_neg (show ¬ ((i0 : ℤ) + 1 ≤ i ∧ i < i0 + 1 + m) by omega), if_neg (show ¬ ((i0 : ℤ) ≤ i ∧ i < i0 + m) by omega), if_pos (show i < (i0 : ℤ) by omega)]; push_cast; ring
      · rw [if_pos (show i = (i0 : ℤ) by omega), if_neg (show ¬ ((i0 : ℤ) + 1 ≤ i ∧ i < i0 + 1 + m) by omega), if_neg (show ¬ (i < (i0 : ℤ)) by omega), c1 _ h.le]
        have e : (i : ℝ) = i0 := by exact_mod_cast h
        by_cases hm0 : m = 0
        · rw [c3 (i + 1) (by omega), if_neg (show ¬ ((i0 : ℤ) ≤ i ∧ i < i0 + m) by omega), e]; ring
        · rw [if_pos (show (i0 : ℤ) ≤ i ∧ i < i0 + m by omega), show i + 1 = ((i0 + 1 : ℕ) : ℤ) by push_cast; omega, Int.cast_natCast, c2 _ (by omega) (by omega), show i.toNat = i0 by omega, e]; ring
      · rw [if_neg (show ¬ (i = (i0 : ℤ)) by omega), if_neg (show ¬ (i < (i0 : ℤ)) by omega)]
        obtain ⟨y, rfl⟩ : ∃ y : ℕ, i = y := ⟨i.toNat, by omega⟩
        rw [show ((y : ℤ) + 1) = ((y + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        by_cases h5 : y ≤ i0 + m
        · rw [Int.cast_natCast, c2 y (by omega) h5, if_pos (show (i0 : ℤ) + 1 ≤ y ∧ (y : ℤ) < i0 + 1 + m by omega)]
          by_cases h6 : y + 1 ≤ i0 + m
          · rw [Int.cast_natCast, c2 (y + 1) (by omega) h6, if_pos (show (i0 : ℤ) ≤ y ∧ (y : ℤ) < i0 + m by omega)]; ring
          · rw [c3 _ (by omega), if_neg (show ¬ ((i0 : ℤ) ≤ y ∧ (y : ℤ) < i0 + m) by omega)]; ring
        · rw [c3 _ (by omega), c3 _ (by omega), if_neg (show ¬ ((i0 : ℤ) + 1 ≤ y ∧ (y : ℤ) < i0 + 1 + m) by omega), if_neg (show ¬ ((i0 : ℤ) ≤ y ∧ (y : ℤ) < i0 + m) by omega)]; ring
    have hdl : ∀ i : ℤ, (if (i0 : ℝ) < i + 1 ∧ (i : ℝ) + 1 < i0 + m + 1 then (κ (i + 1).toNat : ℝ) else 0) = ∑ j ∈ range m, (κ (i0 + j + 1) : ℝ) * sng (i0 + j : ℕ) i := fun i => by
      rw [sum_sng i0 m (fun x => (κ (x + 1) : ℝ)) i]
      have : ((i0 : ℝ) < i + 1 ∧ (i : ℝ) + 1 < i0 + m + 1) ↔ ((i0 : ℤ) ≤ i ∧ i < i0 + m) := by
        constructor
        · rintro ⟨a, b⟩
          have a : (i0 : ℤ) < i + 1 := by exact_mod_cast a
          have b : i + 1 < (i0 : ℤ) + m + 1 := by exact_mod_cast b
          omega
        · rintro ⟨a, b⟩
          exact ⟨by exact_mod_cast (by omega : (i0 : ℤ) < i + 1), by exact_mod_cast (by omega : i + 1 < (i0 : ℤ) + m + 1)⟩
      simp only [this]
      split_ifs with h
      · rw [show (i + 1).toNat = i.toNat + 1 by omega]
      · rfl
    have hrs : ∀ i : ℤ, ers i0 k0 i = k0 * sng i0 i := fun i => by unfold ers sng; split_ifs <;> simp
    obtain ⟨X', ρ', hX, hx'⟩ := turns_dec (n := F.n) (M := MW) hn (x := fun i => T p i - T p (i + 1)) (y := fun i => T' i - T' (i + 1)) (E := X) (ρ := ρ) (fun i => (hx i).1)
      (fun i => (hx i).2.1) (fun i => (hx i).2.2) (fun i hi => by
        have h3 := (hx i).2.1
        rw [if_neg, abs_nonpos_iff] at h3
        · exact h3
        · rintro ⟨a, b⟩
          have a : (i0 : ℤ) < i + 1 := by exact_mod_cast a
          have b : i + 1 < (i0 : ℤ) + m + 1 := by exact_mod_cast b
          rw [abs_of_nonneg (by omega)] at hi
          simp only [MW] at hi; push_cast at hi; omega)
    have sg1 : |sgn sg| = 1 := by cases sg <;> simp [sgn]
    have tD : ∀ i, turns F.n MW (D p) i = turns F.n MW (fun i => T p i - T p (i + 1)) i / F.T := fun i => by
      rw [show D p = fun i : ℤ => (F.T : ℝ)⁻¹ * (T p i - T p (i + 1)) from funext fun i => by rw [hD]; field_simp, turns_smul]; field_simp
    have hR5 : (if run then (5 : ℝ) else 0) = R * 5 := hR' 5
    have hRz : (((if run then sgz sg else 0 : ℤ)) : ℝ) = sgn sg * R := by rw [hR]; split_ifs <;> simp [sgz_cast]
    have tat1 : ∀ (j : ℕ) (i : ℤ), tat F.n (j + 1) i = tat F.n j (i - 1) := fun j i => by
      unfold tat; rw [show i - ((j + 1 : ℕ) : ℤ) = i - 1 - j by push_cast; ring]
    refine ⟨fun i => sgn sg * X' i / F.T, fun i => sgn sg * ρ' i / F.T, fun i => by simp only [hX], fun i => ⟨?_, ?_, ?_⟩⟩
    · simp only
      rw [tD, (hx' i).1, funext hy, turns_add, turns_sub, turns_add, turns_smul, turns_smul, turns_sum, turns_sum, turns_blw hn (by omega), turns_sng hn (by omega), hR5]
      have e1 : ∑ j ∈ range m, turns F.n MW (fun i => τ (i0 + j + 1) * sng (i0 + j + 1 : ℕ) i) i = ∑ j ∈ range m, τ (i0 + j + 1) * tat F.n (i0 + j) (i - 1) :=
        sum_congr rfl fun j hj => by rw [mem_range] at hj; rw [turns_smul, turns_sng hn (by omega), tat1]
      have e2 : ∑ j ∈ range m, turns F.n MW (fun i => τ (i0 + j + 1) * sng (i0 + j : ℕ) i) i = ∑ j ∈ range m, τ (i0 + j + 1) * tat F.n (i0 + j) i :=
        sum_congr rfl fun j hj => by rw [mem_range] at hj; rw [turns_smul, turns_sng hn (by omega)]
      rw [e1, e2]
      have e3 : ∀ y : ℤ, ∑ j ∈ range m, τ (i0 + j + 1) * tat F.n (i0 + j) y = (1 - p) * ∑ j ∈ range m, ((g0 (i0 + j + 1) : ℝ) - h (i0 + j + 1)) * tat F.n (i0 + j) y +
          p * ∑ j ∈ range m, ((g1 (i0 + j + 1) : ℝ) - h (i0 + j + 1)) * tat F.n (i0 + j) y := fun y => by
        rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by simp only [hτ]; ring
      rw [e3, e3]
      push_cast
      have hz : ∀ (g : ℕ → ℕ) (y : ℤ), ∑ j ∈ range m, ((sgz sg : ℤ) : ℝ) * ((g (i0 + j + 1) : ℝ) - h (i0 + j + 1)) * tat F.n (i0 + j) y =
          sgn sg * ∑ j ∈ range m, ((g (i0 + j + 1) : ℝ) - h (i0 + j + 1)) * tat F.n (i0 + j) y := fun g y => by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [sgz_cast]; ring
      rw [hz, hz, hz, hz]
      have hRz' : (if run then ((sgz sg : ℤ) : ℝ) else 0) = sgn sg * R := by rw [← hRz]; split_ifs <;> simp
      rw [hRz', sgz_cast, htp]
      field_simp; ring
    · have := (hx' i).2.1
      simp only
      rw [abs_div, abs_mul, sg1, one_mul, abs_of_pos hTp]
      refine div_le_div_of_nonneg_right (this.trans (le_of_eq ?_)) hTp.le
      rw [funext hdl, turns_sum]; simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      exact sum_congr rfl fun j hj => by rw [mem_range] at hj; rw [turns_smul, turns_sng hn (by omega)]
    · have := (hx' i).2.2
      simp only
      rw [abs_div, abs_mul, sg1, one_mul, abs_of_pos hTp]
      refine div_le_div_of_nonneg_right (this.trans (le_of_eq ?_)) hTp.le
      rw [funext hrs, turns_smul, turns_sng hn (by omega)]; push_cast; rfl
/-- **Deposits of a function of tails** `T p`: for the tiles up to `i0` it is `t + δ` plus full tiles (`run`), it vanishes after `i0 + m`, and in between it is near `g - h`. -/
theorem good_tails (hF : F.OK) (sg run : Bool) {i0 m : ℕ} (hm : m ≤ F.n) (him : i0 + m ≤ 4 * F.n) {t0 t1 k0 : ℕ} {g0 g1 h κ : ℕ → ℕ}
    (bt0 : t0 ≤ 2 ^ 48) (bt1 : t1 ≤ 2 ^ 48) (bk : k0 ≤ 2 ^ 48) (bg : ∀ x, i0 < x → x ≤ i0 + m → g0 x ≤ 2 ^ 48 ∧ g1 x ≤ 2 ^ 48 ∧ h x ≤ 2 ^ 48 ∧ κ x ≤ 2 ^ 48)
    {D : ℝ → ℤ → ℝ} {T : ℝ → ℝ → ℝ} (hT : ∀ p ∈ Set.Icc (0 : ℝ) 1, (∀ i : ℤ, D p i = (T p i - T p (i + 1)) / F.T) ∧ (∀ x : ℤ, (i0 + m : ℤ) < x → T p x = 0) ∧
      ∃ δ : ℝ, |δ| ≤ k0 ∧ (∀ x : ℤ, x ≤ i0 → T p x = (1 - p) * t0 + p * t1 + (if run then ((i0 : ℝ) - x) * F.T else 0) + δ) ∧
        ∀ x : ℕ, i0 < x → x ≤ i0 + m → |T p x - ((1 - p) * ((g0 x : ℝ) - h x) + p * ((g1 x : ℝ) - h x))| ≤ κ x ∧
          |δ - (T p x - ((1 - p) * ((g0 x : ℝ) - h x) + p * ((g1 x : ℝ) - h x)))| ≤ κ x) :
    Good F (m + 2) (Acc.loop F sg g0 g1 h κ m i0 (Acc.zero.start F sg run i0 t0 t1 k0)) fun p i => sgn sg * (turns F.n MW (D p) i - if run then 5 else 0) := by
  refine good_tails1 (T := T) hF sg run hm him bt0 bt1 bk bg fun p hp => ?_
  obtain ⟨h1, h2, δ, h3, h4, h5⟩ := hT p hp
  exact ⟨h1, h2, δ, h3, h4, fun x a b => (h5 x a b).1⟩
end SigmaFifteen.NF
