import Solutions.Sigma15.PrStr2
/-!
# The compiled checker for pairs: accepted strings have the properties of the bound
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Pr
open MeasureTheory SigmaFourteen Finset Tile

theorem split_g {K : ℕ} (hK : 0 < K) {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) : ∃ s < K, ∃ δ ∈ Set.Icc (0 : ℝ) 1, K * g = s + δ := by
  have hK' : (0 : ℝ) < K := by positivity
  obtain ⟨g0, g1⟩ := hg
  rcases g1.lt_or_eq with h | rfl
  · have h0 : 0 ≤ K * g := by positivity
    refine ⟨⌊K * g⌋₊, (Nat.floor_lt h0).2 (by nlinarith), K * g - ⌊K * g⌋₊, ⟨sub_nonneg.2 (Nat.floor_le h0), by linarith [Nat.lt_floor_add_one (K * g)]⟩, by ring⟩
  · exact ⟨K - 1, by omega, 1, ⟨zero_le_one, le_rfl⟩, by rw [Nat.cast_sub hK]; push_cast; ring⟩

theorem div_bd {x c D : ℝ} {b : ℤ} {U : ℕ} (hD : 0 < D) (hU : 0 < U) (h : U * |x| ≤ D * b) (e : c = x / D) : |c| ≤ (b : ℝ) / U := by
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  rw [e, abs_div, abs_of_pos hD, div_le_div_iff₀ hD hU']; linarith

section idx
variable {n K : ℕ} (hn : 0 < n) (hK : 0 < K) (i : ℤ) (a : Array ℤ)
include hn hK
theorem ix_mod : ((K * pl n i : ℕ) : ℤ) ≡ K * i [ZMOD (K * n : ℕ)] := by push_cast; exact (pl_mod hn i).mul_left' 
theorem ix0 : gi a (K * pl n i) = zi (K * n) a (K * i) := by
  rw [← zz (by positivity) a (ix_mod hn hK i), Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left (pl_lt hn i) hK)]
theorem ixa (t : ℕ) : gi a ((K * pl n i + t) % (K * n)) = zi (K * n) a (K * i + t) := zz (by positivity) a (by push_cast; exact_mod_cast (ix_mod hn hK i).add_right t)
theorem ixJ (t : ℕ) : gi a (((K * pl n i + K) % (K * n) + t) % (K * n)) = zi (K * n) a (K * (i + 1) + t) := by
  rw [Nat.mod_add_mod, add_assoc, ixa hn hK]; congr 1; push_cast; ring
theorem ixn (t : ℕ) : gi a ((pl n i + t) % n) = zi n a (i + t) := zz hn a (by push_cast; exact (pl_mod hn i).add_right t)
end idx

section
variable {n K : ℕ} {T : ℤ} {FD FN : Fs} {p : ℝ} {E ρ E' ρ' : ℤ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {f h : ℝ → Ω → ℝ} (hn : 0 < n) (hK : 0 < K) (hT : 0 < T) (hf : Ind f) (hh : Ind h) (hp : p ∈ Set.Icc (0 : ℝ) 1)
  (H : Fine (K * n) T FD p (fun j => dig μ (K * n) f j) E ρ) (H' : Fine (K * n) T FN p (fun j => dig μ (K * n) h j) E' ρ')
include hn hK hT hf hh hp H H'

theorem form_at {U : ℕ} (hU : 0 < U) {tn : ℤ} (ht : 0 ≤ tn) {w wt : Array ℤ} (i : ℤ) (hc : formAt n K T U (FD.x (K * n) K T) (FN.x (K * n) K T) tn w wt (pl n i) = true) :
    √(varE (tn / 1024) (dig μ n f i) (dig μ n h i)) ≤ re n U w i ∧ ∀ g ∈ Set.Icc (0 : ℝ) 1, √(varE (tn / 1024) (dig μ n f (i + g)) (dig μ n h (i + g))) ≤ re n U wt i := by
  have hK' : (0 : ℝ) < K := by positivity
  have hD : 0 < (K : ℤ) * T := by positivity
  have hU' : (0 : ℤ) < U := by exact_mod_cast hU
  have N0 : 0 < K * n := by positivity
  simp only [formAt, Bool.and_eq_true, allLt_iff, ix0 hn hK, ixa hn hK, add_assoc (K * pl n i)] at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨p0, p1⟩ := hp
  have p1' := sub_nonneg.2 p1
  constructor
  · refine (vOK_ok hU' hD ht h1 (dig_mem μ hh _).1 (q4_ok ht (w1 := 1 - p) (w2 := p) (w3 := 0) (w4 := 0) p1' p0 le_rfl le_rfl (by ring) ?_ ?_)).trans (le_of_eq rfl)
    · have := tile_err μ hn hK hT hf ⟨p0, p1⟩ H (K * i)
      rw [(x_ok T FD N0 hK _).1, (x_ok T FD N0 hK _).2.1]
      rw [show ((K * i : ℤ) : ℝ) / K = i by push_cast; field_simp] at this
      unfold lp at this
      push_cast; rw [show ∀ x y z w : ℝ, x + y + 0 * z + 0 * w = x + y from fun x y z w => by ring]; exact this
    · have := tile_err μ hn hK hT hh ⟨p0, p1⟩ H' (K * i)
      rw [(x_ok T FN N0 hK _).1, (x_ok T FN N0 hK _).2.1]
      rw [show ((K * i : ℤ) : ℝ) / K = i by push_cast; field_simp] at this
      unfold lp at this
      push_cast; rw [show ∀ x y z w : ℝ, x + y + 0 * z + 0 * w = x + y from fun x y z w => by ring]; exact this
  · intro g hg
    obtain ⟨s, hs, δ, hδ, e⟩ := split_g hK hg
    have e' : (i : ℝ) + g = (((K * i + s : ℤ) : ℝ) + δ) / K := by push_cast; field_simp; linarith
    rw [e']
    have h2 := h2 s hs
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc] at h2
    obtain ⟨δ0, δ1⟩ := hδ
    have δ1' := sub_nonneg.2 δ1
    refine (vOK_ok hU' hD ht h2 (dig_mem μ hh _).1 (q4_ok ht (w1 := (1 - p) * (1 - δ)) (w2 := p * (1 - δ)) (w3 := (1 - p) * δ) (w4 := p * δ) (by positivity) (by positivity) (by positivity) (by positivity) (by ring) ?_ ?_)).trans (le_of_eq rfl)
    · have := turn_err μ hn hK hT hf ⟨p0, p1⟩ H (K * i + s) ⟨δ0, δ1⟩
      rw [(x_ok T FD N0 hK _).1, (x_ok T FD N0 hK _).2.1, (x_ok T FD N0 hK _).1, (x_ok T FD N0 hK _).2.1]
      unfold lp at this
      push_cast at this ⊢
      refine le_trans (le_of_eq ?_) this
      congr 1; ring
    · have := turn_err μ hn hK hT hh ⟨p0, p1⟩ H' (K * i + s) ⟨δ0, δ1⟩
      rw [(x_ok T FN N0 hK _).1, (x_ok T FN N0 hK _).2.1, (x_ok T FN N0 hK _).1, (x_ok T FN N0 hK _).2.1]
      unfold lp at this
      push_cast at this ⊢
      refine le_trans (le_of_eq ?_) this
      congr 1; ring
end

/-- the derived strings of the second partner -/
theorem ug_at {n K : ℕ} {T : ℤ} {F : Fs} {X : Fx} {S0 S1 : Array ℤ} {s : Str} (hn : 0 < n) (hK : 0 < K) {U : ℕ} (hU : 0 < U) (i : ℤ) (hc : digAt n K T U F X S0 S1 s (pl n i) = true) :
    (max |re n U s.m0 i| |re n U s.m1 i| + max |re n U s.ec (i + 1) - re n U s.ec i| |re n U s.ec i - re n U s.ec (i - 1)| ≤ re n U s.u i) ∧
    (max |re n U s.m0 (i + 1) - re n U s.m0 i| |re n U s.m1 (i + 1) - re n U s.m1 i| + max |re n U s.ec (i + 2) - 2 * re n U s.ec (i + 1) + re n U s.ec i| |re n U s.ec (i + 1) - 2 * re n U s.ec i + re n U s.ec (i - 1)| ≤ re n U s.g i) := by
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  have y0 : ∀ a : Array ℤ, gi a (pl n i) = zi n a i := fun a => rfl
  have y1 : ∀ a : Array ℤ, gi a ((pl n i + 1) % n) = zi n a (i + 1) := fun a => ixn hn hK i a 1
  have y2 : ∀ a : Array ℤ, gi a ((pl n i + 2) % n) = zi n a (i + 2) := fun a => ixn hn hK i a 2
  have ym : ∀ a : Array ℤ, gi a ((pl n i + (n - 1)) % n) = zi n a (i - 1) := fun a => by
    rw [ixn hn hK, show i + ((n - 1 : ℕ) : ℤ) = i - 1 + n by rw [Nat.cast_sub hn]; push_cast; ring, zi_per]
  simp only [digAt, Bool.and_eq_true, decide_eq_true_eq, y0, y1, y2, ym] at hc
  obtain ⟨⟨-, c6⟩, c7⟩ := hc
  constructor
  · have c6 : (max |(zi n s.m0 i : ℝ)| |(zi n s.m1 i : ℝ)| + max |(zi n s.ec (i + 1) - zi n s.ec i : ℝ)| |(zi n s.ec i - zi n s.ec (i - 1) : ℝ)| : ℝ) ≤ zi n s.u i := by
      have : ((max (iabs (zi n s.m0 i)) (iabs (zi n s.m1 i)) + max (iabs (zi n s.ec (i + 1) - zi n s.ec i)) (iabs (zi n s.ec i - zi n s.ec (i - 1))) : ℤ) : ℝ) ≤ (zi n s.u i : ℝ) := by exact_mod_cast c6
      push_cast [iabsR] at this; exact this
    show max |(zi n s.m0 i : ℝ) / U| |(zi n s.m1 i : ℝ) / U| + max |(zi n s.ec (i + 1) : ℝ) / U - (zi n s.ec i : ℝ) / U| |(zi n s.ec i : ℝ) / U - (zi n s.ec (i - 1) : ℝ) / U| ≤ (zi n s.u i : ℝ) / U
    simp only [← sub_div, abs_div, abs_of_pos hU', max_div_div_right hU'.le, ← add_div]
    exact div_le_div_of_nonneg_right c6 hU'.le
  · have c7 : (max |(zi n s.m0 (i + 1) - zi n s.m0 i : ℝ)| |(zi n s.m1 (i + 1) - zi n s.m1 i : ℝ)| + max |(zi n s.ec (i + 2) - 2 * zi n s.ec (i + 1) + zi n s.ec i : ℝ)| |(zi n s.ec (i + 1) - 2 * zi n s.ec i + zi n s.ec (i - 1) : ℝ)| : ℝ) ≤ zi n s.g i := by
      have : ((max (iabs (zi n s.m0 (i + 1) - zi n s.m0 i)) (iabs (zi n s.m1 (i + 1) - zi n s.m1 i)) + max (iabs (zi n s.ec (i + 2) - 2 * zi n s.ec (i + 1) + zi n s.ec i)) (iabs (zi n s.ec (i + 1) - 2 * zi n s.ec i + zi n s.ec (i - 1))) : ℤ) : ℝ) ≤ (zi n s.g i : ℝ) := by exact_mod_cast c7
      push_cast [iabsR] at this; exact this
    show max |(zi n s.m0 (i + 1) : ℝ) / U - (zi n s.m0 i : ℝ) / U| |(zi n s.m1 (i + 1) : ℝ) / U - (zi n s.m1 i : ℝ) / U| + max |(zi n s.ec (i + 2) : ℝ) / U - 2 * ((zi n s.ec (i + 1) : ℝ) / U) + (zi n s.ec i : ℝ) / U| |(zi n s.ec (i + 1) : ℝ) / U - 2 * ((zi n s.ec i : ℝ) / U) + (zi n s.ec (i - 1) : ℝ) / U| ≤ (zi n s.g i : ℝ) / U
    simp only [mul_div_assoc', ← sub_div, ← add_div, abs_div, abs_of_pos hU', max_div_div_right hU'.le]
    exact div_le_div_of_nonneg_right c7 hU'.le

/-- the integral over a part of a tile -/
theorem exc_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {f : ℝ → Ω → ℝ} (hf : Ind f) (n : ℕ) (i : ℤ) {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    |exc μ n f i g| ≤ dig μ n f i * (1 - dig μ n f i) := by
  obtain ⟨t, ht, δ, hδ, e⟩ := exc_fine μ one_pos hf (n := n) i hg
  obtain rfl : t = 0 := by omega
  simpa using e
theorem part_at {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℝ → Ω → ℝ} (hf : Ind f) {n K U : ℕ} {T : ℤ} (hD : (0 : ℝ) < K * T) (hU : 0 < U) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {i m0 m1 e ec eh : ℤ} (hb : |(K * T : ℝ) * dig μ n f i - lp p m0 m1| ≤ (e : ℝ)) (h : partOK (K * T) U m0 m1 e ec eh = true) {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    |exc μ n f i g - (ec : ℝ) / U| ≤ (eh : ℝ) / U := by
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  have h1 := exc_le μ hf n i hg
  set d := dig μ n f i
  have key : U * (d * (1 - d)) ≤ eh - |(ec : ℝ)| := by
    simp only [partOK, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · have h : ((U : ℤ) : ℝ) ≤ ((4 * (eh - iabs ec) : ℤ) : ℝ) := by exact_mod_cast h
      push_cast [iabsR] at h
      have : d * (1 - d) ≤ 1 / 4 := by nlinarith [sq_nonneg (d - 1 / 2)]
      nlinarith
    · have q : (4 * (((K * T : ℤ) : ℝ) * (1048576 * ((K * T) * d) + (0 : ℤ) * (0 : ℤ) * 0) - (1024 * ((K * T) * d) + (0 : ℤ) * 0) ^ 2) : ℝ) ≤ q4 (K * T) 0 m0 m1 m0 m1 0 0 0 0 e 0 := by
        refine q4_ok (d := (K * T) * d) (e := 0) le_rfl (w1 := 1 - p) (w2 := p) (w3 := 0) (w4 := 0) (by linarith [hp.2]) hp.1 le_rfl le_rfl (by ring) ?_ (by simp)
        simpa [lp] using hb
      have h : ((U * q4 (K * T) 0 m0 m1 m0 m1 0 0 0 0 e 0 : ℤ) : ℝ) ≤ ((4 * 1048576 * ((K * T) * (K * T)) * (eh - iabs ec) : ℤ) : ℝ) := by exact_mod_cast h
      push_cast [iabsR] at h q
      have q := mul_le_mul_of_nonneg_left q hU'.le
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 4 * 1048576 * ((K * T) * (K * T)) by positivity)
      refine le_trans (le_of_eq ?_) (q.trans (h.trans (le_of_eq ?_))) <;> ring
  rw [le_div_iff₀ hU', ← abs_of_pos hU', ← abs_mul, abs_of_pos hU', sub_mul, div_mul_cancel₀ _ hU'.ne']
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos hU']
  nlinarith

section
variable {n K : ℕ} {T : ℤ} {F : Fs} {p : ℝ} {E ρ : ℤ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {f : ℝ → Ω → ℝ} (hn : 0 < n) (hK : 0 < K) (hT : 0 < T) (hf : Ind f) (hp : p ∈ Set.Icc (0 : ℝ) 1)
  (H : Fine (K * n) T F p (fun j => dig μ (K * n) f j) E ρ) {U : ℕ} (hU : 0 < U) {S0 S1 : Array ℤ} {s : Str}
include hn hK hT hf hp H hU

/-- the digit part of a tile -/
theorem dig_at (hc : ∀ i : ℤ, digAt n K T U F (F.x (K * n) K T) S0 S1 s (pl n i) = true) (i : ℤ) :
    (let G := fun i : ℤ => (E (K * i + K - 1) + lp p (zi n S0 i) (zi n S1 i) / U) / (K * T); let R := dig μ n f i - lp p (re n U s.m0 i) (re n U s.m1 i) - (G i - G (i - 1))
      |G i| ≤ re n U s.dl i ∧ |R| ≤ re n U s.rs i) ∧ dig μ n f i ≤ re n U s.up i ∧ |dig μ n f (i + 1 : ℤ) - dig μ n f i| ≤ re n U s.st i ∧ (∀ g ∈ Set.Icc (0 : ℝ) 1, |exc μ n f i g - re n U s.ec i| ≤ re n U s.eh i) := by
  have hK' : (0 : ℝ) < K := by positivity
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  have hD : (0 : ℝ) < K * T := by positivity
  have N0 : 0 < K * n := by positivity
  have X := fun J => x_ok T F N0 hK J
  have y0 : ∀ a : Array ℤ, gi a (pl n i) = zi n a i := fun a => rfl
  have y1 : ∀ a : Array ℤ, gi a ((pl n i + 1) % n) = zi n a (i + 1) := fun a => ixn hn hK i a 1
  have y2 : ∀ a : Array ℤ, gi a ((pl n i + 2) % n) = zi n a (i + 2) := fun a => ixn hn hK i a 2
  have ym : ∀ a : Array ℤ, gi a ((pl n i + (n - 1)) % n) = zi n a (i - 1) := fun a => by
    rw [ixn hn hK, show i + ((n - 1 : ℕ) : ℤ) = i - 1 + n by rw [Nat.cast_sub hn]; push_cast; ring, zi_per]
  have z0 : ∀ a : Array ℤ, gi a ((K * pl n i + (K * n - 1)) % (K * n)) = zi (K * n) a (K * i - 1) := fun a => by
    rw [ixa hn hK, show (K : ℤ) * i + ((K * n - 1 : ℕ) : ℤ) = K * i - 1 + (K * n : ℕ) by rw [Nat.cast_sub N0]; push_cast; ring, zi_per]
  have z1 : ∀ a : Array ℤ, gi a ((K * pl n i + (K - 1)) % (K * n)) = zi (K * n) a (K * i + K - 1) := fun a => by
    rw [ixa hn hK, show (K : ℤ) * i + ((K - 1 : ℕ) : ℤ) = K * i + K - 1 by rw [Nat.cast_sub hK]; push_cast; ring]
  have z2 : ∀ a : Array ℤ, gi a (((K * pl n i + K) % (K * n) + (K - 1)) % (K * n)) = zi (K * n) a (K * (i + 1) + K - 1) := fun a => by
    rw [ixJ hn hK, show (K : ℤ) * (i + 1) + ((K - 1 : ℕ) : ℤ) = K * (i + 1) + K - 1 by rw [Nat.cast_sub hK]; push_cast; ring]
  have z3 : ∀ a : Array ℤ, gi a ((K * pl n i + K) % (K * n)) = zi (K * n) a (K * (i + 1)) := fun a => by rw [ixa hn hK]; congr 1; ring
  have z4 : ∀ (a : Array ℤ) (t : ℕ), gi a ((K * pl n i + t + (K * n - 1)) % (K * n)) = zi (K * n) a (K * i + t - 1) := fun a t => by
    rw [add_assoc, ixa hn hK, show (K : ℤ) * i + ((t + (K * n - 1) : ℕ) : ℤ) = K * i + t - 1 + (K * n : ℕ) by rw [Nat.cast_add, Nat.cast_sub N0]; push_cast; ring, zi_per]
  have cSe : ∀ (a : Array ℤ) (t : ℕ), cS (K * n) K a (K * pl n i) t = K * (∑ x ∈ range t, zi (K * n) a (K * i + x)) - t * sz (K * n) K a (K * i) := fun a t => by
    unfold cS sm; rw [sm_eq N0 K a (ix_mod hn hK i), sm_eq N0 K a (ix_mod hn hK i)]; rfl
  have eSe : ∀ t : ℕ, eS (K * n) K F (F.x (K * n) K T).r (K * pl n i) t =
      if t = 0 ∨ t = K then 0 else K * zi (K * n) F.dl (K * i + t - 1) + (K - t) * zi (K * n) F.dl (K * i - 1) + t * zi (K * n) F.dl (K * i + K - 1) + K * sz (K * n) K F.rs (K * i) := fun t => by
    unfold eS; rw [z4, z0, z1, ix0 hn hK, (X _).2.2.1]
  have hc := hc i
  simp only [digAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, allLt_iff, y0, y1, y2, ym, z0, z1, z2, z3, cSe, eSe, ix0 hn hK, ixa hn hK, (X _).1, (X _).2.1, (X _).2.2.1, (X _).2.2.2.1] at hc
  obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, -⟩, -⟩ := hc
  -- the tile
  have ti : ∀ i : ℤ, dig μ n f i = (lp p (sz (K * n) K F.m0 (K * i)) (sz (K * n) K F.m1 (K * i)) + (E (K * i + K - 1) - E (K * i - 1)) + ∑ t ∈ range K, ρ (K * i + t)) / (K * T) := fun i => by
    rw [← tile_eq μ hn hK hT hf hp H (K * i), mul_div_cancel_left₀ _ hD.ne']; congr 1; push_cast; field_simp
  have rs : ∀ i : ℤ, |∑ t ∈ range K, ρ (K * i + t)| ≤ (sz (K * n) K F.rs (K * i) : ℝ) := fun i => rest_ok μ hn hK hT hf hp H (K * i) le_rfl
  have c1 : (U * zi (K * n) F.dl (K * i + K - 1) + max |(zi n S0 i : ℝ)| |(zi n S1 i : ℝ)| : ℝ) ≤ K * T * zi n s.dl i := by simp only [← iabsR]; exact_mod_cast c1
  have c2 : (U * sz (K * n) K F.rs (K * i) + max |(U * sz (K * n) K F.m0 (K * i) - K * T * zi n s.m0 i - (zi n S0 i - zi n S0 (i - 1)) : ℝ)| |(U * sz (K * n) K F.m1 (K * i) - K * T * zi n s.m1 i - (zi n S1 i - zi n S1 (i - 1)) : ℝ)| : ℝ) ≤ K * T * zi n s.rs i := by
    have : ((U * sz (K * n) K F.rs (K * i) + max (iabs (U * sz (K * n) K F.m0 (K * i) - K * T * zi n s.m0 i - (zi n S0 i - zi n S0 (i - 1)))) (iabs (U * sz (K * n) K F.m1 (K * i) - K * T * zi n s.m1 i - (zi n S1 i - zi n S1 (i - 1)))) : ℤ) : ℝ) ≤ ((K * T * zi n s.rs i : ℤ) : ℝ) := by exact_mod_cast c2
    push_cast [iabsR] at this; exact this
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine div_bd (x := E (K * i + K - 1) + lp p (zi n S0 i) (zi n S1 i) / U) hD hU ?_ rfl
    have h1 := H.bE (K * i + K - 1)
    have h2 := lp_abs0 hp (le_max_left |(zi n S0 i : ℝ)| |(zi n S1 i : ℝ)|) (le_max_right _ _)
    refine le_trans ?_ c1
    have h3 := abs_add_le (E (K * i + K - 1)) (lp p (zi n S0 i) (zi n S1 i) / U)
    rw [abs_div, abs_of_pos hU'] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hU'.le
    rw [mul_add, mul_div_cancel₀ _ hU'.ne'] at h4
    have h5 := mul_le_mul_of_nonneg_left h1 hU'.le
    linarith
  · refine div_bd (x := (∑ t ∈ range K, ρ (K * i + t)) + lp p (U * sz (K * n) K F.m0 (K * i) - K * T * zi n s.m0 i - (zi n S0 i - zi n S0 (i - 1))) (U * sz (K * n) K F.m1 (K * i) - K * T * zi n s.m1 i - (zi n S1 i - zi n S1 (i - 1))) / U) hD hU ?_ ?_
    · have h1 := rs i
      have h2 := lp_abs0 hp (le_max_left |(U * sz (K * n) K F.m0 (K * i) - K * T * zi n s.m0 i - (zi n S0 i - zi n S0 (i - 1)) : ℝ)| |(U * sz (K * n) K F.m1 (K * i) - K * T * zi n s.m1 i - (zi n S1 i - zi n S1 (i - 1)) : ℝ)|) (le_max_right _ _)
      refine le_trans ?_ c2
      refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hU'.le).trans ?_
      rw [abs_div, abs_of_pos hU', mul_add, mul_div_cancel₀ _ hU'.ne']
      have h5 := mul_le_mul_of_nonneg_left h1 hU'.le
      linarith
    · beta_reduce
      rw [ti i, show (K : ℤ) * (i - 1) + K - 1 = K * i - 1 by ring]
      show _ - lp p ((zi n s.m0 i : ℝ) / U) ((zi n s.m1 i : ℝ) / U) - _ = _
      unfold lp; field_simp; ring
  · show _ ≤ (zi n s.up i : ℝ) / U
    rw [le_div_iff₀ hU']
    rcases c3 with c3 | c3
    · have c3 : (U : ℝ) ≤ zi n s.up i := by exact_mod_cast c3
      have := (dig_mem μ (n := n) hf i).2
      nlinarith
    · have c3 : (U * (max (sz (K * n) K F.m0 (K * i) : ℝ) (sz (K * n) K F.m1 (K * i)) + (zi (K * n) F.dl (K * i - 1) + zi (K * n) F.dl (K * i + K - 1) + sz (K * n) K F.rs (K * i))) : ℝ) ≤ K * T * zi n s.up i := by exact_mod_cast c3
      have h1 := le_of_abs_le (H.bE (K * i + K - 1)); have h2 := neg_le_of_abs_le (H.bE (K * i - 1)); have h3 := le_of_abs_le (rs i)
      have h4 : lp p (sz (K * n) K F.m0 (K * i)) (sz (K * n) K F.m1 (K * i)) ≤ max (sz (K * n) K F.m0 (K * i) : ℝ) (sz (K * n) K F.m1 (K * i)) :=
        by
          have x1 := mul_le_mul_of_nonneg_left (le_max_left (sz (K * n) K F.m0 (K * i) : ℝ) (sz (K * n) K F.m1 (K * i))) (sub_nonneg.2 hp.2)
          have x2 := mul_le_mul_of_nonneg_left (le_max_right (sz (K * n) K F.m0 (K * i) : ℝ) (sz (K * n) K F.m1 (K * i))) hp.1
          unfold lp; linarith
      rw [ti i, div_mul_eq_mul_div, div_le_iff₀ hD]
      have h5 := mul_le_mul_of_nonneg_left (add_le_add h4 (add_le_add (add_le_add (neg_le.1 h2) h1) h3)) hU'.le
      linarith
  · show _ ≤ (zi n s.st i : ℝ) / U
    rcases c4 with c4 | c4
    · have c4 : (U : ℝ) ≤ zi n s.st i := by exact_mod_cast c4
      have h1 := dig_mem μ (n := n) hf i; have h2 := dig_mem μ (n := n) hf (i + 1 : ℤ)
      rw [le_div_iff₀ hU']
      have : |dig μ n f (i + 1 : ℤ) - dig μ n f i| ≤ 1 := abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
      nlinarith
    · have c4 : (U * (max |(sz (K * n) K F.m0 (K * (i + 1)) - sz (K * n) K F.m0 (K * i) : ℝ)| |(sz (K * n) K F.m1 (K * (i + 1)) - sz (K * n) K F.m1 (K * i) : ℝ)| + zi (K * n) F.dl (K * i - 1) + 2 * zi (K * n) F.dl (K * i + K - 1) + zi (K * n) F.dl (K * (i + 1) + K - 1) +
          sz (K * n) K F.rs (K * i) + sz (K * n) K F.rs (K * (i + 1))) : ℝ) ≤ K * T * zi n s.st i := by
        have : ((U * (max (iabs (sz (K * n) K F.m0 (K * (i + 1)) - sz (K * n) K F.m0 (K * i))) (iabs (sz (K * n) K F.m1 (K * (i + 1)) - sz (K * n) K F.m1 (K * i))) + zi (K * n) F.dl (K * i - 1) + 2 * zi (K * n) F.dl (K * i + K - 1) + zi (K * n) F.dl (K * (i + 1) + K - 1) +
          sz (K * n) K F.rs (K * i) + sz (K * n) K F.rs (K * (i + 1))) : ℤ) : ℝ) ≤ ((K * T * zi n s.st i : ℤ) : ℝ) := by exact_mod_cast c4
        push_cast [iabsR] at this; exact this
      refine div_bd (x := lp p (sz (K * n) K F.m0 (K * (i + 1)) - sz (K * n) K F.m0 (K * i)) (sz (K * n) K F.m1 (K * (i + 1)) - sz (K * n) K F.m1 (K * i)) + (E (K * (i + 1) + K - 1) - 2 * E (K * i + K - 1) + E (K * i - 1)) +
        ((∑ t ∈ range K, ρ (K * (i + 1) + t)) - ∑ t ∈ range K, ρ (K * i + t))) hD hU ?_ ?_
      · refine le_trans (mul_le_mul_of_nonneg_left ?_ hU'.le) c4
        have h1 := lp_abs0 hp (le_max_left |(sz (K * n) K F.m0 (K * (i + 1)) - sz (K * n) K F.m0 (K * i) : ℝ)| |(sz (K * n) K F.m1 (K * (i + 1)) - sz (K * n) K F.m1 (K * i) : ℝ)|) (le_max_right _ _)
        have h2 := H.bE (K * i + K - 1); have h3 := H.bE (K * i - 1); have h4 := H.bE (K * (i + 1) + K - 1); have h5 := rs i; have h6 := rs (i + 1)
        rw [abs_le] at *
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
      · rw [ti i, ti (i + 1), show (K : ℤ) * (i + 1) - 1 = K * i + K - 1 by ring]; unfold lp; field_simp; ring
  · intro g hg
    rcases c5 with c5 | c5
    · -- the elementary bound of the part of a tile
      have b0 := tile_err μ hn hK hT hf hp H (K * i)
      have e0 : ((K * i : ℤ) : ℝ) / K = i := by push_cast; field_simp
      rw [e0, (X _).2.2.2.1] at b0
      have b := part_at (μ := μ) hf hD hU hp b0 c5 hg
      exact b
    obtain ⟨t, ht, δ, hδ, e⟩ := exc_fine μ hK hf (n := n) i hg
    have b1 := cS_err μ hn hK hT hf hp H (K * i) ht.le
    have b2 := cS_err μ hn hK hT hf hp H (K * i) (s := t + 1) ht
    have v := v_ok μ hn hK hT hf hp H (K * i + t)
    have c5 := c5 t ht
    set e1 : ℤ := if t = 0 ∨ t = K then 0 else K * zi (K * n) F.dl (K * i + t - 1) + (K - t) * zi (K * n) F.dl (K * i - 1) + t * zi (K * n) F.dl (K * i + K - 1) + K * sz (K * n) K F.rs (K * i) with he1
    set e2 : ℤ := if t + 1 = 0 ∨ t + 1 = K then 0 else K * zi (K * n) F.dl (K * i + (t + 1 : ℕ) - 1) + (K - (t + 1 : ℕ)) * zi (K * n) F.dl (K * i - 1) + (t + 1 : ℕ) * zi (K * n) F.dl (K * i + K - 1) + K * sz (K * n) K F.rs (K * i) with he2
    obtain ⟨m1, m2⟩ := max_le_iff.1 (le_sub_iff_add_le.2 c5)
    obtain ⟨m1, m1'⟩ := max_le_iff.1 m1; obtain ⟨m2, m2'⟩ := max_le_iff.1 m2
    set V := zi (K * n) (F.x (K * n) K T).v (K * i + t)
    set cc := fun (a : Array ℤ) (t : ℕ) => (K : ℝ) * (∑ x ∈ range t, (zi (K * n) a (K * i + x) : ℝ)) - t * ∑ x ∈ range K, (zi (K * n) a (K * i + x) : ℝ) with hcc
    have conv : ∀ (a : Array ℤ) (t : ℕ) (e : ℤ), iabs (U * (K * (∑ x ∈ range t, zi (K * n) a (K * i + x)) - t * sz (K * n) K a (K * i)) - K * (K * T) * zi n s.ec i) + U * e ≤ K * (K * T) * zi n s.eh i - U * (K * V) →
        |U * cc a t - K * (K * T) * zi n s.ec i| ≤ K * (K * T) * zi n s.eh i - U * (K * V) - U * e := fun a t e h => by
      have h := le_sub_iff_add_le.2 h
      have h' : ((iabs (U * (K * (∑ x ∈ range t, zi (K * n) a (K * i + x)) - t * sz (K * n) K a (K * i)) - K * (K * T) * zi n s.ec i) : ℤ) : ℝ) ≤ ((K * (K * T) * zi n s.eh i - U * (K * V) - U * e : ℤ) : ℝ) := by exact_mod_cast h
      rw [iabsR] at h'; unfold sz at h'; push_cast at h'; exact h'
    have k1 := lp_abs hp (conv _ _ _ m1) (conv _ _ _ m1'); have k2 := lp_abs hp (conv _ _ _ m2) (conv _ _ _ m2')
    have lpU : ∀ x y : ℝ, lp p (U * x) (U * y) = U * lp p x y := fun x y => by unfold lp; ring
    rw [lpU] at k1 k2
    -- the values at the two fine nodes
    set A := fun s : ℕ => (K : ℝ) * (∑ t ∈ range s, dig μ (K * n) f ((K * i + t : ℤ) : ℝ)) - s * ∑ t ∈ range K, dig μ (K * n) f ((K * i + t : ℤ) : ℝ) with hA
    have b1 : |T * A t - lp p (cc F.m0 t) (cc F.m1 t)| ≤ (e1 : ℝ) := b1
    have b2 : |T * A (t + 1) - lp p (cc F.m0 (t + 1)) (cc F.m1 (t + 1))| ≤ (e2 : ℝ) := b2
    have w : ∀ {A L e B : ℝ}, |T * A - L| ≤ e → |U * L - K * (K * T) * zi n s.ec i| ≤ B - U * e → |U * (T * A) - K * (K * T) * zi n s.ec i| ≤ B := fun {A L e B} h1 h2 => by
      have h3 := mul_le_mul_of_nonneg_left h1 hU'.le
      rw [← abs_of_pos hU', ← abs_mul, abs_of_pos hU'] at h3
      rw [abs_le] at *
      constructor <;> linarith [h3.1, h3.2, h2.1, h2.2]
    have k := abs_comb_le hδ (w b1 k1) (w b2 k2)
    have e : |(K : ℝ) * (K * exc μ n f i g) - ((1 - δ) * A t + δ * A (t + 1))| ≤ K * (dig μ (K * n) f (K * i + t : ℤ) * (1 - dig μ (K * n) f (K * i + t : ℤ))) := e
    have e' := mul_le_mul_of_nonneg_left e (show (0 : ℝ) ≤ U * T by positivity)
    rw [← abs_of_nonneg (show (0 : ℝ) ≤ U * T by positivity), ← abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ U * T by positivity)] at e'
    have v' := mul_le_mul_of_nonneg_left v (show (0 : ℝ) ≤ U * K by positivity)
    have fin : |U * (K * (K * T)) * (exc μ n f i g - (zi n s.ec i : ℝ) / U)| ≤ K * (K * T) * zi n s.eh i := by
      have : U * (K * (K * T)) * (exc μ n f i g - (zi n s.ec i : ℝ) / U) = U * T * ((K : ℝ) * (K * exc μ n f i g) - ((1 - δ) * A t + δ * A (t + 1))) +
          ((1 - δ) * (U * (T * A t) - K * (K * T) * zi n s.ec i) + δ * (U * (T * A (t + 1)) - K * (K * T) * zi n s.ec i)) := by field_simp; ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      linarith
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < U * (K * (K * T)) by positivity)] at fin
    show |_ - (zi n s.ec i : ℝ) / U| ≤ (zi n s.eh i : ℝ) / U
    rw [le_div_iff₀ hU']
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < K * (K * T) by positivity)
    linarith
end

/-! ### The strings of a cell -/
theorem re_per {n U : ℕ} (a : Array ℤ) (i : ℤ) : re n U a (i + n) = re n U a i := by unfold re; rw [Int.add_emod_right]
/-- the string `F` on `N` tiles describes the family `f` at the positions `J` -/
def FineOK {Ω : Type*} [MeasurableSpace Ω] (J : Set ℝ) (μ : Measure Ω) (N : ℕ) (T : ℤ) (f : ℝ → ℝ → Ω → ℝ) (F : Fs) : Prop :=
  ∀ p ∈ J, ∃ E ρ, Fine N T F p (fun j => dig μ N (f p) j) E ρ

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {J : Set ℝ} (hJ : J ⊆ Set.Icc 0 1) {n K U : ℕ} {T : ℤ} (hn : 0 < n) (hK : 0 < K) (hT : 0 < T) (hU : 0 < U)
include hJ hn hK hT hU
theorem digOK_ok {f : ℝ → ℝ → Ω → ℝ} (hf : ∀ p ∈ J, Ind (f p)) {F : Fs} (H : FineOK J μ (K * n) T f F) {S0 S1 : Array ℤ} {s : Str} (h : digOK n K T U F S0 S1 s = true) : (s.re n U).Holds J μ n f := by
  simp only [digOK, allLt_iff, Bool.and_eq_true] at h
  have cwE : ∀ a : ℝ, cw a = √(varE ((0 : ℤ) / 1024) a a) := fun a => by unfold cw varE; congr 1; push_cast; ring
  have A : ∀ p ∈ J, ∃ E ρ, Fine (K * n) T F p (fun j => dig μ (K * n) (f p) j) E ρ := H
  have D := fun p hp i => (A p hp).elim fun E h' => h'.elim fun ρ h' => (dig_at μ hn hK hT (hf p hp) (hJ hp) h' hU (fun i => (h _ (pl_lt hn i)).1) i).2
  have G := fun i => ug_at (n := n) hn hK hU i (h _ (pl_lt hn i)).1
  have W := fun p hp i => (A p hp).elim fun E h' => h'.elim fun ρ h' => form_at μ hn hK hT (hf p hp) (hf p hp) (hJ hp) h' h' hU le_rfl i (h _ (pl_lt hn i)).2
  refine ⟨hf, fun i => ⟨re_per _ _, re_per _ _, re_per _ _, re_per _ _, re_per _ _, re_per _ _⟩, fun p hp => ?_, fun p hp i => (D p hp i).1, fun p hp i => (D p hp i).2.1, fun p hp i => (D p hp i).2.2, fun i => ?_, fun i => ?_,
    fun p hp i => by rw [cwE]; exact (W p hp i).1, fun p hp i g hg => by rw [cwE]; exact (W p hp i).2 g hg⟩
  · obtain ⟨E, ρ, h'⟩ := A p hp
    have D := fun i => dig_at μ hn hK hT (hf p hp) (hJ hp) h' hU (fun i => (h _ (pl_lt hn i)).1) i
    refine ⟨fun i : ℤ => (E (K * i + K - 1) + lp p (zi n S0 i) (zi n S1 i) / U) / (K * T), fun i => dig μ n (f p) i - lp p (re n U s.m0 i) (re n U s.m1 i) -
      ((E (K * i + K - 1) + lp p (zi n S0 i) (zi n S1 i) / U) / (K * T) - (E (K * (i - 1) + K - 1) + lp p (zi n S0 (i - 1)) (zi n S1 (i - 1)) / U) / (K * T)), fun i => ?_, fun i => ⟨?_, (D i).1.1, (D i).1.2⟩⟩
    · beta_reduce
      rw [zi_per, zi_per, show (K : ℤ) * (i + n) + K - 1 = K * i + K - 1 + (K * n : ℕ) by push_cast; ring, h'.per]
    · unfold lp; simp only [Str.re]; ring
  · have := (G i).1
    exact ⟨⟨(add_le_add (le_max_left _ _) (le_max_left _ _)).trans this, (add_le_add (le_max_left _ _) (le_max_right _ _)).trans this⟩,
      ⟨(add_le_add (le_max_right _ _) (le_max_left _ _)).trans this, (add_le_add (le_max_right _ _) (le_max_right _ _)).trans this⟩⟩
  · have := (G i).2
    exact ⟨⟨(add_le_add (le_max_left _ _) (le_max_left _ _)).trans this, (add_le_add (le_max_left _ _) (le_max_right _ _)).trans this⟩,
      ⟨(add_le_add (le_max_right _ _) (le_max_left _ _)).trans this, (add_le_add (le_max_right _ _) (le_max_right _ _)).trans this⟩⟩
theorem formOK_ok {f h : ℝ → ℝ → Ω → ℝ} (hf : ∀ p ∈ J, Ind (f p)) (hh : ∀ p ∈ J, Ind (h p)) {FD FN : Fs} (H : FineOK J μ (K * n) T f FD) (H' : FineOK J μ (K * n) T h FN) {tn : ℕ} {s : Str}
    (hc : formOK n K T U FD FN tn s = true) : EHolds J μ n ![f, h] (tn / 1024) (s.re n U).w (s.re n U).wt := by
  simp only [formOK, allLt_iff] at hc
  have W := fun p hp i => (H p hp).elim fun E h1 => h1.elim fun ρ h1 => (H' p hp).elim fun E' h2 => h2.elim fun ρ' h2 =>
    form_at μ hn hK hT (hf p hp) (hh p hp) (hJ hp) h1 h2 hU (Int.natCast_nonneg tn) i (hc _ (pl_lt hn i))
  exact ⟨fun p hp i => (W p hp i).1, fun p hp i g hg => (W p hp i).2 g hg⟩
end
end SigmaFifteen.Pr
