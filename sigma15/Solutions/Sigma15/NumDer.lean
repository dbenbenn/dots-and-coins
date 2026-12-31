import Solutions.Sigma15.NumDer1
import Solutions.Sigma15.NumSpec
/-!
# The integer checker: derived strings and products
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory Finset Tile

/-- the bounds of the lanes that the products need -/
structure Der.Bd (F : Fmt) (d : Der) : Prop where
  m0 : LaneBd F d.m0 F.T
  m1 : LaneBd F d.m1 F.T
  up : LaneBd F d.up F.T
  gr : LaneBd F d.gr F.T
  gr0 : LaneBd F d.gr0 F.T
  dl : LaneBd F d.dl (2 ^ 48)
  rs : LaneBd F d.rs (2 ^ 48)
  dv : LaneBd F d.dv (2 ^ 55)
  w : LaneBd F d.w (128 * F.T)
  wt : LaneBd F d.wt (128 * F.T)

/-! ### Strings as functions -/
theorem LaneBd.pk {F : Fmt} (hF : F.OK) {a M : ℕ} (h : LaneBd F a M) : ∃ x, Pk F a x M := by
  obtain ⟨f, e, hf⟩ := h
  have hn : (0 : ℤ) < F.n := by have := hF.n64; omega
  refine ⟨fun i => f (i % F.n).toNat, ?_, fun i => by simp, fun i => hf _ ?_⟩
  · rw [e]; refine val_congr fun i hi => ?_
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
  · have := Int.emod_lt_of_pos i hn; have := Int.emod_nonneg i hn.ne'; omega
theorem Pk.bd {F : Fmt} {a M N : ℕ} {x : ℤ → ℕ} (h : Pk F a x M) (hx : ∀ i, x i ≤ N) : LaneBd F a N := ⟨_, h.eq, fun i _ => hx i⟩
theorem per_mod {x : ℤ → ℕ} {n : ℕ} (h : ∀ i, x (i + n) = x i) (i : ℤ) : x (i % n) = x i := by
  have h1 : ∀ (q : ℕ) (j : ℤ), x (j + n * q) = x j := by
    intro q; induction q with
    | zero => simp
    | succ q ih => intro j; rw [show j + (n : ℤ) * (q + 1 : ℕ) = j + n * q + n by push_cast; ring, h, ih]
  have e := Int.emod_add_mul_ediv i n
  obtain ⟨q, hq | hq⟩ := Int.eq_nat_or_neg (i / n)
  · rw [hq] at e; rw [← h1 q (i % n), e]
  · rw [hq] at e; rw [← h1 q i]; congr 1; linarith
theorem Pk.lan {F : Fmt} (hF : F.OK) {a M : ℕ} {x : ℤ → ℕ} (h : Pk F a x M) (hM : M < 2 ^ 127) (i : ℤ) : lan F a i = (x i : ℝ) / F.T := by
  have hn : (0 : ℤ) < F.n := by have := hF.n64; omega
  have h1 := Int.emod_lt_of_pos i hn; have h2 := Int.emod_nonneg i hn.ne'
  unfold Num.lan
  rw [h.eq, val_lane (fun j _ => (h.le j).trans_lt (by have := hF.big' hM; omega)) (by omega), Int.toNat_of_nonneg h2, per_mod h.per]

/-- a cut difference that is `0` -/
theorem Pk.le_of_zero {F : Fmt} (hF : F.OK) {a M : ℕ} {x y : ℤ → ℕ} (h : Pk F a (fun i => x i - y i) M) (h0 : a = 0) (hM : M < 2 ^ 127) (i : ℤ) : x i ≤ y i := by
  have e := h.lan hF hM i
  have h1 : (F.T : ℝ) ≠ 0 := by exact_mod_cast hF.T_pos.ne'
  rw [h0, show Num.lan F 0 i = 0 by simp [Num.lan], eq_comm, div_eq_zero_iff, or_iff_left h1] at e
  exact Nat.sub_eq_zero_iff_le.1 (Nat.cast_eq_zero.1 e)

/-! ### Convexity -/
/-- one lane of `vaS` -/
def vaL (T h : ℕ) : ℕ := min (min (min (min (64 * h) (T + 48 * h)) (4 * T + 32 * h)) (9 * T + 16 * h)) (16 * T)
/-- one lane of `cwS` -/
def cwL (T h : ℕ) : ℕ := min (min (min (min (128 * (h + (T - h))) (256 * h + 64 * (T - h))) (min (512 * h + 32 * (T - h)) (1024 * h + 16 * (T - h))))
    (min (2048 * h + 8 * (T - h)) (4096 * h + 4 * (T - h)))) (min (8192 * h + 2 * (T - h)) (16384 * h + (T - h)))

theorem vaL_ge {T h : ℕ} {a : ℝ} (ha : T * a ≤ h) : 64 * T * (a * (1 - a)) ≤ vaL T h := by
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have key : ∀ c : ℝ, c ≤ 4 → 64 * T * (a * (1 - a)) ≤ c ^ 2 * T + (64 - 16 * c) * h := by
    intro c hc
    have a1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ 64 - 16 * c by linarith)
    have a2 := mul_nonneg hT (sq_nonneg (c - 8 * a))
    linarith
  unfold vaL; push_cast
  refine le_min (le_min (le_min (le_min ?_ ?_) ?_) ?_) ?_
  · have := key 0 (by norm_num); linarith
  · have := key 1 (by norm_num); linarith
  · have := key 2 (by norm_num); linarith
  · have := key 3 (by norm_num); linarith
  · have := key 4 (by norm_num); linarith

theorem cwL_ge {T h : ℕ} (hT : h ≤ T) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (ha : T * a ≤ h) : 256 * T * cw a ≤ cwL T h := by
  have hT' : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have key : ∀ c : ℝ, 1 ≤ c → 256 * T * cw a ≤ 128 * (c * h) + 128 * ((T - h) / c) := by
    intro c hc
    have hc0 : 0 < c := by linarith
    have b1 : cw a ≤ (c * a + (1 - a) / c) / 2 := by
      apply Real.sqrt_le_iff.2 ⟨by have := div_nonneg (show 0 ≤ 1 - a by linarith) hc0.le; positivity, ?_⟩
      have : a * (1 - a) = (c * a) * ((1 - a) / c) := by field_simp
      rw [this]; nlinarith [sq_nonneg (c * a - (1 - a) / c)]
    have b2 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 256 * (T : ℝ) by positivity)
    have hi : 1 / c ≤ c := by rw [div_le_iff₀ hc0]; nlinarith
    have b3 := mul_le_mul_of_nonneg_right ha (show 0 ≤ c - 1 / c by linarith)
    refine b2.trans ?_
    have e1 : (1 - a) / c = (1 - a) * (1 / c) := by ring
    have e2 : ((T : ℝ) - h) / c = (T - h) * (1 / c) := by ring
    rw [e1, e2]; linarith
  unfold cwL; push_cast [Nat.cast_sub hT]
  refine le_min (le_min (le_min (le_min ?_ ?_) (le_min ?_ ?_)) (le_min ?_ ?_)) (le_min ?_ ?_)
  · have := key 1 (by norm_num); linarith
  · have := key 2 (by norm_num); linarith
  · have := key 4 (by norm_num); linarith
  · have := key 8 (by norm_num); linarith
  · have := key 16 (by norm_num); linarith
  · have := key 32 (by norm_num); linarith
  · have := key 64 (by norm_num); linarith
  · have := key 128 (by norm_num); linarith

theorem vaL_le (T h : ℕ) : vaL T h ≤ 16 * T := min_le_right _ _
theorem cwL_le {T h : ℕ} (hT : h ≤ T) : cwL T h ≤ 128 * T := by unfold cwL; omega

theorem Pk.vaS {F : Fmt} (hF : F.OK) {a : ℕ} {x : ℤ → ℕ} (h : Pk F a x F.T) : Pk F (vaS F a) (fun i => vaL F.T (x i)) (16 * F.T) := by
  have hT := hF.T_le
  have j : ∀ c, Pk F (c * (F.T * F.J)) (fun _ => c * F.T) (c * F.T) := fun c => (Pk.const hF F.T).smul c
  have j1 := Pk.const hF F.T
  simp only [Num.vaS, add', mul']
  exact Pk.imp ((((((h.smul 64).min hF (j1.add (h.smul 48)) (by omega) (by omega)).min hF ((j 4).add (h.smul 32)) (by omega) (by omega)).min hF
    ((j 9).add (h.smul 16)) (by omega) (by omega)).min hF (j 16) (by omega) (by omega))) fun i => vaL_le _ _
theorem Pk.cwS {F : Fmt} (hF : F.OK) {a : ℕ} {x : ℤ → ℕ} (h : Pk F a x F.T) : Pk F (cwS F a) (fun i => cwL F.T (x i)) (128 * F.T) := by
  have hT := hF.T_le
  have u := (Pk.const hF F.T).sub h h.le
  simp only [Num.cwS, add', mul', sub']
  have t : ∀ c d, Pk F (c * a + d * (F.T * F.J - a)) (fun i => c * x i + d * (F.T - x i)) (c * F.T + d * F.T) := fun c d => (h.smul c).add (u.smul d)
  have t1 : Pk F (16384 * a + (F.T * F.J - a)) (fun i => 16384 * x i + (F.T - x i)) (16384 * F.T + F.T) := (h.smul _).add u
  exact Pk.imp (((((h.add u).smul 128).min hF (t 256 64) (by omega) (by omega)).min hF ((t 512 32).min hF (t 1024 16) (by omega) (by omega)) (by omega) (by omega)).min hF
    ((t 2048 8).min hF (t 4096 4) (by omega) (by omega)) (by omega) (by omega) |>.min hF ((t 8192 2).min hF t1 (by omega) (by omega)) (by omega) (by omega))
    fun i => cwL_le (h.le i)

/-! ### Turned tiles -/
theorem dig_between {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} {f : ℝ → Ω → ℝ} (hf : Ind f) (i : ℤ) {g : ℝ}
    (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    dig μ n f (i + g) ≤ dig μ n f i + dig μ n f (i + 1 : ℤ) ∧ dig μ n f i + dig μ n f (i + 1 : ℤ) ≤ 1 + dig μ n f (i + g) := by
  have hB : Bd1 fun s : ℝ => ∫ ω, f (s / n) ω ∂μ := (hf.bd.av μ).comp (measurable_id.div_const _)
  obtain ⟨g0, g1⟩ := hg
  simp only [dig_eq]
  push_cast
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hB.ii i (i + 1)) (hB.ii (i + 1) (i + 1 + 1))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hB.ii i (i + g)) (hB.ii (i + g) (i + g + 1))
  have e3 := intervalIntegral.integral_add_adjacent_intervals (hB.ii i (i + g + 1)) (hB.ii (i + g + 1) (i + 1 + 1))
  have b1 := hB.int_mem (show (i : ℝ) ≤ i + g by linarith)
  have b2 := hB.int_mem (show (i : ℝ) + g + 1 ≤ i + 1 + 1 by linarith)
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

theorem cw3_le_one {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : cw3 a ≤ 1 :=
  mul_le_one₀ (Real.rpow_le_one h0 h1 (by norm_num)) (Real.rpow_nonneg (by linarith) _) (Real.rpow_le_one (by linarith) (by linarith) (by norm_num))
theorem cw_symm (a : ℝ) : cw (1 - a) = cw a := by unfold cw; congr 1; ring

/-- a digit between `lo` and `hi` -/
theorem encl {T x0 x1 d d' r : ℕ} (hT : 0 < T) {p a : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 ≤ a) (h1 : a ≤ 1) {E E' ρ : ℝ}
    (e : a = (1 - p) * (x0 / T) + p * (x1 / T) + (E - E') + ρ) (b1 : |E| ≤ d / T) (b2 : |E'| ≤ d' / T) (b3 : |ρ| ≤ r / T) :
    T * a ≤ (min T (max x0 x1 + (d + d' + r)) : ℕ) ∧ T * (1 - a) ≤ (T - (min x0 x1 - (d + d' + r)) : ℕ) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨p0, p1⟩ := hp
  have c1 : T * |E| ≤ d := by rw [le_div_iff₀ hT'] at b1; linarith
  have c2 : T * |E'| ≤ d' := by rw [le_div_iff₀ hT'] at b2; linarith
  have c3 : T * |ρ| ≤ r := by rw [le_div_iff₀ hT'] at b3; linarith
  have e' : T * a = (1 - p) * x0 + p * x1 + (T * E - T * E') + T * ρ := by rw [e]; field_simp
  have k : ∀ z : ℝ, T * z ≤ T * |z| ∧ -(T * |z|) ≤ T * z := fun z =>
    ⟨mul_le_mul_of_nonneg_left (le_abs_self z) hT'.le, by have := mul_le_mul_of_nonneg_left (neg_abs_le z) hT'.le; linarith⟩
  have k1 := k E; have k2 := k E'; have k3 := k ρ
  have m1 := mul_le_mul_of_nonneg_left (le_max_left (x0 : ℝ) x1) (show 0 ≤ 1 - p by linarith)
  have m2 := mul_le_mul_of_nonneg_left (le_max_right (x0 : ℝ) x1) p0
  have m3 := mul_le_mul_of_nonneg_left (min_le_left (x0 : ℝ) x1) (show 0 ≤ 1 - p by linarith)
  have m4 := mul_le_mul_of_nonneg_left (min_le_right (x0 : ℝ) x1) p0
  constructor
  · push_cast
    refine le_min ?_ ?_
    · nlinarith
    · linarith [k1.1, k2.2, k3.1]
  · have s1 : (T : ℝ) ≤ (T - (min x0 x1 - (d + d' + r)) : ℕ) + ((min x0 x1 - (d + d' + r) : ℕ) : ℝ) := by
      exact_mod_cast (show T ≤ (T - (min x0 x1 - (d + d' + r))) + (min x0 x1 - (d + d' + r)) by omega)
    have s2 : ((min x0 x1 - (d + d' + r) : ℕ) : ℝ) ≤ T * a := by
      rcases le_total (min x0 x1) (d + d' + r) with h | h
      · rw [Nat.sub_eq_zero_of_le h]; push_cast; positivity
      · rw [Nat.cast_sub h]; push_cast
        linarith [k1.2, k2.1, k3.2]
    linarith

/-- `|u - v|` from two cut differences -/
theorem absd (u v : ℕ) : |(u : ℝ) - v| = ((u - v) + (v - u) : ℕ) := by
  rcases le_total u v with h | h
  · rw [abs_of_nonpos (by have : (u : ℝ) ≤ v := by exact_mod_cast h
                          linarith), Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; ring
  · rw [abs_of_nonneg (by have : (v : ℝ) ≤ u := by exact_mod_cast h
                          linarith), Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

/-- a difference of digits from their enclosures -/
theorem dle {T h l h' l' : ℕ} {a a' : ℝ} (b1 : T * a ≤ h) (b2 : T * (1 - a) ≤ l) (b3 : T * a' ≤ h') (b4 : T * (1 - a') ≤ l') :
    T * |a' - a| ≤ (max (h' + l - T) (h + l' - T) : ℕ) := by
  have k : ∀ u : ℕ, (u : ℝ) - T ≤ (u - T : ℕ) := fun u => by
    have : (u : ℝ) ≤ (u - T : ℕ) + T := by exact_mod_cast (show u ≤ (u - T) + T by omega)
    linarith
  have k1 := k (h' + l); have k2 := k (h + l')
  push_cast at k1 k2 ⊢
  rcases abs_cases (a' - a) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

/-- **The strings of the theory** from the four strings of a region. -/
theorem derive_sound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Fmt} (hF : F.OK) {s : S4} {f : ℝ → ℝ → Ω → ℝ}
    (hf : ∀ p ∈ Set.Icc (0 : ℝ) 1, Ind (f p)) (hs : s.Spec F fun p i => dig μ F.n (f p) i) :
    ((derive F s).str F).Holds (Set.Icc 0 1) μ F.n f ∧ (derive F s).Bd F := by
  have hT := hF.T_le
  have hT0 := hF.T_pos
  have hTr : (0 : ℝ) < F.T := by exact_mod_cast hT0
  obtain ⟨x0, h0⟩ := hs.m0.pk hF
  obtain ⟨x1, h1⟩ := hs.m1.pk hF
  obtain ⟨d, hd⟩ := hs.dl.pk hF
  obtain ⟨r, hr⟩ := hs.rs.pk hF
  have hTJ := Pk.const hF F.T
  have hspr := (hd.add (hd.rotD hF (by norm_num))).add hr
  have hhi := (hTJ.min hF ((h0.max hF h1 (by omega) (by omega)).add hspr) (by omega) (by omega)).imp (N := F.T) fun i => min_le_left _ _
  have hlo := hTJ.sub ((h0.min hF h1 (by omega) (by omega)).monus hF hspr (by omega) (by omega)) fun i => by
    have := h0.le i; omega
  obtain ⟨hi, ehi⟩ : ∃ hi : ℤ → ℕ, hi = fun i => min F.T (max (x0 i) (x1 i) + (d i + d (i - 1) + r i)) := ⟨_, rfl⟩
  obtain ⟨lo, elo⟩ : ∃ lo : ℤ → ℕ, lo = fun i => F.T - (min (x0 i) (x1 i) - (d i + d (i - 1) + r i)) := ⟨_, rfl⟩
  rw [← ehi] at hhi
  rw [← elo] at hlo
  have hhiU := hhi.rotU hF (by omega)
  have hloU := hlo.rotU hF (by omega)
  have hdd := (((hhiU.add hlo).monus hF hTJ (by omega) (by omega)).max hF ((hhi.add hloU).monus hF hTJ (by omega) (by omega)) (by omega) (by omega)).imp
    (N := F.T) fun i => by have := hhi.le i; have := hhi.le (i + 1); have := hlo.le i; have := hlo.le (i + 1); omega
  have hgr := (hdd.max hF (hdd.rotD hF (by omega)) (by omega) (by omega)).imp (N := F.T) fun i => max_le (hdd.le _) (hdd.le _)
  have h0U := h0.rotU hF (by omega)
  have h1U := h1.rotU hF (by omega)
  have hgr0 := (((h0U.monus hF h0 (by omega) (by omega)).add (h0.monus hF h0U (by omega) (by omega))).max hF
    ((h1U.monus hF h1 (by omega) (by omega)).add (h1.monus hF h1U (by omega) (by omega))) (by omega) (by omega)).imp
    (N := F.T) fun i => by have := h0.le i; have := h0.le (i + 1); have := h1.le i; have := h1.le (i + 1); omega
  have hdv := ((hd.smul 64).add ((hhi.vaS hF).min hF (hlo.vaS hF) (by omega) (by omega))).imp (N := 2 ^ 55) fun i => by
    have := hd.le i; have := vaL_le F.T (hi i); omega
  have hw := ((hhi.cwS hF).min hF (hlo.cwS hF) (by omega) (by omega)).imp (N := 128 * F.T) fun i => (min_le_left _ _).trans (cwL_le (hhi.le i))
  have hh2 := (hTJ.min hF (hhi.add hhiU) (by omega) (by omega)).imp (N := F.T) fun i => min_le_left _ _
  have hl2 := (hTJ.min hF (hlo.add hloU) (by omega) (by omega)).imp (N := F.T) fun i => min_le_left _ _
  have hwt := ((hh2.cwS hF).min hF (hl2.cwS hF) (by omega) (by omega)).imp (N := 128 * F.T) fun i => (min_le_left _ _).trans (cwL_le (hh2.le i))
  refine ⟨?_, ⟨hs.m0, hs.m1, hhi.bd hhi.le, hgr.bd hgr.le, hgr0.bd hgr0.le, hs.dl, hs.rs, hdv.bd hdv.le, hw.bd hw.le, hwt.bd hwt.le⟩⟩
  have L0 : ∀ i, lan F (derive F s).m0 i = x0 i / F.T := h0.lan hF (by omega)
  have L1 : ∀ i, lan F (derive F s).m1 i = x1 i / F.T := h1.lan hF (by omega)
  have Ld : ∀ i, lan F (derive F s).dl i = d i / F.T := hd.lan hF (by norm_num)
  have Lr : ∀ i, lan F (derive F s).rs i = r i / F.T := hr.lan hF (by norm_num)
  have Lu : ∀ i, lan F (derive F s).up i = hi i / F.T := hhi.lan hF (by omega)
  have Lg : ∀ i, lan F (derive F s).gr i = _ / F.T := hgr.lan hF (by omega)
  have Lg0 : ∀ i, lan F (derive F s).gr0 i = _ / F.T := hgr0.lan hF (by omega)
  have Lv : ∀ i, lan F (derive F s).dv i = _ / F.T := hdv.lan hF (by norm_num)
  have Lw : ∀ i, lan F (derive F s).w i = _ / F.T := hw.lan hF (by omega)
  have Lt : ∀ i, lan F (derive F s).wt i = _ / F.T := hwt.lan hF (by omega)
  -- the enclosure of the digits
  have dm : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, 0 ≤ dig μ F.n (f p) x ∧ dig μ F.n (f p) x ≤ 1 := fun p hp x => dig_mem μ (hf p hp) x
  have en : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i : ℤ, F.T * dig μ F.n (f p) i ≤ hi i ∧ F.T * (1 - dig μ F.n (f p) i) ≤ lo i := by
    intro p hp i
    obtain ⟨E, ρ, -, hE⟩ := hs.dec p hp
    obtain ⟨e, e1, e2⟩ := hE i
    have e3 := (hE (i - 1)).2.1
    have l0 := L0 i; have l1 := L1 i
    have ld := Ld i; have ld' := Ld (i - 1); have lr := Lr i
    simp only [derive] at l0 l1 ld ld' lr
    dsimp only at e
    rw [l0, l1] at e; rw [ld] at e1; rw [ld'] at e3; rw [lr] at e2
    rw [ehi, elo]
    exact encl hT0 hp (dm p hp i).1 (dm p hp i).2 e e1 e3 e2
  have grd : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i : ℤ, F.T * |dig μ F.n (f p) (i + 1 : ℤ) - dig μ F.n (f p) i| ≤ (max (hi (i + 1) + lo i - F.T) (hi i + lo (i + 1) - F.T) : ℕ) :=
    fun p hp i => dle (en p hp i).1 (en p hp i).2 (en p hp (i + 1)).1 (en p hp (i + 1)).2
  constructor
  case ind => exact hf
  case per =>
    intro i
    simp only [Der.str, Num.lan, Int.add_emod_right, and_self]
  case dec => exact hs.dec
  case up_dig =>
    intro p hp i
    simp only [Der.str]
    rw [Lu, le_div_iff₀ hTr]; linarith [(en p hp i).1]
  case up_node =>
    intro i
    simp only [Der.str]
    rw [L0, L1, Lu, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have a0 := h0.le i; have a1 := h1.le i
    have : x0 i ≤ hi i ∧ x1 i ≤ hi i := by rw [ehi]; dsimp only; omega
    constructor
    · gcongr; exact this.1
    · gcongr; exact this.2
  case gr_dig =>
    intro p hp i
    simp only [Der.str]
    have := grd p hp i
    rw [Lg, Lg, le_div_iff₀ hTr, le_div_iff₀ hTr, mul_comm _ (F.T : ℝ)]
    constructor
    · exact this.trans (by exact_mod_cast le_max_left _ _)
    · refine this.trans ?_
      rw [add_sub_cancel_right]; exact_mod_cast le_max_right _ _
  case gr0_node =>
    intro i
    simp only [Der.str]
    rw [L0, L0, L1, L1, Lg0, ← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hTr, absd, absd]
    constructor
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _
  case va_dig =>
    intro p hp i
    simp only [Der.str]
    rw [Lv, Ld]
    have a1 := vaL_ge (en p hp i).1
    have a2 := vaL_ge (T := F.T) (h := lo i) (a := 1 - dig μ F.n (f p) i) (en p hp i).2
    rw [sub_sub_cancel, mul_comm (1 - _)] at a2
    have a3 := le_min a1 a2
    push_cast
    rw [div_div, div_sub_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    have a4 := mul_le_mul_of_nonneg_right a3 hTr.le
    linarith
  case w_dig =>
    intro p hp i
    simp only [Der.str]
    refine ⟨?_, cw3_le_one (dm p hp i).1 (dm p hp i).2⟩
    have a1 := cwL_ge (hhi.le i) (dm p hp i).1 (dm p hp i).2 (en p hp i).1
    have a2 := cwL_ge (hlo.le i) (a := 1 - dig μ F.n (f p) i) (by linarith [(dm p hp i).2]) (by linarith [(dm p hp i).1]) (en p hp i).2
    rw [cw_symm] at a2
    have a3 := le_min a1 a2
    rw [Lw, div_div, le_div_iff₀ (by positivity)]; push_cast
    linarith
  case wt_dig =>
    intro p hp i g hg
    simp only [Der.str]
    have dg := dm p hp (i + g)
    refine ⟨?_, cw3_le_one dg.1 dg.2⟩
    obtain ⟨b1, b2⟩ := dig_between μ (n := F.n) (hf p hp) i hg
    have c1 := mul_le_mul_of_nonneg_left b1 hTr.le
    have c2 := mul_le_mul_of_nonneg_left b2 hTr.le
    have c3 := mul_le_mul_of_nonneg_left dg.1 hTr.le
    have c4 := mul_le_mul_of_nonneg_left dg.2 hTr.le
    have e1 := en p hp i; have e2 := en p hp (i + 1)
    have a1 := cwL_ge (hh2.le i) dg.1 dg.2 (by push_cast; exact le_min (by linarith) (by linarith [e1.1, e2.1]))
    have a2 := cwL_ge (hl2.le i) (a := 1 - dig μ F.n (f p) (i + g)) (by linarith [dg.2]) (by linarith [dg.1])
      (by push_cast; exact le_min (by linarith) (by linarith [e1.2, e2.2]))
    rw [cw_symm] at a2
    have a3 := le_min a1 a2
    rw [Lt, div_div, le_div_iff₀ (by positivity)]; push_cast
    linarith

/-! ### The product -/
/-- both directions of a correlation -/
def c2 (n : ℕ) (x y : ℤ → ℕ) (k : ℤ) : ℕ := cc n x y k + cc n x y (-k)
theorem c2_le {n M N : ℕ} {x y : ℤ → ℕ} (hx : ∀ i, x i ≤ M) (hy : ∀ i, y i ≤ N) (k : ℤ) : c2 n x y k ≤ 2 * (n * (M * N)) := by
  have := cc_le (n := n) hx hy k; have := cc_le (n := n) hx hy (-k); unfold c2; omega
theorem dcor_cc {n : ℕ} {x y : ℤ → ℕ} {X Y : ℤ → ℝ} {T : ℝ} (hX : ∀ i, X i = x i / T) (hY : ∀ i, Y i = y i / T) (k : ℤ) :
    dcor n X Y k = cc n x y k / (T ^ 2 * n) := by
  unfold dcor cc; push_cast
  rw [← div_div, sum_div]
  have : ∀ i : ℕ, X i * Y (i + k) = (x i : ℝ) * y (i + k) / T ^ 2 := fun i => by rw [hX, hY, div_mul_div_comm, sq]
  simp only [this, sum_div]
theorem comb_le {p x y c : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hx : x ≤ c) (hy : y ≤ c) : (1 - p) * x + p * y ≤ c := by
  have := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1 - p by linarith [hp.2]); have := mul_le_mul_of_nonneg_left hy hp.1; linarith

theorem max8 {a b c d a' b' c' d' C B : ℕ} (h : max (max (max a b) (max c d)) (max (max a' b') (max c' d')) + C ≤ B) :
    a + C ≤ B ∧ b + C ≤ B ∧ c + C ≤ B ∧ d + C ≤ B ∧ a' + C ≤ B ∧ b' + C ≤ B ∧ c' + C ≤ B ∧ d' + C ≤ B := by
  have e : ∀ {x y : ℕ}, max x y + C ≤ B → x + C ≤ B ∧ y + C ≤ B := fun h => by omega
  obtain ⟨h1, h2⟩ := e h
  exact ⟨(e (e h1).1).1, (e (e h1).1).2, (e (e h1).2).1, (e (e h1).2).2, (e (e h2).1).1, (e (e h2).1).2, (e (e h2).2).1, (e (e h2).2).2⟩

/-- **The product**: the bound of `Cell.pair_cell` for a coefficient `K ≤ 0`. -/
theorem pairLe_sound {F : Fmt} (hF : F.OK) {X Y : Der} (hX : X.Bd F) (hY : Y.Bd F) {BB : ℕ} (hB : BB < 2 ^ 126) (h : pairLe F X (X.rev F) Y (Y.rev F) BB = true)
    {K p p' g : ℝ} (hK : K ≤ 0) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    two F.n (X.str F) (Y.str F) K p p' k g ≤ |K| * (BB / (2 ^ 16 * F.n * (F.T : ℝ) ^ 2)) := by
  have hT := hF.T_le
  have hnT := hF.nT_le
  have hT0 := hF.T_pos
  have hTr : (0 : ℝ) < F.T := by exact_mod_cast hT0
  have hnr : (0 : ℝ) < F.n := by have := hF.n64; exact_mod_cast (show 0 < F.n by omega)
  obtain ⟨m0, hm0⟩ := hX.m0.pk hF
  obtain ⟨m1, hm1⟩ := hX.m1.pk hF
  obtain ⟨up, hup⟩ := hX.up.pk hF
  obtain ⟨gr, hgr⟩ := hX.gr.pk hF
  obtain ⟨dl, hdl⟩ := hX.dl.pk hF
  obtain ⟨rs, hrs⟩ := hX.rs.pk hF
  obtain ⟨w, hw⟩ := hX.w.pk hF
  obtain ⟨m0', hm0'⟩ := hY.m0.pk hF
  obtain ⟨m1', hm1'⟩ := hY.m1.pk hF
  obtain ⟨up', hup'⟩ := hY.up.pk hF
  obtain ⟨gr0', hgr0'⟩ := hY.gr0.pk hF
  obtain ⟨dl', hdl'⟩ := hY.dl.pk hF
  obtain ⟨rs', hrs'⟩ := hY.rs.pk hF
  obtain ⟨dv', hdv'⟩ := hY.dv.pk hF
  obtain ⟨wt', hwt'⟩ := hY.wt.pk hF
  have t1 : F.T < 2 ^ 127 := by omega
  have t2 : 128 * F.T < 2 ^ 127 := by omega
  -- bounds of the lanes
  have s1 : F.n * (F.T * F.T) ≤ 2 ^ 80 := by
    rw [← mul_assoc]; exact (Nat.mul_le_mul hnT hT).trans (by norm_num)
  have bT : ∀ N, F.n * (F.T * N) ≤ 2 ^ 43 * N := fun N => by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hnT
  have bT' : ∀ N, F.n * (N * F.T) ≤ 2 ^ 43 * N := fun N => by rw [mul_comm N]; exact bT N
  -- the losses
  obtain ⟨L, eL⟩ : ∃ L : ℤ → ℕ, L = fun k => ((c2 F.n dl gr0' k + c2 F.n rs up' k + c2 F.n up rs' k) * 2 ^ 6 + c2 F.n gr dv' k) * 2 ^ 10 := ⟨_, rfl⟩
  have hL : Cg hF (linS X (X.rev F) Y (Y.rev F) * 2 ^ 10) L := by
    simp only [linS, Der.rev, Der.map, add', shl']
    rw [eL]
    exact ((((((hdl.sym hF (by norm_num) hgr0' t1).add (hrs.sym hF (by norm_num) hup' t1)).add (hup.sym hF t1 hrs' (by norm_num))).smul (2 ^ 6)).add
      (hgr.sym hF t1 hdv' (by norm_num))).smul (2 ^ 10) :)
  have bL : ∀ k, L k ≤ 2 ^ 111 := by
    intro k
    have a1 := (c2_le (n := F.n) hdl.le hgr0'.le k).trans (Nat.mul_le_mul_left 2 (bT' _))
    have a2 := (c2_le (n := F.n) hrs.le hup'.le k).trans (Nat.mul_le_mul_left 2 (bT' _))
    have a3 := (c2_le (n := F.n) hup.le hrs'.le k).trans (Nat.mul_le_mul_left 2 (bT _))
    have a4 := (c2_le (n := F.n) hgr.le hdv'.le k).trans (Nat.mul_le_mul_left 2 (bT _))
    rw [eL]; dsimp only; omega
  -- one corner
  have cor : ∀ {a b : ℕ} {x y : ℤ → ℕ}, Pk F a x F.T → Pk F b y F.T →
      Pk F ((Num.sym a (Num.rev F F.n a 0 * 2 ^ F.w) b (Num.rev F F.n b 0 * 2 ^ F.w) * 2 ^ 16 + linS X (X.rev F) Y (Y.rev F) * 2 ^ 10) % F.BN)
        (fun k => c2 F.n x y k * 2 ^ 16 + L k) (2 ^ 112) := by
    intro a b x y ha hb
    refine Cg.pk (((ha.sym hF t1 hb t1).smul (2 ^ 16)).add hL :) (fun k => ?_) (by norm_num)
    have a1 := c2_le (n := F.n) ha.le hb.le k
    have a2 := bL k
    change c2 F.n x y k * 2 ^ 16 + L k ≤ _
    omega
  have hM := (((cor hm0 hm0').max hF (cor hm0 hm1') (by norm_num) (by norm_num)).max hF ((cor hm1 hm0').max hF (cor hm1 hm1') (by norm_num) (by norm_num))
    (by norm_num) (by norm_num))
  simp only [max_self] at hM
  -- the covariances
  have cb : ∀ {x y : ℤ → ℕ}, (∀ i, x i ≤ 128 * F.T) → (∀ i, y i ≤ 128 * F.T) → ∀ k, cc F.n x y k ≤ 2 ^ 94 := by
    intro x y hx hy k
    refine (cc_le hx hy k).trans ?_
    calc _ = 2 ^ 14 * (F.n * (F.T * F.T)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ s1).trans (by norm_num)
  have c1 := hw.mul_rev hF t2 hwt'
  have hc2 := ((hwt'.mul_rev hF t2 hw).pk (cb hwt'.le hw.le) (by norm_num)).rotU hF (by norm_num)
  have hC := (c1.add (hc2.cg hF)).pk (M := 2 ^ 95) (fun k => by have := cb hw.le hwt'.le k; have := cb hwt'.le hw.le (k + 1); omega) (by norm_num)
  have hS := (hM.max hF (hM.rotU hF (by norm_num)) (by norm_num) (by norm_num)).add hC
  simp only [max_self] at hS
  have hZ := hS.monus hF (Pk.const hF BB) (by norm_num) (by omega)
  have h' : fmonus F (pairS F X (X.rev F) Y (Y.rev F)) (BB * F.J) = 0 := Nat.eq_of_beq_eq_true h
  have rv : ∀ a, Nat.shiftLeft (Num.rev F F.n a 0) F.w = Num.rev F F.n a 0 * 2 ^ F.w := fun a => shl' _ _
  have r1 : (X.rev F).m0 = _ := rv X.m0
  have r2 : (X.rev F).m1 = _ := rv X.m1
  have r3 : (X.rev F).w = _ := rv X.w
  have r4 : (Y.rev F).m0 = _ := rv Y.m0
  have r5 : (Y.rev F).m1 = _ := rv Y.m1
  have r6 : (Y.rev F).wt = _ := rv Y.wt
  simp only [pairS, add', mul', mod', shl', r1, r2, r3, r4, r5, r6] at h'
  have Zk := hZ.le_of_zero hF h' (by norm_num) k
  rw [cc_comm hw.per hwt'.per] at Zk
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = BB - (cc F.n w wt' k + cc F.n w wt' (-(k + 1))) := ⟨_, rfl⟩
  have Zr : ∀ u : ℕ, u + (cc F.n w wt' k + cc F.n w wt' (-(k + 1))) ≤ BB → (u : ℝ) ≤ Q := fun u hu => by
    rw [hQ, le_sub_iff_add_le]; exact_mod_cast hu
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := max8 Zk
  have q1 := Zr _ z1
  have q2 := Zr _ z2
  have q3 := Zr _ z3
  have q4 := Zr _ z4
  have q5 := Zr _ z5
  have q6 := Zr _ z6
  have q7 := Zr _ z7
  have q8 := Zr _ z8
  have key := comb_le hg (comb_le hp (comb_le hp' q1 q2) (comb_le hp' q3 q4)) (comb_le hp (comb_le hp' q5 q6) (comb_le hp' q7 q8))
  -- the strings of the theory
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (F.T : ℝ) ^ 2 * F.n := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have em : ∀ j, Tile.main F.n (X.str F) (Y.str F) p p' j = ((1 - p) * (1 - p') * cc F.n m0 m0' j + (1 - p) * p' * cc F.n m0 m1' j +
      p * (1 - p') * cc F.n m1 m0' j + p * p' * cc F.n m1 m1' j) / c := fun j => by
    simp only [Tile.main, Der.str]
    rw [dcor_cc (hm0.lan hF t1) (hm0'.lan hF t1), dcor_cc (hm0.lan hF t1) (hm1'.lan hF t1), dcor_cc (hm1.lan hF t1) (hm0'.lan hF t1),
      dcor_cc (hm1.lan hF t1) (hm1'.lan hF t1), ← hc]; ring
  have el : ∀ j, lin F.n (X.str F) (Y.str F) j = (cc F.n dl gr0' j + cc F.n rs up' j + cc F.n up rs' j + (cc F.n gr dv' j : ℝ) / 64) / c := fun j => by
    have e : dcor F.n (lan F X.gr) (fun i => lan F Y.dv i / 64 - lan F Y.dl i) j = dcor F.n (lan F X.gr) (lan F Y.dv) j / 64 - dcor F.n (lan F X.gr) (lan F Y.dl) j := by
      simp only [dcor, mul_sub, sum_sub_distrib, ← mul_div_assoc, ← sum_div]; ring
    simp only [lin, Der.str]
    rw [e, dcor_cc (hdl.lan hF (by norm_num)) (hgr0'.lan hF t1), dcor_cc (hrs.lan hF (by norm_num)) (hup'.lan hF t1), dcor_cc (hup.lan hF t1) (hrs'.lan hF (by norm_num)),
      dcor_cc (hgr.lan hF t1) (hdv'.lan hF (by norm_num)), ← hc]; ring
  have ew : ∀ j, dcor F.n (X.str F).w (Y.str F).wt j = cc F.n w wt' j / (2 ^ 16 * c) := fun j => by
    rw [dcor_cc (x := w) (y := wt') (T := 256 * F.T) (fun i => by simp only [Der.str]; rw [hw.lan hF t2, div_div, mul_comm])
      (fun i => by simp only [Der.str]; rw [hwt'.lan hF t2, div_div, mul_comm]), hc]
    congr 1; ring
  have e0 : (2 : ℝ) ^ 16 * F.n * (F.T : ℝ) ^ 2 = 2 ^ 16 * c := by rw [hc]; ring
  unfold two ang
  rw [em, em, em, em, el, el, el, el, ew, ew, e0, sub_add_cancel, show -k - 1 = -(k + 1) by ring]
  have hK' : K = -|K| := by rw [abs_of_nonpos hK, neg_neg]
  generalize |K| = A at hK' ⊢
  have hA : 0 ≤ A := by linarith
  subst hK'
  have fin := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_nonneg.2 key) (show 0 ≤ 2 ^ 16 * c by positivity)) hA
  rw [zero_div, mul_zero] at fin
  rw [← sub_nonneg]
  refine fin.trans_eq ?_
  rw [hQ]
  rw [eL]; simp only [c2]; push_cast
  field_simp
  ring
end SigmaFifteen.Num
