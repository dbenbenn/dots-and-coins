import Solutions.Sigma15.SxGood3
/-!
# Up to 16384 tiles: the deposits of an end and of a crude interval
Copy of `NumGood5.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF
open SigmaFifteen.Num hiding sq
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

variable {F : Fmt}
/-! ### The accumulators -/
theorem loop_add (F : Fmt) (sg run : Bool) (g0 g1 h κ : ℕ → ℕ) (m i0 t0 t1 k0 : ℕ) (A : Acc) :
    Acc.loop F sg g0 g1 h κ m i0 (A.start F sg run i0 t0 t1 k0) = A.add (Acc.loop F sg g0 g1 h κ m i0 (Acc.zero.start F sg run i0 t0 t1 k0)) := by
  rw [Acc.loop_eq, Acc.loop_eq]
  cases run <;> cases sg <;> simp [Acc.add, Acc.start, Acc.zero, Acc.first, Acc.run]
theorem endIn_loop (F : Fmt) (sg : Bool) (x0 x1 P c h k m i : ℕ) (A : Acc) : endIn F sg x0 x1 P c h k m i A =
    Acc.loop F sg (fun x => law x0 (F.T * x) P + c) (fun x => law x1 (F.T * x) P + c) (fun _ => h) (fun _ => k) m i A := by
  induction m generalizing i A with
  | zero => rfl
  | succ m ih => rw [endIn, Acc.loop, ih]; rfl
/-- node of a crude interval -/
def crN (sl sh el eh g : ℕ) : ℕ := (seg sl eh g + seg sh el g) / 2
/-- its error -/
def crK (sl sh el eh t g : ℕ) : ℕ := max (seg sl eh g - crN sl sh el eh g) (max (segB sl eh g - (t - crN sl sh el eh g)) ((t - crN sl sh el eh g) - segB sh el g))
theorem crudeIn_loop (F : Fmt) (sg : Bool) (sl sh el eh t m i : ℕ) (A : Acc) : crudeIn F sg sl sh el eh t m i A =
    Acc.loop F sg (fun x => crN sl sh el eh (F.T * x)) (fun x => crN sl sh el eh (F.T * x)) (fun _ => 0) (fun x => crK sl sh el eh t (F.T * x)) m i A := by
  induction m generalizing i A with
  | zero => rfl
  | succ m ih => rw [crudeIn, Acc.loop, ih]; simp only [nmax_eq]; rfl

/-- tiles of a range -/
theorem tiles (hF : F.OK) {lo hi : ℕ} (h0 : lo ≤ hi) (hhi : hi ≤ 4 * TU) (hsp : hi ≤ lo + TU) :
    lo / F.T * F.T ≤ lo ∧ hi / F.T - lo / F.T ≤ F.n ∧ lo / F.T + (hi / F.T - lo / F.T) = hi / F.T ∧ hi / F.T ≤ 4 * F.n := by
  have hT := hF.tile_pos
  have h1 : lo / F.T ≤ hi / F.T := Nat.div_le_div_right h0
  have h2 : hi / F.T ≤ lo / F.T + F.n := by
    refine (Nat.div_le_div_right hsp).trans ?_
    rw [← hF.dvd, Nat.add_mul_div_left _ _ hT]
  have h3 : hi / F.T ≤ 4 * F.n := by
    refine (Nat.div_le_div_right hhi).trans ?_
    rw [← hF.dvd, show 4 * (F.T * F.n) = F.T * (4 * F.n) by ring, Nat.mul_div_cancel_left _ hT]
  exact ⟨Nat.div_mul_le_self _ _, by omega, by omega, h3⟩

/-! ### Means -/
section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem int_mem {f : Ω → ℝ} (hf : Integrable f μ) {a b : ℝ} (h : ∀ᵐ ω ∂μ, a ≤ f ω ∧ f ω ≤ b) : a ≤ ∫ ω, f ω ∂μ ∧ ∫ ω, f ω ∂μ ≤ b := by
  have h1 := integral_mono_ae (integrable_const a) hf (h.mono fun ω hω => hω.1)
  have h2 := integral_mono_ae hf (integrable_const b) (h.mono fun ω hω => hω.2)
  simp only [integral_const, probReal_univ, one_smul] at h1 h2
  exact ⟨h1, h2⟩
theorem int_abs {f : Ω → ℝ} (hf : Integrable f μ) {a : ℝ} (h : ∀ᵐ ω ∂μ, |f ω| ≤ a) : |∫ ω, f ω ∂μ| ≤ a :=
  abs_le.2 (int_mem hf (h.mono fun _ hω => abs_le.1 hω))
theorem int_of_mem {f : Ω → ℝ} (hf : Measurable f) {a b : ℝ} (h : ∀ᵐ ω ∂μ, a ≤ f ω ∧ f ω ≤ b) : Integrable f μ :=
  Integrable.of_mem_Icc a b hf.aemeasurable (h.mono fun _ hω => hω)
theorem pp_scale {c : ℝ} (hc : 0 < c) (u : ℝ) : c * pp u = pp (c * u) := by
  unfold pp; rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
theorem pp_lip (u v : ℝ) {k : ℝ} (h : |u - v| ≤ k) : |pp u - pp v| ≤ k ∧ |(u - v) - (pp u - pp v)| ≤ k := by
  rw [abs_le] at h
  unfold pp
  rcases max_cases u 0 with ⟨e, h1⟩ | ⟨e, h1⟩ <;> rcases max_cases v 0 with ⟨e', h2⟩ | ⟨e', h2⟩ <;> rw [e, e', abs_le, abs_le] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- the digits of an end from its tail in units -/
theorem dgt_tail (hF : F.OK) {z : Ω → ℝ} (hz : Integrable z μ) (i : ℤ) :
    dgt μ z i = ((F.T : ℝ) * ∫ ω, pp (z ω - i) ∂μ - F.T * ∫ ω, pp (z ω - (i + 1)) ∂μ) / F.T := by
  have hT : (F.T : ℝ) ≠ 0 := by have := hF.tile_pos; positivity
  rw [dgt, integral_H μ hz]; field_simp

/-! ### An end -/
theorem adist_abs (a b : ℕ) : (adist a b : ℝ) = |(a : ℝ) - b| := by
  simp only [adist, add', sub']
  rcases le_total a b with h | h
  · have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]; ring
  · have h' : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]

/-- the numbers of an end -/
theorem endP_spec {hh k : ℕ} (hk : endOK hh k = true) : ∃ a b : ℝ,
    (∀ x y p, posE hh x y p = (1 - p) * (endP hh k).x0 + p * (endP hh k).x1 + a * x + b * y) ∧
    (max |a| |b| = (endP hh k).P ∨ a = 0 ∧ b = 0 ∧ ((endP hh k).P : ℝ) = 1) ∧ min |a| |b| = (endP hh k).m ∧
    |((endP hh k).x1 : ℝ) - (endP hh k).x0| = 2 * (endP hh k).v ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1, ((endP hh k).lo : ℝ) ≤ (1 - p) * (endP hh k).x0 + p * (endP hh k).x1 - |a| - |b| - k ∧
      (1 - p) * (endP hh k).x0 + p * (endP hh k).x1 + |a| + |b| + k ≤ (endP hh k).hi) ∧
    0 < (endP hh k).P ∧ (endP hh k).lo ≤ (endP hh k).x0 ∧ (endP hh k).lo ≤ (endP hh k).x1 ∧ (endP hh k).x0 ≤ (endP hh k).hi ∧ (endP hh k).x1 ≤ (endP hh k).hi ∧
    (endP hh k).v ≤ (endP hh k).hi ∧ (endP hh k).P ≤ (endP hh k).hi ∧ (endP hh k).m ≤ (endP hh k).hi ∧ k ≤ (endP hh k).hi := by
  simp only [endOK, Bool.and_eq_true] at hk
  obtain ⟨hk, h1⟩ := hk
  have hk := Nat.le_of_ble_eq_true hk
  have h1 := Nat.le_of_ble_eq_true h1
  have c41 := adist_abs (fld hh 41) h0
  have c69 := adist_abs (fld hh 69) h0
  have c97 := adist_abs (fld hh 97) h0
  have n97 : adist (fld hh 97) h0 = (fld hh 97 - h0) + (h0 - fld hh 97) := rfl
  simp only [endP, posE, nmax_eq, nmin_eq, add', sub', mul', mod'] at hk ⊢
  rw [← Nat.cast_mul]
  generalize (hh % 8192) * STEP = t at *
  generalize fld hh 13 = f at *
  generalize adist (fld hh 41) h0 = p at *
  generalize adist (fld hh 69) h0 = q at *
  generalize adist (fld hh 97) h0 = v at *
  generalize fld hh 97 = f3 at *
  generalize fld hh 41 = f1 at *
  generalize fld hh 69 = f2 at *
  have hH : H0 = 4096 * h0 := by norm_num [H0, h0]
  rw [hH] at hk ⊢
  generalize h0 = z at *
  have e0 : ((t + 4096 * f - 4096 * f3 : ℕ) : ℝ) = t + 4096 * f - 4096 * f3 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e1 : ((t + 4096 * f + 4096 * f3 - 2 * (4096 * z) : ℕ) : ℝ) = t + 4096 * f + 4096 * f3 - 2 * (4096 * z) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((t + 4096 * f - 4096 * z - (4096 * p + 4096 * q + 4096 * v + k) : ℕ) : ℝ) = t + 4096 * f - 4096 * z - (4096 * p + 4096 * q + 4096 * v + k) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have e3 : ((t + 4096 * f - 4096 * z + (4096 * p + 4096 * q + 4096 * v + k) : ℕ) : ℝ) = t + 4096 * f - 4096 * z + (4096 * p + 4096 * q + 4096 * v + k) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  have a1 : |4096 * ((f1 : ℝ) - z)| = (4096 * p : ℕ) := by rw [abs_mul, ← c41, abs_of_pos (by norm_num)]; push_cast; ring
  have a2 : |4096 * ((f2 : ℝ) - z)| = (4096 * q : ℕ) := by rw [abs_mul, ← c69, abs_of_pos (by norm_num)]; push_cast; ring
  refine ⟨4096 * ((f1 : ℝ) - z), 4096 * ((f2 : ℝ) - z), fun x y p' => ?_, ?_, ?_, ?_, fun p' hp => ?_, ?_⟩
  · rw [e0, e1]; ring
  · rw [a1, a2]
    by_cases h : 4096 * p = 0 ∧ 4096 * q = 0
    · refine Or.inr ⟨?_, ?_, by rw [h.1, h.2]; norm_num⟩
      · rw [h.1] at a1; simpa using a1
      · rw [h.2] at a2; simpa using a2
    · left; exact_mod_cast (by omega : max (4096 * p) (4096 * q) = max (max (4096 * p) (4096 * q)) 1)
  · rw [a1, a2]; exact_mod_cast rfl
  · rw [e0, e1, show (t : ℝ) + 4096 * f + 4096 * f3 - 2 * (4096 * z) - (t + 4096 * f - 4096 * f3) = 2 * 4096 * (f3 - z) by ring, abs_mul, ← c97,
      abs_of_pos (by norm_num)]; push_cast; ring
  · rw [e0, e1, e2, e3, a1, a2]
    push_cast
    have b1 : |(2 * p' - 1) * ((f3 : ℝ) - z)| ≤ v := by
      rw [abs_mul, ← c97]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by rw [abs_le]; constructor <;> linarith [hp.1, hp.2])
    have b1 := abs_le.1 b1
    constructor <;> nlinarith
  · clear a1 a2 e0 e1 e2 e3 c41 c69 c97
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- the arithmetic of `uendAux` at a grid angle -/
theorem uend_arith {p L0 L1 l0 l1 c e h k I J δ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (a0 : l0 ≤ L0 ∧ L0 ≤ l0 + 1) (a1 : l1 ≤ L1 ∧ L1 ≤ l1 + 1)
    (hI : (1 - p) * L0 + p * L1 - e - 1 / 4 ≤ I ∧ I ≤ (1 - p) * L0 + p * L1 + c) (hJ : |J - I| ≤ k) (hδ : |δ - (J - I)| ≤ k) (h1 : 2 * h ≤ c + e) (h2 : c + e ≤ 2 * h + 1) :
    |J - ((1 - p) * (l0 + c - h) + p * (l1 + c - h))| ≤ k + (c + e) - h + 2 ∧ |δ - (J - ((1 - p) * (l0 + c - h) + p * (l1 + c - h)))| ≤ k + (c + e) - h + 2 := by
  obtain ⟨p0, p1⟩ := hp
  have q0 : 0 ≤ 1 - p := by linarith
  have b1 := mul_le_mul_of_nonneg_left a0.1 q0
  have b2 := mul_le_mul_of_nonneg_left a0.2 q0
  have b3 := mul_le_mul_of_nonneg_left a1.1 p0
  have b4 := mul_le_mul_of_nonneg_left a1.2 p0
  rw [abs_le] at hJ hδ
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

/-- **An end**: in the uniform coordinates `φ` of the region it is linear up to `k`. -/
theorem Good.uend (hF : F.OK) {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (h : Good F N A a) (sg : Bool) {hh k : ℕ} (hk : endOK hh k = true)
    (hhi : (endP hh k).hi ≤ 4 * TU) (hsp : (endP hh k).hi ≤ (endP hh k).lo + TU) {φ : Ω → ℝ × ℝ} (hφ : MeasurePreserving φ μ U) {z : ℝ → Ω → ℝ} (hz : ∀ p, Measurable (z p))
    (hp : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, |z p ω - posE hh (φ ω).1 (φ ω).2 p / F.T| ≤ k / F.T) :
    Good F (N + (F.n + 2)) (uend F sg hh k A) fun p i => a p i + sgn sg * dg μ F.n (z p) i := by
  obtain ⟨α, β, hpos, hP, hm, hv, hr, hP0, l0, l1, k0, k1, bv, bP, bm, bk⟩ := endP_spec hk
  have hdef : NF.uend F sg hh k A = uendAux F sg (endP hh k).x0 (endP hh k).x1 (endP hh k).v (endP hh k).P (endP hh k).m k (endP hh k).lo (endP hh k).hi A := rfl
  rw [hdef]
  generalize endP hh k = e at *
  obtain ⟨x0, x1, v, P, m, lo, hi⟩ := e
  dsimp only at *
  have hT := hF.tile_pos
  have hT' : (0 : ℝ) < F.T := by exact_mod_cast hT
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP0
  obtain ⟨d1, d2, d3, d4⟩ := tiles hF (l0.trans k0) hhi hsp
  have hTU : TU ≤ 2 ^ 43 := by norm_num [TU, NA, STEP]
  -- the two one-sided errors
  have hP12 : 0 < 12 * P := by omega
  have hP4 : 0 < 4 * P := by omega
  obtain ⟨c, hc⟩ : ∃ c, c = min (cdiv m 2) (cdiv (m * m) (12 * P)) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (cdiv v 2) (cdiv (v * v) (4 * P)) := ⟨_, rfl⟩
  have c1 : min ((m : ℝ) / 2) ((m : ℝ) ^ 2 / (12 * P)) ≤ c := by
    rw [hc, Nat.cast_min]
    exact min_le_min (by exact_mod_cast le_cdiv m two_pos) (by have := le_cdiv (m * m) hP12; push_cast at this; rwa [← sq] at this)
  have c2 : min ((v : ℝ) / 2) ((v : ℝ) ^ 2 / (4 * P)) ≤ ε := by
    rw [hε, Nat.cast_min]
    exact min_le_min (by exact_mod_cast le_cdiv v two_pos) (by have := le_cdiv (v * v) hP4; push_cast at this; rwa [← sq] at this)
  have c3 : c ≤ m := hc ▸ (min_le_left _ _).trans (cdiv_le m two_pos)
  have c4 : ε ≤ v := hε ▸ (min_le_left _ _).trans (cdiv_le v two_pos)
  have e : uendAux F sg x0 x1 v P m k lo hi A = A.add (Acc.loop F sg (fun x => law x0 (F.T * x) P + c) (fun x => law x1 (F.T * x) P + c) (fun _ => (c + ε) / 2)
      (fun _ => k + (c + ε) - (c + ε) / 2 + 2) (hi / F.T - lo / F.T) (lo / F.T) (Acc.zero.start F sg true (lo / F.T) (x0 - lo / F.T * F.T) (x1 - lo / F.T * F.T) k)) := by
    rw [← loop_add, ← endIn_loop, hc, hε, ← nmin_eq, ← nmin_eq, Nat.add_comm (nmin (cdiv m 2) _)]
    simp only [uendAux, add', sub', mul', div']; rfl
  rw [e]
  refine (h.add (good_tails hF sg true (D := fun p => dgt μ (z p)) (T := fun p x => F.T * ∫ ω, pp (z p ω - x) ∂μ) d2 (d3.trans_le d4)
    (by omega) (by omega) (by omega) (fun x _ _ => ?_) fun p hpI => ?_)).mono (by omega)
  · have := law_le x0 (F.T * x) hP0; have := law_le x1 (F.T * x) hP0
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨r1, r2⟩ := hr p hpI
  set W : ℝ := (1 - p) * x0 + p * x1 with hW
  set Z : Ω → ℝ := fun ω => W + α * (φ ω).1 + β * (φ ω).2 with hZ
  have hφm := hφ.measurable
  have hZm : Measurable Z := by fun_prop
  have hzm := hz p
  have ae1 : ∀ᵐ ω ∂μ, |F.T * z p ω - Z ω| ≤ k := (hp p hpI).mono fun ω hω => by
    rw [hpos] at hω
    have : F.T * z p ω - Z ω = F.T * (z p ω - ((1 - p) * x0 + p * x1 + α * (φ ω).1 + β * (φ ω).2) / F.T) := by simp only [hZ, hW]; field_simp
    rw [this, abs_mul, abs_of_pos hT']
    calc _ ≤ F.T * (k / F.T : ℝ) := mul_le_mul_of_nonneg_left hω hT'.le
      _ = _ := by field_simp
  have ae2 : ∀ᵐ ω ∂μ, |(φ ω).1| ≤ 1 ∧ |(φ ω).2| ≤ 1 := hφ.quasiMeasurePreserving.ae ae_U
  have ae3 : ∀ᵐ ω ∂μ, W - |α| - |β| ≤ Z ω ∧ Z ω ≤ W + |α| + |β| := ae2.mono fun ω ⟨h1, h2⟩ => by
    have a1 : |α * (φ ω).1| ≤ |α| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h1
    have a2 : |β * (φ ω).2| ≤ |β| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2
    have a1 := abs_le.1 a1; have a2 := abs_le.1 a2
    simp only [hZ]; constructor <;> linarith
  have ae4 : ∀ᵐ ω ∂μ, (lo : ℝ) ≤ F.T * z p ω ∧ F.T * z p ω ≤ hi := by
    filter_upwards [ae1, ae3] with ω h1 h3
    have h1 := abs_le.1 h1; constructor <;> linarith
  have iZ : Integrable Z μ := int_of_mem hZm ae3
  have iz : Integrable (fun ω => F.T * z p ω) μ := int_of_mem (hzm.const_mul _) ae4
  have iz' : Integrable (z p) μ := by
    have := iz.const_mul (F.T : ℝ)⁻¹
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only; field_simp
  have tail : ∀ x : ℝ, F.T * ∫ ω, pp (z p ω - x) ∂μ = ∫ ω, pp (F.T * z p ω - F.T * x) ∂μ := fun x => by
    rw [← integral_const_mul]; congr 1; ext ω; rw [pp_scale hT', mul_sub]
  have push : ∀ f : ℝ × ℝ → ℝ, Continuous f → ∫ ω, f (φ ω) ∂μ = ∫ y, f y ∂U := fun f hf => by
    rw [← hφ.map_eq, integral_map hφm.aemeasurable hf.aestronglyMeasurable]
  have mZ : ∫ ω, Z ω ∂μ = W := by
    have h1 := push (fun y => W + α * y.1 + β * y.2) (by fun_prop)
    have i1 : Integrable (fun y : ℝ × ℝ => y.1) U := intU measurable_fst (C := 1) fun z h _ => h
    have i2 : Integrable (fun y : ℝ × ℝ => y.2) U := intU measurable_snd (C := 1) fun z _ h => h
    have h2 : ∫ y : ℝ × ℝ, y.2 ∂U = 0 := by have := U_swap fun y => y.1; simpa [U_x] using this
    simp only [hZ]
    have i3 : Integrable (fun y : ℝ × ℝ => α * y.1) U := i1.const_mul _
    have i4 : Integrable (fun y : ℝ × ℝ => β * y.2) U := i2.const_mul _
    have i5 : Integrable (fun y : ℝ × ℝ => W + α * y.1) U := (integrable_const W).add i3
    rw [h1, integral_add i5 i4, integral_add (integrable_const _) i3, integral_const_mul, integral_const_mul, U_x, h2]
    simp
  refine ⟨fun i => dgt_tail hF iz' i, fun x hx => ?_, ∫ ω, (F.T * z p ω - Z ω) ∂μ, int_abs (iz.sub iZ) ae1, fun x hx => ?_, fun x hx hx' => ?_⟩
  · rw [tail]
    have hx1 : (hi : ℝ) ≤ F.T * x := by
      have h1 : ((hi / F.T : ℕ) : ℤ) + 1 ≤ x := by rw [← d3]; push_cast; push_cast at hx; omega
      have h2 := (Nat.lt_mul_div_succ hi hT).le
      have h3 : ((hi / F.T : ℕ) : ℝ) + 1 ≤ x := by have := (Int.cast_le (R := ℝ)).2 h1; push_cast at this ⊢; exact this
      calc (hi : ℝ) ≤ F.T * (((hi / F.T : ℕ) : ℝ) + 1) := by exact_mod_cast h2
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hT'.le
    rw [integral_congr_ae (g := fun _ => 0) (ae4.mono fun ω hω => pp_of_nonpos (by linarith [hω.2]))]; simp
  · rw [tail]
    have hx0 : (x : ℝ) ≤ ((lo / F.T : ℕ) : ℝ) := by have := (Int.cast_le (R := ℝ)).2 hx; rwa [Int.cast_natCast] at this
    have hx1 : F.T * (x : ℝ) ≤ lo := by
      calc F.T * (x : ℝ) ≤ F.T * ((lo / F.T : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hx0 hT'.le
        _ ≤ _ := by rw [mul_comm]; exact_mod_cast d1
    rw [integral_congr_ae (g := fun ω => F.T * z p ω - F.T * x) (ae4.mono fun ω hω => pp_of_nonneg (by linarith [hω.1])), integral_sub iz (integrable_const _),
      integral_sub iz iZ, mZ, Nat.cast_sub (d1.trans l0), Nat.cast_sub (d1.trans l1)]
    simp only [integral_const, probReal_univ, one_smul, if_true, hW]
    push_cast; ring
  · rw [tail]
    set g : ℝ := ((F.T * x : ℕ) : ℝ) with hg
    have hg' : (F.T : ℝ) * ((x : ℕ) : ℝ) = g := by rw [hg]; push_cast; ring
    rw [hg']
    have iJ : Integrable (fun ω => pp (F.T * z p ω - g)) μ := integrable_pp μ iz g
    have iI : Integrable (fun ω => pp (Z ω - g)) μ := integrable_pp μ iZ g
    have hI : ∫ ω, pp (Z ω - g) ∂μ = ∫ y, pp ((W - g) + α * y.1 + β * y.2) ∂U := by
      rw [← push (fun y => pp ((W - g) + α * y.1 + β * y.2)) (continuous_pp.comp (by fun_prop))]
      congr 1; ext ω; simp only [hZ]; congr 1; ring
    have hJ : |∫ ω, pp (F.T * z p ω - g) ∂μ - ∫ ω, pp (Z ω - g) ∂μ| ≤ k := by
      rw [← integral_sub iJ iI]
      exact int_abs (iJ.sub iI) (ae1.mono fun ω hω => (pp_lip _ _ (by rwa [sub_sub_sub_cancel_right])).1)
    have hδ : |∫ ω, (F.T * z p ω - Z ω) ∂μ - (∫ ω, pp (F.T * z p ω - g) ∂μ - ∫ ω, pp (Z ω - g) ∂μ)| ≤ k := by
      have i1 := iz.sub iZ
      have i2 := iJ.sub iI
      simp only [Pi.sub_def] at i1 i2
      rw [← integral_sub iJ iI, ← integral_sub i1 i2]
      refine int_abs (i1.sub i2) (ae1.mono fun ω hω => ?_)
      have := (pp_lip (F.T * z p ω - g) (Z ω - g) (k := k) (by rwa [sub_sub_sub_cancel_right])).2
      rwa [sub_sub_sub_cancel_right] at this
    have ml := mean_law hP' hP (W - g)
    rw [← hI, hm] at ml
    have cl := lawR_chord hP' hpI ((x0 : ℝ) - g) ((x1 : ℝ) - g)
    rw [show (1 - p) * ((x0 : ℝ) - g) + p * ((x1 : ℝ) - g) = W - g by rw [hW]; ring, sub_sub_sub_cancel_right, ← sq_abs, hv,
      show (2 * (v : ℝ)) / 4 = v / 2 by ring, show (2 * (v : ℝ)) ^ 2 / (16 * P) = v ^ 2 / (4 * P) by field_simp; ring] at cl
    have a0 := law_real x0 (F.T * x) hP0
    have a1 := law_real x1 (F.T * x) hP0
    rw [← hg] at a0 a1
    have h2 := Nat.div_add_mod (c + ε) 2
    have h3 := Nat.mod_lt (c + ε) two_pos
    have h4 : 2 * (((c + ε) / 2 : ℕ) : ℝ) ≤ c + ε := by exact_mod_cast (by omega : 2 * ((c + ε) / 2) ≤ c + ε)
    have h5 : (c : ℝ) + ε ≤ 2 * (((c + ε) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : c + ε ≤ 2 * ((c + ε) / 2) + 1)
    have := uend_arith hpI a0 a1 ⟨by linarith [ml.1, cl.2], by linarith [ml.2, cl.1]⟩ hJ hδ h4 h5
    have h6 : ((k + (c + ε) - (c + ε) / 2 + 2 : ℕ) : ℝ) = k + (c + ε) - ((c + ε) / 2 : ℕ) + 2 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
    rw [h6]
    simpa only [Nat.cast_add] using this
end
end SigmaFifteen.NF
