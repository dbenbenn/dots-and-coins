import Mathlib.MeasureTheory.Function.Floor
import Solutions.Sigma15.NumCell
import Solutions.Sigma15.NumZC
import Solutions.Sigma15.NumProd
import Solutions.Sigma15.NumMain
/-!
# The integer checker: from data files to the pair term and the one-partner term
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

/-- the bound for any sign is homogeneous in the coefficient -/
theorem two_smul (n : ℕ) (X Y : Str) {c : ℝ} (hc : 0 ≤ c) (K p p' : ℝ) (k : ℤ) (g : ℝ) : two n X Y (c * K) p p' k g = c * two n X Y K p p' k g := by
  unfold two; rw [abs_mul, abs_of_nonneg hc]; ring

theorem lan01 {F : Fmt} (hF : F.OKs) (a : ℕ) (h : LaneBd F a F.T) (i : ℤ) : 0 ≤ lan F a i ∧ lan F a i ≤ 1 := by
  have hT : (0 : ℝ) < F.T := by exact_mod_cast hF.okw.1.T_pos
  obtain ⟨x, hx⟩ := h.pkS hF.okw.1
  rw [hx.lanS hF.okw.1 (hF.okw.2.2.le.trans_lt (by norm_num)) i]
  exact ⟨by positivity, (div_le_one hT).2 (by exact_mod_cast hx.le i)⟩
theorem lan_nonneg (F : Fmt) (a : ℕ) (i : ℤ) : 0 ≤ lan F a i := by unfold lan; positivity
/-- **The derived strings, for positions `p ∈ J` only.** (At the other positions the strings describe some step function.) -/
theorem deriveS_soundP {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Fmt} (hF : F.OKs) {s : S4} {f : ℝ → ℝ → Ω → ℝ} {J : Set ℝ} (hJ : J ⊆ Set.Icc (0 : ℝ) 1)
    (hf : ∀ p ∈ J, Ind (f p)) (h3 : S4.small F s = true) {a : ℝ → ℤ → ℝ} (hs : s.Spec F a) (ha : ∀ p ∈ J, ∀ i, a p i = dig μ F.n (f p) i) :
    ((deriveS F s).strS F).Holds J μ F.n f ∧ (deriveS F s).BdS F := by
  classical
  have hn : 0 < F.n := by have := hF.n64; omega
  have hnr : (0 : ℝ) < F.n := by exact_mod_cast hn
  have hT : 0 < F.T := hF.okw.1.T_pos
  let v : ℝ → ℤ → ℝ := fun p i => (1 - p) * lan F s.m0 i + p * lan F s.m1 i
  let g : ℝ → ℝ → Ω → ℝ := fun p t ω => if p ∈ J then f p t ω else v p ⌊(F.n : ℝ) * t⌋
  have l0 := fun i => lan01 hF s.m0 hs.m0 i
  have l1 := fun i => lan01 hF s.m1 hs.m1 i
  have hv : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ v p i ∧ v p i ≤ 1 := fun p hp i => by
    have p0 := hp.1; have p1 := sub_nonneg.2 hp.2
    refine ⟨add_nonneg (mul_nonneg p1 (l0 i).1) (mul_nonneg p0 (l1 i).1), ?_⟩
    have := mul_le_mul_of_nonneg_left (l0 i).2 p1; have := mul_le_mul_of_nonneg_left (l1 i).2 p0
    simp only [v]; linarith
  have gi : ∀ p ∈ Set.Icc (0 : ℝ) 1, Ind (g p) := fun p hp => by
    by_cases h : p ∈ J
    · have : g p = f p := by funext t ω; simp [g, h]
      rw [this]; exact hf p h
    · have e : g p = fun t _ => v p ⌊(F.n : ℝ) * t⌋ := by funext t ω; simp [g, h]
      rw [e]
      refine ⟨?_, fun t _ => (hv p hp _).1, fun t _ => (hv p hp _).2, fun t _ => ?_⟩
      · exact (measurable_from_top (f := v p)).comp (Int.measurable_floor.comp (measurable_const.mul measurable_fst))
      · have : (F.n : ℝ) * (t + 1) = F.n * t + (F.n : ℤ) := by push_cast; ring
        rw [this, Int.floor_add_intCast]; simp [v, lan]
  have gs : s.Spec F fun p i => dig μ F.n (g p) i := by
    refine ⟨hs.m0, hs.m1, hs.dl, hs.rs, fun p hp => ?_⟩
    by_cases h : p ∈ J
    · have : g p = f p := by funext t ω; simp [g, h]
      simp only [this]
      have q := hs.dec p hp
      rwa [show a p = fun i : ℤ => dig μ F.n (f p) i from funext fun i => ha p h i] at q
    · have e : g p = fun t _ => v p ⌊(F.n : ℝ) * t⌋ := by funext t ω; simp [g, h]
      refine ⟨fun _ => 0, fun _ => 0, fun _ => rfl, fun i => ⟨?_, by rw [abs_zero]; exact lan_nonneg _ _ _, by rw [abs_zero]; exact lan_nonneg _ _ _⟩⟩
      simp only [e, sub_self, add_zero]
      unfold dig
      simp only [integral_const, probReal_univ, one_smul]
      have : ∫ τ in (0 : ℝ)..1, v p ⌊(F.n : ℝ) * (((i : ℝ) + τ) / F.n)⌋ = ∫ τ in (0 : ℝ)..1, v p i := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (1 : ℝ)))] with τ h1 hτ
        rw [Set.uIoc_of_le zero_le_one] at hτ
        have : τ < 1 := lt_of_le_of_ne hτ.2 h1
        rw [mul_div_cancel₀ _ hnr.ne', Int.floor_eq_iff.2 ⟨by linarith [hτ.1], by linarith⟩]
      rw [this]; simp [v]
  obtain ⟨H, B⟩ := deriveS_sound (μ := μ) hF gi h3 gs
  have eg : ∀ p ∈ J, g p = f p := fun p h => by funext t ω; simp [g, h]
  refine ⟨⟨hf, H.per, fun p hp => ?_, fun p hp i => ?_, H.up_node, fun p hp i => ?_, H.gr0_node, fun p hp i => ?_, fun p hp i => ?_, fun p hp i g' hg => ?_⟩, B⟩
  · have := H.dec p (hJ hp); rwa [eg p hp] at this
  · have := H.up_dig p (hJ hp) i; rwa [eg p hp] at this
  · have := H.gr_dig p (hJ hp) i; rwa [eg p hp] at this
  · have := H.va_dig p (hJ hp) i; rwa [eg p hp] at this
  · have := H.w_dig p (hJ hp) i; rwa [eg p hp] at this
  · have := H.wt_dig p (hJ hp) i g' hg; rwa [eg p hp] at this
/-- the positions with a positive distance -/
def Cell.J (C : Cell) : Set ℝ := {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < C.rr p}
theorem StoredP.holds {n : ℕ} (hn : 64 ≤ n) (hn' : n ≤ 1536) {C : Cell} {R : Set PQ} [IsProbabilityMeasure (nu R)] {a : Fin 2} {L : ℕ} (h : StoredP n C R a L)
    (hf : ∀ r, Ind (fam R a r)) (h3 : S4.small (mkFmtS n 64) (S4.load (mkFmtS n 64) L) = true) :
    ((deriveS (mkFmtS n 64) (S4.load (mkFmtS n 64) L)).strS (mkFmtS n 64)).Holds C.J (nu R) n (fun p => fam R a (C.rr p)) ∧ (deriveS (mkFmtS n 64) (S4.load (mkFmtS n 64) L)).BdS (mkFmtS n 64) := by
  obtain ⟨b, h, e⟩ := h
  exact deriveS_soundP (mkFmtS_ok hn hn') (fun p hp => hp.1) (fun p _ => hf _) h3 h fun p hp i => e p hp.1 hp.2 i

section
variable {ι : Type*} [DecidableEq ι] {L : ℕ} {bd : ℕ → ℝ} {I : Finset ι} {R : ι → Set PQ} {lb : ι → ℕ}
/-- **The pair term on a pair of cells against a table**, at the positive distances. `P` lists the products that are evaluated: bin, kinds of both partners, coefficient, stored strings of both;
`F = mkFmtS n 64`. A product that is not listed is dropped if its coefficient is nonnegative, else bounded by the trivial `7 / 2`; the latter are paid by `o'`. -/
theorem pair_tableP {n m : ℕ} (hm : n = 2 ^ m) (hn : 64 ≤ n) (hn' : n ≤ 1536) (HB : Bins L bd I R lb) (hbd : ∀ l, 0 < bd l) {q : ℕ → Quad} {κ u : ℝ}
    (hκ : 0 ≤ κ) (hu : 0 < u) {C C' : Cell} (P : List ((ι × Fin 2 × Fin 2) × Coef × ℕ × ℕ)) (hP : (P.map Prod.fst).Nodup)
    (hS : ∀ x ∈ P, (x.1.1 ∈ I ∧ volume (R x.1.1) ≠ 0) ∧ x.2.1.For u (κ * (6 * volume.real (R x.1.1)) * (q (lb x.1.1)).K x.1.2.1 x.1.2.2) ∧
      StoredP n C (R x.1.1) x.1.2.1 x.2.2.1 ∧ StoredP n C' (R x.1.1) x.1.2.2 x.2.2.2 ∧
      (S4.load (mkFmtS n 64) x.2.2.1).small (mkFmtS n 64) = true ∧ (S4.load (mkFmtS n 64) x.2.2.2).small (mkFmtS n 64) = true)
    (hup : (P.map fun x => x.2.1.up).sum ≤ 2 ^ 16) {o o' t00 t01 t10 t11 : ℕ} (ho : o + o' ≤ 2 ^ 61)
    (hrest : ∑ i ∈ I, ∑ a, ∑ a', (if (i, a, a') ∈ P.map Prod.fst then 0 else κ * (6 * volume.real (R i)) * max 0 (-(q (lb i)).K a a') * (7 / 2)) ≤
      u * (o' / (2 ^ 8 * n * 4096 ^ 2)))
    (ht : LaneBd (mkFmtS n 64) t00 (2 ^ 62) ∧ LaneBd (mkFmtS n 64) t01 (2 ^ 62) ∧ LaneBd (mkFmtS n 64) t10 (2 ^ 62) ∧ LaneBd (mkFmtS n 64) t11 (2 ^ 62))
    (h : pairOK (mkFmtS n 64) m (P.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) (o + o') t00 t01 t10 t11 = true)
    {p p' g : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (r0 : 0 < C.rr p) (s0 : 0 < C'.rr p') (hg : g ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    -(κ * Vterm L bd q (C.rr p) (C'.rr p') (2 * Real.pi * ((k + g) / n))) ≤
      u * ((1 - p) * (1 - p') * ang (tabR (mkFmtS n 64) o t00) k g + (1 - p) * p' * ang (tabR (mkFmtS n 64) o t01) k g + p * (1 - p') * ang (tabR (mkFmtS n 64) o t10) k g +
        p * p' * ang (tabR (mkFmtS n 64) o t11) k g) := by
  have hF := mkFmtS_ok hn hn'
  set F := mkFmtS n 64 with hFd
  have hFn : F.n = n := rfl
  have hFT : (F.T : ℝ) = 4096 := by rw [hFd]; norm_num [mkFmtS]
  have hn0 : 0 < n := by omega
  let T : Fin P.length → ι × Fin 2 × Fin 2 := fun j => (P[j]).1
  have hT : Function.Injective T := fun i j h => by
    have := List.nodup_iff_injective_get.1 hP
    have h' : (P.map Prod.fst).get ⟨i, by simp⟩ = (P.map Prod.fst).get ⟨j, by simp⟩ := by simpa [T] using h
    have := congrArg Fin.val (this h'); exact Fin.ext this
  have memT : ∀ t, t ∈ P.map Prod.fst ↔ ∃ j, T j = t := fun t => by
    rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨P[j], List.getElem_mem j.2, rfl⟩
  let X : Fin P.length → Str := fun j => (deriveS F (S4.load F (P[j]).2.2.1)).strS F
  let Y : Fin P.length → Str := fun j => (deriveS F (S4.load F (P[j]).2.2.2)).strS F
  let V : ι → ℝ := fun i => κ * (6 * volume.real (R i))
  have hV : ∀ i, 0 ≤ V i := fun i => by have := measureReal_nonneg (μ := volume) (s := R i); positivity
  let K : ι × Fin 2 × Fin 2 → ℝ := fun t => (q (lb t.1)).K t.2.1 t.2.2
  open Classical in
  let B : ι × Fin 2 × Fin 2 → ℝ := fun t => if h : ∃ j, T j = t then two n (X h.choose) (Y h.choose) (K t) p p' k g else max 0 (-K t) * (7 / 2)
  have hBT : ∀ j, B (T j) = two n (X j) (Y j) (K (T j)) p p' k g := fun j => by
    have h : ∃ j', T j' = T j := ⟨j, rfl⟩
    simp only [B, h, dif_pos, hT h.choose_spec]
  have hBn : ∀ t, t ∉ P.map Prod.fst → B t = max 0 (-K t) * (7 / 2) := fun t ht => by
    rw [memT] at ht; simp only [B, ht, dif_neg, not_false_iff]
  have main := neg_Vterm_le HB hbd q (r := C.rr p) (s := C'.rr p') (θ := (k + g) / n) hκ (fun i a a' => B (i, a, a')) (by
    intro i hi hv a a'
    have hfin := HB.fin hi
    have : IsProbabilityMeasure (nu (R i)) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hv hfin
    have IX : ∀ (C : Cell) (a : Fin 2) (p : ℝ), Ind (fam (R i) a (C.rr p)) := fun C a p => ind_fam (HB.meas i hi) (HB.lo i hi) a _
    by_cases h : ∃ j, T j = (i, a, a')
    · obtain ⟨j, hj⟩ := h
      rw [← hj, hBT, hj]
      obtain ⟨-, -, s1, s2, m1, m2⟩ := hS P[j] (List.getElem_mem j.2)
      have hj' : (P[j]).1 = (i, a, a') := hj
      rw [hj'] at s1 s2
      have dx := (s1.holds hn hn' (fun r => ind_fam (HB.meas i hi) (HB.lo i hi) a r) m1).1
      have dy := (s2.holds hn hn' (fun r => ind_fam (HB.meas i hi) (HB.lo i hi) a' r) m2).1
      exact term_two (nu (R i)) hn0 dx dy hp hp' ⟨hp, r0⟩ ⟨hp', s0⟩ hg k _
    · rw [hBn _ (by rwa [memT])]
      rcases le_total 0 (K (i, a, a')) with hK | hK
      · rw [max_eq_left (by linarith), zero_mul]; exact term_drop _ (IX C a p) (IX C' a' p') _ hK
      · rw [max_eq_right (by linarith), ← abs_of_nonpos hK, ← two_triv hn0 hK k]
        exact term_two (nu (R i)) hn0 (triv_holds (J := Set.Icc 0 1) fun p _ => IX C a p) (triv_holds (J := Set.Icc 0 1) fun p _ => IX C' a' p) hp hp' hp hp' hg k _)
  refine main.trans ?_
  have e1 : κ * ∑ i ∈ I, 6 * volume.real (R i) * ∑ a, ∑ a', B (i, a, a') = ∑ t ∈ I ×ˢ (univ : Finset (Fin 2 × Fin 2)), V t.1 * B t := by
    rw [sum_product, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]; simp only [V, mul_sum]; refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => by ring
  have hsub : (univ.image T) ⊆ I ×ˢ (univ : Finset (Fin 2 × Fin 2)) := fun t ht => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 ht
    exact mem_product.2 ⟨(hS P[j] (List.getElem_mem j.2)).1.1, mem_univ _⟩
  rw [e1, ← sum_sdiff hsub, sum_image fun a _ b _ h => hT h]
  have rest : ∑ t ∈ (I ×ˢ (univ : Finset (Fin 2 × Fin 2))) \ univ.image T, V t.1 * B t ≤ u * (o' / (2 ^ 8 * n * 4096 ^ 2)) := by
    refine le_trans (le_of_eq ?_) hrest
    have : ∑ i ∈ I, ∑ a, ∑ a', (if (i, a, a') ∈ P.map Prod.fst then 0 else κ * (6 * volume.real (R i)) * max 0 (-(q (lb i)).K a a') * (7 / 2)) =
        ∑ t ∈ I ×ˢ (univ : Finset (Fin 2 × Fin 2)), if t ∈ P.map Prod.fst then 0 else V t.1 * max 0 (-K t) * (7 / 2) := by
      rw [sum_product]; refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
    rw [this, ← sum_sdiff hsub, add_comm, sum_image fun a _ b _ h => hT h]
    rw [sum_eq_zero fun j _ => if_pos ((memT _).2 ⟨j, rfl⟩), zero_add]
    refine sum_congr rfl fun t ht => ?_
    have : t ∉ P.map Prod.fst := fun h => (mem_sdiff.1 ht).2 (by obtain ⟨j, rfl⟩ := (memT _).1 h; exact mem_image_of_mem _ (mem_univ _))
    rw [if_neg this, hBn t this]; ring
  let LL : List (Coef × Der × Der) := P.map fun x => (x.2.1, deriveS F (S4.load F x.2.2.1), deriveS F (S4.load F x.2.2.2))
  have hlen : LL.length = P.length := List.length_map _
  have key := tabOK1_sound hF hm LL (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      obtain ⟨⟨hi, hv⟩, -, s1, s2, m1, m2⟩ := hS x hx
      have : IsProbabilityMeasure (nu (R x.1.1)) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hv (HB.fin hi)
      exact ⟨(s1.holds hn hn' (fun r => ind_fam (HB.meas _ hi) (HB.lo _ hi) _ r) m1).2, (s2.holds hn hn' (fun r => ind_fam (HB.meas _ hi) (HB.lo _ hi) _ r) m2).2⟩) (by simpa [LL, List.map_map, Function.comp_def] using hup) ho ht (by simpa [LL, pairOK, prodsP_eq, List.map_map, Function.comp_def] using h) hu.le
    (fun j => if hj : j < P.length then V (T ⟨j, hj⟩).1 * K (T ⟨j, hj⟩) else 0) (by
      intro j hj
      have hj' : j < P.length := hlen ▸ hj
      simp only [hj', dif_pos, LL, List.getElem_map]
      exact (hS P[j] (List.getElem_mem hj')).2.1) hp hp' hg k
  have e2 : ∑ j : Fin P.length, V (T j).1 * B (T j) = ∑ j : Fin LL.length, two F.n ((LL[j]).2.1.strS F) ((LL[j]).2.2.strS F)
      (if hj : (j : ℕ) < P.length then V (T ⟨j, hj⟩).1 * K (T ⟨j, hj⟩) else 0) p p' k g := by
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun j => ?_
    have hj' : (j : ℕ) < P.length := j.2
    simp only [finCongr_apply, Fin.val_cast, hj', dif_pos, Fin.getElem_fin, LL, List.getElem_map]
    rw [hBT]; exact (two_smul n _ _ (hV _) _ _ _ _ _).symm
  have key2 := e2.le.trans key
  have shift : ∀ t, ang (tabR F (o + o') t) k g = ang (tabR F o t) k g - o' / (2 ^ 8 * n * 4096 ^ 2) := fun t => by
    unfold ang tabR; rw [hFT, hFn]; push_cast; ring
  simp only [shift] at key2
  have ek : ∀ (a b c d x : ℝ), (1 - p) * (1 - p') * (a - x) + (1 - p) * p' * (b - x) + p * (1 - p') * (c - x) + p * p' * (d - x) =
      (1 - p) * (1 - p') * a + (1 - p) * p' * b + p * (1 - p') * c + p * p' * d - x := fun a b c d x => by ring
  rw [ek, mul_sub] at key2
  linarith
/-- the coefficient of one partner -/
def K1 (q : Quad) (a : Fin 2) : ℝ := if a = 0 then (q.cM + q.cMM : ℝ) else (q.cM + q.cMM + q.cN + q.cMN + q.cNN : ℝ)
/-- the mean of digits up to the rest -/
theorem mean_dec {n : ℕ} {a A dl rs : ℤ → ℝ} (h : Dec n a A dl rs) : |∑ i ∈ range n, a i - ∑ i ∈ range n, A i| ≤ ∑ i ∈ range n, rs i := by
  obtain ⟨E, ρ, pE, e⟩ := h
  have t : ∑ i ∈ range n, (E i - E (i - 1)) = 0 := by
    have := sum_per (n := n) (G := fun i => E (i - 1)) (fun i => by rw [show i + (n : ℤ) - 1 = i - 1 + n by ring, pE]) 1
    simp only [add_sub_cancel_right] at this
    rw [sum_sub_distrib, this, sub_self]
  have : ∑ i ∈ range n, a i - ∑ i ∈ range n, A i = ∑ i ∈ range n, ρ i := by
    rw [sum_congr rfl fun (i : ℕ) _ => (e i).1, sum_add_distrib, sum_add_distrib, t]; ring
  rw [this]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (e i).2.2)
/-- what one listed string adds at the two distances -/
def c1 (F : Fmt) (x : Coef × S4) (m : ℕ) : ℝ := if x.1.neg then (x.1.up : ℝ) * lsum F x.2.rs - x.1.dn * lsum F m else x.1.up * (lsum F x.2.rs + lsum F m)
theorem oneSum_eq (F : Fmt) (L : List (Coef × S4)) (t : ℕ × ℕ × ℕ × ℕ) :
    ((oneSum F L t).1 : ℝ) - (oneSum F L t).2.2.1 = t.1 - t.2.2.1 + (L.map fun x => c1 F x x.2.m0).sum ∧
    ((oneSum F L t).2.1 : ℝ) - (oneSum F L t).2.2.2 = t.2.1 - t.2.2.2 + (L.map fun x => c1 F x x.2.m1).sum := by
  induction L generalizing t with
  | nil => simp [oneSum]
  | cons x L ih =>
    simp only [oneSum, List.map_cons, List.sum_cons]
    obtain ⟨h1, h2⟩ := ih (cond x.1.neg
      (t.1 +' x.1.up *' lsum F x.2.rs, t.2.1 +' x.1.up *' lsum F x.2.rs, t.2.2.1 +' x.1.dn *' lsum F x.2.m0, t.2.2.2 +' x.1.dn *' lsum F x.2.m1)
      (t.1 +' x.1.up *' (lsum F x.2.rs +' lsum F x.2.m0), t.2.1 +' x.1.up *' (lsum F x.2.rs +' lsum F x.2.m1), t.2.2.1, t.2.2.2))
    rw [h1, h2]
    unfold c1
    cases x.1.neg <;> simp <;> constructor <;> ring
/-- **The one-partner term on a cell against two numbers**, at the positive distances. -/
theorem one_tableP {n : ℕ} (hn : 64 ≤ n) (hn' : n ≤ 1536) (HB : Bins L bd I R lb) (hbd : ∀ l, 0 < bd l) {q : ℕ → Quad} {κ u : ℝ}
    (hκ : 0 ≤ κ) (hu : 0 < u) {C : Cell} (P : List ((ι × Fin 2) × Coef × ℕ)) (hP : (P.map Prod.fst).Nodup)
    (hS : ∀ x ∈ P, x.1.1 ∈ I ∧ x.2.1.For u (κ * (12 * volume.real (R x.1.1)) * K1 (q (lb x.1.1)) x.1.2) ∧ StoredP n C (R x.1.1) x.1.2 x.2.2 ∧ volume (R x.1.1) ≠ 0)
    {o o' s0 s1 : ℕ}
    (hrest : ∑ i ∈ I, ∑ a, (if (i, a) ∈ P.map Prod.fst then 0 else κ * (12 * volume.real (R i)) * max 0 (-K1 (q (lb i)) a)) ≤ u * (o' / (n * 4096)))
    (h : oneOK (mkFmtS n 64) (P.map fun x => (x.2.1, S4.load (mkFmtS n 64) x.2.2)) (o + o') s0 s1 = true) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (r0 : 0 < C.rr p) :
    -(κ * Sterm L bd q (C.rr p)) ≤ u * ((1 - p) * (s0 - o) + p * (s1 - o)) / (n * 4096) := by
  have hF := mkFmtS_ok hn hn'
  set F := mkFmtS n 64 with hFd
  have hFT : (F.T : ℝ) = 4096 := by rw [hFd]; norm_num [mkFmtS]
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  let V : ι → ℝ := fun i => κ * (12 * volume.real (R i))
  have hV : ∀ i, 0 ≤ V i := fun i => by have := measureReal_nonneg (μ := volume) (s := R i); positivity
  let m : ι × Fin 2 → ℝ := fun t => ∫ τ in (0 : ℝ)..1, ∫ y, fam (R t.1) t.2 (C.rr p) τ y ∂nu (R t.1)
  let K : ι × Fin 2 → ℝ := fun t => K1 (q (lb t.1)) t.2
  let T : Fin P.length → ι × Fin 2 := fun j => (P[j]).1
  have hT : Function.Injective T := fun i j h => by
    have := List.nodup_iff_injective_get.1 hP
    have h' : (P.map Prod.fst).get ⟨i, by simp⟩ = (P.map Prod.fst).get ⟨j, by simp⟩ := by simpa [T] using h
    have := congrArg Fin.val (this h'); exact Fin.ext this
  have memT : ∀ t, t ∈ P.map Prod.fst ↔ ∃ j, T j = t := fun t => by
    rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨P[j], List.getElem_mem j.2, rfl⟩
  have hsub : (univ.image T) ⊆ I ×ˢ (univ : Finset (Fin 2)) := fun t ht => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 ht
    exact mem_product.2 ⟨(hS P[j] (List.getElem_mem j.2)).1, mem_univ _⟩
  have e1 : -(κ * Sterm L bd q (C.rr p)) = ∑ t ∈ I ×ˢ (univ : Finset (Fin 2)), -(V t.1 * K t * m t) := by
    rw [Sterm_eq HB hbd, sum_product, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]; simp only [V, K, K1, m, if_true, one_ne_zero, if_false]; ring
  have rest : ∑ t ∈ (I ×ˢ (univ : Finset (Fin 2))) \ univ.image T, -(V t.1 * K t * m t) ≤ u * (o' / (n * 4096)) := by
    refine le_trans ?_ hrest
    have : ∑ i ∈ I, ∑ a, (if (i, a) ∈ P.map Prod.fst then 0 else κ * (12 * volume.real (R i)) * max 0 (-K1 (q (lb i)) a)) =
        ∑ t ∈ I ×ˢ (univ : Finset (Fin 2)), if t ∈ P.map Prod.fst then 0 else V t.1 * max 0 (-K t) := by
      rw [sum_product]
    rw [this, ← sum_sdiff hsub, add_comm, sum_image fun a _ b _ h => hT h]
    rw [sum_eq_zero fun j _ => if_pos ((memT _).2 ⟨j, rfl⟩), zero_add]
    refine sum_le_sum fun t ht => ?_
    have ht' : t ∉ P.map Prod.fst := fun h => (mem_sdiff.1 ht).2 (by obtain ⟨j, rfl⟩ := (memT _).1 h; exact mem_image_of_mem _ (mem_univ _))
    have hi := (mem_product.1 (mem_sdiff.1 ht).1).1
    rw [if_neg ht']
    by_cases hv : volume (R t.1) = 0
    · have : V t.1 = 0 := by simp [V, Measure.real, hv]
      rw [this]; simp
    have : IsProbabilityMeasure (nu (R t.1)) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hv (HB.fin hi)
    have hI := ind_fam (HB.meas _ hi) (HB.lo _ hi) t.2 (C.rr p)
    have hm : m t ∈ Set.Icc (0 : ℝ) 1 := by
      have e := mean_eq (nu (R t.1)) hn0 hI
      have d := fun i : ℤ => dig_mem (n := n) (nu (R t.1)) hI i
      change (m t) = _ at e
      rw [e]
      exact ⟨div_nonneg (sum_nonneg fun i _ => (d i).1) hnr.le, (div_le_one hnr).2 ((sum_le_sum (g := fun _ => (1 : ℝ)) fun (i : ℕ) _ => (d i).2).trans (by simp))⟩
    rw [mul_assoc, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (hV _)
    rcases le_total 0 (K t) with hK | hK
    · exact (by have := mul_nonneg hK hm.1; linarith : -(K t * m t) ≤ 0).trans (le_max_left _ _)
    · exact (by have := mul_nonneg (neg_nonneg.2 hK) (sub_nonneg.2 hm.2); linarith : -(K t * m t) ≤ -K t).trans (le_max_right _ _)
  let G : ((ι × Fin 2) × Coef × ℕ) → ℝ := fun x => (1 - p) * c1 F (x.2.1, S4.load F x.2.2) (S4.load F x.2.2).m0 + p * c1 F (x.2.1, S4.load F x.2.2) (S4.load F x.2.2).m1
  have one : ∀ j : Fin P.length, -(V (T j).1 * K (T j) * m (T j)) ≤ u / (n * 4096) * G P[j] := fun j => by
    obtain ⟨hi, hk, ⟨a', hs, ha'⟩, hv⟩ := hS P[j] (List.getElem_mem j.2)
    have : IsProbabilityMeasure (nu (R (T j).1)) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hv (HB.fin hi)
    have hI := ind_fam (HB.meas _ hi) (HB.lo _ hi) (T j).2 (C.rr p)
    have e := mean_eq (nu (R (T j).1)) hn0 hI
    change m (T j) = _ at e
    have d := mean_dec (hs.dec p hp)
    rw [show a' p = _ from funext fun i => ha' p hp r0 i] at d
    have q0 := lsum_eq hF (hF.okw.2.2.le.trans (by norm_num)) hs.m0
    have q1 := lsum_eq hF (hF.okw.2.2.le.trans (by norm_num)) hs.m1
    have q2 := lsum_eq hF le_rfl hs.rs
    rw [show (F.n : ℕ) = n from rfl, hFT] at q0 q1 q2
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, show ((mkFmtS n 64).n : ℕ) = n from rfl, ← hFd, q0, q1, q2] at d
    change |(∑ i ∈ range n, dig (nu (R (T j).1)) n (fam (R (T j).1) (T j).2 (C.rr p)) i) - _| ≤ _ at d
    have e' : ∑ i ∈ range n, dig (nu (R (T j).1)) n (fam (R (T j).1) (T j).2 (C.rr p)) i = m (T j) * n := by rw [e, div_mul_cancel₀ _ hnr.ne']
    rw [e'] at d
    change Coef.For _ u (V (T j).1 * K (T j)) at hk
    have hm0 : 0 ≤ m (T j) := by rw [e]; exact div_nonneg (sum_nonneg fun i _ => (dig_mem (n := n) (nu (R (T j).1)) hI i).1) hnr.le
    generalize V (T j).1 * K (T j) = k at *
    generalize m (T j) = μ at *
    simp only [G, c1]
    rw [show (F : Fmt) = F from rfl] at *
    set M0 : ℝ := (lsum F (S4.load F (P[j]).2.2).m0 : ℝ) with hM0
    set M1 : ℝ := (lsum F (S4.load F (P[j]).2.2).m1 : ℝ) with hM1
    set Rs : ℝ := (lsum F (S4.load F (P[j]).2.2).rs : ℝ) with hRs
    have n0 : 0 ≤ M0 := by positivity
    have n1 : 0 ≤ M1 := by positivity
    have n2 : 0 ≤ Rs := by positivity
    have hp0 := hp.1
    have hp1 := sub_nonneg.2 hp.2
    set M := (1 - p) * M0 + p * M1 with hM
    have nM : 0 ≤ M := by positivity
    have d' : |μ * (n * 4096) - M| ≤ Rs := by
      have : μ * n - ((1 - p) * (M0 / 4096) + p * (M1 / 4096)) = (μ * (n * 4096) - M) / 4096 := by rw [hM]; ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4096), div_le_div_iff_of_pos_right (by norm_num)] at d
      exact d
    obtain ⟨d1, d2⟩ := abs_le.1 d'
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rcases hk with ⟨hb, k1, k2⟩ | ⟨hb, k1, k2⟩
    · simp only [hb, Bool.false_eq_true, if_false]
      have a1 := mul_le_mul_of_nonneg_left (show μ * (n * 4096) ≤ M + Rs by linarith) (neg_nonneg.2 k1)
      have a2 := mul_le_mul_of_nonneg_right k2 (show 0 ≤ M + Rs by positivity)
      calc _ = -k * (μ * (n * 4096)) := by ring
        _ ≤ _ := a1.trans a2
        _ = _ := by rw [hM]; ring
    · simp only [hb, if_true]
      have k0 : 0 ≤ k := le_trans (by positivity) k1
      have a1 := mul_le_mul_of_nonneg_left (show M - Rs ≤ μ * (n * 4096) by linarith) k0
      have a2 := mul_le_mul_of_nonneg_right k1 nM
      have a3 := mul_le_mul_of_nonneg_right k2 n2
      calc _ = -(k * (μ * (n * 4096))) := by ring
        _ ≤ -(k * (M - Rs)) := neg_le_neg a1
        _ ≤ (P[j]).2.1.up * u * Rs - (P[j]).2.1.dn * u * M := by linarith
        _ = _ := by rw [hM]; ring
  have listed : ∑ j, -(V (T j).1 * K (T j) * m (T j)) ≤ u / (n * 4096) * (P.map G).sum := by
    refine (sum_le_sum fun j _ => one j).trans (le_of_eq ?_)
    rw [← mul_sum, ← Fin.sum_univ_fun_getElem]; rfl
  obtain ⟨o1, o2⟩ := oneSum_eq F (P.map fun x => (x.2.1, S4.load F x.2.2)) (0, 0, 0, 0)
  simp only [oneOK, Bool.and_eq_true, Nat.ble_eq, add'] at h
  have h1 : ((oneSum F (P.map fun x => (x.2.1, S4.load F x.2.2)) (0, 0, 0, 0)).1 : ℝ) + (o + o') ≤ s0 + (oneSum F (P.map fun x => (x.2.1, S4.load F x.2.2)) (0, 0, 0, 0)).2.2.1 := by exact_mod_cast h.1
  have h2 : ((oneSum F (P.map fun x => (x.2.1, S4.load F x.2.2)) (0, 0, 0, 0)).2.1 : ℝ) + (o + o') ≤ s1 + (oneSum F (P.map fun x => (x.2.1, S4.load F x.2.2)) (0, 0, 0, 0)).2.2.2 := by exact_mod_cast h.2
  simp only [Nat.cast_zero, sub_zero, zero_add, List.map_map, Function.comp_def] at o1 o2
  have sG : (P.map G).sum = (1 - p) * (P.map fun x => c1 F (x.2.1, S4.load F x.2.2) (S4.load F x.2.2).m0).sum + p * (P.map fun x => c1 F (x.2.1, S4.load F x.2.2) (S4.load F x.2.2).m1).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
  have fin : (P.map G).sum ≤ (1 - p) * (s0 - o) + p * (s1 - o) - o' := by
    rw [sG, ← o1, ← o2]
    have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hp.2)
    have := mul_le_mul_of_nonneg_left h2 hp.1
    linarith
  rw [e1, ← sum_sdiff hsub, sum_image fun a _ b _ h => hT h]
  have := mul_le_mul_of_nonneg_left fin (show 0 ≤ u / (n * 4096) by positivity)
  calc _ ≤ u * (o' / (n * 4096)) + u / (n * 4096) * ((1 - p) * (s0 - o) + p * (s1 - o) - o') := by linarith
    _ = _ := by ring

/-- **The pair term on a pair of cells against a table.** `P` lists the products that are evaluated: bin, kinds of both partners, coefficient, stored strings of both;
`F = mkFmtS n 64`. A product that is not listed is dropped if its coefficient is nonnegative, else bounded by the trivial `7 / 2`; the latter are paid by `o'`. -/
theorem pair_table {n m : ℕ} (hm : n = 2 ^ m) (hn : 64 ≤ n) (hn' : n ≤ 1536) (HB : Bins L bd I R lb) (hbd : ∀ l, 0 < bd l) {q : ℕ → Quad} {κ u : ℝ}
    (hκ : 0 ≤ κ) (hu : 0 < u) {C C' : Cell} (hC : C.OK) (hC' : C'.OK) (P : List ((ι × Fin 2 × Fin 2) × Coef × ℕ × ℕ)) (hP : (P.map Prod.fst).Nodup)
    (hS : ∀ x ∈ P, (x.1.1 ∈ I ∧ volume (R x.1.1) ≠ 0) ∧ x.2.1.For u (κ * (6 * volume.real (R x.1.1)) * (q (lb x.1.1)).K x.1.2.1 x.1.2.2) ∧
      Stored n C (R x.1.1) x.1.2.1 x.2.2.1 ∧ Stored n C' (R x.1.1) x.1.2.2 x.2.2.2 ∧
      (S4.load (mkFmtS n 64) x.2.2.1).small (mkFmtS n 64) = true ∧ (S4.load (mkFmtS n 64) x.2.2.2).small (mkFmtS n 64) = true)
    (hup : (P.map fun x => x.2.1.up).sum ≤ 2 ^ 16) {o o' t00 t01 t10 t11 : ℕ} (ho : o + o' ≤ 2 ^ 61)
    (hrest : ∑ i ∈ I, ∑ a, ∑ a', (if (i, a, a') ∈ P.map Prod.fst then 0 else κ * (6 * volume.real (R i)) * max 0 (-(q (lb i)).K a a') * (7 / 2)) ≤
      u * (o' / (2 ^ 8 * n * 4096 ^ 2)))
    (ht : LaneBd (mkFmtS n 64) t00 (2 ^ 62) ∧ LaneBd (mkFmtS n 64) t01 (2 ^ 62) ∧ LaneBd (mkFmtS n 64) t10 (2 ^ 62) ∧ LaneBd (mkFmtS n 64) t11 (2 ^ 62))
    (h : pairOK (mkFmtS n 64) m (P.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) (o + o') t00 t01 t10 t11 = true)
    {p p' g : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    -(κ * Vterm L bd q (C.rr p) (C'.rr p') (2 * Real.pi * ((k + g) / n))) ≤
      u * ((1 - p) * (1 - p') * ang (tabR (mkFmtS n 64) o t00) k g + (1 - p) * p' * ang (tabR (mkFmtS n 64) o t01) k g + p * (1 - p') * ang (tabR (mkFmtS n 64) o t10) k g +
        p * p' * ang (tabR (mkFmtS n 64) o t11) k g) :=
  pair_tableP hm hn hn' HB hbd hκ hu P hP (fun x hx => ⟨(hS x hx).1, (hS x hx).2.1, (hS x hx).2.2.1.toP, (hS x hx).2.2.2.1.toP, (hS x hx).2.2.2.2⟩) hup ho hrest ht h hp hp' (hC.pos hp) (hC'.pos hp') hg k
/-- **The one-partner term on a cell against two numbers.** -/
theorem one_table {n : ℕ} (hn : 64 ≤ n) (hn' : n ≤ 1536) (HB : Bins L bd I R lb) (hbd : ∀ l, 0 < bd l) {q : ℕ → Quad} {κ u : ℝ}
    (hκ : 0 ≤ κ) (hu : 0 < u) {C : Cell} (hC : C.OK) (P : List ((ι × Fin 2) × Coef × ℕ)) (hP : (P.map Prod.fst).Nodup)
    (hS : ∀ x ∈ P, x.1.1 ∈ I ∧ x.2.1.For u (κ * (12 * volume.real (R x.1.1)) * K1 (q (lb x.1.1)) x.1.2) ∧ Stored n C (R x.1.1) x.1.2 x.2.2 ∧ volume (R x.1.1) ≠ 0)
    {o o' s0 s1 : ℕ}
    (hrest : ∑ i ∈ I, ∑ a, (if (i, a) ∈ P.map Prod.fst then 0 else κ * (12 * volume.real (R i)) * max 0 (-K1 (q (lb i)) a)) ≤ u * (o' / (n * 4096)))
    (h : oneOK (mkFmtS n 64) (P.map fun x => (x.2.1, S4.load (mkFmtS n 64) x.2.2)) (o + o') s0 s1 = true) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    -(κ * Sterm L bd q (C.rr p)) ≤ u * ((1 - p) * (s0 - o) + p * (s1 - o)) / (n * 4096) :=
  one_tableP hn hn' HB hbd hκ hu P hP (fun x hx => ⟨(hS x hx).1, (hS x hx).2.1, (hS x hx).2.2.1.toP, (hS x hx).2.2.2⟩) hrest h hp (hC.pos hp)
end
end SigmaFifteen.Num
