import Solutions.Sigma15.PrPair
/-!
# The compiled checker for pairs: from the bins to the pair term
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Pr
open MeasureTheory SigmaFourteen Finset Tile Num

/-- a string of a cell is what its key says -/
def StrOK (n U : ℕ) (g : GridD) (C : Cell) (k : PKey) (s : Str) : Prop :=
  (∀ a : Fin 2, k.kind = a.val → (s.re n U).Holds (pos C.r0 C.r1) (nu (g.R k.i)) n (fun p => fam (g.R k.i) a (C.rr p))) ∧
    (k.kind = 2 → EHolds (pos C.r0 C.r1) (nu (g.R k.i)) n (fun a p => fam (g.R k.i) a (C.rr p)) (k.tn / 1024) (s.re n U).w (s.re n U).wt)
/-- **A cell of distances** -/
def CellPr (n U : ℕ) (g : GridD) (C : Cell) (ks : List PKey) (S : Array Str) : Prop := ∀ j k, ks[j]? = some k → StrOK n U g C k (nthS S j)

theorem covW_ok (c : ℤ) (A : ℕ) {a b : ℕ} (hb : 0 < b) : |(c : ℝ) - A * (a / b)| ≤ covW c A a b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : iabs (c * b - A * a) ≤ covW c A a b * b := by
    unfold covW
    have h2 := Int.emod_add_mul_ediv (iabs (c * b - A * a) + (b - 1)) b
    have h3 := Int.emod_lt_of_pos (iabs (c * b - A * a) + (b - 1)) (show (0 : ℤ) < b by omega)
    linarith [mul_comm (b : ℤ) ((iabs (c * b - A * a) + (b - 1)) / b)]
  have h2 : |((c * b - A * a : ℤ) : ℝ)| ≤ covW c A a b * b := by
    have : (iabs (c * b - A * a)) = |c * b - A * a| := Int.natCast_natAbs _
    rw [this] at h1; exact_mod_cast h1
  rw [← mul_le_mul_iff_of_pos_right hb']
  refine le_trans (le_of_eq ?_) h2
  rw [← abs_of_pos hb', ← abs_mul, abs_of_pos hb']; push_cast; congr 1; field_simp

theorem sumLt_fin (n : ℕ) (f : ℕ → ℤ) : sumLt n f = ∑ i ∈ range n, f i := sumLt_eq n f
theorem nodupB_ok : ∀ {L : List (ℕ × ℕ)}, nodupB L = true → L.Nodup
  | [], _ => List.nodup_nil
  | a :: L, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.2 ⟨h.1, nodupB_ok h.2⟩

theorem look_mem {B : List Bin} (hB : (B.map Bin.i).Nodup) {b : Bin} (hb : b ∈ B) : look B b.i = b := by
  unfold look
  cases h : B.find? fun x => x.i == b.i with
  | none => exact absurd (List.find?_eq_none.1 h b hb) (by simp)
  | some x =>
    have h1 := List.mem_of_find?_eq_some h
    have h2 : x.i = b.i := by simpa using List.find?_some h
    exact List.inj_on_of_nodup_map hB h1 hb h2
theorem look_not {B : List Bin} {i : ℕ × ℕ} (h : i ∉ B.map Bin.i) : look B i = Bin.zero i := by
  unfold look
  rw [List.find?_eq_none.2 fun x hx => by
    have : x.i ≠ i := fun e => h (List.mem_map.2 ⟨x, hx, e⟩)
    simpa using this]
  rfl
theorem look_i (B : List Bin) (i : ℕ × ℕ) : (look B i).i = i := by
  unfold look
  cases h : B.find? fun x => x.i == i with
  | none => rfl
  | some x => simpa using List.find?_some h

/-- coefficients, covariances and strings by index -/
def Bin.c (b : Bin) (a a' : Fin 2) : ℤ := ![![b.cDD, b.cDN], ![b.cND, b.cNN]] a a'
def Bin.v (b : Bin) (a a' : Fin 2) : ℤ := ![![b.vDD, b.vDN], ![b.vND, b.vNN]] a a'
def Bin.x (b : Bin) (a : Fin 2) : ℕ := ![b.sD, b.sN] a
def Bin.y (b : Bin) (a : Fin 2) : ℕ := ![b.sD', b.sN'] a

/-- one bin of the checker in real numbers -/
def binR2 (n U : ℕ) (S S' : Array Str) (b : Bin) (p p' : ℝ) (k : ℤ) (g : ℝ) : ℝ :=
  bin2 n (fun a => (nthS S (b.x a)).re n U) (fun a => (nthS S' (b.y a)).re n U) ((nthS S b.sE).re n U).w ((nthS S' b.sE').re n U).wt (fun a a' => b.c a a') (fun a a' => b.v a a') b.A p p' k g
/-- a job in real numbers -/
def jobF (n U : ℕ) (S S' : Array Str) (p p' : ℝ) (k : ℤ) (g : ℝ) (j : Job) : ℝ :=
  jobR n ((nthS S j.x).re n U) ((nthS S' j.y1).re n U) ((nthS S' j.y2).re n U) j.c1 j.v1 j.c2 j.v2 p p' k g

theorem prod2_zero (n : ℕ) (X Y : St2) (p p' : ℝ) (k : ℤ) (g : ℝ) : prod2 n X Y 0 p p' k g = 0 := by simp [prod2]
theorem jobs_bin (n U : ℕ) (S S' : Array Str) (b : Bin) (p p' : ℝ) (k : ℤ) (g : ℝ) : (b.jobs.map (jobF n U S S' p p' k g)).sum = binR2 n U S S' b p p' k g := by
  simp only [Bin.jobs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, jobF, jobR, binR2, bin2, Fin.sum_univ_two, Bin.c, Bin.v, Bin.x, Bin.y, Bin.vDD, Bin.vDN, Bin.vND, Bin.vNN,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, prod2_zero, Int.cast_natCast]
  ring
theorem nz_ok (n U : ℕ) (S S' : Array Str) (p p' : ℝ) (k : ℤ) (g : ℝ) {j : Job} (h : ¬ j.nz = true) : jobF n U S S' p p' k g j = 0 := by
  simp only [Job.nz, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  simp [jobF, jobR, h1, h2, h3, h4, prod2_zero]
theorem jobs_sum (n U : ℕ) (S S' : Array Str) (p p' : ℝ) (k : ℤ) (g : ℝ) (B : List Bin) :
    ((jobs B).map (jobF n U S S' p p' k g)).sum = (B.map fun b => binR2 n U S S' b p p' k g).sum := by
  have h1 : ∀ L : List Job, ((L.filter Job.nz).map (jobF n U S S' p p' k g)).sum = (L.map (jobF n U S S' p p' k g)).sum := fun L => by
    induction L with
    | nil => rfl
    | cons j L ih =>
      by_cases h : j.nz = true
      · rw [List.filter_cons_of_pos h, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
      · rw [List.filter_cons_of_neg h, ih, List.map_cons, List.sum_cons, nz_ok _ _ _ _ _ _ _ _ h, zero_add]
  unfold jobs
  rw [h1]
  induction B with
  | nil => rfl
  | cons b B ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, jobs_bin, List.map_cons, List.sum_cons]

theorem bin2_smul (n : ℕ) (X Y : Fin 2 → St2) (sX sY : ℤ → ℝ) (c v : Fin 2 → Fin 2 → ℝ) (A p p' : ℝ) (k : ℤ) (g : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    bin2 n X Y sX sY (fun a a' => u * c a a') (fun a a' => u * v a a') (u * A) p p' k g = u * bin2 n X Y sX sY c v A p p' k g := by
  simp only [bin2, prod2, abs_mul, abs_of_nonneg hu, Fin.sum_univ_two]; ring

theorem rK_ok {c k : ℤ} {ku v0 v1 : ℕ} {x : ℝ} (h0 : v0 ≤ x) (h1 : x ≤ v1) : max ((c : ℝ) * ku - k * x) 0 ≤ rK c k ku v0 v1 := by
  unfold rK
  push_cast
  refine max_le ?_ (le_max_left _ _)
  rcases le_total (0 : ℝ) k with h | h
  · exact le_trans (by nlinarith) ((le_max_left _ _).trans (le_max_right _ _))
  · exact le_trans (by nlinarith) ((le_max_right _ _).trans (le_max_right _ _))

/-- **The pair term on a pair of cells against the tables of the compiled checker**, at the positive distances -/
theorem pair_pr {g : GridD} (hg : g.VolOK) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → Fin 2 → ℤ} {kd : ℕ} (hq : RuleIs g q Kn kd) {P : Plan} (hP : P.ok = true) {U ku : ℕ} (hU : 0 < U)
    {kx ky : List PKey} {B : List Bin} {o' : ℤ} (hB : binsOK (g.L * g.ns) g.A g.ns ku (2 ^ P.k) U g.V0 g.V1 Kn kx ky B o' = true)
    {C C' : Cell} {S S' : Array Str} (hS : CellPr (2 ^ P.k) U g C kx S) (hS' : CellPr (2 ^ P.k) U g C' ky S')
    (hr : rangeOK P (xcell P (jobs B) S) (ycell P (jobs B) S') = true)
    {p p' γ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (r0 : 0 < C.rr p) (s0 : 0 < C'.rr p') (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    let n : ℕ := 2 ^ P.k; let T := tabs P o' (jobs B) S S';
    -Vterm g.L g.bd q (C.rr p) (C'.rr p') (2 * Real.pi * ((k + γ) / n)) ≤ unitK 1 ku kd * ((1 - p) * (1 - p') * ang (tbR n U T.1) k γ + (1 - p) * p' * ang (tbR n U T.2.1) k γ +
      p * (1 - p') * ang (tbR n U T.2.2.1) k γ + p * p' * ang (tbR n U T.2.2.2) k γ) := by
  intro n T
  obtain ⟨hkd, hq⟩ := hq
  have HB := grid_bins' hg
  simp only [binsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hB
  obtain ⟨⟨⟨hku, hnd⟩, hb⟩, hrest⟩ := hB
  have hnd := nodupB_ok hnd
  have h3 : 0 < √3 := by positivity
  have hn : 0 < n := by positivity
  have hkd' : (0 : ℝ) < kd := by exact_mod_cast hkd
  have hku' : (0 : ℝ) < ku := by exact_mod_cast hku
  set u := unitK 1 ku kd with hu
  have hu0 : 0 < u := by rw [hu]; unfold unitK; positivity
  have hbi : ∀ b ∈ B, b.i ∈ g.I ∧ 1 ≤ g.V0 b.i := fun b h => by
    have := hb b h
    simp only [Bin.ok, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨GridD.mem_I.2 this.1.1.1.1.1.1, this.1.1.1.1.1.2⟩
  have hbz : ∀ i, i ∉ B.map Bin.i → ∀ a a', (look B i).c a a' = 0 ∧ (look B i).v a a' = 0 ∧ (look B i).A = 0 := fun i h a a' => by
    rw [look_not h]; fin_cases a <;> fin_cases a' <;> simp [Bin.c, Bin.v, Bin.zero, Bin.vDD, Bin.vDN, Bin.vND, Bin.vNN, covW, iabs]
  have M := pair_cell2 (I := g.I) (R := g.R) HB GridD.bd_pos q hn (r₀ := C.r0) (r₁ := C.r1) (s₀ := C'.r0) (s₁ := C'.r1)
    (X := fun i a => (nthS S ((look B i).x a)).re n U) (Y := fun i a => (nthS S' ((look B i).y a)).re n U)
    (sX := fun i => ((nthS S (look B i).sE).re n U).w) (sX' := fun i => ((nthS S (look B i).sE).re n U).wt)
    (sY' := fun i => ((nthS S' (look B i).sE').re n U).w) (sY := fun i => ((nthS S' (look B i).sE').re n U).wt)
    (c := fun i a a' => u * (look B i).c a a') (v := fun i a a' => u * (look B i).v a a') (A := fun i => u * (look B i).A) (t := fun i => (look B i).tn / 1024)
    (by
      intro i _ _ a a' h
      by_cases hi : i ∈ B.map Bin.i
      swap
      · simp [hbz i hi a a'] at h
      obtain ⟨b, hbB, rfl⟩ := List.mem_map.1 hi
      rw [look_mem hnd hbB] at h ⊢
      have h : ¬ (b.c a a' = 0 ∧ b.v a a' = 0) := by
        rintro ⟨h1, h2⟩; simp [h1, h2] at h
      have o := hb b hbB
      simp only [Bin.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at o
      obtain ⟨⟨⟨⟨⟨-, o00⟩, o01⟩, o10⟩, o11⟩, -⟩ := o
      have key : kx[b.x a]? = some ⟨b.i, a.val, 0⟩ ∧ ky[b.y a']? = some ⟨b.i, a'.val, 0⟩ := by
        fin_cases a <;> fin_cases a'
        exacts [o00.resolve_left h, o01.resolve_left h, o10.resolve_left h, o11.resolve_left h]
      exact ⟨(hS _ _ key.1).1 a rfl, (hS' _ _ key.2).1 a' rfl⟩)
    (fun i _ => by positivity)
    (by
      intro i _ a a'
      have e : u * ((look B i).c a a' : ℝ) - u * (look B i).A * ((look B i).tn / 1024 : ℝ) ^ (a.val + a'.val) = u * ((look B i).c a a' - (look B i).A * ((look B i).tn / 1024 : ℝ) ^ (a.val + a'.val)) := by ring
      rw [e, abs_mul, abs_of_pos hu0]
      refine mul_le_mul_of_nonneg_left ?_ hu0.le
      generalize look B i = b
      fin_cases a <;> fin_cases a'
      · have := covW_ok b.cDD b.A (a := 1) (b := 1) one_pos; simpa [Bin.c, Bin.v, Bin.vDD] using this
      · have := covW_ok b.cDN b.A (a := b.tn) (b := 1024) (by norm_num); simpa [Bin.c, Bin.v, Bin.vDN] using this
      · have := covW_ok b.cND b.A (a := b.tn) (b := 1024) (by norm_num); simpa [Bin.c, Bin.v, Bin.vND] using this
      · have := covW_ok b.cNN b.A (a := b.tn * b.tn) (b := 1048576) (by norm_num)
        have e : ((b.tn * b.tn : ℕ) : ℝ) / ((1048576 : ℕ) : ℝ) = ((b.tn : ℝ) / 1024) ^ 2 := by push_cast; ring
        rw [e] at this
        simpa [Bin.c, Bin.v, Bin.vNN] using this)
    (by
      intro i _ _ h
      by_cases hi : i ∈ B.map Bin.i
      swap
      · simp [(hbz i hi 0 0).2.2] at h
      obtain ⟨b, hbB, rfl⟩ := List.mem_map.1 hi
      rw [look_mem hnd hbB] at h ⊢
      have h : b.A ≠ 0 := by rintro h1; simp [h1] at h
      have o := hb b hbB
      simp only [Bin.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at o
      have o := o.2.resolve_left h
      exact ⟨(hS _ _ o.1).2 rfl, (hS' _ _ o.2).2 rfl⟩)
    (p := p) (p' := p') (g := γ) ⟨hp, r0⟩ ⟨hp', s0⟩ hγ k
  refine M _ ?_
  have T1 := tabs_ok hP o' (jobs B) S S' hr hU hp hp' hγ k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left T1 hu0.le)
  clear M T1
  -- sums over the bins
  have s1 : ((jobs B).map fun j => jobF n U S S' p p' k γ j + jobF n U S S' p p' (-k - 1) (1 - γ) j).sum = ∑ i ∈ g.I, (binR2 n U S S' (look B i) p p' k γ + binR2 n U S S' (look B i) p p' (-k - 1) (1 - γ)) := by
    rw [List.sum_map_add, jobs_sum, jobs_sum, ← List.sum_map_add]
    have h1 : (B.map fun b => binR2 n U S S' b p p' k γ + binR2 n U S S' b p p' (-k - 1) (1 - γ)) = (B.map Bin.i).map fun i => binR2 n U S S' (look B i) p p' k γ + binR2 n U S S' (look B i) p p' (-k - 1) (1 - γ) := by
      rw [List.map_map]; exact List.map_congr_left fun b h => by simp only [Function.comp, look_mem hnd h]
    rw [h1, ← List.sum_toFinset _ hnd]
    refine sum_subset (fun i hi => ?_) fun i _ hi => ?_
    · obtain ⟨b, h, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi); exact (hbi b h).1
    · have hi : i ∉ B.map Bin.i := fun h => hi (List.mem_toFinset.2 h)
      rw [look_not hi]
      have z : ∀ k γ, binR2 n U S S' (Bin.zero i) p p' k γ = 0 := fun k γ => by
        simp [binR2, bin2, Fin.sum_univ_two, Bin.c, Bin.v, Bin.zero, Bin.vDD, Bin.vDN, Bin.vND, Bin.vNN, covW, iabs, prod2_zero]
      rw [z, z, add_zero]
  have s1' : ((jobs B).map fun j => jobR n ((nthS S j.x).re n U) ((nthS S' j.y1).re n U) ((nthS S' j.y2).re n U) j.c1 j.v1 j.c2 j.v2 p p' k γ +
      jobR n ((nthS S j.x).re n U) ((nthS S' j.y1).re n U) ((nthS S' j.y2).re n U) j.c1 j.v1 j.c2 j.v2 p p' (-k - 1) (1 - γ)).sum = _ := s1
  rw [s1', mul_add, mul_sum]
  -- bins without area
  have hz : ∀ i ∈ g.I, ¬ volume (g.R i) ≠ 0 → binR2 n U S S' (look B i) p p' k γ + binR2 n U S S' (look B i) p p' (-k - 1) (1 - γ) = 0 := by
    intro i hi h0
    by_cases h : i ∈ B.map Bin.i
    · obtain ⟨b, hbB, rfl⟩ := List.mem_map.1 h
      exact absurd (vol_ne hg _ hi (hbi b hbB).2) h0
    · rw [look_not h]
      simp [binR2, bin2, Fin.sum_univ_two, Bin.c, Bin.v, Bin.zero, Bin.vDD, Bin.vDN, Bin.vND, Bin.vNN, covW, iabs, prod2_zero]
  have s2 : ∑ i ∈ g.I, u * (binR2 n U S S' (look B i) p p' k γ + binR2 n U S S' (look B i) p p' (-k - 1) (1 - γ)) =
      ∑ i ∈ g.I with volume (g.R i) ≠ 0, u * (binR2 n U S S' (look B i) p p' k γ + binR2 n U S S' (look B i) p p' (-k - 1) (1 - γ)) := by
    rw [sum_filter]; exact sum_congr rfl fun i hi => by
      split_ifs with h
      · rfl
      · rw [hz i hi h, mul_zero]
  rw [s2, sum_add_distrib]
  refine add_le_add (sum_le_sum fun i _ => ?_) ?_
  · rw [bin2_smul _ _ _ _ _ _ _ _ _ _ _ _ hu0.le, bin2_smul _ _ _ _ _ _ _ _ _ _ _ _ hu0.le, ← mul_add]; rfl
  · -- the coefficients
    have hD : (0 : ℝ) < n * U ^ 2 := by positivity
    have r1 : ∀ i ∈ g.I, ∑ a : Fin 2, ∑ a' : Fin 2, 2 * max (u * ((look B i).c a a' : ℝ) - 6 * volume.real (g.R i) * (q (i.1 / g.ns)).K a a') 0 ≤
        2 * (u / ku) * ((rK (look B i).cDD (Kn (i.1 / g.ns) 0 0) ku (g.V0 i) (g.V1 i) + rK (look B i).cDN (Kn (i.1 / g.ns) 0 1) ku (g.V0 i) (g.V1 i) +
          (rK (look B i).cND (Kn (i.1 / g.ns) 1 0) ku (g.V0 i) (g.V1 i) + rK (look B i).cNN (Kn (i.1 / g.ns) 1 1) ku (g.V0 i) (g.V1 i)) : ℤ) : ℝ) := by
      intro i hi
      have e : ∀ (c : ℤ) (a a' : Fin 2), 2 * max (u * (c : ℝ) - 6 * volume.real (g.R i) * (q (i.1 / g.ns)).K a a') 0 ≤ 2 * (u / ku) * (rK c (Kn (i.1 / g.ns) a a') ku (g.V0 i) (g.V1 i) : ℝ) := by
        intro c a a'
        have := rK_ok (c := c) (k := Kn (i.1 / g.ns) a a') (ku := ku) (hg.lo i hi) (hg.up i hi)
        have h := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * (u / ku) by positivity)
        refine le_trans (le_of_eq ?_) h
        rw [mul_assoc 2, mul_max_of_nonneg _ _ (show 0 ≤ u / ku by positivity), mul_zero, hq _ (HB.band _ hi)]
        congr 2
        rw [hu]; unfold unitK; field_simp
      simp only [Fin.sum_univ_two]
      push_cast
      have e00 := e (look B i).cDD 0 0; have e01 := e (look B i).cDN 0 1; have e10 := e (look B i).cND 1 0; have e11 := e (look B i).cNN 1 1
      simp only [Bin.c, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    have r0 : ∀ i ∈ g.I, 0 ≤ ∑ a : Fin 2, ∑ a' : Fin 2, 2 * max (u * ((look B i).c a a' : ℝ) - 6 * volume.real (g.R i) * (q (i.1 / g.ns)).K a a') 0 := fun i _ => by positivity
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => r0 i hi).trans ((sum_le_sum r1).trans ?_)
    rw [← mul_sum, ← Int.cast_sum]
    have e : (∑ i ∈ g.I, (rK (look B i).cDD (Kn (i.1 / g.ns) 0 0) ku (g.V0 i) (g.V1 i) + rK (look B i).cDN (Kn (i.1 / g.ns) 0 1) ku (g.V0 i) (g.V1 i) +
          (rK (look B i).cND (Kn (i.1 / g.ns) 1 0) ku (g.V0 i) (g.V1 i) + rK (look B i).cNN (Kn (i.1 / g.ns) 1 1) ku (g.V0 i) (g.V1 i)))) = rest (g.L * g.ns) g.A g.ns ku g.V0 g.V1 Kn B := by
      unfold rest GridD.I
      rw [sum_product, sumLt_fin]
      exact sum_congr rfl fun l _ => by rw [sumLt_fin]
    rw [e]
    have hrest : (2 : ℝ) * rest (g.L * g.ns) g.A g.ns ku g.V0 g.V1 Kn B * (n * U ^ 2) ≤ ku * o' := by
      rw [_root_.sq]; exact_mod_cast hrest
    have := mul_le_mul_of_nonneg_left hrest (show 0 ≤ u / (ku * (n * U ^ 2)) by positivity)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · field_simp
    · show _ = u * ((o' : ℝ) / (n * U ^ 2))
      field_simp
end SigmaFifteen.Pr
