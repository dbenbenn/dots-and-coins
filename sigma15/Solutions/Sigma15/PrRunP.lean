import Solutions.Sigma15.PrStr3
import Solutions.Sigma15.PrBin
import Solutions.Sigma15.PrRun
import Solutions.Sigma15.NumBlk
/-!
# The compiled checker for pairs: cells of distances, soundness
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Pr
open MeasureTheory SigmaFourteen Finset Tile Num

theorem fld_lane {N L o k : ℕ} (h : L < 2 ^ (64 * N)) (hk : o + k ≤ 64) (j : ℤ) (hN : 0 < N) :
    lan (mkFmtS N 64) (fldL (mkFmtS N 64) L o k) j = ((L / 2 ^ (64 * pl N j) % 2 ^ 64 / 2 ^ o % 2 ^ k : ℕ) : ℝ) / 4096 := by
  have hJ : (mkFmtS N 64).J = val 64 N fun _ => 1 := by
    have := val_one_mul 64 N
    simp only [mkFmtS, shl', sub', div', mul', Nat.shiftLeft_eq, one_mul]
    rw [← this, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel _ (by norm_num)
  have h3 := val_fld (w := 64) (n := N) hk (f := fun i => L / 2 ^ (64 * i) % 2 ^ 64) fun i _ => Nat.mod_lt _ (by positivity)
  rw [← val_lanes 64 N L h] at h3
  have e : fldL (mkFmtS N 64) L o k = val 64 N fun i => L / 2 ^ (64 * i) % 2 ^ 64 / 2 ^ o % 2 ^ k := by
    rw [← h3]
    unfold fldL
    simp only [shr', land', mul', sub', shl', hJ, Nat.shiftRight_eq_div_pow, one_mul, Nat.shiftLeft_eq]
    congr 1
    rw [mul_comm, val_mul]; exact val_congr fun _ _ => by simp
  have hl : ∀ i < N, L / 2 ^ (64 * i) % 2 ^ 64 / 2 ^ o % 2 ^ k < 2 ^ 64 := fun i _ => (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h5 := val_inj (w := 64) (n := N) (f := fun i => fldL (mkFmtS N 64) L o k / 2 ^ (64 * i) % 2 ^ 64) (g := fun i => L / 2 ^ (64 * i) % 2 ^ 64 / 2 ^ o % 2 ^ k)
    (fun i _ => Nat.mod_lt _ (by positivity)) hl (by rw [← val_lanes 64 N _ (by rw [e]; exact val_lt hl), e]) (pl N j) (pl_lt hN j)
  unfold lan
  show ((fldL (mkFmtS N 64) L o k / 2 ^ (64 * pl N j) % 2 ^ 64 : ℕ) : ℝ) / ((4096 : ℕ) : ℝ) = _
  rw [h5]; norm_num

theorem ofNat_fld {N L o k : ℕ} (h : L < 2 ^ (64 * N)) (hk : o + k ≤ 64) (hN : 0 < N) (j : ℤ) :
    (zi N (tab N fun j => ((((Array.ofFn (n := N) fun j => L >>> (64 * j.val) % 2 ^ 64).getD j 0 / 2 ^ o % 2 ^ k : ℕ) : ℤ))) j : ℝ) = 4096 * lan (mkFmtS N 64) (fldL (mkFmtS N 64) L o k) j := by
  rw [zi_tab hN, fld_lane h hk j hN]
  have : (Array.ofFn (n := N) fun j => L >>> (64 * j.val) % 2 ^ 64).getD (pl N j) 0 = L / 2 ^ (64 * pl N j) % 2 ^ 64 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos (pl_lt hN j), Option.getD_some, Nat.shiftRight_eq_div_pow]
  rw [this, Int.cast_natCast, mul_div_cancel₀ _ (by norm_num : (4096 : ℝ) ≠ 0)]

/-- a stored string describes its digits -/
theorem stored_fine {N : ℕ} (hN : 0 < N) {C : Cell} {R : Set PQ} {a : Fin 2} {L : ℕ} (h : StoredP N C R a L) (hL : L < 2 ^ (64 * N)) :
    FineOK (pos C.r0 C.r1) (nu R) N 4096 (fun p => fam R a (C.rr p)) (Fs.ofNat N L) := by
  intro p hp
  obtain ⟨a', ha, e⟩ := h
  obtain ⟨E, ρ, pE, hE⟩ := ha.dec p hp.1
  refine ⟨fun i => 4096 * E i, fun i => 4096 * ρ i, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · beta_reduce; rw [show (N : ℤ) = ((mkFmtS N 64).n : ℕ) from rfl, pE]
  · have h1 := (hE j).1
    have h2 : a' p j = dig (nu R) N (fam R a (C.rr p)) j := e p hp.1 hp.2 j
    unfold Fs.ofNat lp
    dsimp only
    rw [ofNat_fld hL (by norm_num) hN, ofNat_fld hL (by norm_num) hN]
    rw [← h2, h1]; unfold S4.load; push_cast; ring
  · unfold Fs.ofNat; dsimp only
    rw [ofNat_fld hL (by norm_num) hN, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4096)]
    exact mul_le_mul_of_nonneg_left (hE j).2.1 (by norm_num)
  · unfold Fs.ofNat; dsimp only
    rw [ofNat_fld hL (by norm_num) hN, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4096)]
    exact mul_le_mul_of_nonneg_left (hE j).2.2 (by norm_num)

/-- **The strings of a cell for the bound**, from the stored strings on `K n` tiles -/
theorem cellS_ok {n K U : ℕ} {g : GridD} (hg : g.VolOK) {C : Cell} {kf : List Key} {L : List ℕ} (H : CellSP (K * n) g C kf L) (hV : ∀ k ∈ kf, k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1) {R : List Src} {S : Array Str}
    (h : cellS n K U kf L R = some S) : CellPr n U g C (R.map Src.k) S := by
  unfold cellS at h
  dsimp only at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hn, hK⟩, hU⟩, hc⟩ := hc
  have N0 : 0 < K * n := by positivity
  have HB := grid_bins' hg
  have hJ : pos C.r0 C.r1 ⊆ Set.Icc 0 1 := fun p hp => hp.1
  intro j k hk
  rw [List.getElem?_map, Option.map_eq_some_iff] at hk
  obtain ⟨r, hr, rfl⟩ := hk
  set F := (L.map (Fs.ofNat (K * n))).toArray with hF
  have eS : nthS S j = (mkS n K U F r).1 := by
    rw [← h]; unfold nthS
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_map, hr]; rfl
  have c := hc (r, mkS n K U F r) (List.mem_map.2 ⟨r, List.mem_of_getElem? hr, rfl⟩)
  rw [eS]
  -- one source
  have src : ∀ (m : ℕ) (a : Fin 2), kf[m]? = some (r.k.i, a) → m < L.length → L.getD m 0 < 2 ^ (64 * (K * n)) →
      volume (g.R r.k.i) ≠ 0 ∧ r.k.i ∈ g.I ∧ FineOK (pos C.r0 C.r1) (nu (g.R r.k.i)) (K * n) 4096 (fun p => fam (g.R r.k.i) a (C.rr p)) (F.getD m ⟨#[], #[], #[], #[]⟩) := by
    intro m a h1 h2 h3
    have v := hV _ (List.mem_of_getElem? h1)
    refine ⟨vol_ne hg _ v.1 v.2, v.1, ?_⟩
    have s := (H.get h1).1
    rw [nth_eq] at s
    have e : F.getD m ⟨#[], #[], #[], #[]⟩ = Fs.ofNat (K * n) (L.getD m 0) := by
      rw [hF, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
    rw [e]; exact stored_fine N0 s h3
  simp only [srcOK] at c
  have T0 : (0 : ℤ) < 4096 := by norm_num
  split_ifs at c with c0
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, ⟨⟨b1, b2⟩, b3⟩⟩, c⟩ := c
    obtain ⟨v, hi, H1⟩ := src _ _ a1 a2 a3
    obtain ⟨-, -, H2⟩ := src _ _ b1 b2 b3
    have : IsProbabilityMeasure (nu (g.R r.k.i)) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite v (HB.fin hi)
    refine ⟨fun a ha => by have := a.2; omega, fun _ => ?_⟩
    have := formOK_ok (nu (g.R r.k.i)) hJ hn hK T0 hU (fun p _ => ind_fam (HB.meas _ hi) (HB.lo _ hi) 0 _) (fun p _ => ind_fam (HB.meas _ hi) (HB.lo _ hi) 1 _) H1 H2 c
    exact ⟨this.1, this.2⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at c
    obtain ⟨a, c⟩ := c
    refine ⟨fun a' ha => ?_, fun h => absurd h c0⟩
    have a : kf[r.fd]? = some (r.k.i, a') ∧ r.fd < L.length ∧ L.getD r.fd 0 < 2 ^ (64 * (K * n)) := by
      rcases a with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl : a' = 0 := Fin.ext (ha.symm.trans h1)
        exact ⟨h2.1.1, h2.1.2, h2.2⟩
      · obtain rfl : a' = 1 := Fin.ext (ha.symm.trans h1)
        exact ⟨h2.1.1, h2.1.2, h2.2⟩
    obtain ⟨v, hi, H1⟩ := src _ _ a.1 a.2.1 a.2.2
    have : IsProbabilityMeasure (nu (g.R r.k.i)) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite v (HB.fin hi)
    exact digOK_ok (nu (g.R r.k.i)) hJ hn hK T0 hU (fun p _ => ind_fam (HB.meas _ hi) (HB.lo _ hi) a' _) H1 c

/-! ### Pairs -/
/-- **The bound of the pair term on a pair of cells, at the positive distances**: tables of integers, unit `unitK 1 ku kd / (n U ^ 2)`; any number `n` of angles -/
def PairT (g : GridD) (q : ℕ → Quad) (kd ku n U : ℕ) (C C' : Cell) (T : Tabs) : Prop :=
  ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < C.rr p → ∀ p' ∈ Set.Icc (0 : ℝ) 1, 0 < C'.rr p' → ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ k : ℤ,
    -Vterm g.L g.bd q (C.rr p) (C'.rr p') (2 * Real.pi * ((k + γ) / n)) ≤ unitK 1 ku kd * ((1 - p) * (1 - p') * ang (tbR n U T.1) k γ + (1 - p) * p' * ang (tbR n U T.2.1) k γ +
      p * (1 - p') * ang (tbR n U T.2.2.1) k γ + p * p' * ang (tbR n U T.2.2.2) k γ)

section
variable {g : GridD} (hg : g.VolOK) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → Fin 2 → ℤ} {kd : ℕ} (hq : RuleIs g q Kn kd) {Z : Setup} (hZ : Z.ok (g.L * g.ns) g.A g.ns g.V0 g.V1 Kn = true)
include hg hq hZ
/-- the tables that the program computes are a bound -/
theorem pairT_run {C C' : Cell} {S S' : Array Str} (hS : CellPr (2 ^ Z.P.k) Z.U g C Z.kx S) (hS' : CellPr (2 ^ Z.P.k) Z.U g C' Z.ky S') (hr : rangeOK Z.P (Z.x S) (Z.y S') = true) :
    PairT g q kd Z.ku (2 ^ Z.P.k) Z.U C C' (Z.t (Z.x S) (Z.y S')) := by
  simp only [Setup.ok, Bool.and_eq_true, decide_eq_true_eq] at hZ
  intro p hp r0 p' hp' s0 γ hγ k
  exact pair_pr hg hq hZ.1.1 hZ.1.2 hZ.2 hS hS' hr hp hp' r0 s0 hγ k
omit hg hq hZ in
theorem ang_le {n U o : ℕ} (hn : 0 < n) (hU : 0 < U) {T : Array ℤ} {t : ℕ} (h : leT n U o T t = true) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    ang (tbR n U T) k γ ≤ ang (tabR (mkFmtS n 64) o t) k γ := by
  simp only [leT, allLt_iff, decide_eq_true_eq] at h
  have key : ∀ k, tbR n U T k ≤ tabR (mkFmtS n 64) o t k := fun k => by
    have h := h _ (pl_lt hn k)
    rw [Nat.shiftRight_eq_div_pow] at h
    have h : ((gi T (pl n k) : ℝ) * 4294967296) ≤ (((t / 2 ^ (64 * pl n k) % 2 ^ 64 : ℕ) : ℝ) - o) * (U * U) := by exact_mod_cast h
    have e : tabR (mkFmtS n 64) o t k = (((t / 2 ^ (64 * pl n k) % 2 ^ 64 : ℕ) : ℝ) - o) / (4294967296 * n) := by
      unfold tabR lan
      show (((t / 2 ^ (64 * pl n k) % 2 ^ 64 : ℕ) : ℝ) / ((4096 : ℕ) : ℝ) * ((4096 : ℕ) : ℝ) - o) / (2 ^ 8 * n * ((4096 : ℕ) : ℝ) ^ 2) = _
      rw [div_mul_cancel₀ _ (by norm_num)]; congr 1; norm_num; ring
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hU' : (0 : ℝ) < U := by exact_mod_cast hU
    rw [e, tbR, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left h hn'.le
    linarith
  unfold ang
  exact add_le_add (mul_le_mul_of_nonneg_left (key _) (sub_nonneg.2 hγ.2)) (mul_le_mul_of_nonneg_left (key _) hγ.1)
theorem pair_le {κ : ℝ} (hκ : 0 < κ) {o : ℕ} {C C' : Cell} {S S' : Array Str} (hS : CellPr (2 ^ Z.P.k) Z.U g C Z.kx S) (hS' : CellPr (2 ^ Z.P.k) Z.U g C' Z.ky S') (hr : rangeOK Z.P (Z.x S) (Z.y S') = true)
    {t00 t01 t10 t11 : ℕ} (h : le4 (2 ^ Z.P.k) Z.U o (Z.t (Z.x S) (Z.y S')) t00 t01 t10 t11 = true) : PairBP g q κ kd Z.ku (2 ^ Z.P.k) o C C' t00 t01 t10 t11 := by
  have hZ' := hZ
  simp only [Setup.ok, Bool.and_eq_true, decide_eq_true_eq] at hZ'
  simp only [le4, Bool.and_eq_true] at h
  obtain ⟨⟨⟨l00, l01⟩, l10⟩, l11⟩ := h
  have M := pairT_run hg hq hZ hS hS' hr
  intro p hp r0 p' hp' s0 γ hγ k
  have M := mul_le_mul_of_nonneg_left (M p hp r0 p' hp' s0 γ hγ k) hκ.le
  have hn : 0 < 2 ^ Z.P.k := by positivity
  have eu : unitK κ Z.ku kd = κ * unitK 1 Z.ku kd := by unfold unitK; ring
  have hu : 0 ≤ κ * unitK 1 Z.ku kd := by unfold unitK; positivity
  rw [eu, ← mul_neg]
  refine M.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hu
  have p1 := sub_nonneg.2 hp.2; have q1 := sub_nonneg.2 hp'.2
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ang_le hn hZ'.1.2 l00 hγ k) (mul_nonneg p1 q1)) (mul_le_mul_of_nonneg_left (ang_le hn hZ'.1.2 l01 hγ k) (mul_nonneg p1 hp'.1)))
    (mul_le_mul_of_nonneg_left (ang_le hn hZ'.1.2 l10 hγ k) (mul_nonneg hp.1 q1))) (mul_le_mul_of_nonneg_left (ang_le hn hZ'.1.2 l11 hγ k) (mul_nonneg hp.1 hp'.1))
/-- **From the program to the statement of the present checker** (`PairBP`) -/
theorem pair_run {κ : ℝ} (hκ : 0 < κ) {K : ℕ} {kf kf' : List Key} (hV : ∀ k ∈ kf, k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1) (hV' : ∀ k ∈ kf', k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1) {R R' : List Src} {o : ℕ} {C C' : Cell} {L L' : List ℕ}
    (H : CellSP (K * 2 ^ Z.P.k) g C kf L) (H' : CellSP (K * 2 ^ Z.P.k) g C' kf' L') {t00 t01 t10 t11 : ℕ} (h : runPair Z K kf kf' R R' o L L' t00 t01 t10 t11 = true) :
    PairBP g q κ kd Z.ku (2 ^ Z.P.k) o C C' t00 t01 t10 t11 := by
  simp only [runPair, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨e1, e2⟩, h⟩ := h
  split at h
  · rename_i S S' h1 h2
    simp only [Bool.and_eq_true] at h
    exact pair_le hg hq hZ hκ (e1 ▸ cellS_ok hg H hV h1) (e2 ▸ cellS_ok hg H' hV' h2) h.1 h.2
  · exact absurd h (by simp)
end

/-! ### Rectangles of distances -/
theorem sideS_ok {g : GridD} (hg : g.VolOK) {Z : Setup} {K : ℕ} {kf : List Key} (hV : ∀ k ∈ kf, k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1) {R : List Src} {α : Type} (f : Array Str → α) : ∀ (X : List BC) (T : List (Side × α)),
    (∀ c ∈ X, CellSP (K * 2 ^ Z.P.k) g c.C kf c.S) → sideS Z K kf R f (X.map fun c => ⟨c.a, c.b, c.S⟩) = some T → ∀ c ∈ X, ∃ S, CellPr (2 ^ Z.P.k) Z.U g c.C (R.map Src.k) S ∧ ((⟨c.a, c.b, c.S⟩ : Side), f S) ∈ T
  | [], _, _, _, c, hc => by simp at hc
  | d :: X, T, H, h, c, hc => by
    rw [List.map_cons, sideS] at h
    split at h
    · rename_i S T' h1 h2
      obtain rfl := Option.some.inj h
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨S, cellS_ok hg (H _ List.mem_cons_self) hV h1, List.mem_cons_self⟩
      · obtain ⟨S, h3, h4⟩ := sideS_ok hg hV f X T' (fun c hc => H c (List.mem_cons_of_mem _ hc)) h2 c hc
        exact ⟨S, h3, List.mem_cons_of_mem _ h4⟩
    · exact absurd h (by simp)

/-- **From the program to the statement of the present checker for a rectangle** (`BlockB`) -/
theorem block_run {g : GridD} (hg : g.VolOK) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → Fin 2 → ℤ} {kd : ℕ} (hq : RuleIs g q Kn kd) {Z : Setup} (hZ : Z.ok (g.L * g.ns) g.A g.ns g.V0 g.V1 Kn = true)
    (hn : fmtRC (2 ^ Z.P.k) = true) {κ : ℝ} (hκ : 0 < κ) {K : ℕ} {kf kf' : List Key} (hV : ∀ k ∈ kf, k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1) (hV' : ∀ k ∈ kf', k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1) {R R' : List Src} {o r u s v : ℕ} {X Y : List BC}
    (HX : ∀ c ∈ X, CellSP (K * 2 ^ Z.P.k) g c.C kf c.S) (HY : ∀ c ∈ Y, CellSP (K * 2 ^ Z.P.k) g c.C kf' c.S)
    (sX : sideB r u X = true) (sY : sideB s v Y = true) (bX : ∀ c ∈ X, c.b ≤ 256) (bY : ∀ c ∈ Y, c.b ≤ 256) {V00 V01 V10 V11 : ℕ}
    (h00 : tabBV (mkFmtS (2 ^ Z.P.k) 64) V00 = true) (h01 : tabBV (mkFmtS (2 ^ Z.P.k) 64) V01 = true) (h10 : tabBV (mkFmtS (2 ^ Z.P.k) 64) V10 = true) (h11 : tabBV (mkFmtS (2 ^ Z.P.k) 64) V11 = true)
    (h : runBlock Z K kf kf' R R' o (X.map fun c => ⟨c.a, c.b, c.S⟩) (Y.map fun c => ⟨c.a, c.b, c.S⟩) V00 V01 V10 V11 = true) :
    BlockB g q κ kd Z.ku (2 ^ Z.P.k) o r u s v V00 V01 V10 V11 := by
  simp only [runBlock, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨e1, e2⟩, h⟩ := h
  split at h
  swap
  · exact absurd h (by simp)
  rename_i TX TY h1 h2
  simp only [List.all_eq_true, Bool.and_eq_true] at h
  intro x hx y hy hr hs γ hγ k
  obtain ⟨c, hc, p, hp, f1, f2⟩ := sideB_ok sX hx
  obtain ⟨d, hd, p', hp', f1', f2'⟩ := sideB_ok sY hy
  have hab : ∀ {R u : ℕ} {L : List BC}, sideB R u L = true → ∀ c ∈ L, c.a < c.b := fun h c hc => by
    simp only [sideB, Bool.and_eq_true, List.all_eq_true] at h
    have := h.2 c hc
    simp only [BC.at, Bool.and_eq_true, Nat.blt_eq] at this
    exact this.2
  have cb := bX c hc; have db := bY d hd
  have ca := (hab sX c hc).le.trans cb; have da := (hab sY d hd).le.trans db
  obtain ⟨S, cS, mS⟩ := sideS_ok hg hV Z.x X TX HX h1 c hc
  obtain ⟨S', cS', mS'⟩ := sideS_ok hg hV' Z.y Y TY HY h2 d hd
  have P := h _ mS _ mS'
  have := pair_le hg hq hZ hκ (e1 ▸ cS) (e2 ▸ cS') P.1 P.2 p hp (by rw [f1]; positivity) p' hp' (by rw [f1']; positivity) γ hγ k
  rw [f1, f1'] at this
  refine this.trans (le_of_eq ?_)
  have el : ∀ a x y, ip a x y = lin2 a x y := fun a x y => rfl
  simp only [el]
  congr 1
  have h64 := (fmtRC_ok hn).2
  simp only [ang, tabW_ip h64.1 h64.2 h00 h01 h10 h11 ca da, tabW_ip h64.1 h64.2 h00 h01 h10 h11 ca db, tabW_ip h64.1 h64.2 h00 h01 h10 h11 cb da, tabW_ip h64.1 h64.2 h00 h01 h10 h11 cb db]
  rw [f2, f2']
  ring
end SigmaFifteen.Pr
