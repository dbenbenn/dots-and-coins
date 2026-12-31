import Solutions.Sigma15.SxF1
/-!
# Pairs and rectangles with computed strings and the cap, soundness
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open MeasureTheory SigmaFourteen Finset Tile Num
open SigmaFifteen.Pr (gi Fs FineOK pl pl_lt pl_cast zi_tab tab_lt allLt_iff Src PKey Setup Tabs tbR CellPr nthS mkS digOK_ok formOK_ok digOK formOK XCell YCell)

/-- strings of the bound from fine strings -/
theorem cellF_ok {n K U : ℕ} {g : GridD} (hg : g.VolOK) {C : Cell} {kf : List Key} {F : Array Fs} (H : FineC g C (K * n) kf F) (hV : ∀ k ∈ kf, k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1) {R : List Src} {S : Array Pr.Str}
    (h : cellF n K U kf F R = some S) : CellPr n U g C (R.map Src.k) S ∧ 0 < n ∧ 0 < K := by
  unfold cellF at h
  dsimp only at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hn, hK⟩, hU⟩, hc⟩ := hc
  refine ⟨?_, hn, hK⟩
  have HB := grid_bins' hg
  have hJ : pos C.r0 C.r1 ⊆ Set.Icc 0 1 := fun p hp => hp.1
  intro j k hk
  rw [List.getElem?_map, Option.map_eq_some_iff] at hk
  obtain ⟨r, hr, rfl⟩ := hk
  have eS : nthS S j = (mkS n K U F r).1 := by
    rw [← h]; unfold nthS
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_map, hr]; rfl
  have c := hc (r, mkS n K U F r) (List.mem_map.2 ⟨r, List.mem_of_getElem? hr, rfl⟩)
  rw [eS]
  have src : ∀ (m : ℕ) (a : Fin 2), kf[m]? = some (r.k.i, a) →
      volume (g.R r.k.i) ≠ 0 ∧ r.k.i ∈ g.I ∧ FineOK (pos C.r0 C.r1) (nu (g.R r.k.i)) (K * n) 4096 (fun p => fam (g.R r.k.i) a (C.rr p)) (F.getD m ⟨#[], #[], #[], #[]⟩) := by
    intro m a h1
    have v := hV _ (List.mem_of_getElem? h1)
    refine ⟨vol_ne hg _ v.1 v.2, v.1, ?_⟩
    obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.1 h1
    have h4 : m < F.toList.length := by rw [← H.length_eq]; exact h2
    have h5 := (List.forall₂_iff_get.1 H).2 m h2 h4
    simp only [List.get_eq_getElem, h3] at h5
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_eq_getElem h4]
    exact h5
  simp only [srcF] at c
  have T0 : (0 : ℤ) < 4096 := by norm_num
  split_ifs at c with c0
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨⟨a1, b1⟩, c⟩ := c
    obtain ⟨v, hi, H1⟩ := src _ _ a1
    obtain ⟨-, -, H2⟩ := src _ _ b1
    have : IsProbabilityMeasure (nu (g.R r.k.i)) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite v (HB.fin hi)
    refine ⟨fun a ha => by have := a.2; omega, fun _ => ?_⟩
    have := formOK_ok (nu (g.R r.k.i)) hJ hn hK T0 hU (fun p _ => ind_fam (HB.meas _ hi) (HB.lo _ hi) 0 _) (fun p _ => ind_fam (HB.meas _ hi) (HB.lo _ hi) 1 _) H1 H2 c
    exact ⟨this.1, this.2⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at c
    obtain ⟨a, c⟩ := c
    refine ⟨fun a' ha => ?_, fun h => absurd h c0⟩
    have a : kf[r.fd]? = some (r.k.i, a') := by
      rcases a with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl : a' = 0 := Fin.ext (ha.symm.trans h1)
        exact h2
      · obtain rfl : a' = 1 := Fin.ext (ha.symm.trans h1)
        exact h2
    obtain ⟨v, hi, H1⟩ := src _ _ a
    have : IsProbabilityMeasure (nu (g.R r.k.i)) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite v (HB.fin hi)
    exact digOK_ok (nu (g.R r.k.i)) hJ hn hK T0 hU (fun p _ => ind_fam (HB.meas _ hi) (HB.lo _ hi) a' _) H1 c

/-! ### The tables -/
theorem geT_ok {n U o t : ℕ} (hn : 0 < n) (hU : 0 < U) {x : ℤ} {k : ℤ} (h : geT U o t (pl n k) x = true) : (x : ℝ) / (n * U ^ 2) ≤ tabR (mkFmtS n 64) o t k := by
  simp only [geT, decide_eq_true_eq] at h
  rw [Nat.shiftRight_eq_div_pow] at h
  have h : ((x : ℝ) * 4294967296) ≤ (((t / 2 ^ (64 * pl n k) % 2 ^ 64 : ℕ) : ℝ) - o) * (U * U) := by exact_mod_cast h
  have e : tabR (mkFmtS n 64) o t k = (((t / 2 ^ (64 * pl n k) % 2 ^ 64 : ℕ) : ℝ) - o) / (4294967296 * n) := by
    unfold tabR lan
    show (((t / 2 ^ (64 * pl n k) % 2 ^ 64 : ℕ) : ℝ) / ((4096 : ℕ) : ℝ) * ((4096 : ℕ) : ℝ) - o) / (2 ^ 8 * n * ((4096 : ℕ) : ℝ) ^ 2) = _
    rw [div_mul_cancel₀ _ (by norm_num)]; congr 1; norm_num; ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left h hn'.le
  linarith
theorem pl_succ {n : ℕ} (hn : 0 < n) (k : ℤ) : (pl n k + 1) % n = pl n (k + 1) := Pr.pl_eq hn (by
  rw [Nat.cast_add, pl_cast hn, Nat.cast_one, Int.emod_add_emod])

/-- at each cell of angles the tables are above the products, or above the cap -/
theorem leC_ok {n U o : ℕ} (hn : 0 < n) {T : Tabs} {c0 c1 : ℤ} {t00 t01 t10 t11 : ℕ} (h : leC n U o T c0 c1 t00 t01 t10 t11 = true) (k : ℤ) :
    (∀ j, j = k ∨ j = k + 1 → geT U o t00 (pl n j) (gi T.1 (pl n j)) = true ∧ geT U o t01 (pl n j) (gi T.2.1 (pl n j)) = true ∧ geT U o t10 (pl n j) (gi T.2.2.1 (pl n j)) = true ∧ geT U o t11 (pl n j) (gi T.2.2.2 (pl n j)) = true) ∨
    (∀ j, j = k ∨ j = k + 1 → geT U o t00 (pl n j) c0 = true ∧ geT U o t01 (pl n j) c0 = true ∧ geT U o t10 (pl n j) c1 = true ∧ geT U o t11 (pl n j) c1 = true) := by
  unfold leC at h
  dsimp only at h
  have h := allLt_iff.1 h _ (pl_lt hn k)
  rw [pl_succ hn, tab_lt _ _ (pl_lt hn k), tab_lt _ _ (pl_lt hn (k + 1)), tab_lt _ _ (pl_lt hn k), tab_lt _ _ (pl_lt hn (k + 1))] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · refine Or.inl fun j hj => ?_
    rcases hj with rfl | rfl
    exacts [⟨a.1.1.1, a.1.1.2, a.1.2, a.2⟩, ⟨b.1.1.1, b.1.1.2, b.1.2, b.2⟩]
  · refine Or.inr fun j hj => ?_
    rcases hj with rfl | rfl
    exacts [⟨a.1.1.1, a.1.1.2, a.1.2, a.2⟩, ⟨b.1.1.1, b.1.1.2, b.1.2, b.2⟩]

theorem ang_mono {u v : ℤ → ℝ} {k : ℤ} {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (h0 : u k ≤ v k) (h1 : u (k + 1) ≤ v (k + 1)) : ang u k γ ≤ ang v k γ :=
  add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hγ.2)) (mul_le_mul_of_nonneg_left h1 hγ.1)
theorem ang_const (c : ℝ) (k : ℤ) (γ : ℝ) : ang (fun _ => c) k γ = c := by unfold ang; ring

/-- a lane of a packed number -/
theorem lane_val {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ 64) {i : ℕ} (hi : i < n) : val 64 n f / 2 ^ (64 * i) % 2 ^ 64 = f i :=
  val_inj (w := 64) (n := n) (f := fun i => val 64 n f / 2 ^ (64 * i) % 2 ^ 64) (fun _ _ => Nat.mod_lt _ (by positivity)) hf (val_lanes 64 n _ (val_lt hf)).symm i hi
theorem lan_eq (n t : ℕ) (k : ℤ) : lan (mkFmtS n 64) t k * (mkFmtS n 64).T = ((t / 2 ^ (64 * pl n k) % 2 ^ 64 : ℕ) : ℝ) := by
  unfold lan
  show ((t / 2 ^ (64 * pl n k) % 2 ^ 64 : ℕ) : ℝ) / ((4096 : ℕ) : ℝ) * ((4096 : ℕ) : ℝ) = _
  rw [div_mul_cancel₀ _ (by norm_num)]
/-- `Num.tabW_ip` for any number of angles -/
theorem tabW_ip' {n o V00 V01 V10 V11 a b : ℕ} (hn : 0 < n) (h00 : tabBV (mkFmtS n 64) V00 = true) (h01 : tabBV (mkFmtS n 64) V01 = true)
    (h10 : tabBV (mkFmtS n 64) V10 = true) (h11 : tabBV (mkFmtS n 64) V11 = true) (ha : a ≤ 256) (hb : b ≤ 256) (k : ℤ) :
    tabR (mkFmtS n 64) o (Num.lin2 b (Num.lin2 a V00 V10) (Num.lin2 a V01 V11)) k =
      (1 - a / 256) * (1 - b / 256) * tabW (mkFmtS n 64) o V00 k + (1 - a / 256) * (b / 256) * tabW (mkFmtS n 64) o V01 k +
        a / 256 * (1 - b / 256) * tabW (mkFmtS n 64) o V10 k + a / 256 * (b / 256) * tabW (mkFmtS n 64) o V11 k := by
  obtain ⟨f00, e00, l00⟩ := tabBV_ok h00
  obtain ⟨f01, e01, l01⟩ := tabBV_ok h01
  obtain ⟨f10, e10, l10⟩ := tabBV_ok h10
  obtain ⟨f11, e11, l11⟩ := tabBV_ok h11
  change V00 = val 64 n f00 at e00; change V01 = val 64 n f01 at e01; change V10 = val 64 n f10 at e10; change V11 = val 64 n f11 at e11
  change ∀ i < n, _ at l00; change ∀ i < n, _ at l01; change ∀ i < n, _ at l10; change ∀ i < n, _ at l11
  have L : ∀ {f g : ℕ → ℕ} {c M : ℕ}, c ≤ 256 → (∀ i < n, f i ≤ M) → (∀ i < n, g i ≤ M) → Num.lin2 c (val 64 n f) (val 64 n g) = val 64 n (fun i => (256 - c) * f i + c * g i) ∧
      ∀ i < n, (256 - c) * f i + c * g i ≤ 256 * M := fun {f g c M} hc hf hg => by
    refine ⟨?_, fun i hi => ?_⟩
    · show (256 - c) * val 64 n f + c * val 64 n g = _
      rw [val_mul, val_mul, val_add]
    · calc (256 - c) * f i + c * g i ≤ (256 - c) * M + c * M := add_le_add (Nat.mul_le_mul_left _ (hf i hi)) (Nat.mul_le_mul_left _ (hg i hi))
        _ = 256 * M := by rw [← add_mul, Nat.sub_add_cancel hc]
  have A := L ha l00 l10; have B := L ha l01 l11
  have D := L hb A.2 B.2
  have hk := pl_lt hn k
  have T1 : ∀ {f : ℕ → ℕ}, (∀ i < n, f i ≤ 2 ^ 46) → lan (mkFmtS n 64) (val 64 n f) k * (mkFmtS n 64).T = f (pl n k) := fun hf => by
    rw [lan_eq, lane_val (fun i hi => (hf i hi).trans_lt (by norm_num)) hk]
  rw [e00, e01, e10, e11, A.1, B.1, D.1]
  unfold tabR tabW
  rw [T1 l00, T1 l01, T1 l10, T1 l11, lan_eq, lane_val (fun i hi => (D.2 i hi).trans_lt (by norm_num)) hk]
  push_cast [Nat.cast_sub ha, Nat.cast_sub hb]
  ring

/-- the environment belongs to the grid and the rule -/
structure Env.For (E : Env) (g : GridD) (Kn : ℕ → Fin 2 → Fin 2 → ℤ) : Prop where
  n1 : E.n1 = g.L * g.ns
  n2 : E.n2 = g.A
  ns : E.ns = g.ns
  V1 : ∀ i, E.V1 i = g.V1 i
  Kn : E.Kn = Kn

section
variable {g : GridD} (hg : g.VolOK) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → Fin 2 → ℤ} {kd : ℕ} (hq : RuleIs g q Kn kd) {Z : Setup} (hZ : Z.ok (g.L * g.ns) g.A g.ns g.V0 g.V1 Kn = true)
include hg hq hZ
theorem pairC_le {κ : ℝ} (hκ : 0 < κ) {o : ℕ} {C C' : Cell} {S S' : Array Pr.Str} (hS : CellPr (2 ^ Z.P.k) Z.U g C Z.kx S) (hS' : CellPr (2 ^ Z.P.k) Z.U g C' Z.ky S') (hr : Pr.rangeOK Z.P (Z.x S) (Z.y S') = true)
    {K : ℕ} (hK : 0 < K) {kf : List Key} {F : Array Fs} (H : FineC g C (K * 2 ^ Z.P.k) kf F) {c0 c1 : ℤ}
    (e0 : c0 = capS (g.L * g.ns) g.A g.ns Z.ku g.V1 Kn (2 ^ Z.P.k) K Z.U F kf false) (e1 : c1 = capS (g.L * g.ns) g.A g.ns Z.ku g.V1 Kn (2 ^ Z.P.k) K Z.U F kf true)
    {t00 t01 t10 t11 : ℕ} (h : leC (2 ^ Z.P.k) Z.U o (Z.t (Z.x S) (Z.y S')) c0 c1 t00 t01 t10 t11 = true) : PairBP g q κ kd Z.ku (2 ^ Z.P.k) o C C' t00 t01 t10 t11 := by
  have hZ' := hZ
  simp only [Setup.ok, Bool.and_eq_true, decide_eq_true_eq] at hZ'
  have hku : 0 < Z.ku := by
    have := hZ'.2
    simp only [Pr.binsOK, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1
  have hn : 0 < 2 ^ Z.P.k := by positivity
  have hU := hZ'.1.2
  have M := Pr.pairT_run hg hq hZ hS hS' hr
  generalize Z.t (Z.x S) (Z.y S') = T at *
  intro p hp r0 p' hp' s0 γ hγ k
  have eu : unitK κ Z.ku kd = κ * unitK 1 Z.ku kd := by unfold unitK; ring
  rw [eu, ← mul_neg, mul_assoc κ (unitK 1 Z.ku kd)]
  refine mul_le_mul_of_nonneg_left ?_ hκ.le
  have p1 := sub_nonneg.2 hp.2; have q1 := sub_nonneg.2 hp'.2
  have hu : 0 ≤ unitK 1 Z.ku kd := by unfold unitK; positivity
  have k0 : k = k ∨ k = k + 1 := Or.inl rfl
  have k1 : k + 1 = k ∨ k + 1 = k + 1 := Or.inr rfl
  rcases leC_ok hn h k with L | L
  · obtain ⟨a00, a01, a10, a11⟩ := L k k0
    obtain ⟨b00, b01, b10, b11⟩ := L (k + 1) k1
    refine (M p hp r0 p' hp' s0 γ hγ k).trans (mul_le_mul_of_nonneg_left ?_ hu)
    have A : ∀ {X : Array ℤ} {t : ℕ}, geT Z.U o t (pl (2 ^ Z.P.k) k) (gi X (pl (2 ^ Z.P.k) k)) = true → geT Z.U o t (pl (2 ^ Z.P.k) (k + 1)) (gi X (pl (2 ^ Z.P.k) (k + 1))) = true →
        ang (tbR (2 ^ Z.P.k) Z.U X) k γ ≤ ang (tabR (mkFmtS (2 ^ Z.P.k) 64) o t) k γ := fun a b => ang_mono hγ (geT_ok hn hU a) (geT_ok hn hU b)
    exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (A a00 b00) (mul_nonneg p1 q1)) (mul_le_mul_of_nonneg_left (A a01 b01) (mul_nonneg p1 hp'.1)))
      (mul_le_mul_of_nonneg_left (A a10 b10) (mul_nonneg hp.1 q1))) (mul_le_mul_of_nonneg_left (A a11 b11) (mul_nonneg hp.1 hp'.1))
  · obtain ⟨a00, a01, a10, a11⟩ := L k k0
    obtain ⟨b00, b01, b10, b11⟩ := L (k + 1) k1
    have cap := cap_ok hg hq hn hK hU hku H (p := p) ⟨hp, r0⟩ (C'.rr p') ((k + γ) / (2 ^ Z.P.k : ℕ))
    rw [← e0, ← e1] at cap
    refine cap.trans (mul_le_mul_of_nonneg_left ?_ hu)
    have A : ∀ {c : ℤ} {t : ℕ}, geT Z.U o t (pl (2 ^ Z.P.k) k) c = true → geT Z.U o t (pl (2 ^ Z.P.k) (k + 1)) c = true →
        (c : ℝ) / ((2 ^ Z.P.k : ℕ) * Z.U ^ 2) ≤ ang (tabR (mkFmtS (2 ^ Z.P.k) 64) o t) k γ := fun {c t} a b => by
      rw [← ang_const ((c : ℝ) / ((2 ^ Z.P.k : ℕ) * Z.U ^ 2)) k γ]; exact ang_mono hγ (geT_ok hn hU a) (geT_ok hn hU b)
    refine le_trans (le_of_eq ?_) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (A a00 b00) (mul_nonneg p1 q1)) (mul_le_mul_of_nonneg_left (A a01 b01) (mul_nonneg p1 hp'.1)))
      (mul_le_mul_of_nonneg_left (A a10 b10) (mul_nonneg hp.1 q1))) (mul_le_mul_of_nonneg_left (A a11 b11) (mul_nonneg hp.1 hp'.1)))
    ring

variable {E : Env} (hE : E.For g Kn) {tb : Tb}
/-- the fine strings of the cell `c` are right whenever the program returns them -/
def ClOK (g : GridD) (tab : ℕ) (tb : Tb) (N : ℕ) (B : List (Bb × Bool)) (c : Cl) : Prop := ∀ o F, fineS tab tb N B c o = some F → FineC g c.C N (keysB B) F
include hE
omit hq hZ in
theorem cellX_ok {c : Cl} (hc : ClOK g E.tab tb (E.K * 2 ^ Z.P.k) E.B c) (hV : ∀ k ∈ keysB E.B, k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1) (e : E.R.map Src.k = Z.kx) {X : XCell} {c0 c1 : ℤ} (h : cellX Z E tb c = some (X, c0, c1)) :
    ∃ S F, CellPr (2 ^ Z.P.k) Z.U g c.C Z.kx S ∧ X = Z.x S ∧ 0 < E.K ∧ FineC g c.C (E.K * 2 ^ Z.P.k) (keysB E.B) F ∧
      c0 = capS (g.L * g.ns) g.A g.ns Z.ku g.V1 Kn (2 ^ Z.P.k) E.K Z.U F (keysB E.B) false ∧ c1 = capS (g.L * g.ns) g.A g.ns Z.ku g.V1 Kn (2 ^ Z.P.k) E.K Z.U F (keysB E.B) true := by
  unfold cellX at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  rename_i F hF
  split at h
  · exact absurd h (by simp)
  rename_i S hS
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have HF := hc _ F hF
  have r := cellF_ok hg HF hV hS
  have eV : E.V1 = g.V1 := funext hE.V1
  rw [e] at r
  exact ⟨S, F, r.1, rfl, r.2.2, HF, by rw [hE.n1, hE.n2, hE.ns, eV, hE.Kn], by rw [hE.n1, hE.n2, hE.ns, eV, hE.Kn]⟩
omit hq hZ hE in
theorem cellY_ok {c : Cl} (hc : ClOK g E.tab tb (E.K * 2 ^ Z.P.k) E.B' c) (hV : ∀ k ∈ keysB E.B', k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1) (e : E.R'.map Src.k = Z.ky) {Y : YCell} (h : cellY Z E tb c = some Y) :
    ∃ S, CellPr (2 ^ Z.P.k) Z.U g c.C Z.ky S ∧ Y = Z.y S := by
  unfold cellY at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  rename_i F hF
  split at h
  · exact absurd h (by simp)
  rename_i S hS
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨S, e ▸ (cellF_ok hg (hc _ F hF) hV hS).1, rfl⟩

/-- **One pair of cells, from the program to the statement** -/
theorem runPairC_ok {κ : ℝ} (hκ : 0 < κ) {o : ℕ} {c c' : Cl} (hc : ClOK g E.tab (Tb.of E.tab) (E.K * 2 ^ Z.P.k) E.B c) (hc' : ClOK g E.tab (Tb.of E.tab) (E.K * 2 ^ Z.P.k) E.B' c')
    (hV : ∀ k ∈ keysB E.B, k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1) (hV' : ∀ k ∈ keysB E.B', k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1) {t00 t01 t10 t11 : ℕ} (h : runPairC Z E o c c' t00 t01 t10 t11 = true) :
    PairBP g q κ kd Z.ku (2 ^ Z.P.k) o c.C c'.C t00 t01 t10 t11 := by
  simp only [runPairC, envOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨e1, e2⟩, h⟩ := h
  split at h
  · rename_i X c0 c1 Y h1 h2
    simp only [Bool.and_eq_true] at h
    obtain ⟨S, F, a1, rfl, a3, a4, a5, a6⟩ := cellX_ok hg hE hc hV e1 h1
    obtain ⟨S', b1, rfl⟩ := cellY_ok hg hc' hV' e2 h2
    exact pairC_le hg hq hZ hκ a1 b1 h.1 a3 a4 a5 a6 h.2
  · exact absurd h (by simp)

/-! ### Rectangles -/
def SideC.bc (s : SideC) : BC := ⟨s.c.C, s.a, s.b, []⟩
omit hg hq hZ hE in
theorem sideC_ok {α : Type} {f : Cl → Option α} : ∀ {X : List SideC} {T : List (SideC × α)}, sideC f X = some T → ∀ s ∈ X, ∃ x, f s.c = some x ∧ (s, x) ∈ T
  | [], _, _, s, hs => by simp at hs
  | d :: X, T, h, s, hs => by
    unfold sideC at h
    split at h
    · exact absurd h (by simp)
    rename_i x h1
    split at h
    · exact absurd h (by simp)
    rename_i T' h2
    obtain rfl := Option.some.inj h
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨x, h1, List.mem_cons_self⟩
    · obtain ⟨y, h3, h4⟩ := sideC_ok h2 s hs
      exact ⟨y, h3, List.mem_cons_of_mem _ h4⟩

/-- a rectangle of computed cells -/
theorem rectOK_ok {κ : ℝ} (hκ : 0 < κ) {o r u s v : ℕ} {X Y : List SideC}
    (HX : ∀ c ∈ X, ClOK g E.tab (Tb.of E.tab) (E.K * 2 ^ Z.P.k) E.B c.c) (HY : ∀ c ∈ Y, ClOK g E.tab (Tb.of E.tab) (E.K * 2 ^ Z.P.k) E.B' c.c)
    (hV : ∀ k ∈ keysB E.B, k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1) (hV' : ∀ k ∈ keysB E.B', k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1)
    (sX : sideB r u (X.map SideC.bc) = true) (sY : sideB s v (Y.map SideC.bc) = true) (bX : ∀ c ∈ X, c.b ≤ 256) (bY : ∀ c ∈ Y, c.b ≤ 256) {V00 V01 V10 V11 : ℕ}
    (h00 : tabBV (mkFmtS (2 ^ Z.P.k) 64) V00 = true) (h01 : tabBV (mkFmtS (2 ^ Z.P.k) 64) V01 = true) (h10 : tabBV (mkFmtS (2 ^ Z.P.k) 64) V10 = true) (h11 : tabBV (mkFmtS (2 ^ Z.P.k) 64) V11 = true)
    (e1 : E.R.map Src.k = Z.kx) (e2 : E.R'.map Src.k = Z.ky) {TX : List (SideC × XCell × ℤ × ℤ)} {TY : List (SideC × YCell)} (h1 : sideC (cellX Z E (Tb.of E.tab)) X = some TX) (h2 : sideC (cellY Z E (Tb.of E.tab)) Y = some TY)
    (h : rectOK Z o TX TY V00 V01 V10 V11 = true) : BlockB g q κ kd Z.ku (2 ^ Z.P.k) o r u s v V00 V01 V10 V11 := by
  simp only [rectOK, List.all_eq_true, Bool.and_eq_true] at h
  intro x hx y hy hr hs γ hγ k
  obtain ⟨c, hc, p, hp, f1, f2⟩ := sideB_ok sX hx
  obtain ⟨d, hd, p', hp', f1', f2'⟩ := sideB_ok sY hy
  have hab : ∀ {R u : ℕ} {L : List BC}, sideB R u L = true → ∀ c ∈ L, c.a < c.b := fun h c hc => by
    simp only [sideB, Bool.and_eq_true, List.all_eq_true] at h
    have := h.2 c hc
    simp only [BC.at, Bool.and_eq_true, Nat.blt_eq] at this
    exact this.2
  have ab := hab sX c hc; have ab' := hab sY d hd
  obtain ⟨c, hcX, rfl⟩ := List.mem_map.1 hc
  obtain ⟨d, hdY, rfl⟩ := List.mem_map.1 hd
  simp only [SideC.bc] at f1 f2 f1' f2' ab ab'
  have cb := bX c hcX; have db := bY d hdY
  have ca := ab.le.trans cb; have da := ab'.le.trans db
  obtain ⟨⟨X', c0, c1⟩, x1, x2⟩ := sideC_ok h1 c hcX
  obtain ⟨Y', y1, y2⟩ := sideC_ok h2 d hdY
  obtain ⟨S, F, a1, rfl, a3, a4, a5, a6⟩ := cellX_ok hg hE (HX c hcX) hV e1 x1
  obtain ⟨S', b1, rfl⟩ := cellY_ok hg (HY d hdY) hV' e2 y1
  have P := h _ x2 _ y2
  have := pairC_le hg hq hZ hκ a1 b1 P.1 a3 a4 a5 a6 P.2 p hp (by rw [f1]; positivity) p' hp' (by rw [f1']; positivity) γ hγ k
  rw [f1, f1'] at this
  refine this.trans (le_of_eq ?_)
  have el : ∀ a x y, Pr.ip a x y = Num.lin2 a x y := fun a x y => rfl
  simp only [el]
  congr 1
  have h64 : 0 < 2 ^ Z.P.k := by positivity
  simp only [ang, tabW_ip' h64 h00 h01 h10 h11 ca da, tabW_ip' h64 h00 h01 h10 h11 ca db, tabW_ip' h64 h00 h01 h10 h11 cb da, tabW_ip' h64 h00 h01 h10 h11 cb db]
  rw [f2, f2']
  ring

/-- **All pairs of a rectangle, from the program to the statement** (`BlockB`) -/
theorem runBlockC_ok {κ : ℝ} (hκ : 0 < κ) {o r u s v : ℕ} {X Y : List SideC}
    (HX : ∀ c ∈ X, ClOK g E.tab (Tb.of E.tab) (E.K * 2 ^ Z.P.k) E.B c.c) (HY : ∀ c ∈ Y, ClOK g E.tab (Tb.of E.tab) (E.K * 2 ^ Z.P.k) E.B' c.c)
    (hV : ∀ k ∈ keysB E.B, k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1) (hV' : ∀ k ∈ keysB E.B', k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1)
    (sX : sideB r u (X.map SideC.bc) = true) (sY : sideB s v (Y.map SideC.bc) = true) (bX : ∀ c ∈ X, c.b ≤ 256) (bY : ∀ c ∈ Y, c.b ≤ 256) {V00 V01 V10 V11 : ℕ}
    (h00 : tabBV (mkFmtS (2 ^ Z.P.k) 64) V00 = true) (h01 : tabBV (mkFmtS (2 ^ Z.P.k) 64) V01 = true) (h10 : tabBV (mkFmtS (2 ^ Z.P.k) 64) V10 = true) (h11 : tabBV (mkFmtS (2 ^ Z.P.k) 64) V11 = true)
    (h : runBlockC Z E o X Y V00 V01 V10 V11 = true) : BlockB g q κ kd Z.ku (2 ^ Z.P.k) o r u s v V00 V01 V10 V11 := by
  simp only [runBlockC, envOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨e1, e2⟩, h⟩ := h
  split at h
  swap
  · exact absurd h (by simp)
  rename_i TX TY h1 h2
  exact rectOK_ok hg hq hZ hE hκ HX HY hV hV' sX sY bX bY h00 h01 h10 h11 e1 e2 h1 h2 h

omit hg hq hZ hE in
theorem sidesC_ok {α : Type} {f : Cl → Option α} : ∀ {XS : List (List SideC)} {A : List (List (SideC × α))}, sidesC f XS = some A → ∀ (i : ℕ) (T : List (SideC × α)), A[i]? = some T → ∃ X, XS[i]? = some X ∧ sideC f X = some T
  | [], A, h, i, T, hi => by
    unfold sidesC at h
    obtain rfl := Option.some.inj h
    simp at hi
  | s :: XS, A, h, i, T, hi => by
    unfold sidesC at h
    split at h
    · exact absurd h (by simp)
    rename_i x h1
    split at h
    · exact absurd h (by simp)
    rename_i A' h2
    obtain rfl := Option.some.inj h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; exact ⟨s, rfl, hi ▸ h1⟩
    | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact sidesC_ok h2 i T hi

/-- **Many rectangles, from the program to the statements**: `P i` the start and the step of the side `i` -/
theorem runManyC_ok {κ : ℝ} (hκ : 0 < κ) {o : ℕ} {XS YS : List (List SideC)} {P P' : ℕ → ℕ × ℕ}
    (HX : ∀ X ∈ XS, ∀ c ∈ X, ClOK g E.tab (Tb.of E.tab) (E.K * 2 ^ Z.P.k) E.B c.c) (HY : ∀ X ∈ YS, ∀ c ∈ X, ClOK g E.tab (Tb.of E.tab) (E.K * 2 ^ Z.P.k) E.B' c.c)
    (hV : ∀ k ∈ keysB E.B, k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1) (hV' : ∀ k ∈ keysB E.B', k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1)
    (sX : ∀ i X, XS[i]? = some X → sideB (P i).1 (P i).2 (X.map SideC.bc) = true) (sY : ∀ i X, YS[i]? = some X → sideB (P' i).1 (P' i).2 (X.map SideC.bc) = true)
    (bX : ∀ X ∈ XS, ∀ c ∈ X, c.b ≤ 256) (bY : ∀ X ∈ YS, ∀ c ∈ X, c.b ≤ 256) {J : List RectC}
    (hT : ∀ r ∈ J, tabBV (mkFmtS (2 ^ Z.P.k) 64) r.V00 = true ∧ tabBV (mkFmtS (2 ^ Z.P.k) 64) r.V01 = true ∧ tabBV (mkFmtS (2 ^ Z.P.k) 64) r.V10 = true ∧ tabBV (mkFmtS (2 ^ Z.P.k) 64) r.V11 = true)
    (h : runManyC Z E o XS YS J = true) : ∀ r ∈ J, BlockB g q κ kd Z.ku (2 ^ Z.P.k) o (P r.i).1 (P r.i).2 (P' r.j).1 (P' r.j).2 r.V00 r.V01 r.V10 r.V11 := by
  unfold runManyC envOK at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨e1, e2⟩, h⟩ := h
  split at h
  swap
  · exact absurd h (by simp)
  rename_i A B h1 h2
  intro r hr
  have h := List.all_eq_true.1 h r hr
  split at h
  swap
  · exact absurd h (by simp)
  rename_i TX TY a1 a2
  rw [List.getElem?_toArray] at a1 a2
  obtain ⟨X, x1, x2⟩ := sidesC_ok h1 _ _ a1
  obtain ⟨Y, y1, y2⟩ := sidesC_ok h2 _ _ a2
  have mX := List.mem_of_getElem? x1; have mY := List.mem_of_getElem? y1
  obtain ⟨t0, t1, t2, t3⟩ := hT r hr
  exact rectOK_ok hg hq hZ hE hκ (HX X mX) (HY Y mY) hV hV' (sX _ _ x1) (sY _ _ y1) (bX X mX) (bY Y mY) t0 t1 t2 t3 e1 e2 x2 y2 h
end
#print axioms runBlockC_ok
#print axioms runManyC_ok
end SigmaFifteen.Sx
