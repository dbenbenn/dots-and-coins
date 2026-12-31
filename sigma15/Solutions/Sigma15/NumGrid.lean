import Solutions.Sigma15.NumGridS
import Solutions.Sigma15.NumFin
/-!
# The integer checker: from the files to the pair term and the one-partner term
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

/-- the bin `(l, j)` -/
def GridD.R (g : GridD) (i : ℕ × ℕ) : Set PQ := binR (g.w * i.2) (g.w * (i.2 + 1)) (g.ld + i.1) (g.ld + i.1 + 1) g.ld
/-- the bands of the rule -/
def GridD.bd (g : GridD) (l : ℕ) : ℝ := 1 + (l * g.ns : ℕ) / g.ld
/-- the areas are right -/
structure GridD.VolOK (g : GridD) : Prop where
  L : 0 < g.L
  ns : 0 < g.ns
  ld : 0 < g.ld
  A : 0 < g.A
  w : g.A * g.w = 256
  lo : ∀ i ∈ g.I, (g.V0 i : ℝ) ≤ 2 ^ 40 * √3 * volume.real (g.R i)
  up : ∀ i ∈ g.I, 2 ^ 40 * √3 * volume.real (g.R i) ≤ g.V1 i

theorem GridD.mem_I {g : GridD} {i : ℕ × ℕ} : i ∈ g.I ↔ i.1 < g.L * g.ns ∧ i.2 < g.A := by simp [GridD.I]
theorem vol_ok {tab : ℕ} (ht : TabOK tab) {g : GridD} (B : List BinG) (hB : ∀ b ∈ B, b.chk tab g = true) (h : volChk tab g (B.map fun b => (b.l, b.j, b.V0, b.V1))) : g.VolOK := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have key : ∀ i ∈ g.I, (g.V0 i : ℝ) ≤ 2 ^ 40 * √3 * volume.real (g.R i) ∧ 2 ^ 40 * √3 * volume.real (g.R i) ≤ g.V1 i := by
    rintro ⟨l, j⟩ hi
    rw [GridD.mem_I] at hi
    rcases h6 l (List.mem_range.2 hi.1) j (List.mem_range.2 hi.2) with h | ⟨h0, h⟩
    · obtain ⟨b, hb, e⟩ := List.mem_map.1 h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, e1, e2⟩ := e
      have := binGeo_ok ht (hB b hb)
      rw [← e1, ← e2]
      exact ⟨this.2.1, this.2.2.1⟩
    · refine ⟨by rw [h0, Nat.cast_zero]; positivity, le_trans ?_ (Nat.cast_le.2 h)⟩
      have hl : (0 : ℝ) < g.ld := by exact_mod_cast h3
      have hq : g.w * (j + 1) ≤ 256 := by rw [← h5, mul_comm g.A]; exact Nat.mul_le_mul_left _ hi.2
      have := (gap_ok (tab := tab) (a := g.w * j) (q := g.w * (j + 1)) (l := g.ld + l) (ld := g.ld) (hi := ((g.ld + l + 1 : ℕ) : ℝ) / g.ld) ht
        (Nat.mul_le_mul_left _ (Nat.le_succ j)) hq (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hl.le)).1
      exact this
  exact ⟨h1, h2, h3, h4, h5, fun i hi => (key i hi).1, fun i hi => (key i hi).2⟩

/-- **Bands can be cut into parts.** -/
theorem bins_coarse {ι : Type*} {L ns : ℕ} {b : ℕ → ℝ} {I : Finset ι} {R : ι → Set PQ} {lb : ι → ℕ} (h : Bins (L * ns) b I R lb) (hns : 0 < ns) (hb : Monotone b) :
    Bins L (fun l => b (l * ns)) I R fun i => lb i / ns where
  meas := h.meas
  hex := h.hex
  lo := h.lo
  band i hi := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h.band i hi)
  cover l hl := by
    have hc : ∀ᵐ y : PQ, ∀ l' ∈ range (L * ns), (HalfBand b l').indicator (fun _ => (1 : ℝ)) y = ∑ i ∈ I with lb i = l', (R i).indicator (fun _ => (1 : ℝ)) y :=
      (ae_ball_iff (Finset.countable_toSet _)).2 fun l' h' => h.cover l' (mem_range.1 h')
    filter_upwards [hc] with y hy
    have e1 : ∀ k, (∑ s ∈ range k, (HalfBand b (l * ns + s)).indicator (fun _ => (1 : ℝ)) y) =
        ({z : PQ | z ∈ Hex ∧ b (l * ns) ≤ nsq z ∧ nsq z < b (l * ns + k)} ∩ Sec).indicator (fun _ => (1 : ℝ)) y := by
      intro k
      induction k with
      | zero =>
        rw [sum_range_zero, Set.indicator_of_notMem]
        rintro ⟨⟨-, h1, h2⟩, -⟩
        exact absurd h2 (not_lt.2 (by simpa using h1))
      | succ k ih =>
        rw [sum_range_succ, ih]
        have hm : b (l * ns) ≤ b (l * ns + k) := hb (Nat.le_add_right _ _)
        have hm' : b (l * ns + k) ≤ b (l * ns + k + 1) := hb (Nat.le_succ _)
        rw [← add_assoc]
        by_cases hx : y ∈ Hex <;> by_cases hs : y ∈ Sec <;> simp only [HalfBand, Band, Set.indicator, Set.mem_inter_iff, Set.mem_ofPred_eq, hx, hs, true_and, and_true, false_and, and_false, if_false, add_zero]
        rcases lt_or_ge (nsq y) (b (l * ns + k)) with h1 | h1
        · simp [h1, not_le.2 h1, h1.trans_le hm']
        · simp [not_lt.2 h1, h1, hm.trans h1]
    have e2 : (HalfBand (fun l => b (l * ns)) l).indicator (fun _ => (1 : ℝ)) y = ∑ s ∈ range ns, (HalfBand b (l * ns + s)).indicator (fun _ => (1 : ℝ)) y := by
      rw [e1]
      have : (l + 1) * ns = l * ns + ns := by ring
      simp only [HalfBand, Band, this]
    rw [e2]
    have e3 : ∀ s ∈ range ns, (HalfBand b (l * ns + s)).indicator (fun _ => (1 : ℝ)) y = ∑ i ∈ I.filter (fun i => lb i / ns = l) with lb i % ns = s, (R i).indicator (fun _ => (1 : ℝ)) y := by
      intro s hs
      have hs := mem_range.1 hs
      have h1 : l * ns + s < L * ns := by nlinarith
      rw [hy _ (mem_range.2 h1), filter_filter]
      refine sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl
      constructor
      · intro h; rw [h]
        exact ⟨by rw [mul_comm, Nat.mul_add_div hns, Nat.div_eq_of_lt hs, add_zero], by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]⟩
      · rintro ⟨h1, h2⟩
        rw [← h1, ← h2, mul_comm]; exact (Nat.div_add_mod _ _).symm
    rw [sum_congr rfl e3, sum_fiberwise_of_maps_to]
    exact fun i _ => mem_range.2 (Nat.mod_lt _ hns)

theorem grid_bins' {g : GridD} (hg : g.VolOK) : Bins g.L g.bd g.I g.R fun i => i.1 / g.ns := by
  have hA := hg.A
  have hl : (0 : ℝ) < g.ld := by exact_mod_cast hg.ld
  have hm : Monotone fun l : ℕ => (1 : ℝ) + l / g.ld := fun a b h => by dsimp only; gcongr
  have := bins_coarse (grid_bins (L := g.L * g.ns) (A := g.A) hA (bd := fun l : ℕ => (1 : ℝ) + l / g.ld) (by simp) hm) hg.ns hm
  have e : ∀ j : ℕ, 2 * Real.pi * ((g.w * j : ℕ) : ℝ) / NA = Real.pi / 6 * j / g.A := by
    intro j
    have h1 : (g.A : ℝ) * g.w = 256 := by exact_mod_cast hg.w
    have h2 : (0 : ℝ) < g.A := by exact_mod_cast hA
    rw [NA_eq, eq_div_iff h2.ne']; push_cast
    linear_combination (2 * Real.pi * j / 3072) * h1
  have e3 : g.bd = fun l => (1 : ℝ) + (l * g.ns : ℕ) / g.ld := rfl
  rw [e3]
  convert this using 1
  · rfl
  funext i
  unfold GridD.R binR
  rw [e, e]
  congr 1 <;> push_cast <;> field_simp <;> ring

theorem GridD.bd_pos {g : GridD} (l : ℕ) : 0 < g.bd l := by unfold GridD.bd; positivity
/-- the unit of the tables: `κ` the unit of area, `kd` the denominator of the rule -/
def unitK (κ : ℝ) (ku kd : ℕ) : ℝ := κ * 6 * ku / (2 ^ 40 * √3 * kd)

theorem coef_for {k : ℤ} {v0 v1 ku kd : ℕ} {c : Coef} (h : coefOK k v0 v1 ku c) {κ v : ℝ} (hκ : 0 ≤ κ) (h0 : (v0 : ℝ) ≤ 2 ^ 40 * √3 * v) (h1 : 2 ^ 40 * √3 * v ≤ v1) :
    c.For (unitK κ ku kd) (κ * (6 * v) * (k / kd)) := by
  have h3 : 0 < √3 := by positivity
  have hv : 0 ≤ v := by
    have : (0 : ℝ) ≤ 2 ^ 40 * √3 * v := (Nat.cast_nonneg _).trans h0
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have hA : 0 ≤ κ * 6 / (2 ^ 40 * √3 * kd) := by positivity
  have e1 : ∀ x : ℝ, x * unitK κ ku kd = κ * 6 / (2 ^ 40 * √3 * kd) * (x * ku) := fun x => by unfold unitK; ring
  have e2 : κ * (6 * v) * (k / kd) = κ * 6 / (2 ^ 40 * √3 * kd) * (k * (2 ^ 40 * √3 * v)) := by
    rcases Nat.eq_zero_or_pos kd with rfl | hk
    · simp
    · field_simp
  rcases h with ⟨hn, hk, hu⟩ | ⟨hn, hk, hd, hu⟩
  · refine Or.inl ⟨hn, ?_, ?_⟩
    · rw [e2]
      exact mul_nonpos_of_nonneg_of_nonpos hA (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk) (by positivity))
    · rw [e2, e1, ← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ hA
      have : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by
        have : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      calc -((k : ℝ) * (2 ^ 40 * √3 * v)) = ((-k).toNat : ℕ) * (2 ^ 40 * √3 * v) := by rw [this]; ring
        _ ≤ ((-k).toNat : ℕ) * (v1 : ℝ) := by gcongr
        _ ≤ _ := by exact_mod_cast hu
  · have : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk
      exact_mod_cast this
    refine Or.inr ⟨hn, ?_, ?_⟩
    · rw [e2, e1]
      refine mul_le_mul_of_nonneg_left ?_ hA
      calc (c.dn : ℝ) * ku ≤ (k.toNat : ℕ) * (v0 : ℝ) := by exact_mod_cast hd
        _ ≤ _ := by rw [← this]; gcongr
    · rw [e2, e1]
      refine mul_le_mul_of_nonneg_left ?_ hA
      calc (k : ℝ) * (2 ^ 40 * √3 * v) ≤ (k.toNat : ℕ) * (v1 : ℝ) := by rw [← this]; gcongr
        _ ≤ _ := by exact_mod_cast hu

/-- **A cell of distances**: the strings `S` with the keys `ks` -/
def CellS (n : ℕ) (g : GridD) (C : Cell) (ks : List Key) (S : List ℕ) : Prop :=
  C.OK ∧ List.Forall₂ (fun k s => Stored n C (g.R k.1) k.2 s ∧ (S4.load (mkFmtS n 64) s).small (mkFmtS n 64) = true) ks S
/-- as `CellS`, at the positive distances of the cell -/
def CellSP (n : ℕ) (g : GridD) (C : Cell) (ks : List Key) (S : List ℕ) : Prop :=
  List.Forall₂ (fun k s => StoredP n C (g.R k.1) k.2 s ∧ (S4.load (mkFmtS n 64) s).small (mkFmtS n 64) = true) ks S
theorem CellS.toP {n : ℕ} {g : GridD} {C : Cell} {ks : List Key} {S : List ℕ} (h : CellS n g C ks S) : CellSP n g C ks S := h.2.imp fun _ _ h => ⟨h.1.toP, h.2⟩
theorem nth_eq : ∀ (S : List ℕ) (i : ℕ), nth S i = S.getD i 0
  | [], i => by simp [nth]
  | a :: S, 0 => rfl
  | a :: S, i + 1 => by simp only [nth, sub', Nat.add_sub_cancel]; rw [nth_eq S i]; simp [Nat.beq]
theorem CellS.get {n : ℕ} {g : GridD} {C : Cell} {ks : List Key} {S : List ℕ} (h : CellS n g C ks S) {i : ℕ} {k : Key} (hk : ks[i]? = some k) :
    Stored n C (g.R k.1) k.2 (nth S i) ∧ (S4.load (mkFmtS n 64) (nth S i)).small (mkFmtS n 64) = true := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 hk
  have h2 := h.2
  have hi' : i < S.length := h2.length_eq ▸ hi
  have := h2.get hi hi'
  rw [nth_eq, List.getD_eq_getElem _ _ hi', ← e]
  exact this
theorem CellSP.get {n : ℕ} {g : GridD} {C : Cell} {ks : List Key} {S : List ℕ} (h : CellSP n g C ks S) {i : ℕ} {k : Key} (hk : ks[i]? = some k) :
    StoredP n C (g.R k.1) k.2 (nth S i) ∧ (S4.load (mkFmtS n 64) (nth S i)).small (mkFmtS n 64) = true := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 hk
  have h2 : List.Forall₂ _ _ _ := h
  have hi' : i < S.length := h2.length_eq ▸ hi
  have := h2.get hi hi'
  rw [nth_eq, List.getD_eq_getElem _ _ hi', ← e]
  exact this

theorem prodsG_eq (F : Fmt) (k : ℕ) (SX SY : List ℕ) : ∀ (L : List (Coef × ℕ × ℕ)) (t : Prods), prodsG F k SX SY L t = prodsP F k (L.map fun x => (x.1, nth SX x.2.1, nth SY x.2.2)) t
  | [], _ => rfl
  | (c, a, b) :: L, t => prodsG_eq F k SX SY L _
theorem tabBd_ok {n t : ℕ} (hn : 0 < n) (h : tabBd (mkFmtS n 64) t = true) : LaneBd (mkFmtS n 64) t (2 ^ 62) := by
  simp only [tabBd, Bool.and_eq_true, Nat.blt_eq, shl', shr', land', mul', Nat.beq_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : t < 2 ^ (64 * n) := by simpa [mkFmtS, Nat.shiftLeft_eq] using h1
  have hJ : (mkFmtS n 64).J = val 64 n fun _ => 1 := by
    have := val_one_mul 64 n
    simp only [mkFmtS, shl', sub', div', mul', Nat.shiftLeft_eq, one_mul]
    rw [← this, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel _ (by norm_num)
  refine ⟨fun i => t / 2 ^ (64 * i) % 2 ^ 64, val_lanes 64 n t h1, fun i hi => ?_⟩
  have h3 := val_fld (w := 64) (n := n) (o := 62) (k := 2) (by norm_num) (f := fun i => t / 2 ^ (64 * i) % 2 ^ 64) fun i _ => Nat.mod_lt _ (by positivity)
  rw [← val_lanes 64 n t h1] at h3
  have h4 : t / 2 ^ 62 &&& val 64 n (fun _ => 2 ^ 2 - 1) = 0 := by
    rw [← h2, hJ, val_mul]; rfl
  rw [h4] at h3
  have h5 := val_inj (w := 64) (n := n) (f := fun _ => 0) (g := fun i => t / 2 ^ (64 * i) % 2 ^ 64 / 2 ^ 62 % 2 ^ 2) (fun _ _ => by positivity)
    (fun i _ => (Nat.mod_lt _ (by positivity)).trans (by norm_num)) (by rw [← h3]; simp [val]) i hi
  have : t / 2 ^ (64 * i) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  dsimp only at h5 ⊢
  omega

theorem neg_toNat (k : ℤ) (kd : ℕ) : max 0 (-((k : ℝ) / kd)) = (((-k).toNat : ℕ) : ℝ) / kd := by
  have : (((-k).toNat : ℕ) : ℤ) = max (-k) 0 := Int.toNat_eq_max _
  have : (((-k).toNat : ℕ) : ℝ) = max (-(k : ℝ)) 0 := by exact_mod_cast this
  rw [this, ← max_div_div_right (by positivity : (0 : ℝ) ≤ kd), zero_div, max_comm, neg_div]
theorem rest_le {g : GridD} (hg : g.VolOK) (hB : Bins g.L g.bd g.I g.R fun i => i.1 / g.ns) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → Fin 2 → ℤ} {kd : ℕ} (hkd : 0 < kd)
    (hq : ∀ l < g.L, ∀ a a', (q l).K a a' = Kn l a a' / kd) {κ : ℝ} (hκ : 0 < κ) {n ku o' : ℕ} (hF : 0 < n) (KL : List ((ℕ × ℕ) × Fin 2 × Fin 2))
    (h4 : 30064771072 * n * (∑ i ∈ g.I, ∑ a, ∑ a', if (i, a, a') ∈ KL then 0 else (-Kn (i.1 / g.ns) a a').toNat * g.V1 i) ≤ 2 * ku * o') :
    ∑ i ∈ g.I, ∑ a, ∑ a', (if (i, a, a') ∈ KL then 0 else κ * (6 * volume.real (g.R i)) * max 0 (-(q (i.1 / g.ns)).K a a') * (7 / 2)) ≤
      unitK κ ku kd * (o' / (2 ^ 8 * n * 4096 ^ 2)) := by
    have hA : 0 ≤ κ * 6 / (2 ^ 40 * √3 * kd) := by positivity
    have h3' : 0 < √3 := by positivity
    have e : ∀ i ∈ g.I, ∀ a a', (if (i, a, a') ∈ KL then 0 else κ * (6 * volume.real (g.R i)) * max 0 (-(q (i.1 / g.ns)).K a a') * (7 / 2)) ≤
        κ * 6 / (2 ^ 40 * √3 * kd) * (7 / 2) * ((if (i, a, a') ∈ KL then 0 else (-Kn (i.1 / g.ns) a a').toNat * g.V1 i : ℕ) : ℝ) := by
      intro i hi a a'
      split_ifs with hc
      · simp
      · rw [hq _ (hB.band _ hi), neg_toNat]
        have h1 := hg.up i hi
        generalize (-Kn (i.1 / g.ns) a a').toNat = z
        generalize volume.real (g.R i) = v at h1 ⊢
        rw [Nat.cast_mul]
        calc κ * (6 * v) * ((z : ℝ) / kd) * (7 / 2) = κ * 6 / (2 ^ 40 * √3 * kd) * (7 / 2) * ((z : ℝ) * (2 ^ 40 * √3 * v)) := by field_simp
          _ ≤ _ := by gcongr
    refine (sum_le_sum fun i hi => sum_le_sum fun a _ => sum_le_sum fun a' _ => e i hi a a').trans ?_
    simp only [← mul_sum, ← Nat.cast_sum]
    generalize (∑ i ∈ g.I, ∑ a, ∑ a', if (i, a, a') ∈ KL then 0 else (-Kn (i.1 / g.ns) a a').toNat * g.V1 i) = Z at h4 ⊢
    have h5 : (30064771072 * n * Z : ℝ) ≤ 2 * ku * o' := by exact_mod_cast h4
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hF
    have h6 : (7 / 2 : ℝ) * Z ≤ ku * (o' / (2 ^ 8 * n * 4096 ^ 2)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
    calc κ * 6 / (2 ^ 40 * √3 * kd) * (7 / 2) * (Z : ℝ) = κ * 6 / (2 ^ 40 * √3 * kd) * (7 / 2 * Z) := by ring
      _ ≤ κ * 6 / (2 ^ 40 * √3 * kd) * (ku * (o' / (2 ^ 8 * n * 4096 ^ 2))) := by gcongr
      _ = _ := by unfold unitK; ring

/-- **The pair term on a pair of cells, at the positive distances**, from checked files. -/
theorem pair_gridP {g : GridD} (hg : g.VolOK) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → Fin 2 → ℤ} {kd : ℕ} (hkd : 0 < kd) (hq : ∀ l < g.L, ∀ a a', (q l).K a a' = Kn l a a' / kd)
    {κ : ℝ} (hκ : 0 < κ) {n m ku o o' : ℕ} (hn : 64 ≤ n) (hn' : n ≤ 1536) (hm : n = 2 ^ m) (ho : o + o' ≤ 2 ^ 61) {kx ky : List Key} {Cs : List PairE}
    (hS : SetOK g Kn n ku o' kx ky Cs) {C C' : Cell} {SX SY : List ℕ} (hX : CellSP n g C kx SX) (hY : CellSP n g C' ky SY) {t00 t01 t10 t11 : ℕ}
    (h : pairG (mkFmtS n 64) m (Cs.map Prod.snd) (o + o') SX SY t00 t01 t10 t11 = true)
    {p p' γ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (r0 : 0 < C.rr p) (s0 : 0 < C'.rr p') (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    -(κ * Vterm g.L g.bd q (C.rr p) (C'.rr p') (2 * Real.pi * ((k + γ) / n))) ≤
      unitK κ ku kd * ((1 - p) * (1 - p') * ang (tabR (mkFmtS n 64) o t00) k γ + (1 - p) * p' * ang (tabR (mkFmtS n 64) o t01) k γ +
        p * (1 - p') * ang (tabR (mkFmtS n 64) o t10) k γ + p * p' * ang (tabR (mkFmtS n 64) o t11) k γ) := by
  have hrest := fun hF hB => rest_le hg hB hkd hq hκ hF _ hS.2.2.2.2
  obtain ⟨hku, h1, h2, h3, h4⟩ := hS
  simp only [pairG, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, h⟩ := h
  have hB := grid_bins' hg
  have h3' : 0 < √3 := by positivity
  have hu : 0 < unitK κ ku kd := by unfold unitK; positivity
  have hv0 : ∀ i ∈ g.I, 1 ≤ g.V0 i → volume (g.R i) ≠ 0 := by
    intro i hi h1 h0
    have h := hg.lo i hi
    rw [Measure.real, h0, ENNReal.toReal_zero, mul_zero] at h
    have : (1 : ℝ) ≤ g.V0 i := by exact_mod_cast h1
    linarith
  let P : List (((ℕ × ℕ) × Fin 2 × Fin 2) × Coef × ℕ × ℕ) := Cs.map fun x => (x.1, x.2.1, nth SX x.2.2.1, nth SY x.2.2.2)
  have eP : P.map Prod.fst = Cs.map Prod.fst := by simp [P, Function.comp_def]
  have hF : (0 : ℕ) < n := by omega
  refine pair_tableP (g := γ) (P := P) hm hn hn' hB GridD.bd_pos hκ.le hu (by rw [eP]; exact h1) ?_ ?_ ho ?_ ⟨tabBd_ok hF b0, tabBd_ok hF b1, tabBd_ok hF b2, tabBd_ok hF b3⟩ ?_ hp hp' r0 s0 hγ k
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨c1, c2, c3, c4, c5⟩ := h3 y hy
    have hl : y.1.1.1 / g.ns < g.L := hB.band _ c1
    dsimp only
    refine ⟨⟨c1, hv0 _ c1 c2⟩, ?_, (hX.get c3).1, (hY.get c4).1, (hX.get c3).2, (hY.get c4).2⟩
    rw [hq _ hl]
    exact coef_for c5 hκ.le (hg.lo _ c1) (hg.up _ c1)
  · simp only [P, List.map_map, Function.comp_def]; exact h2
  · rw [eP]
    refine le_trans (le_of_eq ?_) (hrest hF hB)
    refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
    split_ifs <;> first | rfl | contradiction
  · unfold pairOK
    rw [prodsG_eq] at h
    simpa [P, List.map_map, Function.comp_def] using h
/-- **The pair term on a pair of cells**, from checked files. -/
theorem pair_grid {g : GridD} (hg : g.VolOK) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → Fin 2 → ℤ} {kd : ℕ} (hkd : 0 < kd) (hq : ∀ l < g.L, ∀ a a', (q l).K a a' = Kn l a a' / kd)
    {κ : ℝ} (hκ : 0 < κ) {n m ku o o' : ℕ} (hn : 64 ≤ n) (hn' : n ≤ 1536) (hm : n = 2 ^ m) (ho : o + o' ≤ 2 ^ 61) {kx ky : List Key} {Cs : List PairE}
    (hS : SetOK g Kn n ku o' kx ky Cs) {C C' : Cell} {SX SY : List ℕ} (hX : CellS n g C kx SX) (hY : CellS n g C' ky SY) {t00 t01 t10 t11 : ℕ}
    (h : pairG (mkFmtS n 64) m (Cs.map Prod.snd) (o + o') SX SY t00 t01 t10 t11 = true)
    {p p' γ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    -(κ * Vterm g.L g.bd q (C.rr p) (C'.rr p') (2 * Real.pi * ((k + γ) / n))) ≤
      unitK κ ku kd * ((1 - p) * (1 - p') * ang (tabR (mkFmtS n 64) o t00) k γ + (1 - p) * p' * ang (tabR (mkFmtS n 64) o t01) k γ +
        p * (1 - p') * ang (tabR (mkFmtS n 64) o t10) k γ + p * p' * ang (tabR (mkFmtS n 64) o t11) k γ) :=
  pair_gridP hg hkd hq hκ hn hn' hm ho hS hX.toP hY.toP h hp hp' (hX.1.pos hp) (hY.1.pos hp') hγ k

theorem rest1_le {g : GridD} (hg : g.VolOK) (hB : Bins g.L g.bd g.I g.R fun i => i.1 / g.ns) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → ℤ} {kd : ℕ} (hkd : 0 < kd)
    (hq : ∀ l < g.L, ∀ a, K1 (q l) a = Kn l a / kd) {κ : ℝ} (hκ : 0 < κ) {n ku o' : ℕ} (hF : 0 < n) (KL : List Key)
    (h4 : 4096 * n * (∑ i ∈ g.I, ∑ a, if (i, a) ∈ KL then 0 else (-Kn (i.1 / g.ns) a).toNat * g.V1 i) ≤ ku * o') :
    ∑ i ∈ g.I, ∑ a, (if (i, a) ∈ KL then 0 else κ * (12 * volume.real (g.R i)) * max 0 (-K1 (q (i.1 / g.ns)) a)) ≤ unitK κ (2 * ku) kd * (o' / (n * 4096)) := by
    have hA : 0 ≤ κ * 12 / (2 ^ 40 * √3 * kd) := by positivity
    have h3' : 0 < √3 := by positivity
    have e : ∀ i ∈ g.I, ∀ a, (if (i, a) ∈ KL then 0 else κ * (12 * volume.real (g.R i)) * max 0 (-K1 (q (i.1 / g.ns)) a)) ≤
        κ * 12 / (2 ^ 40 * √3 * kd) * ((if (i, a) ∈ KL then 0 else (-Kn (i.1 / g.ns) a).toNat * g.V1 i : ℕ) : ℝ) := by
      intro i hi a
      split_ifs with hc
      · simp
      · rw [hq _ (hB.band _ hi), neg_toNat]
        have h1 := hg.up i hi
        generalize (-Kn (i.1 / g.ns) a).toNat = z
        generalize volume.real (g.R i) = v at h1 ⊢
        rw [Nat.cast_mul]
        calc κ * (12 * v) * ((z : ℝ) / kd) = κ * 12 / (2 ^ 40 * √3 * kd) * ((z : ℝ) * (2 ^ 40 * √3 * v)) := by field_simp
          _ ≤ _ := by gcongr
    refine (sum_le_sum fun i hi => sum_le_sum fun a _ => e i hi a).trans ?_
    simp only [← mul_sum, ← Nat.cast_sum]
    generalize (∑ i ∈ g.I, ∑ a, if (i, a) ∈ KL then 0 else (-Kn (i.1 / g.ns) a).toNat * g.V1 i) = Z at h4 ⊢
    have h5 : (4096 * n * Z : ℝ) ≤ ku * o' := by exact_mod_cast h4
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hF
    have h6 : (Z : ℝ) ≤ ku * (o' / (n * 4096)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
    calc κ * 12 / (2 ^ 40 * √3 * kd) * (Z : ℝ) ≤ κ * 12 / (2 ^ 40 * √3 * kd) * (ku * (o' / (n * 4096))) := by gcongr
      _ = _ := by unfold unitK; push_cast; ring
theorem vol_ne {g : GridD} (hg : g.VolOK) : ∀ i ∈ g.I, 1 ≤ g.V0 i → volume (g.R i) ≠ 0 := by
  intro i hi h1 h0
  have h := hg.lo i hi
  rw [Measure.real, h0, ENNReal.toReal_zero, mul_zero] at h
  have : (1 : ℝ) ≤ g.V0 i := by exact_mod_cast h1
  linarith

/-- **The term of one partner on a cell, at the positive distances**, from checked files. -/
theorem one_gridP {g : GridD} (hg : g.VolOK) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → ℤ} {kd : ℕ} (hkd : 0 < kd) (hq : ∀ l < g.L, ∀ a, K1 (q l) a = Kn l a / kd)
    {κ : ℝ} (hκ : 0 < κ) {n ku o o' : ℕ} (hn : 64 ≤ n) (hn' : n ≤ 1536) {kx : List Key} {Cs : List (Key × Coef × ℕ)}
    (hS : SetOK1 g Kn n ku o' kx Cs) {C : Cell} {SX : List ℕ} (hX : CellSP n g C kx SX) {s0 s1 : ℕ}
    (h : oneG (mkFmtS n 64) (Cs.map Prod.snd) (o + o') SX s0 s1 = true) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (r0 : 0 < C.rr p) :
    -(κ * Sterm g.L g.bd q (C.rr p)) ≤ unitK κ (2 * ku) kd * ((1 - p) * (s0 - o) + p * (s1 - o)) / (n * 4096) := by
  have hrest := fun hF hB => rest1_le hg hB hkd hq hκ hF _ hS.2.2.2
  obtain ⟨hku, h1, h3, h4⟩ := hS
  have hB := grid_bins' hg
  have h3' : 0 < √3 := by positivity
  have hu : 0 < unitK κ (2 * ku) kd := by unfold unitK; positivity
  have hv0 : ∀ i ∈ g.I, 1 ≤ g.V0 i → volume (g.R i) ≠ 0 := vol_ne hg
  let P : List (((ℕ × ℕ) × Fin 2) × Coef × ℕ) := Cs.map fun x => (x.1, x.2.1, nth SX x.2.2)
  have eP : P.map Prod.fst = Cs.map Prod.fst := by simp [P, Function.comp_def]
  have hF : (0 : ℕ) < n := by omega
  refine one_tableP (P := P) (o := o) (o' := o') hn hn' hB GridD.bd_pos hκ.le hu (by rw [eP]; exact h1) ?_ ?_ ?_ hp r0
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨c1, c2, c3, c5⟩ := h3 y hy
    have hl : y.1.1.1 / g.ns < g.L := hB.band _ c1
    dsimp only
    refine ⟨c1, ?_, (hX.get c3).1, hv0 _ c1 c2⟩
    rw [hq _ hl]
    have := coef_for (kd := kd) c5 (by positivity : 0 ≤ 2 * κ) (hg.lo _ c1) (hg.up _ c1)
    convert this using 1
    · unfold unitK; push_cast; ring
    · ring
  · rw [eP]
    refine le_trans (le_of_eq ?_) (hrest hF hB)
    refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
    split_ifs <;> first | rfl | contradiction
  · unfold oneG at h
    simpa [P, List.map_map, Function.comp_def] using h
/-- **The term of one partner on a cell**, from checked files. -/
theorem one_grid {g : GridD} (hg : g.VolOK) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → ℤ} {kd : ℕ} (hkd : 0 < kd) (hq : ∀ l < g.L, ∀ a, K1 (q l) a = Kn l a / kd)
    {κ : ℝ} (hκ : 0 < κ) {n ku o o' : ℕ} (hn : 64 ≤ n) (hn' : n ≤ 1536) {kx : List Key} {Cs : List (Key × Coef × ℕ)}
    (hS : SetOK1 g Kn n ku o' kx Cs) {C : Cell} {SX : List ℕ} (hX : CellS n g C kx SX) {s0 s1 : ℕ}
    (h : oneG (mkFmtS n 64) (Cs.map Prod.snd) (o + o') SX s0 s1 = true) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    -(κ * Sterm g.L g.bd q (C.rr p)) ≤ unitK κ (2 * ku) kd * ((1 - p) * (s0 - o) + p * (s1 - o)) / (n * 4096) :=
  one_gridP hg hkd hq hκ hn hn' hS hX.toP h hp (hX.1.pos hp)

/-! ### Files of cells -/
theorem cellRC_ok {rc rho : ℕ} (h : cellRC rc rho = true) : (mkCell rc rho).OK := by
  simp only [cellRC, Bool.and_eq_true, Nat.ble_eq, add'] at h
  exact ⟨rc, rho, by omega, by omega, by omega, by omega, rfl⟩
theorem fmtRC_ok {n : ℕ} (h : fmtRC n = true) : (mkFmt n 128).OK ∧ 64 ≤ n ∧ n ≤ 1536 := by
  simp only [fmtRC, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  exact ⟨mkFmt_ok h.1.1 h.1.2 (Nat.dvd_of_mod_eq_zero h.2) (by norm_num), h.1.1, h.1.2⟩
theorem ew_le (ew T : ℕ) : ew * T ≤ (ew *' T /' 1073741824 +' 1) * 2 ^ 30 := by
  simp only [mul', div', add']; omega
theorem cellKN_ok {tab : ℕ} {g : GridD} {b : BinG} (ht : TabOK tab) (hb : b.chk tab g = true) {n : ℕ} {C : Cell} {AN : ℕ} {hs : List RegH} {LN : ℕ} (hC : C.OK) (hn : fmtRC n = true)
    (hA : annOK C AN 16384 0 = true) (h : cellKN tab n C AN b hs LN = true) :
    Stored n C (g.R (b.l, b.j)) 1 LN ∧ (S4.load (mkFmtS n 64) LN).small (mkFmtS n 64) = true := by
  simp only [cellKN, Bool.and_eq_true, Nat.beq_eq] at h
  exact ⟨cellN_sound ht hb hC (fmtRC_ok hn).1 hA h.1.2 (ew_le _ _) h.1.1, h.2⟩
theorem cellKD_ok {tab : ℕ} {g : GridD} {b : BinG} (ht : TabOK tab) (hb : b.chk tab g = true) {n : ℕ} {C : Cell} {AN : ℕ} {hs hm : List RegH} {LN LD : ℕ} (hC : C.OK) (hn : fmtRC n = true)
    (hA : annOK C AN 16384 0 = true) (h : cellKD tab n C AN b hs hm LN LD = true) :
    (Stored n C (g.R (b.l, b.j)) 1 LN ∧ (S4.load (mkFmtS n 64) LN).small (mkFmtS n 64) = true) ∧
    (Stored n C (g.R (b.l, b.j)) 0 LD ∧ (S4.load (mkFmtS n 64) LD).small (mkFmtS n 64) = true) := by
  simp only [cellKD, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have := cellDN_sound ht hb hC (fmtRC_ok hn).1 hA h2 h3 (ew_le _ _) h1
  exact ⟨⟨this.1, h4⟩, this.2, h5⟩
/-- **The bound of the pair term on a pair of cells**: `t00, …` the tables at the four corners, unit `unitK κ ku kd`, offset `o`, `n` angles -/
def PairB (g : GridD) (q : ℕ → Quad) (κ : ℝ) (kd ku n o : ℕ) (C C' : Cell) (t00 t01 t10 t11 : ℕ) : Prop :=
  ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ p' ∈ Set.Icc (0 : ℝ) 1, ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ k : ℤ,
    -(κ * Vterm g.L g.bd q (C.rr p) (C'.rr p') (2 * Real.pi * ((k + γ) / n))) ≤
      unitK κ ku kd * ((1 - p) * (1 - p') * ang (tabR (mkFmtS n 64) o t00) k γ + (1 - p) * p' * ang (tabR (mkFmtS n 64) o t01) k γ +
        p * (1 - p') * ang (tabR (mkFmtS n 64) o t10) k γ + p * p' * ang (tabR (mkFmtS n 64) o t11) k γ)
/-- the numbers of the rule: `Kn` over `kd` -/
def RuleIs (g : GridD) (q : ℕ → Quad) (Kn : ℕ → Fin 2 → Fin 2 → ℤ) (kd : ℕ) : Prop := 0 < kd ∧ ∀ l < g.L, ∀ a a', (q l).K a a' = Kn l a a' / kd
theorem pair_file {g : GridD} (hg : g.VolOK) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → Fin 2 → ℤ} {kd : ℕ} (hq : RuleIs g q Kn kd) {κ : ℝ} (hκ : 0 < κ) {n m ku o o' : ℕ}
    (hn : fmtRC n = true) (hm : n = 2 ^ m) (ho : o + o' ≤ 2 ^ 61) {kx ky : List Key} {Cs : List PairE} {Cq : List (Coef × ℕ × ℕ)} (hCq : Cs.map Prod.snd = Cq)
    (hS : SetOK g Kn n ku o' kx ky Cs) {C C' : Cell} {SX SY : List ℕ} (hX : CellS n g C kx SX) (hY : CellS n g C' ky SY) {t00 t01 t10 t11 : ℕ}
    (h : pairG (mkFmtS n 64) m Cq (o + o') SX SY t00 t01 t10 t11 = true) : PairB g q κ kd ku n o C C' t00 t01 t10 t11 := fun _ hp _ hp' _ hγ k =>
  pair_grid hg hq.1 hq.2 hκ (fmtRC_ok hn).2.1 (fmtRC_ok hn).2.2 hm ho hS hX hY (hCq ▸ h) hp hp' hγ k
/-- **The bound of the term of one partner on a cell**, linear between `s0` and `s1` -/
def OneB (g : GridD) (q : ℕ → Quad) (κ : ℝ) (kd ku n o : ℕ) (C : Cell) (s0 s1 : ℕ) : Prop :=
  ∀ p ∈ Set.Icc (0 : ℝ) 1, -(κ * Sterm g.L g.bd q (C.rr p)) ≤ unitK κ (2 * ku) kd * ((1 - p) * (s0 - o) + p * (s1 - o)) / (n * 4096)
def RuleIs1 (g : GridD) (q : ℕ → Quad) (Kn : ℕ → Fin 2 → ℤ) (kd : ℕ) : Prop := 0 < kd ∧ ∀ l < g.L, ∀ a, K1 (q l) a = Kn l a / kd
theorem one_file {g : GridD} (hg : g.VolOK) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → ℤ} {kd : ℕ} (hq : RuleIs1 g q Kn kd) {κ : ℝ} (hκ : 0 < κ) {n ku o o' : ℕ}
    (hn : fmtRC n = true) {kx : List Key} {Cs : List (Key × Coef × ℕ)} {Cq : List (Coef × ℕ)} (hCq : Cs.map Prod.snd = Cq)
    (hS : SetOK1 g Kn n ku o' kx Cs) {C : Cell} {SX : List ℕ} (hX : CellS n g C kx SX) {s0 s1 : ℕ}
    (h : oneG (mkFmtS n 64) Cq (o + o') SX s0 s1 = true) : OneB g q κ kd ku n o C s0 s1 := fun _ hp =>
  one_grid hg hq.1 hq.2 hκ (fmtRC_ok hn).2.1 (fmtRC_ok hn).2.2 hS hX (hCq ▸ h) hp

/-! ### Files of the first cell of distances: positive distances only -/
theorem cellRC0_ok {rc rho : ℕ} (h : cellRC0 rc rho = true) : (mkCell rc rho).OK0 := by
  simp only [cellRC0, Bool.and_eq_true, Nat.ble_eq, add'] at h
  exact ⟨rc, rho, by omega, by omega, by omega, rfl⟩
theorem cellKN0_ok {tab : ℕ} {g : GridD} {b : BinG} (ht : TabOK tab) (hb : b.chk tab g = true) {n : ℕ} {C : Cell} {hs : List Reg0H} {LN : ℕ} (hC : C.OK0) (hn : fmtRC n = true)
    (h : cellKN0 tab n C b hs LN = true) :
    StoredP n C (g.R (b.l, b.j)) 1 LN ∧ (S4.load (mkFmtS n 64) LN).small (mkFmtS n 64) = true := by
  simp only [cellKN0, Bool.and_eq_true, Nat.beq_eq] at h
  exact ⟨cell0N_sound ht hb hC (fmtRC_ok hn).1 h.1.2 (ew_le _ _) h.1.1, h.2⟩
theorem cellKD0_ok {tab : ℕ} {g : GridD} {b : BinG} (ht : TabOK tab) (hb : b.chk tab g = true) {n : ℕ} {C : Cell} {hs hm : List Reg0H} {LN LD : ℕ} (hC : C.OK0) (hn : fmtRC n = true)
    (h : cellKD0 tab n C b hs hm LN LD = true) :
    (StoredP n C (g.R (b.l, b.j)) 1 LN ∧ (S4.load (mkFmtS n 64) LN).small (mkFmtS n 64) = true) ∧
    (StoredP n C (g.R (b.l, b.j)) 0 LD ∧ (S4.load (mkFmtS n 64) LD).small (mkFmtS n 64) = true) := by
  simp only [cellKD0, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have := cell0DN_sound ht hb hC (fmtRC_ok hn).1 h2 h3 (ew_le _ _) h1
  exact ⟨⟨this.1, h4⟩, this.2, h5⟩
/-- as `PairB`, at the positive distances -/
def PairBP (g : GridD) (q : ℕ → Quad) (κ : ℝ) (kd ku n o : ℕ) (C C' : Cell) (t00 t01 t10 t11 : ℕ) : Prop :=
  ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < C.rr p → ∀ p' ∈ Set.Icc (0 : ℝ) 1, 0 < C'.rr p' → ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ k : ℤ,
    -(κ * Vterm g.L g.bd q (C.rr p) (C'.rr p') (2 * Real.pi * ((k + γ) / n))) ≤
      unitK κ ku kd * ((1 - p) * (1 - p') * ang (tabR (mkFmtS n 64) o t00) k γ + (1 - p) * p' * ang (tabR (mkFmtS n 64) o t01) k γ +
        p * (1 - p') * ang (tabR (mkFmtS n 64) o t10) k γ + p * p' * ang (tabR (mkFmtS n 64) o t11) k γ)
theorem PairB.toP {g : GridD} {q : ℕ → Quad} {κ : ℝ} {kd ku n o : ℕ} {C C' : Cell} {t00 t01 t10 t11 : ℕ} (h : PairB g q κ kd ku n o C C' t00 t01 t10 t11) :
    PairBP g q κ kd ku n o C C' t00 t01 t10 t11 := fun p hp _ p' hp' _ => h p hp p' hp'
theorem pair_fileP {g : GridD} (hg : g.VolOK) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → Fin 2 → ℤ} {kd : ℕ} (hq : RuleIs g q Kn kd) {κ : ℝ} (hκ : 0 < κ) {n m ku o o' : ℕ}
    (hn : fmtRC n = true) (hm : n = 2 ^ m) (ho : o + o' ≤ 2 ^ 61) {kx ky : List Key} {Cs : List PairE} {Cq : List (Coef × ℕ × ℕ)} (hCq : Cs.map Prod.snd = Cq)
    (hS : SetOK g Kn n ku o' kx ky Cs) {C C' : Cell} {SX SY : List ℕ} (hX : CellSP n g C kx SX) (hY : CellSP n g C' ky SY) {t00 t01 t10 t11 : ℕ}
    (h : pairG (mkFmtS n 64) m Cq (o + o') SX SY t00 t01 t10 t11 = true) : PairBP g q κ kd ku n o C C' t00 t01 t10 t11 := fun _ hp r0 _ hp' s0 _ hγ k =>
  pair_gridP hg hq.1 hq.2 hκ (fmtRC_ok hn).2.1 (fmtRC_ok hn).2.2 hm ho hS hX hY (hCq ▸ h) hp hp' r0 s0 hγ k
/-- as `OneB`, at the positive distances -/
def OneBP (g : GridD) (q : ℕ → Quad) (κ : ℝ) (kd ku n o : ℕ) (C : Cell) (s0 s1 : ℕ) : Prop :=
  ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < C.rr p → -(κ * Sterm g.L g.bd q (C.rr p)) ≤ unitK κ (2 * ku) kd * ((1 - p) * (s0 - o) + p * (s1 - o)) / (n * 4096)
theorem one_fileP {g : GridD} (hg : g.VolOK) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → ℤ} {kd : ℕ} (hq : RuleIs1 g q Kn kd) {κ : ℝ} (hκ : 0 < κ) {n ku o o' : ℕ}
    (hn : fmtRC n = true) {kx : List Key} {Cs : List (Key × Coef × ℕ)} {Cq : List (Coef × ℕ)} (hCq : Cs.map Prod.snd = Cq)
    (hS : SetOK1 g Kn n ku o' kx Cs) {C : Cell} {SX : List ℕ} (hX : CellSP n g C kx SX) {s0 s1 : ℕ}
    (h : oneG (mkFmtS n 64) Cq (o + o') SX s0 s1 = true) : OneBP g q κ kd ku n o C s0 s1 := fun _ hp r0 =>
  one_gridP hg hq.1 hq.2 hκ (fmtRC_ok hn).2.1 (fmtRC_ok hn).2.2 hS hX (hCq ▸ h) hp r0
end SigmaFifteen.Num
