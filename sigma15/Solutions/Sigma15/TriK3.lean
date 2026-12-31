import Solutions.Sigma15.TriK2
import Solutions.Sigma15.TriS
/-! # Triangles, tables: the rows at the merged nodes -/
set_option autoImplicit false
namespace SigmaFifteen.Tri.K
open Finset SigmaFourteen Real

/-! ## Arrays over pairs -/
section
variable {α : Type} [Inhabited α]
set_option linter.unusedSectionVars false
theorem tri_succ (m : ℕ) (f : ℕ → Array α) : tri (m + 1) f = tri m f ++ f m := by
  unfold tri; rw [List.range_succ, List.map_append, List.foldl_append]; rfl
theorem tri_size {f : ℕ → Array α} {z : ℕ → ℕ} : ∀ {m : ℕ}, (∀ i < m, (f i).size = z i) → (tri m f).size = ∑ i ∈ range m, z i
  | 0, _ => rfl
  | m + 1, h => by rw [tri_succ, Array.size_append, tri_size fun i hi => h i (by omega), sum_range_succ, h m (by omega)]
theorem app_left {a b : Array α} {k : ℕ} (h : k < a.size) : (a ++ b)[k]! = a[k]! := by
  rw [getElem!_pos _ k (by simp; omega), getElem!_pos a k h, Array.getElem_append_left h]
theorem app_right {a b : Array α} {k : ℕ} (h : k < b.size) : (a ++ b)[a.size + k]! = b[k]! := by
  rw [getElem!_pos _ (a.size + k) (by simp; omega), getElem!_pos b k h, Array.getElem_append_right (by omega)]; simp
theorem tri_get {f : ℕ → Array α} {z : ℕ → ℕ} : ∀ {m : ℕ}, (∀ i < m, (f i).size = z i) → ∀ {i j : ℕ}, i < m → j < z i → (tri m f)[∑ i ∈ range i, z i + j]! = (f i)[j]!
  | m + 1, h, i, j, hi, hj => by
    have hs := tri_size (f := f) (z := z) (m := m) fun i hi => h i (by omega)
    rw [tri_succ]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e | e
    · rw [app_left, tri_get (fun i hi => h i (by omega)) e hj]
      rw [hs]
      have : ∑ i ∈ range i, z i + z i ≤ ∑ i ∈ range m, z i := by
        rw [← sum_range_succ]; exact sum_le_sum_of_subset (range_subset_range.2 e)
      omega
    · subst e
      rw [← hs, app_right (by rw [h i (by omega)]; exact hj)]
theorem gauss : ∀ i : ℕ, ∑ k ∈ range i, (k + 1) = i * (i + 1) / 2
  | 0 => rfl
  | i + 1 => by
    rw [sum_range_succ, gauss i, show (i + 1) * (i + 1 + 1) = i * (i + 1) + (i + 1) * 2 by ring, Nat.add_mul_div_right _ _ (by norm_num)]
theorem tri_pid {m : ℕ} {f : ℕ → Array α} (h : ∀ i < m, (f i).size = i + 1) {i j : ℕ} (hi : i < m) (hj : j ≤ i) : (tri m f)[pid i j]! = (f i)[j]! := by
  rw [pid, if_pos hj, ← gauss]; exact tri_get h hi (by omega)
theorem tri_one {m : ℕ} {f : ℕ → Array α} (h : ∀ i < m, (f i).size = 1) {i : ℕ} (hi : i < m) : (tri m f)[i]! = (f i)[0]! := by
  have := tri_get (z := fun _ => 1) h hi (j := 0) (by norm_num)
  simpa using this
end
theorem pid_comm (i j : ℕ) : pid i j = pid j i := by
  unfold pid; split_ifs with h h' h'
  · rw [le_antisymm h h']
  · rfl
  · rfl
  · omega
theorem pid_mm (i j : ℕ) : pid i j = pid (max i j) (min i j) := by
  rcases le_total i j with h | h
  · rw [max_eq_right h, min_eq_left h, pid_comm]
  · rw [max_eq_left h, min_eq_right h]

theorem mkK_get (c : Cer) (o : ℕ) {k l : ℕ} (hk : k < c.N.size) (hl : l < c.N.size) : (c.mkK o)[pid k l]! = c.krow mkCd o (max k l) (min k l) := by
  rw [pid_mm, Cer.mkK]
  rw [tri_pid (fun i _ => by simp) (by omega) (by omega)]
  exact map_range_get _ (by omega)
theorem krow_comm (c : Cer) (o k l : ℕ) : c.krow mkCd o k l = c.krow mkCd o l k := by unfold Cer.krow; simp only [mat_comm c _ k l]

/-! ## Interpolation -/
theorem iu_ge {w a u v : ℕ} (hw : 0 < w) (ha : a ≤ w) : (1 - (a : ℝ) / w) * u + (a : ℝ) / w * v ≤ iu w a u v := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have h : (w - a) * u + a * v ≤ iu w a u v * w := by
    unfold iu
    have := Nat.lt_div_mul_add (a := (w - a) * u + a * v + (w - 1)) hw
    omega
  have h : ((w : ℝ) - a) * u + a * v ≤ (iu w a u v : ℕ) * w := by
    rw [← Nat.cast_sub ha]; exact_mod_cast h
  have e : (1 - (a : ℝ) / w) * u + (a : ℝ) / w * v = (((w : ℝ) - a) * u + a * v) / w := by field_simp
  rw [e, div_le_iff₀ hw']; exact h
theorem rowI_ge {w a : ℕ} (r s : Array ℕ) (hw : 0 < w) (ha : a ≤ w) {t : ℕ} (ht : t ≤ 1024) : (1 - (a : ℝ) / w) * (r[t]! : ℕ) + (a : ℝ) / w * (s[t]! : ℕ) ≤ ((rowI w a r s)[t]! : ℕ) := by
  unfold rowI; split_ifs with h
  · rw [h]; simp
  · rw [map_range_get _ (by omega)]; exact iu_ge hw ha
theorem rowT_ge (tv : ℕ → ℕ → ℕ → ℕ) {w a : ℕ} (k l : ℕ) (hw : 0 < w) (ha : a ≤ w) {t : ℕ} (ht : t ≤ 1024) :
    (1 - (a : ℝ) / w) * tv (max k l) (min k l) t + (a : ℝ) / w * tv (max (k + 1) l) (min (k + 1) l) t ≤ ((rowT tv w a k l)[t]! : ℕ) := by
  unfold rowT; dsimp only; split_ifs with h
  · rw [h, map_range_get _ (by omega)]; simp
  · rw [map_range_get _ (by omega)]; exact iu_ge hw ha

/-! ## Nodes and cells -/
/-- `Y` has at least two entries and increases -/
def Inc (Y : Array ℕ) : Prop := 2 ≤ Y.size ∧ ∀ i, i + 1 < Y.size → Y[i]! < Y[i + 1]!
theorem incr_ok {Y : Array ℕ} (h : incr Y Y.size = true) : ∀ i, i + 1 < Y.size → Y[i]! < Y[i + 1]! := fun i hi => by
  unfold incr at h
  rw [List.all_eq_true] at h
  simpa using h i (List.mem_range.2 (by omega))
theorem Inc.ord {Y : Array ℕ} (h : Inc Y) : 0 < Y.size - 1 ∧ ∀ g < Y.size - 1, nd Y g < nd Y (g + 1) :=
  ⟨by have := h.1; omega, fun g hg => by unfold nd; have := h.2 g (by omega); gcongr⟩
/-- the check of the cells as a statement -/
structure Cells (X Y l : Array ℕ) : Prop where
  cell : ∀ i, i + 1 < X.size → l[i]! + 1 < Y.size ∧ Y[l[i]!]! ≤ cl X i ∧ cl X (i + 1) ≤ Y[l[i]! + 1]!
  node : ∀ i, i < X.size → l[i]! + 1 < Y.size ∧ Y[l[i]!]! ≤ cl X i ∧ cl X i ≤ Y[l[i]! + 1]!
  mono : ∀ i, i < X.size → ∀ j ≤ i, l[j]! ≤ l[i]!
theorem cells_ok {X Y l : Array ℕ} (h : cells X Y l = true) : 2 ≤ Y.size ∧ Cells X Y l := by
  unfold cells at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.ble_eq, Nat.blt_eq] at h
  exact ⟨h.1.1, fun i hi => ⟨(h.1.2 i (by omega)).1.1, (h.1.2 i (by omega)).1.2, (h.1.2 i (by omega)).2⟩, fun i hi => ⟨(h.2 i hi).1.1.1, (h.2 i hi).1.1.2, (h.2 i hi).1.2⟩,
    fun i hi j hj => (h.2 i hi).2 j (by omega)⟩
/-- the clamped merged node -/
noncomputable def xc (X : Array ℕ) (i : ℕ) : ℝ := (cl X i : ℝ) / 2 ^ 28
theorem at_node {Y : Array ℕ} (h : Inc Y) {k x : ℕ} (hk : k + 1 < Y.size) (h0 : Y[k]! ≤ x) (h1 : x ≤ Y[k + 1]!) :
    0 < Y[k + 1]! - Y[k]! ∧ x - Y[k]! ≤ Y[k + 1]! - Y[k]! ∧ At (Y.size - 1) (nd Y) ((x : ℝ) / 2 ^ 28) k (((x - Y[k]! : ℕ) : ℝ) / ((Y[k + 1]! - Y[k]! : ℕ) : ℝ)) := by
  have a := h.2 k hk
  refine ⟨by omega, by omega, ?_⟩
  have := at_cell (x := (x : ℝ) / 2 ^ 28) h.ord.2 (c := k) (by omega) (by unfold nd; gcongr) (by unfold nd; gcongr)
  have a' : (Y[k]! : ℝ) < Y[k + 1]! := by exact_mod_cast a
  convert this using 1
  rw [Nat.cast_sub h0, Nat.cast_sub a.le]; unfold nd
  have : (Y[k + 1]! : ℝ) - Y[k]! ≠ 0 := (sub_pos.2 a').ne'
  field_simp

theorem two_step {n k l : ℕ} {z : ℕ → ℝ} {x y a b r0 r1 r : ℝ} {v : ℕ → ℕ → ℝ} (ha : At n z x k a) (hb : At n z y l b) (h0 : (1 - a) * v k l + a * v (k + 1) l ≤ r0)
    (h1 : (1 - a) * v k (l + 1) + a * v (k + 1) (l + 1) ≤ r1) (h : (1 - b) * r0 + b * r1 ≤ r) : pl2 n z v x y ≤ r := by
  rw [pl2_at ha hb]
  have := mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hb.2.1.2)
  have := mul_le_mul_of_nonneg_left h1 hb.2.1.1
  unfold bl; linarith

/-- the values of the kernels and of `tv` at pairs of nodes -/
noncomputable def kv (c : Cer) (o t k l : ℕ) : ℝ := ((c.krow mkCd o k l)[t]! : ℕ)
def tvv (tv : ℕ → ℕ → ℕ → ℕ) (t k l : ℕ) : ℝ := tv (max k l) (min k l) t
theorem kv_comm (c : Cer) (o t k l : ℕ) : kv c o t k l = kv c o t l k := by unfold kv; rw [krow_comm]
theorem tvv_comm (tv : ℕ → ℕ → ℕ → ℕ) (t k l : ℕ) : tvv tv t k l = tvv tv t l k := by unfold tvv; rw [max_comm, min_comm]
/-- what a table entry bounds -/
noncomputable def Gt (c : Cer) (o : ℕ) (Y : Array ℕ) (tv : ℕ → ℕ → ℕ → ℕ) (t : ℕ) (x y : ℝ) : ℝ :=
  pl2 (c.N.size - 1) (nd c.N) (kv c o t) x y + pl2 (Y.size - 1) (nd Y) (tvv tv t) x y / 2

theorem mkK_kv (c : Cer) (o t : ℕ) {k l : ℕ} (hk : k < c.N.size) (hl : l < c.N.size) : (((c.mkK o)[pid k l]!)[t]! : ℝ) = kv c o t k l := by
  rw [mkK_get c o hk hl]
  rcases le_total k l with h | h
  · rw [max_eq_right h, min_eq_left h, kv_comm]; rfl
  · rw [max_eq_left h, min_eq_right h]; rfl

theorem rows_ge (c : Cer) (o : ℕ) {X Y lN lT : Array ℕ} (tv : ℕ → ℕ → ℕ → ℕ) (hN : Inc c.N) (hY : Inc Y) (cN : Cells X c.N lN) (cT : Cells X Y lT) {i j t : ℕ}
    (hi : i < X.size) (hj : j ≤ i) (ht : t ≤ 1024) : Gt c o Y tv t (xc X i) (xc X j) ≤ (((mkRows c.N Y X lN lT (c.mkK o) tv i)[j]!)[t]! : ℕ) := by
  unfold mkRows
  dsimp only
  rw [map_range_get _ (by omega), map_range_get _ (by omega)]
  obtain ⟨n1, n2, n3⟩ := cN.node i hi; obtain ⟨n1', n2', n3'⟩ := cN.node j (by omega)
  obtain ⟨t1, t2, t3⟩ := cT.node i hi; obtain ⟨t1', t2', t3'⟩ := cT.node j (by omega)
  have mN := cN.mono i hi j hj; have mT := cT.mono i hi j hj
  generalize lN[i]! = k at *; generalize lN[j]! = l at *; generalize lT[i]! = k' at *; generalize lT[j]! = l' at *
  obtain ⟨a1, a2, a3⟩ := at_node hN n1 n2 n3; obtain ⟨b1, b2, b3⟩ := at_node hN n1' n2' n3'
  obtain ⟨c1, c2, c3⟩ := at_node hY t1 t2 t3; obtain ⟨d1, d2, d3⟩ := at_node hY t1' t2' t3'
  rw [map_range_get _ (by omega : l < k + 2), map_range_get _ (by omega : l + 1 < k + 2), map_range_get _ (by omega : l' < k' + 2), map_range_get _ (by omega : l' + 1 < k' + 2)]
  have A := two_step (v := kv c o t) a3 b3
    (by have := rowI_ge (c.mkK o)[pid k l]! (c.mkK o)[pid (k + 1) l]! a1 a2 ht; rwa [mkK_kv c o t (by omega) (by omega), mkK_kv c o t (by omega) (by omega)] at this)
    (by have := rowI_ge (c.mkK o)[pid k (l + 1)]! (c.mkK o)[pid (k + 1) (l + 1)]! a1 a2 ht; rwa [mkK_kv c o t (by omega) (by omega), mkK_kv c o t (by omega) (by omega)] at this)
    (rowI_ge _ _ b1 b2 ht)
  have B := two_step (v := tvv tv t) c3 d3 (rowT_ge tv k' l' c1 c2 ht) (rowT_ge tv k' (l' + 1) c1 c2 ht) (rowI_ge _ _ d1 d2 ht)
  unfold Gt xc
  refine (add_le_add A (div_le_div_of_nonneg_right B (by norm_num : (0 : ℝ) ≤ 2))).trans ?_
  generalize (rowI (Y[l' + 1]! - Y[l']!) (cl X j - Y[l']!) (rowT tv (Y[k' + 1]! - Y[k']!) (cl X i - Y[k']!) k' l') (rowT tv (Y[k' + 1]! - Y[k']!) (cl X i - Y[k']!) k' (l' + 1)))[t]! = s
  have : (s : ℝ) ≤ 2 * ((s + 1) / 2 : ℕ) := by exact_mod_cast (by omega : s ≤ 2 * ((s + 1) / 2))
  push_cast at this ⊢; linarith

theorem Gt_comm (c : Cer) (o : ℕ) {Y : Array ℕ} (tv : ℕ → ℕ → ℕ → ℕ) (hN : Inc c.N) (hY : Inc Y) (t : ℕ) (x y : ℝ) : Gt c o Y tv t x y = Gt c o Y tv t y x := by
  unfold Gt; rw [pl2_swap hN.ord.1 hN.ord.2 _ (kv_comm c o t) x y, pl2_swap hY.ord.1 hY.ord.2 _ (tvv_comm tv t) x y]
/-- **the table `F`** -/
theorem F_ge (c : Cer) (o : ℕ) {X Y lN lT : Array ℕ} (tv : ℕ → ℕ → ℕ → ℕ) (hN : Inc c.N) (hY : Inc Y) (cN : Cells X c.N lN) (cT : Cells X Y lT) {i j t : ℕ}
    (hi : i < X.size) (hj : j < X.size) (ht : t ≤ 1024) : Gt c o Y tv t (xc X i) (xc X j) ≤ (((tri X.size (mkRows c.N Y X lN lT (c.mkK o) tv))[pid i j]!)[t]! : ℕ) := by
  have s : ∀ i < X.size, (mkRows c.N Y X lN lT (c.mkK o) tv i).size = i + 1 := fun i _ => by unfold mkRows; simp
  rcases le_total j i with h | h
  · rw [tri_pid s hi h]; exact rows_ge c o tv hN hY cN cT hi h ht
  · rw [pid_comm, tri_pid s hj h, Gt_comm c o tv hN hY]; exact rows_ge c o tv hN hY cN cT hj h ht

/-- the block maxima -/
theorem mx_ge (r : Array ℕ) : ∀ (k t z : ℕ), z ≤ mx r k t z ∧ ∀ i, t ≤ i → i < t + k → r[i]! ≤ mx r k t z
  | 0, t, z => ⟨le_rfl, fun i h1 h2 => by omega⟩
  | k + 1, t, z => by
    obtain ⟨a, b⟩ := mx_ge r k (t + 1) (max z r[t]!)
    refine ⟨(le_max_left _ _).trans a, fun i h1 h2 => ?_⟩
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact (le_max_right _ _).trans a
    · exact b i e (by omega)
theorem G_ge {m : ℕ} (F : Array (Array ℕ)) {i j t : ℕ} (hi : i < m) (hj : j < m) (ht : t < 1024) :
    (F[pid i j]!)[t]! ≤ ((tri m fun i => (Array.range (i + 1)).map fun j => blk F[pid i j]!)[pid i j]!)[t / 16]! := by
  have key : ∀ i j, i < m → j ≤ i → (F[pid i j]!)[t]! ≤ ((tri m fun i => (Array.range (i + 1)).map fun j => blk F[pid i j]!)[pid i j]!)[t / 16]! := fun i j hi hj => by
    rw [tri_pid (fun i _ => by simp) hi hj, map_range_get _ (by omega), blk, map_range_get _ (by omega)]
    exact (mx_ge _ 16 (16 * (t / 16)) 0).2 t (by omega) (by omega)
  rcases le_total j i with h | h
  · exact key i j hi h
  · rw [pid_comm]; exact key j i hj h
end SigmaFifteen.Tri.K
