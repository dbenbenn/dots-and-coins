import Solutions.Sigma15.TriB4
/-! # Triangles: the tree and the run -/
set_option autoImplicit false
namespace SigmaFifteen.Tri
open Real SigmaFourteen

/-- all triangles of a box satisfy `Φ` -/
def Dat.Neg (D : Dat) (Φ : ℝ → ℝ → ℝ → Prop) (I J K : Iv) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < D.at K.i (K.pl u) → D.at K.i (K.pl u) ≤ D.at J.i (J.pl t) → D.at J.i (J.pl t) ≤ D.at I.i (I.pl s) →
    D.at I.i (I.pl s) ≤ D.at J.i (J.pl t) + D.at K.i (K.pl u) → Φ (D.at I.i (I.pl s)) (D.at J.i (J.pl t)) (D.at K.i (K.pl u))
/-- three parts of cells in order -/
def Box (m : ℕ) (I J K : Iv) : Prop := I.good m ∧ J.good m ∧ K.good m ∧ J.i ≤ I.i ∧ K.i ≤ J.i

theorem Iv.kid_good {I : Iv} {m : ℕ} (h : I.good m) (hl : I.l < 12) {e : ℕ} (he : e < 2) : (I.kid e).good m := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, hl, ?_⟩
  change 2 * I.j + e < 2 ^ (I.l + 1)
  rw [pow_succ]; omega
theorem Iv.kid_pl (I : Iv) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : ∃ e : ℕ, e < 2 ∧ ∃ s' ∈ Set.Icc (0 : ℝ) 1, (I.kid e).pl s' = I.pl s := by
  have h : ∀ (e : ℕ), (I.kid e).pl (2 * s - e) = I.pl s := fun e => by
    unfold Iv.pl Iv.kid; dsimp only; push_cast; rw [pow_succ]; field_simp; ring
  rcases le_total s (1 / 2) with c | c
  · exact ⟨0, by norm_num, 2 * s - (0 : ℕ), ⟨by push_cast; linarith [hs.1], by push_cast; linarith⟩, h 0⟩
  · exact ⟨1, by norm_num, 2 * s - (1 : ℕ), ⟨by push_cast; linarith, by push_cast; linarith [hs.2]⟩, h 1⟩

theorem pick_mem : ∀ {l : List Cand} {c : Cand}, pick l = some c → c ∈ l
  | [], _, h => by simp [pick] at h
  | a :: l, c, h => by
    rw [pick] at h
    split at h
    · simp only [Option.some.injEq] at h; rw [h]; exact List.mem_cons_self
    · rename_i d e
      split_ifs at h
      · simp only [Option.some.injEq] at h; rw [← h]; exact List.mem_cons_of_mem _ (pick_mem e)
      · simp only [Option.some.injEq] at h; rw [h]; exact List.mem_cons_self

theorem mem_if {α : Type} {b : Bool} {x y : α} (h : y ∈ (if b = true then [x] else [])) : b = true ∧ y = x := by
  split_ifs at h with c
  · exact ⟨c, by simpa using h⟩
  · simp at h

theorem go_ok {D : Dat} {Φ : ℝ → ℝ → ℝ → Prop} (hb : ∀ I J K, Box D.m I J K → D.bnd I J K ≤ D.T → D.Neg Φ I J K) :
    ∀ (n : ℕ) (I J K : Iv) (s : ℕ), Box D.m I J K → (s ≤ D.T → D.Neg Φ I J K) → D.go n I J K s = true → D.Neg Φ I J K
  | 0, I, J, K, s, _, h, g => h (by simpa [Dat.go] using g)
  | n + 1, I, J, K, s, B, h, g => by
    rw [Dat.go] at g
    by_cases c : s ≤ D.T
    · exact h c
    rw [if_neg c] at g
    extract_lets w m f l1 l2 l3 at g
    split at g
    · exact absurd g (by simp)
    rename_i d e
    have hd := pick_mem e
    have ih : ∀ I J K, Box D.m I J K → D.go n I J K (D.bnd I J K) = true → D.Neg Φ I J K := fun I J K b => go_ok hb n I J K _ b (hb I J K b)
    rw [Bool.and_eq_true] at g
    obtain ⟨g1, g2⟩ := g
    obtain ⟨BI, BJ, BK, b1, b2⟩ := B
    have hf : ∀ I, f I = true → I.l < 12 := fun I h => by simp only [f, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    rw [List.mem_append, List.mem_append] at hd
    rcases hd with (hd | hd) | hd
    · obtain ⟨hl, rfl⟩ := mem_if hd
      have k0 := ih _ _ _ ⟨Iv.kid_good BI (hf _ hl) (e := 0) (by norm_num), BJ, BK, b1, b2⟩ g1
      have k1 := ih _ _ _ ⟨Iv.kid_good BI (hf _ hl) (e := 1) (by norm_num), BJ, BK, b1, b2⟩ g2
      intro s hs t ht u hu
      obtain ⟨e, he, s', hs', q⟩ := I.kid_pl hs
      rw [← q]
      interval_cases e
      exacts [k0 s' hs' t ht u hu, k1 s' hs' t ht u hu]
    · obtain ⟨hl, rfl⟩ := mem_if hd
      have k0 := ih _ _ _ ⟨BI, Iv.kid_good BJ (hf _ hl) (e := 0) (by norm_num), BK, b1, b2⟩ g1
      have k1 := ih _ _ _ ⟨BI, Iv.kid_good BJ (hf _ hl) (e := 1) (by norm_num), BK, b1, b2⟩ g2
      intro s hs t ht u hu
      obtain ⟨e, he, s', hs', q⟩ := J.kid_pl ht
      rw [← q]
      interval_cases e
      exacts [k0 s hs s' hs' u hu, k1 s hs s' hs' u hu]
    · obtain ⟨hl, rfl⟩ := mem_if hd
      have k0 := ih _ _ _ ⟨BI, BJ, Iv.kid_good BK (hf _ hl) (e := 0) (by norm_num), b1, b2⟩ g1
      have k1 := ih _ _ _ ⟨BI, BJ, Iv.kid_good BK (hf _ hl) (e := 1) (by norm_num), b1, b2⟩ g2
      intro s hs t ht u hu
      obtain ⟨e, he, s', hs', q⟩ := K.kid_pl hu
      rw [← q]
      interval_cases e
      exacts [k0 s hs t ht s' hs', k1 s hs t ht s' hs']

theorem tasks_all {α : Type} (l : List α) (f : α → Bool) (h : (l.map fun a => Task.spawn fun _ => f a).all Task.get = true) : ∀ a ∈ l, f a = true := fun a ha => by
  rw [List.all_eq_true] at h
  exact h _ (List.mem_map.2 ⟨a, ha, rfl⟩)

section
variable {D : Dat} {n : ℕ} {c : PartB.Cert} {C0 : ℝ} {S : ℝ → ℝ} {T : ℝ → ℝ → ℝ → ℝ} (H : D.OK n c C0 S T)
include H
theorem Dat.OK.x_mono {i j : ℕ} (h : i ≤ j) (hj : j < D.m) : D.x i ≤ D.x j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine (ih (by omega)).trans ?_
    unfold Dat.x; gcongr; exact_mod_cast (H.mono j hj).le
/-- the cell of a point -/
theorem Dat.OK.loc {x : ℝ} (h0 : 0 < x) (h1 : x ≤ D.x (D.m - 1)) : ∃ i : ℕ, i + 1 < D.m ∧ D.x i < x ∧ x ≤ D.x (i + 1) ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, x = D.at i s := by
  classical
  have e : ∃ k, x ≤ D.x k := ⟨_, h1⟩
  have hk := Nat.find_spec e
  have hm := fun k => Nat.find_min e (m := k)
  have hle := Nat.find_min' e h1
  have z0 : D.x 0 = 0 := by unfold Dat.x; rw [H.zero]; simp
  have := H.size
  rcases k : Nat.find e with _ | i
  · rw [k, z0] at hk; linarith
  · rw [k] at hk hm hle
    have a := not_le.1 (hm i (by omega))
    refine ⟨i, by omega, a, hk, (x - D.x i) / (D.x (i + 1) - D.x i), ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    unfold Dat.at
    have : D.x (i + 1) - D.x i ≠ 0 := by linarith
    field_simp; ring
theorem Dat.OK.loc_le {x y : ℝ} {i j : ℕ} (hi : i + 1 < D.m) (hj : j + 1 < D.m) (h : y ≤ x) (hx : x ≤ D.x (i + 1)) (hy : D.x j < y) : j ≤ i := by
  by_contra c
  have := H.x_mono (i := i + 1) (j := j) (by omega) (by omega)
  linarith
theorem Dat.OK.far {i j k : ℕ} {x y z : ℝ} (hx : D.x i ≤ x) (hy : y ≤ D.x (j + 1)) (hz : z ≤ D.x (k + 1)) (h : x ≤ y + z) : Nat.blt (D.X[j + 1]! + D.X[k + 1]!) D.X[i]! = false := by
  rw [nblt]
  have : D.x i ≤ D.x (j + 1) + D.x (k + 1) := by linarith
  unfold Dat.x at this
  rw [← add_div, div_le_div_iff_of_pos_right (by positivity)] at this
  exact_mod_cast this

theorem cell_ok (hT : D.T < 2 ^ 62) {i j k : ℕ} (hi : i + 1 < D.m) (hji : j ≤ i) (hkj : k ≤ j) {x y z : ℝ} (hx : D.x i ≤ x) (hy' : y ≤ D.x (j + 1)) (hz' : z ≤ D.x (k + 1)) {s t u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (ex : x = D.at i s) (ey : y = D.at j t) (ez : z = D.at k u) (h0 : 0 < z) (h1 : z ≤ y) (h2 : y ≤ x) (h3 : x ≤ y + z)
    (h : D.cell i j k = true) : Phi n c C0 S T x y z < 0 := by
  unfold Dat.cell at h
  rw [H.far hx hy' hz' h3, Bool.false_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact quick_ok H hi (by omega) (by omega) hji hkj hs ht hu ex ey ez h0 h1 h2 h3 h
  · have := go_ok (D := D) (Φ := fun x y z => Phi n c C0 S T x y z < 0) (fun I J K ⟨a, b, d, e, f⟩ g s hs t ht u hu q0 q1 q2 q3 =>
      bnd_ok H hT a b d e f hs ht hu rfl rfl rfl q0 q1 q2 q3 g) 36 ⟨i, 0, 0⟩ ⟨j, 0, 0⟩ ⟨k, 0, 0⟩ _
      ⟨good0 hi, good0 (by omega), good0 (by omega), hji, hkj⟩ (fun g s hs t ht u hu q0 q1 q2 q3 =>
        bnd_ok H hT (good0 hi) (good0 (by omega)) (good0 (by omega)) hji hkj hs ht hu rfl rfl rfl q0 q1 q2 q3 g) h s hs t ht u hu
    rw [pl0, pl0, pl0, ← ex, ← ey, ← ez] at this
    exact this h0 h1 h2 h3
omit H in
theorem run_cell {k0 i0 i1 : ℕ} (h : D.run k0 i0 i1 = true) {i j k : ℕ} (h0 : i0 ≤ i) (h1 : i < i1) (hj : j ≤ i) (hk : k0 ≤ k) (hkj : k ≤ j) : D.cell i j k = true := by
  unfold Dat.run at h
  dsimp only at h
  rw [List.all_eq_true] at h
  have a := h (Task.spawn fun _ => D.rowK k0 (i0 + (i - i0)) j) (List.mem_flatMap.2 ⟨i - i0, List.mem_range.2 (by omega), List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩⟩)
  have a : D.rowK k0 (i0 + (i - i0)) j = true := a
  unfold Dat.rowK at a
  rw [List.all_eq_true] at a
  have := a (k - k0) (List.mem_range.2 (by omega))
  rwa [Nat.add_sub_cancel' h0, Nat.add_sub_cancel' hk] at this
end
end SigmaFifteen.Tri
