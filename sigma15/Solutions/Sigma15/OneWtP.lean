import Solutions.Sigma15.OneWtP4
/-!
# Weights, part 5: the trees and the constant (`mkTree_ok`, `mkTreeM_ok`, `mkC_ok`, `W0_ok`)
-/
set_option autoImplicit false
open MeasureTheory SigmaFourteen Finset
namespace SigmaFifteen.One
open SigmaFifteen SigmaFifteen.OneArc
noncomputable section

/-! ### Arrays -/
theorem get_ofFn {α : Type*} [Inhabited α] {n : ℕ} (f : Fin n → α) {q : ℕ} (h : q < n) : (Array.ofFn f)[q]! = f ⟨q, h⟩ := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp
theorem get_mapIdx {α β : Type*} [Inhabited α] [Inhabited β] (A : Array α) (f : ℕ → α → β) {q : ℕ} (h : q < A.size) : (A.mapIdx f)[q]! = f q A[q]! := by
  rw [getElem!_pos _ _ (by simpa using h), getElem!_pos A q h]; simp
theorem get_push_lt {α : Type*} [Inhabited α] (A : Array α) (x : α) {q : ℕ} (h : q < A.size) : (A.push x)[q]! = A[q]! := by
  rw [getElem!_pos _ _ (by simp; omega), getElem!_pos A q h, Array.getElem_push_lt]
theorem get_push_eq {α : Type*} [Inhabited α] (A : Array α) (x : α) : (A.push x)[A.size]! = x := by
  rw [getElem!_pos _ _ (by simp)]; simp
theorem get_reverse {α : Type*} [Inhabited α] (A : Array α) {q : ℕ} (h : q < A.size) : A.reverse[q]! = A[A.size - 1 - q]! := by
  rw [getElem!_pos _ _ (by simpa using h), getElem!_pos A _ (by omega)]; simp
/-- pieces of one length, one after the other -/
theorem pieces {α : Type*} [Inhabited α] (F : ℕ → Array α) (N : ℕ) (hF : ∀ a, (F a).size = N) : ∀ n, ((List.range n).foldl (fun A a => A ++ F a) #[]).size = n * N ∧
    ∀ a < n, ∀ q < N, ((List.range n).foldl (fun A a => A ++ F a) #[])[a * N + q]! = (F a)[q]!
  | 0 => by simp
  | n + 1 => by
    obtain ⟨h1, h2⟩ := pieces F N hF n
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl (fun A a => A ++ F a) #[] = A at *
    refine ⟨by rw [Array.size_append, h1, hF]; ring, fun a ha q hq => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | rfl
    · have : a * N + q < A.size := by
        rw [h1]; calc a * N + q < a * N + N := by omega
          _ = (a + 1) * N := by ring
          _ ≤ n * N := Nat.mul_le_mul_right _ h
      rw [← h2 a h q hq, getElem!_pos _ _ (by rw [Array.size_append]; omega), getElem!_pos A _ this, Array.getElem_append_left]
    · rw [getElem!_pos _ _ (by rw [Array.size_append, h1, hF]; omega), getElem!_pos (F a) q (by rw [hF]; exact hq), Array.getElem_append_right (by omega)]
      congr 1; omega
theorem foldl_tasks {α : Type*} (F : ℕ → Array α) (n : ℕ) :
    ((List.range n).map fun a => Task.spawn fun _ => F a).foldl (fun A t => A ++ t.get) #[] = (List.range n).foldl (fun A a => A ++ F a) #[] := by
  rw [List.foldl_map]; rfl
theorem idx_div {m i j : ℕ} (h : j < m) : (i * m + j) / m = i ∧ (i * m + j) % m = j := by
  have : 0 < m := by omega
  constructor
  · rw [mul_comm, Nat.mul_add_div this, Nat.div_eq_of_lt h, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
theorem idx_lt {m n i j : ℕ} (hi : i < n) (hj : j < m) : i * m + j < n * m := by
  calc i * m + j < i * m + m := by omega
    _ = (i + 1) * m := by ring
    _ ≤ n * m := Nat.mul_le_mul_right _ hi

/-! ### The tree -/
/-- the weights of a level are exact -/
def Lev (s k : ℕ) (A : Array Wt) : Prop := A.size = 16 * 2 ^ k * (4 * 2 ^ k) ∧ ∀ i < 16 * 2 ^ k, ∀ j < 4 * 2 ^ k, HasW (bx s k i j) uD A[i * (4 * 2 ^ k) + j]!
theorem bx_four {s k : ℕ} (hk : s + (k + 1) ≤ Dm) {i j : ℕ} {a b c d : Wt} (h1 : HasW (bx s (k + 1) (2 * i) (2 * j)) uD a) (h2 : HasW (bx s (k + 1) (2 * i) (2 * j + 1)) uD b)
    (h3 : HasW (bx s (k + 1) (2 * i + 1) (2 * j)) uD c) (h4 : HasW (bx s (k + 1) (2 * i + 1) (2 * j + 1)) uD d) : HasW (bx s k i j) uD ((a.add b).add (c.add d)) := by
  have e1 : 2 ^ (Dm - k) = 2 ^ (Dm - (k + 1)) + 2 ^ (Dm - (k + 1)) := by rw [← two_pow]; congr 1; omega
  have e2 : 2 ^ (Dm - s - k) = 2 ^ (Dm - s - (k + 1)) + 2 ^ (Dm - s - (k + 1)) := by rw [← two_pow]; congr 1; omega
  rw [bx_eq (by omega)] at h1 h2 h3 h4 ⊢
  have i1 : i * 2 ^ (Dm - k) = 2 * i * 2 ^ (Dm - (k + 1)) := by rw [e1]; ring
  have i2 : (2 * i + 1) * 2 ^ (Dm - (k + 1)) = 2 * i * 2 ^ (Dm - (k + 1)) + 2 ^ (Dm - (k + 1)) := by ring
  have j1 : colJ s k j = colJ s (k + 1) (2 * j) := by unfold colJ; rw [e2]; ring
  have j2 : colJ s (k + 1) (2 * j + 1) = colJ s (k + 1) (2 * j) + 2 ^ (Dm - s - (k + 1)) := (colJ_succ _ _ _).symm
  rw [i2] at h3 h4; rw [j2] at h2 h4
  rw [i1, j1, e1, e2]
  exact HasW.four uD_ok h1 h2 h3 h4

theorem levels_ok (s : ℕ) : ∀ (k : ℕ) (A : Array Wt) (T : Array (Array Node)), s + k ≤ Dm → Lev s k A →
    (levels s k A T).size = T.size + k + 1 ∧ (∀ t < T.size, (levels s k A T)[t]! = T[t]!) ∧
    ∀ k' ≤ k, ∀ i < 16 * 2 ^ k', ∀ j < 4 * 2 ^ k', NodeGood ((levels s k A T)[T.size + (k - k')]!)[i * (4 * 2 ^ k') + j]! (bx s k' i j) uD
  | 0, A, T, hk, hA => by
    unfold levels
    refine ⟨by simp, fun t ht => get_push_lt _ _ ht, fun k' hk' i hi j hj => ?_⟩
    obtain rfl : k' = 0 := by omega
    rw [Nat.sub_self, add_zero, get_push_eq, get_mapIdx _ _ (by rw [hA.1]; exact idx_lt hi hj)]
    have := idx_div (i := i) hj
    simp only [pow_zero, mul_one] at this ⊢
    rw [this.1, this.2]
    exact mkNode_good hk hi hj (by simpa using hA.2 i hi j hj)
  | k + 1, A, T, hk, hA => by
    unfold levels; dsimp only
    have hB : Lev s k (Array.ofFn (n := 64 * 4 ^ k) fun q =>
      ((A[2 * (q.val / (4 * 2 ^ (k + 1) / 2)) * (4 * 2 ^ (k + 1)) + 2 * (q.val % (4 * 2 ^ (k + 1) / 2))]!).add (A[2 * (q.val / (4 * 2 ^ (k + 1) / 2)) * (4 * 2 ^ (k + 1)) + 2 * (q.val % (4 * 2 ^ (k + 1) / 2)) + 1]!)).add
        ((A[(2 * (q.val / (4 * 2 ^ (k + 1) / 2)) + 1) * (4 * 2 ^ (k + 1)) + 2 * (q.val % (4 * 2 ^ (k + 1) / 2))]!).add (A[(2 * (q.val / (4 * 2 ^ (k + 1) / 2)) + 1) * (4 * 2 ^ (k + 1)) + 2 * (q.val % (4 * 2 ^ (k + 1) / 2)) + 1]!))) := by
      have e : 64 * 4 ^ k = 16 * 2 ^ k * (4 * 2 ^ k) := by rw [show 4 = 2 * 2 by rfl, mul_pow]; ring
      have m2 : 4 * 2 ^ (k + 1) / 2 = 4 * 2 ^ k := by rw [pow_succ]; omega
      have p : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      refine ⟨by rw [Array.size_ofFn, e], fun i hi j hj => ?_⟩
      rw [get_ofFn _ (by rw [e]; exact idx_lt hi hj)]
      dsimp only
      rw [m2, (idx_div hj).1, (idx_div hj).2]
      simp only [add_assoc]
      exact bx_four hk (hA.2 _ (by omega) _ (by omega)) (hA.2 _ (by omega) _ (by omega)) (hA.2 _ (by omega) _ (by omega)) (hA.2 _ (by omega) _ (by omega))
    obtain ⟨h1, h2, h3⟩ := levels_ok s k _ (T.push (A.mapIdx fun q w => mkNode s (k + 1) (q / (4 * 2 ^ (k + 1))) (q % (4 * 2 ^ (k + 1))) w)) (by omega) hB
    rw [Array.size_push] at h1 h2 h3
    refine ⟨by rw [h1]; omega, fun t ht => by rw [h2 t (by omega), get_push_lt _ _ ht], fun k' hk' i hi j hj => ?_⟩
    rcases Nat.lt_or_ge k k' with h | h
    · obtain rfl : k' = k + 1 := by omega
      rw [Nat.sub_self, add_zero, h2 _ (by omega), get_push_eq, get_mapIdx _ _ (by rw [hA.1]; exact idx_lt hi hj), (idx_div hj).1, (idx_div hj).2]
      exact mkNode_good hk hi hj (hA.2 i hi j hj)
    · have := h3 k' h i hi j hj
      rwa [show T.size + 1 + (k - k') = T.size + (k + 1 - k') by omega] at this

theorem leaves_ok {s lev : ℕ} (h : s + lev + 5 ≤ Dm) : Lev s lev (leaves s lev) := by
  unfold leaves; dsimp only; rw [foldl_tasks]
  have e : 4 * 4 ^ lev = 2 ^ lev * (4 * 2 ^ lev) := by rw [show 4 = 2 * 2 by rfl, mul_pow]; ring
  obtain ⟨h1, h2⟩ := pieces (fun a => Array.ofFn (n := 4 * 4 ^ lev) fun q =>
    wtU (Dm - 5 - lev) (Dm - 5 - s - lev) ((a * 2 ^ lev + q.val / (4 * 2 ^ lev)) * 2 ^ (Dm - 5 - lev)) (colJ s lev (q.val % (4 * 2 ^ lev)) / 32)) (4 * 4 ^ lev) (fun a => by simp) 16
  refine ⟨by rw [h1, e]; ring, fun i hi j hj => ?_⟩
  have p : 0 < 2 ^ lev := by positivity
  have a1 : i / 2 ^ lev < 16 := (Nat.div_lt_iff_lt_mul p).2 hi
  have a2 : i % 2 ^ lev < 2 ^ lev := Nat.mod_lt _ p
  have a3 : i / 2 ^ lev * 2 ^ lev + i % 2 ^ lev = i := Nat.div_add_mod' _ _
  have a4 : i * (4 * 2 ^ lev) + j = i / 2 ^ lev * (4 * 4 ^ lev) + (i % 2 ^ lev * (4 * 2 ^ lev) + j) := by
    conv_lhs => rw [← a3]
    rw [e]; ring
  have a5 : i % 2 ^ lev * (4 * 2 ^ lev) + j < 4 * 4 ^ lev := by rw [e]; exact idx_lt a2 hj
  rw [a4, h2 _ a1 _ a5, get_ofFn _ a5]
  dsimp only
  rw [(idx_div hj).1, (idx_div hj).2, a3, bx_eq (by omega)]
  have p5 : ∀ x, 5 ≤ x → 2 ^ x = 32 * 2 ^ (x - 5) := fun x hx => by rw [show 32 = 2 ^ 5 by rfl, ← pow_add]; congr 1; omega
  have d1 : i * 2 ^ (Dm - lev) = 32 * (i * 2 ^ (Dm - 5 - lev)) := by rw [p5 _ (by omega), show Dm - lev - 5 = Dm - 5 - lev by omega]; ring
  have d2 : 2 ^ (Dm - lev) = 32 * 2 ^ (Dm - 5 - lev) := by rw [p5 _ (by omega), show Dm - lev - 5 = Dm - 5 - lev by omega]
  have d3 : 2 ^ (Dm - s - lev) = 32 * 2 ^ (Dm - 5 - s - lev) := by rw [p5 _ (by omega), show Dm - s - lev - 5 = Dm - 5 - s - lev by omega]
  have d4 : colJ s lev j = 32 * (colJ s lev j / 32) := by
    refine (Nat.mul_div_cancel' ?_).symm
    unfold colJ
    refine Dvd.dvd.add (Nat.dvd_sub ?_ ?_) ?_
    · rw [p5 Dm (by omega)]; exact ⟨4 * 2 ^ (Dm - 5), by ring⟩
    · rw [p5 (Dm - s) (by omega)]; exact ⟨4 * 2 ^ (Dm - s - 5), by ring⟩
    · rw [d3]; exact ⟨j * 2 ^ (Dm - 5 - s - lev), by ring⟩
  have := wtU_ok (Dm - 5 - lev) (Dm - 5 - s - lev) (i * 2 ^ (Dm - 5 - lev)) (colJ s lev j / 32) (by omega)
  rwa [← d1, ← d2, ← d3, ← d4] at this

/-- **The trees of boxes are right.** -/
theorem mkTree_ok {s lev : ℕ} (h : s + lev + 5 ≤ Dm) : TreeOK (mkTree s lev) s lev uD where
  ok k hk i hi j hj := by
    obtain ⟨h1, -, h3⟩ := levels_ok s lev (leaves s lev) #[] (by omega) (leaves_ok h)
    have := h3 k hk i hi j hj
    simp only [List.size_toArray, List.length_nil, zero_add] at h1 this
    have e : (mkTree s lev).node k (4 * 2 ^ k) i j = ((levels s lev (leaves s lev) #[])[lev - k]!)[i * (4 * 2 ^ k) + j]! := by
      unfold Tree.node mkTree; rw [get_reverse _ (by omega), h1, show lev + 1 - 1 - k = lev - k by omega]
    dsimp only; rw [e]; exact this

/-! ### `M` -/
def LevM (k : ℕ) (A : Array Wm) : Prop := A.size = 16 * 2 ^ k ∧ ∀ i < 16 * 2 ^ k, HasM (bxM k i) vD A[i]!
theorem bxM_two {k : ℕ} (hk : k + 1 ≤ Dm) {i : ℕ} {a b : Wm} (h1 : HasM (bxM (k + 1) (2 * i)) vD a) (h2 : HasM (bxM (k + 1) (2 * i + 1)) vD b) : HasM (bxM k i) vD (a.add b) := by
  have e1 : 2 ^ (Dm - k) = 2 ^ (Dm - (k + 1)) + 2 ^ (Dm - (k + 1)) := by rw [← two_pow]; congr 1; omega
  rw [bxM_eq (by omega)] at h1 h2 ⊢
  rw [show (2 * i + 1) * 2 ^ (Dm - (k + 1)) = 2 * i * 2 ^ (Dm - (k + 1)) + 2 ^ (Dm - (k + 1)) by ring] at h2
  rw [show i * 2 ^ (Dm - k) = 2 * i * 2 ^ (Dm - (k + 1)) by rw [e1]; ring, e1]
  exact h1.addi vD_ok h2
theorem levelsM_ok : ∀ (k : ℕ) (A : Array Wm) (T : Array (Array MNode)), k ≤ Dm → LevM k A →
    (levelsM k A T).size = T.size + k + 1 ∧ (∀ t < T.size, (levelsM k A T)[t]! = T[t]!) ∧
    (∀ k' ≤ k, ((levelsM k A T)[T.size + (k - k')]!).size = 16 * 2 ^ k') ∧
    ∀ k' ≤ k, ∀ i < 16 * 2 ^ k', MNodeGood ((levelsM k A T)[T.size + (k - k')]!)[i]! (bxM k' i) vD
  | 0, A, T, hk, hA => by
    unfold levelsM
    refine ⟨by simp, fun t ht => get_push_lt _ _ ht, fun k' hk' => ?_, fun k' hk' i hi => ?_⟩
    · obtain rfl : k' = 0 := by omega
      rw [Nat.sub_self, add_zero, get_push_eq, Array.size_mapIdx, hA.1]
    · obtain rfl : k' = 0 := by omega
      rw [Nat.sub_self, add_zero, get_push_eq, get_mapIdx _ _ (by rw [hA.1]; exact hi)]
      exact mkMNode_good hk hi (hA.2 i hi)
  | k + 1, A, T, hk, hA => by
    unfold levelsM
    have p : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hB : LevM k (Array.ofFn (n := 16 * 2 ^ k) fun q => (A[2 * q.val]!).add A[2 * q.val + 1]!) := by
      refine ⟨by simp, fun i hi => ?_⟩
      rw [get_ofFn _ hi]
      exact bxM_two hk (hA.2 _ (by omega)) (hA.2 _ (by omega))
    obtain ⟨h1, h2, h4, h3⟩ := levelsM_ok k _ (T.push (A.mapIdx fun q w => mkMNode (k + 1) q w)) (by omega) hB
    rw [Array.size_push] at h1 h2 h3 h4
    refine ⟨by rw [h1]; omega, fun t ht => by rw [h2 t (by omega), get_push_lt _ _ ht], fun k' hk' => ?_, fun k' hk' i hi => ?_⟩
    · rcases Nat.lt_or_ge k k' with h | h
      · obtain rfl : k' = k + 1 := by omega
        rw [Nat.sub_self, add_zero, h2 _ (by omega), get_push_eq, Array.size_mapIdx, hA.1]
      · have := h4 k' h
        rwa [show T.size + 1 + (k - k') = T.size + (k + 1 - k') by omega] at this
    · rcases Nat.lt_or_ge k k' with h | h
      · obtain rfl : k' = k + 1 := by omega
        rw [Nat.sub_self, add_zero, h2 _ (by omega), get_push_eq, get_mapIdx _ _ (by rw [hA.1]; exact hi)]
        exact mkMNode_good hk hi (hA.2 i hi)
      · have := h3 k' h i hi
        rwa [show T.size + 1 + (k - k') = T.size + (k + 1 - k') by omega] at this

theorem col_ok (d i : ℕ) : ∀ n, HasM (Rc i 0 (2 ^ d) (n * 2 ^ d)) vD ((List.range n).foldl (fun s j => s.add (wtM d i (j * 2 ^ d))) ⟨0, 0⟩)
  | 0 => by simp only [List.range_zero, List.foldl_nil]; exact zeroM_ok fun _ _ _ j' _ h => by omega
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, add_mul, one_mul]
    refine (col_ok d i n).addj vD_ok ?_
    rw [zero_add]; exact wtM_ok d i _
theorem leavesM_ok {lev : ℕ} (h : lev ≤ Dm) : LevM lev (leavesM lev) := by
  unfold leavesM; dsimp only; rw [foldl_tasks]
  obtain ⟨h1, h2⟩ := pieces (α := Wm) (fun a => Array.ofFn (n := 2 ^ lev) fun q =>
    (List.range (4 * 2 ^ lev)).foldl (fun (s : Wm) j => s.add (wtM (Dm - lev) ((a * 2 ^ lev + q.val) * 2 ^ (Dm - lev)) (j * 2 ^ (Dm - lev)))) ⟨0, 0⟩) (2 ^ lev) (fun a => by simp) 16
  refine ⟨h1, fun i hi => ?_⟩
  have p : 0 < 2 ^ lev := by positivity
  have a1 : i / 2 ^ lev < 16 := (Nat.div_lt_iff_lt_mul p).2 hi
  have a2 : i % 2 ^ lev < 2 ^ lev := Nat.mod_lt _ p
  have a3 : i / 2 ^ lev * 2 ^ lev + i % 2 ^ lev = i := Nat.div_add_mod' _ _
  have := h2 _ a1 _ a2
  rw [a3, get_ofFn _ a2] at this
  dsimp only at this
  rw [this, a3, bxM_eq h]
  have e : 4 * 2 ^ Dm = 4 * 2 ^ lev * 2 ^ (Dm - lev) := by rw [mul_assoc, ← pow_add]; congr 2; omega
  rw [e]; exact col_ok _ _ _

/-- **The tree of directions is right.** -/
theorem mkTreeM_ok {lev : ℕ} (h : lev ≤ Dm) : TreeMOK (levelsM lev (leavesM lev) #[]).reverse lev vD where
  ok k hk i hi := by
    obtain ⟨h1, -, -, h3⟩ := levelsM_ok lev (leavesM lev) #[] h (leavesM_ok h)
    have := h3 k hk i hi
    simp only [List.size_toArray, List.length_nil, zero_add] at h1 this
    dsimp only
    rw [get_reverse _ (by omega), h1, show lev + 1 - 1 - k = lev - k by omega]; exact this

/-! ### Sums -/
theorem sum_i {f : PQ → ℝ} (hf : ∀ a b c d, IntegrableOn f (Rc a b c d)) (i z z' j : ℕ) : ∀ n, ∫ y in Rc i j (n * z) z', f y = ∑ a ∈ range n, ∫ y in Rc (i + a * z) j z z', f y
  | 0 => by
    have : Rc i j (0 * z) z' = ∅ := by
      ext y; simp only [Set.mem_empty_iff_false, iff_false]; intro h
      have := atom_mem h; omega
    rw [this]; simp
  | n + 1 => by rw [sum_range_succ, ← sum_i hf i z z' j n, add_mul, one_mul, split_i _ _ _ _ _ (hf _ _ _ _)]
theorem sum_j {f : PQ → ℝ} (hf : ∀ a b c d, IntegrableOn f (Rc a b c d)) (i z z' j : ℕ) : ∀ n, ∫ y in Rc i j z (n * z'), f y = ∑ a ∈ range n, ∫ y in Rc i (j + a * z') z z', f y
  | 0 => by
    have : Rc i j z (0 * z') = ∅ := by
      ext y; simp only [Set.mem_empty_iff_false, iff_false]; intro h
      have := atom_mem h; omega
    rw [this]; simp
  | n + 1 => by rw [sum_range_succ, ← sum_j hf i z z' j n, add_mul, one_mul, split_j _ _ _ _ _ (hf _ _ _ _)]
theorem list_fold {α : Type*} (f : α → ℕ) : ∀ (l : List α) (a : ℕ), l.foldl (fun s x => s + f x) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, list_fold f l, List.map_cons, List.sum_cons, add_assoc]
theorem range_fold (f : ℕ → ℕ) (n : ℕ) : (List.range n).foldl (fun s x => s + f x) 0 = ∑ a ∈ range n, f a := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, sum_range_succ]
theorem array_fold {α : Type*} [Inhabited α] (f : α → ℕ) (A : Array α) : A.foldl (fun s x => s + f x) 0 = ∑ a ∈ range A.size, f A[a]! := by
  have : A.toList = (List.range A.size).map fun a => A[a]! := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have h1' : i < A.size := by simpa using h1
    rw [List.getElem_map, List.getElem_range, getElem!_pos A i h1', Array.getElem_toList]
  rw [← Array.foldl_toList, this, List.foldl_map, range_fold (fun a => f A[a]!)]
theorem sum_div4 {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M) : ∀ n, ∑ a ∈ range (n * 4), g (a / 4) (a % 4) = ∑ i ∈ range n, ∑ j ∈ range 4, g i j
  | 0 => by simp
  | n + 1 => by
    rw [add_mul, one_mul, sum_range_add, sum_div4 g n, sum_range_succ _ n]
    refine congrArg (HAdd.hAdd (∑ i ∈ range n, ∑ j ∈ range 4, g i j)) (Finset.sum_congr rfl fun j hj => ?_)
    have := mem_range.1 hj
    rw [show (n * 4 + j) / 4 = n by omega, show (n * 4 + j) % 4 = j by omega]

/-- the sum of the weights of the roots of `M`, as in `mkEnv` -/
theorem W0_ok {lev : ℕ} (h : lev ≤ Dm) : (((levelsM lev (leavesM lev) #[]).reverse[0]!.foldl (fun s n => s + n.W) 0 : ℕ) : ℝ) / 2 ^ 50 ≤ ∫ y in HB, vD y := by
  obtain ⟨h1, -, h4, -⟩ := levelsM_ok lev (leavesM lev) #[] h (leavesM_ok h)
  have h4 := h4 0 (Nat.zero_le _)
  simp only [List.size_toArray, List.length_nil, zero_add, Nat.sub_zero, pow_zero, mul_one] at h1 h4
  have T := (mkTreeM_ok h).ok 0 (Nat.zero_le _)
  have e : (levelsM lev (leavesM lev) #[]).reverse[0]! = (levelsM lev (leavesM lev) #[])[lev]! := by
    rw [get_reverse _ (by omega), h1]; congr 1
  rw [array_fold, HB_eq, sum_i (fun a b c d => int_u vD_ok a b c d), e, h4, Nat.cast_sum, sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := mem_range.1 hi
  have T := T i (by simpa using hi')
  rw [e] at T; dsimp only at T
  rw [bxM_eq (Nat.zero_le _), Nat.sub_zero] at T
  rw [zero_add]
  by_cases h0 : ((levelsM lev (leavesM lev) #[])[lev]!)[i]!.W = 0
  · rw [h0]; simpa using integral_nonneg fun y => vD_ok.nn y
  · exact (T h0).2.2.1

/-- **The constant.** -/
theorem mkC_ok {e : ℕ} (h : e ≤ Dm) : (mkC e : ℝ) / 2 ^ 40 ≤ ∫ y in HB, tD e y := by
  have I := fun a b c d => int_u (tD_ok e) a b c d
  have key : ∀ i j, ∫ y in Rc (i * 2 ^ Dm) (j * 2 ^ Dm) (2 ^ Dm) (2 ^ Dm), tD e y = wtC e (Dm - e) (i * 2 ^ Dm) (j * 2 ^ Dm) / k0 := by
    intro i j
    have p : 2 ^ Dm = 2 ^ e * 2 ^ (Dm - e) := by rw [← pow_add]; congr 1; omega
    have p' : ∀ x, x * 2 ^ Dm = 2 ^ e * (x * 2 ^ (Dm - e)) := fun x => by rw [p]; ring
    have := wtC_ok e (Dm - e) (i * 2 ^ (Dm - e)) (j * 2 ^ (Dm - e))
    rwa [← p', ← p', show Dm - e + e = Dm by omega] at this
  rw [HB_eq, sum_i I]
  simp only [sum_j I, zero_add, key]
  unfold mkC; dsimp only
  rw [List.foldl_map]
  show ((((List.range 64).foldl (fun s a => s + wtC e (Dm - e) (a / 4 * 2 ^ Dm) (a % 4 * 2 ^ Dm)) 0) * 2 ^ 40 / (96 * 2 ^ (36 + 3 * Dm)) : ℕ) : ℝ) / 2 ^ 40 ≤ _
  rw [range_fold, sum_div4 (fun i j => wtC e (Dm - e) (i * 2 ^ Dm) (j * 2 ^ Dm)) 16]
  simp only [← sum_div, ← Nat.cast_sum]
  generalize (∑ i ∈ range 16, ∑ j ∈ range 4, wtC e (Dm - e) (i * 2 ^ Dm) (j * 2 ^ Dm)) = S
  rw [div_le_iff₀ (by positivity)]
  refine (div_bd _ _ (by positivity)).1.trans (le_of_eq ?_)
  rw [k0, show 36 + 3 * Dm = 36 + (Dm + Dm + Dm) by ring]; push_cast; simp only [pow_add]; field_simp; ring
end
end SigmaFifteen.One
