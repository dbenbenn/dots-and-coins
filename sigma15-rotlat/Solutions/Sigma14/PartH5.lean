import Solutions.Sigma14.PartH4
/-!
# The twelve symmetries and the group table
-/
set_option autoImplicit false
namespace SigmaFourteen.PartH

/-- the table of the twelve symmetries: for the group `g` (rotation `g` for `g < 6`, reflection then rotation `g - 6` otherwise), nine
nibbles (positive parts of `2 L`, negative parts of `2 L`, the flag of a reflection), stride 36 -/
def GTc : ℕ := nat_lit 736490436735066825941309102198992972611454829290019507683980459892771409363103941866614482767533218495259928939867219348156325890

lemma f_rot {f : PQ → ℝ} (hf : Sym f) (n : ℕ) (y : PQ) : f (rotL^[n] y) = f y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ, Function.comp_apply, ih]; exact hf.rot y

lemma f_Lm {f : PQ → ℝ} (hf : Sym f) {c s σ : ℝ} (n : ℕ) (b : Bool)
    (h : ∀ x, Lm c s σ x = rotL^[n] (if b then refL x else x)) (x : PQ) (i j : ℤ) : f (Lm c s σ x + latPt i j) = f x := by
  rw [hf.lat, h, f_rot hf]
  cases b
  · rfl
  · exact hf.ref x

/-- what the nibbles of a group entry mean -/
def GRow (f : PQ → ℝ) (ge : ℕ) : Prop :=
  ∃ c s σ : ℝ, c ^ 2 + 3 * s ^ 2 = 1 ∧ σ ^ 2 = 1 ∧
    ((nib ge 0 : ℕ) : ℝ) - (nib ge 4 : ℕ) = 2 * c ∧
    ((nib ge 1 : ℕ) : ℝ) - (nib ge 5 : ℕ) = 2 * (-3 * σ * s) ∧
    ((nib ge 2 : ℕ) : ℝ) - (nib ge 6 : ℕ) = 2 * s ∧
    ((nib ge 3 : ℕ) : ℝ) - (nib ge 7 : ℕ) = 2 * (σ * c) ∧
    |c| + |-3 * σ * s| ≤ 2 ∧ |s| + |σ * c| ≤ 2 ∧
    (Nat.shiftRight ge 32 = 1 ↔ σ = -1) ∧
    (∀ x : PQ, ∀ i j : ℤ, f (Lm c s σ x + latPt i j) = f x) ∧
    nib ge 0 < 16 ∧ nib ge 1 < 16 ∧ nib ge 2 < 16 ∧ nib ge 3 < 16 ∧ nib ge 4 < 16 ∧ nib ge 5 < 16 ∧ nib ge 6 < 16 ∧ nib ge 7 < 16

theorem GT_rows {f : PQ → ℝ} (hf : Sym f) (g : ℕ) (hg : g < 12) :
    GRow f (Nat.land (Nat.shiftRight GTc (Nat.mul 36 g)) 68719476735) := by
  interval_cases g
  · have hge : Nat.land (Nat.shiftRight GTc (Nat.mul 36 0)) 68719476735 = 8194 := by decide +kernel
    rw [hge]
    have n0 : nib 8194 0 = 2 := by decide +kernel
    have n1 : nib 8194 1 = 0 := by decide +kernel
    have n2 : nib 8194 2 = 0 := by decide +kernel
    have n3 : nib 8194 3 = 2 := by decide +kernel
    have n4 : nib 8194 4 = 0 := by decide +kernel
    have n5 : nib 8194 5 = 0 := by decide +kernel
    have n6 : nib 8194 6 = 0 := by decide +kernel
    have n7 : nib 8194 7 = 0 := by decide +kernel
    have d : Nat.shiftRight 8194 32 = 0 := by decide +kernel
    refine ⟨(1 : ℝ), (0 : ℝ), 1, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [n0, n4] <;> norm_num
    · simp only [n1, n5] <;> norm_num
    · simp only [n2, n6] <;> norm_num
    · simp only [n3, n7] <;> norm_num
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · simp only [d] <;> norm_num
    · intro x i j
      refine f_Lm hf 0 false (fun x => ?_) x i j
      ext <;> simp [Lm, rotL, refL, Function.iterate_succ] <;> ring
    · simp only [n0, n1, n2, n3, n4, n5, n6, n7] <;> norm_num
  · have hge : Nat.land (Nat.shiftRight GTc (Nat.mul 36 1)) 68719476735 = 16781361 := by decide +kernel
    rw [hge]
    have n0 : nib 16781361 0 = 1 := by decide +kernel
    have n1 : nib 16781361 1 = 3 := by decide +kernel
    have n2 : nib 16781361 2 = 0 := by decide +kernel
    have n3 : nib 16781361 3 = 1 := by decide +kernel
    have n4 : nib 16781361 4 = 0 := by decide +kernel
    have n5 : nib 16781361 5 = 0 := by decide +kernel
    have n6 : nib 16781361 6 = 1 := by decide +kernel
    have n7 : nib 16781361 7 = 0 := by decide +kernel
    have d : Nat.shiftRight 16781361 32 = 0 := by decide +kernel
    refine ⟨(1/2 : ℝ), (-1/2 : ℝ), 1, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [n0, n4] <;> norm_num
    · simp only [n1, n5] <;> norm_num
    · simp only [n2, n6] <;> norm_num
    · simp only [n3, n7] <;> norm_num
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · simp only [d] <;> norm_num
    · intro x i j
      refine f_Lm hf 1 false (fun x => ?_) x i j
      ext <;> simp [Lm, rotL, refL, Function.iterate_succ] <;> ring
    · simp only [n0, n1, n2, n3, n4, n5, n6, n7] <;> norm_num
  · have hge : Nat.land (Nat.shiftRight GTc (Nat.mul 36 2)) 68719476735 = 285278256 := by decide +kernel
    rw [hge]
    have n0 : nib 285278256 0 = 0 := by decide +kernel
    have n1 : nib 285278256 1 = 3 := by decide +kernel
    have n2 : nib 285278256 2 = 0 := by decide +kernel
    have n3 : nib 285278256 3 = 0 := by decide +kernel
    have n4 : nib 285278256 4 = 1 := by decide +kernel
    have n5 : nib 285278256 5 = 0 := by decide +kernel
    have n6 : nib 285278256 6 = 1 := by decide +kernel
    have n7 : nib 285278256 7 = 1 := by decide +kernel
    have d : Nat.shiftRight 285278256 32 = 0 := by decide +kernel
    refine ⟨(-1/2 : ℝ), (-1/2 : ℝ), 1, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [n0, n4] <;> norm_num
    · simp only [n1, n5] <;> norm_num
    · simp only [n2, n6] <;> norm_num
    · simp only [n3, n7] <;> norm_num
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · simp only [d] <;> norm_num
    · intro x i j
      refine f_Lm hf 2 false (fun x => ?_) x i j
      ext <;> simp [Lm, rotL, refL, Function.iterate_succ] <;> ring
    · simp only [n0, n1, n2, n3, n4, n5, n6, n7] <;> norm_num
  · have hge : Nat.land (Nat.shiftRight GTc (Nat.mul 36 3)) 68719476735 = 537001984 := by decide +kernel
    rw [hge]
    have n0 : nib 537001984 0 = 0 := by decide +kernel
    have n1 : nib 537001984 1 = 0 := by decide +kernel
    have n2 : nib 537001984 2 = 0 := by decide +kernel
    have n3 : nib 537001984 3 = 0 := by decide +kernel
    have n4 : nib 537001984 4 = 2 := by decide +kernel
    have n5 : nib 537001984 5 = 0 := by decide +kernel
    have n6 : nib 537001984 6 = 0 := by decide +kernel
    have n7 : nib 537001984 7 = 2 := by decide +kernel
    have d : Nat.shiftRight 537001984 32 = 0 := by decide +kernel
    refine ⟨(-1 : ℝ), (0 : ℝ), 1, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [n0, n4] <;> norm_num
    · simp only [n1, n5] <;> norm_num
    · simp only [n2, n6] <;> norm_num
    · simp only [n3, n7] <;> norm_num
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · simp only [d] <;> norm_num
    · intro x i j
      refine f_Lm hf 3 false (fun x => ?_) x i j
      ext <;> simp [Lm, rotL, refL, Function.iterate_succ] <;> ring
    · simp only [n0, n1, n2, n3, n4, n5, n6, n7] <;> norm_num
  · have hge : Nat.land (Nat.shiftRight GTc (Nat.mul 36 4)) 68719476735 = 271646976 := by decide +kernel
    rw [hge]
    have n0 : nib 271646976 0 = 0 := by decide +kernel
    have n1 : nib 271646976 1 = 0 := by decide +kernel
    have n2 : nib 271646976 2 = 1 := by decide +kernel
    have n3 : nib 271646976 3 = 0 := by decide +kernel
    have n4 : nib 271646976 4 = 1 := by decide +kernel
    have n5 : nib 271646976 5 = 3 := by decide +kernel
    have n6 : nib 271646976 6 = 0 := by decide +kernel
    have n7 : nib 271646976 7 = 1 := by decide +kernel
    have d : Nat.shiftRight 271646976 32 = 0 := by decide +kernel
    refine ⟨(-1/2 : ℝ), (1/2 : ℝ), 1, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [n0, n4] <;> norm_num
    · simp only [n1, n5] <;> norm_num
    · simp only [n2, n6] <;> norm_num
    · simp only [n3, n7] <;> norm_num
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · simp only [d] <;> norm_num
    · intro x i j
      refine f_Lm hf 4 false (fun x => ?_) x i j
      ext <;> simp [Lm, rotL, refL, Function.iterate_succ] <;> ring
    · simp only [n0, n1, n2, n3, n4, n5, n6, n7] <;> norm_num
  · have hge : Nat.land (Nat.shiftRight GTc (Nat.mul 36 5)) 68719476735 = 3150081 := by decide +kernel
    rw [hge]
    have n0 : nib 3150081 0 = 1 := by decide +kernel
    have n1 : nib 3150081 1 = 0 := by decide +kernel
    have n2 : nib 3150081 2 = 1 := by decide +kernel
    have n3 : nib 3150081 3 = 1 := by decide +kernel
    have n4 : nib 3150081 4 = 0 := by decide +kernel
    have n5 : nib 3150081 5 = 3 := by decide +kernel
    have n6 : nib 3150081 6 = 0 := by decide +kernel
    have n7 : nib 3150081 7 = 0 := by decide +kernel
    have d : Nat.shiftRight 3150081 32 = 0 := by decide +kernel
    refine ⟨(1/2 : ℝ), (1/2 : ℝ), 1, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [n0, n4] <;> norm_num
    · simp only [n1, n5] <;> norm_num
    · simp only [n2, n6] <;> norm_num
    · simp only [n3, n7] <;> norm_num
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · simp only [d] <;> norm_num
    · intro x i j
      refine f_Lm hf 5 false (fun x => ?_) x i j
      ext <;> simp [Lm, rotL, refL, Function.iterate_succ] <;> ring
    · simp only [n0, n1, n2, n3, n4, n5, n6, n7] <;> norm_num
  · have hge : Nat.land (Nat.shiftRight GTc (Nat.mul 36 6)) 68719476735 = 4831838210 := by decide +kernel
    rw [hge]
    have n0 : nib 4831838210 0 = 2 := by decide +kernel
    have n1 : nib 4831838210 1 = 0 := by decide +kernel
    have n2 : nib 4831838210 2 = 0 := by decide +kernel
    have n3 : nib 4831838210 3 = 0 := by decide +kernel
    have n4 : nib 4831838210 4 = 0 := by decide +kernel
    have n5 : nib 4831838210 5 = 0 := by decide +kernel
    have n6 : nib 4831838210 6 = 0 := by decide +kernel
    have n7 : nib 4831838210 7 = 2 := by decide +kernel
    have d : Nat.shiftRight 4831838210 32 = 1 := by decide +kernel
    refine ⟨(1 : ℝ), (0 : ℝ), -1, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [n0, n4] <;> norm_num
    · simp only [n1, n5] <;> norm_num
    · simp only [n2, n6] <;> norm_num
    · simp only [n3, n7] <;> norm_num
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · simp only [d] <;> norm_num
    · intro x i j
      refine f_Lm hf 0 true (fun x => ?_) x i j
      ext <;> simp [Lm, rotL, refL, Function.iterate_succ] <;> ring
    · simp only [n0, n1, n2, n3, n4, n5, n6, n7] <;> norm_num
  · have hge : Nat.land (Nat.shiftRight GTc (Nat.mul 36 7)) 68719476735 = 4583325697 := by decide +kernel
    rw [hge]
    have n0 : nib 4583325697 0 = 1 := by decide +kernel
    have n1 : nib 4583325697 1 = 0 := by decide +kernel
    have n2 : nib 4583325697 2 = 0 := by decide +kernel
    have n3 : nib 4583325697 3 = 0 := by decide +kernel
    have n4 : nib 4583325697 4 = 0 := by decide +kernel
    have n5 : nib 4583325697 5 = 3 := by decide +kernel
    have n6 : nib 4583325697 6 = 1 := by decide +kernel
    have n7 : nib 4583325697 7 = 1 := by decide +kernel
    have d : Nat.shiftRight 4583325697 32 = 1 := by decide +kernel
    refine ⟨(1/2 : ℝ), (-1/2 : ℝ), -1, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [n0, n4] <;> norm_num
    · simp only [n1, n5] <;> norm_num
    · simp only [n2, n6] <;> norm_num
    · simp only [n3, n7] <;> norm_num
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · simp only [d] <;> norm_num
    · intro x i j
      refine f_Lm hf 1 true (fun x => ?_) x i j
      ext <;> simp [Lm, rotL, refL, Function.iterate_succ] <;> ring
    · simp only [n0, n1, n2, n3, n4, n5, n6, n7] <;> norm_num
  · have hge : Nat.land (Nat.shiftRight GTc (Nat.mul 36 8)) 68719476735 = 4314959872 := by decide +kernel
    rw [hge]
    have n0 : nib 4314959872 0 = 0 := by decide +kernel
    have n1 : nib 4314959872 1 = 0 := by decide +kernel
    have n2 : nib 4314959872 2 = 0 := by decide +kernel
    have n3 : nib 4314959872 3 = 1 := by decide +kernel
    have n4 : nib 4314959872 4 = 1 := by decide +kernel
    have n5 : nib 4314959872 5 = 3 := by decide +kernel
    have n6 : nib 4314959872 6 = 1 := by decide +kernel
    have n7 : nib 4314959872 7 = 0 := by decide +kernel
    have d : Nat.shiftRight 4314959872 32 = 1 := by decide +kernel
    refine ⟨(-1/2 : ℝ), (-1/2 : ℝ), -1, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [n0, n4] <;> norm_num
    · simp only [n1, n5] <;> norm_num
    · simp only [n2, n6] <;> norm_num
    · simp only [n3, n7] <;> norm_num
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · simp only [d] <;> norm_num
    · intro x i j
      refine f_Lm hf 2 true (fun x => ?_) x i j
      ext <;> simp [Lm, rotL, refL, Function.iterate_succ] <;> ring
    · simp only [n0, n1, n2, n3, n4, n5, n6, n7] <;> norm_num
  · have hge : Nat.land (Nat.shiftRight GTc (Nat.mul 36 9)) 68719476735 = 4295106560 := by decide +kernel
    rw [hge]
    have n0 : nib 4295106560 0 = 0 := by decide +kernel
    have n1 : nib 4295106560 1 = 0 := by decide +kernel
    have n2 : nib 4295106560 2 = 0 := by decide +kernel
    have n3 : nib 4295106560 3 = 2 := by decide +kernel
    have n4 : nib 4295106560 4 = 2 := by decide +kernel
    have n5 : nib 4295106560 5 = 0 := by decide +kernel
    have n6 : nib 4295106560 6 = 0 := by decide +kernel
    have n7 : nib 4295106560 7 = 0 := by decide +kernel
    have d : Nat.shiftRight 4295106560 32 = 1 := by decide +kernel
    refine ⟨(-1 : ℝ), (0 : ℝ), -1, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [n0, n4] <;> norm_num
    · simp only [n1, n5] <;> norm_num
    · simp only [n2, n6] <;> norm_num
    · simp only [n3, n7] <;> norm_num
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · simp only [d] <;> norm_num
    · intro x i j
      refine f_Lm hf 3 true (fun x => ?_) x i j
      ext <;> simp [Lm, rotL, refL, Function.iterate_succ] <;> ring
    · simp only [n0, n1, n2, n3, n4, n5, n6, n7] <;> norm_num
  · have hge : Nat.land (Nat.shiftRight GTc (Nat.mul 36 10)) 68719476735 = 4295037232 := by decide +kernel
    rw [hge]
    have n0 : nib 4295037232 0 = 0 := by decide +kernel
    have n1 : nib 4295037232 1 = 3 := by decide +kernel
    have n2 : nib 4295037232 2 = 1 := by decide +kernel
    have n3 : nib 4295037232 3 = 1 := by decide +kernel
    have n4 : nib 4295037232 4 = 1 := by decide +kernel
    have n5 : nib 4295037232 5 = 0 := by decide +kernel
    have n6 : nib 4295037232 6 = 0 := by decide +kernel
    have n7 : nib 4295037232 7 = 0 := by decide +kernel
    have d : Nat.shiftRight 4295037232 32 = 1 := by decide +kernel
    refine ⟨(-1/2 : ℝ), (1/2 : ℝ), -1, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [n0, n4] <;> norm_num
    · simp only [n1, n5] <;> norm_num
    · simp only [n2, n6] <;> norm_num
    · simp only [n3, n7] <;> norm_num
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · simp only [d] <;> norm_num
    · intro x i j
      refine f_Lm hf 4 true (fun x => ?_) x i j
      ext <;> simp [Lm, rotL, refL, Function.iterate_succ] <;> ring
    · simp only [n0, n1, n2, n3, n4, n5, n6, n7] <;> norm_num
  · have hge : Nat.land (Nat.shiftRight GTc (Nat.mul 36 11)) 68719476735 = 4563403057 := by decide +kernel
    rw [hge]
    have n0 : nib 4563403057 0 = 1 := by decide +kernel
    have n1 : nib 4563403057 1 = 3 := by decide +kernel
    have n2 : nib 4563403057 2 = 1 := by decide +kernel
    have n3 : nib 4563403057 3 = 0 := by decide +kernel
    have n4 : nib 4563403057 4 = 0 := by decide +kernel
    have n5 : nib 4563403057 5 = 0 := by decide +kernel
    have n6 : nib 4563403057 6 = 0 := by decide +kernel
    have n7 : nib 4563403057 7 = 1 := by decide +kernel
    have d : Nat.shiftRight 4563403057 32 = 1 := by decide +kernel
    refine ⟨(1/2 : ℝ), (1/2 : ℝ), -1, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [n0, n4] <;> norm_num
    · simp only [n1, n5] <;> norm_num
    · simp only [n2, n6] <;> norm_num
    · simp only [n3, n7] <;> norm_num
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · norm_num [abs_of_nonneg, abs_of_nonpos]
    · simp only [d] <;> norm_num
    · intro x i j
      refine f_Lm hf 5 true (fun x => ?_) x i j
      ext <;> simp [Lm, rotL, refL, Function.iterate_succ] <;> ring
    · simp only [n0, n1, n2, n3, n4, n5, n6, n7] <;> norm_num

end SigmaFourteen.PartH
