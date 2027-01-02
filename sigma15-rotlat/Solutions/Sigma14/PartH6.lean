import Solutions.Sigma14.PartH5
/-!
# Equations of the integer code
-/
set_option autoImplicit false
namespace SigmaFourteen.PartH

lemma and2_eq (a b : Bool) : and2 a b = true ↔ a = true ∧ b = true := by cases a <;> simp [and2]

lemma ble_zero (x : ℕ) : Nat.ble 0 x = true := by simp

lemma forceB_true (s : St) : forceB s = true := ble_zero _

lemma tst_eq (lo Y hi : ℕ) : tst lo Y hi = true ↔ lo ≤ Y ∧ Y ≤ hi := by
  simp [tst, and2_eq, Nat.ble_eq]
lemma tst2_eq (lo1 hi1 lo2 hi2 Y1 Y2 : ℕ) : tst2 lo1 hi1 lo2 hi2 Y1 Y2 = true ↔ (lo1 ≤ Y1 ∧ Y1 ≤ hi1) ∧ (lo2 ≤ Y2 ∧ Y2 ≤ hi2) := by
  simp [tst2, and2_eq, tst_eq]

lemma pieceK_eq (fr : St → Bool) (hfr : ∀ s, fr s = true) (A1 B1 A2 B2 O1 O2 O1D O2D : ℕ) (sg : Bool) (blk wt : ℕ)
    (ih : ℕ → ℕ → ℕ → ℕ → St → St) (hs lo Y1a Y2a : ℕ) (s : St) :
    pieceK fr A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt ih hs lo Y1a Y2a s =
    ih (Nat.shiftRight hs 15) (Nat.add lo (Nat.land (Nat.shiftRight hs 6) 511))
      (ykf A1 B1 O1 (tent wt (Nat.add lo (Nat.land (Nat.shiftRight hs 6) 511))))
      (ykf A2 B2 O2 (tent wt (Nat.add lo (Nat.land (Nat.shiftRight hs 6) 511))))
      (pst A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt (Nat.land hs 63) (Nat.land (Nat.shiftRight hs 6) 511) lo Y1a Y2a s) := by
  unfold pieceK
  beta_reduce
  rw [hfr]

lemma pieces_succ (fr : St → Bool) (A1 B1 A2 B2 O1 O2 O1D O2D : ℕ) (sg : Bool) (blk wt n : ℕ) :
    pieces fr A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt (n + 1) =
      pieceK fr A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt (pieces fr A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt n) := rfl

lemma pieces_zero (fr : St → Bool) (A1 B1 A2 B2 O1 O2 O1D O2D : ℕ) (sg : Bool) (blk wt : ℕ) (hs lo Y1a Y2a : ℕ) (s : St) :
    pieces fr A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt 0 hs lo Y1a Y2a s = s := rfl


lemma land_M96 (x : ℕ) : Nat.land x M96 = x % 2 ^ 96 := by
  have : M96 = 2 ^ 96 - 1 := by norm_num [M96]
  rw [this]; exact Nat.and_two_pow_sub_one_eq_mod x 96
lemma land_M20 (x : ℕ) : Nat.land x M20 = x % 2 ^ 20 := by
  have : M20 = 2 ^ 20 - 1 := by norm_num [M20]
  rw [this]; exact Nat.and_two_pow_sub_one_eq_mod x 20
lemma land_M60 (x : ℕ) : Nat.land x M60 = x % 2 ^ 60 := by
  have : M60 = 2 ^ 60 - 1 := by norm_num [M60]
  rw [this]; exact Nat.and_two_pow_sub_one_eq_mod x 60

section pst
variable (A1 B1 A2 B2 O1 O2 O1D O2D : ℕ) (sg : Bool) (blk wt ridx dl lo Y1a Y2a : ℕ) (s : St)

lemma pst_a : (pst A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt ridx dl lo Y1a Y2a s).a = s.a + dl := rfl
lemma pst_n : (pst A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt ridx dl lo Y1a Y2a s).n = s.n + 1 := rfl

lemma pst_TP : (pst A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt ridx dl lo Y1a Y2a s).TP =
    s.TP + dl * n0p (rW (trec blk ridx)) (rb1 (trec blk ridx)) (rb2 (trec blk ridx))
      (O1D - rl1 (trec blk ridx)) (O2D - rl2 (trec blk ridx)) := by
  simp only [pst, piece, pcB, pcC, pcD, land_M96, land_M20, land_M60, shr_raw, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  rfl

lemma pst_TN : (pst A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt ridx dl lo Y1a Y2a s).TN =
    s.TN + dl * n0n (rb1 (trec blk ridx)) (rb2 (trec blk ridx))
      (O1D - rl1 (trec blk ridx)) (O2D - rl2 (trec blk ridx)) := by
  simp only [pst, piece, pcB, pcC, pcD, land_M96, land_M20, land_M60, shr_raw, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  rfl

lemma pst_SP : (pst A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt ridx dl lo Y1a Y2a s).SP =
    s.SP + @Bool.rec (fun _ => ℕ)
      (epl (rb1 (trec blk ridx)) (rb2 (trec blk ridx)) Y1a Y2a (ykf A1 B1 O1 (tent wt (lo + dl))) (ykf A2 B2 O2 (tent wt (lo + dl))))
      (emi (rb1 (trec blk ridx)) (rb2 (trec blk ridx)) Y1a Y2a (ykf A1 B1 O1 (tent wt (lo + dl))) (ykf A2 B2 O2 (tent wt (lo + dl)))) sg := by
  simp only [pst, piece, pcB, pcC, pcD, land_M96, land_M20, land_M60, shr_raw, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  rfl

lemma pst_SN : (pst A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt ridx dl lo Y1a Y2a s).SN =
    s.SN + @Bool.rec (fun _ => ℕ)
      (emi (rb1 (trec blk ridx)) (rb2 (trec blk ridx)) Y1a Y2a (ykf A1 B1 O1 (tent wt (lo + dl))) (ykf A2 B2 O2 (tent wt (lo + dl))))
      (epl (rb1 (trec blk ridx)) (rb2 (trec blk ridx)) Y1a Y2a (ykf A1 B1 O1 (tent wt (lo + dl))) (ykf A2 B2 O2 (tent wt (lo + dl)))) sg := by
  simp only [pst, piece, pcB, pcC, pcD, land_M96, land_M20, land_M60, shr_raw, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  rfl

lemma pst_ok : (pst A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt ridx dl lo Y1a Y2a s).ok =
    and2 s.ok (and2 (tst2 (rl1 (trec blk ridx)) (rh1 (trec blk ridx)) (rl2 (trec blk ridx)) (rh2 (trec blk ridx))
        (ykf A1 B1 O1 (tent wt (lo + dl))) (ykf A2 B2 O2 (tent wt (lo + dl))))
      (and2 (tst2 (rl1 (trec blk ridx)) (rh1 (trec blk ridx)) (rl2 (trec blk ridx)) (rh2 (trec blk ridx)) Y1a Y2a)
      (and2 (Nat.ble dl 256) (and2 (Nat.ble 1 dl) (Nat.ble (lo + dl) 1024))))) := by
  simp only [pst, piece, pcB, pcC, pcD, land_M96, land_M20, land_M60, shr_raw, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  rfl

end pst

end SigmaFourteen.PartH
