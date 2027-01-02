import DatK
import Solutions.Sigma15R.BesM
/-! Sample: the field `two` in full for one cell z in [.42, .43], real provisional series; joint scan on [56, 66], separate bounds of the farther partner beyond -/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SigmaFifteen.Bes.DK
open SigmaFifteen.FarR
def cl : List (ℕ × ℕ × ℕ × ℤ) := [(0, 112742892, 115427246, 799539)]
def ts : List ℤ := [794165, 799539]
def bJ : List (ℕ × ℕ × ℕ) := [(8, 56 * 256, 10 * 256)]
/-- short blocks: the loss of a block is that of its first distance -/
def pcs (sb : ℤ) (e a b w : ℕ) : List (ℤ × ℕ × ℕ × ℕ) := (List.range ((b - a) / w)).map fun i => (sb, e, (a + i * w) * 2 ^ e, w * 2 ^ e)
def bS : List (ℤ × ℕ × ℕ × ℕ) := pcs 439092 8 66 80 1 ++ pcs 439092 7 80 200 1 ++ pcs 419431 6 200 1000 4 ++ pcs 419431 5 1000 2300 10
theorem bS_ok : bS.all (fun b => (b.1 == 439092 && decide (60 * 2 ^ b.2.1 ≤ b.2.2.1)) || (b.1 == 419431 && decide (200 * 2 ^ b.2.1 ≤ b.2.2.1))) = true := by native_decide
theorem okS : shs lS = true := by native_decide
theorem s60 : ∀ r : ℝ, ((60 : ℕ) : ℝ) / 2 ^ 0 ≤ r → ser1 (rnd0 8 cS lS / 2 ^ 24) (toR1 (rnd 8 lS)) r ≤ (439092 : ℤ) / 2 ^ 16 := fun _ hr =>
  one_all (l := [(9, 60 * 512, 60 * 512), (8, 120 * 256, 280 * 256), (7, 400 * 128, 600 * 128)]) (e1 := 0) (j1 := 1000) (onOf_ok okS) (by native_decide)
    (List.all_eq_true.1 (by native_decide : ([(9, 60 * 512, 60 * 512), (8, 120 * 256, 280 * 256), (7, 400 * 128, 600 * 128)].all fun b => blkO (onOf 8 cS lS) 439092 b.1 b.2.1 b.2.2) = true)) (by native_decide) hr
theorem s200 : ∀ r : ℝ, ((200 : ℕ) : ℝ) / 2 ^ 0 ≤ r → ser1 (rnd0 8 cS lS / 2 ^ 24) (toR1 (rnd 8 lS)) r ≤ (419431 : ℤ) / 2 ^ 16 := fun _ hr =>
  one_all (l := [(8, 200 * 256, 300 * 256), (7, 500 * 128, 1500 * 128)]) (e1 := 0) (j1 := 2000) (onOf_ok okS) (by native_decide)
    (List.all_eq_true.1 (by native_decide : ([(8, 200 * 256, 300 * 256), (7, 500 * 128, 1500 * 128)].all fun b => blkO (onOf 8 cS lS) 419431 b.1 b.2.1 b.2.2) = true)) (by native_decide) hr
theorem sbS : ∀ b ∈ bS, ∀ r : ℝ, (b.2.2.1 : ℝ) / 2 ^ b.2.1 ≤ r → ser1 (rnd0 8 cS lS / 2 ^ 24) (toR1 (rnd 8 lS)) r ≤ b.1 / 2 ^ 16 := by
  intro b hb r hr
  have h := List.all_eq_true.1 bS_ok b hb
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have low : ∀ m : ℕ, m * 2 ^ b.2.1 ≤ b.2.2.1 → (m : ℝ) / 2 ^ 0 ≤ r := fun m hm => by
    refine le_trans ?_ hr
    rw [pow_zero, div_one, le_div_iff₀ (by positivity)]; exact_mod_cast hm
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; exact s60 r (low 60 h2)
  · rw [h1]; exact s200 r (low 200 h2)
theorem twoK (hS : ∀ r, 0 < r → s3 r ≤ ser1 (cS / 2 ^ (24 + 8)) (toR 8 lS) r)
    (hC : ∀ C ∈ cl, TwoHyp C.2.1 C.2.2.1 ((p.getD C.1 0 : ℤ) / 2 ^ 24) ((p.getD (C.1 + 1) 0 : ℤ) / 2 ^ 24) (serA NM Ns A[C.1]!) (serA NM Ns A[C.1 + 1]!)) :
    ∀ C ∈ cl, ∀ z : ℝ, InCell C.2 z → ∀ x y : ℝ, 56 < y → y ≤ x → x ≤ y + z →
      s3 x + s3 y + v3 x z (FarR.ang x z y) + v3 y z (FarR.ang y z x) + v3 x y (FarR.ang x y z) ≤ C.2.2.2 / 2 ^ 16 :=
  two_field (ts := ts) (bJ := bJ) (bS := bS) (f := 8) (g := 9) (e2 := 0) (j2 := 66) (e1 := 0) (j1 := 2300) hS okS (by native_decide) (by native_decide) hC (by native_decide) (by native_decide)
    (List.all_eq_true.1 (by native_decide : (bJ.all fun b => blkJ (mkPr NM Ns p A) (onOf 8 cS lS) cl b.1 8 9 b.2.1 b.2.2) = true))
    (List.all_eq_true.1 (by native_decide : (bS.all fun b => blkP (mkPr NM Ns p A) (onOf 8 cS lS) 248 b.1 ts b.2.1 b.2.2.1 b.2.2.2) = true))
    sbS (by native_decide)
end SigmaFifteen.Bes.DK
#print axioms SigmaFifteen.Bes.DK.twoK
