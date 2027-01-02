import Solutions.Sigma14.PartH8
/-!
# The step of one piece, and the loop over the pieces of a run
-/
set_option autoImplicit false
namespace SigmaFourteen.PartH
open MeasureTheory Set

lemma pi_eq_grid : Real.pi / 6 = (65536 : ℕ) * dA := by unfold dA; push_cast; ring

lemma hint_sub {f : PQ → ℝ} {r : ℝ} (hint : IntervalIntegrable (fun α => f (circ r α)) volume 0 (Real.pi / 6))
    {a b : ℕ} (hab : a + b ≤ 65536) :
    IntervalIntegrable (fun α => f (circ r α)) volume ((a : ℝ) * dA) (((a : ℝ) + b) * dA) ∧
    IntervalIntegrable (fun α => f (circ r α)) volume 0 ((a : ℝ) * dA) := by
  have hd := dA_pos
  have h1 : ((a : ℝ) + b) ≤ 65536 := by exact_mod_cast hab
  have h2 : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have h3 : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have hπ : Real.pi / 6 = 65536 * dA := by rw [pi_eq_grid]; push_cast; ring
  rw [hπ] at hint
  constructor
  · refine hint.mono_set ?_
    rw [Set.uIcc_of_le (by nlinarith), Set.uIcc_of_le (by positivity)]
    exact Set.Icc_subset_Icc (by positivity) (by nlinarith)
  · refine hint.mono_set ?_
    rw [Set.uIcc_of_le (by positivity), Set.uIcc_of_le (by positivity)]
    exact Set.Icc_subset_Icc le_rfl (by nlinarith)

set_option maxHeartbeats 2000000 in
theorem step_sound {f : PQ → ℝ} {ρ r : ℝ} {R0 : ℕ} {WT : Tr} {h blk A1 B1 A2 B2 O1 O2 : ℕ} {sg : Bool}
    (C : Ctx f ρ r R0 WT h blk A1 B1 A2 B2 O1 O2 sg) (s : St) (ridx dl lo : ℕ)
    (hlo : lo ≤ 1024) (ha : s.a = 1024 * h + lo) (hri : ridx < 64)
    (hB : Bnd f r ((R0 : ℝ) / 2 ^ 40) s)
    (hok : (pst A1 B1 A2 B2 O1 O2 (O1 + DB) (O2 + DB) sg blk (trGet WT h) ridx dl lo
      (ykf A1 B1 O1 (tent (trGet WT h) lo)) (ykf A2 B2 O2 (tent (trGet WT h) lo)) s).ok = true)
    (hend : s.a + dl ≤ 65536) :
    Bnd f r ((R0 : ℝ) / 2 ^ 40) (pst A1 B1 A2 B2 O1 O2 (O1 + DB) (O2 + DB) sg blk (trGet WT h) ridx dl lo
      (ykf A1 B1 O1 (tent (trGet WT h) lo)) (ykf A2 B2 O2 (tent (trGet WT h) lo)) s) := by
  rw [pst_ok] at hok
  simp only [and2_eq, tst2_eq, Nat.ble_eq] at hok
  obtain ⟨-, ⟨⟨t1b, t1b'⟩, ⟨t2b, t2b'⟩⟩, ⟨⟨t1a, t1a'⟩, ⟨t2a, t2a'⟩⟩, hdl256, hdl1, hlb⟩ := hok
  have hlo' : lo + dl ≤ 1024 := hlb
  obtain ⟨a1, a1l, a1h, a2, a2l, a2h⟩ := ctx_pt C hlo
  obtain ⟨b1, b1l, b1h, b2, b2l, b2h⟩ := ctx_pt C hlo'
  have hrc : RecOK f ρ (trec blk ridx) := by
    rcases C.hblk ridx hri with h0 | h0
    · exfalso
      rw [h0] at t1a'
      simp [rh1] at t1a'
      omega
    · exact h0
  have hDB : (62 : ℕ) * 2 ^ 46 ≤ DB := by norm_num [DB]
  have hD1 : rl1 (trec blk ridx) ≤ O1 + DB := by omega
  have hD2 : rl2 (trec blk ridx) ≤ O2 + DB := by omega
  have hR0 : (0 : ℝ) < (R0 : ℝ) / 2 ^ 40 := by
    have : (1 : ℝ) ≤ R0 := by exact_mod_cast C.hR1
    positivity
  have hθa : ((1024 * h + lo : ℕ) : ℝ) = s.a := by rw [ha]
  have hθb : ((1024 * h + (lo + dl) : ℕ) : ℝ) = (s.a : ℝ) + dl := by rw [ha]; push_cast; ring
  simp only [hθa] at a1 a2
  simp only [hθb] at b1 b2
  obtain ⟨hint1, hint0⟩ := hint_sub C.hint hend
  have hdlR : (dl : ℝ) ≤ 256 := by exact_mod_cast hdl256
  have hdlR1 : (1 : ℝ) ≤ dl := by exact_mod_cast hdl1
  have hρ' : |r - (R0 : ℝ) / 2 ^ 40| + (R0 : ℝ) / 2 ^ 40 * (dl * dA) ^ 2 / 8 + 1 / 2 ^ 44 ≤ ρ := by
    have h1 : ((dl : ℝ) * dA) ^ 2 ≤ (256 * dA) ^ 2 := by
      have := dA_pos
      gcongr
    have := C.hρ
    have h2 : (R0 : ℝ) / 2 ^ 40 * ((dl : ℝ) * dA) ^ 2 / 8 ≤ (R0 : ℝ) / 2 ^ 40 * (256 * dA) ^ 2 / 8 := by
      gcongr
    linarith
  have key := piece_nat C.hcs C.hσ C.o C.hsym (r := r) (r0 := (R0 : ℝ) / 2 ^ 40) (ρ := ρ) (rc := trec blk ridx)
    (O1 := O1) (O2 := O2) (a := s.a) (dl := dl) hint1 hrc C.hO1 C.hO2 hR0 C.hr C.hr2 hρ' hdl1 hdl256 a1 a2 b1 b2
    t1a t1a' t2a t2a' t1b t1b' t2b t2b' hD1 hD2
  unfold Bnd at hB ⊢
  rw [pst_a, pst_n, pst_TP, pst_TN, pst_SP, pst_SN]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint0 hint1
  have hnat : (((s.a + dl : ℕ) : ℝ)) = (s.a : ℝ) + dl := by push_cast; ring
  rw [hnat, ← hsplit]
  push_cast
  cases hsg : sg
  · have hσ1 : C.σ = 1 := by
      have h1 : C.σ ^ 2 = 1 := C.hσ
      have h2 : C.σ ≠ -1 := fun h => by simpa [hsg] using C.hsg.2 h
      have : (C.σ - 1) * (C.σ + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd (by linarith) h2
    rw [hσ1] at key
    dsimp only
    push_cast
    refine (add_le_add hB key).trans (le_of_eq ?_)
    ring
  · have hσ1 : C.σ = -1 := C.hsg.1 hsg
    rw [hσ1] at key
    dsimp only
    push_cast
    refine (add_le_add hB key).trans (le_of_eq ?_)
    ring


section loop
variable (fr : St → Bool) (hfr : ∀ s, fr s = true) (A1 B1 A2 B2 O1 O2 O1D O2D : ℕ) (sg : Bool) (blk wt : ℕ)

include hfr in
lemma pieces_succ_eq (n hs lo Y1a Y2a : ℕ) (s : St) :
    pieces fr A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt (n + 1) hs lo Y1a Y2a s =
    pieces fr A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt n (Nat.shiftRight hs 15) (Nat.add lo (Nat.land (Nat.shiftRight hs 6) 511))
      (ykf A1 B1 O1 (tent wt (Nat.add lo (Nat.land (Nat.shiftRight hs 6) 511))))
      (ykf A2 B2 O2 (tent wt (Nat.add lo (Nat.land (Nat.shiftRight hs 6) 511))))
      (pst A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt (Nat.land hs 63) (Nat.land (Nat.shiftRight hs 6) 511) lo Y1a Y2a s) := by
  rw [pieces_succ]; exact pieceK_eq fr hfr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

include hfr in
lemma pieces_a_mono (n : ℕ) : ∀ hs lo Y1a Y2a (s : St),
    s.a ≤ (pieces fr A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt n hs lo Y1a Y2a s).a := by
  induction n with
  | zero => intro hs lo Y1a Y2a s; exact le_rfl
  | succ n ih =>
    intro hs lo Y1a Y2a s
    rw [pieces_succ_eq fr hfr]
    refine le_trans ?_ (ih _ _ _ _ _)
    rw [pst_a]; omega

include hfr in
lemma pieces_ok_mono (n : ℕ) : ∀ hs lo Y1a Y2a (s : St),
    (pieces fr A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt n hs lo Y1a Y2a s).ok = true → s.ok = true := by
  induction n with
  | zero => intro hs lo Y1a Y2a s h; exact h
  | succ n ih =>
    intro hs lo Y1a Y2a s h
    rw [pieces_succ_eq fr hfr] at h
    have := ih _ _ _ _ _ h
    rw [pst_ok] at this
    exact ((and2_eq _ _).1 this).1

end loop


theorem pieces_sound {f : PQ → ℝ} {ρ r : ℝ} {R0 : ℕ} {WT : Tr} {h blk A1 B1 A2 B2 O1 O2 : ℕ} {sg : Bool}
    (C : Ctx f ρ r R0 WT h blk A1 B1 A2 B2 O1 O2 sg) (fr : St → Bool) (hfr : ∀ s, fr s = true) (n : ℕ) :
    ∀ hs lo (s : St), lo ≤ 1024 → s.a = 1024 * h + lo →
    (pieces fr A1 B1 A2 B2 O1 O2 (O1 + DB) (O2 + DB) sg blk (trGet WT h) n hs lo
      (ykf A1 B1 O1 (tent (trGet WT h) lo)) (ykf A2 B2 O2 (tent (trGet WT h) lo)) s).a ≤ 65536 →
    ((pieces fr A1 B1 A2 B2 O1 O2 (O1 + DB) (O2 + DB) sg blk (trGet WT h) n hs lo
      (ykf A1 B1 O1 (tent (trGet WT h) lo)) (ykf A2 B2 O2 (tent (trGet WT h) lo)) s).ok = true → Bnd f r ((R0 : ℝ) / 2 ^ 40) s) →
    ((pieces fr A1 B1 A2 B2 O1 O2 (O1 + DB) (O2 + DB) sg blk (trGet WT h) n hs lo
      (ykf A1 B1 O1 (tent (trGet WT h) lo)) (ykf A2 B2 O2 (tent (trGet WT h) lo)) s).ok = true →
      Bnd f r ((R0 : ℝ) / 2 ^ 40) (pieces fr A1 B1 A2 B2 O1 O2 (O1 + DB) (O2 + DB) sg blk (trGet WT h) n hs lo
      (ykf A1 B1 O1 (tent (trGet WT h) lo)) (ykf A2 B2 O2 (tent (trGet WT h) lo)) s)) := by
  induction n with
  | zero => intro hs lo s _ _ _ hB hok; exact hB hok
  | succ n ih =>
    intro hs lo s hlo ha hres hB hok
    have e := pieces_succ_eq fr hfr A1 B1 A2 B2 O1 O2 (O1 + DB) (O2 + DB) sg blk (trGet WT h) n hs lo
      (ykf A1 B1 O1 (tent (trGet WT h) lo)) (ykf A2 B2 O2 (tent (trGet WT h) lo)) s
    rw [e] at hres hB hok ⊢
    set s' := pst A1 B1 A2 B2 O1 O2 (O1 + DB) (O2 + DB) sg blk (trGet WT h) (Nat.land hs 63) (Nat.land (Nat.shiftRight hs 6) 511) lo
      (ykf A1 B1 O1 (tent (trGet WT h) lo)) (ykf A2 B2 O2 (tent (trGet WT h) lo)) s with hs'
    have hok' : s'.ok = true := pieces_ok_mono fr hfr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hok
    have hlb := hok'
    rw [hs', pst_ok] at hlb
    simp only [and2_eq, Nat.ble_eq] at hlb
    have hdl := (hlb.2.2.2.2.2)
    have hsa : s'.a = 1024 * h + (lo + Nat.land (Nat.shiftRight hs 6) 511) := by
      rw [hs', pst_a, ha]; ring
    have hmono := pieces_a_mono fr hfr A1 B1 A2 B2 O1 O2 (O1 + DB) (O2 + DB) sg blk (trGet WT h) n (Nat.shiftRight hs 15)
      (Nat.add lo (Nat.land (Nat.shiftRight hs 6) 511))
      (ykf A1 B1 O1 (tent (trGet WT h) (Nat.add lo (Nat.land (Nat.shiftRight hs 6) 511))))
      (ykf A2 B2 O2 (tent (trGet WT h) (Nat.add lo (Nat.land (Nat.shiftRight hs 6) 511)))) s'
    have hend : s.a + Nat.land (Nat.shiftRight hs 6) 511 ≤ 65536 := by
      have := le_trans (show s'.a ≤ _ from hmono) hres
      rw [hs', pst_a] at this
      exact this
    have hri : Nat.land hs 63 < 64 := by
      have h6 : Nat.land hs 63 = hs % 2 ^ 6 := Nat.and_two_pow_sub_one_eq_mod hs 6
      rw [h6]; exact Nat.mod_lt _ (by norm_num)
    have hstep := step_sound C s (Nat.land hs 63) (Nat.land (Nat.shiftRight hs 6) 511) lo hlo ha
      hri (hB hok) hok' hend
    refine ih (Nat.shiftRight hs 15) (Nat.add lo (Nat.land (Nat.shiftRight hs 6) 511)) s' hdl hsa hres (fun _ => hstep) hok

end SigmaFourteen.PartH
