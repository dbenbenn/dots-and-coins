import Solutions.Sigma15.SxA1
/-!
# Part A: one deposit on arrays and accumulators
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num (tat sgz)
open SigmaFifteen.NF (Fmt)

variable {F : Fmt} {w : ℕ} {σ : Bool}
theorem ent_bump0 {n : ℕ} (hn : 0 < n) {X : Array ℕ} (hX : X.size = 12 * n + 2) {k' : ℕ} (hk' : k' < 12) (p x : ℕ) (i : ℤ) :
    ent n (bump X (12 * (p % n)) x) i k' = ent n X i k' + if 0 = k' then x * tat n p i else 0 := ent_bump hn hX (k := 0) (by norm_num) hk' p x i
theorem rsum_low0 {n : ℕ} (hn : 0 < n) {X : Array ℕ} (hX : X.size = 12 * n + 2) (p x r : ℕ) : rsum n (bump X (12 * (p % n)) x) r = rsum n X r :=
  rsum_low hn hX (k := 0) (by norm_num) p x r
theorem Hom.comp {f' g' : Array ℕ → Array ℕ} {f g : NF.Acc → NF.Acc} (hg : Hom F w σ g' g) (hf : Hom F w σ f' f) : Hom F w σ (fun X => g' (f' X)) (fun A => g (f A)) :=
  fun X A B h => hg _ A _ (hf X A B h)
theorem Hom.id : Hom F w σ (fun X => X) (fun A => A) := fun _ _ _ h => h
theorem first_t (n w i t0 t1 k : ℕ) (X : Array ℕ) : first n w true i t0 t1 k X = bump (bump (bump X (12 * (i % n) + 0) (w * t0)) (12 * (i % n) + 1) (w * t1)) (12 * (i % n) + 9) (w * k) := rfl
theorem first_f (n w i t0 t1 k : ℕ) (X : Array ℕ) : first n w false i t0 t1 k X = bump (bump (bump X (12 * (i % n) + 2) (w * t0)) (12 * (i % n) + 3) (w * t1)) (12 * (i % n) + 9) (w * k) := rfl
theorem inner_t (n w i t0 t1 h k : ℕ) (X : Array ℕ) : inner n w true i t0 t1 h k X =
    bump (if w * h = 0 then bump (bump X (12 * (i % n) + 4) (w * t0)) (12 * (i % n) + 5) (w * t1) else
      bump (bump (bump (bump X (12 * (i % n) + 4) (w * t0)) (12 * (i % n) + 5) (w * t1)) (12 * (i % n) + 6) (w * h)) (12 * (i % n) + 7) (w * h)) (12 * (i % n) + 8) (w * k) := rfl
theorem inner_f (n w i t0 t1 h k : ℕ) (X : Array ℕ) : inner n w false i t0 t1 h k X =
    bump (if w * h = 0 then bump (bump X (12 * (i % n) + 6) (w * t0)) (12 * (i % n) + 7) (w * t1) else
      bump (bump (bump (bump X (12 * (i % n) + 6) (w * t0)) (12 * (i % n) + 7) (w * t1)) (12 * (i % n) + 4) (w * h)) (12 * (i % n) + 5) (w * h)) (12 * (i % n) + 8) (w * k) := rfl

/-- `Eqv` field by field -/
theorem eqv_iff {n : ℕ} {X : Array ℕ} {A B : NF.Acc} : Eqv n X (A.add (B.smul w σ)) ↔ X.size = 12 * n + 2 ∧
    (∀ i, A.U0 i + sgz σ * w * B.U0 i = ent n X i 0 - ent n X i 2) ∧ (∀ i, A.U1 i + sgz σ * w * B.U1 i = ent n X i 1 - ent n X i 3) ∧
    (∀ i, A.V0 i + sgz σ * w * B.V0 i = ent n X i 4 - ent n X i 6) ∧ (∀ i, A.V1 i + sgz σ * w * B.V1 i = ent n X i 5 - ent n X i 7) ∧
    (∀ i, A.DL i + w * B.DL i = ent n X i 8) ∧ (∀ i, A.RS i + w * B.RS i = ent n X i 9) ∧
    ∀ i, A.R i + sgz σ * w * B.R i + (A.C + sgz σ * w * B.C) = rsum n X (i % n).toNat :=
  ⟨fun h => ⟨h.size, h.u0, h.u1, h.v0, h.v1, h.dl, h.rs, h.r⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

theorem hom_first (hn : 0 < F.n) (s : Bool) (p t0 t1 k : ℕ) : Hom F w σ (first F.n w (sx s σ) p t0 t1 k) (NF.Acc.first F s p t0 t1 k) := by
  intro X A B h
  rw [eqv_iff] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  cases s <;> cases σ <;> simp only [sx, Bool.not_true, Bool.not_false, if_true, if_false, Bool.false_eq_true, first_t, first_f] <;>
  refine ⟨by simp only [bump_size, h1], fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
  simp only [ent_bump, ent_bump0, rsum_low, rsum_low0, bump_size, h1, hn, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, add_zero, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, zero_ne_one, one_ne_zero] <;>
  simp only [NF.Acc.first, NF.sput, NF.put, Pi.add_apply, sgz, if_true, if_false, Bool.false_eq_true] at h2 h3 h4 h5 h6 h7 h8 ⊢ <;> push_cast
  all_goals first
    | linear_combination h2 i
    | linear_combination h3 i
    | linear_combination h4 i
    | linear_combination h5 i
    | linear_combination h6 i
    | linear_combination h7 i
    | linear_combination h8 i
theorem hom_inner (hn : 0 < F.n) (s : Bool) (p t0 t1 h k : ℕ) : Hom F w σ (inner F.n w (sx s σ) p t0 t1 h k) (NF.Acc.inner F s p t0 t1 h k) := by
  intro X A B hh
  rw [eqv_iff] at hh ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hh
  have key : (w * h = 0 → (w : ℤ) * h = 0) := fun e => by exact_mod_cast e
  cases s <;> cases σ <;> simp only [sx, Bool.not_true, Bool.not_false, if_true, if_false, Bool.false_eq_true, inner_t, inner_f] <;>
  (split
   all_goals
     rename_i z
     refine ⟨by simp only [bump_size, h1], fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
     simp only [ent_bump, rsum_low, bump_size, h1, hn, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, add_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] <;>
     simp only [NF.Acc.inner, NF.sput, NF.put, Pi.add_apply, sgz, if_true, if_false, Bool.false_eq_true] at h2 h3 h4 h5 h6 h7 h8 ⊢ <;> push_cast)
  all_goals first
    | linear_combination h2 i
    | linear_combination h3 i
    | linear_combination h4 i
    | linear_combination h5 i
    | linear_combination h6 i
    | linear_combination h7 i
    | linear_combination h8 i
    | linear_combination h4 i + tat F.n p i * key z
    | linear_combination h5 i + tat F.n p i * key z
    | linear_combination h4 i - tat F.n p i * key z
    | linear_combination h5 i - tat F.n p i * key z
theorem hom_turn (hn : 0 < F.n) (s : Bool) : Hom F w σ (turn F.n w (sx s σ) 1) (fun A => A.turn s) := by
  intro X A B h
  rw [eqv_iff] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hb : (if sx s σ then 0 else 1) < 2 := by cases sx s σ <;> simp
  refine ⟨by simp only [turn, bump_size, h1], fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> unfold turn
  · rw [ent_top hn h1 hb (by norm_num), ent_top hn h1 hb (by norm_num)]; exact h2 i
  · rw [ent_top hn h1 hb (by norm_num), ent_top hn h1 hb (by norm_num)]; exact h3 i
  · rw [ent_top hn h1 hb (by norm_num), ent_top hn h1 hb (by norm_num)]; exact h4 i
  · rw [ent_top hn h1 hb (by norm_num), ent_top hn h1 hb (by norm_num)]; exact h5 i
  · rw [ent_top hn h1 hb (by norm_num)]; exact h6 i
  · rw [ent_top hn h1 hb (by norm_num)]; exact h7 i
  · rw [rsum_top h1, ← h8 i]; cases s <;> cases σ <;> simp [sx, NF.Acc.turn, sgz] <;> ring
theorem hom_run (hn : 0 < F.n) (s : Bool) (p : ℕ) : Hom F w σ (run F.n w (sx s σ) p) (NF.Acc.run F s p) := by
  intro X A B h
  rw [eqv_iff] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hb : (if sx s σ then 0 else 1) < 2 := by cases sx s σ <;> simp
  have hb1 : (if sx s σ then 10 else 11) < 12 := by cases sx s σ <;> simp
  have hb2 : 10 ≤ (if sx s σ then 10 else 11) := by cases sx s σ <;> simp
  have e : ∀ i, ∀ k < 10, ent F.n (run F.n w (sx s σ) p X) i k = ent F.n X i k := fun i k hk => by
    unfold run
    rw [ent_top hn (by rw [bump_size, h1]) hb (by omega), ent_bump hn h1 hb1 (by omega), if_neg (by omega), add_zero]
  refine ⟨by simp only [run, bump_size, h1], fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [e i _ (by norm_num), e i _ (by norm_num)]; exact h2 i
  · rw [e i _ (by norm_num), e i _ (by norm_num)]; exact h3 i
  · rw [e i _ (by norm_num), e i _ (by norm_num)]; exact h4 i
  · rw [e i _ (by norm_num), e i _ (by norm_num)]; exact h5 i
  · rw [e i _ (by norm_num)]; exact h6 i
  · rw [e i _ (by norm_num)]; exact h7 i
  · unfold run
    rw [rsum_top (by rw [bump_size, h1]), rsum_run hn h1, ← h8 i]
    simp only [NF.Acc.run, Pi.add_apply, Pi.smul_apply, smul_eq_mul, runs_eq hn]
    have : sgz σ * sgz s = sgz (sx s σ) := by cases s <;> cases σ <;> simp [sx, sgz]
    rw [← this]; push_cast; split_ifs <;> ring
theorem eqv_zero {n : ℕ} : Eqv n (Array.replicate (12 * n + 2) 0) NF.Acc.zero := by
  have e : ∀ j : ℕ, (Array.replicate (12 * n + 2) 0)[j]! = 0 := fun j => by
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
  constructor <;> simp [NF.Acc.zero, ent, e]
theorem specZero : SpecZero := fun _ hF => ⟨_, 0, eqv_zero, NF.good_zero hF⟩
end SigmaFifteen.Sx
