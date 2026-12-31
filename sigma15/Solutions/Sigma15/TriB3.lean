import Solutions.Sigma15.TriB2
/-! # Triangles: the bound of a box -/
set_option autoImplicit false
namespace SigmaFifteen.Tri
open Real SigmaFourteen

/-- average over the eight vertices -/
def av (A : ℕ → ℝ) (s t u : ℝ) : ℝ := a3 (fun e e' e'' => A (4 * e + 2 * e' + e'')) s t u
theorem bits (e e' e'' : ℕ) (h : e < 2) (h' : e' < 2) (h'' : e'' < 2) :
    4 * e + 2 * e' + e'' < 8 ∧ bit (4 * e + 2 * e' + e'') 2 = e ∧ bit (4 * e + 2 * e' + e'') 1 = e' ∧ bit (4 * e + 2 * e' + e'') 0 = e'' := by
  interval_cases e <;> interval_cases e' <;> interval_cases e'' <;> decide
section
variable {s t u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
include hs ht hu
theorem av_mono {A B : ℕ → ℝ} (h : ∀ d : ℕ, d < 8 → A d ≤ B d) : av A s t u ≤ av B s t u :=
  a3_mono hs ht hu fun e he e' he' e'' he'' => h _ (bits e e' e'' he he' he'').1
omit hs ht hu in
theorem av_add (A B : ℕ → ℝ) : av (fun d => A d + B d) s t u = av A s t u + av B s t u := by simp only [av, a3, a2, a1]; ring
theorem av_eq {A : ℕ → ℝ} {U : ℕ → ℕ → ℕ → ℝ} (h : ∀ d : ℕ, d < 8 → A d = U (bit d 2) (bit d 1) (bit d 0)) : av A s t u = a3 U s t u := by
  apply le_antisymm
  all_goals
    refine a3_mono hs ht hu fun e he e' he' e'' he'' => ?_
    obtain ⟨b0, b1, b2, b3⟩ := bits e e' e'' he he' he''
    rw [h _ b0, b1, b2, b3]
omit hs ht hu in
theorem le_mx8 (f : ℕ → ℕ) {d : ℕ} (h : d < 8) : f d ≤ mx8 f := by unfold mx8; interval_cases d <;> simp
theorem av_mx8 (f : ℕ → ℕ) : av (fun d => (f d : ℝ)) s t u ≤ mx8 f := by
  have := av_mono hs ht hu (A := fun d => (f d : ℝ)) (B := fun _ => (mx8 f : ℝ)) fun d h => by exact_mod_cast le_mx8 f h
  exact this.trans (le_of_eq (a3_const _ _ _ _))
theorem av_mulv (T : ℕ) (A : Array (ℕ × ℕ)) (v : ℕ → ℕ) (h : av (fun d => ((A[d]!).1 : ℝ)) s t u ≤ av (fun d => ((A[d]!).2 : ℝ)) s t u) :
    av (fun d => (v d : ℝ)) s t u ≤ mulv T A v := by
  unfold mulv
  extract_lets m
  refine le_trans ?_ (av_mx8 hs ht hu _)
  have k := av_mono hs ht hu (A := fun d => (v d : ℝ) + (((m : ℝ) / 2 ^ 20) * (A[d]!).2 + (-((m : ℝ) / 2 ^ 20)) * (A[d]!).1))
    (B := fun d => ((v d + ((m * (A[d]!).2) >>> 20) + 1 - ((m * (A[d]!).1) >>> 20) : ℕ) : ℝ)) fun d _ => by
      refine le_trans ?_ (sub_safe _ _)
      have a := (lt_shr (m * (A[d]!).2) 20).le
      have b := shr_le (m * (A[d]!).1) 20
      push_cast at a b ⊢; linarith
  refine le_trans ?_ k
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2 ^ 20)
  simp only [av, a3, a2, a1] at this ⊢; linarith

omit hs ht hu in
theorem ite_min {b : Prop} [Decidable b] {x y T : ℕ} (h : (if b then min x y else x) ≤ T) : x ≤ T ∨ y ≤ T := by
  split_ifs at h
  exacts [min_le_iff.1 h, Or.inl h]
/-- a corner is a bound for `c` -/
def Cor.Ok (P : Cor) (c s t u : ℝ) : Prop := c ≤ av (fun d => ((P.u[d]! : ℕ) : ℝ)) s t u ∧ c ≤ av (fun d => ((P.v[d]! : ℕ) : ℝ)) s t u
omit hs ht hu in
theorem Cor.Ok.ite {P : Cor} {c : ℝ} (h : P.Ok c s t u) (b : Prop) [Decidable b] : c ≤ av (fun d => (((if b then P.u else P.v)[d]! : ℕ) : ℝ)) s t u := by
  split_ifs
  exacts [h.1, h.2]
theorem comb_ok {T : ℕ} {deg : Bool} {S : Array ℕ} {A : Array (ℕ × ℕ)} {P Q R : Cor} {a p q r : ℝ} (hS : a ≤ av (fun d => ((S[d]! : ℕ) : ℝ)) s t u)
    (hA : av (fun d => ((A[d]!).1 : ℝ)) s t u ≤ av (fun d => ((A[d]!).2 : ℝ)) s t u) (hP : P.Ok p s t u) (hQ : Q.Ok q s t u) (hR : R.Ok r s t u) :
    ∀ (k r0 : ℕ), comb T deg S A P Q R k r0 ≤ T → r0 ≤ T ∨ a + p + q + r ≤ T
  | 0, r0, h => Or.inl h
  | k + 1, r0, h => by
    rw [comb] at h
    by_cases c : r0 ≤ T
    · exact Or.inl c
    rw [if_neg c] at h
    dsimp only at h
    have hv : a + p + q + r ≤ av (fun d => ((S[d]! + (if bit k 0 = 0 then P.u else P.v)[d]! + (if bit k 1 = 0 then Q.u else Q.v)[d]! + (if bit k 2 = 0 then R.u else R.v)[d]! : ℕ) : ℝ)) s t u := by
      push_cast
      rw [av_add, av_add, av_add]
      have := hP.ite (bit k 0 = 0); have := hQ.ite (bit k 1 = 0); have := hR.ite (bit k 2 = 0)
      linarith
    have h1 := hv.trans (av_mx8 hs ht hu _)
    have h2 := hv.trans (av_mulv hs ht hu T A _ hA)
    rcases comb_ok hS hA hP hQ hR k _ h with h | h
    · rcases min_le_iff.1 h with h | h
      · exact Or.inl h
      · right
        rcases ite_min h with h | h
        · exact h1.trans (by exact_mod_cast h)
        · exact h2.trans (by exact_mod_cast h)
    · exact Or.inr h
end

/-! ## Triangles -/
theorem nblt {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by rw [← Bool.not_eq_true, Nat.blt_eq, not_lt]
/-- the three angles -/
theorem angle {p q w : ℝ} (hp : 0 < p) (hq : 0 < q) (hw : 0 ≤ w) (h1 : p ≤ q + w) (h2 : q ≤ p + w) (h3 : w ≤ p + q) :
    arccos (PartB.cosl p q w) ∈ Set.Icc 0 π ∧ cos (arccos (PartB.cosl p q w)) = PartB.cosl p q w ∧ Law p q w (arccos (PartB.cosl p q w)) := by
  have hpq : 0 < 2 * p * q := by positivity
  have a : -1 ≤ PartB.cosl p q w := by unfold PartB.cosl; rw [le_div_iff₀ hpq]; nlinarith
  have b : PartB.cosl p q w ≤ 1 := by unfold PartB.cosl; rw [div_le_iff₀ hpq]; nlinarith [mul_nonneg (by linarith : 0 ≤ q + w - p) (by linarith : 0 ≤ p + w - q)]
  have c := cos_arccos a b
  refine ⟨⟨arccos_nonneg _, arccos_le_pi _⟩, c, ?_⟩
  unfold Law; rw [c]; unfold PartB.cosl; field_simp; ring

section
variable {D : Dat} {n : ℕ} {c : PartB.Cert} {C0 : ℝ} {S : ℝ → ℝ} {T : ℝ → ℝ → ℝ → ℝ} (H : D.OK n c C0 S T)
include H
theorem Dat.OK.pt_mono {I : Iv} (h : I.good D.m) : D.pt I 0 ≤ D.pt I 1 := by
  have a := I.a_cast h (e := 0) (by norm_num); have b := I.a_cast h (e := 1) (by norm_num)
  have c : (D.pt I 0 : ℝ) ≤ D.pt I 1 := by
    rw [D.pt_cast h (by norm_num), D.pt_cast h (by norm_num)]
    have m : (D.X[I.i]! : ℝ) ≤ D.X[I.i + 1]! := by exact_mod_cast (H.mono _ h.1).le
    have e : I.pl (0 : ℕ) ≤ I.pl (1 : ℕ) := by unfold Iv.pl; gcongr; norm_num
    unfold Dat.at Dat.x
    revert e
    generalize I.pl (0 : ℕ) = u; generalize I.pl (1 : ℕ) = v
    intro e
    have := mul_nonneg (sub_nonneg.2 e) (sub_nonneg.2 m)
    linarith
  exact_mod_cast c
omit H in
theorem Dat.pt_s (D : Dat) {I : Iv} (h : I.good D.m) (s : ℝ) : (1 - s) * (D.pt I 0 : ℝ) + s * D.pt I 1 = 2 ^ 40 * D.at I.i (I.pl s) := by
  rw [D.at_eq I s, D.pt_cast h (by norm_num), D.pt_cast h (by norm_num)]; ring
theorem Dat.OK.pt_mem {I : Iv} (h : I.good D.m) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : (D.pt I 0 : ℝ) ≤ 2 ^ 40 * D.at I.i (I.pl s) ∧ 2 ^ 40 * D.at I.i (I.pl s) ≤ D.pt I 1 := by
  rw [← D.pt_s h]
  have m : (D.pt I 0 : ℝ) ≤ D.pt I 1 := by exact_mod_cast H.pt_mono h
  constructor <;> nlinarith [mul_nonneg hs.1 (sub_nonneg.2 m), mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 m)]

theorem cor_ok {I J K : Iv} (hI : I.good D.m) (hJ : J.good D.m) (hK : K.good D.m) (hji : J.i ≤ I.i) (kI kJ kK : ℕ) {s s' s'' θ : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1) (hs'' : s'' ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc 0 π)
    (hq : 0 < D.at J.i (J.pl s')) (hqp : D.at J.i (J.pl s') ≤ D.at I.i (I.pl s))
    (hw : Law (D.at I.i (I.pl s)) (D.at J.i (J.pl s')) (D.at K.i (K.pl s'')) θ) :
    (∃ U : ℕ → ℕ → ℕ → ℕ, (∀ d < 8, (D.cor I J K kI kJ kK).u[d]! = U (bit d kI) (bit d kJ) (bit d kK)) ∧
      2 ^ 40 * cornerF c T (D.at I.i (I.pl s)) (D.at J.i (J.pl s')) θ + 2 ^ 50 + 2 ^ 56 ≤ a3 (fun e e' e'' => (U e e' e'' : ℝ)) s s' s'') ∧
    (∃ U : ℕ → ℕ → ℕ → ℕ, (∀ d < 8, (D.cor I J K kI kJ kK).v[d]! = U (bit d kI) (bit d kJ) (bit d kK)) ∧
      2 ^ 40 * cornerF c T (D.at I.i (I.pl s)) (D.at J.i (J.pl s')) θ + 2 ^ 50 + 2 ^ 56 ≤ a3 (fun e e' e'' => (U e e' e'' : ℝ)) s s' s'') := by
  have hp := hq.trans_le hqp
  obtain ⟨t0, t1, e, b, t, ht0, ht1, g, hg, hθ'⟩ := rng_ok (θ := θ) H.cos (p0 := D.pt I 0) (p1 := D.pt I 1) (q0 := D.pt J 0) (q1 := D.pt J 1) hs hs'
    (w := 2 ^ 40 * D.at K.i (K.pl s'')) (by rw [D.pt_s hI]; positivity) (by rw [D.pt_s hJ]; positivity) hθ
    (by rw [D.pt_s hI, D.pt_s hJ]; unfold Law at hw ⊢; rw [mul_pow, hw]; ring) (H.pt_mono hI) (H.pt_mono hJ) (H.pt_mem hK hs'').1 (H.pt_mem hK hs'').2
  have : ∃ L neg, D.cor I J K kI kJ kK = D.corW I J K kI kJ kK (D.rng (D.pt I 0) (D.pt I 1) (D.pt J 0) (D.pt J 1) (D.pt K 0) (D.pt K 1)).1
      (D.rng (D.pt I 0) (D.pt I 1) (D.pt J 0) (D.pt J 1) (D.pt K 0) (D.pt K 1)).2 L neg := ⟨_, _, rfl⟩
  obtain ⟨L, neg, h⟩ := this
  rw [h, e]
  exact corW_ok H.cos H.corner hI hJ hK hji (H.pt_mono hK) (H.pt_mono hI) (H.pt_mono hJ) kI kJ kK L neg hs hs' hs'' ht0 ht1 b hg hθ' hq hqp hw

theorem sid_ok {I J K : Iv} (hI : I.good D.m) (hJ : J.good D.m) (hK : K.good D.m) {s t u : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 < D.at I.i (I.pl s)) (hy : 0 < D.at J.i (J.pl t)) (hz : 0 < D.at K.i (K.pl u)) :
    2 ^ 40 * (sideF n c S (D.at I.i (I.pl s)) + sideF n c S (D.at J.i (J.pl t)) + sideF n c S (D.at K.i (K.pl u))) + 3 * 2 ^ 50 ≤
      av (fun d => (((D.sid I J K)[d]! : ℕ) : ℝ)) s t u := by
  rw [av_eq hs ht hu (U := fun e e' e'' => 2 ^ 24 * (((D.M[I.i]!)[2 * (2 ^ I.l + I.j) + e]! : ℝ) + ((D.M[J.i]!)[2 * (2 ^ J.l + J.j) + e']! : ℝ) + ((D.M[K.i]!)[2 * (2 ^ K.l + K.j) + e'']! : ℝ)))
    fun d hd => by unfold Dat.sid; dsimp only; rw [get_map _ hd, Nat.shiftLeft_eq]; push_cast; ring]
  have a := H.side I hI s hs hx; have b := H.side J hJ t ht hy; have c := H.side K hK u hu hz
  simp only [a3, a2, a1, add_zero] at a b c ⊢; linarith

theorem sum_neg {x y z : ℝ} (A2 : cos (arccos (PartB.cosl x y z)) = PartB.cosl x y z) (B2 : cos (arccos (PartB.cosl x z y)) = PartB.cosl x z y)
    (C2 : cos (arccos (PartB.cosl y z x)) = PartB.cosl y z x)
    (h : 2 ^ 40 * (sideF n c S x + sideF n c S y + sideF n c S z + cornerF c T x y (arccos (PartB.cosl x y z)) + cornerF c T x z (arccos (PartB.cosl x z y)) +
      cornerF c T y z (arccos (PartB.cosl y z x))) + 6 * 2 ^ 50 + 3 * 2 ^ 56 ≤ (D.T : ℝ)) : Phi n c C0 S T x y z < 0 := by
  have := H.sum
  unfold Phi
  have E : ∀ p q w : ℝ, cos (arccos (PartB.cosl p q w)) = PartB.cosl p q w → c.P p q (PartB.cosl p q w) + T p q (arccos (PartB.cosl p q w)) / 2 = cornerF c T p q (arccos (PartB.cosl p q w)) := by
    intro p q w h; unfold cornerF; rw [h]
  rw [E _ _ _ A2, E _ _ _ B2, E _ _ _ C2]
  have F : ((S x + c.dg x) + (S y + c.dg y) + (S z + c.dg z)) / (n - 2 : ℝ) = sideF n c S x + sideF n c S y + sideF n c S z := by unfold sideF; ring
  rw [F]
  linarith

/-- **A box with a good bound.** -/
theorem bnd_ok (hT : D.T < 2 ^ 62) {I J K : Iv} (hI : I.good D.m) (hJ : J.good D.m) (hK : K.good D.m) (hji : J.i ≤ I.i) (hkj : K.i ≤ J.i) {s t u x y z : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hx : x = D.at I.i (I.pl s)) (hy : y = D.at J.i (J.pl t)) (hz : z = D.at K.i (K.pl u)) (h0 : 0 < z) (h1 : z ≤ y) (h2 : y ≤ x) (h3 : x ≤ y + z)
    (h : D.bnd I J K ≤ D.T) : Phi n c C0 S T x y z < 0 := by
  have hy0 := h0.trans_le h1
  have hx0 := hy0.trans_le h2
  have ex := H.pt_mem hI hs; have ey := H.pt_mem hJ ht; have ez := H.pt_mem hK hu
  rw [← hx] at ex; rw [← hy] at ey; rw [← hz] at ez
  unfold Dat.bnd at h
  have em : D.emp I J K = false := by
    unfold Dat.emp
    simp only [Bool.or_eq_false_iff, nblt]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : (D.pt I 0 : ℝ) ≤ D.pt J 1 + D.pt K 1 := by linarith
      exact_mod_cast this
    · have : (D.pt J 0 : ℝ) ≤ D.pt I 1 := by linarith
      exact_mod_cast this
    · have : (D.pt K 0 : ℝ) ≤ D.pt J 1 := by linarith
      exact_mod_cast this
  rw [em] at h
  simp only [Bool.false_eq_true, if_false] at h
  obtain ⟨A1, A2, A3⟩ := angle hx0 hy0 h0.le h3 (by linarith) (by linarith)
  obtain ⟨B1, B2, B3⟩ := angle hx0 h0 hy0.le (by linarith) (by linarith) (by linarith)
  obtain ⟨C1, C2, C3⟩ := angle hy0 h0 hx0.le (by linarith) (by linarith) (by linarith)
  have a := cor_ok H hI hJ hK hji 2 1 0 hs ht hu A1 (by rwa [← hy]) (by rwa [← hy, ← hx]) (by rwa [← hx, ← hy, ← hz])
  have b := cor_ok H hI hK hJ (hkj.trans hji) 2 0 1 hs hu ht B1 (by rwa [← hz]) (by rw [← hz, ← hx]; linarith) (by rwa [← hx, ← hy, ← hz])
  have d := cor_ok H hJ hK hI hkj 1 0 2 ht hu hs C1 (by rwa [← hz]) (by rwa [← hz, ← hy]) (by rwa [← hx, ← hy, ← hz])
  have e := sid_ok H hI hJ hK hs ht hu (by rwa [← hx]) (by rwa [← hy]) (by rwa [← hz])
  rw [← hx, ← hy] at a; rw [← hx, ← hz] at b; rw [← hy, ← hz] at d; rw [← hx, ← hy, ← hz] at e
  have a' : (D.cor I J K 2 1 0).Ok (2 ^ 40 * cornerF c T x y (arccos (PartB.cosl x y z)) + 2 ^ 50 + 2 ^ 56) s t u := by
    obtain ⟨⟨U, u1, u2⟩, ⟨V, v1, v2⟩⟩ := a
    constructor
    · rw [av_eq hs ht hu (U := fun e e' e'' => (U e e' e'' : ℝ)) fun d hd => by exact_mod_cast u1 d hd]; exact u2
    · rw [av_eq hs ht hu (U := fun e e' e'' => (V e e' e'' : ℝ)) fun d hd => by exact_mod_cast v1 d hd]; exact v2
  have b' : (D.cor I K J 2 0 1).Ok (2 ^ 40 * cornerF c T x z (arccos (PartB.cosl x z y)) + 2 ^ 50 + 2 ^ 56) s t u := by
    obtain ⟨⟨U, u1, u2⟩, ⟨V, v1, v2⟩⟩ := b
    constructor
    · rw [av_eq hs ht hu (U := fun e e' e'' => (U e e'' e' : ℝ)) fun d hd => by exact_mod_cast u1 d hd]; refine u2.trans (le_of_eq ?_); simp only [a3, a2, a1]; ring
    · rw [av_eq hs ht hu (U := fun e e' e'' => (V e e'' e' : ℝ)) fun d hd => by exact_mod_cast v1 d hd]; refine v2.trans (le_of_eq ?_); simp only [a3, a2, a1]; ring
  have d' : (D.cor J K I 1 0 2).Ok (2 ^ 40 * cornerF c T y z (arccos (PartB.cosl y z x)) + 2 ^ 50 + 2 ^ 56) s t u := by
    obtain ⟨⟨U, u1, u2⟩, ⟨V, v1, v2⟩⟩ := d
    constructor
    · rw [av_eq hs ht hu (U := fun e e' e'' => (U e' e'' e : ℝ)) fun d hd => by exact_mod_cast u1 d hd]; refine u2.trans (le_of_eq ?_); simp only [a3, a2, a1]; ring
    · rw [av_eq hs ht hu (U := fun e e' e'' => (V e' e'' e : ℝ)) fun d hd => by exact_mod_cast v1 d hd]; refine v2.trans (le_of_eq ?_); simp only [a3, a2, a1]; ring
  have hA : av (fun d => (((D.len I J K)[d]!).1 : ℝ)) s t u ≤ av (fun d => (((D.len I J K)[d]!).2 : ℝ)) s t u := by
    rw [av_eq hs ht hu (U := fun e _ _ => (D.pt I e : ℝ)) fun d hd => by unfold Dat.len; rw [get_map _ hd],
      av_eq hs ht hu (U := fun _ e' e'' => (D.pt J e' + D.pt K e'' : ℝ)) fun d hd => by unfold Dat.len; rw [get_map _ hd]; push_cast; rfl]
    have p1 := D.pt_s hI s; have p2 := D.pt_s hJ t; have p3 := D.pt_s hK u
    rw [← hx] at p1; rw [← hy] at p2; rw [← hz] at p3
    simp only [a3, a2, a1]; linarith
  rcases comb_ok hs ht hu e hA a' b' d' _ _ h with h | h
  · exact absurd h (by rw [Nat.shiftLeft_eq]; omega)
  · exact sum_neg H A2 B2 C2 (by linarith)
end
end SigmaFifteen.Tri
