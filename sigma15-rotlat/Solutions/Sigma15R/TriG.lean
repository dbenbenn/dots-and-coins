import Solutions.Sigma15R.TriW
import Solutions.Sigma15.TriF
/-! # Triangles with far sides: the boxes of the program -/
set_option autoImplicit false
namespace SigmaFifteen.FarR
open SigmaFourteen SigmaFifteen SigmaFifteen.Tri Real

/-! ## Cells of the lists -/
theorem cov_ok : ∀ {l : List (ℕ × ℕ × ℤ)} {p b : ℕ} {v : ℤ}, cov l p b = some v → ∀ z : ℝ, (p : ℝ) ≤ 2 ^ 40 * z → 2 ^ 40 * z ≤ b → ∃ c ∈ l, InCell c z ∧ c.2.2 ≤ v
  | [], p, b, v, h => by simp [cov] at h
  | c :: l, p, b, v, h => by
    intro z h0 h1
    rw [cov] at h
    split_ifs at h with q r
    · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at q
      rw [Nat.ble_eq] at r
      have q1 : (c.1 : ℝ) * 4096 ≤ p := by exact_mod_cast q.1
      have r1 : (b : ℝ) ≤ c.2.1 * 4096 := by exact_mod_cast r
      refine ⟨c, List.mem_cons_self, ⟨?_, ?_⟩, by simp only [Option.some.injEq] at h; exact h.le⟩
      · rw [div_le_iff₀ (by positivity)]; norm_num at *; linarith
      · rw [le_div_iff₀ (by positivity)]; norm_num at *; linarith
    · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at q
      have q1 : (c.1 : ℝ) * 4096 ≤ p := by exact_mod_cast q.1
      split at h
      · exact absurd h (by simp)
      · rename_i w e
        simp only [Option.some.injEq] at h
        rcases le_total (2 ^ 40 * z) (((c.2.1 * 4096 : ℕ) : ℝ)) with k | k
        · refine ⟨c, List.mem_cons_self, ⟨?_, ?_⟩, by rw [← h]; exact le_max_left _ _⟩
          · rw [div_le_iff₀ (by positivity)]; norm_num at *; linarith
          · rw [le_div_iff₀ (by positivity)]; push_cast at k; norm_num at *; linarith
        · obtain ⟨d, hd, i, j⟩ := cov_ok e z k h1
          exact ⟨d, List.mem_cons_of_mem _ hd, i, by rw [← h]; exact j.trans (le_max_right _ _)⟩
    · obtain ⟨d, hd, i, j⟩ := cov_ok h z h0 h1
      exact ⟨d, List.mem_cons_of_mem _ hd, i, j⟩

/-! ## Maxima over the blocks -/
theorem cmx_ok (D : Dat) (I J : Iv) (t0 e e' : ℕ) (zs : Array ℕ) : ∀ n s z : ℕ, z ≤ cmx D I J t0 e e' zs n s z ∧
    ∀ b, s ≤ b → b < s + n → mx (D.irow I J e e' (max t0 (32 * b)) (32 * b + 33 - max t0 (32 * b))) (32 * b + 33 - max t0 (32 * b)) 0 0 + zs[b]! <<< 24 ≤ cmx D I J t0 e e' zs n s z
  | 0, s, z => ⟨le_rfl, fun b h h' => by omega⟩
  | n + 1, s, z => by
    rw [cmx]
    obtain ⟨h1, h2⟩ := cmx_ok D I J t0 e e' zs n (s + 1) (max z (mx (D.irow I J e e' (max t0 (32 * s)) (32 * s + 33 - max t0 (32 * s))) (32 * s + 33 - max t0 (32 * s)) 0 0 + zs[s]! <<< 24))
    refine ⟨(le_max_left _ _).trans h1, fun b hb hb' => ?_⟩
    rcases Nat.eq_or_lt_of_le hb with q | q
    · subst q; exact (le_max_right _ _).trans h1
    · exact h2 b q (by omega)

theorem lnv_cast (P : Array ℤ) {I : Iv} {m : ℕ} (hI : I.good m) {e : ℕ} (he : e < 2) :
    (lnv P I e : ℝ) = 2 ^ 24 * ((1 - I.pl e) * P[I.i]! + I.pl e * P[I.i + 1]!) := by
  obtain ⟨h1, h2⟩ := I.a_cast hI he
  unfold lnv; push_cast [Nat.cast_sub h2]; rw [h1]; ring

section
variable {D : Dat} {c : PartB.Cert} {C0 : ℝ} {S : ℝ → ℝ} {T : ℝ → ℝ → ℝ → ℝ} (H : D.OK 15 c C0 S T)
  {P : Array ℤ} {t : ℕ → ℝ} (hP : ∀ i, i + 1 < D.m → ∀ a ∈ Set.Icc (0 : ℝ) 1, 2 ^ 16 * Pf c t (D.at i a) ≤ (1 - a) * P[i]! + a * P[i + 1]!)
include H hP

/-- side and kernel to a far point on a part, at the ends -/
theorem ends_ok {I : Iv} (hI : I.good D.m) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 < D.at I.i (I.pl s)) :
    2 ^ 40 * (sideF 15 c S (D.at I.i (I.pl s))) + 2 ^ 50 ≤ a1 (fun e => 2 ^ 24 * (sde D I e : ℝ)) s ∧
    2 ^ 40 * Pf c t (D.at I.i (I.pl s)) ≤ a1 (fun e => (lnv P I e : ℝ)) s := by
  constructor
  · have := H.side I hI s hs h0
    unfold a1 sde; push_cast at this ⊢; simp only [add_zero]; linarith
  · have pm : I.pl s ∈ Set.Icc (0 : ℝ) 1 := Tri.K.pl_mem hI hs
    have := hP I.i hI.1 _ pm
    unfold a1; dsimp only; rw [lnv_cast P hI (show 0 < 2 by norm_num), lnv_cast P hI (show 1 < 2 by norm_num)]
    have e := I.pl_eq s
    rw [e] at this ⊢
    push_cast at this ⊢; linarith

omit hP in
/-- the angle of a triangle with a far side -/
theorem ang0_ok {I J : Iv} (hI : I.good D.m) (hJ : J.good D.m) {s s' x : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1)
    (hy : 0 < D.at I.i (I.pl s)) (hz : 0 < D.at J.i (J.pl s')) (hx : 56 < x) (hyx : D.at I.i (I.pl s) ≤ x) (hzx : D.at J.i (J.pl s') ≤ x) (hxs : x ≤ D.at I.i (I.pl s) + D.at J.i (J.pl s')) :
    ∃ t : ℕ, ang0 D I J ≤ t ∧ t < 1024 ∧ ∃ g ∈ Set.Icc (0 : ℝ) 1, ang (D.at I.i (I.pl s)) (D.at J.i (J.pl s')) x = (t + g) * st := by
  obtain ⟨A1, -, A3⟩ := angle hy hz (by linarith) (by linarith) (by linarith) hxs
  have eI := D.pt_s hI s; have eJ := D.pt_s hJ s'
  have h := dn_ok (θ := ang (D.at I.i (I.pl s)) (D.at J.i (J.pl s')) x) H.cos (p0 := D.pt I 0) (p1 := D.pt I 1) (q0 := D.pt J 0) (q1 := D.pt J 1) hs hs'
    (w := 2 ^ 40 * x) (by rw [eI]; positivity) (by rw [eJ]; positivity) A1 (by rw [eI, eJ]; unfold Law at A3 ⊢; rw [mul_pow, A3]; unfold ang; ring) (w0 := W56) (by unfold W56; push_cast; linarith)
    14 (min 1023 (min (min (guess (D.pt I 0) (D.pt J 0) W56) (guess (D.pt I 0) (D.pt J 1) W56)) (min (guess (D.pt I 1) (D.pt J 0) W56) (guess (D.pt I 1) (D.pt J 1) W56))).toUInt64.toNat) 1 (by omega)
  refine step_of (by unfold ang0; dsimp only; omega) ?_ (A1.2.trans (le_of_eq (by unfold st; push_cast; ring)))
  refine le_trans ?_ h.2
  unfold ang0; dsimp only
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right _ _) st_pos.le

variable {t1 t2 t3 B : ℤ} {E J' : List (ℕ × ℕ × ℤ)}
omit H hP in
theorem at_cov (l : List (ℕ × ℕ × ℤ)) {I : Iv} (H : D.OK 15 c C0 S T) (hI : I.good D.m) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : At l (cov l (D.pt I 0) (D.pt I 1)) (D.at I.i (I.pl s)) := by
  intro e he
  have := H.pt_mem hI hs
  exact cov_ok he _ this.1 this.2

theorem box1_ok {C : FarC} (F : FarBounds C.t1 C.t2 C.t3 C.B C.E C.J) {K : ℤ} (hK : 2 ^ 16 * (base c C0 + dgf c t) - 6 * 2 ^ 26 ≤ K)
    {I J : Iv} (hI : I.good D.m) (hJ : J.good D.m) (hji : J.i ≤ I.i) (h : box1 D P C K I J = true)
    {s s' x : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1) (hz : 0 < D.at J.i (J.pl s')) (hzy : D.at J.i (J.pl s') ≤ D.at I.i (I.pl s))
    (hx : 56 < x) (hyx : D.at I.i (I.pl s) ≤ x) (hxs : x ≤ D.at I.i (I.pl s) + D.at J.i (J.pl s')) (α β : ℝ) :
    base c C0 + dgf c t + (s3 x + v3 x (D.at I.i (I.pl s)) α + v3 x (D.at J.i (J.pl s')) β) + 2 * sideF 15 c S (D.at I.i (I.pl s)) + 2 * sideF 15 c S (D.at J.i (J.pl s')) +
      2 * Pf c t (D.at I.i (I.pl s)) + 2 * Pf c t (D.at J.i (J.pl s')) + 2 * cornerF c T (D.at I.i (I.pl s)) (D.at J.i (J.pl s')) (ang (D.at I.i (I.pl s)) (D.at J.i (J.pl s')) x) < 0 := by
  have hy := hz.trans_le hzy
  have mI := H.pt_mem hI hs; have mJ := H.pt_mem hJ hs'
  unfold box1 at h; dsimp only at h
  simp only [Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exfalso
    have : ((D.pt I 1 : ℕ) : ℝ) + (D.pt J 1 : ℕ) ≤ 61572651155456 := by exact_mod_cast h
    linarith [mI.2, mJ.2]
  · exfalso
    have : ((D.pt I 1 : ℕ) : ℝ) < (D.pt J 0 : ℕ) := by exact_mod_cast h
    linarith [mI.2, mJ.1]
  obtain ⟨k, k0, k1, g, hg, hθ⟩ := ang0_ok H hI hJ hs hs' hy hz hx hyx (hzy.trans hyx) hxs
  have far := far_one F hx (at_cov C.E H hI hs) (at_cov C.E H hJ hs') α β
  generalize hG : min (gOne C.t1 C.t3 C.B (cov C.E (D.pt I 0) (D.pt I 1))) (gOne C.t1 C.t3 C.B (cov C.E (D.pt J 0) (D.pt J 1))) = G at *
  generalize ang0 D I J = t0 at *
  generalize hzs : ((Array.range 32).map fun s => if s < t0 / 32 then 0 else D.Z I.i I.l I.j J.i J.l J.j (max t0 (32 * s)) (32 * s + 32)) = zs at *
  have hb : k / 32 < 32 := by omega
  have z1 : zs[k / 32]! = D.Z I.i I.l I.j J.i J.l J.j (max t0 (32 * (k / 32))) (32 * (k / 32) + 32) := by
    rw [← hzs, get_map _ hb, if_neg (by omega)]
  have cor := cor2 H hI hJ hji hs hs' (t0 := max t0 (32 * (k / 32))) (t := k) (t1 := 32 * (k / 32) + 32) (by omega) (by omega) (by omega) hg hθ rfl rfl hz hzy
  obtain ⟨a1', a2'⟩ := ends_ok H hP hI hs hy
  obtain ⟨b1', b2'⟩ := ends_ok H hP hJ hs' hz
  -- the vertices
  have key : a2 (fun e e' => 2 * (((1 - g) * (D.rv I J e e' k : ℝ) + g * (D.rv I J e e' (k + 1) : ℝ)) + 2 ^ 24 * (zs[k / 32]! : ℝ) + 2 ^ 24 * (sde D I e : ℝ) + 2 ^ 24 * (sde D J e' : ℝ) + lnv P I e + lnv P J e') + (K + G) * 2 ^ 24) s s' ≤
      a2 (fun _ _ => -1) s s' := by
    refine a2_mono hs hs' fun e he e' he' => ?_
    have v := h e he e' he'
    have w := (cmx_ok D I J t0 e e' zs (32 - t0 / 32) (t0 / 32) 0).2 (k / 32) (by omega) (by omega)
    generalize cmx D I J t0 e e' zs (32 - t0 / 32) (t0 / 32) 0 = V at *
    have r : ∀ u, max t0 (32 * (k / 32)) ≤ u → u ≤ 32 * (k / 32) + 32 → D.rv I J e e' u + zs[k / 32]! <<< 24 ≤ V := fun u u0 u1 => by
      refine le_trans (Nat.add_le_add_right ?_ _) w
      have := (mx_le (D.irow I J e e' (max t0 (32 * (k / 32))) (32 * (k / 32) + 33 - max t0 (32 * (k / 32)))) (32 * (k / 32) + 33 - max t0 (32 * (k / 32))) 0 0).2 (u - max t0 (32 * (k / 32))) (Nat.zero_le _) (by omega)
      rwa [irow_get _ _ _ _ _ _ _ (by omega), Nat.add_sub_cancel' u0] at this
    have r0 := (Nat.cast_le (α := ℝ)).2 (r k (by omega) (by omega)); have r1 := (Nat.cast_le (α := ℝ)).2 (r (k + 1) (by omega) (by omega))
    rw [Nat.shiftLeft_eq] at r0 r1
    push_cast at r0 r1
    have m0 := mul_le_mul_of_nonneg_left r0 (by linarith [hg.2] : (0 : ℝ) ≤ 1 - g); have m1 := mul_le_mul_of_nonneg_left r1 hg.1
    have v' : 2 * ((V : ℤ) + (((sde D I e + sde D J e') <<< 24 : ℕ) : ℤ) + lnv P I e + lnv P J e') + (K + G) * 16777216 ≤ -1 := by
      push_cast at v ⊢; omega
    rw [Nat.shiftLeft_eq] at v'
    have v'' : 2 * ((V : ℝ) + (((sde D I e + sde D J e') * 2 ^ 24 : ℕ) : ℝ) + lnv P I e + lnv P J e') + (K + G) * 16777216 ≤ -1 := by exact_mod_cast v'
    push_cast at v''; norm_num at v'' m0 m1 ⊢; linarith
  rw [← z1] at cor
  have far' : 2 ^ 16 * (s3 x + v3 x (D.at I.i (I.pl s)) α + v3 x (D.at J.i (J.pl s')) β) ≤ G := by
    rw [le_div_iff₀ (by positivity)] at far; linarith
  simp only [a2, a1] at key cor a1' a2' b1' b2'
  nlinarith
end
end SigmaFifteen.FarR
