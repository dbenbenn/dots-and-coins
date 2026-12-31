import Solutions.Sigma15.TriB1
/-! # Triangles: the two majorants of a corner -/
set_option autoImplicit false
namespace SigmaFifteen.Tri
open Real

theorem Iv.a_cast {I : Iv} {m : ℕ} (h : I.good m) {e : ℕ} (he : e < 2) : (I.a e : ℝ) = 4096 * I.pl e ∧ I.a e ≤ 4096 := by
  obtain ⟨-, h1, h2⟩ := h
  have e1 : 2 ^ I.l * 2 ^ (12 - I.l) = 4096 := by rw [← pow_add, show I.l + (12 - I.l) = 12 by omega]; norm_num
  constructor
  · have e2 : (2 : ℝ) ^ I.l * 2 ^ (12 - I.l) = 4096 := by exact_mod_cast e1
    unfold Iv.a Iv.pl; push_cast
    rw [← e2]; field_simp
  · unfold Iv.a; rw [← e1]; exact Nat.mul_le_mul_right _ (by omega)
theorem Dat.pt_cast (D : Dat) {I : Iv} {m : ℕ} (h : I.good m) {e : ℕ} (he : e < 2) : (D.pt I e : ℝ) = 2 ^ 40 * D.at I.i (I.pl e) := by
  obtain ⟨h1, h2⟩ := I.a_cast h he
  unfold Dat.pt Dat.at Dat.x; push_cast [Nat.cast_sub h2]; rw [h1]; ring
theorem Iv.pl_eq (I : Iv) (s : ℝ) : I.pl s = (1 - s) * I.pl (0 : ℕ) + s * I.pl (1 : ℕ) := by unfold Iv.pl; push_cast; ring
theorem Dat.at_eq (D : Dat) (I : Iv) (s : ℝ) : D.at I.i (I.pl s) = (1 - s) * D.at I.i (I.pl (0 : ℕ)) + s * D.at I.i (I.pl (1 : ℕ)) := by
  rw [I.pl_eq s]; unfold Dat.at; ring
theorem Dat.bil_eq (D : Dat) (I J : Iv) (t : ℕ) (s s' : ℝ) :
    D.bil I.i J.i t (I.pl s) (J.pl s') = a2 (fun e e' => D.bil I.i J.i t (I.pl e) (J.pl e')) s s' := by
  rw [I.pl_eq s, J.pl_eq s']; unfold a2 a1 Dat.bil; ring

theorem get_map {α : Type} [Inhabited α] (f : ℕ → α) {n d : ℕ} (h : d < n) : ((Array.range n).map f)[d]! = f d := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp
theorem bit_lt (d k : ℕ) : bit d k < 2 := by unfold bit; exact Nat.lt_succ_of_le (Nat.and_le_right)
theorem bit_idx {e e' : ℕ} (h : e < 2) (h' : e' < 2) : 2 * e + e' < 4 ∧ bit (2 * e + e') 1 = e ∧ bit (2 * e + e') 0 = e' := by
  interval_cases e <;> interval_cases e' <;> decide

theorem shr_le (a k : ℕ) : ((a >>> k : ℕ) : ℝ) ≤ a / 2 ^ k := by
  rw [Nat.shiftRight_eq_div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self a (2 ^ k)
theorem lt_shr (a k : ℕ) : (a : ℝ) / 2 ^ k < (a >>> k : ℕ) + 1 := by
  rw [Nat.shiftRight_eq_div_pow, div_lt_iff₀ (by positivity)]
  have h : a < (a / 2 ^ k + 1) * 2 ^ k := by rw [mul_comm]; exact Nat.lt_mul_div_succ a (by positivity)
  exact_mod_cast h
/-- subtraction of natural numbers is on the safe side -/
theorem sub_safe (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  have : a ≤ (a - b) + b := by omega
  have : (a : ℝ) ≤ ((a - b : ℕ) : ℝ) + b := by exact_mod_cast this
  linarith

/-- squares of the points of `[w0, w1]` -/
theorem sqU_ok (L w0 w1 : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (L : ℝ) / 2 ^ 81 * ((1 - s) * w0 + s * w1) ^ 2 ≤ a1 (fun e => (sqU L w0 w1 e : ℝ)) s := by
  have h : ∀ e < 2, (L : ℝ) / 2 ^ 81 * (if e = 0 then (w0 : ℝ) else w1) ^ 2 ≤ sqU L w0 w1 e := fun e he => by
    unfold sqU
    interval_cases e
    · have := (lt_shr (L * (w0 * w0)) 81).le; simp only [if_true]; push_cast at this ⊢; linarith
    · have := (lt_shr (L * (w1 * w1)) 81).le; simp only [one_ne_zero, if_false]; push_cast at this ⊢; linarith
  refine le_trans ?_ (a1_mono hs h)
  simp only [a1, if_true, one_ne_zero, if_false]
  have := mul_le_mul_of_nonneg_left (sq_le_chord hs (w0 : ℝ) w1) (by positivity : (0 : ℝ) ≤ (L : ℝ) / 2 ^ 81)
  linarith
theorem sqL_ok (L : ℕ) {w0 w1 : ℕ} (hw : w0 ≤ w1) {s : ℝ} :
    s ∈ Set.Icc (0 : ℝ) 1 → a1 (fun e => (sqL L w0 w1 e : ℝ)) s ≤ (L : ℝ) / 2 ^ 81 * ((1 - s) * w0 + s * w1) ^ 2 := fun hs => by
  by_cases c : w1 ≤ 3 * w0
  · have h : ∀ e < 2, (sqL L w0 w1 e : ℝ) ≤ (L : ℝ) / 2 ^ 81 * ((if e = 0 then (w0 : ℝ) else w1) ^ 2 - ((w1 : ℝ) - w0) ^ 2 / 4) := fun e he => by
      unfold sqL
      simp only [c, if_true]
      refine (shr_le _ _).trans (le_of_eq ?_)
      have k : (w1 - w0) * (w1 - w0) ≤ 4 * (w0 * w0) := by
        have : w1 - w0 ≤ 2 * w0 := by omega
        calc _ ≤ (2 * w0) * (2 * w0) := Nat.mul_le_mul this this
          _ = _ := by ring
      have k' : w0 * w0 ≤ w1 * w1 := Nat.mul_le_mul hw hw
      interval_cases e
      · simp only [if_true]; push_cast [Nat.cast_sub k, Nat.cast_sub hw]; ring
      · simp only [one_ne_zero, if_false]; push_cast [Nat.cast_sub (k.trans (Nat.mul_le_mul_left 4 k')), Nat.cast_sub hw]; ring
    refine (a1_mono hs h).trans ?_
    simp only [a1, if_true, one_ne_zero, if_false]
    have := mul_le_mul_of_nonneg_left (chord_le_sq s (w0 : ℝ) w1) (by positivity : (0 : ℝ) ≤ (L : ℝ) / 2 ^ 81)
    linarith
  · simp only [sqL, c, if_false, a1, Nat.cast_zero, mul_zero, add_zero]
    positivity

theorem vert_alg {x c k g u0 u1 v b0 b1 h : ℝ} (hg : 0 ≤ g) (hg' : 0 ≤ 1 - g) (k0 : 0 ≤ k) (k2 : k ≤ c + 1)
    (o0 : b0 ≤ x + 2 ^ 20 - c * 2 ^ 20 + k * 2 ^ 20 * u0) (o1 : b1 ≤ x + 2 ^ 20 - c * 2 ^ 20 + k * 2 ^ 20 * u1)
    (ch : (1 - g) * u0 + g * u1 ≤ v + h) (hh : h * 2 ^ 20 ≤ 2) : (1 - g) * b0 + g * b1 ≤ x + 1048578 - c * 1048574 + k * (2 ^ 20 * v) := by
  have a0 := mul_le_mul_of_nonneg_left o0 hg'
  have a1 := mul_le_mul_of_nonneg_left o1 hg
  have a2 := mul_le_mul_of_nonneg_left ch (by positivity : 0 ≤ k * 2 ^ 20)
  have a3 := mul_le_mul_of_nonneg_left hh k0
  have e : (1 - g) * (x + 2 ^ 20 - c * 2 ^ 20 + k * 2 ^ 20 * u0) + g * (x + 2 ^ 20 - c * 2 ^ 20 + k * 2 ^ 20 * u1) = x + 2 ^ 20 - c * 2 ^ 20 + k * 2 ^ 20 * ((1 - g) * u0 + g * u1) := by ring
  have e2 : k * 2 ^ 20 * (v + h) = k * (2 ^ 20 * v) + k * (h * 2 ^ 20) := by ring
  linarith
theorem one_alg {x c k C u b : ℝ} (hx : b + c * C ≤ x) (h0 : 0 ≤ c) (hC : 2 ^ 20 * (1 - u) ≤ C) (k1 : c ≤ k) (k2 : k ≤ c + 1) (hu : |u| ≤ 1) :
    b ≤ x + 2 ^ 20 - c * 2 ^ 20 + k * 2 ^ 20 * u := by
  have a := mul_le_mul_of_nonneg_left hC h0
  have z : (c - k) * u ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_one₀ (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) hu
  linarith

section
variable {D : Dat} {c : SigmaFourteen.PartB.Cert} {T : ℝ → ℝ → ℝ → ℝ}
/-- the clause of `Dat.OK` about corners -/
def Dat.CorOK (D : Dat) (c : SigmaFourteen.PartB.Cert) (T : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (I J : Iv), I.good D.m → J.good D.m → J.i ≤ I.i → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ t0 t t1 : ℕ, t0 ≤ t → t < t1 → t1 ≤ 1024 →
    ∀ g ∈ Set.Icc (0 : ℝ) 1, 0 < D.at J.i (J.pl s') → D.at J.i (J.pl s') ≤ D.at I.i (I.pl s) →
    2 ^ 16 * cornerF c T (D.at I.i (I.pl s)) (D.at J.i (J.pl s')) ((t + g) * Real.pi / 1024) + 2 ^ 26 ≤
      (1 - g) * D.bil I.i J.i t (I.pl s) (J.pl s') + g * D.bil I.i J.i (t + 1) (I.pl s) (J.pl s') + D.Z I.i I.l I.j J.i J.l J.j t0 t1

/-- the interpolated row in the program -/
theorem row_cast (D : Dat) {I J : Iv} (hI : I.good D.m) (hJ : J.good D.m) {e e' : ℕ} (he : e < 2) (he' : e' < 2) (t : ℕ) :
    (((4096 - I.a e) * (4096 - J.a e') * (D.F[pid I.i J.i]!)[t]! + (4096 - I.a e) * J.a e' * (D.F[pid I.i (J.i + 1)]!)[t]! +
      I.a e * (4096 - J.a e') * (D.F[pid (I.i + 1) J.i]!)[t]! + I.a e * J.a e' * (D.F[pid (I.i + 1) (J.i + 1)]!)[t]! : ℕ) : ℝ) =
      2 ^ 24 * D.bil I.i J.i t (I.pl e) (J.pl e') := by
  obtain ⟨h1, h2⟩ := I.a_cast hI he
  obtain ⟨h3, h4⟩ := J.a_cast hJ he'
  unfold Dat.bil Dat.f; push_cast [Nat.cast_sub h2, Nat.cast_sub h4]; rw [h1, h3]; ring

theorem corW_ok (hC : D.CosOK) (hc : D.CorOK c T) {I J K : Iv} (hI : I.good D.m) (hJ : J.good D.m) (hK : K.good D.m) (hji : J.i ≤ I.i) (hKm : D.pt K 0 ≤ D.pt K 1)
    (hIm : D.pt I 0 ≤ D.pt I 1) (hJm : D.pt J 0 ≤ D.pt J 1) (kI kJ kK : ℕ) (L : ℕ) (neg : Bool) {s s' s'' θ g : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1) (hs'' : s'' ∈ Set.Icc (0 : ℝ) 1) {t0 t t1 : ℕ} (h0 : t0 ≤ t) (h1 : t < t1) (ht : t1 ≤ 1024)
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (hθ : θ = (t + g) * st) (hq : 0 < D.at J.i (J.pl s')) (hqp : D.at J.i (J.pl s') ≤ D.at I.i (I.pl s))
    (hw : Law (D.at I.i (I.pl s)) (D.at J.i (J.pl s')) (D.at K.i (K.pl s'')) θ) :
    (∃ U : ℕ → ℕ → ℕ → ℕ, (∀ d < 8, (D.corW I J K kI kJ kK t0 t1 L neg).u[d]! = U (bit d kI) (bit d kJ) (bit d kK)) ∧
      2 ^ 40 * cornerF c T (D.at I.i (I.pl s)) (D.at J.i (J.pl s')) θ + 2 ^ 50 + 2 ^ 56 ≤ a3 (fun e e' e'' => (U e e' e'' : ℝ)) s s' s'') ∧
    (∃ U : ℕ → ℕ → ℕ → ℕ, (∀ d < 8, (D.corW I J K kI kJ kK t0 t1 L neg).v[d]! = U (bit d kI) (bit d kJ) (bit d kK)) ∧
      2 ^ 40 * cornerF c T (D.at I.i (I.pl s)) (D.at J.i (J.pl s')) θ + 2 ^ 50 + 2 ^ 56 ≤ a3 (fun e e' e'' => (U e e' e'' : ℝ)) s s' s'') := by
  have H := hc I J hI hJ hji s hs s' hs' t0 t t1 h0 h1 ht g hg hq hqp
  rw [show ((t : ℝ) + g) * π / 1024 = θ by rw [hθ]; unfold st; ring] at H
  set G := cornerF c T (D.at I.i (I.pl s)) (D.at J.i (J.pl s')) θ
  set p := D.at I.i (I.pl s) with hp
  set q := D.at J.i (J.pl s') with hqd
  set w := D.at K.i (K.pl s'') with hwd
  -- the loops
  let cc : ℕ → ℕ → ℕ := fun e e' => (L * ((if e = 0 then D.pt I 0 else D.pt I 1) * (if e' = 0 then D.pt J 0 else D.pt J 1))) >>> 100
  let X : ℕ → ℕ → ℕ × ℕ := fun e e' => lp (D.F[pid I.i J.i]!) (D.F[pid I.i (J.i + 1)]!) (D.F[pid (I.i + 1) J.i]!) (D.F[pid (I.i + 1) (J.i + 1)]!) D.C
    ((4096 - I.a e) * (4096 - J.a e')) ((4096 - I.a e) * J.a e') (I.a e * (4096 - J.a e')) (I.a e * J.a e') (cc e e') neg (t1 + 1 - t0) t0 0 0
  let Z := D.Z I.i I.l I.j J.i J.l J.j t0 t1 <<< 24
  have hZ : (Z : ℝ) = 2 ^ 24 * (D.Z I.i I.l I.j J.i J.l J.j t0 t1 : ℝ) := by simp only [Z, Nat.shiftLeft_eq]; push_cast; ring
  have hX : ∀ e : ℕ, e < 2 → ∀ e' : ℕ, e' < 2 → ∀ i, t0 ≤ i → i ≤ t1 → 2 ^ 24 * D.bil I.i J.i i (I.pl e) (J.pl e') ≤ (X e e').1 ∧
      2 ^ 24 * D.bil I.i J.i i (I.pl e) (J.pl e') + (cc e e' : ℝ) * D.C[if neg then 1024 - i else i]! ≤ (X e e').2 := fun e he e' he' i a b => by
    rw [← row_cast D hI hJ he he' i]
    obtain ⟨x, y⟩ := (lp_le (D.F[pid I.i J.i]!) (D.F[pid I.i (J.i + 1)]!) (D.F[pid (I.i + 1) J.i]!) (D.F[pid (I.i + 1) (J.i + 1)]!) D.C
      ((4096 - I.a e) * (4096 - J.a e')) ((4096 - I.a e) * J.a e') (I.a e * (4096 - J.a e')) (I.a e * J.a e') (cc e e') neg (t1 + 1 - t0) t0 0 0).2.2 i a (by omega)
    exact ⟨by exact_mod_cast x, by exact_mod_cast y⟩
  -- the inequality at the point
  have H' : 2 ^ 40 * G + 2 ^ 50 ≤ a2 (fun e e' => (1 - g) * (2 ^ 24 * D.bil I.i J.i t (I.pl e) (J.pl e')) + g * (2 ^ 24 * D.bil I.i J.i (t + 1) (I.pl e) (J.pl e'))) s s' + Z := by
    rw [D.bil_eq I J t s s', D.bil_eq I J (t + 1) s s'] at H
    rw [hZ]; simp only [a2, a1] at H ⊢; linarith
  have hg' : (0 : ℝ) ≤ 1 - g := by linarith [hg.2]
  constructor
  · refine ⟨fun e e' _ => (X e e').1 + Z + B56, fun d hd => ?_, ?_⟩
    · unfold Dat.corW; dsimp only
      obtain ⟨b1, b2, b3⟩ := bit_idx (bit_lt d kI) (bit_lt d kJ)
      rw [get_map _ hd, get_map _ b1, b2, b3]
    · have := a2_mono hs hs' (f := fun e e' => (1 - g) * (2 ^ 24 * D.bil I.i J.i t (I.pl e) (J.pl e')) + g * (2 ^ 24 * D.bil I.i J.i (t + 1) (I.pl e) (J.pl e')))
        (g := fun e e' => ((X e e').1 : ℝ)) (fun e he e' he' => by
          have x1 := mul_le_mul_of_nonneg_left (hX e he e' he' t h0 (by omega)).1 hg'
          have x2 := mul_le_mul_of_nonneg_left (hX e he e' he' (t + 1) (by omega) (by omega)).1 hg.1
          linarith)
      have H2 := H'.trans (add_le_add this le_rfl)
      simp only [a3, a2, a1, B56] at H2 ⊢; push_cast at H2 ⊢; linarith
  · -- with the multiplier
    let κ : ℕ → ℕ → ℝ := fun e e' => (L : ℝ) / 2 ^ 20 * (D.at I.i (I.pl e) * D.at J.i (J.pl e'))
    have hκ0 : ∀ e : ℕ, e < 2 → ∀ e' : ℕ, e' < 2 → (cc e e' : ℝ) ≤ κ e e' ∧ κ e e' ≤ cc e e' + 1 := fun e he e' he' => by
      have e1 : κ e e' = ((L * ((if e = 0 then D.pt I 0 else D.pt I 1) * (if e' = 0 then D.pt J 0 else D.pt J 1)) : ℕ) : ℝ) / 2 ^ 100 := by
        have a1 : ((if e = 0 then D.pt I 0 else D.pt I 1 : ℕ) : ℝ) = 2 ^ 40 * D.at I.i (I.pl e) := by
          interval_cases e
          · simpa using D.pt_cast hI (e := 0) (by norm_num)
          · simpa using D.pt_cast hI (e := 1) (by norm_num)
        have a2 : ((if e' = 0 then D.pt J 0 else D.pt J 1 : ℕ) : ℝ) = 2 ^ 40 * D.at J.i (J.pl e') := by
          interval_cases e'
          · simpa using D.pt_cast hJ (e := 0) (by norm_num)
          · simpa using D.pt_cast hJ (e := 1) (by norm_num)
        rw [Nat.cast_mul, Nat.cast_mul, a1, a2]; simp only [κ]; ring
      rw [e1]; exact ⟨shr_le _ _, (lt_shr _ _).le⟩
    have hκs : a2 κ s s' = (L : ℝ) / 2 ^ 20 * (p * q) := by
      rw [hp, hqd, D.at_eq I s, D.at_eq J s']; simp only [a2, a1, κ]; ring
    have hsq := st_sq
    have law : 2 * (p * q) * cos θ = p ^ 2 + q ^ 2 - w ^ 2 := by unfold Law at hw; linarith
    have pc := fun e (he : e < 2) => D.pt_cast hI he
    have P2 : (1 - s) * (D.pt I 0 : ℝ) + s * D.pt I 1 = 2 ^ 40 * p := by rw [hp, D.at_eq I s, D.pt_cast hI (by norm_num : 0 < 2), D.pt_cast hI (by norm_num : 1 < 2)]; ring
    have Q2 : (1 - s') * (D.pt J 0 : ℝ) + s' * D.pt J 1 = 2 ^ 40 * q := by rw [hqd, D.at_eq J s', D.pt_cast hJ (by norm_num : 0 < 2), D.pt_cast hJ (by norm_num : 1 < 2)]; ring
    have W2 : (1 - s'') * (D.pt K 0 : ℝ) + s'' * D.pt K 1 = 2 ^ 40 * w := by rw [hwd, D.at_eq K s'', D.pt_cast hK (by norm_num : 0 < 2), D.pt_cast hK (by norm_num : 1 < 2)]; ring
    -- both signs at once
    have main : ∀ σ : ℝ, (∀ i : ℕ, i ≤ 1024 → 2 ^ 20 * (1 - σ * cos (i * st)) ≤ (D.C[if neg then 1024 - i else i]! : ℝ)) → |σ| ≤ 1 →
        2 ^ 40 * G + 2 ^ 50 ≤ a2 (fun e e' => ((X e e').2 : ℝ) + 1048578 - (cc e e' : ℝ) * 1048574) s s' + Z + (L : ℝ) / 2 * σ * (p ^ 2 + q ^ 2 - w ^ 2) := by
      intro σ hσ hσ1
      refine H'.trans ?_
      have ch := cos_chord (σ := -σ) (by rwa [abs_neg]) (t * st) st hg
      rw [show (t : ℝ) * st + g * st = θ by rw [hθ]; ring, show (t : ℝ) * st + st = ((t + 1 : ℕ) : ℝ) * st by push_cast; ring] at ch
      have vert : ∀ e : ℕ, e < 2 → ∀ e' : ℕ, e' < 2 → (1 - g) * (2 ^ 24 * D.bil I.i J.i t (I.pl e) (J.pl e')) + g * (2 ^ 24 * D.bil I.i J.i (t + 1) (I.pl e) (J.pl e')) ≤
          ((X e e').2 : ℝ) + 1048578 - (cc e e' : ℝ) * 1048574 + κ e e' * (2 ^ 20 * σ * cos θ) := fun e he e' he' => by
        obtain ⟨k1, k2⟩ := hκ0 e he e' he'
        have k0 : (0 : ℝ) ≤ cc e e' := Nat.cast_nonneg _
        have u1 : ∀ i : ℕ, |σ * cos (i * st)| ≤ 1 := fun i => by rw [abs_mul]; exact mul_le_one₀ hσ1 (abs_nonneg _) (abs_cos_le_one _)
        have o0 := one_alg (hX e he e' he' t h0 (by omega)).2 k0 (hσ t (by omega)) k1 k2 (u1 t)
        have o1 := one_alg (hX e he e' he' (t + 1) (by omega) (by omega)).2 k0 (hσ (t + 1) (by omega)) k1 k2 (u1 (t + 1))
        have := vert_alg hg.1 hg' (k0.trans k1) k2 o0 o1 (v := σ * cos θ) (h := st ^ 2 / 8) (by linarith) hsq
        rwa [← mul_assoc (2 ^ 20 : ℝ)] at this
      have := a2_mono hs hs' vert
      have e2 : a2 (fun e e' => ((X e e').2 : ℝ) + 1048578 - (cc e e' : ℝ) * 1048574 + κ e e' * (2 ^ 20 * σ * cos θ)) s s' =
          a2 (fun e e' => ((X e e').2 : ℝ) + 1048578 - (cc e e' : ℝ) * 1048574) s s' + a2 κ s s' * (2 ^ 20 * σ * cos θ) := by simp only [a2, a1]; ring
      rw [e2, hκs] at this
      have e3 : (L : ℝ) / 2 ^ 20 * (p * q) * (2 ^ 20 * σ * cos θ) = (L : ℝ) / 2 * σ * (p ^ 2 + q ^ 2 - w ^ 2) := by rw [← law]; ring
      linarith
    have sP := sqU_ok L (D.pt I 0) (D.pt I 1) hs; have sQ := sqU_ok L (D.pt J 0) (D.pt J 1) hs'; have sW := sqU_ok L (D.pt K 0) (D.pt K 1) hs''
    have lP := sqL_ok L hIm hs; have lQ := sqL_ok L hJm hs'; have lW := sqL_ok L hKm hs''
    rw [P2] at sP lP; rw [Q2] at sQ lQ; rw [W2] at sW lW
    have cancel : ∀ x : ℝ, (L : ℝ) / 2 ^ 81 * (2 ^ 40 * x) ^ 2 = (L : ℝ) / 2 * x ^ 2 := fun x => by ring
    rw [cancel] at sP lP sQ lQ sW lW
    cases neg
    · refine ⟨fun e e' e'' => ((X e e').2 + Z + 1048578 + B56) + (sqU L (D.pt I 0) (D.pt I 1) e + sqU L (D.pt J 0) (D.pt J 1) e') - (cc e e' * 1048574 + sqL L (D.pt K 0) (D.pt K 1) e''), fun d hd => ?_, ?_⟩
      · unfold Dat.corW; dsimp only
        obtain ⟨b1, b2, b3⟩ := bit_idx (bit_lt d kI) (bit_lt d kJ)
        rw [get_map _ hd, get_map _ b1, b2, b3]; rfl
      · have := main 1 (fun i hi => by simpa [st_mul] using hC.cosU i hi) (by norm_num)
        refine le_trans ?_ (a3_mono hs hs' hs'' (f := fun e e' e'' => ((X e e').2 : ℝ) + Z + 1048578 + 2 ^ 56 + (sqU L (D.pt I 0) (D.pt I 1) e + sqU L (D.pt J 0) (D.pt J 1) e') - ((cc e e' : ℝ) * 1048574 + sqL L (D.pt K 0) (D.pt K 1) e'')) fun e _ e' _ e'' _ => ?_)
        · simp only [a3, a2, a1] at this sP sQ lW ⊢; linarith
        · refine le_trans (le_of_eq ?_) (sub_safe _ _); unfold B56; push_cast; ring
    · refine ⟨fun e e' e'' => ((X e e').2 + Z + 1048578 + B56) + sqU L (D.pt K 0) (D.pt K 1) e'' - (cc e e' * 1048574 + (sqL L (D.pt I 0) (D.pt I 1) e + sqL L (D.pt J 0) (D.pt J 1) e')), fun d hd => ?_, ?_⟩
      · unfold Dat.corW; dsimp only
        obtain ⟨b1, b2, b3⟩ := bit_idx (bit_lt d kI) (bit_lt d kJ)
        rw [get_map _ hd, get_map _ b1, b2, b3]; rfl
      · have := main (-1) (fun i hi => by
          have h := hC.cosU (1024 - i) (by omega)
          rw [st_mul, Nat.cast_sub hi, show (((1024 : ℕ) : ℝ) - i) * st = π - i * st by unfold st; push_cast; ring, cos_pi_sub] at h
          simpa using h) (by norm_num)
        refine le_trans ?_ (a3_mono hs hs' hs'' (f := fun e e' e'' => ((X e e').2 : ℝ) + Z + 1048578 + 2 ^ 56 + sqU L (D.pt K 0) (D.pt K 1) e'' - ((cc e e' : ℝ) * 1048574 + (sqL L (D.pt I 0) (D.pt I 1) e + sqL L (D.pt J 0) (D.pt J 1) e'))) fun e _ e' _ e'' _ => ?_)
        · simp only [a3, a2, a1] at this lP lQ sW ⊢; linarith
        · refine le_trans (le_of_eq ?_) (sub_safe _ _); unfold B56; push_cast; ring
end
end SigmaFifteen.Tri
