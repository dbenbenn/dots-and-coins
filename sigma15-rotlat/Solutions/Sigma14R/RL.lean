import Solutions.Sigma14R.RI
/-! The sum of the means of the waves over all distances: packed values at the nodes `r = j / 128`. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace SigmaFourteen.Rotlat
open Finset PartB

/-- a pair of integers over `D` as a complex number -/
noncomputable def cx (D : ℝ) (x y : ℤ) : ℂ := ⟨(x : ℝ) / D, (y : ℝ) / D⟩
theorem cx_mul (D D' : ℝ) (x y c s : ℤ) : cx D x y * cx D' c s = cx (D * D') (c * x - s * y) (c * y + s * x) := by
  apply Complex.ext
  · simp only [cx, Complex.mul_re]; push_cast; rw [div_mul_div_comm, div_mul_div_comm, ← sub_div]; ring
  · simp only [cx, Complex.mul_im]; push_cast; rw [div_mul_div_comm, div_mul_div_comm, ← add_div]; ring
theorem cx_scale {D k : ℝ} (hk : k ≠ 0) {K : ℤ} (hK : (K : ℝ) = k) (x y : ℤ) : cx (D * k) (K * x) (K * y) = cx D x y := by
  apply Complex.ext <;> · simp only [cx]; push_cast; rw [hK, mul_comm D k, mul_div_mul_left _ _ hk]

theorem cmul_near {X x W w : ℂ} {α E δ : ℝ} (hx : ‖x‖ ≤ α) (hX : ‖X - x‖ ≤ α * (E - 1)) (hw : ‖w‖ ≤ 1) (hW : ‖W - w‖ ≤ δ) (hE : 1 ≤ E) : ‖X * W - x * w‖ ≤ α * (E * (1 + δ) - 1) := by
  have α0 := (norm_nonneg x).trans hx
  have δ0 := (norm_nonneg _).trans hW
  have hW' : ‖W‖ ≤ 1 + δ := by calc ‖W‖ = ‖w + (W - w)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hw hW)
  rw [show X * W - x * w = (X - x) * W + x * (W - w) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 : ‖X - x‖ * ‖W‖ ≤ α * (E - 1) * (1 + δ) := mul_le_mul hX hW' (norm_nonneg _) (by have := sub_nonneg.2 hE; positivity)
  have h2 : ‖x‖ * ‖W - w‖ ≤ α * δ := mul_le_mul hx hW (norm_nonneg _) α0
  nlinarith

/-- `C + i S` packs `n` numbers near `z 0, …, z (n - 1)` -/
def Pk (B : ℤ) (n : ℕ) (C S : ℤ) (D : ℝ) (z : ℕ → ℂ) (α E : ℝ) : Prop :=
  ∃ f g : ℕ → ℤ, C = ∑ j ∈ range n, f j * B ^ j ∧ S = ∑ j ∈ range n, g j * B ^ j ∧ ∀ j < n, ‖z j‖ ≤ α ∧ ‖cx D (f j) (g j) - z j‖ ≤ α * (E - 1)

def KK : ℤ := 1099511627776
theorem KK_eq : (KK : ℝ) = 2 ^ 40 := by unfold KK; norm_num

theorem Pk.scale {B : ℤ} {n : ℕ} {C S : ℤ} {D : ℝ} {z : ℕ → ℂ} {α E E' : ℝ} (h : Pk B n C S D z α E) (hE : E ≤ E') : Pk B n (KK * C) (KK * S) (D * 2 ^ 40) z α E' := by
  obtain ⟨f, g, h1, h2, h3⟩ := h
  refine ⟨fun j => KK * f j, fun j => KK * g j, ?_, ?_, fun j hj => ⟨(h3 j hj).1, ?_⟩⟩
  · rw [h1, mul_sum]; exact sum_congr rfl fun j _ => by ring
  · rw [h2, mul_sum]; exact sum_congr rfl fun j _ => by ring
  · rw [cx_scale (by positivity) KK_eq]
    exact (h3 j hj).2.trans (mul_le_mul_of_nonneg_left (by linarith) ((norm_nonneg _).trans (h3 j hj).1))

theorem Pk.rot {B : ℤ} {n : ℕ} {C S c s : ℤ} {D : ℝ} {z : ℕ → ℂ} {α E δ : ℝ} {w : ℂ} (h : Pk B n C S D z α E) (hw : ‖w‖ ≤ 1) (hW : ‖cx (2 ^ 40) c s - w‖ ≤ δ) (hE : 1 ≤ E) :
    Pk B n (c * C - s * S) (c * S + s * C) (D * 2 ^ 40) (fun j => z j * w) α (E * (1 + δ)) := by
  obtain ⟨f, g, h1, h2, h3⟩ := h
  refine ⟨fun j => c * f j - s * g j, fun j => c * g j + s * f j, ?_, ?_, fun j hj => ⟨?_, ?_⟩⟩
  · rw [h1, h2, mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  · rw [h1, h2, mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  · rw [norm_mul]; calc _ ≤ α * 1 := mul_le_mul (h3 j hj).1 hw (norm_nonneg _) ((norm_nonneg _).trans (h3 j hj).1)
      _ = α := mul_one _
  · rw [← cx_mul]; exact cmul_near (h3 j hj).1 (h3 j hj).2 hw hW hE

theorem Pk.join {B : ℤ} {n : ℕ} {C S C' S' : ℤ} {D : ℝ} {z z' : ℕ → ℂ} {α E : ℝ} (h : Pk B n C S D z α E) (h' : Pk B n C' S' D z' α E) :
    Pk B (n + n) (C + B ^ n * C') (S + B ^ n * S') D (fun j => if j < n then z j else z' (j - n)) α E := by
  obtain ⟨f, g, h1, h2, h3⟩ := h; obtain ⟨f', g', h1', h2', h3'⟩ := h'
  have key : ∀ a b : ℕ → ℤ, ∑ j ∈ range n, a j * B ^ j + B ^ n * ∑ j ∈ range n, b j * B ^ j = ∑ j ∈ range (n + n), (if j < n then a j else b (j - n)) * B ^ j := fun a b => by
    rw [sum_range_add, mul_sum]; congr 1
    · exact sum_congr rfl fun j hj => by rw [if_pos (mem_range.1 hj)]
    · exact sum_congr rfl fun j _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left, pow_add]; ring
  refine ⟨fun j => if j < n then f j else f' (j - n), fun j => if j < n then g j else g' (j - n), ?_, ?_, fun j hj => ?_⟩
  · rw [h1, h1', key]
  · rw [h2, h2', key]
  · by_cases c : j < n
    · simp only [if_pos c]; exact h3 j c
    · simp only [if_neg c]; exact h3' (j - n) (by omega)

theorem Pk.congr {B : ℤ} {n : ℕ} {C S : ℤ} {D : ℝ} {z z' : ℕ → ℂ} {α E : ℝ} (h : Pk B n C S D z α E) (e : ∀ j < n, z j = z' j) : Pk B n C S D z' α E := by
  obtain ⟨f, g, h1, h2, h3⟩ := h
  exact ⟨f, g, h1, h2, fun j hj => by rw [← e j hj]; exact h3 j hj⟩

/-- the factor of an unturned number: odd, so that the low bits of the packed numbers differ (the kernel hashes a number by its low 64 bits) -/
def K1 : ℤ := 1099511627775
theorem Pk.scale' {B : ℤ} {n : ℕ} {C S : ℤ} {D : ℝ} {z : ℕ → ℂ} {α E δ : ℝ} (h : Pk B n C S D z α E) (hδ : 1 / 2 ^ 40 ≤ δ) (hE : 1 ≤ E) : Pk B n (K1 * C) (K1 * S) (D * 2 ^ 40) z α (E * (1 + δ)) := by
  have w : ‖cx (2 ^ 40) K1 0 - 1‖ ≤ δ := by
    have e : cx (2 ^ 40) K1 0 - 1 = ⟨-(1 / 2 ^ 40), 0⟩ := by
      apply Complex.ext
      · simp only [cx, Complex.sub_re, Complex.one_re]; unfold K1; norm_num
      · simp only [cx, Complex.sub_im, Complex.one_im]; norm_num
    rw [e]; refine le_trans ?_ hδ
    have := Complex.norm_le_abs_re_add_abs_im (⟨-(1 / 2 ^ 40), 0⟩ : ℂ)
    simp only [abs_neg, abs_zero, add_zero] at this
    exact this.trans (le_of_eq (abs_of_pos (by positivity)))
  have := h.rot (w := 1) (by simp) w hE
  simp only [zero_mul, sub_zero, add_zero, mul_one] at this
  exact this

/-! ### The program -/

/-- evaluate an integer first -/
noncomputable def fz {β : Type} (f : ℤ → β) (z : ℤ) : β :=
  @Int.rec (fun _ => β) (fun n => @Nat.rec (fun _ => β) (f (Int.ofNat 0)) (fun n _ => f (Int.ofNat (Nat.succ n))) n) (fun n => @Nat.rec (fun _ => β) (f (Int.negSucc 0)) (fun n _ => f (Int.negSucc (Nat.succ n))) n) z
theorem fz_eq {β : Type} (f : ℤ → β) (z : ℤ) : fz f z = f z := by
  rcases z with n | n <;> cases n <;> rfl

def BB (t : ℕ) : ℤ := Int.ofNat (Nat.pow 2 (Nat.mul 672 (Nat.pow 2 t)))
theorem BB_eq (t : ℕ) : BB t = (2 ^ 672 : ℤ) ^ (2 ^ t) := by
  have : BB t = ((2 ^ (672 * 2 ^ t) : ℕ) : ℤ) := rfl
  rw [this, Nat.cast_pow, pow_mul, Nat.cast_ofNat]

/-- the doublings: `t, …, 8` -/
noncomputable def low : List (ℤ × ℤ) → ℕ → ℤ → ℤ → ℤ := @List.rec (ℤ × ℤ) (fun _ => ℕ → ℤ → ℤ → ℤ) (fun _ C _ => C)
  (fun e _ ih t C S => fz (fun C' => fz (fun S' => ih (Nat.succ t) C' S') (K1 * S + BB t * (e.1 * S + e.2 * C))) (K1 * C + BB t * (e.1 * C - e.2 * S)))
/-- the block: the binary digits of `u` -/
noncomputable def high (lo : List (ℤ × ℤ)) : List (ℤ × ℤ) → ℕ → ℤ → ℤ → ℤ := @List.rec (ℤ × ℤ) (fun _ => ℕ → ℤ → ℤ → ℤ) (fun _ C S => low lo 0 C S)
  (fun e _ ih u C S => @Bool.rec (fun _ => ℤ) (fz (fun C' => fz (fun S' => ih (Nat.div u 2) C' S') (K1 * S)) (K1 * C))
    (fz (fun C' => fz (fun S' => ih (Nat.div u 2) C' S') (e.1 * S + e.2 * C)) (e.1 * C - e.2 * S)) (Nat.beq (Nat.mod u 2) 1))

/-- the list holds `ζ^(2^t), ζ^(2^(t+1)), …` -/
def Ok (ζ : ℂ) (δ : ℝ) : ℕ → List (ℤ × ℤ) → Prop
  | _, [] => True
  | t, e :: l => ‖cx (2 ^ 40) e.1 e.2 - ζ ^ 2 ^ t‖ ≤ δ ∧ Ok ζ δ (t + 1) l

theorem Ok.append {ζ : ℂ} {δ : ℝ} : ∀ (l l' : List (ℤ × ℤ)) (t : ℕ), Ok ζ δ t (l ++ l') → Ok ζ δ t l ∧ Ok ζ δ (t + l.length) l'
  | [], _, _, h => ⟨trivial, h⟩
  | e :: l, l', t, h => by
    obtain ⟨h1, h2⟩ := Ok.append l l' (t + 1) h.2
    refine ⟨⟨h.1, h1⟩, ?_⟩
    rw [List.length_cons, show t + (l.length + 1) = t + 1 + l.length by ring]; exact h2

theorem low_sound {ζ : ℂ} {δ α : ℝ} (hζ : ‖ζ‖ = 1) (hδ : 1 / 2 ^ 40 ≤ δ) : ∀ (l : List (ℤ × ℤ)) (t : ℕ) (C S : ℤ) (D : ℝ) (z0 : ℂ) (E : ℝ), 1 ≤ E → Ok ζ δ t l → Pk (2 ^ 672) (2 ^ t) C S D (fun j => z0 * ζ ^ j) α E →
    ∃ S', Pk (2 ^ 672) (2 ^ (t + l.length)) (low l t C S) S' (D * (2 ^ 40) ^ l.length) (fun j => z0 * ζ ^ j) α (E * (1 + δ) ^ l.length)
  | [], t, C, S, D, z0, E, _, _, h => ⟨S, by simpa [low] using h⟩
  | e :: l, t, C, S, D, z0, E, hE, hl, h => by
    have e1 : low (e :: l) t C S = low l (t + 1) (K1 * C + BB t * (e.1 * C - e.2 * S)) (K1 * S + BB t * (e.1 * S + e.2 * C)) := by
      change fz (fun C' => fz (fun S' => low l (Nat.succ t) C' S') _) _ = _
      rw [fz_eq, fz_eq]
    have hw : ‖ζ ^ 2 ^ t‖ ≤ 1 := by rw [norm_pow, hζ, one_pow]
    have δ0 : 0 ≤ δ := le_trans (by positivity) hδ
    have hE' : E ≤ E * (1 + δ) := by nlinarith
    have h' := (h.scale' hδ hE).join (h.rot hw hl.1 hE)
    rw [← BB_eq, ← two_mul, ← pow_succ'] at h'
    have h' := h'.congr (z' := fun j => z0 * ζ ^ j) fun j _ => by
      by_cases c : j < 2 ^ t
      · simp only [if_pos c]
      · simp only [if_neg c]; rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    obtain ⟨S', h''⟩ := low_sound hζ hδ l (t + 1) _ _ _ z0 _ (hE.trans hE') hl.2 h'
    refine ⟨S', ?_⟩
    rw [e1, List.length_cons, show t + (l.length + 1) = t + 1 + l.length by ring, pow_succ' (2 ^ 40 : ℝ), pow_succ' (1 + δ), ← mul_assoc, ← mul_assoc]
    exact h''

theorem high_sound {ζ : ℂ} {δ α : ℝ} (hζ : ‖ζ‖ = 1) (hδ : 1 / 2 ^ 40 ≤ δ) {lo : List (ℤ × ℤ)} (hlo : Ok ζ δ 0 lo) : ∀ (l : List (ℤ × ℤ)) (t u : ℕ) (C S : ℤ) (D : ℝ) (z0 : ℂ) (E : ℝ), 1 ≤ E → u < 2 ^ l.length → Ok ζ δ t l →
    Pk (2 ^ 672) 1 C S D (fun j => z0 * ζ ^ j) α E →
    ∃ S', Pk (2 ^ 672) (2 ^ lo.length) (high lo l u C S) S' (D * (2 ^ 40) ^ (l.length + lo.length)) (fun j => z0 * ζ ^ (2 ^ t * u + j)) α (E * (1 + δ) ^ (l.length + lo.length))
  | [], t, u, C, S, D, z0, E, hE, hu, _, h => by
    obtain ⟨S', h'⟩ := low_sound hζ hδ lo 0 C S D z0 E hE hlo (by simpa using h)
    have u0 : u = 0 := by simpa using hu
    refine ⟨S', ?_⟩
    rw [Nat.zero_add] at h'; subst u0
    simpa [high] using h'
  | e :: l, t, u, C, S, D, z0, E, hE, hu, hl, h => by
    have hw : ‖ζ ^ 2 ^ t‖ ≤ 1 := by rw [norm_pow, hζ, one_pow]
    have δ0 : 0 ≤ δ := le_trans (by positivity) hδ
    have hE' : E ≤ E * (1 + δ) := by nlinarith
    have hu' : u / 2 < 2 ^ l.length := by rw [List.length_cons, pow_succ] at hu; omega
    have fin : ∀ {C' S' : ℤ} {z' : ℂ}, high lo (e :: l) u C S = high lo l (u / 2) C' S' → z' = z0 * ζ ^ (2 ^ t * (u % 2)) → Pk (2 ^ 672) 1 C' S' (D * 2 ^ 40) (fun j => z' * ζ ^ j) α (E * (1 + δ)) →
        ∃ S', Pk (2 ^ 672) (2 ^ lo.length) (high lo (e :: l) u C S) S' (D * (2 ^ 40) ^ ((e :: l).length + lo.length)) (fun j => z0 * ζ ^ (2 ^ t * u + j)) α (E * (1 + δ) ^ ((e :: l).length + lo.length)) := fun {C' S' z'} e1 e2 h' => by
      obtain ⟨S'', h''⟩ := high_sound hζ hδ hlo l (t + 1) (u / 2) C' S' _ z' _ (hE.trans hE') hu' hl.2 h'
      refine ⟨S'', ?_⟩
      rw [e1, List.length_cons, show l.length + 1 + lo.length = l.length + lo.length + 1 by ring, pow_succ' (2 ^ 40 : ℝ), pow_succ' (1 + δ), ← mul_assoc, ← mul_assoc]
      refine h''.congr fun j _ => ?_
      rw [e2, mul_assoc, ← pow_add]; congr 2
      have := Nat.div_add_mod u 2
      calc 2 ^ t * (u % 2) + (2 ^ (t + 1) * (u / 2) + j) = 2 ^ t * (2 * (u / 2) + u % 2) + j := by ring
        _ = _ := by rw [this]
    have hd : high lo (e :: l) u C S = @Bool.rec (fun _ => ℤ) (fz (fun C' => fz (fun S' => high lo l (Nat.div u 2) C' S') (K1 * S)) (K1 * C))
        (fz (fun C' => fz (fun S' => high lo l (Nat.div u 2) C' S') (e.1 * S + e.2 * C)) (e.1 * C - e.2 * S)) (Nat.beq (Nat.mod u 2) 1) := rfl
    cases c : Nat.beq (Nat.mod u 2) 1 with
    | true =>
      have c' : u % 2 = 1 := Nat.eq_of_beq_eq_true c
      refine fin (C' := e.1 * C - e.2 * S) (S' := e.1 * S + e.2 * C) (z' := z0 * ζ ^ 2 ^ t) ?_ (by rw [c', mul_one]) ?_
      · rw [hd, c]; simp only [fz_eq]; rfl
      · exact (h.rot hw hl.1 hE).congr fun j _ => by ring
    | false =>
      have c' : u % 2 = 0 := by have := Nat.ne_of_beq_eq_false c; change u % 2 ≠ 1 at this; omega
      refine fin (C' := K1 * C) (S' := K1 * S) (z' := z0) ?_ (by rw [c']; simp) (h.scale' hδ hE)
      rw [hd, c]; simp only [fz_eq]; rfl

/-! ### The powers of `ζ` -/

/-- squares with rounding -/
noncomputable def chain : List (ℤ × ℤ) → ℤ × ℤ → Bool := @List.rec (ℤ × ℤ) (fun _ => ℤ × ℤ → Bool) (fun _ => true)
  (fun e _ ih p => and' (and' (Nat.ble (Int.natAbs (KK * e.1 - (p.1 * p.1 - p.2 * p.2))) 1099511627776) (Nat.ble (Int.natAbs (KK * e.2 - (p.1 * p.2 + p.2 * p.1))) 1099511627776)) (ih e))

theorem cx_norm (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ ≤ |x| + |y| := by simpa using Complex.norm_le_abs_re_add_abs_im ⟨x, y⟩

theorem sq_step {p e : ℤ × ℤ} {w : ℂ} {d : ℝ} (hw : ‖w‖ = 1) (h0 : 0 ≤ d) (hd : d ≤ 2 ^ 20) (h : ‖cx (2 ^ 40) p.1 p.2 - w‖ ≤ d / 2 ^ 40)
    (h1 : Nat.ble (Int.natAbs (KK * e.1 - (p.1 * p.1 - p.2 * p.2))) 1099511627776 = true) (h2 : Nat.ble (Int.natAbs (KK * e.2 - (p.1 * p.2 + p.2 * p.1))) 1099511627776 = true) :
    ‖cx (2 ^ 40) e.1 e.2 - w ^ 2‖ ≤ (2 * d + 3) / 2 ^ 40 := by
  have m := cmul_near (α := 1) (E := 1 + d / 2 ^ 40) hw.le (by simpa using h) hw.le h (by linarith [show 0 ≤ d / 2 ^ 40 by positivity])
  rw [cx_mul] at m
  have cv : ∀ z : ℤ, Nat.ble (Int.natAbs z) 1099511627776 = true → |(z : ℝ)| ≤ 2 ^ 40 := fun z hz => by
    have hz := Nat.le_of_ble_eq_true hz
    have : |z| ≤ 1099511627776 := by rw [Int.abs_eq_natAbs]; exact_mod_cast hz
    have : |(z : ℝ)| ≤ 1099511627776 := by exact_mod_cast this
    norm_num at this ⊢; exact this
  have h1 := cv _ h1; have h2 := cv _ h2
  have r : ‖cx (2 ^ 40) e.1 e.2 - cx (2 ^ 40 * 2 ^ 40) (p.1 * p.1 - p.2 * p.2) (p.1 * p.2 + p.2 * p.1)‖ ≤ 2 / 2 ^ 40 := by
    have e' : cx (2 ^ 40) e.1 e.2 - cx (2 ^ 40 * 2 ^ 40) (p.1 * p.1 - p.2 * p.2) (p.1 * p.2 + p.2 * p.1) = ⟨((KK * e.1 - (p.1 * p.1 - p.2 * p.2) : ℤ) : ℝ) / (2 ^ 40 * 2 ^ 40), ((KK * e.2 - (p.1 * p.2 + p.2 * p.1) : ℤ) : ℝ) / (2 ^ 40 * 2 ^ 40)⟩ := by
      apply Complex.ext
      · simp only [cx, Complex.sub_re]; push_cast; rw [KK_eq]; field_simp
      · simp only [cx, Complex.sub_im]; push_cast; rw [KK_eq]; field_simp
    rw [e']; refine (cx_norm _ _).trans ?_
    rw [abs_div, abs_div, ← add_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 40 * 2 ^ 40), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [show cx (2 ^ 40) e.1 e.2 - w ^ 2 = (cx (2 ^ 40) e.1 e.2 - cx (2 ^ 40 * 2 ^ 40) (p.1 * p.1 - p.2 * p.2) (p.1 * p.2 + p.2 * p.1)) + (cx (2 ^ 40 * 2 ^ 40) (p.1 * p.1 - p.2 * p.2) (p.1 * p.2 + p.2 * p.1) - w * w) by ring]
  refine (norm_add_le _ _).trans ((add_le_add r m).trans ?_)
  have : d * d ≤ 2 ^ 40 := by nlinarith
  have q : d / 2 ^ 40 * (d / 2 ^ 40) ≤ 1 / 2 ^ 40 := by rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have : (2 * d + 3) / 2 ^ 40 = 2 / 2 ^ 40 + (2 * (d / 2 ^ 40) + 1 / 2 ^ 40) := by ring
  rw [this]; nlinarith

theorem chain_sound {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ∀ (l : List (ℤ × ℤ)) (p : ℤ × ℤ) (t : ℕ), t + l.length ≤ 15 → ‖cx (2 ^ 40) p.1 p.2 - ζ ^ 2 ^ t‖ ≤ (8 * 2 ^ t - 3) / 2 ^ 40 → chain l p = true → Ok ζ (1 / 2 ^ 22) t (p :: l)
  | l, p, t, ht, h, hc => by
    have b : (2:ℝ) ^ t ≤ 2 ^ 15 := pow_le_pow_right₀ (by norm_num) (by omega)
    have b1 : (1:ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    refine ⟨h.trans ?_, ?_⟩
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at b ⊢; linarith
    · cases l with
      | nil => trivial
      | cons e l =>
        obtain ⟨c1, c2⟩ := and'_iff.1 (show and' _ (chain l e) = true from hc)
        obtain ⟨c3, c4⟩ := and'_iff.1 c1
        have hw : ‖ζ ^ 2 ^ t‖ = 1 := by rw [norm_pow, hζ, one_pow]
        rw [List.length_cons] at ht
        refine chain_sound hζ l e (t + 1) (by omega) ?_ c2
        have s := sq_step hw (by linarith) (by norm_num at b ⊢; linarith) h c3 c4
        rw [← pow_mul, ← pow_succ] at s
        refine s.trans (le_of_eq ?_); rw [pow_succ]; ring

end SigmaFourteen.Rotlat
