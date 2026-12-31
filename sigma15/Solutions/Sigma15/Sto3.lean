import Solutions.Sigma15.StoQ
import Solutions.Sigma15.Sto2
import Solutions.Sigma15.TriB2
import Solutions.Sigma15.NumBlk
/-! # The pair table T: a rectangle that lies below it -/
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Real Tri Tri.K Num

theorem get_range {f : ℕ → ℕ} {n i : ℕ} (h : i < n) : ((Array.range n).map f)[i]! = f i := get_map f h
theorem lanes_get (V : ℕ) {n : ℕ} (hn : 0 < n) {k : ℕ} (h : k ≤ n) : ((lanes V n)[k]! : ℝ) = lan (mkFmtS n 64) V k * 4096 := by
  unfold lanes
  rw [get_range (by omega), Nat.shiftRight_eq_div_pow]
  unfold lan
  have e : (((k : ℤ) % ((mkFmtS n 64).n : ℕ)).toNat) = k % n := by
    change ((k : ℤ) % (n : ℤ)).toNat = k % n
    rw [← Int.natCast_mod, Int.toNat_natCast]
  rw [e]
  change _ = ((V / 2 ^ (64 * (k % n)) % 2 ^ 64 : ℕ) : ℝ) / ((4096 : ℕ) : ℝ) * 4096
  push_cast; rw [div_mul_cancel₀ _ (by norm_num)]
theorem tabW_lanes (V o : ℕ) {n : ℕ} (hn : 0 < n) {k : ℕ} (h : k ≤ n) : tabW (mkFmtS n 64) o V k = (2 ^ 16 * ((lanes V n)[k]! : ℝ) - o) / (2 ^ 32 * n) := by
  rw [lanes_get V hn h]; unfold tabW
  change (2 ^ 16 * (_ * ((4096 : ℕ) : ℝ)) - _) / (2 ^ 8 * (n : ℝ) * ((4096 : ℕ) : ℝ) ^ 2) = _
  congr 1; push_cast; ring

/-- the vertex inequality in real numbers -/
theorem vert_real {ku kd n o oT x y r a D b E : ℝ} (hkd : 0 < kd) (hn : 0 < n) (ha : 0 < a) (hD : 0 < D) (hb : 0 < b) (hE : 0 < E)
    (h : 60000 * ku * 65536 * 65536 * (b * E) * x + 2 ^ 72 * kd * n * (2 * oT) * (a * D * (b * E)) ≤ 2 ^ 72 * kd * n * (a * D) * y + 2 ^ 72 * kd * n * 2 * (a * D * (b * E)) * r + 60000 * ku * 65536 * o * (a * D * (b * E))) :
    60000 * ku / (2 ^ 40 * kd) * ((2 ^ 16 * (x / (a * D)) - o) / (2 ^ 32 * n)) ≤ (y / (b * E) + 2 * r - 2 * oT) / 2 ^ 16 := by
  obtain ⟨X, hX⟩ : ∃ X, X = x / (a * D) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y / (b * E) := ⟨_, rfl⟩
  have ex : x = X * (a * D) := by rw [hX, div_mul_cancel₀ _ (by positivity)]
  have ey : y = Y * (b * E) := by rw [hY, div_mul_cancel₀ _ (by positivity)]
  rw [← hX, ← hY]
  have hM : 0 < a * D * (b * E) := by positivity
  have h' : (60000 * ku * 65536 * 65536 * X + 2 ^ 72 * kd * n * (2 * oT)) * (a * D * (b * E)) ≤ (2 ^ 72 * kd * n * Y + 2 ^ 72 * kd * n * 2 * r + 60000 * ku * 65536 * o) * (a * D * (b * E)) := by
    rw [ex, ey] at h; linarith
  have h' := le_of_mul_le_mul_right h' hM
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- an angle in both subdivisions -/
theorem both {n : ℕ} (hn : 0 < n) (hn1 : max n 2048 % n = 0) (hn2 : max n 2048 % 2048 = 0) {t : ℕ} (ht : t < 1024) {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (m : ℕ) (η : ℝ), m < max n 2048 / 2 ∧ m / (max n 2048 / 2048) = t ∧ η ∈ Set.Icc (0 : ℝ) 1 ∧ m / (max n 2048 / n) + 1 ≤ n ∧
      g = ((m % (max n 2048 / 2048) : ℕ) + η) / (max n 2048 / 2048 : ℕ) ∧
      (((m / (max n 2048 / n) : ℕ) : ℝ) + ((m % (max n 2048 / n) : ℕ) + η) / (max n 2048 / n : ℕ)) / n = (t + g) / 2048 := by
  set N := max n 2048
  obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hn1
  obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero hn2
  have N0 : 0 < N := lt_of_lt_of_le hn (le_max_left _ _)
  have a0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have b0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have ea : N / n = a := by rw [ha]; exact Nat.mul_div_cancel_left _ hn
  have eb : N / 2048 = b := by rw [hb]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [ea, eb]
  have br : (0 : ℝ) < b := by exact_mod_cast b0
  have ar : (0 : ℝ) < a := by exact_mod_cast a0
  have nr : (0 : ℝ) < n := by exact_mod_cast hn
  have w0 : 0 ≤ g * b := mul_nonneg hg.1 br.le
  have w1 : g * b ≤ b := mul_le_of_le_one_left br.le hg.2
  set f := min ⌊g * b⌋₊ (b - 1) with hf
  have fb : f < b := by omega
  have f0 : (f : ℝ) ≤ g * b := (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le w0)
  have f1 : g * b ≤ f + 1 := by
    rcases le_total ⌊g * b⌋₊ (b - 1) with h | h
    · rw [hf, min_eq_left h]; exact (Nat.lt_floor_add_one _).le
    · rw [hf, min_eq_right h]; refine w1.trans ?_; exact_mod_cast (by omega : b ≤ b - 1 + 1)
  have m1 : (t * b + f) / b = t := by rw [mul_comm, Nat.mul_add_div b0, Nat.div_eq_of_lt fb, add_zero]
  have m2 : (t * b + f) % b = f := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt fb]
  have mN : t * b + f < N / 2 := by
    have : (t + 1) * b ≤ 1024 * b := Nat.mul_le_mul_right _ ht
    have : (t + 1) * b = t * b + b := by ring
    omega
  refine ⟨t * b + f, g * b - f, mN, m1, ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · refine Nat.div_lt_of_lt_mul ?_
    have : a * n = N := by rw [ha]; ring
    omega
  · rw [m2]; field_simp; ring
  · have dm := Nat.div_add_mod (t * b + f) a
    have dm : (a : ℝ) * ((t * b + f) / a : ℕ) + ((t * b + f) % a : ℕ) = t * b + f := by exact_mod_cast dm
    have e : (n : ℝ) * a = 2048 * b := by exact_mod_cast ha.symm.trans hb
    have q : (((t * b + f) / a : ℕ) : ℝ) = (t * b + f - ((t * b + f) % a : ℕ)) / a := by rw [eq_div_iff ar.ne']; linarith
    rw [q]
    rw [show ((t : ℝ) * b + f - ((t * b + f) % a : ℕ)) / a + (((t * b + f) % a : ℕ) + (g * b - f)) / a = (t + g) * b / a by field_simp; ring, div_div, mul_comm (a : ℝ), e]
    field_simp

/-- the two ends of a step in `domC` -/
theorem domC_ok {n o ku kd oT D E : ℕ} {G tt r : Array ℕ} (hn : 0 < n) (hn1 : max n 2048 % n = 0) (hn2 : max n 2048 % 2048 = 0) (hkd : 0 < kd) (hD : 0 < D) (hE : 0 < E)
    (h : domC n o ku kd oT G D tt E r = true) {m : ℕ} (hm : m < max n 2048 / 2) (h1 : ℕ) (hh : h1 < 2) :
    60000 * (ku : ℝ) / (2 ^ 40 * kd) * ((2 ^ 16 * ((1 - ((m % (max n 2048 / n) : ℕ) + h1 : ℝ) / (max n 2048 / n : ℕ)) * ((G[m / (max n 2048 / n)]! : ℝ) / D) +
      ((m % (max n 2048 / n) : ℕ) + h1 : ℝ) / (max n 2048 / n : ℕ) * ((G[m / (max n 2048 / n) + 1]! : ℝ) / D)) - o) / (2 ^ 32 * n)) ≤
    ((1 - ((m % (max n 2048 / 2048) : ℕ) + h1 : ℝ) / (max n 2048 / 2048 : ℕ)) * ((tt[m / (max n 2048 / 2048)]! : ℝ) / E) +
      ((m % (max n 2048 / 2048) : ℕ) + h1 : ℝ) / (max n 2048 / 2048 : ℕ) * ((tt[m / (max n 2048 / 2048) + 1]! : ℝ) / E) + 2 * r[m / (max n 2048 / 2048)]! - 2 * oT) / 2 ^ 16 := by
  unfold domC at h
  dsimp only at h
  rw [List.all_eq_true] at h
  have h := h m (List.mem_range.2 hm)
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  set N := max n 2048
  have N0 : 0 < N := lt_of_lt_of_le hn (le_max_left _ _)
  have a0 : 0 < N / n := Nat.div_pos (le_max_left _ _) hn
  have b0 : 0 < N / 2048 := Nat.div_pos (le_max_right _ _) (by norm_num)
  have da := Nat.mod_lt m a0; have db := Nat.mod_lt m b0
  have key : 60000 * ku * 65536 * 65536 * (N / 2048 * E) * ((N / n - (m % (N / n) + h1)) * G[m / (N / n)]! + (m % (N / n) + h1) * G[m / (N / n) + 1]!) +
      4722366482869645213696 * kd * n * (2 * oT) * (N / n * D * (N / 2048 * E)) ≤
      4722366482869645213696 * kd * n * (N / n * D) * ((N / 2048 - (m % (N / 2048) + h1)) * tt[m / (N / 2048)]! + (m % (N / 2048) + h1) * tt[m / (N / 2048) + 1]!) +
      4722366482869645213696 * kd * n * 2 * (N / n * D * (N / 2048 * E)) * r[m / (N / 2048)]! + 60000 * ku * 65536 * o * (N / n * D * (N / 2048 * E)) := by
    interval_cases h1
    · simpa using h.1
    · exact h.2
  generalize N / n = a at *
  generalize N / 2048 = b at *
  have ar : (0 : ℝ) < a := by exact_mod_cast a0
  have br : (0 : ℝ) < b := by exact_mod_cast b0
  have key := (Nat.cast_le (α := ℝ)).2 key
  push_cast [Nat.cast_sub (show m % a + h1 ≤ a by omega), Nat.cast_sub (show m % b + h1 ≤ b by omega)] at key
  have v := vert_real (ku := ku) (kd := kd) (n := n) (o := o) (oT := oT) (r := r[m / b]!) (a := a) (D := D) (b := b) (E := E) (by exact_mod_cast hkd) (by exact_mod_cast hn) ar (by exact_mod_cast hD) br (by exact_mod_cast hE)
    (x := (a - ((m % a : ℕ) + h1)) * (G[m / a]! : ℝ) + ((m % a : ℕ) + h1) * (G[m / a + 1]! : ℝ)) (y := (b - ((m % b : ℕ) + h1)) * (tt[m / b]! : ℝ) + ((m % b : ℕ) + h1) * (tt[m / b + 1]! : ℝ))
    (by push_cast; norm_num at key ⊢; linarith)
  have D0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have E0 : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  have e1 : ∀ (c z D w1 w2 : ℝ), c ≠ 0 → D ≠ 0 → (1 - z / c) * (w1 / D) + z / c * (w2 / D) = ((c - z) * w1 + z * w2) / (c * D) := fun c z D w1 w2 hc hD => by field_simp
  rw [e1 _ _ _ _ _ ar.ne' D0, e1 _ _ _ _ _ br.ne' E0]
  exact v

/-! ## The sides -/
theorem sideOK_ok {Y : Array ℕ} (hY : ∀ i, i + 1 < Y.size → Y[i]! < Y[i + 1]!) {c a s : ℕ} (hs : 0 < s) (hc : c + 1 < Y.size) {z : Bool} {R u X0 X1 : ℕ} (h : sideOK Y c a s z R u X0 X1 = true) {p : ℝ} (hp : 0 < p)
    (hz : if z then p ≤ nd Y 0 else nd Y 0 ≤ p) (hpl : (a : ℝ) ≤ plc Y c (max p (nd Y 0)) * s ∧ plc Y c (max p (nd Y 0)) * s ≤ a + 1) :
    ∃ σ ∈ Set.Icc (0 : ℝ) 1, 0 < u ∧ (X0 : ℝ) / (256 * u) ∈ Set.Icc (0 : ℝ) 1 ∧ (X1 : ℝ) / (256 * u) ∈ Set.Icc (0 : ℝ) 1 ∧ X0 ≤ 256 * u ∧ X1 ≤ 256 * u ∧
      p = (R + 256 * u * ((1 - σ) * (X0 / (256 * u)) + σ * (X1 / (256 * u)))) / 2 ^ 28 ∧
      plc Y c (max p (nd Y 0)) = (1 - σ) * (((if z then 0 else a + 0 : ℕ) : ℝ) / s) + σ * (((if z then 0 else a + 1 : ℕ) : ℝ) / s) := by
  unfold sideOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨u0, x0⟩, x1⟩, h⟩ := h
  have ur : (0 : ℝ) < 256 * u := by positivity
  have m0 : (X0 : ℝ) / (256 * u) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one ur).2 (by exact_mod_cast x0)⟩
  have m1 : (X1 : ℝ) / (256 * u) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one ur).2 (by exact_mod_cast x1)⟩
  have ex : ∀ σ : ℝ, 256 * u * ((1 - σ) * ((X0 : ℝ) / (256 * u)) + σ * (X1 / (256 * u))) = (1 - σ) * X0 + σ * X1 := fun σ => by field_simp
  have sr : (0 : ℝ) < s := by exact_mod_cast hs
  cases z
  · simp only [Bool.false_eq_true, if_false] at h hz ⊢
    rw [max_eq_left hz] at hpl ⊢
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    obtain ⟨h0, h1⟩ := h
    have lt := hY c hc
    have h0 := congrArg (Nat.cast (R := ℝ)) h0; have h1 := congrArg (Nat.cast (R := ℝ)) h1
    push_cast [Nat.cast_sub lt.le] at h0 h1
    have w : (0 : ℝ) < (Y[c + 1]! : ℝ) - Y[c]! := by have : (Y[c]! : ℝ) < Y[c + 1]! := by exact_mod_cast lt
                                                     linarith
    refine ⟨plc Y c p * s - a, ⟨by linarith, by linarith⟩, u0, m0, m1, x0, x1, ?_, ?_⟩
    · rw [ex]
      have e : plc Y c p = (p * 2 ^ 28 - Y[c]!) / ((Y[c + 1]! : ℝ) - Y[c]!) := by unfold plc nd; rw [← sub_div, div_div_eq_mul_div, sub_mul, div_mul_cancel₀ _ (by positivity)]
      have pe : p * 2 ^ 28 = Y[c]! + plc Y c p * ((Y[c + 1]! : ℝ) - Y[c]!) := by rw [e, div_mul_cancel₀ _ w.ne']; ring
      rw [eq_div_iff (by positivity), pe]
      apply mul_left_cancel₀ sr.ne'
      have x : (s : ℝ) * (R + ((1 - (plc Y c p * s - a)) * X0 + (plc Y c p * s - a) * X1)) = (1 - (plc Y c p * s - a)) * (s * (R + X0)) + (plc Y c p * s - a) * (s * (R + X1)) := by ring
      rw [x, h0, h1]; ring
    · push_cast; field_simp; ring
  · simp only [if_true] at h hz ⊢
    rw [max_eq_right hz]
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at h
    obtain ⟨⟨rfl, h0⟩, h1⟩ := h
    have h0 : (R : ℝ) + X0 = 0 := by exact_mod_cast h0
    have h1 : (R : ℝ) + X1 = Y[0]! := by exact_mod_cast h1
    have n0 : 0 < nd Y 0 := hp.trans_le hz
    have y0 : (Y[0]! : ℝ) = nd Y 0 * 2 ^ 28 := by unfold nd; field_simp
    refine ⟨p / nd Y 0, ⟨by positivity, (div_le_one n0).2 hz⟩, u0, m0, m1, x0, x1, ?_, ?_⟩
    · rw [ex]
      have x : (R : ℝ) + ((1 - p / nd Y 0) * X0 + p / nd Y 0 * X1) = (1 - p / nd Y 0) * (R + X0) + p / nd Y 0 * (R + X1) := by ring
      rw [x, h0, h1, y0]; field_simp; ring
    · unfold plc; push_cast; simp

/-- the interpolation is affine in every variable: enough to compare at the ends -/
theorem ends {C : ℝ} {B0 B1 : ℕ → ℕ → ℝ} {t0 t1 : ℕ → ℕ → ℝ} {x y u v : ℕ → ℝ} {d g : ℕ → ℝ} {σ τ η r o : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) (c c' : ℕ)
    (h : ∀ e < 2, ∀ e' < 2, ∀ k < 2, C * ((1 - d k) * ((1 - x e) * (1 - y e') * B0 0 0 + (1 - x e) * y e' * B0 0 1 + x e * (1 - y e') * B0 1 0 + x e * y e' * B0 1 1) +
        d k * ((1 - x e) * (1 - y e') * B1 0 0 + (1 - x e) * y e' * B1 0 1 + x e * (1 - y e') * B1 1 0 + x e * y e' * B1 1 1)) ≤
      ((1 - g k) * bl t0 c c' (u e) (v e') + g k * bl t1 c c' (u e) (v e') + r - o) / 2 ^ 16) :
    C * ((1 - a1 x σ) * (1 - a1 y τ) * ((1 - a1 d η) * B0 0 0 + a1 d η * B1 0 0) + (1 - a1 x σ) * a1 y τ * ((1 - a1 d η) * B0 0 1 + a1 d η * B1 0 1) +
      a1 x σ * (1 - a1 y τ) * ((1 - a1 d η) * B0 1 0 + a1 d η * B1 1 0) + a1 x σ * a1 y τ * ((1 - a1 d η) * B0 1 1 + a1 d η * B1 1 1)) ≤
    ((1 - a1 g η) * bl t0 c c' (a1 u σ) (a1 v τ) + a1 g η * bl t1 c c' (a1 u σ) (a1 v τ) + r - o) / 2 ^ 16 := by
  have := a3_mono hσ hτ hη h
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · simp only [a3, a2, a1]; ring
  · simp only [a3, a2, a1, bl]; ring

theorem mix01 {σ a b : ℝ} (h : σ ∈ Set.Icc (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) : (1 - σ) * a + σ * b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨add_nonneg (mul_nonneg (sub_nonneg.2 h.2) ha.1) (mul_nonneg h.1 hb.1), by linarith [mul_le_mul_of_nonneg_left hb.2 h.1, mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.2 h.2)]⟩

/-- **A good rectangle bounds the pair term by the table.** -/
theorem dom_ok {Q : Tab} (hQ : Q.OK) {g : GridD} {q : ℕ → Quad} {ku kd o : ℕ} {J : Rct} (hB : BlockB g q (10000 * √3) kd ku J.n o J.R J.u J.S J.v J.V00 J.V01 J.V10 J.V11)
    (h : Q.dom o ku kd J = true) {p p' θ γ : ℝ} {t : ℕ} (hp : 0 < p) (hp' : 0 < p') (hz : if J.zp then p ≤ nd Q.Y 0 else nd Q.Y 0 ≤ p) (hz' : if J.zq then p' ≤ nd Q.Y 0 else nd Q.Y 0 ≤ p')
    (R : Q.Rep (max p (nd Q.Y 0)) (max p' (nd Q.Y 0)) θ J.c J.c' J.a J.b t γ) :
    -(10000 * √3 * Vterm g.L g.bd q p p' θ) ≤ Q.val J.c J.c' J.a J.b t (plc Q.Y J.c (max p (nd Q.Y 0))) (plc Q.Y J.c' (max p' (nd Q.Y 0))) γ := by
  unfold Tab.dom at h
  extract_lets s U W n L00 L01 L10 L11 r tw at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨sx, sy⟩, n0⟩, n1⟩, n2⟩, kd0⟩, s0⟩, dm⟩ := h
  obtain ⟨σ, hσ, u0, mx0, mx1, lx0, lx1, ep, eu⟩ := sideOK_ok hQ.inc.2 s0 R.lt sx hp hz R.pa
  obtain ⟨τ, hτ, v0, my0, my1, ly0, ly1, eq, ev⟩ := sideOK_ok hQ.inc.2 s0 (by have := R.hc; have := R.lt; omega) sy hp' hz' R.pb
  obtain ⟨m, η, hm, mt, hη, kn, eg, eθ⟩ := both n0 n1 n2 R.ht R.hg
  set N := max n 2048
  set a := N / n
  set b := N / 2048
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have a0 : (0 : ℝ) < a := by exact_mod_cast Nat.div_pos (le_max_left _ _) n0
  have b0 : (0 : ℝ) < b := by exact_mod_cast Nat.div_pos (le_max_right _ _) (by norm_num)
  have UW : (0 : ℝ) < 256 * J.u := by positivity
  have WW : (0 : ℝ) < 256 * J.v := by positivity
  have sr : (0 : ℝ) < s := by exact_mod_cast s0
  -- places as functions of the end
  obtain ⟨x, dx⟩ : ∃ x : ℕ → ℝ, ∀ e, x e = ((if e = 0 then J.X0 else J.X1 : ℕ) : ℝ) / (256 * J.u) := ⟨_, fun _ => rfl⟩
  obtain ⟨y, dy⟩ : ∃ y : ℕ → ℝ, ∀ e, y e = ((if e = 0 then J.Y0 else J.Y1 : ℕ) : ℝ) / (256 * J.v) := ⟨_, fun _ => rfl⟩
  obtain ⟨u, du⟩ : ∃ u : ℕ → ℝ, ∀ e, u e = ((if J.zp then 0 else J.a + e : ℕ) : ℝ) / s := ⟨_, fun _ => rfl⟩
  obtain ⟨v, dv⟩ : ∃ v : ℕ → ℝ, ∀ e, v e = ((if J.zq then 0 else J.b + e : ℕ) : ℝ) / s := ⟨_, fun _ => rfl⟩
  obtain ⟨d, dd⟩ : ∃ d : ℕ → ℝ, ∀ k, d k = ((m % a : ℕ) + k) / a := ⟨_, fun _ => rfl⟩
  obtain ⟨gg, dg⟩ : ∃ g : ℕ → ℝ, ∀ k, g k = ((m % b : ℕ) + k) / b := ⟨_, fun _ => rfl⟩
  obtain ⟨V, v00, v01, v10, v11⟩ : ∃ V : ℕ → ℕ → ℕ, V 0 0 = J.V00 ∧ V 0 1 = J.V01 ∧ V 1 0 = J.V10 ∧ V 1 1 = J.V11 := ⟨fun i j => if i = 0 then (if j = 0 then J.V00 else J.V01) else (if j = 0 then J.V10 else J.V11), rfl, rfl, rfl, rfl⟩
  have hx : (1 - σ) * ((J.X0 : ℝ) / (256 * J.u)) + σ * (J.X1 / (256 * J.u)) = a1 x σ := by simp [a1, dx]
  have hy : (1 - τ) * ((J.Y0 : ℝ) / (256 * J.v)) + τ * (J.Y1 / (256 * J.v)) = a1 y τ := by simp [a1, dy]
  have hu : plc Q.Y J.c (max p (nd Q.Y 0)) = a1 u σ := by rw [eu]; simp only [a1, du]
  have hv : plc Q.Y J.c' (max p' (nd Q.Y 0)) = a1 v τ := by rw [ev]; simp only [a1, dv]
  have hd : ((m % a : ℕ) + η) / (a : ℝ) = a1 d η := by simp only [a1, dd]; push_cast; field_simp; ring
  have hg : γ = a1 gg η := by rw [eg]; simp only [a1, dg]; push_cast; field_simp; ring
  rw [hx] at ep; rw [hy] at eq
  have x01 : a1 x σ ∈ Set.Icc (0 : ℝ) 1 := by rw [← hx]; exact mix01 hσ mx0 mx1
  have y01 : a1 y τ ∈ Set.Icc (0 : ℝ) 1 := by rw [← hy]; exact mix01 hτ my0 my1
  have d01 : a1 d η ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hd]
    have : (m % a : ℕ) + 1 ≤ a := Nat.mod_lt m (Nat.div_pos (le_max_left _ _) n0)
    have : ((m % a : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast this
    exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hη.1) a0.le, (div_le_one a0).2 (by linarith [hη.2])⟩
  have px : 0 < (J.R : ℝ) + 256 * J.u * a1 x σ := by have := hp; rw [ep] at this; exact (div_pos_iff_of_pos_right (by positivity)).1 this
  have py : 0 < (J.S : ℝ) + 256 * J.v * a1 y τ := by have := hp'; rw [eq] at this; exact (div_pos_iff_of_pos_right (by positivity)).1 this
  have B := hB _ x01 _ y01 px py _ d01 ((m / a : ℕ) : ℤ)
  rw [← ep, ← eq] at B
  have θe : 2 * π * ((((m / a : ℕ) : ℤ) : ℝ) + a1 d η) / (J.n : ℝ) = θ := by
    rw [R.hθ, ← hd, mul_div_assoc]
    have : ((((m / a : ℕ) : ℤ) : ℝ) + ((m % a : ℕ) + η) / (a : ℝ)) / (J.n : ℝ) = (t + γ) / 2048 := by exact_mod_cast eθ
    rw [this]; ring
  rw [show 2 * π * ((((m / a : ℕ) : ℤ) : ℝ) + a1 d η) / (J.n : ℝ) = 2 * π * (((((m / a : ℕ) : ℤ) : ℝ) + a1 d η) / (J.n : ℝ)) by ring] at θe
  rw [θe] at B
  refine B.trans ?_
  have uk : unitK (10000 * √3) ku kd = 60000 * ku / (2 ^ 40 * kd) := by
    unfold unitK
    have : √3 ≠ 0 := by positivity
    have : (kd : ℝ) ≠ 0 := by exact_mod_cast kd0.ne'
    field_simp; ring
  have E := ends (C := unitK (10000 * √3) ku kd) (B0 := fun i j => tabW (mkFmtS n 64) o (V i j) ((m / a : ℕ) : ℤ)) (B1 := fun i j => tabW (mkFmtS n 64) o (V i j) (((m / a : ℕ) : ℤ) + 1))
    (t0 := tvv Q.tv t) (t1 := tvv Q.tv (t + 1)) (x := x) (y := y) (u := u) (v := v) (d := d) (g := gg) (r := 2 * Q.rz J.c J.c' J.a J.b t) (o := 2 * Q.oT) hσ hτ hη J.c J.c' (by
      intro e he e' he' k hk
      have D := domC_ok n0 n1 n2 kd0 (Nat.mul_pos (Nat.mul_pos (by norm_num) u0) (Nat.mul_pos (by norm_num) v0)) (Nat.mul_pos s0 s0) (dm e he e' he') hm k hk
      have lxe : (if e = 0 then J.X0 else J.X1) ≤ U := by split_ifs; exacts [lx0, lx1]
      have lye : (if e' = 0 then J.Y0 else J.Y1) ≤ W := by split_ifs; exacts [ly0, ly1]
      have ale : (if J.zp then 0 else J.a + e) ≤ s := by have := R.ha; split_ifs <;> omega
      have ble : (if J.zq then 0 else J.b + e') ≤ s := by have := R.hb; split_ifs <;> omega
      rw [uk]
      refine le_trans (le_of_eq ?_) (D.trans (le_of_eq ?_))
      · rw [get_range (Nat.lt_succ_of_le ((Nat.le_succ _).trans kn)), get_range (Nat.lt_succ_of_le kn)]
        have tb : ∀ i j (k : ℕ), k ≤ n → tabW (mkFmtS n 64) o (V i j) (k : ℤ) = (2 ^ 16 * ((lanes (V i j) n)[k]! : ℝ) - o) / (2 ^ 32 * n) := fun i j k hk => tabW_lanes _ _ n0 hk
        have k1 : (((m / a : ℕ) : ℤ) + 1) = ((m / a + 1 : ℕ) : ℤ) := by push_cast; rfl
        have kn0 := (Nat.le_succ _).trans kn
        rw [k1, tb 0 0 _ kn0, tb 0 1 _ kn0, tb 1 0 _ kn0, tb 1 1 _ kn0, tb 0 0 _ kn, tb 0 1 _ kn, tb 1 0 _ kn, tb 1 1 _ kn]
        simp only [dx, dy, dd]
        push_cast [Nat.cast_sub lxe, Nat.cast_sub lye]
        have e0 : ((U : ℕ) : ℝ) = 256 * J.u := by simp only [U]; push_cast; ring
        have e1 : ((W : ℕ) : ℝ) = 256 * J.v := by simp only [W]; push_cast; ring
        rw [e0, e1]
        simp only [v00, v01, v10, v11, L00, L01, L10, L11]
        generalize ((if e = 0 then (J.X0 : ℝ) else J.X1)) = xx
        generalize ((if e' = 0 then (J.Y0 : ℝ) else J.Y1)) = yy
        generalize (256 * (J.u : ℝ)) = UU at *
        generalize (256 * (J.v : ℝ)) = VV at *
        have ea : ((max n 2048 / n : ℕ) : ℝ) = (a : ℝ) := rfl
        have em : ((m % (max n 2048 / n) : ℕ) : ℝ) = ((m % a : ℕ) : ℝ) := rfl
        try rw [ea]
        try rw [em]
        congr 1
        field_simp
        ring
      · rw [mt, get_range (by have := R.ht; omega), get_range (by have := R.ht; omega)]
        simp only [r]
        rw [get_range R.ht]
        simp only [du, dv, dg, bl, tvv, tw]
        generalize (if J.zp then 0 else J.a + e) = al at *
        generalize (if J.zq then 0 else J.b + e') = be at *
        push_cast [Nat.cast_sub ale, Nat.cast_sub ble]
        congr 1
        field_simp
        ring)
  unfold Tab.val
  rw [hu, hv, hg]
  refine le_trans (le_of_eq ?_) E
  simp only [v00, v01, v10, v11, ang]
  rfl
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.dom_ok
