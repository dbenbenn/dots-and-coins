import Solutions.Sigma15R.BesJ
/-! # Scans of Bessel series: the table of the one-partner series, the boxes in angle and distance -/
set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
namespace SigmaFifteen.Bes
open SigmaFourteen.Rotlat SigmaFifteen.FarR Set

/-! ### The third side -/
theorem opp_norm (r z φ : ℝ) : opp r z φ = ‖(r : ℂ) - z * Complex.exp (φ * Complex.I)‖ := by
  rw [opp_eq, Complex.norm_def, Complex.normSq_apply, Complex.exp_mul_I]
  congr 1; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]; ring
theorem opp_lip (r z z' φ : ℝ) : opp r z φ ≤ opp r z' φ + |z - z'| := by
  rw [opp_norm, opp_norm]
  have e : (r : ℂ) - z * Complex.exp (φ * Complex.I) = (r - z' * Complex.exp (φ * Complex.I)) + ((z' - z : ℝ) : ℂ) * Complex.exp (φ * Complex.I) := by push_cast; ring
  rw [e]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
theorem opp_mono {r z φ φ' : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z) (h0 : 0 ≤ φ) (h : φ ≤ φ') (h1 : φ' ≤ Real.pi) : opp r z φ ≤ opp r z φ' := by
  unfold opp; refine Real.sqrt_le_sqrt ?_
  have := Real.cos_le_cos_of_nonneg_of_le_pi h0 h1 h
  have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * r * z)
  linarith
theorem opp_nonneg (r z φ : ℝ) : 0 ≤ opp r z φ := Real.sqrt_nonneg _
theorem opp_sq' (r z φ : ℝ) : opp r z φ ^ 2 = r ^ 2 + z ^ 2 - 2 * r * z * Real.cos φ := by
  rw [opp_eq, Real.sq_sqrt (by positivity)]; linear_combination z ^ 2 * Real.sin_sq_add_cos_sq φ

/-! ### The table -/
structure TabR (S : STab) (f : ℝ → ℝ) : Prop where
  g : S.g ≤ 40
  ent : ∀ k, k + 1 < S.A.size → ∀ x ∈ Icc (((S.k0 + k : ℕ) : ℝ) / 2 ^ S.g) (((S.k0 + k + 1 : ℕ) : ℝ) / 2 ^ S.g), ∀ b : ℤ, S.A.getD k (2 ^ 60) ≤ b → S.A.getD (k + 1) (2 ^ 60) ≤ b → f x ≤ b / 2 ^ 30
  mx : ∀ i < S.A.size, S.A.getD i (2 ^ 60) ≤ S.mx

theorem fillS_get (tb : Array (ℤ × ℤ)) (O : On) (g : ℕ) (ls : ℤ) : ∀ (n k : ℕ) (A : Array ℤ), (fillS tb O g ls n k A).size = A.size + n ∧
    (∀ i < A.size, (fillS tb O g ls n k A).getD i (2 ^ 60) = A.getD i (2 ^ 60)) ∧ ∀ m < n, (fillS tb O g ls n k A).getD (A.size + m) (2 ^ 60) = valO tb O g (k + m) + ls
  | 0, k, A => by simp [fillS]
  | n + 1, k, A => by
    obtain ⟨h1, h2, h3⟩ := fillS_get tb O g ls n (k + 1) (A.push (valO tb O g k + ls))
    rw [fillS]; rw [Array.size_push] at h1 h2 h3
    refine ⟨by omega, fun i hi => ?_, fun m hm => ?_⟩
    · rw [h2 i (by omega)]; simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hi]
    · rcases m with _ | m
      · rw [add_zero, h2 _ (by omega)]; simp [Array.getD_eq_getD_getElem?]
      · rw [show A.size + (m + 1) = A.size + 1 + m by ring, h3 m (by omega), show k + 1 + m = k + (m + 1) by ring]
theorem foldl_max (l : List ℤ) : ∀ a : ℤ, a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a; obtain ⟨h1, h2⟩ := ih (max a b)
    refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx

theorem mkS_ok {O : On} {c0 : ℝ} {L : List (ℕ × ℝ)} (h : OnR O c0 L) {g k0 n w : ℕ} (hg : g ≤ 40) (hw : W0 w ((k0 : ℝ) / 2 ^ g)) (hn : k0 + n ≤ 2 ^ 24 + 1) :
    TabR (mkS tab O g k0 n (Int.ofNat (loss O.dd w g))) (ser1 c0 L) ∧ (mkS tab O g k0 n (Int.ofNat (loss O.dd w g))).A.size = n := by
  obtain ⟨T, hT⟩ : ∃ T, T = tab := ⟨_, rfl⟩
  set ls : ℤ := Int.ofNat (loss O.dd w g) with hls
  obtain ⟨h1, -, h3⟩ := fillS_get tab O g ls n k0 #[]
  have eA : (mkS tab O g k0 n ls).A = fillS tab O g ls n k0 #[] := by unfold mkS; rfl
  have eg : (mkS tab O g k0 n ls).g = g := by unfold mkS; rfl
  have ek : (mkS tab O g k0 n ls).k0 = k0 := by unfold mkS; rfl
  have em : (mkS tab O g k0 n ls).mx = (fillS tab O g ls n k0 #[]).foldl max (-(2 ^ 60)) := by unfold mkS; rfl
  simp only [Array.size_empty, zero_add, List.size_toArray, List.length_nil] at h1 h3
  refine ⟨⟨by rw [eg]; exact hg, ?_, ?_⟩, by rw [eA]; exact h1⟩
  · rw [eA, eg, ek, h1]
    intro k hk x hx b b0 b1
    rw [h3 k (by omega)] at b0; rw [h3 (k + 1) hk] at b1
    have q := ser1_cell h hw (e := g) (j := k0 + k) (by omega) (div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity)) (t := b - ls) (by linarith) (by rw [add_assoc]; linarith) hx
    rwa [hls, Int.ofNat_eq_natCast, sub_add_cancel] at q
  · rw [eA, em]
    intro i hi
    rw [h1] at hi
    rw [← Array.foldl_toList]
    refine (foldl_max _ _).2 _ ?_
    have hi' : i < (fillS tab O g ls n k0 #[]).size := by rw [h1]; exact hi
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi']; simp

theorem rle_get {A : Array ℤ} {b : ℤ} : ∀ (n i : ℕ), rle A b n i = true → ∀ k ≤ n, A.getD (i + k) (2 ^ 60) ≤ b
  | 0, i, h, k, hk => by
    obtain rfl : k = 0 := by omega
    simpa [rle] using h
  | n + 1, i, h, k, hk => by
    rw [rle, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases k with _ | k
    · exact h.1
    · have := rle_get n (i + 1) h.2 k (by omega)
      rwa [show i + 1 + k = i + (k + 1) by ring] at this

/-! ### Bilinear functions -/
def bil (p dp z dz v00 v01 v10 v11 x y : ℝ) : ℝ := lin z (z + 2 * dz) (lin p (p + 2 * dp) v00 v10 x) (lin p (p + 2 * dp) v01 v11 x) y
theorem lin_L {a d u v x : ℝ} (hd : 0 < d) : lin a (a + 2 * d) u v x = lin a (a + d) u ((u + v) / 2) x := by
  unfold lin; have : d ≠ 0 := hd.ne'
  rw [show a + 2 * d - a = 2 * d by ring, show a + d - a = d by ring]; field_simp; ring
theorem lin_R {a d u v x : ℝ} (hd : 0 < d) : lin a (a + 2 * d) u v x = lin (a + d) (a + d + d) ((u + v) / 2) v x := by
  unfold lin; have : d ≠ 0 := hd.ne'
  rw [show a + 2 * d - a = 2 * d by ring, show a + d + d - (a + d) = d by ring]; field_simp; ring
theorem lin_avg (a b u v u' v' x : ℝ) : (lin a b u v x + lin a b u' v' x) / 2 = lin a b ((u + u') / 2) ((v + v') / 2) x := by unfold lin; ring
theorem half {d : ℝ} (hd : 0 < d) : 0 < d / 2 := by linarith

theorem bil_le {p dp z dz v00 v01 v10 v11 x y c : ℝ} (h1 : 0 < dp) (h2 : 0 < dz) (hx : x ∈ Icc p (p + 2 * dp)) (hy : y ∈ Icc z (z + 2 * dz)) (a : v00 ≤ c) (b : v01 ≤ c) (d : v10 ≤ c) (e : v11 ≤ c) :
    bil p dp z dz v00 v01 v10 v11 x y ≤ c := lin_le hy (by linarith) (lin_le hx (by linarith) a d) (lin_le hx (by linarith) b e)
/-- a quarter of the box: `u..` are upper bounds of the values at its corners -/
theorem bil_LL {p dp z dz v00 v01 v10 v11 x y a0 c0 m : ℝ} (h1 : 0 < dp) (h2 : 0 < dz) (hx : x ∈ Icc p (p + dp)) (hy : y ∈ Icc z (z + dz)) (ha : (v00 + v01) / 2 ≤ a0) (hc : (v00 + v10) / 2 ≤ c0)
    (hm : ((v00 + v01) / 2 + (v10 + v11) / 2) / 2 ≤ m) : bil p dp z dz v00 v01 v10 v11 x y ≤ bil p (dp / 2) z (dz / 2) v00 a0 c0 m x y := by
  unfold bil; rw [mul_div_cancel₀ dp two_ne_zero, mul_div_cancel₀ dz two_ne_zero, lin_L h2, lin_avg, lin_L h1, lin_L h1]
  exact lin_mono hy (by linarith) (lin_mono hx (by linarith) le_rfl hc) (lin_mono hx (by linarith) ha hm)
theorem bil_LR {p dp z dz v00 v01 v10 v11 x y a0 c1 m : ℝ} (h1 : 0 < dp) (h2 : 0 < dz) (hx : x ∈ Icc p (p + dp)) (hy : y ∈ Icc (z + dz) (z + dz + dz)) (ha : (v00 + v01) / 2 ≤ a0) (hc : (v01 + v11) / 2 ≤ c1)
    (hm : ((v00 + v01) / 2 + (v10 + v11) / 2) / 2 ≤ m) : bil p dp z dz v00 v01 v10 v11 x y ≤ bil p (dp / 2) (z + dz) (dz / 2) a0 v01 m c1 x y := by
  unfold bil; rw [mul_div_cancel₀ dp two_ne_zero, mul_div_cancel₀ dz two_ne_zero, lin_R h2, lin_avg, lin_L h1, lin_L h1]
  exact lin_mono hy (by linarith) (lin_mono hx (by linarith) ha hm) (lin_mono hx (by linarith) le_rfl hc)
theorem bil_RL {p dp z dz v00 v01 v10 v11 x y a1 c0 m : ℝ} (h1 : 0 < dp) (h2 : 0 < dz) (hx : x ∈ Icc (p + dp) (p + dp + dp)) (hy : y ∈ Icc z (z + dz)) (ha : (v10 + v11) / 2 ≤ a1) (hc : (v00 + v10) / 2 ≤ c0)
    (hm : ((v00 + v01) / 2 + (v10 + v11) / 2) / 2 ≤ m) : bil p dp z dz v00 v01 v10 v11 x y ≤ bil (p + dp) (dp / 2) z (dz / 2) c0 m v10 a1 x y := by
  unfold bil; rw [mul_div_cancel₀ dp two_ne_zero, mul_div_cancel₀ dz two_ne_zero, lin_L h2, lin_avg, lin_R h1, lin_R h1]
  exact lin_mono hy (by linarith) (lin_mono hx (by linarith) hc le_rfl) (lin_mono hx (by linarith) hm ha)
theorem bil_RR {p dp z dz v00 v01 v10 v11 x y a1 c1 m : ℝ} (h1 : 0 < dp) (h2 : 0 < dz) (hx : x ∈ Icc (p + dp) (p + dp + dp)) (hy : y ∈ Icc (z + dz) (z + dz + dz)) (ha : (v10 + v11) / 2 ≤ a1) (hc : (v01 + v11) / 2 ≤ c1)
    (hm : ((v00 + v01) / 2 + (v10 + v11) / 2) / 2 ≤ m) : bil p dp z dz v00 v01 v10 v11 x y ≤ bil (p + dp) (dp / 2) (z + dz) (dz / 2) m c1 a1 v11 x y := by
  unfold bil; rw [mul_div_cancel₀ dp two_ne_zero, mul_div_cancel₀ dz two_ne_zero, lin_R h2, lin_avg, lin_R h1, lin_R h1]
  exact lin_mono hy (by linarith) (lin_mono hx (by linarith) hm ha) (lin_mono hx (by linarith) hc le_rfl)

theorem mid_up (a b : ℤ) : ((a : ℝ) + b) / 2 ≤ (((a + b) >>> 1 + 1 : ℤ) : ℝ) := by
  have := (shr_real (a + b) 1).1; push_cast at this ⊢; norm_num at this ⊢; linarith

/-! ### A box -/
/-- the angle of `x`, unit `2^-62` turns -/
def an (x : ℝ) : ℝ := 2 * Real.pi * x / 2 ^ 62
theorem an_mono {x y : ℝ} (h : x ≤ y) : an x ≤ an y := by unfold an; have := Real.pi_pos; gcongr
theorem an_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ an x := by unfold an; have := Real.pi_pos; positivity
theorem an_le {x : ℝ} (h : x ≤ 2 ^ 61) : an x ≤ Real.pi := by
  refine (an_mono h).trans (le_of_eq ?_); unfold an; norm_num; ring
def CsT (T : Array (ℤ × ℤ)) : Prop := ∀ t : ℕ, t < 2 ^ 62 → |((cs T t).1 : ℝ) / 2 ^ 30 - Real.cos (an t)| ≤ 6 / 2 ^ 30
theorem csT_tab : CsT tab := fun _ ht => (cs_near ht).1

/-- the two roots -/
theorem root_lo {T : Array (ℤ × ℤ)} (hT : CsT T) {R zm p s : ℕ} (hp : p < 2 ^ 62)
    (h : s * s ≤ ((Int.ofNat R * Int.ofNat R + Int.ofNat zm * Int.ofNat zm) - (2 * Int.ofNat R * Int.ofNat zm * ((cs T p).1 + 16)) >>> 30 - 1).toNat) : (s : ℝ) ≤ opp (R / 2 ^ 40) (zm / 2 ^ 40) (an p) * 2 ^ 40 := by
  have c := abs_le.1 (hT p hp)
  set C := (cs T p).1
  set W : ℤ := 2 * Int.ofNat R * Int.ofNat zm * (C + 16) with hW
  have sh := (shr_real W 30).1
  have o2 := opp_sq' (R / 2 ^ 40) (zm / 2 ^ 40) (an p)
  have o0 := opp_nonneg (R / 2 ^ 40) (zm / 2 ^ 40) (an p)
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
  rw [mul_pow, o2]
  have e : ((R : ℝ) / 2 ^ 40) ^ 2 + (zm / 2 ^ 40) ^ 2 - 2 * (R / 2 ^ 40) * (zm / 2 ^ 40) * Real.cos (an p) = (R ^ 2 + zm ^ 2 - 2 * R * zm * Real.cos (an p)) / (2 ^ 40) ^ 2 := by ring
  rw [e, div_mul_cancel₀ _ (by positivity)]
  rcases lt_or_ge ((Int.ofNat R * Int.ofNat R + Int.ofNat zm * Int.ofNat zm) - W >>> 30 - 1) 0 with hn | hn
  · rw [Int.toNat_of_nonpos hn.le] at h
    have : s = 0 := by nlinarith
    rw [this]; have b := Real.cos_le_one (an p)
    have : 2 * (R : ℝ) * zm * Real.cos (an p) ≤ 2 * R * zm * 1 := mul_le_mul_of_nonneg_left b (by positivity)
    push_cast; nlinarith [sq_nonneg ((R : ℝ) - zm)]
  · have h : ((s * s : ℕ) : ℤ) ≤ (Int.ofNat R * Int.ofNat R + Int.ofNat zm * Int.ofNat zm) - W >>> 30 - 1 := by
      rw [← Int.toNat_of_nonneg hn]; exact Int.ofNat_le.2 h
    have h : (s : ℝ) * s ≤ (R * R + zm * zm) - ((W >>> 30 : ℤ) : ℝ) - 1 := by
      have : ((((s * s : ℕ) : ℤ)) : ℝ) ≤ (((Int.ofNat R * Int.ofNat R + Int.ofNat zm * Int.ofNat zm) - W >>> 30 - 1 : ℤ) : ℝ) := Int.cast_le.2 h
      simp only [Int.ofNat_eq_natCast] at this; push_cast at this; exact this
    have eW : (W : ℝ) / 2 ^ 30 = 2 * R * zm * ((C : ℝ) / 2 ^ 30 + 16 / 2 ^ 30) := by rw [hW]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
    have k : 2 * (R : ℝ) * zm * Real.cos (an p) ≤ 2 * R * zm * ((C : ℝ) / 2 ^ 30 + 16 / 2 ^ 30) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : (6 : ℝ) / 2 ^ 30 ≤ 16 / 2 ^ 30 := by norm_num
      linarith [c.1]
    rw [eW] at sh; nlinarith
theorem root_hi {T : Array (ℤ × ℤ)} (hT : CsT T) {R zm p s : ℕ} (hp : p < 2 ^ 62)
    (h : ((Int.ofNat R * Int.ofNat R + Int.ofNat zm * Int.ofNat zm) - (2 * Int.ofNat R * Int.ofNat zm * ((cs T p).1 - 16)) >>> 30 + 1).toNat ≤ s * s) : opp (R / 2 ^ 40) (zm / 2 ^ 40) (an p) * 2 ^ 40 ≤ s := by
  have c := abs_le.1 (hT p hp)
  set C := (cs T p).1
  set W : ℤ := 2 * Int.ofNat R * Int.ofNat zm * (C - 16) with hW
  have sh := (shr_real W 30).2
  have o2 := opp_sq' (R / 2 ^ 40) (zm / 2 ^ 40) (an p)
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
  rw [mul_pow, o2]
  have e : ((R : ℝ) / 2 ^ 40) ^ 2 + (zm / 2 ^ 40) ^ 2 - 2 * (R / 2 ^ 40) * (zm / 2 ^ 40) * Real.cos (an p) = (R ^ 2 + zm ^ 2 - 2 * R * zm * Real.cos (an p)) / (2 ^ 40) ^ 2 := by ring
  rw [e, div_mul_cancel₀ _ (by positivity)]
  have h : (Int.ofNat R * Int.ofNat R + Int.ofNat zm * Int.ofNat zm) - W >>> 30 + 1 ≤ ((s * s : ℕ) : ℤ) := (Int.self_le_toNat _).trans (Int.ofNat_le.2 h)
  have h : ((R : ℝ) * R + zm * zm) - ((W >>> 30 : ℤ) : ℝ) + 1 ≤ s * s := by
    have : (((Int.ofNat R * Int.ofNat R + Int.ofNat zm * Int.ofNat zm) - W >>> 30 + 1 : ℤ) : ℝ) ≤ ((((s * s : ℕ) : ℤ)) : ℝ) := Int.cast_le.2 h
    simp only [Int.ofNat_eq_natCast] at this; push_cast at this; exact this
  have eW : (W : ℝ) / 2 ^ 30 = 2 * R * zm * ((C : ℝ) / 2 ^ 30 - 16 / 2 ^ 30) := by rw [hW]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  have k : 2 * (R : ℝ) * zm * ((C : ℝ) / 2 ^ 30 - 16 / 2 ^ 30) ≤ 2 * R * zm * Real.cos (an p) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (6 : ℝ) / 2 ^ 30 ≤ 16 / 2 ^ 30 := by norm_num
    linarith [c.2]
  rw [eW] at sh; nlinarith

/-- a leaf that looks at the table -/
theorem leaf {S : STab} {f : ℝ → ℝ} (hS : TabR S f) {b : ℤ} {s0 s1 dz : ℕ} (k0 : S.k0 ≤ (s0 - dz) >>> (40 - S.g))
    (h : rle S.A b ((s1 + dz) >>> (40 - S.g) + 1 - (s0 - dz) >>> (40 - S.g)) ((s0 - dz) >>> (40 - S.g) - S.k0) = true) {o : ℝ} (o0 : 0 ≤ o) (l : (s0 : ℝ) - dz ≤ o * 2 ^ 40) (u : o * 2 ^ 40 ≤ s1 + dz)
    (r : o < ((S.k0 + (S.A.size - 1) : ℕ) : ℝ) / 2 ^ S.g) : f o ≤ b / 2 ^ 30 := by
  have hg := hS.g
  set i0 := (s0 - dz) >>> (40 - S.g) with hi0
  set i1 := (s1 + dz) >>> (40 - S.g) with hi1
  have e40 : (2 : ℝ) ^ 40 = 2 ^ S.g * 2 ^ (40 - S.g) := by rw [← pow_add]; congr 1; omega
  have p1 : (0 : ℝ) < 2 ^ (40 - S.g) := by positivity
  have p2 : (0 : ℝ) < 2 ^ S.g := by positivity
  set k := ⌊o * 2 ^ S.g⌋₊ with hk
  have k1 : (k : ℝ) ≤ o * 2 ^ S.g := Nat.floor_le (by positivity)
  have k2 : o * 2 ^ S.g < k + 1 := Nat.lt_floor_add_one _
  have a0 : i0 ≤ k := by
    refine Nat.le_floor ?_
    rw [hi0, Nat.shiftRight_eq_div_pow]
    refine Nat.cast_div_le.trans ?_
    push_cast; rw [div_le_iff₀ p1, mul_assoc, ← e40]
    rcases le_total s0 dz with q | q
    · rw [Nat.sub_eq_zero_of_le q]; push_cast; positivity
    · rw [Nat.cast_sub q]; exact l
  have a1 : k ≤ i1 := by
    rw [hi1, Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (by positivity)]
    have : (k : ℝ) * 2 ^ (40 - S.g) ≤ s1 + dz := le_trans (by rw [e40, ← mul_assoc]; exact mul_le_mul_of_nonneg_right k1 p1.le) u
    exact_mod_cast this
  have a2 : k < S.k0 + (S.A.size - 1) := by
    rw [lt_div_iff₀ p2] at r; exact_mod_cast k1.trans_lt r
  have r0 := rle_get _ _ h (k - i0) (by omega)
  have r1 := rle_get _ _ h (k + 1 - i0) (by omega)
  rw [show i0 - S.k0 + (k - i0) = k - S.k0 by omega] at r0
  rw [show i0 - S.k0 + (k + 1 - i0) = k - S.k0 + 1 by omega] at r1
  refine hS.ent (k - S.k0) (by omega) o ⟨?_, ?_⟩ b r0 r1
  · rw [div_le_iff₀ p2, show S.k0 + (k - S.k0) = k by omega]; exact k1
  · rw [le_div_iff₀ p2, show S.k0 + (k - S.k0) + 1 = k + 1 by omega]; push_cast; exact k2.le

theorem TabR.le_mx {S : STab} {f : ℝ → ℝ} (hS : TabR S f) {o : ℝ} (l : (S.k0 : ℝ) / 2 ^ S.g ≤ o) (r : o < ((S.k0 + (S.A.size - 1) : ℕ) : ℝ) / 2 ^ S.g) : f o ≤ S.mx / 2 ^ 30 := by
  have hn : 0 < S.A.size - 1 := by
    have p2 : (0 : ℝ) < 2 ^ S.g := by positivity
    have := l.trans_lt r
    rw [div_lt_div_iff_of_pos_right p2] at this
    have : S.k0 < S.k0 + (S.A.size - 1) := by exact_mod_cast this
    omega
  obtain ⟨i, hi, hx⟩ := cell_of hn l r.le
  exact hS.ent i (by omega) o hx _ (hS.mx i (by omega)) (hS.mx (i + 1) (by omega))

theorem box_leaf {T : Array (ℤ × ℤ)} (hT : CsT T) {S : STab} {f : ℝ → ℝ} (hS : TabR S f) {R : ℕ} {b : ℤ} {p dp z dz : ℕ} {v00 v01 v10 v11 : ℤ} {s0 s1 : ℕ}
    (h : max (max v00 v01) (max v10 v11) + S.mx ≤ b ∨ ((((s0 * s0 ≤ ((Int.ofNat R * Int.ofNat R + Int.ofNat (z + dz) * Int.ofNat (z + dz)) - (2 * Int.ofNat R * Int.ofNat (z + dz) * ((cs T p).1 + 16)) >>> 30 - 1).toNat ∧
      ((Int.ofNat R * Int.ofNat R + Int.ofNat (z + dz) * Int.ofNat (z + dz)) - (2 * Int.ofNat R * Int.ofNat (z + dz) * ((cs T (p + 2 * dp)).1 - 16)) >>> 30 + 1).toNat ≤ s1 * s1) ∧ S.k0 ≤ (s0 - dz) >>> (40 - S.g)) ∧
      rle S.A (b - max (max v00 v01) (max v10 v11)) ((s1 + dz) >>> (40 - S.g) + 1 - (s0 - dz) >>> (40 - S.g)) ((s0 - dz) >>> (40 - S.g) - S.k0) = true)))
    (h1 : 0 < dp) (h2 : 0 < dz) (h3 : p + 2 * dp ≤ 2 ^ 61) {x y : ℝ} (hx : x ∈ Icc (p : ℝ) (p + 2 * dp)) (hy : y ∈ Icc (z : ℝ) (z + 2 * dz))
    (o1 : (S.k0 : ℝ) / 2 ^ S.g ≤ opp (R / 2 ^ 40) (y / 2 ^ 40) (an x)) (o2 : opp (R / 2 ^ 40) (y / 2 ^ 40) (an x) < ((S.k0 + (S.A.size - 1) : ℕ) : ℝ) / 2 ^ S.g) :
    f (opp (R / 2 ^ 40) (y / 2 ^ 40) (an x)) * 2 ^ 30 + bil p dp z dz v00 v01 v10 v11 x y ≤ b := by
  set v := max (max v00 v01) (max v10 v11) with hv
  have r1 : (0 : ℝ) < dp := by exact_mod_cast h1
  have r2 : (0 : ℝ) < dz := by exact_mod_cast h2
  have B : bil p dp z dz v00 v01 v10 v11 x y ≤ v := bil_le r1 r2 hx hy (Int.cast_le.2 (by simp [hv])) (Int.cast_le.2 (by simp [hv])) (Int.cast_le.2 (by simp [hv])) (Int.cast_le.2 (by simp [hv]))
  have fin : ∀ c : ℤ, v + c ≤ b → f (opp (R / 2 ^ 40) (y / 2 ^ 40) (an x)) ≤ c / 2 ^ 30 → f (opp (R / 2 ^ 40) (y / 2 ^ 40) (an x)) * 2 ^ 30 + bil p dp z dz v00 v01 v10 v11 x y ≤ b := fun c hc hf => by
    rw [le_div_iff₀ (by positivity)] at hf
    have : (v : ℝ) + c ≤ b := by exact_mod_cast hc
    linarith
  rcases h with h | ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
  · exact fin _ h (hS.le_mx o1 o2)
  · have p0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have pe : (p : ℝ) + 2 * dp ≤ 2 ^ 61 := by exact_mod_cast h3
    have ym : |y / 2 ^ 40 - ((z + dz : ℕ) : ℝ) / 2 ^ 40| * 2 ^ 40 ≤ (dz : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40), div_mul_cancel₀ _ (by positivity), abs_le]; push_cast; constructor <;> linarith [hy.1, hy.2]
    have ri := root_lo hT (by omega) a1
    have ro := root_hi hT (by omega) a2
    refine fin (b - v) (by linarith) (leaf hS a3 a4 (opp_nonneg _ _ _) ?_ ?_ o2)
    · have m := opp_mono (r := R / 2 ^ 40) (z := ((z + dz : ℕ) : ℝ) / 2 ^ 40) (by positivity) (by positivity) (an_nonneg p0) (an_mono hx.1) (an_le (hx.2.trans pe))
      have l := opp_lip (R / 2 ^ 40) (((z + dz : ℕ) : ℝ) / 2 ^ 40) (y / 2 ^ 40) (an x)
      rw [abs_sub_comm] at l
      nlinarith [mul_le_mul_of_nonneg_right (m.trans l) (by positivity : (0 : ℝ) ≤ 2 ^ 40)]
    · have m := opp_mono (r := R / 2 ^ 40) (z := ((z + dz : ℕ) : ℝ) / 2 ^ 40) (by positivity) (by positivity) (an_nonneg (p0.trans hx.1)) (an_mono hx.2) (an_le pe)
      have l := opp_lip (R / 2 ^ 40) (y / 2 ^ 40) (((z + dz : ℕ) : ℝ) / 2 ^ 40) (an x)
      push_cast at ro m l ym ⊢
      nlinarith [mul_le_mul_of_nonneg_right (l.trans (add_le_add m le_rfl)) (by positivity : (0 : ℝ) ≤ 2 ^ 40)]

set_option maxHeartbeats 2000000 in
/-- **a box is right** -/
theorem box_sound {T : Array (ℤ × ℤ)} (hT : CsT T) {S : STab} {f : ℝ → ℝ} (hS : TabR S f) {R : ℕ} {b : ℤ} : ∀ (fu p dp z dz : ℕ) (v00 v01 v10 v11 : ℤ), box T S R b fu p dp z dz v00 v01 v10 v11 = true →
    0 < dp → 0 < dz → p + 2 * dp ≤ 2 ^ 61 → ∀ x ∈ Icc (p : ℝ) (p + 2 * dp), ∀ y ∈ Icc (z : ℝ) (z + 2 * dz),
    (S.k0 : ℝ) / 2 ^ S.g ≤ opp (R / 2 ^ 40) (y / 2 ^ 40) (an x) → opp (R / 2 ^ 40) (y / 2 ^ 40) (an x) < ((S.k0 + (S.A.size - 1) : ℕ) : ℝ) / 2 ^ S.g →
    f (opp (R / 2 ^ 40) (y / 2 ^ 40) (an x)) * 2 ^ 30 + bil p dp z dz v00 v01 v10 v11 x y ≤ b := by
  intro fu
  induction fu with
  | zero =>
    intro p dp z dz v00 v01 v10 v11 h h1 h2 h3 x hx y hy o1 o2
    rw [box] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, or_false] at h
    exact box_leaf hT hS h h1 h2 h3 hx hy o1 o2
  | succ fu ih =>
    intro p dp z dz v00 v01 v10 v11 h h1 h2 h3 x hx y hy o1 o2
    rw [box] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases or_assoc.2 h with h | ⟨⟨d1, d2⟩, ⟨⟨q1, q2⟩, q3⟩, q4⟩
    · exact box_leaf hT hS h h1 h2 h3 hx hy o1 o2
    · have e1 : ((dp / 2 : ℕ) : ℝ) = dp / 2 := by rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero d1) (by norm_num)]; norm_num
      have e2 : ((dz / 2 : ℕ) : ℝ) = dz / 2 := by rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero d2) (by norm_num)]; norm_num
      have r1 : (0 : ℝ) < dp := by exact_mod_cast h1
      have r2 : (0 : ℝ) < dz := by exact_mod_cast h2
      have a0 := mid_up v00 v01; have a1 := mid_up v10 v11; have c0 := mid_up v00 v10; have c1 := mid_up v01 v11
      have m := mid_up ((v00 + v01) >>> 1 + 1) ((v10 + v11) >>> 1 + 1)
      have hm : (((v00 : ℝ) + v01) / 2 + (v10 + v11) / 2) / 2 ≤ ((((v00 + v01) >>> 1 + 1 + ((v10 + v11) >>> 1 + 1)) >>> 1 + 1 : ℤ) : ℝ) := by linarith
      rcases le_total x (p + dp) with x1 | x1 <;> rcases le_total y (z + dz) with y1 | y1
      · have hx' : x ∈ Icc (p : ℝ) (p + dp) := ⟨hx.1, x1⟩
        have hy' : y ∈ Icc (z : ℝ) (z + dz) := ⟨hy.1, y1⟩
        have := ih _ _ _ _ _ _ _ _ q1 (by omega) (by omega) (by omega) x (by rw [e1, mul_div_cancel₀ _ two_ne_zero]; exact hx') y (by rw [e2, mul_div_cancel₀ _ two_ne_zero]; exact hy') o1 o2
        rw [e1, e2] at this; linarith [bil_LL r1 r2 hx' hy' a0 c0 hm]
      · have hx' : x ∈ Icc (p : ℝ) (p + dp) := ⟨hx.1, x1⟩
        have hy' : y ∈ Icc (z + dz : ℝ) (z + dz + dz) := ⟨y1, by linarith [hy.2]⟩
        have := ih _ _ _ _ _ _ _ _ q2 (by omega) (by omega) (by omega) x (by rw [e1, mul_div_cancel₀ _ two_ne_zero]; exact hx') y (by rw [e2, mul_div_cancel₀ _ two_ne_zero]; push_cast; exact hy') o1 o2
        rw [e1, e2, Nat.cast_add] at this; linarith [bil_LR r1 r2 hx' hy' a0 c1 hm]
      · have hx' : x ∈ Icc (p + dp : ℝ) (p + dp + dp) := ⟨x1, by linarith [hx.2]⟩
        have hy' : y ∈ Icc (z : ℝ) (z + dz) := ⟨hy.1, y1⟩
        have := ih _ _ _ _ _ _ _ _ q3 (by omega) (by omega) (by omega) x (by rw [e1, mul_div_cancel₀ _ two_ne_zero]; push_cast; exact hx') y (by rw [e2, mul_div_cancel₀ _ two_ne_zero]; exact hy') o1 o2
        rw [e1, e2, Nat.cast_add] at this; linarith [bil_RL r1 r2 hx' hy' a1 c0 hm]
      · have hx' : x ∈ Icc (p + dp : ℝ) (p + dp + dp) := ⟨x1, by linarith [hx.2]⟩
        have hy' : y ∈ Icc (z + dz : ℝ) (z + dz + dz) := ⟨y1, by linarith [hy.2]⟩
        have := ih _ _ _ _ _ _ _ _ q4 (by omega) (by omega) (by omega) x (by rw [e1, mul_div_cancel₀ _ two_ne_zero]; push_cast; exact hx') y (by rw [e2, mul_div_cancel₀ _ two_ne_zero]; push_cast; exact hy') o1 o2
        rw [e1, e2, Nat.cast_add, Nat.cast_add] at this; linarith [bil_RR r1 r2 hx' hy' a1 c1 hm]
end SigmaFifteen.Bes
