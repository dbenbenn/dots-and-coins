import Solutions.Sigma15.StoZ
/-!
# Next to the distance 0, with a sharper constant

As `StoZ`, for distances up to `ε ≤ 1 / 2000`. Three savings:
* of the strip through the center only the two ends outside the unit disk count;
* the neighbor `P` reaches `y` only if `4 - 2 y.P ≤ 2 ε e.(y - P)`, so an edge counts with the positive part of `e.(y - P)`, and the six positive parts add up to at most `2 √(1 + t²)`;
* the coefficients enter band by band, and `(D, N)` is one of `(0, 0)`, `(1, 0)`, `(0, 1)`, so a change costs one entry of `K` or a difference of two neighboring ones, not the sum of all.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sto
open MeasureTheory SigmaFourteen Finset Num Tile

/-! ### Frames -/
/-- the coordinates of `y` along and across the unit vector `(c, s)` -/
def frm (c s : ℝ) (y : PQ) : ℝ × ℝ := (c * y.1 + √3 * s * y.2, -(s * y.1) + √3 * c * y.2)
theorem frm_meas (c s : ℝ) : Measurable (frm c s) := by unfold frm; fun_prop
theorem frm_vol {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (S : Set (ℝ × ℝ)) : volume (frm c s ⁻¹' S) = ENNReal.ofReal (√3)⁻¹ * volume S := by
  have h30 : (0 : ℝ) < √3 := by positivity
  set f : PQ →ₗ[ℝ] PQ := Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![c, √3 * s; -s, √3 * c] with hf
  have e : frm c s = f := by
    funext y; rw [hf, Matrix.toLin_finTwoProd_apply]; ext <;> simp [frm]
  have hd : LinearMap.det f = √3 := by
    rw [hf, LinearMap.det_toLin, Matrix.det_fin_two_of]; linear_combination √3 * h
  rw [e, Measure.addHaar_preimage_linearMap volume (by rw [hd]; exact h30.ne'), hd, abs_of_pos (by positivity)]
theorem frm_nsq {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (y : PQ) : nsq y = (frm c s y).1 ^ 2 + (frm c s y).2 ^ 2 := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  unfold nsq frm; dsimp only
  linear_combination (-(y.1 ^ 2) - 3 * y.2 ^ 2) * h - y.2 ^ 2 * (c ^ 2 + s ^ 2) * h3
theorem frm_comp {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (β : ℝ) (y : PQ) :
    comp β y = (Real.cos β * c + Real.sin β * s) * (frm c s y).1 + (Real.sin β * c - Real.cos β * s) * (frm c s y).2 := by
  unfold comp frm; dsimp only
  linear_combination (-(Real.cos β * y.1) - √3 * Real.sin β * y.2) * h

/-- the directions of the six neighbors -/
def dr : Fin 6 → ℝ × ℝ := ![(1, 0), (-1, 0), (1 / 2, √3 / 2), (-1 / 2, -(√3 / 2)), (-1 / 2, √3 / 2), (1 / 2, -(√3 / 2))]
theorem dr_one (k : Fin 6) : (dr k).1 ^ 2 + (dr k).2 ^ 2 = 1 := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  fin_cases k <;> norm_num [dr] <;> nlinarith
theorem dr_of {idx : ℕ} (h : idx ∈ nbI) : ∃ k, (ptL idx).1 = 2 * (dr k).1 ∧ √3 * (ptL idx).2 = 2 * (dr k).2 := by
  have e : ∀ x : ℝ, 2 * (x / 2) = x := fun x => by ring
  simp only [nbI, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by simp only [dr, Matrix.cons_val]; norm_num [ptL, ptI, latPt], by norm_num [ptL, ptI, latPt, dr]⟩
  · exact ⟨1, by simp only [dr, Matrix.cons_val]; norm_num [ptL, ptI, latPt], by norm_num [ptL, ptI, latPt, dr]⟩
  · exact ⟨2, by simp only [dr, Matrix.cons_val]; norm_num [ptL, ptI, latPt], by simp only [dr, Matrix.cons_val]; norm_num [ptL, ptI, latPt, e]⟩
  · exact ⟨3, by simp only [dr, Matrix.cons_val]; norm_num [ptL, ptI, latPt], by simp only [dr, Matrix.cons_val]; norm_num [ptL, ptI, latPt, e]⟩
  · exact ⟨4, by simp only [dr, Matrix.cons_val]; norm_num [ptL, ptI, latPt], by simp only [dr, Matrix.cons_val]; norm_num [ptL, ptI, latPt, e]⟩
  · exact ⟨5, by simp only [dr, Matrix.cons_val]; norm_num [ptL, ptI, latPt], by simp only [dr, Matrix.cons_val]; norm_num [ptL, ptI, latPt, e]⟩

/-- the points that the neighbor in the direction `k` may reach -/
def Edg (ε β : ℝ) (k : Fin 6) : Set PQ := {y | 4 - 4 * (frm (dr k).1 (dr k).2 y).1 ≤ 2 * ε * (comp β y - 2 * (Real.cos β * (dr k).1 + Real.sin β * (dr k).2))}
/-- **only points near an edge notice the neighbors** -/
theorem edg_of_arc {ε s β : ℝ} (h1 : ε ≤ 1 / 2000) (hs : 0 < s) (hs1 : s ≤ ε) {y : PQ} (hH : y ∈ Hex) {i j : ℤ} (hl : (i, j) ≠ ((0, 0) : ℤ × ℤ))
    (h : nsq (circ s β + latPt i j) ≤ 2 * ip y (circ s β + latPt i j)) : ∃ k, y ∈ Edg ε β k := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h30 : √3 ≠ (0 : ℝ) := by positivity
  have q1 : nsq y ≤ 4 / 3 := PartA1.nsq_le_of_mem_Hex hH
  obtain ⟨u, hu⟩ : ∃ u : PQ, u = latPt i j := ⟨_, rfl⟩
  have hH' : 2 * ip y u ≤ nsq u := hu ▸ hH i j
  rw [← hu] at h
  obtain ⟨A, hA⟩ : ∃ A, A = comp β y - comp β u := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = nsq u - 2 * ip y u := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by linarith
  have e1 : nsq (circ s β + u) = s ^ 2 + 2 * (s * comp β u) + nsq u := by
    rw [← ip_circ u, ← nsq_circ' s β]; unfold nsq ip; simp only [Prod.fst_add, Prod.snd_add]; ring
  have e2 : ip y (circ s β + u) = s * comp β y + ip y u := by
    rw [← ip_circ]; unfold ip; simp only [Prod.fst_add, Prod.snd_add]; ring
  have G : L + s ^ 2 ≤ 2 * (s * A) := by rw [e1, e2] at h; rw [hL, hA]; linarith
  have A0 : 0 ≤ A := by by_contra k; nlinarith [mul_neg_of_pos_of_neg hs (not_le.1 k), sq_nonneg s]
  have A2 : A ^ 2 ≤ nsq y + L := by
    have a : A = comp β (y - u) := by rw [hA]; unfold comp; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have b : nsq y + L = nsq (y - u) := by rw [PartA1.nsq_sub, hL]; ring
    have c := frm_nsq (Real.cos_sq_add_sin_sq β) (y - u)
    have d : (frm (Real.cos β) (Real.sin β) (y - u)).1 = A := by rw [a]; rfl
    rw [b, c, d]; linarith [sq_nonneg (frm (Real.cos β) (Real.sin β) (y - u)).2]
  have L1 : L ≤ 0.1 := by
    by_contra k; push Not at k
    have : L ≤ 1 / 1000 * A := by nlinarith [sq_nonneg s]
    nlinarith
  have cs : ip y u ^ 2 ≤ nsq y * nsq u := by
    have : nsq y * nsq u - ip y u ^ 2 = 3 * (y.1 * u.2 - y.2 * u.1) ^ 2 := by unfold nsq ip; ring
    linarith [sq_nonneg (y.1 * u.2 - y.2 * u.1)]
  have N0 : 0 ≤ nsq u := by unfold nsq; positivity
  have N12 : nsq u < 12 := by
    by_contra k; push Not at k
    have a1 : nsq u - 0.1 ≤ 2 * ip y u := by linarith
    have a2 : (nsq u - 0.1) ^ 2 ≤ (2 * ip y u) ^ 2 := pow_le_pow_left₀ (by linarith) a1 2
    have a3 : nsq y * nsq u ≤ 4 / 3 * nsq u := by gcongr
    nlinarith
  have hNz : nsq u = (((2 * i + j) ^ 2 + 3 * j ^ 2 : ℤ) : ℝ) := by rw [hu]; simp only [nsq, latPt]; push_cast; ring
  obtain ⟨idx, hi, e⟩ := six hl (by rw [hNz] at N12; exact_mod_cast N12)
  have N4 : nsq u = 4 := by rw [← nbI_pts idx hi, e, ← hu]; rfl
  obtain ⟨k, k1, k2⟩ := dr_of hi
  rw [e, ← hu] at k1 k2
  refine ⟨k, ?_⟩
  have f1 : ip y u = 2 * (frm (dr k).1 (dr k).2 y).1 := by
    unfold ip frm; dsimp only; rw [k1]; linear_combination √3 * y.2 * k2 - y.2 * u.2 * h3
  have f2 : comp β u = 2 * (Real.cos β * (dr k).1 + Real.sin β * (dr k).2) := by
    unfold comp; rw [k1]; linear_combination Real.sin β * k2
  simp only [Edg, Set.mem_ofPred_eq]
  rw [← f2, ← hA]
  have : s * A ≤ ε * A := mul_le_mul_of_nonneg_right hs1 A0
  nlinarith [sq_nonneg s]

theorem mem_W_iff2 {ε s β : ℝ} (h1 : ε ≤ 1 / 2000) (hs : 0 < s) (hs1 : s ≤ ε) {y : PQ} (hH : y ∈ Hex) (hn : ∀ k, y ∉ Edg ε β k) : y ∈ W (circ s β) ↔ 2 * comp β y < s := by
  have o : (2 * ip y (circ s β + latPt 0 0) < nsq (circ s β + latPt 0 0)) ↔ 2 * comp β y < s := by
    have : latPt 0 0 = 0 := by simp [latPt]
    rw [this, add_zero, ip_circ, nsq_circ', show 2 * (s * comp β y) = s * (2 * comp β y) by ring, pow_two, mul_lt_mul_iff_right₀ hs]
  simp only [W, Set.mem_ofPred_eq]
  refine ⟨fun h => o.1 (h 0 0), fun h i j => ?_⟩
  by_cases hl : (i, j) = ((0, 0) : ℤ × ℤ)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl; exact o.2 h
  · by_contra k
    obtain ⟨k, hk⟩ := edg_of_arc h1 hs hs1 hH hl (not_lt.1 k)
    exact hn k hk
theorem mem_WM_iff2 {ε s β : ℝ} (h1 : ε ≤ 1 / 2000) (hs : 0 < s) (hs1 : s ≤ ε) {y : PQ} (hH : y ∈ Hex) (hy : 1 ≤ nsq y) (hn : ∀ k, y ∉ Edg ε β k) :
    y ∈ WM (circ s β) ↔ 2 * comp β y ≤ √(nsq y) * s := by
  have q1 : 1 ≤ √(nsq y) := Real.one_le_sqrt.2 hy
  have o : (2 * ip y (circ s β + latPt 0 0) ≤ √(nsq y) * nsq (circ s β + latPt 0 0)) ↔ 2 * comp β y ≤ √(nsq y) * s := by
    have : latPt 0 0 = 0 := by simp [latPt]
    rw [this, add_zero, ip_circ, nsq_circ', show 2 * (s * comp β y) = s * (2 * comp β y) by ring, show √(nsq y) * s ^ 2 = s * (√(nsq y) * s) by ring, mul_le_mul_iff_right₀ hs]
  simp only [WM, Set.mem_ofPred_eq]
  refine ⟨fun h => o.1 (h 0 0), fun h i j => ?_⟩
  by_cases hl : (i, j) = ((0, 0) : ℤ × ℤ)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl; exact o.2 h
  · by_contra k
    have n0 : 0 ≤ nsq (circ s β + latPt i j) := by unfold nsq; positivity
    obtain ⟨k, hk⟩ := edg_of_arc h1 hs hs1 hH hl (by nlinarith [not_le.1 k])
    exact hn k hk

/-- the strip through the center -/
def Cen (ε β : ℝ) : Set PQ := {y | comp β y ∈ Set.Icc 0 (0.58 * ε)}
/-- the points that may notice the change of a distance below `ε` in the direction `β` -/
def Bad2 (ε β : ℝ) : Set PQ := {y | y ∈ Hex ∧ 1 ≤ nsq y ∧ ((∃ k, y ∈ Edg ε β k) ∨ y ∈ Cen ε β)}
theorem same2 {ε s s' β : ℝ} (h1 : ε ≤ 1 / 2000) (hs : 0 < s) (hs1 : s ≤ ε) (hs' : 0 < s') (hs1' : s' ≤ ε) {y : PQ} (hH : y ∈ Hex) (hy : 1 ≤ nsq y)
    (hn : y ∉ Bad2 ε β) (i : Fin 2) : fDN i (circ s β) y = fDN i (circ s' β) y := by
  have hn : (∀ k, y ∉ Edg ε β k) ∧ ¬ comp β y ∈ Set.Icc 0 (0.58 * ε) := by
    rw [← not_exists, ← not_or]; exact fun h => hn ⟨hH, hy, h⟩
  have q1 : 1 ≤ √(nsq y) := Real.one_le_sqrt.2 hy
  have q2 : √(nsq y) ≤ 1.16 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [PartA1.nsq_le_of_mem_Hex hH]⟩
  have big : comp β y < 0 ∨ 0.58 * ε < comp β y := by
    by_contra k; exact hn.2 ⟨not_lt.1 fun h => k (Or.inl h), not_lt.1 fun h => k (Or.inr h)⟩
  have c1 : ∀ t, 0 < t → t ≤ ε → ((2 * comp β y < t) ↔ comp β y < 0) ∧ ((2 * comp β y ≤ √(nsq y) * t) ↔ comp β y < 0) := fun t t0 t1 => by
    have a1 : t ≤ √(nsq y) * t := by nlinarith
    have a2 : √(nsq y) * t ≤ 1.16 * ε := by nlinarith
    rcases big with b | b
    · exact ⟨⟨fun _ => b, fun _ => by linarith⟩, ⟨fun _ => b, fun _ => by linarith⟩⟩
    · exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  have eN : fN (circ s β) y = fN (circ s' β) y := by
    unfold fN; simp only [mem_W_iff2 h1 hs hs1 hH hn.1, mem_W_iff2 h1 hs' hs1' hH hn.1, (c1 s hs hs1).1, (c1 s' hs' hs1').1]
  have eM : fM (circ s β) y = fM (circ s' β) y := by
    unfold fM; simp only [mem_WM_iff2 h1 hs hs1 hH hy hn.1, mem_WM_iff2 h1 hs' hs1' hH hy hn.1, (c1 s hs hs1).2, (c1 s' hs' hs1').2]
  unfold fDN; rw [eN, eM]

/-! ### Volumes -/
/-- the numbers `lo ≤ |t| ≤ hi` -/
def Tw (lo hi : ℝ) : Set ℝ := Set.Icc lo hi ∪ Set.Icc (-hi) (-lo)
theorem Tw_meas (lo hi : ℝ) : MeasurableSet (Tw lo hi) := measurableSet_Icc.union measurableSet_Icc
theorem Tw_vol {lo hi : ℝ} (h : lo ≤ hi) : volume (Tw lo hi) ≤ ENNReal.ofReal (2 * (hi - lo)) := by
  refine (measure_union_le _ _).trans ?_
  rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)
theorem Tw_mem {lo hi t : ℝ} (h0 : 0 ≤ lo) (h1 : 0 ≤ hi) (a : lo ^ 2 ≤ t ^ 2) (b : t ^ 2 ≤ hi ^ 2) : t ∈ Tw lo hi := by
  have a := sq_le_sq.1 a
  have b := sq_le_sq.1 b
  rw [abs_of_nonneg h0] at a; rw [abs_of_nonneg h1] at b
  rcases le_total 0 t with k | k
  · rw [abs_of_nonneg k] at a b; exact Or.inl ⟨a, b⟩
  · rw [abs_of_nonpos k] at a b; exact Or.inr ⟨by linarith, by linarith⟩
/-- `e.(y - P)` along the edge, for `y = P / 2 + t` -/
def Aa (β : ℝ) (k : Fin 6) (t : ℝ) : ℝ := (dr k).1 * (-Real.cos β + Real.sin β * t) + (dr k).2 * (-Real.sin β - Real.cos β * t)
/-- **the six positive parts** -/
theorem six_sum {β t g : ℝ} (g0 : 0 ≤ g) (h : 1 + t ^ 2 ≤ g ^ 2) : ∑ k, max (Aa β k t) 0 ≤ 2 * g := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  obtain ⟨a, ha⟩ : ∃ a, a = -Real.cos β + Real.sin β * t := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = -Real.sin β - Real.cos β * t := ⟨_, rfl⟩
  have hab : a ^ 2 + b ^ 2 = 1 + t ^ 2 := by rw [ha, hb]; linear_combination (1 + t ^ 2) * Real.cos_sq_add_sin_sq β
  obtain ⟨d, hd⟩ : ∃ d, d = √3 / 2 * b := ⟨_, rfl⟩
  have hd2 : d ^ 2 = 3 / 4 * b ^ 2 := by rw [hd]; linear_combination b ^ 2 / 4 * h3
  have m : ∀ x : ℝ, max x 0 + max (-x) 0 = |x| := fun x => by rcases le_total 0 x with k | k <;> simp [k, abs_of_nonneg, abs_of_nonpos]
  have e : ∑ k, max (Aa β k t) 0 = |a| + |a / 2 + d| + |-(a / 2) + d| := by
    rw [← m a, ← m (a / 2 + d), ← m (-(a / 2) + d), Fin.sum_univ_six]
    unfold Aa; rw [← ha, ← hb]; simp only [dr, Matrix.cons_val]
    rw [show 1 * a + 0 * b = a by ring, show -1 * a + 0 * b = -a by ring, show 1 / 2 * a + √3 / 2 * b = a / 2 + d by rw [hd]; ring, show -1 / 2 * a + -(√3 / 2) * b = -(a / 2 + d) by rw [hd]; ring,
      show -1 / 2 * a + √3 / 2 * b = -(a / 2) + d by rw [hd]; ring, show 1 / 2 * a + -(√3 / 2) * b = -(-(a / 2) + d) by rw [hd]; ring]
    ring
  have a1 : |a| ≤ g := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b]) g0
  have a2 : |a| + 2 * |d| ≤ 2 * g := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    have s1 := sq_abs a; have s2 := sq_abs d
    nlinarith [sq_nonneg (3 * |a| - 2 * |d|)]
  rw [e]
  rcases abs_cases a with ⟨x, _⟩ | ⟨x, _⟩ <;> rcases abs_cases d with ⟨y, _⟩ | ⟨y, _⟩ <;> rcases abs_cases (a / 2 + d) with ⟨z, _⟩ | ⟨z, _⟩ <;> rcases abs_cases (-(a / 2) + d) with ⟨w, _⟩ | ⟨w, _⟩ <;>
    rw [z, w] <;> rw [x] at a1 a2 ⊢ <;> rw [y] at a2 <;> linarith
/-- one edge in one band -/
theorem edg_sub {ε β : ℝ} (e0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2000) {lo hi b0 b1 : ℝ} (l0 : 0 ≤ lo) (l1 : 0 ≤ hi) (hlo : lo ^ 2 ≤ b0 - 1) (hhi : b1 - 1 + 0.0008 ≤ hi ^ 2) (k : Fin 6) {y : PQ} (hH : y ∈ Hex) (q0 : b0 ≤ nsq y) (q1 : nsq y < b1)
    (h : y ∈ Edg ε β k) : (frm (dr k).1 (dr k).2 y).2 ∈ Tw lo hi ∧ (frm (dr k).1 (dr k).2 y).1 ∈ Set.Icc (1 - 0.5002 * ε * Aa β k (frm (dr k).1 (dr k).2 y).2) 1 := by
  have o := dr_one k
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have q43 := PartA1.nsq_le_of_mem_Hex hH
  have nq := frm_nsq o y
  have u1 : (frm (dr k).1 (dr k).2 y).1 ≤ 1 := by
    have H := hex6 hH
    have h3y : √3 ^ 2 * y.2 = 3 * y.2 := by rw [h3]
    fin_cases k <;> simp only [frm, dr, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  simp only [Edg, Set.mem_ofPred_eq, frm_comp o] at h
  generalize hu : (frm (dr k).1 (dr k).2 y).1 = u at *
  generalize ht : (frm (dr k).1 (dr k).2 y).2 = t at *
  obtain ⟨A, hA⟩ : ∃ A, A = Aa β k t := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cos β * (dr k).1 + Real.sin β * (dr k).2 := ⟨_, rfl⟩
  have cs := Real.cos_sq_add_sin_sq β
  have hA' : A = -C + (Real.sin β * (dr k).1 - Real.cos β * (dr k).2) * t := by rw [hA, hC]; unfold Aa; ring
  have C1 : C ^ 2 ≤ 1 := by
    have : C ^ 2 + (Real.sin β * (dr k).1 - Real.cos β * (dr k).2) ^ 2 = 1 := by rw [hC]; linear_combination ((dr k).1 ^ 2 + (dr k).2 ^ 2) * cs + o
    linarith [sq_nonneg (Real.sin β * (dr k).1 - Real.cos β * (dr k).2)]
  have C2 : -1 ≤ C := (abs_le_of_sq_le_sq' (by linarith) zero_le_one).1
  have t43 : t ^ 2 ≤ 4 / 3 := by linarith [sq_nonneg u]
  have A2 : A ^ 2 ≤ 1 + t ^ 2 := by
    have : A ^ 2 + ((dr k).1 * (-Real.sin β - Real.cos β * t) - (dr k).2 * (-Real.cos β + Real.sin β * t)) ^ 2 = 1 + t ^ 2 := by
      rw [hA]; unfold Aa; linear_combination (1 + t ^ 2) * ((dr k).1 ^ 2 + (dr k).2 ^ 2) * cs + (1 + t ^ 2) * o
    linarith [sq_nonneg ((dr k).1 * (-Real.sin β - Real.cos β * t) - (dr k).2 * (-Real.cos β + Real.sin β * t))]
  have A3 : A ≤ 1.53 := (abs_le_of_sq_le_sq' (by linarith) (by norm_num)).2
  rw [← hC] at h
  have M : (1 - u) * (4 + 2 * ε * C) ≤ 2 * (ε * A) := by rw [hA']; linarith
  have M1 : (1 - u) * (4 - 2 * ε) ≤ 2 * (ε * A) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) M
    linarith [mul_nonneg e0 (by linarith : 0 ≤ C + 1)]
  have M2 : (1 - u) * 3.999 ≤ 2 * (ε * A) := le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) M1
  have eA : 0 ≤ ε * A := by linarith [mul_nonneg (by linarith : 0 ≤ 1 - u) (by norm_num : (0 : ℝ) ≤ 3.999)]
  have D1 : 1 - u ≤ 0.5002 * (ε * A) := by linarith
  have D2 : ε * A ≤ 1 / 2000 * 1.53 := by
    rcases le_total 0 A with k | k
    · exact mul_le_mul h1 A3 k (by norm_num)
    · linarith [mul_nonneg e0 (by linarith : 0 ≤ -A)]
  rw [← hA]
  have u2 : u ^ 2 ≤ 1 := pow_le_one₀ (by linarith) u1
  exact ⟨Tw_mem l0 l1 (by linarith) (by linarith [sq_nonneg (1 - u), show (1 - u) ^ 2 = 1 - 2 * u + u ^ 2 by ring]), by linarith, u1⟩
/-- **all edges in one band** -/
theorem edges_vol {ε β : ℝ} (e0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2000) {lo hi g b0 b1 : ℝ} (l0 : 0 ≤ lo) (l1 : lo ≤ hi) (g0 : 0 ≤ g) (hlo : lo ^ 2 ≤ b0 - 1) (hhi : b1 - 1 + 0.0008 ≤ hi ^ 2) (hg : 1 + hi ^ 2 ≤ g ^ 2) :
    volume {y : PQ | y ∈ Hex ∧ b0 ≤ nsq y ∧ nsq y < b1 ∧ ∃ k, y ∈ Edg ε β k} ≤ ENNReal.ofReal (1.1553 * ε * g * (hi - lo)) := by
  have h30 : (0 : ℝ) < √3 := by positivity
  have mA : ∀ k, Measurable (Aa β k) := fun k => by unfold Aa; fun_prop
  set D := 0.5002 * ε with hD
  have D0 : 0 ≤ D := by positivity
  let S : Fin 6 → Set (ℝ × ℝ) := fun k => {p | p.2 ∈ Tw lo hi ∧ 1 - D * Aa β k p.2 ≤ p.1 ∧ p.1 ≤ 1}
  have mS : ∀ k, MeasurableSet (S k) := fun k => (measurable_snd (Tw_meas lo hi)).inter ((measurableSet_le (measurable_const.sub (measurable_const.mul ((mA k).comp measurable_snd))) measurable_fst).inter (measurableSet_le measurable_fst measurable_const))
  have sub : {y : PQ | y ∈ Hex ∧ b0 ≤ nsq y ∧ nsq y < b1 ∧ ∃ k, y ∈ Edg ε β k} ⊆ ⋃ k, frm (dr k).1 (dr k).2 ⁻¹' S k := by
    rintro y ⟨hH, q0, q1, k, h⟩
    obtain ⟨a, b, c⟩ := edg_sub e0 h1 l0 (l0.trans l1) hlo hhi k hH q0 q1 h
    exact Set.mem_iUnion.2 ⟨k, a, b, c⟩
  have vS : ∀ k, volume (S k) ≤ ∫⁻ t in Tw lo hi, ENNReal.ofReal (D * max (Aa β k t) 0) := fun k => by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm (mS k), ← lintegral_indicator (Tw_meas lo hi)]
    refine lintegral_mono fun t => ?_
    by_cases ht : t ∈ Tw lo hi
    · rw [Set.indicator_of_mem ht]
      refine (measure_mono (t := Set.Icc (1 - D * Aa β k t) 1) fun u hu => hu.2).trans ?_
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (by linarith [mul_le_mul_of_nonneg_left (le_max_left (Aa β k t) 0) D0])
    · rw [Set.indicator_of_notMem ht, show (fun u => (u, t)) ⁻¹' S k = ∅ from Set.eq_empty_iff_forall_notMem.2 fun u hu => ht hu.1, measure_empty]
  have tot : ∑ k, volume (S k) ≤ ENNReal.ofReal (D * (2 * g) * (2 * (hi - lo))) := by
    refine (Finset.sum_le_sum fun k _ => vS k).trans ?_
    rw [← lintegral_finsetSum (f := fun k t => ENNReal.ofReal (D * max (Aa β k t) 0)) _ fun k _ => (measurable_const.mul ((mA k).max measurable_const)).ennreal_ofReal]
    calc _ ≤ ∫⁻ _ in Tw lo hi, ENNReal.ofReal (D * (2 * g)) := by
          refine setLIntegral_mono measurable_const fun t ht => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg D0 (le_max_right _ _), ← Finset.mul_sum]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (six_sum g0 ?_) D0)
          have : t ^ 2 ≤ hi ^ 2 := by rcases ht with h | h <;> nlinarith [h.1, h.2]
          linarith
      _ = ENNReal.ofReal (D * (2 * g)) * volume (Tw lo hi) := by rw [setLIntegral_const]
      _ ≤ _ := by rw [ENNReal.ofReal_mul (p := D * (2 * g)) (by positivity)]; exact mul_le_mul_right (Tw_vol l1) _
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  simp only [frm_vol (dr_one _)]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right tot _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have s3 : (1.732 : ℝ) < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have i3 : (√3)⁻¹ ≤ 0.57737 := by rw [inv_le_comm₀ h30 (by norm_num)]; exact le_trans (by norm_num) s3.le
  have p : 0 ≤ ε * g * (hi - lo) := mul_nonneg (mul_nonneg e0 g0) (by linarith)
  calc (√3)⁻¹ * (D * (2 * g) * (2 * (hi - lo))) = (√3)⁻¹ * (2.0008 * (ε * g * (hi - lo))) := by rw [hD]; ring
    _ ≤ 0.57737 * (2.0008 * (ε * g * (hi - lo))) := mul_le_mul_of_nonneg_right i3 (by positivity)
    _ ≤ _ := by linarith
/-- **the strip through the center in one band** -/
theorem cen_vol {ε β : ℝ} (e0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2000) {lo hi b0 b1 : ℝ} (l0 : 0 ≤ lo) (l1 : lo ≤ hi) (hlo : lo ^ 2 + 0.000001 ≤ b0) (hhi : b1 ≤ hi ^ 2) :
    volume {y : PQ | b0 ≤ nsq y ∧ nsq y < b1 ∧ y ∈ Cen ε β} ≤ ENNReal.ofReal (0.6698 * ε * (hi - lo)) := by
  have h30 : (0 : ℝ) < √3 := by positivity
  have cs := Real.cos_sq_add_sin_sq β
  have sub : {y : PQ | b0 ≤ nsq y ∧ nsq y < b1 ∧ y ∈ Cen ε β} ⊆ frm (Real.cos β) (Real.sin β) ⁻¹' (Set.Icc 0 (0.58 * ε) ×ˢ Tw lo hi) := by
    rintro y ⟨q0, q1, a, b⟩
    have e : (frm (Real.cos β) (Real.sin β) y).1 = comp β y := rfl
    rw [frm_nsq cs, e] at q0 q1
    refine ⟨⟨a, b⟩, Tw_mem l0 (l0.trans l1) ?_ (by nlinarith [sq_nonneg (comp β y)])⟩
    have : comp β y ^ 2 ≤ (0.58 * (1 / 2000)) ^ 2 := pow_le_pow_left₀ a (b.trans (by linarith)) 2
    norm_num at this hlo ⊢; linarith
  refine (measure_mono sub).trans ?_
  rw [frm_vol cs, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
  refine (mul_le_mul_right (mul_le_mul_right (Tw_vol l1) _) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have s3 : (1.732 : ℝ) < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have i3 : (√3)⁻¹ ≤ 0.57737 := by rw [inv_le_comm₀ h30 (by norm_num)]; exact le_trans (by norm_num) s3.le
  have p : 0 ≤ ε * (hi - lo) := mul_nonneg e0 (by linarith)
  calc (√3)⁻¹ * (0.58 * ε * (2 * (hi - lo))) = (√3)⁻¹ * (1.16 * (ε * (hi - lo))) := by ring
    _ ≤ 0.57737 * (1.16 * (ε * (hi - lo))) := mul_le_mul_of_nonneg_right i3 (by positivity)
    _ ≤ _ := by linarith

/-- `w` bounds the area, divided by `ε`, of the bad points of the band `l`: `lo`, `hi` for the edges, `lo'`, `hi'` for the center -/
def Wid (b : ℕ → ℝ) (l : ℕ) (w : ℝ) : Prop := ∃ lo hi lo' hi' : ℝ, 0 ≤ lo ∧ lo ≤ hi ∧ 0 ≤ lo' ∧ lo' ≤ hi' ∧ lo ^ 2 ≤ b l - 1 ∧ b (l + 1) - 1 + 0.0008 ≤ hi ^ 2 ∧ 1 + hi ^ 2 ≤ hi' ^ 2 ∧
  lo' ^ 2 + 0.000001 ≤ b l ∧ 1.1553 * hi' * (hi - lo) + 0.6698 * (hi' - lo') ≤ w
theorem Bad2_meas (ε β : ℝ) : MeasurableSet (Bad2 ε β) := by
  have mE : MeasurableSet {y | ∃ k, y ∈ Edg ε β k} := by
    rw [show {y | ∃ k, y ∈ Edg ε β k} = ⋃ k, Edg ε β k by ext y; simp]
    exact MeasurableSet.iUnion fun k => measurableSet_le (measurable_const.sub (measurable_const.mul (frm_meas _ _).fst)) (measurable_const.mul ((comp_meas β).sub measurable_const))
  exact PartA2.measurableSet_Hex.inter ((measurableSet_le measurable_const PartA2.measurable_nsq).inter (mE.union (comp_meas β measurableSet_Icc)))
/-- **the bad points of one band** -/
theorem Bad2_vol {ε : ℝ} (e0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2000) {b : ℕ → ℝ} {l : ℕ} {w : ℝ} (hw : Wid b l w) (β : ℝ) : volume.real (Band b l ∩ Bad2 ε β) ≤ w * ε := by
  obtain ⟨lo, hi, lo', hi', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hw
  have sub : Band b l ∩ Bad2 ε β ⊆ {y : PQ | y ∈ Hex ∧ b l ≤ nsq y ∧ nsq y < b (l + 1) ∧ ∃ k, y ∈ Edg ε β k} ∪ {y : PQ | b l ≤ nsq y ∧ nsq y < b (l + 1) ∧ y ∈ Cen ε β} := by
    rintro y ⟨⟨h, q0, q1⟩, -, -, k | k⟩
    · exact Or.inl ⟨h, q0, q1, k⟩
    · exact Or.inr ⟨q0, q1, k⟩
  have p1 : 0 ≤ 1.1553 * ε * hi' * (hi - lo) := mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  have p2 : 0 ≤ 0.6698 * ε * (hi' - lo') := mul_nonneg (by positivity) (by linarith)
  have v := (measure_mono sub).trans ((measure_union_le (μ := volume) _ _).trans (add_le_add (edges_vol e0 h1 (β := β) a1 a2 (by linarith) a5 a6 a7) (cen_vol e0 h1 (β := β) a3 a4 a8 (by linarith : b (l + 1) ≤ hi' ^ 2))))
  rw [← ENNReal.ofReal_add p1 p2] at v
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) v).trans ?_
  calc _ = (1.1553 * hi' * (hi - lo) + 0.6698 * (hi' - lo')) * ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right a9 e0

/-! ### The pair term -/
/-- `κ` bounds a change of one partner: the entries of `K` and the differences of neighboring ones -/
def Kb (q : Quad) (κ : ℝ) : Prop := |q.K 0 0| ≤ κ ∧ |q.K 0 1| ≤ κ ∧ |q.K 1 1| ≤ κ ∧ |q.K 0 0 - q.K 0 1| ≤ κ ∧ |q.K 0 1 - q.K 1 1| ≤ κ
theorem Ksymm (q : Quad) : q.K 1 0 = q.K 0 1 := by simp [Quad.K]
theorem st3 {x y : PQ} (hy : 1 ≤ nsq y) : (fDN 0 x y = 0 ∧ fDN 1 x y = 0) ∨ (fDN 0 x y = 1 ∧ fDN 1 x y = 0) ∨ (fDN 0 x y = 0 ∧ fDN 1 x y = 1) := by
  have := (fDN_mem (a := 0) (x := x) hy).1
  revert this
  unfold fDN fM fN
  simp only [if_true, one_ne_zero, if_false]
  split_ifs <;> norm_num
theorem one_change {q : Quad} {κ : ℝ} (h : Kb q κ) {x x' z' y : PQ} (hy : 1 ≤ nsq y) :
    |∑ i, ∑ j, q.K i j * (fDN i x y * fDN j x' y - fDN i x y * fDN j z' y)| ≤ κ ∧ |∑ i, ∑ j, q.K i j * (fDN i x' y * fDN j x y - fDN i z' y * fDN j x y)| ≤ κ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have k0 : 0 ≤ κ := (abs_nonneg _).trans h1
  have h4' := h4; have h5' := h5
  rw [abs_sub_comm] at h4' h5'
  simp only [Fin.sum_univ_two, Ksymm]
  rcases st3 (x := x) hy with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rcases st3 (x := x') hy with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;> rcases st3 (x := z') hy with ⟨e, f⟩ | ⟨e, f⟩ | ⟨e, f⟩ <;>
    rw [a, b, c, d, e, f] <;> constructor <;> simp [k0, h1, h2, h3, ← sub_eq_add_neg, h4, h5, h4', h5', neg_add_eq_sub]
variable {L : ℕ} {b : ℕ → ℝ} {q : ℕ → Quad}
/-- two pairs of positions that agree outside a small set, band by band -/
theorem Vat_near2 (hb : 1 ≤ b 0) (hm : Monotone b) {κ w : ℕ → ℝ} (k0 : ∀ l < L, 0 ≤ κ l) {ε : ℝ} {x x' z z' : PQ} {B : Set PQ} (mB : MeasurableSet B) (hB : B ⊆ Hex) (hw : ∀ l < L, volume.real (Band b l ∩ B) ≤ w l * ε)
    (h1 : ∀ l < L, ∀ y, 1 ≤ nsq y → |∑ i, ∑ j, (q l).K i j * (fDN i x y * fDN j x' y - fDN i z y * fDN j z' y)| ≤ κ l)
    (h : ∀ y ∈ Hex, 1 ≤ nsq y → y ∉ B → ∀ i, fDN i x y = fDN i z y ∧ fDN i x' y = fDN i z' y) : Vat L b q x x' - Vat L b q z z' ≤ (∑ l ∈ range L, κ l * w l) * ε := by
  unfold Vat
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  have hl := Finset.mem_range.1 hl
  have I : ∀ (i j : Fin 2) (x x' : PQ), IntegrableOn (fun y => fDN i x y * fDN j x' y) (Band b l) := fun i j x x' => (good_fDN i).integrableOn_mul (good_fDN j) (Band_subset b l) x x'
  have e : (∑ i, ∑ j, (q l).K i j * Pr (fDN i) (fDN j) (Band b l) x x') - ∑ i, ∑ j, (q l).K i j * Pr (fDN i) (fDN j) (Band b l) z z' =
      ∫ y in Band b l ∩ B, ∑ i, ∑ j, (q l).K i j * (fDN i x y * fDN j x' y - fDN i z y * fDN j z' y) := by
    rw [← setIntegral_indicator mB]
    have : ∫ y in Band b l, B.indicator (fun y => ∑ i, ∑ j, (q l).K i j * (fDN i x y * fDN j x' y - fDN i z y * fDN j z' y)) y = ∫ y in Band b l, ∑ i, ∑ j, (q l).K i j * (fDN i x y * fDN j x' y - fDN i z y * fDN j z' y) := by
      refine setIntegral_congr_fun (measurableSet_Band b l) fun y hy => ?_
      by_cases hyB : y ∈ B
      · rw [Set.indicator_of_mem hyB]
      · have h1 : 1 ≤ nsq y := hb.trans ((hm (Nat.zero_le l)).trans hy.2.1)
        have := h y hy.1 h1 hyB
        rw [Set.indicator_of_notMem hyB]
        simp only [(this _).1, (this _).2, sub_self, mul_zero, Finset.sum_const_zero]
    have J : ∀ i j, Integrable (fun y => (q l).K i j * (fDN i x y * fDN j x' y - fDN i z y * fDN j z' y)) (volume.restrict (Band b l)) := fun i j => ((I i j x x').sub (I i j z z')).const_mul _
    rw [this, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => J i j, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => J i j, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_sub (I i j x x') (I i j z z'), mul_sub]; rfl
  rw [e]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := κ l) (PartA2.ne_top_of_subset (Set.inter_subset_right.trans hB)).lt_top fun y hy => ?_).trans ?_
  · rw [Real.norm_eq_abs]; exact h1 l hl y (hb.trans ((hm (Nat.zero_le l)).trans hy.1.2.1))
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hw l hl) (k0 l hl)

/-- **the second distance may be replaced** -/
theorem V_snd2 (hb : 1 ≤ b 0) (hm : Monotone b) {κ w : ℕ → ℝ} (hκ : ∀ l < L, Kb (q l) (κ l)) (hw : ∀ l < L, Wid b l (w l)) {ε : ℝ} (h1 : ε ≤ 1 / 2000)
    {s s' : ℝ} (hs : 0 < s) (hs1 : s ≤ ε) (hs' : 0 < s') (hs1' : s' ≤ ε) (r θ : ℝ) : Vterm L b q r s' θ - Vterm L b q r s θ ≤ (∑ l ∈ range L, κ l * w l) * ε := by
  have h := (hasAvg_V (L := L) (b := b) (q := q) r s' θ).add ((hasAvg_V (L := L) (b := b) (q := q) r s θ).mul (-1))
  have := h.le (c := (∑ l ∈ range L, κ l * w l) * ε) fun α => by
    have := Vat_near2 (q := q) hb hm (fun l hl => (abs_nonneg _).trans (hκ l hl).1) (x := circ r (α + 0)) (z := circ r (α + 0)) (x' := circ s' (α + θ)) (z' := circ s (α + θ)) (Bad2_meas ε (α + θ)) (fun y h => h.1)
      (fun l hl => Bad2_vol (hs.le.trans hs1) h1 (hw l hl) _) (fun l hl y hy => (one_change (hκ l hl) hy).1) fun y hH hy hn i => ⟨rfl, same2 h1 hs' hs1' hs hs1 hH hy hn i⟩
    linarith
  linarith
/-- **the first distance may be replaced** -/
theorem V_fst2 (hb : 1 ≤ b 0) (hm : Monotone b) {κ w : ℕ → ℝ} (hκ : ∀ l < L, Kb (q l) (κ l)) (hw : ∀ l < L, Wid b l (w l)) {ε : ℝ} (h1 : ε ≤ 1 / 2000)
    {r r' : ℝ} (hr : 0 < r) (hr1 : r ≤ ε) (hr' : 0 < r') (hr1' : r' ≤ ε) (s θ : ℝ) : Vterm L b q r' s θ - Vterm L b q r s θ ≤ (∑ l ∈ range L, κ l * w l) * ε := by
  have h := (hasAvg_V (L := L) (b := b) (q := q) r' s θ).add ((hasAvg_V (L := L) (b := b) (q := q) r s θ).mul (-1))
  have := h.le (c := (∑ l ∈ range L, κ l * w l) * ε) fun α => by
    have := Vat_near2 (q := q) hb hm (fun l hl => (abs_nonneg _).trans (hκ l hl).1) (x := circ r' (α + 0)) (z := circ r (α + 0)) (x' := circ s (α + θ)) (z' := circ s (α + θ)) (Bad2_meas ε (α + 0)) (fun y h => h.1)
      (fun l hl => Bad2_vol (hr.le.trans hr1) h1 (hw l hl) _) (fun l hl y hy => (one_change (hκ l hl) hy).2) fun y hH hy hn i => ⟨same2 h1 hr' hr1' hr hr1 hH hy hn i, rfl⟩
    linarith
  linarith
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.V_snd2
#print axioms SigmaFifteen.Sto.V_fst2
