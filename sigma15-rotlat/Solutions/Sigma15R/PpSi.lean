import Solutions.Sigma15R.PpSh
/-! # Polynomial side: the local polynomial against the trigonometric polynomial, conclusion -/
set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
namespace SigmaFifteen.FarR.Pair.Pp
open Finset SigmaFourteen SigmaFourteen.Rotlat
open SigmaFifteen.Bes (WD)

theorem lsum_eq {α : Type} (f : α → ℕ) (l : List α) : lsum f l = (l.map f).sum := by
  have k : ∀ (l : List α) (s : ℕ), l.foldl (fun s o => s + f o) s = s + (l.map f).sum := fun l => by
    induction l with
    | nil => intro s; simp
    | cons a l ih => intro s; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring
  unfold lsum; rw [k, zero_add]

theorem mapIdx_sum {α β R : Type} [AddCommMonoid R] (f : β → R) (d : α) : ∀ (l : List α) (F : ℕ → α → β), ((l.mapIdx F).map f).sum = ∑ m ∈ range l.length, f (F m (l.getD m d))
  | [], _ => by simp
  | a :: l, F => by rw [List.mapIdx_cons, List.map_cons, List.sum_cons, mapIdx_sum f d l, List.length_cons, sum_range_succ', add_comm]; simp
/-- the wave `m` of a frequency -/
def wd (g : Gr) (m : ℕ) : WD := ⟨g.a, g.b, m, (g.c.getD m (0, 0)).1, (g.c.getD m (0, 0)).2⟩
theorem fl_sum {R : Type} [AddCommMonoid R] (f : WD → R) (hf : ∀ a b m, f ⟨a, b, m, 0, 0⟩ = 0) {g : Gr} (h : g.c.length ≤ 61) : (g.fl.map f).sum = ∑ m ∈ range 61, f (wd g m) := by
  unfold Gr.fl; rw [mapIdx_sum f (0, 0)]
  refine sum_subset (fun x hx => ?_) fun m _ hm => ?_
  · simp only [mem_range] at hx ⊢; omega
  · rw [List.getD_eq_default _ _ (by simpa using hm)]; exact hf _ _ _
theorem group_sum {R : Type} [AddCommMonoid R] (f : WD → R) (hf : ∀ a b m, f ⟨a, b, m, 0, 0⟩ = 0) {gs : List Gr} (h : ∀ g ∈ gs, g.ok = true) {l : List WD} (hl : gs.flatMap Gr.fl = l) :
    (l.map f).sum = (gs.map fun g => ∑ m ∈ range 61, f (wd g m)).sum := by
  rw [← hl]; clear hl
  induction gs with
  | nil => simp
  | cons g gs ih => rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih fun x hx => h x (List.mem_cons_of_mem _ hx), fl_sum f hf (ok_spec (h g List.mem_cons_self)).2.2.2.1]

/-- the value of a wave -/
def wv (x : PQ) (ψ : ℝ) (w : WD) : ℝ := (w.C : ℝ) / 2 ^ 30 * Real.cos (phs w.a w.b w.m x ψ) + (w.D : ℝ) / 2 ^ 30 * Real.sin (phs w.a w.b w.m x ψ)
theorem wv_eq (x : PQ) (ψ : ℝ) (g : Gr) (m : ℕ) : wv x ψ (wd g m) = (gam g m * Complex.exp (((Real.pi * (g.a * x.1 + g.b * x.2) + m * ψ : ℝ) : ℂ) * Complex.I)).re := by
  unfold wv wd gam gm zt; dsimp only
  rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add,
    show (m : ℂ) * (((-(ch g.a g.b + Real.pi / 2) : ℝ) : ℂ) * Complex.I) + ((Real.pi * (g.a * x.1 + g.b * x.2) + m * ψ : ℝ) : ℂ) * Complex.I = ((phs g.a g.b m x ψ : ℝ) : ℂ) * Complex.I by unfold phs; push_cast; ring, expI, Complex.mul_re]
  ring
theorem gam_le (g : Gr) (m : ℕ) : ‖gam g m‖ ≤ (nm (wd g m) : ℝ) / 2 ^ 30 := by
  unfold gam gm; rw [norm_mul, norm_pow, zt_norm, one_pow, mul_one]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  unfold nm wd; dsimp only
  push_cast; rw [abs_div, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30), Nat.cast_natAbs, Nat.cast_natAbs]; push_cast; ring

theorem abs_list_le {α : Type} (l : List α) {f g : α → ℝ} (h : ∀ a ∈ l, |f a| ≤ g a) : |(l.map f).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; exact (abs_add_le _ _).trans (add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx)))
theorem list_sub {α : Type} (l : List α) (f g : α → ℝ) : (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring
theorem T3_re (f : ℕ → ℕ → ℕ → ℂ) : (T3 f).re = T3 fun k j i => (f k j i).re := by unfold T3; simp only [Complex.re_sum]
theorem list_cast {α : Type} (l : List α) (f : α → ℕ) : (((l.map f).sum : ℕ) : ℝ) = (l.map fun a => (f a : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [Nat.cast_add, ih]

theorem w_le {hs : ℕ} (h7 : 7 ≤ hs) (h12 : hs ≤ 12) {g : Gr} (h : g.ok = true) {m : ℕ} (hm : m < 61) {u v w : ℝ} (hu : |u| ≤ 65 / 64) (hv : |v| ≤ 65 / 64) (hw : |w| ≤ 65 / 64) :
    |Real.pi * g.a / 256 * u + Real.pi * g.b / 512 * v + m / 2 ^ hs * w| ≤ (wb hs (wd g m) : ℝ) / 2 ^ 20 ∧ (wb hs (wd g m) : ℝ) / 2 ^ 20 ≤ 8 / 5 := by
  obtain ⟨-, h1, h2, -, -⟩ := ok_spec h
  have p := Real.pi_lt_d6; have p0 := Real.pi_pos
  have e : (2 : ℝ) ^ (20 - hs) = 2 ^ 20 / 2 ^ hs := by rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
  have e' : (2 : ℝ) ^ (14 - hs) = 2 ^ 14 / 2 ^ hs := by rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
  have E : (wb hs (wd g m) : ℝ) / 2 ^ 20 = 13070 / 2 ^ 20 * |(g.a : ℝ)| + 6535 / 2 ^ 20 * |(g.b : ℝ)| + m / 2 ^ hs * (65 / 64) + 1 / 2 ^ 20 := by
    unfold wb wd; push_cast; rw [e, e', Nat.cast_natAbs, Nat.cast_natAbs]; push_cast; field_simp; ring
  have a1 : |(g.a : ℝ)| ≤ 48 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h1
  have a2 : |(g.b : ℝ)| ≤ 83 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h2
  have q := m_hs h7 (show m ≤ 60 by omega)
  have q0 : (0 : ℝ) ≤ m / 2 ^ hs := by positivity
  rw [E]
  constructor
  · refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg q0, abs_div, abs_div, abs_mul, abs_mul, abs_of_pos p0, abs_of_pos (by norm_num : (0 : ℝ) < 256), abs_of_pos (by norm_num : (0 : ℝ) < 512)]
    have b1 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ Real.pi * |(g.a : ℝ)| / 256)
    have b2 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ Real.pi * |(g.b : ℝ)| / 512)
    have b3 := mul_le_mul_of_nonneg_left hw q0
    have b4 := mul_le_mul_of_nonneg_right p.le (abs_nonneg (g.a : ℝ))
    have b5 := mul_le_mul_of_nonneg_right p.le (abs_nonneg (g.b : ℝ))
    norm_num at b4 b5 ⊢
    linarith [abs_nonneg (g.a : ℝ), abs_nonneg (g.b : ℝ)]
  · norm_num; linarith

/-- the same with a factor `σ` -/
theorem w_le' {hs : ℕ} (h7 : 7 ≤ hs) (h12 : hs ≤ 12) {g : Gr} (h : g.ok = true) {m : ℕ} (hm : m < 61) {σ u v w : ℝ} (s1 : 1 ≤ σ) (s2 : σ ≤ 3 / 2) (hu : |u| ≤ 65 / 64 * σ) (hv : |v| ≤ 65 / 64 * σ) (hw : |w| ≤ 65 / 64 * σ) :
    |Real.pi * g.a / 256 * u + Real.pi * g.b / 512 * v + m / 2 ^ hs * w| ≤ (wb hs (wd g m) : ℝ) / 2 ^ 20 * σ ∧ (wb hs (wd g m) : ℝ) / 2 ^ 20 * σ ≤ 5 / 2 := by
  have s0 : 0 < σ := by linarith
  have q : ∀ {x : ℝ}, |x| ≤ 65 / 64 * σ → |x / σ| ≤ 65 / 64 := fun hx => by rw [abs_div, abs_of_pos s0, div_le_iff₀ s0]; exact hx
  obtain ⟨a, b⟩ := w_le h7 h12 h hm (q hu) (q hv) (q hw)
  constructor
  · rw [show Real.pi * g.a / 256 * u + Real.pi * g.b / 512 * v + m / 2 ^ hs * w = (Real.pi * g.a / 256 * (u / σ) + Real.pi * g.b / 512 * (v / σ) + m / 2 ^ hs * (w / σ)) * σ by field_simp, abs_mul, abs_of_pos s0]
    exact mul_le_mul_of_nonneg_right a s0.le
  · exact (mul_le_mul b s2 s0.le (by norm_num)).trans (by norm_num)

theorem lcast (l : List WD) {f : WD → ℕ} : (((lsum f l : ℕ)) : ℝ) = (l.map fun a => (f a : ℝ)).sum := by rw [lsum_eq, list_cast]

/-- the exact polynomial, wave by wave -/
theorem exact_poly {gs : List Gr} (ok : ∀ g ∈ gs, g.ok = true) (hs J : ℕ) (i2 i1 : ℤ) (u v w : ℝ) : T3 (fun k j i => Cf hs J i2 i1 gs k j i * (u ^ i * v ^ j * w ^ k)) = (gs.map fun g => ∑ m ∈ range 61,
      (gam g m * T3 fun k j i => ((u ^ i * v ^ j * w ^ k : ℝ) : ℂ) * (tau (m / 2 ^ hs) (m * (Real.pi * J / 65536)) k * t2 i2 g j * t1 i1 g i)).re).sum := by
  have e : ∀ k j i, Cf hs J i2 i1 gs k j i * (u ^ i * v ^ j * w ^ k) = (gs.map fun g => ∑ m ∈ range 61, (gam g m * (((u ^ i * v ^ j * w ^ k : ℝ) : ℂ) * (tau (m / 2 ^ hs) (m * (Real.pi * J / 65536)) k * t2 i2 g j * t1 i1 g i))).re).sum := by
    intro k j i; rw [Cf_eq ok, ← List.sum_map_mul_right]; refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
    rw [← Complex.re_mul_ofReal, ← Complex.re_sum]; refine congrArg Complex.re ?_; unfold Vg; generalize ((u ^ i * v ^ j * w ^ k : ℝ) : ℂ) = q
    rw [sum_mul, sum_mul, sum_mul]; refine sum_congr rfl fun m _ => ?_; ring
  simp only [e]
  rw [T3_list gs fun g k j i => ∑ m ∈ range 61, (gam g m * (((u ^ i * v ^ j * w ^ k : ℝ) : ℂ) * (tau (m / 2 ^ hs) (m * (Real.pi * J / 65536)) k * t2 i2 g j * t1 i1 g i))).re]
  refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
  rw [T3_sum 61 fun m k j i => (gam g m * (((u ^ i * v ^ j * w ^ k : ℝ) : ℂ) * (tau (m / 2 ^ hs) (m * (Real.pi * J / 65536)) k * t2 i2 g j * t1 i1 g i))).re]
  refine sum_congr rfl fun m _ => ?_
  rw [← T3_mul]; exact (T3_re _).symm

set_option maxHeartbeats 1000000 in
/-- **the local polynomial**; outside of the base cell (`σ > 1`) the error bound grows at most like `σ^8` -/
theorem base_poly {hs J : ℕ} {P0 i2 i1 : ℤ} {l : List WD} {nd : ND} {sl : SL} {rw' : RW} {bp : BP} (H1 : prep hs P0 l = some nd) (H2 : slice nd J = some sl) (H3 : row sl i2 = some rw') (H4 : base rw' i1 = some bp)
    {σ u v w : ℝ} (s1 : 1 ≤ σ) (s2 : σ ≤ 3 / 2) (hu : |u| ≤ 65 / 64 * σ) (hv : |v| ≤ 65 / 64 * σ) (hw : |w| ≤ 65 / 64 * σ) :
    |TP ((P0 : ℝ) / 2 ^ 30) (l.map fun w => ⟨w.a, w.b, w.m, (w.C : ℝ) / 2 ^ 30, (w.D : ℝ) / 2 ^ 30⟩) ((2 * i1 + 1) / 256 + u / 256, (2 * i2 + 1) / 512 + v / 512) (Real.pi * J / 65536 + w / 2 ^ hs)
      - (P0 / 2 ^ 30 + T3 fun k j i => (bp.c[64 * k + 8 * j + i]!.toInt : ℝ) / 2 ^ 28 * (u ^ i * v ^ j * w ^ k))| ≤ (errN hs (group l).length l : ℝ) * σ ^ 8 / 2 ^ 21 := by
  have s0 : 0 < σ := by linarith
  have s8 : 0 ≤ σ ^ 8 := by positivity
  obtain ⟨h7, h12, -, ok, hfl, -⟩ := prep_spec H1
  set gs := group l with hgs
  set x : PQ := ((2 * i1 + 1) / 256 + u / 256, (2 * i2 + 1) / 512 + v / 512) with hx
  set ψ : ℝ := Real.pi * J / 65536 + w / 2 ^ hs with hψ
  -- the waves
  have A1 : TP (P0 / 2 ^ 30) (l.map fun w => ⟨w.a, w.b, w.m, (w.C : ℝ) / 2 ^ 30, (w.D : ℝ) / 2 ^ 30⟩) x ψ = P0 / 2 ^ 30 + (gs.map fun g => ∑ m ∈ range 61, wv x ψ (wd g m)).sum := by
    rw [← group_sum (wv x ψ) (fun a b m => by unfold wv; simp) ok hfl]; unfold TP; rw [List.map_map]; rfl
  have A2 := exact_poly ok hs J i2 i1 u v w
  -- Taylor
  have B : |(gs.map fun g => ∑ m ∈ range 61, wv x ψ (wd g m)).sum - T3 (fun k j i => Cf hs J i2 i1 gs k j i * (u ^ i * v ^ j * w ^ k))| ≤ (lsum (fun w => nm w * wb hs w ^ 8) l : ℕ) * (103 / 4032000) / 2 ^ 190 * σ ^ 8 := by
    rw [A2, list_sub]
    refine (abs_list_le gs (g := fun g => ∑ m ∈ range 61, ((nm (wd g m) * wb hs (wd g m) ^ 8 : ℕ) : ℝ) * (103 / 4032000 / 2 ^ 190 * σ ^ 8)) fun g hg => ?_).trans (le_of_eq ?_)
    · rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
      obtain ⟨w1, w2⟩ := w_le' h7 h12 (ok g hg) (mem_range.1 hm) s1 s2 hu hv hw
      have T := wave_taylor (φ1 := Real.pi * g.a * ((2 * i1 + 1) / 256)) (φ2 := Real.pi * g.b * ((2 * i2 + 1) / 512)) (φ3 := m * (Real.pi * J / 65536)) w1 w2
      have ph : Real.pi * (g.a * x.1 + g.b * x.2) + m * ψ = Real.pi * g.a * ((2 * i1 + 1) / 256) + Real.pi * g.b * ((2 * i2 + 1) / 512) + m * (Real.pi * J / 65536) + (Real.pi * g.a / 256 * u + Real.pi * g.b / 512 * v + m / 2 ^ hs * w) := by
        rw [hx, hψ]; dsimp only; ring
      rw [wv_eq, ph, ← Complex.sub_re, ← mul_sub]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      refine (mul_le_mul (gam_le g m) T (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      push_cast; rw [mul_pow, div_pow]; ring
    · rw [lcast, group_sum (fun w => ((nm w * wb hs w ^ 8 : ℕ) : ℝ)) (fun a b m => by unfold nm; simp) ok hfl, mul_div_assoc, mul_assoc, ← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
      rw [sum_mul]
  -- rounding
  have C : |T3 (fun k j i => (bp.c[64 * k + 8 * j + i]!.toInt : ℝ) / 2 ^ 28 * (u ^ i * v ^ j * w ^ k)) - T3 (fun k j i => Cf hs J i2 i1 gs k j i * (u ^ i * v ^ j * w ^ k))| ≤ T3 (E3 gs) * (1115 / 1000 * σ ^ 8) := by
    have e : T3 (fun k j i => (bp.c[64 * k + 8 * j + i]!.toInt : ℝ) / 2 ^ 28 * (u ^ i * v ^ j * w ^ k)) - T3 (fun k j i => Cf hs J i2 i1 gs k j i * (u ^ i * v ^ j * w ^ k)) =
        T3 fun k j i => ((bp.c[64 * k + 8 * j + i]!.toInt : ℝ) / 2 ^ 28 - Cf hs J i2 i1 gs k j i) * (u ^ i * v ^ j * w ^ k) := by
      unfold T3; simp only [sub_mul, sum_sub_distrib]
    rw [e, mul_comm (T3 (E3 gs)), ← T3_mul]
    refine T3_le fun k j i hd => ?_
    have q : |u ^ i * v ^ j * w ^ k| ≤ 1115 / 1000 * σ ^ 8 := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
      refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu i) (pow_le_pow_left₀ (abs_nonneg _) hv j) (by positivity) (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) hw k) (by positivity) (by positivity)).trans ?_
      rw [← pow_add, ← pow_add]
      rw [mul_pow]
      exact mul_le_mul ((pow_le_pow_right₀ (by norm_num) hd).trans (by norm_num)) (pow_le_pow_right₀ s1 (hd.trans (by norm_num))) (by positivity) (by norm_num)
    rw [abs_mul]
    have b := base_near H1 H2 H3 H4 hd
    exact (mul_le_mul b q (abs_nonneg _) ((abs_nonneg _).trans b)).trans (le_of_eq (mul_comm _ _))
  have D : T3 (E3 gs) * (1115 / 1000) ≤ ((gs.map Ag).sum * (1677 / 1000) + gs.length * (166 / 1000) + 75) / 2 ^ 21 := by
    have h1 := mul_le_mul_of_nonneg_right (E3_sum ok) (by norm_num : (0 : ℝ) ≤ 1115 / 1000)
    refine h1.trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have g0 : (0 : ℝ) ≤ gs.length := by positivity
    linarith [Ag_nn' gs]
  have S : (gs.map Ag).sum ≤ (lsum nm l : ℕ) / 2 ^ 30 := by
    rw [lcast, group_sum (fun w => (nm w : ℝ)) (fun a b m => by unfold nm; simp) ok hfl, div_eq_mul_inv, ← List.sum_map_mul_right]
    refine List.sum_le_sum fun g _ => ?_
    unfold Ag; rw [sum_mul]; exact sum_le_sum fun m _ => by rw [← div_eq_mul_inv]; exact gam_le g m
  -- the number of the program
  have N : ((lsum (fun w => nm w * wb hs w ^ 8) l : ℕ) : ℝ) * (103 / 4032000) / 2 ^ 169 + (lsum nm l : ℕ) / 2 ^ 30 * (1677 / 1000) + gs.length * (166 / 1000) + 75 ≤ errN hs gs.length l := by
    unfold errN
    have n1 := (fdiv (lsum (fun w => nm w * wb hs w ^ 8) l * 103) (4032000 * 748288838313422294120286634350736906063837462003712) (by norm_num)).2
    have n2 := (fdiv (lsum nm l * 1677) 1073741824000 (by norm_num)).2
    have n3 := (fdiv (gs.length * 166) 1000 (by norm_num)).2
    push_cast at n1 n2 n3 ⊢
    norm_num at n1 n2 n3 ⊢
    linarith
  rw [A1]
  have F : ∀ {a b c : ℝ} {p q r : ℝ}, |a - b| ≤ p → |c - b| ≤ q → p + q ≤ r → |P0 / 2 ^ 30 + a - (P0 / 2 ^ 30 + c)| ≤ r := fun {a b c p q r} h1 h2 h3 => by
    rw [show (P0 : ℝ) / 2 ^ 30 + a - (P0 / 2 ^ 30 + c) = (a - b) - (c - b) by ring]
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans h3)
  have D' : T3 (E3 gs) * (1115 / 1000 * σ ^ 8) ≤ ((gs.map Ag).sum * (1677 / 1000) + gs.length * (166 / 1000) + 75) / 2 ^ 21 * σ ^ 8 := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right D s8
  refine F B (C.trans D') ?_
  rw [← add_mul, mul_div_right_comm (errN hs gs.length l : ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ s8
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ N
  have S' := mul_le_mul_of_nonneg_right S (by norm_num : (0 : ℝ) ≤ 1677 / 1000)
  rw [add_mul, div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ 21 ≠ 0), show ((lsum (fun w => nm w * wb hs w ^ 8) l : ℕ) : ℝ) * (103 / 4032000) / 2 ^ 190 * 2 ^ 21 = (lsum (fun w => nm w * wb hs w ^ 8) l : ℕ) * (103 / 4032000) / 2 ^ 169 by ring]
  linarith
end SigmaFifteen.FarR.Pair.Pp
