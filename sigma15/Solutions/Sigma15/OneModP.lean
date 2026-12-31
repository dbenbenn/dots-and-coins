import Solutions.Sigma15.OneModB
/-!
# Part B: the program's affine models are right (`model_ok`, `modelM_ok`), tests for no arc
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace SigmaFifteen.One
open SigmaFourteen OneArc
noncomputable section
attribute [local irreducible] p50 c256 c512

theorem nsqL_cast (L1 L2 : ℕ) : (nsqL L1 L2 : ℝ) = nsq (lOf L1 L2) := by
  unfold nsqL lOf nsq; push_cast [dist_cast]; rw [abs_mul_abs_self, abs_mul_abs_self]; ring

/-- the sector is part of the hexagon -/
theorem hex_of {lam w : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (h2 : 0 ≤ w) (h3 : 3 * w ≤ 1) : ((lam, lam * w) : PQ) ∈ Hex := by
  intro i j
  simp only [ip, nsq, latPt]
  have k (t : ℤ) : (0 : ℝ) ≤ (t : ℝ) * t - t := by
    have : 0 ≤ t * t - t := by
      rcases le_or_gt t 0 with h | h <;> nlinarith
    exact_mod_cast this
  have a := k i; have b := k j; have c := k (i + j)
  push_cast at c
  have e0 : 2 * (2 * (i : ℝ) + j) ≤ (2 * i + j) ^ 2 + 3 * (j : ℝ) ^ 2 := by nlinarith [sq_nonneg (j : ℝ)]
  have e1 : 2 * (2 * (i : ℝ) + j + j) ≤ (2 * i + j) ^ 2 + 3 * (j : ℝ) ^ 2 := by nlinarith
  have e2 : 2 * (2 * (i : ℝ) + j + 3 * w * j) ≤ (2 * i + j) ^ 2 + 3 * (j : ℝ) ^ 2 := by
    have := add_le_add (mul_le_mul_of_nonneg_left e0 (by linarith : 0 ≤ 1 - 3 * w)) (mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ 3 * w))
    nlinarith
  have e3 : 0 ≤ (2 * (i : ℝ) + j) ^ 2 + 3 * (j : ℝ) ^ 2 := by positivity
  have := add_le_add (mul_le_mul_of_nonneg_left e2 h0) (mul_nonneg (by linarith : 0 ≤ 1 - lam) e3)
  nlinarith

theorem sub_aux {a m b c d : ℕ} (h : d ≤ a + b + c) : a + m + b + c - d = a + b + c - d + m := by omega
theorem near_aux {rc a k M : ℕ} {t : ℝ} (t0 : 0 ≤ t) (t2 : t ^ 2 = M) (f1 : M < (rc + a + k) * (rc + a + k))
    (f2 : rc < k + a ∨ (rc - a - k) * (rc - a - k) < M) : |t - rc| ≤ (a : ℝ) + k := by
  have f1' : (M : ℝ) < (rc + a + k) * (rc + a + k) := by exact_mod_cast f1
  rw [← t2] at f1'
  rw [abs_le]
  constructor
  · by_cases h : a + k ≤ rc
    · have f3 : (rc - a - k) * (rc - a - k) < M := f2.resolve_left (by omega)
      rw [Nat.sub_sub] at f3
      have f4 : (((rc - (a + k) : ℕ) : ℝ)) * ((rc - (a + k) : ℕ) : ℝ) < M := by exact_mod_cast f3
      rw [Nat.cast_sub h, ← t2] at f4
      push_cast at f4
      by_contra hh
      push Not at hh
      nlinarith
    · have : (rc : ℝ) < a + k := by exact_mod_cast (not_le.1 h)
      linarith
  · by_contra hh
    push Not at hh
    have : (0 : ℝ) ≤ rc + a + k := by positivity
    nlinarith

/-- a lattice point that is not far, against the radius -/
theorem near {rc a L1 L2 : ℕ} (hf : far (mkCel rc a) (nsqL L1 L2) = false) :
    |2 ^ 25 * √(nsq (lOf L1 L2)) - rc| ≤ (a : ℝ) + 77500000 := by
  unfold far mkCel at hf
  dsimp only at hf
  rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not, decide_eq_false_iff_not, not_le, not_le, not_le] at hf
  have := near_aux (t := 2 ^ 25 * √(nsq (lOf L1 L2))) (by positivity) (by
    rw [mul_pow, Real.sq_sqrt (PartA1.nsq_nonneg _), Nat.cast_mul, nsqL_cast, show ((p50 : ℕ) : ℝ) = 2 ^ 50 by norm_num [p50_eq]]; ring) hf.1 hf.2
  exact this.trans (by push_cast; exact le_rfl)

set_option maxHeartbeats 1000000 in
/-- the parts are right for a center `c` that is not too near to `l` -/
theorem parts_of {rc a L1 L2 P N R eX : ℕ} {c : PQ} (hc : CellOK rc a) (hf : far (mkCel rc a) (nsqL L1 L2) = false)
    (hc2 : nsq c ≤ 1.3334) (hD : 28800000 ≤ 2 ^ 25 * √(nsq (lOf L1 L2 - c))) (hP : (P : ℝ) = rc ^ 2 + 2 ^ 50 * (nsq (lOf L1 L2) - 2 * ip c (lOf L1 L2)))
    (hN : |(N : ℝ) - 2 ^ 50 * nsq (lOf L1 L2 - c)| ≤ 16) (hR : R = Nat.sqrt N) (he : 3 + 2 * (P * 1073741824 / (2 * rc * R)) / R ≤ eX) :
    Parts rc R (P * 1073741824 / (2 * rc * R)) eX (p50 / R) (p50 / rc) (2 ^ 25 * √(nsq (lOf L1 L2 - c))) (xf (rc / 2 ^ 25) (lOf L1 L2) c) ∧
    xf (rc / 2 ^ 25) (lOf L1 L2) c ≤ 1 + 2 ^ 53 / (rc * (2 ^ 25 * √(nsq (lOf L1 L2 - c)))) ∧
    2 ^ 25 * √(nsq (lOf L1 L2 - c)) ≤ rc + 2 ^ 27 ∧ 2 ^ 25 * √(nsq (lOf L1 L2)) ≤ 2 ^ 25 * √(nsq (lOf L1 L2 - c)) + 38750000 := by
  set l := lOf L1 L2 with hl
  set D := √(nsq (l - c)) with hDd
  have D2 : D ^ 2 = nsq (l - c) := Real.sq_sqrt (PartA1.nsq_nonneg _)
  have D0 : 0 < D := by linarith
  have rcp : (8 : ℝ) ≤ rc := by exact_mod_cast hc.rc0
  have cn : 2 ^ 25 * √(nsq c) ≤ 38750000 := by
    have : √(nsq c) ≤ 1.15473 := Real.sqrt_le_iff.2 ⟨by norm_num, hc2.trans (by norm_num)⟩
    linarith
  have t1 := sqrt_nsq_add_le (l - c) c
  have t2 := sqrt_nsq_add_le l (-c)
  rw [sub_add_cancel] at t1
  rw [← sub_eq_add_neg, show nsq (-c) = nsq c by simp [nsq]] at t2
  have nr := abs_le.1 (near hf)
  rw [← hl] at nr
  have a1 : (a : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hc.a1
  have k1 : 2 ^ 25 * D ≤ rc + 2 ^ 27 := by linarith
  have k2 : rc - 2 ^ 27 ≤ 2 ^ 25 * D := by linarith
  have hx : xf (rc / 2 ^ 25) l c = P / (2 * rc * (2 ^ 25 * D)) := by
    rw [xf, hP, ← hDd]; field_simp; ring
  have b1 : (R : ℝ) * R ≤ N := by rw [hR]; exact_mod_cast Nat.sqrt_le N
  have b2 : (N : ℝ) < (R + 1) * (R + 1) := by rw [hR]; exact_mod_cast Nat.sqrt_lt_self' N
  have hN' := abs_le.1 hN
  rw [← D2] at hN'
  have R0 : (0 : ℝ) ≤ R := by positivity
  have r1 : (R : ℝ) ≤ 2 ^ 25 * D + 1 / 4 := by by_contra hh; push Not at hh; nlinarith
  have r2 : 2 ^ 25 * D ≤ R + 5 / 4 := by by_contra hh; push Not at hh; nlinarith
  refine ⟨parts hx r1 r2 hD hc.rc0 hc.rc1 he, ?_, k1, by linarith⟩
  have cn0 := PartA1.nsq_nonneg c
  have hP' : (P : ℝ) = rc ^ 2 + (2 ^ 25 * D) ^ 2 - 2 ^ 50 * nsq c := by
    rw [hP, mul_pow, D2, nsq_sub', show ip l c = ip c l by simp only [ip]; ring]; ring
  clear_value D
  generalize 2 ^ 25 * D = u at *
  have u0 : 0 < u := by linarith
  have q := sq_le_sq' (by linarith : -(2 : ℝ) ^ 27 ≤ u - rc) (by linarith)
  have hq : (P : ℝ) ≤ 2 * rc * u + 2 ^ 54 := by
    rw [hP']; linarith [sub_sq u (rc : ℝ)]
  rw [hx, div_le_iff₀ (by positivity)]
  refine hq.trans (le_of_eq ?_)
  field_simp
where
  Nat.sqrt_lt_self' (n : ℕ) : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n

/-- first order sum over the parallelogram -/
theorem VG_ok {rc R X eX iR ir S : ℕ} {Rh x₀ : ℝ} (h : Parts rc R X eX iR ir Rh x₀) : (S : ℝ) * 2 ^ 5 / Rh ≤ (((S / 32768 + 1) * (iR + 5) / 1073741824 + 1 : ℕ) : ℝ) := by
  have f1 := fl_ge S 32768 (by norm_num)
  have f2 := fl_ge ((S / 32768 + 1) * (iR + 5)) 1073741824 (by norm_num)
  have hi := abs_le.1 h.hiR
  have hRh := h.Rh0
  push_cast at f1 f2 ⊢
  refine le_trans ?_ f2
  rw [le_div_iff₀ (by norm_num)]
  calc _ = (S : ℝ) / 32768 * (2 ^ 50 / Rh) := by field_simp; ring
    _ ≤ _ := mul_le_mul f1 (by linarith) (by positivity) (by positivity)

/-- gradient in one direction `e` -/
theorem g_ok {rc a R X eX iR J : ℕ} {l c e : PQ} {x₀ Rh dI : ℝ} (h : Parts rc R X eX iR (p50 / rc) Rh x₀) (hRh : Rh = 2 ^ 25 * √(nsq (l - c)))
    (hb : x₀ ≤ 1 + 2 ^ 53 / (rc * Rh)) (hR : Rh ≤ rc + 2 ^ 27) (hl : 2 ^ 25 * √(nsq l) ≤ Rh + 38750000) (he : nsq e ≤ 1.3334)
    (h3 : |dI - 2 ^ 25 * ip (l - c) e| ≤ 4)
    (hJ : (J : ℝ) = |((X * iR / 1073741824 : ℕ) : ℝ) * dI - (p50 / rc : ℕ) * (2 ^ 25 * ip l e)|) :
    |gvec l c (rc / 2 ^ 25) x₀ e| * Rh ≤ ((J / 33554432 + (1024 + eX * (p50 / rc + iR) / 4194304) : ℕ) : ℝ) := by
  have hRh0 := h.Rh0
  have Rp : 0 < Rh := by linarith
  have rcp : (8 : ℝ) ≤ rc := by exact_mod_cast h.rc0
  set D := √(nsq (l - c)) with hD
  have D0 : 0 < D := by linarith
  have en : √(nsq e) ≤ 1.1548 := Real.sqrt_le_iff.2 ⟨by norm_num, he.trans (by norm_num)⟩
  have en0 := Real.sqrt_nonneg (nsq e)
  have b1 : |2 ^ 25 * ip (l - c) e| ≤ 1.16 * Rh := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 25), hRh]
    have := ip_abs_le (l - c) e
    have : D * √(nsq e) ≤ D * 1.1548 := mul_le_mul_of_nonneg_left en D0.le
    linarith
  have b2 : |2 ^ 25 * ip l e| ≤ 1.16 * Rh + 1.35 * 2 ^ 25 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 25)]
    have := ip_abs_le l e
    have : √(nsq l) * √(nsq e) ≤ √(nsq l) * 1.1548 := mul_le_mul_of_nonneg_left en (Real.sqrt_nonneg _)
    linarith
  have G := h.grad hb hR b1 b2 h3
  have f := fl_ge J 33554432 (by norm_num)
  push_cast at f
  have e1 : gvec l c (rc / 2 ^ 25) x₀ e * Rh = (2 ^ 50 * x₀ / Rh * (2 ^ 25 * ip (l - c) e) - 2 ^ 50 / rc * (2 ^ 25 * ip l e)) / 2 ^ 25 := by
    rw [gvec, ← hD, hRh]; field_simp
  rw [show |gvec l c (rc / 2 ^ 25) x₀ e| * Rh = |gvec l c (rc / 2 ^ 25) x₀ e * Rh| by rw [abs_mul, abs_of_pos Rp], e1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 25), div_le_iff₀ (by norm_num)]
  set T := 2 ^ 50 * x₀ / Rh * (2 ^ 25 * ip (l - c) e) - 2 ^ 50 / rc * (2 ^ 25 * ip l e) with hT
  set Tc := ((X * iR / 1073741824 : ℕ) : ℝ) * dI - (p50 / rc : ℕ) * (2 ^ 25 * ip l e) with hTc
  have := abs_sub_abs_le_abs_sub T Tc
  rw [abs_sub_comm T Tc, ← hJ] at this
  rw [Nat.cast_add]
  push_cast at G this ⊢
  linarith

theorem gvec_add (l c : PQ) (rc x₀ : ℝ) (u v : PQ) (s t : ℝ) : gvec l c rc x₀ (s • u + t • v) = s * gvec l c rc x₀ u + t * gvec l c rc x₀ v := by
  simp only [gvec, ip, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem mdl_empty (M : Mdl) {S : Set PQ} (hS : S = ∅) (c : PQ) (x : ℝ → PQ → ℝ) : MdlOK M S c x :=
  ⟨-sgn M.neg M.sl, 0, 0, by simp, by simp; positivity, by simp [hS]⟩

theorem dist2_eq {n : Node} {L1 L2 nl : ℕ} (h : 2 * L1 * (n.lam * 33554432) + 6 * L2 * (n.lam * n.wv) ≤ nl * p50 + 512 * (n.lam * 33554432) + 1536 * (n.lam * n.wv)) :
    dist2 n L1 L2 nl = nl * p50 + 512 * (n.lam * 33554432) + 1536 * (n.lam * n.wv) - (2 * L1 * (n.lam * 33554432) + 6 * L2 * (n.lam * n.wv)) + n.m2 := by
  unfold dist2
  generalize nl * p50 = u at *
  generalize 512 * (n.lam * 33554432) = v at *
  generalize 1536 * (n.lam * n.wv) = w at *
  generalize 2 * L1 * (n.lam * 33554432) + 6 * L2 * (n.lam * n.wv) = x at *
  exact sub_aux h

set_option maxHeartbeats 2000000 in
/-- **the model of `N` on a box** -/
theorem model_ok {n : Node} {rc a L1 L2 : ℕ} {b : ℤ × ℤ} (hn : NodeOK n) (hc : CellOK rc a) (h1 : L1 ≤ 512) (h2 : L2 ≤ 512) (hl : lOf L1 L2 = lp b)
    (hf : far (mkCel rc a) (nsqL L1 L2) = false) :
    MdlOK (model (mkCel rc a) n L1 L2 (dist2 n L1 L2 (nsqL L1 L2)) (Nat.sqrt (dist2 n L1 L2 (nsqL L1 L2)))) n.box n.cen
      (fun ε y => xf (rOf rc a ε) (lOf L1 L2) y) := by
  have p : ((p50 : ℕ) : ℝ) = 2 ^ 50 := by norm_num [p50_eq]
  have lam1 : (n.lam : ℝ) ≤ 2 ^ 25 := by exact_mod_cast hn.lam_le
  have lam0 : (55 * 2 ^ 19 : ℝ) ≤ n.lam := by exact_mod_cast hn.lam_ge
  have wv1 : 3 * (n.wv : ℝ) ≤ 2 ^ 25 := by exact_mod_cast hn.wv_le
  have wv0 : (0 : ℝ) ≤ n.wv := by positivity
  set l := lOf L1 L2 with hld
  set c := n.cen with hcd
  have c1 : c.1 = n.lam / 2 ^ 25 := rfl
  have c2 : c.2 = n.lam * n.wv / 2 ^ 50 := rfl
  have hH : c ∈ Hex := by
    have := hex_of (lam := n.lam / 2 ^ 25) (w := n.wv / 2 ^ 25) (by positivity) (by rw [div_le_one (by norm_num)]; exact lam1) (by positivity) (by linarith)
    convert this using 1
    ext
    · rfl
    · rw [c2]; ring
  have w1 : (n.wv : ℝ) / 2 ^ 25 ≤ 1 / 3 := by linarith
  have w0 : 0 ≤ (n.wv : ℝ) / 2 ^ 25 := by positivity
  have hc2 : nsq c ≤ 1.3334 := by
    have q1 : c.1 ≤ 1 := by rw [c1, div_le_one (by norm_num)]; exact lam1
    have q0 : 0 ≤ c.1 := by rw [c1]; positivity
    have q2 : c.2 = c.1 * (n.wv / 2 ^ 25) := by rw [c1, c2]; ring
    have q3 : c.2 ≤ 1 / 3 := by rw [q2]; nlinarith
    have q4 : 0 ≤ c.2 := by rw [c2]; positivity
    unfold nsq; nlinarith
  have hcf : nsq c ≤ nsq (l - c) := by rw [nsq_sub_comm, hl]; exact Disks.center_far hH b
  have hD : 28800000 ≤ 2 ^ 25 * √(nsq (l - c)) := by
    have : c.1 ≤ √(nsq (l - c)) := by
      apply Real.le_sqrt_of_sq_le
      refine le_trans ?_ hcf
      unfold nsq; nlinarith [sq_nonneg c.2]
    rw [c1] at this; linarith
  have hHb : 0 ≤ nsq l - 2 * ip c l := by have := hH b.1 b.2; rw [hl]; linarith
  -- the integers
  have m2a := hn.m2_le
  have m2b := hn.m2_ge
  rw [← hcd] at m2a m2b
  have e0 : 2 ^ 50 * (nsq l - 2 * ip c l) = (nsqL L1 L2 : ℝ) * 2 ^ 50 + 512 * (n.lam * 33554432) + 1536 * (n.lam * n.wv) - (2 * L1 * (n.lam * 33554432) + 6 * L2 * (n.lam * n.wv)) := by
    rw [nsqL_cast, ← hld]
    simp only [ip, c1, c2, show l.1 = (L1 : ℝ) - 256 from rfl, show l.2 = (L2 : ℝ) - 256 from rfl]; ring
  have e1 : 2 * L1 * (n.lam * 33554432) + 6 * L2 * (n.lam * n.wv) ≤ nsqL L1 L2 * p50 + 512 * (n.lam * 33554432) + 1536 * (n.lam * n.wv) := by
    have : (0 : ℝ) ≤ 2 ^ 50 * (nsq l - 2 * ip c l) := mul_nonneg (by norm_num) hHb
    rw [e0, ← p] at this
    have : ((2 * L1 * (n.lam * 33554432) + 6 * L2 * (n.lam * n.wv) : ℕ) : ℝ) ≤ ((nsqL L1 L2 * p50 + 512 * (n.lam * 33554432) + 1536 * (n.lam * n.wv) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  set N := dist2 n L1 L2 (nsqL L1 L2) with hN
  have hN' : N = nsqL L1 L2 * p50 + 512 * (n.lam * 33554432) + 1536 * (n.lam * n.wv) - (2 * L1 * (n.lam * 33554432) + 6 * L2 * (n.lam * n.wv)) + n.m2 := by
    rw [hN]; exact dist2_eq e1
  have hNr : (N : ℝ) = 2 ^ 50 * (nsq l - 2 * ip c l) + n.m2 := by
    rw [hN', Nat.cast_add, Nat.cast_sub e1, e0]; push_cast [p]; ring
  have hPr : ((rc * rc + (N - n.m2) : ℕ) : ℝ) = rc ^ 2 + 2 ^ 50 * (nsq l - 2 * ip c l) := by
    rw [Nat.cast_add, Nat.cast_sub (by rw [hN']; omega), hNr]; push_cast; ring
  have hNd : |(N : ℝ) - 2 ^ 50 * nsq (l - c)| ≤ 16 := by
    rw [hNr, nsq_sub', show ip l c = ip c l by simp only [ip]; ring, abs_le]
    constructor <;> linarith
  set R := Nat.sqrt N with hR
  set X := (rc * rc + (N - n.m2)) * 1073741824 / (2 * rc * R) with hX
  set eX := 3 + 2 * X / R with heX
  obtain ⟨P, hb, hRr, hlR⟩ := parts_of (eX := eX) hc hf hc2 hD hPr hNd hR le_rfl
  rw [← hld, ← hX] at P
  rw [← hld] at hb hRr hlR
  set x₀ := xf (rc / 2 ^ 25) l c with hx0
  set Rh := 2 ^ 25 * √(nsq (l - c)) with hRh
  have Rp : 0 < Rh := by linarith
  set iR := p50 / R with hiR
  set ir := p50 / rc with hir
  set A := X * iR / 1073741824 with hA
  set t2 := X * ir / 1073741824 with ht2
  set exr := 8 + 3 * (eX * ir / 1073741824 + 1) with hexr
  set O := c256 + 768 * n.wv with hO
  set cc := L1 * 33554432 + 3 * L2 * n.wv with hcc
  set eg := 1024 + (eX * (ir + iR) / 4194304) with heg
  set J1 := dist (A * cc + ir * (2 * O - cc)) (A * (n.mu + O) + ir * O) with hJ1
  set y2 := n.lam * n.wv / 33554432 with hy2
  set J2 := dist (A * (L2 * 33554432) + ir * (c512 - L2 * 33554432)) (A * (y2 + c256) + ir * c256) with hJ2
  set g1 := J1 / 33554432 + eg with hg1
  set g2 := J2 / 33554432 + eg with hg2
  have c256r : ((c256 : ℕ) : ℝ) = 256 * 2 ^ 25 := by rw [c256_eq]; norm_num
  have c512r : ((c512 : ℕ) : ℝ) = 512 * 2 ^ 25 := by rw [c512_eq]; norm_num
  have ccO : cc ≤ 2 * O := by
    rw [hcc, hO, c256_eq]
    have : 3 * L2 * n.wv ≤ 3 * 512 * n.wv := by gcongr
    have : L1 * 33554432 ≤ 512 * 33554432 := Nat.mul_le_mul_right _ h1
    linarith
  have L2O : L2 * 33554432 ≤ c512 := by rw [c512_eq]; exact Nat.mul_le_mul_right _ h2
  -- directions
  set e₁ : PQ := (1, (n.wv : ℝ) / 2 ^ 25) with he1
  set e₂ : PQ := (0, 1 / 3) with he2
  have G1 : |gvec l c (rc / 2 ^ 25) x₀ e₁| * Rh ≤ (g1 : ℝ) := by
    refine g_ok (a := a) (dI := (cc : ℝ) - O - n.mu) P hRh hb hRr hlR ?_ ?_ ?_
    · simp only [nsq, he1]; nlinarith
    · have q1 := hn.mu_le
      have q2 := hn.mu_ge
      rw [← hcd] at q1 q2
      have : 2 ^ 25 * ip (l - c) e₁ = (cc : ℝ) - O - 2 ^ 25 * (c.1 * (1 + 3 * (n.wv / 2 ^ 25) ^ 2)) := by
        rw [hcc, hO]; push_cast [c256r]
        simp only [ip, he1, Prod.fst_sub, Prod.snd_sub, c1, c2, show l.1 = (L1 : ℝ) - 256 from rfl, show l.2 = (L2 : ℝ) - 256 from rfl]; ring
      rw [this, abs_le]; constructor <;> linarith
    · rw [hJ1, dist_cast]
      push_cast [Nat.cast_sub ccO]
      congr 1
      rw [hcc, hO]; push_cast [c256r]
      simp only [ip, he1, show l.1 = (L1 : ℝ) - 256 from rfl, show l.2 = (L2 : ℝ) - 256 from rfl]; ring
  have G2 : |gvec l c (rc / 2 ^ 25) x₀ e₂| * Rh ≤ (g2 : ℝ) := by
    refine g_ok (a := a) (dI := (L2 : ℝ) * 2 ^ 25 - (y2 + 256 * 2 ^ 25)) P hRh hb hRr hlR ?_ ?_ ?_
    · simp only [nsq, he2]; norm_num
    · have q1 := fl_le (n.lam * n.wv) 33554432
      have q2 := fl_ge (n.lam * n.wv) 33554432 (by norm_num)
      rw [← hy2] at q1 q2
      push_cast at q1 q2
      have : 2 ^ 25 * ip (l - c) e₂ = (L2 : ℝ) * 2 ^ 25 - ((n.lam * n.wv : ℝ) / 33554432 + 256 * 2 ^ 25) := by
        simp only [ip, he2, Prod.fst_sub, Prod.snd_sub, c1, c2, show l.1 = (L1 : ℝ) - 256 from rfl, show l.2 = (L2 : ℝ) - 256 from rfl]; ring
      rw [this, abs_le]; constructor <;> linarith
    · rw [hJ2, dist_cast]
      push_cast [Nat.cast_sub L2O, c256r, c512r]
      congr 1
      simp only [ip, he2, show l.1 = (L1 : ℝ) - 256 from rfl, show l.2 = (L2 : ℝ) - 256 from rfl]; ring
  set VG := ((n.el * g1 + 3 * (n.f * g2)) / 32768 + 1) * (iR + 5) / 1073741824 + 1 with hVG
  set V := dist iR t2 * a / 1048576 + 1 + (exr * a / 1048576 + 1) + VG with hV
  set gb := ((X + eX) / 32 + 1 + (R + 40000000) * (ir + 1) / 33554432 + 1) * (iR + 5) / 33554432 + 1 with hgb
  refine ⟨((iR : ℝ) - t2) * a / 1048576, gvec l c (rc / 2 ^ 25) x₀ (1, 0), gvec l c (rc / 2 ^ 25) x₀ (0, 1), slope_sign iR t2 a, ?_, ?_⟩
  · -- gradient
    have rcp : (8 : ℝ) ≤ rc := by exact_mod_cast hc.rc0
    have x0p := P.x0
    have D0 : 0 < √(nsq (l - c)) := by linarith
    have B (η : PQ) : 2 ^ 25 * |gvec l c (rc / 2 ^ 25) x₀ η| ≤ gb * √(nsq η) := by
      have a1 := gvec_abs (c := c) D0 (by positivity : (0 : ℝ) < rc / 2 ^ 25) x0p η
      have a2 := gb_ok P (Ln := 2 ^ 25 * √(nsq l)) (by positivity) (by linarith [P.Rhi])
      rw [← hgb, show Rh / 2 ^ 25 = √(nsq (l - c)) by rw [hRh]; ring, show 2 ^ 25 * √(nsq l) / rc = √(nsq l) / (rc / 2 ^ 25) by field_simp] at a2
      calc _ ≤ 2 ^ 25 * ((x₀ + √(nsq l) / (rc / 2 ^ 25)) / √(nsq (l - c)) * √(nsq η)) := by gcongr
        _ ≤ _ := by rw [← mul_assoc]; gcongr
    -- choose the vector that adds the absolute values
    obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ s * gvec l c (rc / 2 ^ 25) x₀ (1, 0) = |gvec l c (rc / 2 ^ 25) x₀ (1, 0)| := by
      rcases abs_choice (gvec l c (rc / 2 ^ 25) x₀ (1, 0)) with h | h
      · exact ⟨1, by norm_num, by rw [h, one_mul]⟩
      · exact ⟨-1, by norm_num, by rw [h]; ring⟩
    obtain ⟨t, ht, ht'⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ s * gvec l c (rc / 2 ^ 25) x₀ (0, 1) = |gvec l c (rc / 2 ^ 25) x₀ (0, 1)| := by
      rcases abs_choice (gvec l c (rc / 2 ^ 25) x₀ (0, 1)) with h | h
      · exact ⟨1, by norm_num, by rw [h, one_mul]⟩
      · exact ⟨-1, by norm_num, by rw [h]; ring⟩
    have := B (s • ((1, 0) : PQ) + t • ((0, 1) : PQ))
    rw [gvec_add, hs', ht', abs_of_nonneg (by positivity)] at this
    have e : √(nsq (s • ((1, 0) : PQ) + t • ((0, 1) : PQ))) = 2 := by
      rw [show nsq (s • ((1, 0) : PQ) + t • ((0, 1) : PQ)) = 2 ^ 2 by simp [nsq, hs, ht]; norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [e] at this
    show _ ≤ ((2 * gb : ℕ) : ℝ) / 2 ^ 25
    rw [le_div_iff₀ (by norm_num)]; push_cast; linarith
  · intro ε hε y hy
    obtain ⟨y1, y2'⟩ := hy
    rw [← hcd] at y1 y2'
    have hη : √(nsq (y - c)) ≤ (n.rho : ℝ) / 2 ^ 25 := hn.rho y ⟨y1, y2'⟩
    set φ : ℝ := y.2 - c.2 - n.wv / 2 ^ 25 * (y.1 - c.1) with hφ
    have hd : y - c = (y.1 - c.1) • e₁ + (3 * φ) • e₂ := by
      ext
      · simp [he1, he2]
      · simp [he1, he2, hφ]; ring
    have hgm : gvec l c (rc / 2 ^ 25) x₀ (1, 0) * (y.1 - c.1) + gvec l c (rc / 2 ^ 25) x₀ (0, 1) * (y.2 - c.2) = gvec l c (rc / 2 ^ 25) x₀ (y - c) := by
      have : y - c = (y.1 - c.1) • ((1, 0) : PQ) + (y.2 - c.2) • ((0, 1) : PQ) := by ext <;> simp
      rw [this, gvec_add]; ring
    have hv : |2 ^ 30 * gvec l c (rc / 2 ^ 25) x₀ (y - c)| ≤ (VG : ℝ) := by
      refine le_trans ?_ (VG_ok (S := n.el * g1 + 3 * (n.f * g2)) P)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 30), le_div_iff₀ Rp, hd, gvec_add]
      have a1 := abs_add_le ((y.1 - c.1) * gvec l c (rc / 2 ^ 25) x₀ e₁) (3 * φ * gvec l c (rc / 2 ^ 25) x₀ e₂)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at a1
      have a2 := mul_le_mul y1 G1 (by positivity) (by positivity)
      have a3 := mul_le_mul y2' G2 (by positivity) (by positivity)
      have a4 := mul_le_mul_of_nonneg_right a1 Rp.le
      push_cast
      nlinarith
    have F := assemble (eX := eX) (rho := n.rho) (η := y - c) (g := 2 ^ 30 * gvec l c (rc / 2 ^ 25) x₀ (y - c)) (gm := 2 ^ 30 * gvec l c (rc / 2 ^ 25) x₀ (y - c)) (VG := VG) (ez := 0) (V := V)
      hc P hRh hx0 hb hn.rho_le hη hε rfl hv (by simp) hexr ht2 (by rw [hV]; omega)
    rw [add_sub_cancel, Nat.add_zero] at F
    show |_ + 2 ^ 30 * (gvec l c (rc / 2 ^ 25) x₀ (1, 0) * (y.1 - c.1) + gvec l c (rc / 2 ^ 25) x₀ (0, 1) * (y.2 - c.2))| ≤ (V : ℝ) ∧ _
    rw [hgm]
    exact F
end
end SigmaFifteen.One
