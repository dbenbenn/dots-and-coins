import Solutions.Sigma15.OneLnsZ
/-!
# The one-partner bound by arcs, part C: the overlap of two arcs on a box
-/
set_option autoImplicit false
open MeasureTheory SigmaFourteen Finset
namespace SigmaFifteen.One
open SigmaFifteen SigmaFifteen.OneArc

theorem loLine_sl {T : Tab} {M : Mdl} (h : M.sl = 0) (dc : ℕ) : (loLine T M dc).2 = 0 := by
  unfold loLine; dsimp only; split_ifs <;> simp [h]
theorem upLine_sl {T : Tab} {M : Mdl} (h : M.sl = 0) (dc : ℕ) : (upLine T M dc).2 = 0 := by
  unfold upLine; dsimp only; split_ifs <;> simp [h]

/-- the claim about a triple (value, sign, change) -/
def PL (S : Set PQ) (c : PQ) (dc : ℕ) (F : ℝ → PQ → ℝ) (r : ℕ × Bool × ℕ) : Prop := AffLo S c dc F r.1 (sgn r.2.1 r.2.2) ∧ r.2.2 ≤ r.1

def PLL (S : Set PQ) (c : PQ) (dc : ℕ) (F : ℝ → PQ → ℝ) (L : Lens) : Prop := PL S c dc F (L.v, L.neg, L.d)

theorem pl_const {S : Set PQ} {c : PQ} {dc : ℕ} {F : ℝ → PQ → ℝ} {k : ℕ} (h : ∀ ε ∈ Set.Icc (-1 : ℝ) 1, ∀ p ∈ S, (k : ℝ) ≤ F ε p) (b : Bool) : PL S c dc F (k, b, 0) := by
  refine ⟨⟨k, 0, 0, 0, fun ε hε p hp => by linarith [h ε hε p hp], fun _ _ _ _ => ?_⟩, Nat.zero_le _⟩
  unfold sgn; split_ifs <;> simp
theorem pl_max {S : Set PQ} {c : PQ} {dc : ℕ} {F : ℝ → PQ → ℝ} {r : ℕ × Bool × ℕ} {co : ℕ} (h : PL S c dc F r) (h' : PL S c dc F (co, false, 0)) :
    PL S c dc F (if r.1 < co then (co, false, 0) else r) := by split_ifs <;> assumption

theorem aff_comb {S : Set PQ} {c : PQ} {dc : ℕ} {A A' Φ F : ℝ → PQ → ℝ} {v d v' d' w : ℝ} (h : AffLo S c dc A v d) (h' : AffLo S c dc A' v' d') (hw : AffUp S c dc Φ w 0)
    (hF : ∀ ε ∈ Set.Icc (-1 : ℝ) 1, ∀ p ∈ S, A ε p + A' ε p - Φ ε p ≤ F ε p) : AffLo S c dc F (v + v' - w) (d + d') := by
  obtain ⟨k, t, g, f, a, b⟩ := h
  obtain ⟨k', t', g', f', a', b'⟩ := h'
  obtain ⟨m, s, p, q, x, y⟩ := hw
  refine ⟨k + k' - m, t + t' - s, g + g' - p, f + f' - q, fun ε hε z hz => ?_, fun e₁ e₂ h1 h2 => ?_⟩
  · have := hF ε hε z hz; have := a ε hε z hz; have := a' ε hε z hz; have := x ε hε z hz
    linarith
  · have i1 := b e₁ e₂ h1 h2
    have i2 := b' e₁ e₂ h1 h2
    have i3 := y e₁ e₂ h1 h2
    have : |t + t' - s - (d + d')| ≤ |t - d| + |t' - d'| + |s - 0| := by
      rw [show t + t' - s - (d + d') = (t - d) + (t' - d') + -(s - 0) by ring]
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (by rw [abs_neg]))
    linarith

theorem sgn_add (b b' : Bool) (d d' : ℕ) : let c : Bool × ℕ := if b = b' then (b, d + d') else if d ≤ d' then (b', d' - d) else (b, d - d')
    sgn c.1 c.2 = sgn b d + sgn b' d' := by
  dsimp only
  split_ifs with h h'
  · subst h; unfold sgn; split_ifs <;> push_cast <;> ring
  · cases b <;> cases b' <;> simp_all [sgn] <;> ring
  · have := (not_le.1 h').le
    cases b <;> cases b' <;> simp_all [sgn] <;> ring

/-- the square of the distance on a box -/
theorem rad_box {n : Node} (hn : NodeOK n) {N R : ℕ} {l y : PQ} (h : RadOK N R (nsq (l - n.cen))) (hy : y ∈ n.box) :
    0 < √(nsq (l - y)) ∧ (N : ℝ) - 2 * n.rho * (R + 2) ≤ 2 ^ 50 * nsq (l - y) ∧ 2 ^ 50 * nsq (l - y) ≤ N + 4 + 2 * n.rho * (R + 2) + n.rho ^ 2 := by
  obtain ⟨br, -⟩ := h.b hn.rho_le
  have hηρ : √(nsq (y - n.cen)) ≤ n.rho / 2 ^ 25 := hn.rho y hy
  obtain ⟨-, -, x3⟩ := dist_exp hηρ br
  rw [show l - n.cen - (y - n.cen) = l - y by abel] at x3
  have a := abs_le.1 x3
  have e : nsq (l - y) = √(nsq (l - y)) ^ 2 := (Real.sq_sqrt (PartA1.nsq_nonneg _)).symm
  have e' : nsq (l - n.cen) = √(nsq (l - n.cen)) ^ 2 := (Real.sq_sqrt (PartA1.nsq_nonneg _)).symm
  have r0 : (0 : ℝ) ≤ n.rho := Nat.cast_nonneg _
  have h1 := h.hi
  have h2 := h.Nlo
  have h3 := h.Nhi
  rw [e'] at h2 h3
  refine ⟨by linarith, ?_⟩
  rw [e]
  generalize √(nsq (l - y)) = B at *
  generalize √(nsq (l - n.cen)) = A at *
  have er : (n.rho : ℝ) = 2 ^ 25 * (n.rho / 2 ^ 25) := by ring
  set ρ : ℝ := n.rho / 2 ^ 25
  have ρ0 : 0 ≤ ρ := by positivity
  rw [er]
  have k := mul_le_mul_of_nonneg_left h1 ρ0
  refine ⟨?_, ?_⟩
  · have : (A - ρ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [sq_nonneg ρ]
  · have : B ^ 2 ≤ (A + ρ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith

theorem half_cH : ((cHalf : ℕ) : ℝ) = ha / 2 := by norm_num [cHalf, ha]
theorem NT_half : ((NT : ℕ) : ℝ) * 65536 = ha / 2 := by norm_num [NT, ha]

set_option maxHeartbeats 2000000 in
/-- **Part C.** -/
theorem lens_ok' {T : Tab} (hT : TabOK T) {n : Node} (hn : NodeOK n) {a b : ℤ × ℤ} {L1 L2 d1p d1m d2 N N' R R' : ℕ} (ha' : lp a = lOf L1 L2)
    (hb' : lp b = lOf L1 L2 + ((d1p : ℝ) - d1m, (d2 : ℝ))) (hδ : d1p + d1m + d2 ≤ 2) (hδ4 : ((d1p : ℝ) - d1m) ^ 2 + 3 * (d2 : ℝ) ^ 2 = 4)
    (hR : 2 ^ 24 ≤ R → RadOK N R (nsq (lp a - n.cen))) (hR' : 2 ^ 24 ≤ R' → RadOK N' R' (nsq (lp b - n.cen)))
    {M M' : Mdl} (hi : M.iR = p50 / R) (hi' : M'.iR = p50 / R') {r : ℝ → ℝ} (hr : ∀ ε ∈ Set.Icc (-1 : ℝ) 1, 0 < r ε)
    (hM : MdlOK M (n.box ∩ {y | Pt y}) n.cen fun ε y => xf (r ε) (lp a) y) (hM' : MdlOK M' (n.box ∩ {y | Pt y}) n.cen fun ε y => xf (r ε) (lp b) y) :
    PLL (n.box ∩ {y | Pt y}) n.cen n.dc (fun ε y => ovU (r ε) a b y) (lens T n L1 L2 d1p d1m d2 N N' R R' M M') := by
  have hp := Real.pi_pos
  have h0 : (0 : ℝ) < ha := by norm_num [ha]
  have F0 : ∀ ε ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ n.box ∩ {y | Pt y}, (0 : ℝ) ≤ ovU (r ε) a b y := fun ε _ y _ => mul_nonneg (by positivity) (ov_nonneg _ _ _ _)
  have P0 : ∀ bb, PL (n.box ∩ {y | Pt y}) n.cen n.dc (fun ε y => ovU (r ε) a b y) (0, bb, 0) := fun bb => pl_const (fun ε hε y hy => by simpa using F0 ε hε y hy) bb
  -- lower bounds of the overlap in units
  have FB : ∀ ε ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ n.box ∩ {y | Pt y}, ∀ w : ℝ, w ≤ 2 * arcU (xf (r ε) (lp a) y) → w ≤ 2 * arcU (xf (r ε) (lp b) y) →
      w ≤ arcU (xf (r ε) (lp a) y) + arcU (xf (r ε) (lp b) y) - ha * (ang2 (lp a) (lp b) y / Real.pi) → w ≤ ovU (r ε) a b y := by
    intro ε hε y hy w h1 h2 h3
    unfold arcU at h1 h2 h3
    have k : 0 < Real.pi / ha := by positivity
    have c1 := mul_le_mul_of_nonneg_right h1 k.le
    have c2 := mul_le_mul_of_nonneg_right h2 k.le
    have c3 := mul_le_mul_of_nonneg_right h3 k.le
    have := ov_ge hy.2 (hr ε hε) a b (LB := w * (Real.pi / ha)) (c1.trans (le_of_eq (by field_simp))) (c2.trans (le_of_eq (by field_simp))) (c3.trans (le_of_eq (by field_simp)))
    have e : w * (Real.pi / ha) / (2 * Real.pi) = w / (2 * ha) := by field_simp
    rw [e, div_le_iff₀ (by positivity)] at this
    unfold ovU; linarith
  unfold lens
  by_cases hbig : (decide (R < 16777216) || decide (R' < 16777216)) = true
  · rw [if_pos hbig]; exact P0 _
  rw [if_neg hbig]
  have hbig2 : ¬ R < 16777216 ∧ ¬ R' < 16777216 := by simpa using hbig
  have hN := hR (by norm_num; omega)
  have hN' := hR' (by norm_num; omega)
  obtain ⟨σ, hσ, hz⟩ := zmodel_ok hn hb' hδ (ha' ▸ hN) hN'
  rw [← hi, ← hi', ← ha'] at hz
  dsimp only at hz
  lift_lets
  extract_lets z hu hl qu ql zlo zhi ie acute obt am aM pu pl hh co v v' Mz cc w val c r0 r1 h q a' est
  change MdlOK ⟨z.Z, z.V, z.Q, false, 0, z.gb, 0, 0⟩ _ _ _ at hz
  -- the angle
  set zz : PQ → ℝ := fun y => √3 * |crs (lp a) (lp b) y| / (√(nsq (lp a - y)) * √(nsq (lp b - y))) with hzz
  have zab : ∀ y, |√3 * (σ * crs (lp a) (lp b) y) / (√(nsq (lp a - y)) * √(nsq (lp b - y)))| = zz y := fun y => by
    rw [abs_div, abs_mul, abs_mul, hσ, one_mul, abs_of_nonneg (Real.sqrt_nonneg 3), abs_of_nonneg (by positivity : 0 ≤ √(nsq (lp a - y)) * √(nsq (lp b - y)))]
  have zz0 : ∀ y, 0 ≤ zz y := fun y => by rw [← zab]; exact abs_nonneg _
  have zb : ∀ y ∈ n.box, (z.Z : ℝ) - z.V - z.Q ≤ 2 ^ 30 * (√3 * (σ * crs (lp a) (lp b) y) / (√(nsq (lp a - y)) * √(nsq (lp b - y)))) ∧
      2 ^ 30 * (√3 * (σ * crs (lp a) (lp b) y) / (√(nsq (lp a - y)) * √(nsq (lp b - y)))) ≤ (z.Z : ℝ) + z.V + z.Q := fun y hy => by
    obtain ⟨t, G₁, G₂, -, -, h3⟩ := hz.ex
    obtain ⟨u1, u2⟩ := h3 0 (by norm_num) y hy
    have u1 := abs_le.1 u1
    have u2 := abs_le.1 u2
    constructor <;> linarith [u1.1, u1.2, u2.1, u2.2]
  have zU : ∀ y ∈ n.box, arcU (zz y) ≤ idxUp T (z.Z - z.V - z.Q) * 65536 := fun y hy => by
    apply idxUp_arc hT
    rcases Nat.eq_zero_or_pos (z.Z - z.V - z.Q) with h | h
    · rw [h]; simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 30) (zz0 y)
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ← zab]
      exact (zb y hy).1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have zL : ∀ y ∈ n.box, idxLo T (z.Z + z.V + z.Q) * 65536 ≤ arcU (zz y) := fun y hy => by
    apply idxLo_arc hT
    have q1 := (zb y hy).1
    have q2 := (zb y hy).2
    have : (0 : ℝ) ≤ z.Z := Nat.cast_nonneg _
    rw [← zab]; push_cast
    rcases abs_cases (√3 * (σ * crs (lp a) (lp b) y) / (√(nsq (lp a - y)) * √(nsq (lp b - y)))) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact q2
    · linarith
  have zU' := (idxUp_ok hT (z.Z - z.V - z.Q)).1
  have zL' := (idxLo_ok (T := T) (z.Z + z.V + z.Q)).1
  have zh : ∀ y, arcU (zz y) ≤ ha / 2 := fun y => by
    have := (Real.arccos_le_pi_div_two (x := zz y)).2 (zz0 y)
    unfold arcU
    rw [div_eq_mul_inv ha]; refine mul_le_mul_of_nonneg_left ?_ h0.le
    rw [div_le_iff₀ hp]; linarith
  have ip2 : ∀ y, 2 * ip (lp a - y) (lp b - y) = nsq (lp a - y) + nsq (lp b - y) - 4 := fun y => by
    have : lp b - y = (lp a - y) + ((d1p : ℝ) - d1m, (d2 : ℝ)) := by rw [hb', ← ha']; abel
    rw [this, ← hδ4]; simp only [ip, nsq, Prod.fst_add, Prod.snd_add]; ring
  have pa : ∀ y ∈ n.box, 0 < nsq (lp a - y) := fun y hy => Real.sqrt_pos.1 (rad_box hn hN hy).1
  have pb : ∀ y ∈ n.box, 0 < nsq (lp b - y) := fun y hy => Real.sqrt_pos.1 (rad_box hn hN' hy).1
  have Φac : ∀ y ∈ n.box, 0 ≤ ip (lp a - y) (lp b - y) → ha * (ang2 (lp a) (lp b) y / Real.pi) = ha / 2 - arcU (zz y) := fun y hy h => by
    rw [ang2_arcsin (pa y hy) (pb y hy) h, Real.arcsin_eq_pi_div_two_sub_arccos]; unfold arcU; rw [hzz]; field_simp
  have Φob : ∀ y ∈ n.box, ip (lp a - y) (lp b - y) ≤ 0 → ha * (ang2 (lp a) (lp b) y / Real.pi) = ha / 2 + arcU (zz y) := fun y hy h => by
    rw [ang2_obtuse (pa y hy) (pb y hy) h, Real.arcsin_eq_pi_div_two_sub_arccos]; unfold arcU; rw [hzz]; field_simp; ring
  have ieR : (ie : ℝ) = 2 * (n.rho * (R + R' + 4) + n.rho * n.rho) + 8 := by simp only [ie]; push_cast; ring
  have p50r : ((p50 : ℕ) : ℝ) = 2 ^ 50 := by norm_num [p50]
  have acu : 4 * p50 + ie ≤ N + N' → ∀ y ∈ n.box, 0 ≤ ip (lp a - y) (lp b - y) := fun h y hy => by
    have h : (4 * p50 + ie : ℝ) ≤ N + N' := by exact_mod_cast h
    rw [ieR, p50r] at h
    have e := ip2 y
    have e1 := (rad_box hn hN hy).2.1
    have e2 := (rad_box hn hN' hy).2.1
    nlinarith [sq_nonneg (n.rho : ℝ)]
  have obu : N + N' + ie ≤ 4 * p50 → ∀ y ∈ n.box, ip (lp a - y) (lp b - y) ≤ 0 := fun h y hy => by
    have h : (N + N' + ie : ℝ) ≤ 4 * p50 := by exact_mod_cast h
    rw [ieR, p50r] at h
    have e := ip2 y
    have e1 := (rad_box hn hN hy).2.2
    have e2 := (rad_box hn hN' hy).2.2
    nlinarith
  -- the angle in the table
  have amv : (am : ℝ) * 65536 = ha / 2 - (idxUp T (z.Z - z.V - z.Q) : ℕ) * 65536 := by
    rw [← NT_half]; simp only [am, zlo]; rw [Nat.cast_sub zU']; ring
  have aMv : (aM : ℝ) * 65536 = ha / 2 - (idxLo T (z.Z + z.V + z.Q) : ℕ) * 65536 := by
    rw [← NT_half]; simp only [aM, zhi]; rw [Nat.cast_sub zL']; ring
  have amN : am ≤ NT := Nat.sub_le _ _
  have aMN : aM ≤ NT := Nat.sub_le _ _
  have aub : ∀ x : ℕ, x ≤ NT → ((2 * NT - x : ℕ) : ℝ) * 65536 = ha - x * 65536 := fun x hx => by
    have := NT_half; rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have ang0 : ∀ y ∈ n.box, ha / 2 - arcU (zz y) ≤ ha * (ang2 (lp a) (lp b) y / Real.pi) ∧ ha * (ang2 (lp a) (lp b) y / Real.pi) ≤ ha / 2 + arcU (zz y) := fun y hy => by
    have := arcU_nn (zz y)
    rcases le_total 0 (ip (lp a - y) (lp b - y)) with h | h
    · rw [Φac y hy h]; constructor <;> linarith
    · rw [Φob y hy h]; constructor <;> linarith
  have plo : ∀ y ∈ n.box, (pl : ℝ) * 65536 ≤ ha * (ang2 (lp a) (lp b) y / Real.pi) := fun y hy => by
    have u := zU y hy
    have w := zL y hy
    simp only [pl]; split_ifs with h1 h2
    · rw [amv]; linarith [(ang0 y hy).1]
    · rw [aub _ aMN, aMv, Φob y hy (obu (of_decide_eq_true h2) y hy)]; linarith
    · rw [amv]; linarith [(ang0 y hy).1]
  have phi : ∀ y ∈ n.box, ha * (ang2 (lp a) (lp b) y / Real.pi) ≤ (pu : ℝ) * 65536 := fun y hy => by
    have u := zU y hy
    have w := zL y hy
    simp only [pu]; split_ifs with h1
    · rw [aMv, Φac y hy (acu (of_decide_eq_true h1) y hy)]; linarith
    · rw [aub _ amN, amv]; linarith [(ang0 y hy).2]
  -- the two arcs in the table
  have arcs : ∀ {M : Mdl} {c : ℤ × ℤ}, MdlOK M (n.box ∩ {y | Pt y}) n.cen (fun ε y => xf (r ε) (lp c) y) → ∀ ε ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ n.box ∩ {y | Pt y},
      arcU (xf (r ε) (lp c) y) ≤ idxUp T (M.X - M.V - M.Q) * 65536 ∧ idxLo T (M.X + M.V + M.Q) * 65536 ≤ arcU (xf (r ε) (lp c) y) := by
    intro M c h ε hε y hy
    obtain ⟨t, G₁, G₂, -, -, h3⟩ := h.ex
    obtain ⟨u1, u2⟩ := h3 ε hε y hy
    have u1 := abs_le.1 u1
    have u2 := abs_le.1 u2
    constructor
    · apply idxUp_arc hT
      rcases Nat.eq_zero_or_pos (M.X - M.V - M.Q) with h | h
      · rw [h]; simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 30) (xf_pos hy.2 (hr ε hε) c).le
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; linarith [u1.1, u2.1]
    · apply idxLo_arc hT; push_cast; linarith [u1.2, u2.2]
  have PC : PL (n.box ∩ {y | Pt y}) n.cen n.dc (fun ε y => ovU (r ε) a b y) (co, false, 0) := by
    refine pl_const (fun ε hε y hy => ?_) _
    have a1 := (arcs hM ε hε y hy).2
    have a2 := (arcs hM' ε hε y hy).2
    have a3 := phi y hy.1
    change (hl : ℝ) * 65536 ≤ _ at a1
    change (ql : ℝ) * 65536 ≤ _ at a2
    have m1 : min3 (2 * hl) (2 * ql) (hl + ql - pu) ≤ 2 * hl := min_le_left _ _
    have m2 : min3 (2 * hl) (2 * ql) (hl + ql - pu) ≤ 2 * ql := (min_le_right _ _).trans (min_le_left _ _)
    have m3 : min3 (2 * hl) (2 * ql) (hl + ql - pu) ≤ hl + ql - pu := (min_le_right _ _).trans (min_le_right _ _)
    simp only [co]
    generalize min3 (2 * hl) (2 * ql) (hl + ql - pu) = m at *
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h]; simpa using F0 ε hε y hy
    · have m1 : (m : ℝ) ≤ 2 * hl := by exact_mod_cast m1
      have m2 : (m : ℝ) ≤ 2 * ql := by exact_mod_cast m2
      have m3 : (m : ℝ) + pu ≤ hl + ql := by exact_mod_cast (by omega : m + pu ≤ hl + ql)
      push_cast
      exact FB ε hε y hy _ (by linarith) (by linarith) (by linarith)
  split_ifs with h0h
  · exact P0 _
  refine pl_max (r := r0) ?_ PC
  simp only [r0]
  split_ifs with hc w0 wv <;> [exact P0 _; exact P0 _; skip; exact P0 _]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at hc
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
  -- the affine bound
  have zpos : ∀ y ∈ n.box, √3 * (σ * crs (lp a) (lp b) y) / (√(nsq (lp a - y)) * √(nsq (lp b - y))) = zz y := fun y hy => by
    rw [← zab, abs_of_nonneg]
    have : (z.V + z.Q : ℝ) ≤ z.Z := by exact_mod_cast c6
    linarith [(zb y hy).1]
  have hz' : MdlOK Mz (n.box ∩ {y | Pt y}) n.cen (fun _ y => zz y) := by
    obtain ⟨t, G₁, G₂, h1, h2, h3⟩ := hz.ex
    refine ⟨t, G₁, G₂, h1, h2, fun ε hε y hy => ?_⟩
    have := h3 ε hε y hy.1
    dsimp only at this
    rw [zpos y hy.1] at this; exact this
  have hw : AffUp (n.box ∩ {y | Pt y}) n.cen n.dc (fun _ y => ha * (ang2 (lp a) (lp b) y / Real.pi)) w 0 := by
    by_cases hob : obt = true
    · have := upLine_ok hT hz' (fun _ _ y _ => zz0 y) n.dc
      rw [upLine_sl (M := Mz) rfl] at this
      obtain ⟨k, t, g₁, g₂, q1, q2⟩ := this
      refine ⟨ha / 2 + k, t, g₁, g₂, fun ε hε y hy => ?_, fun e₁ e₂ h1 h2 => ?_⟩
      · dsimp only; rw [Φob y hy.1 (obu (of_decide_eq_true hob) y hy.1)]; linarith [q1 ε hε y hy]
      · have := q2 e₁ e₂ h1 h2
        have e : sgn Mz.neg 0 = 0 := by simp [sgn, Mz]
        rw [e] at this
        simp only [w, if_pos hob]; push_cast; rw [half_cH]; linarith
    · have hac : acute = true := by simpa [hob] using c1
      simp only [w, if_neg hob] at w0 ⊢
      split_ifs at w0 ⊢ with hc0
      · exact absurd rfl w0
      have := (loLine_ok hT hz' n.dc hc0).1
      rw [loLine_sl (M := Mz) rfl] at this
      obtain ⟨k, t, g₁, g₂, q1, q2⟩ := this
      refine ⟨ha / 2 - k, -t, -g₁, -g₂, fun ε hε y hy => ?_, fun e₁ e₂ h1 h2 => ?_⟩
      · dsimp only; rw [Φac y hy.1 (acu (of_decide_eq_true hac) y hy.1)]; linarith [q1 ε hε y hy]
      · have := q2 e₁ e₂ h1 h2
        have e : sgn Mz.neg 0 = 0 := by simp [sgn, Mz]
        rw [e] at this
        rw [Nat.cast_sub (by omega), half_cH, sub_zero, abs_neg]; rw [sub_zero] at this; linarith
  obtain ⟨o1, o2⟩ := loLine_ok hT hM n.dc c4
  obtain ⟨o1', o2'⟩ := loLine_ok hT hM' n.dc c5
  have comb := aff_comb (F := fun ε y => ovU (r ε) a b y) o1 o1' hw (fun ε hε y hy => by
    have a1 := arcs hM ε hε y hy
    have a2 := arcs hM' ε hε y hy
    have a3 := plo y hy.1
    change _ ≤ (hu : ℝ) * 65536 ∧ (hl : ℝ) * 65536 ≤ _ at a1
    change _ ≤ (qu : ℝ) * 65536 ∧ (ql : ℝ) * 65536 ≤ _ at a2
    have m1 : (hu : ℝ) ≤ pl + ql := by exact_mod_cast (by omega : hu ≤ pl + ql)
    have m2 : (qu : ℝ) ≤ pl + hl := by exact_mod_cast (by omega : qu ≤ pl + hl)
    exact FB ε hε y hy _ (by linarith) (by linarith) le_rfl)
  have hs := sgn_add M.neg M'.neg v.2 v'.2
  refine ⟨?_, (not_le.1 wv).le⟩
  dsimp only at hs ⊢
  rw [hs]
  have hv : w ≤ v.1 + v'.1 := by have := not_le.1 wv; simp only [val] at this; omega
  simp only [val]; rw [Nat.cast_sub hv]; push_cast; exact comb
theorem model_iR (C : Cel) (n : Node) (L1 L2 N R : ℕ) : (model C n L1 L2 N R).iR = p50 / R := rfl

theorem lens_mid {T : Tab} (hT : TabOK T) {n : Node} (hn : NodeOK n) {a b : ℤ × ℤ} {L1 L2 L1' L2' d1p d1m d2 N N' R R' : ℕ} (ha' : lp a = lOf L1 L2) (hb' : lp b = lOf L1' L2')
    (hab : lOf L1' L2' = lOf L1 L2 + ((d1p : ℝ) - d1m, (d2 : ℝ))) (hδ : d1p + d1m + d2 ≤ 2) (hδ4 : ((d1p : ℝ) - d1m) ^ 2 + 3 * (d2 : ℝ) ^ 2 = 4)
    (hR : 2 ^ 24 ≤ R → RadOK N R (nsq (lOf L1 L2 - n.cen))) (hR' : 2 ^ 24 ≤ R' → RadOK N' R' (nsq (lOf L1' L2' - n.cen))) {C : Cel} {r : ℝ → ℝ} (hr : ∀ ε ∈ Set.Icc (-1 : ℝ) 1, 0 < r ε)
    (hM : MdlOK (model C n L1 L2 N R) (n.box ∩ {y | Pt y}) n.cen (fun ε y => xf (r ε) (lOf L1 L2) y))
    (hM' : MdlOK (model C n L1' L2' N' R') (n.box ∩ {y | Pt y}) n.cen (fun ε y => xf (r ε) (lOf L1' L2') y)) :
    AffLo (n.box ∩ {y | Pt y}) n.cen n.dc (fun ε y => ovU (r ε) a b y) (lens T n L1 L2 d1p d1m d2 N N' R R' (model C n L1 L2 N R) (model C n L1' L2' N' R')).v
      (sgn (lens T n L1 L2 d1p d1m d2 N N' R R' (model C n L1 L2 N R) (model C n L1' L2' N' R')).neg (lens T n L1 L2 d1p d1m d2 N N' R R' (model C n L1 L2 N R) (model C n L1' L2' N' R')).d) ∧
      (lens T n L1 L2 d1p d1m d2 N N' R R' (model C n L1 L2 N R) (model C n L1' L2' N' R')).d ≤ (lens T n L1 L2 d1p d1m d2 N N' R R' (model C n L1 L2 N R) (model C n L1' L2' N' R')).v := by
  have i1 := model_iR C n L1 L2 N R
  have i2 := model_iR C n L1' L2' N' R'
  rw [← ha'] at hM hR
  rw [← hb'] at hM' hR'
  exact lens_ok' hT hn ha' (hb'.trans hab) hδ hδ4 hR hR' i1 i2 hr hM hM'

/-- **Part C**, in the form in which `recL` uses it. -/
theorem lens_ok {T : Tab} (hT : TabOK T) {n : Node} (hn : NodeOK n) {a b : ℤ × ℤ} {L1 L2 nl L1' L2' nl' d1p d1m d2 : ℕ} (ha' : lp a = lOf L1 L2) (hb' : lp b = lOf L1' L2')
    (hab : lOf L1' L2' = lOf L1 L2 + ((d1p : ℝ) - d1m, (d2 : ℝ))) (hδ : d1p + d1m + d2 ≤ 2) (hδ4 : ((d1p : ℝ) - d1m) ^ 2 + 3 * (d2 : ℝ) ^ 2 = 4)
    (hnl : (nl : ℝ) = nsq (lOf L1 L2)) (hnl' : (nl' : ℝ) = nsq (lOf L1' L2')) {C : Cel} {r : ℝ → ℝ} (hr : ∀ ε ∈ Set.Icc (-1 : ℝ) 1, 0 < r ε) :
    let N := dist2 n L1 L2 nl; let N' := dist2 n L1' L2' nl'
    let M := model C n L1 L2 N (isq N); let M' := model C n L1' L2' N' (isq N')
    MdlOK M (n.box ∩ {y | Pt y}) n.cen (fun ε y => xf (r ε) (lOf L1 L2) y) → MdlOK M' (n.box ∩ {y | Pt y}) n.cen (fun ε y => xf (r ε) (lOf L1' L2') y) →
    let L := lens T n L1 L2 d1p d1m d2 N N' (isq N) (isq N') M M'
    AffLo (n.box ∩ {y | Pt y}) n.cen n.dc (fun ε y => ovU (r ε) a b y) L.v (sgn L.neg L.d) ∧ L.d ≤ L.v := by
  exact lens_mid hT hn ha' hb' hab hδ hδ4 (rad_ok hn hnl) (rad_ok hn hnl') hr

end SigmaFifteen.One
