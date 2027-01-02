import Solutions.Sigma14.PartW1
/-!
# Moving cones: copies, safe distances, the unit circle
-/
set_option autoImplicit false
namespace SigmaFourteen.PartW
open Mov Check PartD PartC2 PartG

noncomputable section
set_option maxRecDepth 20000

/-- the direction of an integer (unit `2^-10` of `V`) -/
def dv (l : ℝ) : ℝ := l / 1572864

lemma iB2 : ((Nat.mul (nat_lit 2) B : ℕ) : ℝ) = 32 * 2 ^ 40 := eB2

/-- the coordinates of a copy as affine forms -/
def Pf (w : Wx) (p : ℤ) : Af := ⟨p, w.p1, w.p2⟩
def Qf (w : Wx) (q : ℤ) : Af := ⟨q, w.q1, w.q2⟩

variable {x0 w1 w2 : PQ} {b : Bp} {s t : ℝ} {cs : List Cp} {c : Cp}

lemma cP_real (P a : ℕ) : ((cP P a : ℤ) : ℝ) = (P : ℝ) + a - 32 * 2 ^ 40 := by
  unfold cP; rw [isb_eq]
  have := iB2
  push_cast at this ⊢
  rw [show ((Nat.add P a : ℕ) : ℝ) = (P : ℝ) + a from Nat.cast_add P a, this]

/-- the position of the copy -/
lemma cpos (h : BOK b x0 w1 w2) (c : Cp) (s t : ℝ) : pt x0 w1 w2 s t + cpv c = (ev (Pf (mkW b) (cP b.p0 c.a)) s t / 2 ^ 40, ev (Qf (mkW b) (cP b.q0 c.b)) s t / 2 ^ 40) := by
  have e0 := h.e0
  have e1 := h.e1
  have e2 := h.e2
  rw [← e0] at e1 e2
  have a1 := congrArg Prod.fst e1
  have a2 := congrArg Prod.snd e1
  have a3 := congrArg Prod.fst e2
  have a4 := congrArg Prod.snd e2
  simp only [xr, Prod.fst_add, Prod.snd_add] at a1 a2 a3 a4
  have h1 : w1.1 = ((b.p1 : ℝ) - b.p0) / 2 ^ 40 := by linarith
  have h2 : w1.2 = ((b.q1 : ℝ) - b.q0) / 2 ^ 40 := by linarith
  have h3 : w2.1 = ((b.p2 : ℝ) - b.p0) / 2 ^ 40 := by linarith
  have h4 : w2.2 = ((b.q2 : ℝ) - b.q0) / 2 ^ 40 := by linarith
  rw [← e0]
  ext
  · simp only [pt, cpv, xr, Prod.fst_add, ev, Pf, mkW, isb_eq, cP_real, h1, h3]; push_cast; ring
  · simp only [pt, cpv, xr, Prod.snd_add, ev, Qf, mkW, isb_eq, cP_real, h2, h4]; push_cast; ring

/-- the integer values of `ip` and `nsq` -/
def Lr (w : Wx) (p q : ℤ) (l : ℝ) (s t : ℝ) : ℝ := 2 ^ 19 * ev (Pf w p) s t + l * ev (Qf w q) s t
def Nr (w : Wx) (p q : ℤ) (s t : ℝ) : ℝ := ev (Pf w p) s t ^ 2 + 3 * ev (Qf w q) s t ^ 2

lemma ip_cop (h : BOK b x0 w1 w2) (c : Cp) (s t l : ℝ) : ip (dir (dv l)) (pt x0 w1 w2 s t + cpv c) = Lr (mkW b) (cP b.p0 c.a) (cP b.q0 c.b) l s t / 2 ^ 59 := by
  rw [cpos h]; simp only [ip, dir, dv, Lr]; ring
lemma nsq_cop (h : BOK b x0 w1 w2) (c : Cp) (s t : ℝ) : nsq (pt x0 w1 w2 s t + cpv c) = Nr (mkW b) (cP b.p0 c.a) (cP b.q0 c.b) s t / 2 ^ 80 := by
  rw [cpos h]; simp only [nsq, Nr]; ring

/-! ### The affine parts -/
lemma ln_ev (w : Wx) (p q : ℤ) (l : Af) (s t : ℝ) : ev (lnA w p q l) s t = 2 ^ 19 * ev (Pf w p) s t + ev (pr l (Qf w q)) s t := by
  simp only [lnA, ev, pr, Pf, Qf, iad_eq, imu_eq, T19]; push_cast; ring
lemma ln_up (w : Wx) (p q : ℤ) (l : Af) (hst : |s| + |t| ≤ 1) : Lr w p q (ev l s t) s t ≤ ev (lnA w p q l) s t + qU l (qw w) := by
  have h := mul_le_pr l (Qf w q) hst
  have e : qU l (Qf w q) = qU l (qw w) := rfl
  rw [ln_ev, Lr, ← e]; linarith
lemma ln_lo (w : Wx) (p q : ℤ) (l : Af) (hst : |s| + |t| ≤ 1) : ev (lnA w p q l) s t - qD l (qw w) ≤ Lr w p q (ev l s t) s t := by
  have h := pr_le_mul l (Qf w q) hst
  have e : qD l (Qf w q) = qD l (qw w) := rfl
  rw [ln_ev, Lr, ← e]; linarith

/-- the square of the shift -/
def Mr (w : Wx) (s t : ℝ) : ℝ := (s * w.p1 + t * w.p2) ^ 2 + 3 * (s * w.q1 + t * w.q2) ^ 2
lemma nn_ev (w : Wx) (p q : ℤ) (s t : ℝ) : 2 ^ 13 * Nr w p q s t = ev (nnA w p q) s t + 2 ^ 13 * Mr w s t := by
  simp only [nnA, ev, Nr, Mr, Pf, Qf, iad_eq, imu_eq, T13]; push_cast; ring
lemma Mr_nonneg (w : Wx) (s t : ℝ) : 0 ≤ Mr w s t := by unfold Mr; positivity
lemma Mr_le (h : BOK b x0 w1 w2) (hst : |s| + |t| ≤ 1) : Mr (mkW b) s t ≤ b.M := by
  have := nsq_box hst h.m1 h.m2
  have e0 := h.e0
  have e1 := h.e1
  have e2 := h.e2
  rw [← e0] at e1 e2
  have a1 := congrArg Prod.fst e1
  have a2 := congrArg Prod.snd e1
  have a3 := congrArg Prod.fst e2
  have a4 := congrArg Prod.snd e2
  simp only [xr, Prod.fst_add, Prod.snd_add] at a1 a2 a3 a4
  have h1 : w1.1 = ((b.p1 : ℝ) - b.p0) / 2 ^ 40 := by linarith
  have h2 : w1.2 = ((b.q1 : ℝ) - b.q0) / 2 ^ 40 := by linarith
  have h3 : w2.1 = ((b.p2 : ℝ) - b.p0) / 2 ^ 40 := by linarith
  have h4 : w2.2 = ((b.q2 : ℝ) - b.q0) / 2 ^ 40 := by linarith
  rw [le_div_iff₀ (by positivity)] at this
  refine le_trans (le_of_eq ?_) this
  simp only [nsq, h1, h2, h3, h4, Mr, mkW, isb_eq]; push_cast; ring

/-! ### Safe distances -/
/-- `k` is below the distance to the bisector of the copy, and the copy is not at the origin -/
def Bl (w : Wx) (c : ℤ × ℤ) (l k s t : ℝ) : Prop := k * Lr w c.1 c.2 l s t ≤ 2 ^ 13 * Nr w c.1 c.2 s t ∧ (k = 0 ∨ 0 < Nr w c.1 c.2 s t)

lemma Nr_pos {w : Wx} {p q : ℤ} {l s t : ℝ} (h : Lr w p q l s t ≠ 0) : 0 < Nr w p q s t := by
  refine lt_of_le_of_ne (by unfold Nr; positivity) fun e => h ?_
  unfold Nr at e
  have h1 : ev (Pf w p) s t ^ 2 = 0 := by nlinarith [sq_nonneg (ev (Pf w p) s t), sq_nonneg (ev (Qf w q) s t)]
  have h2 : ev (Qf w q) s t ^ 2 = 0 := by nlinarith [sq_nonneg (ev (Pf w p) s t), sq_nonneg (ev (Qf w q) s t)]
  unfold Lr
  rw [pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2]; ring

lemma dl_ok (w : Wx) (l k : Af) (p q : ℤ) (r : ℤ → ℕ) : Rz (dl w l k p q r) r fun e => 0 ≤ e ∧
    ∀ s t : ℝ, |s| + |t| ≤ 1 → ∀ e' : ℤ, e ≤ e' → ∀ k' : ℝ, 0 ≤ k' → k' ≤ ev k s t - e' → Bl w (p, q) (ev l s t) k' s t := by
  unfold dl dl0
  simp only [fA_eq, fo_eq, isu_eq, iad_eq, imu_eq]
  have U := fun s t (hst : |s| + |t| ≤ 1) => ln_up w p q l (s := s) (t := t) hst
  have D := fun s t (hst : |s| + |t| ≤ 1) => ln_lo w p q l (s := s) (t := t) hst
  have N := fun s t => nn_ev w p q s t
  have u0 := qU_nonneg l (qw w)
  generalize lnA w p q l = L at *
  generalize nnA w p q = NN at *
  generalize qU l (qw w) = u at *
  generalize qD l (qw w) = d at *
  rw [iff_eq]; split_ifs with c1
  · rw [ipo_iff] at c1
    refine .mk' _ ⟨le_rfl, fun s t hst e' he k' k0 hk => ?_⟩
    have c1' : ((hiA L : ℤ) : ℝ) + u ≤ -1 := by
      have : hiA L + u ≤ -1 := by simp only [Int.negSucc_eq] at c1; omega
      exact_mod_cast this
    have hL : Lr w p q (ev l s t) s t < 0 := by linarith [U s t hst, le_hiA L hst]
    have hN := Nr_pos hL.ne
    exact ⟨(mul_nonpos_of_nonneg_of_nonpos k0 hL.le).trans (by positivity), .inr hN⟩
  -- the bound for `k L`
  have key : ∀ s t : ℝ, |s| + |t| ≤ 1 → 0 ≤ ev k s t → ((loA (asu NN (pr k L)) - qU k L - hiA k * u : ℤ) : ℝ) ≤ 2 ^ 13 * Nr w p q s t - ev k s t * Lr w p q (ev l s t) s t := by
    intro s t hst hk
    have h1 := loA_le (asu NN (pr k L)) hst
    rw [ev_asu] at h1
    have h2 := mul_le_pr k L hst
    have h3 := mul_le_mul_of_nonneg_left (U s t hst) hk
    have h4 := mul_le_mul_of_nonneg_right (le_hiA k hst) u0
    have h5 := Mr_nonneg w s t
    rw [N s t]; push_cast; linarith
  generalize loA (asu NN (pr k L)) - qU k L - hiA k * u = e at *
  rw [iff_eq]; split_ifs with c2
  · rw [ipo_iff] at c2
    refine .mk' _ ⟨le_rfl, fun s t hst e' he k' k0 hk => ?_⟩
    have he' : (0 : ℝ) ≤ e' := by exact_mod_cast he
    have hk0 : 0 ≤ ev k s t := by linarith
    have ha := key s t hst hk0
    have he1 : (1 : ℝ) ≤ e := by exact_mod_cast (show (1 : ℤ) ≤ e by simpa using c2)
    have hNN : 0 ≤ Nr w p q s t := by unfold Nr; positivity
    have hb : k' * Lr w p q (ev l s t) s t ≤ 2 ^ 13 * Nr w p q s t := by
      rcases le_total 0 (Lr w p q (ev l s t) s t) with hh | hh
      · have := mul_le_mul_of_nonneg_right (show k' ≤ ev k s t by linarith) hh
        linarith
      · exact (mul_nonpos_of_nonneg_of_nonpos k0 hh).trans (by positivity)
    refine ⟨hb, .inr ?_⟩
    by_cases hz : Lr w p q (ev l s t) s t = 0
    · rw [hz] at ha; linarith
    · exact Nr_pos hz
  refine Rz.test fun c3 => ?_
  rw [ipo_iff] at c3
  have l1 : (1 : ℤ) ≤ loA L - d := by simpa using c3
  have e0 : e ≤ 0 := by
    by_contra hh; exact c2 (by rw [ipo_iff]; simp only [Int.ofNat_eq_natCast, Nat.cast_one]; omega)
  have l1' : (1 : ℝ) ≤ ((loA L - d : ℤ) : ℝ) := by exact_mod_cast l1
  have hq := (abs_le.1 (idi_real (Mov.inv e) (d := loA L - d) (by omega))).1
  rw [inv_eq] at hq ⊢
  have r0 : -(e : ℝ) / ((loA L - d : ℤ) : ℝ) ≤ ((idi (-e) (loA L - d) + 1 : ℤ) : ℝ) := by push_cast at hq ⊢; linarith
  have e0' : (e : ℝ) ≤ 0 := by exact_mod_cast e0
  have r1 : (0 : ℝ) ≤ ((idi (-e) (loA L - d) + 1 : ℤ) : ℝ) := le_trans (div_nonneg (by linarith) (by linarith)) r0
  rw [div_le_iff₀ (by linarith)] at r0
  refine .mk' _ ⟨by exact_mod_cast r1, fun s t hst e' he k' k0 hk => ?_⟩
  have he : ((idi (-e) (loA L - d) + 1 : ℤ) : ℝ) ≤ e' := by exact_mod_cast he
  generalize ((idi (-e) (loA L - d) + 1 : ℤ) : ℝ) = R at *
  have hk0 : 0 ≤ ev k s t := by linarith
  have hL : ((loA L - d : ℤ) : ℝ) ≤ Lr w p q (ev l s t) s t := by
    have := loA_le L hst
    have := D s t hst
    push_cast; linarith
  have ha := key s t hst hk0
  refine ⟨?_, .inr (Nr_pos (l := ev l s t) (by linarith))⟩
  have h1 := mul_le_mul_of_nonneg_right (show k' ≤ ev k s t - R by linarith) (show 0 ≤ Lr w p q (ev l s t) s t by linarith)
  have h2 := mul_le_mul_of_nonneg_left hL r1
  nlinarith

/-- the numbers of a listed copy -/
def cz (b : Bp) (c : Cp) : ℤ × ℤ := (cP b.p0 c.a, cP b.q0 c.b)

lemma dls_ok (b : Bp) (w : Wx) (l k : Af) (r : ℤ → ℕ) : ∀ (cs : List Cp) (m : ℤ), 0 ≤ m → Rz (dls b w l k cs m r) r fun e => m ≤ e ∧
    ∀ s t : ℝ, |s| + |t| ≤ 1 → ∀ k' : ℝ, 0 ≤ k' → k' ≤ ev k s t - e → ∀ c ∈ cs, Bl w (cz b c) (ev l s t) k' s t
  | [], m, _ => .inr ⟨m, rfl, le_rfl, fun _ _ _ _ _ _ c hc => absurd hc List.not_mem_nil⟩
  | c :: cs, m, hm => by
    change Rz (dl w l k (cP b.p0 c.a) (cP b.q0 c.b) fun x => dls b w l k cs (imx m x) r) r _
    refine (dl_ok w l k _ _ _).bind fun x hx => ?_
    refine (dls_ok b w l k r cs (imx m x) (by rw [imx_eq]; exact hm.trans (le_max_left _ _))).mono fun e he => ?_
    rw [imx_eq] at he
    refine ⟨(le_max_left _ _).trans he.1, fun s t hst k' k0 hk d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact hx.2 s t hst e ((le_max_right _ _).trans he.1) k' k0 hk
    · exact he.2 s t hst k' k0 hk d hd

lemma Bl_safe (h : BOK b x0 w1 w2) {l k : ℝ} (hb : ∀ c ∈ cs, Bl (mkW b) (cz b c) l k s t) : Safe (Cs (pt x0 w1 w2 s t) cs) (dv l) (k / 2 ^ 35) := by
  constructor
  · rintro z ⟨c, hc, rfl⟩
    have := (hb c hc).1
    rw [ip_cop h, nsq_cop h]
    unfold cz at this
    generalize Lr (mkW b) (cP b.p0 c.a) (cP b.q0 c.b) l s t = L at *
    generalize Nr (mkW b) (cP b.p0 c.a) (cP b.q0 c.b) s t = N at *
    calc _ = k * L / 2 ^ 93 := by ring
      _ ≤ 2 ^ 13 * N / 2 ^ 93 := by gcongr
      _ = _ := by ring
  · rintro ⟨c, hc, e⟩
    rcases (hb c hc).2 with h0 | h0
    · rw [h0]; simp
    · have := nsq_cop h c s t
      rw [← e] at this
      unfold cz at h0
      have h1 : 0 < Nr (mkW b) (cP b.p0 c.a) (cP b.q0 c.b) s t / 2 ^ 80 := by positivity
      rw [← this] at h1; simp [nsq] at h1

/-! ### The unit circle -/
lemma nsq_dv (l : ℝ) : nsq (dir (dv l)) = 1 + l ^ 2 / 824633720832 := by rw [nsq_dir']; unfold dv; ring

lemma sqrt_bound {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) : (3 * r - r ^ 3 * x) / 2 ≤ 1 / √x := by
  have h := Real.sqrt_pos.2 hx
  have e : x = √x ^ 2 := (Real.sq_sqrt hx.le).symm
  generalize √x = y at *
  rw [e, le_div_iff₀ h]
  nlinarith [mul_nonneg (sq_nonneg (r * y - 1)) (by positivity : 0 ≤ r * y + 2)]

/-- a value of `rho` -/
def UL (R : Af) (l : Af) : Prop := ∀ s t : ℝ, |s| + |t| ≤ 1 → ev R s t / 2 ^ 35 ≤ 1 / √(nsq (dir (dv (ev l s t))))

lemma rho_ok (l : Af) (r : Af → ℕ) : Rz (rho l r) r fun R => UL R l := by
  unfold rho
  refine Rz.test fun _ => ?_
  simp only [fA_eq, fo_eq, isu_eq, iad_eq, imu_eq, inv_eq]
  generalize fld RT 16 (Nat.shiftRight (iNat (iab l.c)) 10) = X
  refine .mk' _ fun s t hst => ?_
  rw [nsq_dv]
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  refine le_trans ?_ (sqrt_bound (r := (X : ℝ) / 2 ^ 16) (by positivity) (by positivity))
  have c1 : (0 : ℤ) < Int.ofNat 13510798882111488 := by decide
  have c2 : (0 : ℤ) < Int.ofNat 6755399441055744 := by decide
  have q1 := (abs_le.1 (idi_real (Int.ofNat X * (Int.ofNat X * Int.ofNat X) * (CC + (l.c * l.c + rad l * rad l))) c1)).1
  have q2 := idi_real (Int.ofNat X * (Int.ofNat X * Int.ofNat X) * l.c * l.a) c2
  have q3 := idi_real (Int.ofNat X * (Int.ofNat X * Int.ofNat X) * l.c * l.b) c2
  simp only [ev]
  have hd := dev_le l hst
  have hr := rad_nonneg l
  have eC : ((CC : ℤ) : ℝ) = 824633720832 := by unfold CC; norm_num
  push_cast at q1 q2 q3 ⊢
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at q1 q2 q3 ⊢
  rw [eC] at q1
  generalize (idi _ _ : ℤ) = Q1 at q1 ⊢
  generalize (idi (↑X * (↑X * ↑X) * l.c * l.a) _ : ℤ) = Q2 at q2 ⊢
  generalize (idi (↑X * (↑X * ↑X) * l.c * l.b) _ : ℤ) = Q3 at q3 ⊢
  generalize (rad l : ℤ) = W at *
  generalize (l.c : ℤ) = C at *
  have hs := lin_le hst q2 q3
  have hs := (abs_le.1 hs).1
  have sq : (s * (l.a : ℝ) + t * l.b) ^ 2 ≤ (W : ℝ) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hd).1]) (abs_le.1 hd).2
  generalize (l.a : ℤ) = A at *
  generalize (l.b : ℤ) = B at *
  have ht : (0 : ℝ) ≤ X * (X * X) := by positivity
  have t1 := mul_le_mul_of_nonneg_left sq ht
  rw [div_le_iff₀ (by positivity)]
  norm_num at q1 hs ⊢
  linarith
end
end SigmaFourteen.PartW
