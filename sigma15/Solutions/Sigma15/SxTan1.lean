import Solutions.Sigma15.SxDef
/-!
# Up to 16384 tiles: A tangent arc: the half width, the center, the numbers of `tanT`, in real numbers
Copy of `NumTan1.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF
open SigmaFifteen.Num hiding sq
open SigmaFourteen Pol

/-- **The square of the half width**: `κ ≤ cos t` is an arc of half width `√H`, `H ≈ 2 (1 - κ)`; empty for `H < 0`. -/
theorem arc_sq {κ c : ℝ} (hc : c = 2 * (1 - κ)) (hb : |c| ≤ 1 / 8) :
    ∃ H, H < 1 / 2 ∧ c ≤ H ∧ H ≤ c + c ^ 2 / 11 ∧ ∀ t : ℝ, κ ≤ Real.cos t ↔ ∃ m : ℤ, (t - m * (2 * Real.pi)) ^ 2 ≤ H := by
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  rcases lt_or_ge c 0 with h | h
  · refine ⟨c, by linarith, le_rfl, by linarith [sq_nonneg c], fun t => ⟨fun ht => ?_, fun ⟨m, hm⟩ => ?_⟩⟩
    · linarith [Real.cos_le_one t]
    · linarith [sq_nonneg (t - m * (2 * Real.pi))]
  have k0 : -1 ≤ κ := by linarith
  have k1 : κ ≤ 1 := by linarith
  set h := Real.arccos κ with hh
  have h0 : 0 ≤ h := Real.arccos_nonneg κ
  have hpi : h ≤ Real.pi := Real.arccos_le_pi κ
  have hcos : Real.cos h = κ := Real.cos_arccos k0 k1
  have H1 : h ^ 2 < 1 / 2 := by
    have q := Real.cos_le_one_sub_mul_cos_sq (x := h) (by rw [abs_of_nonneg h0]; exact hpi)
    rw [hcos] at q
    have p1 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have q2 : 2 / Real.pi ^ 2 * h ^ 2 ≤ 1 / 16 := by linarith
    have q3 : (2 / Real.pi ^ 2) * h ^ 2 = 2 * h ^ 2 / Real.pi ^ 2 := by ring
    rw [q3, div_le_iff₀ (by positivity)] at q2
    linarith
  have c1 : c ≤ h ^ 2 := by have := Real.one_sub_sq_div_two_le_cos (x := h); rw [hcos] at this; linarith
  have c2 : h ^ 2 - (h ^ 2) ^ 2 / 12 ≤ c := by
    have := (abs_le.1 (cos_dev h)).2; rw [hcos, abs_of_nonneg h0] at this
    have e : h ^ 4 = (h ^ 2) ^ 2 := by ring
    rw [e] at this; linarith
  refine ⟨h ^ 2, H1, c1, ?_, fun t => ⟨fun ht => ?_, fun ⟨m, hm⟩ => ?_⟩⟩
  · set H := h ^ 2
    have hH : 0 ≤ H := by positivity
    have a1 : (11 / 12) * H ≤ c := by nlinarith
    have a2 : ((23 / 24) * H) ≤ c := by nlinarith
    have a3 : ((23 / 24) * H) ^ 2 ≤ c ^ 2 := by gcongr
    have : (23 / 24 : ℝ) ^ 2 / 11 * H ^ 2 ≥ H ^ 2 / 12 := by nlinarith [sq_nonneg H]
    have e : ((23 / 24) * H) ^ 2 / 11 = (23 / 24 : ℝ) ^ 2 / 11 * H ^ 2 := by ring
    linarith [div_le_div_of_nonneg_right a3 (by norm_num : (0 : ℝ) ≤ 11)]
  · obtain ⟨m, hm⟩ := Disks.exists_turn t
    have e : Real.cos (t + m * (2 * Real.pi)) = Real.cos t := by have := Disks.cos_turn t 0 m; simpa using this
    have := (Disks.le_cos_iff k0 k1 hm).1 (by rw [e]; exact ht)
    refine ⟨-m, ?_⟩
    push_cast
    rw [show t - -(m : ℝ) * (2 * Real.pi) = t + m * (2 * Real.pi) by ring, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  · have a := abs_le_of_sq_le_sq hm h0
    have := (Disks.le_cos_iff k0 k1 (a.trans hpi)).2 a
    have e : Real.cos (t - m * (2 * Real.pi)) = Real.cos t := by have := Disks.cos_turn t 0 (-m); push_cast at this; simpa [sub_eq_add_neg] using this
    rwa [e] at this

/-- polar form of the center: `U < 0` is the cosine part -/
theorem polar {U V : ℝ} (hU : U < 0) : ∃ R ω, U = -(R * Real.cos ω) ∧ V = -(R * Real.sin ω) ∧ -U ≤ R ∧ R ≤ -U * (1 + (V / U) ^ 2 / 2) ∧ |ω| ≤ |V / U| := by
  have hU' := hU.ne
  have hs : 0 < √(1 + (V / U) ^ 2) := by positivity
  have s1 : 1 ≤ √(1 + (V / U) ^ 2) := by rw [Real.one_le_sqrt]; linarith [sq_nonneg (V / U)]
  have s2 : √(1 + (V / U) ^ 2) ≤ 1 + (V / U) ^ 2 / 2 := by
    rw [Real.sqrt_le_iff]; constructor
    · positivity
    · nlinarith [sq_nonneg ((V / U) ^ 2)]
  refine ⟨-U * √(1 + (V / U) ^ 2), Real.arctan (V / U), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.cos_arctan]; field_simp
  · rw [Real.sin_arctan]; field_simp
  · nlinarith
  · exact mul_le_mul_of_nonneg_left s2 (by linarith)
  · have key : ∀ x : ℝ, 0 ≤ x → |Real.arctan x| ≤ x := fun x hx => by
      have a0 : 0 ≤ Real.arctan x := Real.arctan_nonneg.2 hx
      rw [abs_of_nonneg a0]
      have := Real.le_tan a0 (Real.arctan_lt_pi_div_two x)
      rwa [Real.tan_arctan] at this
    rcases le_total 0 (V / U) with h | h
    · rw [abs_of_nonneg h]; exact key _ h
    · have := key (-(V / U)) (by linarith)
      rw [abs_of_nonpos h]; rwa [Real.arctan_neg, abs_neg] at this

/-- **The square of the half width against the numbers**: `g`, `E` at scale `2 ^ 28`, `Λ = 1 / (r R)` at scale `2 ^ 40`. -/
theorem tau_model {g E Λ lc dl eg gm w c o2 H κ cm W2 C2 : ℝ} (h1 : |Λ - lc| ≤ dl) (h2 : |g - E| ≤ eg) (h3 : |E| ≤ gm) (hΛ : 0 ≤ Λ)
    (ho : 0 ≤ o2) (ho' : 2 ^ 80 * o2 ≤ w ^ 2) (hc : c = -(g * Λ / 2 ^ 68) + o2) (hcm : 2 ^ 40 * |c| ≤ cm) (hc8 : |c| ≤ 1 / 8) (hH : c ≤ H) (hH' : H ≤ c + c ^ 2 / 11)
    (k1 : 1 ≤ κ) (k2 : κ ≤ 1 + 7 / 10 ^ 10) (hW : w ^ 2 / 2 ≤ W2) (hC : cm ^ 2 / 22 ≤ C2) :
    |H * (2 ^ 40 / κ) ^ 2 - (-(E * lc * 2 ^ 12) + W2 + C2)| ≤ eg * (lc + dl) * 2 ^ 12 + gm * dl * 2 ^ 12 + W2 + C2 + 2048 * cm := by
  have a1 : |g * Λ - E * lc| ≤ eg * (lc + dl) + gm * dl := by
    rw [show g * Λ - E * lc = (g - E) * Λ + E * (Λ - lc) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hΛ]
    have : Λ ≤ lc + dl := by linarith [(abs_le.1 h1).2]
    have := (abs_nonneg _).trans h2; have := (abs_nonneg _).trans h3
    gcongr
  have a2 : 2 ^ 80 * (c ^ 2 / 11) ≤ 2 * C2 := by
    have : (2 ^ 40 * |c|) ^ 2 ≤ cm ^ 2 := by gcongr
    rw [mul_pow, sq_abs] at this
    norm_num at this ⊢; linarith
  have a3 : |2 ^ 80 * H - (-(g * Λ * 2 ^ 12) + W2 + C2)| ≤ W2 + C2 := by
    have e : 2 ^ 80 * c = -(g * Λ * 2 ^ 12) + 2 ^ 80 * o2 := by rw [hc]; ring
    have l1 := mul_le_mul_of_nonneg_left hH (by norm_num : (0 : ℝ) ≤ 2 ^ 80)
    have l2 := mul_le_mul_of_nonneg_left hH' (by norm_num : (0 : ℝ) ≤ 2 ^ 80)
    rw [mul_add] at l2
    have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 80) ho
    rw [abs_le]; constructor <;> linarith
  have a4 : |H| ≤ 89 / 88 * |c| := by
    have : c ^ 2 / 11 ≤ 1 / 88 * |c| := by rw [← sq_abs]; nlinarith [abs_nonneg c]
    have := le_abs_self c; have := neg_abs_le c; have := abs_nonneg c
    rw [abs_le]; constructor <;> linarith
  have a5 : |H * (2 ^ 40 / κ) ^ 2 - 2 ^ 80 * H| ≤ 2048 * cm := by
    have k0 : 0 < κ := by linarith
    have e : H * (2 ^ 40 / κ) ^ 2 - 2 ^ 80 * H = 2 ^ 80 * H * (1 / κ ^ 2 - 1) := by rw [div_pow]; ring
    have k3 : |1 / κ ^ 2 - 1| ≤ 14 / 10 ^ 10 := by
      have u1 : 1 / κ ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have u2 : 1 - 14 / 10 ^ 10 ≤ 1 / κ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have : κ ^ 2 ≤ (1 + 7 / 10 ^ 10) ^ 2 := by gcongr
        have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1 - 14 / 10 ^ 10)
        refine this.trans ?_
        norm_num
      rw [abs_le]; constructor <;> linarith
    rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 80)]
    have q := mul_le_mul a4 k3 (abs_nonneg _) (by positivity)
    rw [mul_assoc]
    have := abs_nonneg c
    generalize |H| * |1 / κ ^ 2 - 1| = q0 at *
    norm_num at q hcm ⊢; linarith
  have := abs_le.1 a1; have := abs_le.1 a3; have := abs_le.1 a5
  rw [abs_le]; constructor <;> linarith

/-- the coordinate with the larger coefficient -/
theorem coord (X Y : ℝ) : ∃ u : ℝ → ℝ → ℝ, ((u = fun x _ => x) ∨ (u = fun x _ => -x) ∨ (u = fun _ y => y) ∨ u = fun _ y => -y) ∧
    ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |u x y| ≤ 1 ∧ |-(X * x + Y * y) - max |X| |Y| * u x y| ≤ |X| + |Y| - max |X| |Y| := by
  have k : ∀ Z z : ℝ, |z| ≤ 1 → |-(Z * z)| ≤ |Z| := fun Z z hz => by rw [abs_neg, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz
  rcases le_total |Y| |X| with h | h
  · rw [max_eq_left h]
    rcases le_total 0 X with s | s
    · refine ⟨fun x _ => -x, Or.inr (Or.inl rfl), fun x y hx hy => ⟨by rw [abs_neg]; exact hx, ?_⟩⟩
      rw [abs_of_nonneg s, show -(X * x + Y * y) - X * -x = -(Y * y) by ring]; linarith [k Y y hy]
    · refine ⟨fun x _ => x, Or.inl rfl, fun x y hx hy => ⟨hx, ?_⟩⟩
      rw [abs_of_nonpos s, show -(X * x + Y * y) - -X * x = -(Y * y) by ring]; linarith [k Y y hy]
  · rw [max_eq_right h]
    rcases le_total 0 Y with s | s
    · refine ⟨fun _ y => -y, Or.inr (Or.inr (Or.inr rfl)), fun x y hx hy => ⟨by rw [abs_neg]; exact hy, ?_⟩⟩
      rw [abs_of_nonneg s, show -(X * x + Y * y) - Y * -y = -(X * x) by ring]; linarith [k X x hx]
    · refine ⟨fun _ y => y, Or.inr (Or.inr (Or.inl rfl)), fun x y hx hy => ⟨hy, ?_⟩⟩
      rw [abs_of_nonpos s, show -(X * x + Y * y) - -Y * y = -(X * x) by ring]; linarith [k X x hx]

/-- squares replaced by their means -/
theorem ev_mean (P : Pol) : ∃ u : ℝ → ℝ → ℝ, ((u = fun x _ => x) ∨ (u = fun x _ => -x) ∨ (u = fun _ y => y) ∨ u = fun _ y => -y) ∧
    ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → |u x y| ≤ 1 ∧
      |-P.ev x y z - (-(P.b + P.xx / 3 + P.yy / 3 + P.zz / 2) + -(P.z * z) + max |(P.x : ℝ)| |(P.y : ℝ)| * u x y)| ≤ P.n1 - |(P.b : ℝ)| - max |(P.x : ℝ)| |(P.y : ℝ)| - |(P.z : ℝ)| := by
  obtain ⟨u, h1, h2⟩ := coord P.x P.y
  refine ⟨u, h1, fun x y z hx hy hz => ⟨(h2 x y hx hy).1, ?_⟩⟩
  have a1 := (h2 x y hx hy).2
  have m : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun {a b} ha hb => by rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb
  have sq : ∀ {a t : ℝ}, |a| ≤ 1 → 0 ≤ t → t ≤ 1 → |a ^ 2 - t| ≤ 1 := fun {a t} ha h0 ht => by
    have := (sq_le_one_iff_abs_le_one a).2 ha; have := sq_nonneg a; rw [abs_le]; constructor <;> linarith
  have k : ∀ (Z : ℝ) {t : ℝ}, |t| ≤ 1 → |-(Z * t)| ≤ |Z| := fun Z t ht => by rw [abs_neg, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ht
  have b1 := abs_le.1 (k P.xx (sq hx (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)))
  have b2 := abs_le.1 (k P.yy (sq hy (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)))
  have b3 := abs_le.1 (k P.zz (sq hz (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)))
  have b4 := abs_le.1 (k P.xy (m hx hy)); have b5 := abs_le.1 (k P.xz (m hx hz)); have b6 := abs_le.1 (k P.yz (m hy hz))
  have a1 := abs_le.1 a1
  unfold n1 Pol.s1 Pol.s2 ev; push_cast
  rw [abs_le]; constructor <;> linarith

/-- **The center**: `v = sin ω`, `V = R v` -/
theorem center_near {ω V R vc vr Rlo Rhi w κ : ℝ} (hR : 0 < Rlo) (h1 : Rlo ≤ R) (h2 : R ≤ Rhi) (hv : |V - vc| ≤ vr) (hc : 0 ≤ vc) (hs : V = R * Real.sin ω)
    (hw : |ω| * 2 ^ 40 ≤ w) (hw' : w ≤ 2 ^ 37) (k1 : 1 ≤ κ) (k2 : κ ≤ 1 + 7 / 10 ^ 10) :
    |ω * (2 ^ 40 / κ) - vc * 2 ^ 40 / Rlo| ≤ vr * 2 ^ 40 / Rlo + vc * 2 ^ 40 / Rlo - vc * 2 ^ 40 / Rhi + w ^ 3 / (6 * 2 ^ 80) + 97 := by
  have R0 : 0 < R := by linarith
  have Rh0 : 0 < Rhi := by linarith
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  have vr0 : 0 ≤ vr := (abs_nonneg _).trans hv
  have e : Real.sin ω = V / R := by rw [hs]; field_simp
  have up : V / R ≤ vc / Rlo + vr / Rlo := by
    rw [← add_div]; exact div_le_div₀ (by linarith) (by linarith) hR h1
  have lo : vc / Rhi - vr / Rlo ≤ V / R := by
    rcases le_total 0 V with h | h
    · have a1 : V / Rhi ≤ V / R := div_le_div_of_nonneg_left h R0 h2
      have a2 : (vc - vr) / Rhi ≤ V / Rhi := by gcongr; linarith
      have a3 : vr / Rhi ≤ vr / Rlo := div_le_div_of_nonneg_left vr0 hR (h1.trans h2)
      rw [sub_div] at a2; linarith
    · have a1 : V / Rlo ≤ V / R := by
        have := div_le_div_of_nonneg_left (by linarith : 0 ≤ -V) hR h1
        rw [neg_div, neg_div] at this; linarith
      have a2 : (vc - vr) / Rlo ≤ V / Rlo := by gcongr; linarith
      have a3 : vc / Rhi ≤ vc / Rlo := div_le_div_of_nonneg_left hc hR (h1.trans h2)
      rw [sub_div] at a2; linarith
  have w0 : 0 ≤ w := (by positivity : 0 ≤ |ω| * 2 ^ 40).trans hw
  have s1 : |Real.sin ω - ω| * 2 ^ 40 ≤ w ^ 3 / (6 * 2 ^ 80) := by
    have a := sin_dev ω
    have b : (|ω| * 2 ^ 40) ^ 3 ≤ w ^ 3 := by gcongr
    calc _ ≤ |ω| ^ 3 / 6 * 2 ^ 40 := by gcongr
      _ = (|ω| * 2 ^ 40) ^ 3 / (6 * 2 ^ 80) := by ring
      _ ≤ _ := by gcongr
  have s2 : |ω * (2 ^ 40 / κ) - ω * 2 ^ 40| ≤ 97 := by
    have k0 : 0 < κ := by linarith
    have u1 : 1 / κ ≤ 1 := by rw [div_le_one k0]; exact k1
    have u2 : 1 - 7 / 10 ^ 10 ≤ 1 / κ := by
      rw [le_div_iff₀ k0]
      have := mul_le_mul_of_nonneg_left k2 (by norm_num : (0 : ℝ) ≤ 1 - 7 / 10 ^ 10)
      refine this.trans ?_; norm_num
    rw [show ω * (2 ^ 40 / κ) - ω * 2 ^ 40 = (ω * 2 ^ 40) * (1 / κ - 1) by ring, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 40)]
    have : |1 / κ - 1| ≤ 7 / 10 ^ 10 := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ 2 ^ 37 * (7 / 10 ^ 10 : ℝ) := by gcongr; exact hw.trans hw'
      _ ≤ 97 := by norm_num
  have m1 := mul_le_mul_of_nonneg_right up (by norm_num : (0 : ℝ) ≤ 2 ^ 40)
  have m2 := mul_le_mul_of_nonneg_right lo (by norm_num : (0 : ℝ) ≤ 2 ^ 40)
  rw [← e] at m1 m2
  have s3 := abs_le.1 s2
  have s4 : |(Real.sin ω - ω) * 2 ^ 40| ≤ w ^ 3 / (6 * 2 ^ 80) := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 40)]; exact s1
  have s4 := abs_le.1 s4
  have e1 : vc * 2 ^ 40 / Rlo = vc / Rlo * 2 ^ 40 := by ring
  have e2 : vc * 2 ^ 40 / Rhi = vc / Rhi * 2 ^ 40 := by ring
  have e3 : vr * 2 ^ 40 / Rlo = vr / Rlo * 2 ^ 40 := by ring
  have mono : vc / Rhi ≤ vc / Rlo := div_le_div_of_nonneg_left hc hR (h1.trans h2)
  have mono := mul_le_mul_of_nonneg_right mono (by norm_num : (0 : ℝ) ≤ 2 ^ 40)
  rw [e1, e2, e3]
  generalize w ^ 3 / (6 * 2 ^ 80) = W at *
  rw [sub_mul] at m2; rw [add_mul] at m1
  rw [abs_le]; constructor <;> linarith
end SigmaFifteen.NF
