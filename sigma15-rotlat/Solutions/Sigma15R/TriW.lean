import Solutions.Sigma15R.TriV
import Solutions.Sigma15R.TriFP
/-! # The certificate cut at 56, and the triangles with one, two, three far sides

Beyond 56 the certificate has the row `t` in the mode `0` and nothing in the others. Values in train units (`2 Phi`). -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR
open SigmaFourteen Finset SigmaFifteen SigmaFifteen.One

/-- `c` up to `56`, beyond it the constant row `t` in the mode `0` -/
def cut (c : PartB.Cert) (t : ℕ → ℝ) : PartB.Cert where
  NM := c.NM
  R := c.R
  φ m r p := if p ≤ 56 then c.φ m r p else if m = 0 then t r else 0
  κ := c.κ
/-- the kernel between a far point and a near one -/
def Pf (c : PartB.Cert) (t : ℕ → ℝ) (y : ℝ) : ℝ := ∑ r ∈ range c.R, t r * c.φ 0 r y
/-- the kernel between two far points -/
def ff (c : PartB.Cert) (t : ℕ → ℝ) : ℝ := ∑ r ∈ range c.R, t r * t r
/-- the linear part of a far point -/
def kf (c : PartB.Cert) (t : ℕ → ℝ) : ℝ := ∑ r ∈ range c.R, c.κ r * t r

section
variable {c : PartB.Cert} {t : ℕ → ℝ}
theorem cut_C : (cut c t).C = c.C := rfl
theorem cut_P {x y u : ℝ} (hx : x ≤ 56) (hy : y ≤ 56) : (cut c t).P x y u = c.P x y u := by
  unfold PartB.Cert.P cut; simp only [if_pos hx, if_pos hy]
theorem cut_dg {x : ℝ} (hx : x ≤ 56) : (cut c t).dg x = c.dg x := by
  unfold PartB.Cert.dg; rw [cut_P hx hx]; unfold cut; simp only [if_pos hx]
theorem cut_Pf (h : 0 < c.NM) {x y u : ℝ} (hx : 56 < x) (hy : y ≤ 56) : (cut c t).P x y u = Pf c t y := by
  unfold PartB.Cert.P cut Pf
  simp only [if_neg (not_le.2 hx), if_pos hy]
  rw [sum_eq_single_of_mem 0 (mem_range.2 h) fun m _ hm => by simp [hm]]
  simp
theorem cut_ff (h : 0 < c.NM) {x y u : ℝ} (hx : 56 < x) (hy : 56 < y) : (cut c t).P x y u = ff c t := by
  unfold PartB.Cert.P cut ff
  simp only [if_neg (not_le.2 hx), if_neg (not_le.2 hy)]
  rw [sum_eq_single_of_mem 0 (mem_range.2 h) fun m _ hm => by simp [hm]]
  simp
theorem cut_dgf (h : 0 < c.NM) {x : ℝ} (hx : 56 < x) : (cut c t).dg x = ff c t + 2 * kf c t := by
  unfold PartB.Cert.dg; rw [cut_ff h hx hx]; unfold cut kf; simp only [if_neg (not_le.2 hx), if_true]
end

/-- the averages of `FactsR` for fifteen points -/
abbrev S15 : ℝ → ℝ := Sf 56 12 3 b15 q15 κ
abbrev T15 : ℝ → ℝ → ℝ → ℝ := Tf 56 12 3 b15 q15 κ
theorem S15_far {r : ℝ} (h : 56 < r) : S15 r = 13 / 2 * s3 r := by
  unfold S15 Sf Lof s3; rw [if_neg (not_le.2 h)]; ring
theorem S15_near {r : ℝ} (h : r ≤ 56) : S15 r = -(κ * Sterm 12 b15 q15 r) := by unfold S15 Sf Lof; rw [if_pos h]
theorem T15_far {r s θ : ℝ} (h : 56 < r) : T15 r s θ = v3 r s θ := by
  unfold T15 Tf Lof v3; rw [if_neg (not_le.2 (h.trans_le (le_max_left _ _)))]
theorem T15_near {r s θ : ℝ} (h : r ≤ 56) (h' : s ≤ 56) : T15 r s θ = -(κ * Vterm 12 b15 q15 r s θ) := by
  unfold T15 Tf Lof; rw [if_pos (max_le h h')]

/-- the constant of a triangle in train units -/
def base (c : PartB.Cert) (C0 : ℝ) : ℝ := 6 * (C0 + c.C) / 182
/-- the side term of a far side without `s3` -/
def dgf (c : PartB.Cert) (t : ℕ → ℝ) : ℝ := 2 * (ff c t + 2 * kf c t) / 13

section
variable {c : PartB.Cert} {t : ℕ → ℝ} {C0 : ℝ}
theorem phi_one (h : 0 < c.NM) {S : ℝ → ℝ} {T : ℝ → ℝ → ℝ → ℝ} {x y z : ℝ} (hx : 56 < x) (hy : y ≤ 56) (hz : z ≤ 56)
    (Sy : S15 y ≤ S y) (Sz : S15 z ≤ S z) (Tyz : T15 y z (ang y z x) ≤ T y z (ang y z x)) :
    2 * Phi 15 (cut c t) C0 S15 T15 x y z ≤ base c C0 + dgf c t + (s3 x + v3 x y (ang x y z) + v3 x z (ang x z y)) +
      2 * ((S y + c.dg y) / 13) + 2 * ((S z + c.dg z) / 13) + 2 * Pf c t y + 2 * Pf c t z +
      2 * (c.P y z (PartB.cosl y z x) + T y z (ang y z x) / 2) := by
  unfold Phi base dgf
  rw [cut_dgf h hx, cut_dg hy, cut_dg hz, cut_Pf h hx hy, cut_Pf h hx hz, cut_P hy hz, S15_far hx, T15_far hx, T15_far hx, cut_C]
  unfold ang at *
  push_cast; linarith
theorem phi_two (h : 0 < c.NM) {S : ℝ → ℝ} {x y z : ℝ} (hx : 56 < x) (hy : 56 < y) (hz : z ≤ 56) (Sz : S15 z ≤ S z) :
    2 * Phi 15 (cut c t) C0 S15 T15 x y z ≤ base c C0 + 2 * dgf c t + 2 * ff c t +
      (s3 x + s3 y + v3 x z (ang x z y) + v3 y z (ang y z x) + v3 x y (ang x y z)) + 2 * ((S z + c.dg z) / 13) + 4 * Pf c t z := by
  unfold Phi base dgf
  rw [cut_dgf h hx, cut_dgf h hy, cut_dg hz, cut_ff h hx hy, cut_Pf h hx hz, cut_Pf h hy hz, S15_far hx, S15_far hy, T15_far hx, T15_far hx, T15_far hy, cut_C]
  unfold ang at *
  push_cast; linarith
theorem phi_three (h : 0 < c.NM) {x y z : ℝ} (hx : 56 < x) (hy : 56 < y) (hz : 56 < z) :
    2 * Phi 15 (cut c t) C0 S15 T15 x y z = base c C0 + 3 * dgf c t + 6 * ff c t +
      (s3 x + s3 y + s3 z + v3 x y (ang x y z) + v3 x z (ang x z y) + v3 y z (ang y z x)) := by
  unfold Phi base dgf
  rw [cut_dgf h hx, cut_dgf h hy, cut_dgf h hz, cut_ff h hx hy, cut_ff h hx hz, cut_ff h hy hz, S15_far hx, S15_far hy, S15_far hz, T15_far hx, T15_far hx, T15_far hy, cut_C]
  unfold ang at *
  push_cast; ring
end

/-! ## The far terms -/
/-- the value `v` bounds what a cell of the list at `z` says -/
def At (l : List (ℕ × ℕ × ℤ)) (v : Option ℤ) (z : ℝ) : Prop := ∀ e, v = some e → ∃ c ∈ l, InCell c z ∧ c.2.2 ≤ e
theorem le_min' {a b : ℤ} {x : ℝ} (h : x ≤ (a : ℝ) / 2 ^ 16) (h' : x ≤ (b : ℝ) / 2 ^ 16) : x ≤ ((min a b : ℤ) : ℝ) / 2 ^ 16 := by
  rcases min_choice a b with k | k <;> rw [k] <;> assumption
section
variable {t1 t2 t3 B : ℤ} {E J : List (ℕ × ℕ × ℤ)} (F : FarBounds t1 t2 t3 B E J)
include F
/-- three far sides: `3 t3` -/
theorem far_three {x y z : ℝ} (hx : 56 < x) (hy : 56 < y) (hz : 56 < z) (α β γ : ℝ) :
    s3 x + s3 y + s3 z + v3 x y α + v3 x z β + v3 y z γ ≤ 3 * (t3 / 2 ^ 16) := by
  linarith [v3_le_half x y α, v3_le_half x z β, v3_le_half y z γ, F.one3 x hx, F.one3 y hy, F.one3 z hz]
theorem far_one {x y z : ℝ} (hx : 56 < x) {ey ez : Option ℤ} (hy : At E ey y) (hz : At E ez z) (α β : ℝ) :
    s3 x + v3 x y α + v3 x z β ≤ ((min (gOne t1 t3 B ey) (gOne t1 t3 B ez) : ℤ) : ℝ) / 2 ^ 16 := by
  have a := F.one1 x hx; have b := F.one3 x hx; have r := F.rem x hx
  have p := v3_le x y α; have q := v3_le x z β
  have g : ∀ e : Option ℤ, (∀ v, e = some v → s3 x + v3 x y α + v3 x z β ≤ ((v + B : ℤ) : ℝ) / 2 ^ 16) → s3 x + v3 x y α + v3 x z β ≤ (gOne t1 t3 B e : ℝ) / 2 ^ 16 := by
    intro e he
    have h0 : s3 x + v3 x y α + v3 x z β ≤ ((min (t1 + 2 * B) (t3 + B) : ℤ) : ℝ) / 2 ^ 16 := le_min' (by push_cast; linarith) (by push_cast; linarith)
    cases e with
    | none => exact h0
    | some v => exact le_min' h0 (he v rfl)
  refine le_min' (g ey fun v hv => ?_) (g ez fun v hv => ?_)
  · obtain ⟨c, hc, i, l⟩ := hy v hv
    have := F.pair c hc y i x α hx
    have l' : ((c.2.2 : ℤ) : ℝ) ≤ v := by exact_mod_cast l
    push_cast; linarith
  · obtain ⟨c, hc, i, l⟩ := hz v hv
    have := F.pair c hc z i x β hx
    have l' : ((c.2.2 : ℤ) : ℝ) ≤ v := by exact_mod_cast l
    push_cast; linarith
theorem far_two {x y z : ℝ} (hx : y ≤ x) (hy : 56 < y) (hxz : x ≤ y + z) {e j : Option ℤ} (he : At E e z) (hj : At J j z) :
    s3 x + s3 y + v3 x z (ang x z y) + v3 y z (ang y z x) + v3 x y (ang x y z) ≤ (gTwo t2 t3 B e j : ℝ) / 2 ^ 16 := by
  have hx' := hy.trans_le hx
  have a := v3_le x z (ang x z y); have b := v3_le y z (ang y z x); have d := v3_le x y (ang x y z); have d' := v3_le_half x y (ang x y z)
  have h0 : s3 x + s3 y + v3 x z (ang x z y) + v3 y z (ang y z x) + v3 x y (ang x y z) ≤ ((min (2 * t3 + B) (2 * t2 + 2 * B) : ℤ) : ℝ) / 2 ^ 16 :=
    le_min' (by push_cast; linarith [F.one3 x hx', F.one3 y hy, F.rem x hx']) (by push_cast; linarith [F.one2 x hx', F.one2 y hy, F.rem x hx', F.rem y hy])
  have h1 : s3 x + s3 y + v3 x z (ang x z y) + v3 y z (ang y z x) + v3 x y (ang x y z) ≤ (gTwo t2 t3 B e none : ℝ) / 2 ^ 16 := by
    cases e with
    | none => exact h0
    | some v =>
      refine le_min' h0 ?_
      obtain ⟨c, hc, i, l⟩ := he v rfl
      have a := F.pair c hc z i x (ang x z y) hx'; have b := F.pair c hc z i y (ang y z x) hy
      have l' : ((c.2.2 : ℤ) : ℝ) ≤ v := by exact_mod_cast l
      push_cast; linarith [F.rem x hx']
  cases j with
  | none => exact h1
  | some v =>
    refine le_min' h1 ?_
    obtain ⟨c, hc, i, l⟩ := hj v rfl
    have l' : ((c.2.2 : ℤ) : ℝ) ≤ v := by exact_mod_cast l
    linarith [F.two c hc z i x y hy hx hxz]
end
end SigmaFifteen.FarR
#print axioms SigmaFifteen.FarR.far_two
