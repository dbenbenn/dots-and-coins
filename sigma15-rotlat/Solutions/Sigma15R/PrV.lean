import Solutions.Sigma15R.PrVp
import Solutions.Sigma15R.PrO
import Solutions.Sigma15R.PrQ
import Solutions.Sigma15R.PrU
import Solutions.Sigma15R.PrVa
import Solutions.Sigma15R.PrVb
/-! # Pairs: soundness of the boxes of several kinds and of the recursion with polar covers -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Pair
open MeasureTheory TM SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen
open SigmaFifteen.FarR.OneB (I64)

/-- the lattice point of a kind, as a point -/
def dPt (d1 d2 : I64 BB) : PQ := ((d1.z : ℝ) / 2 ^ 26, (d2.z : ℝ) / 2 ^ 26)

/-- the point of a box at the coordinates `u` (units `2^-32`): `(x, ψ, z)`; `w = circ z ψ` -/
def ptOf : Kd → (Fin 4 → ℝ) → PQ × ℝ × ℝ
  | .cart, u => ((u 0 / 2 ^ 32, u 1 / 2 ^ 32), Real.pi * u 2 / 2 ^ 32, u 3 / 2 ^ 32)
  | .xp d1 d2 q _ _ _ _, u => (dPt d1 d2 + circ (u 0 / 2 ^ 32) (Real.pi * (u 1 / 2 ^ 32 + q / 2)), Real.pi * u 2 / 2 ^ 32, u 3 / 2 ^ 32)
  | .yp d1 d2 q _ _ _ _, u => (circ (u 3 / 2 ^ 32) (Real.pi * u 2 / 2 ^ 32) + dPt d1 d2 + circ (u 0 / 2 ^ 32) (Real.pi * (u 1 / 2 ^ 32 + q / 2)),
      Real.pi * u 2 / 2 ^ 32, u 3 / 2 ^ 32)
  | .wp d1 d2 q _ _ _ _, u =>
      let w := dPt d1 d2 + circ (u 3 / 2 ^ 32) (Real.pi * (u 2 / 2 ^ 32 + q / 2))
      ((u 0 / 2 ^ 32, u 1 / 2 ^ 32), Real.arctan (√3 * w.2 / w.1), √(nsq w))

/-- `p` lies in `[a1, b1] × [a2, b2]` (units `2^-32`) -/
def InR (p : PQ) (a1 b1 a2 b2 : ℤ) : Prop := (a1 : ℝ) / 2 ^ 32 ≤ p.1 ∧ p.1 ≤ (b1 : ℝ) / 2 ^ 32 ∧ (a2 : ℝ) / 2 ^ 32 ≤ p.2 ∧ p.2 ≤ (b2 : ℝ) / 2 ^ 32

/-- what a polar box asks of its coordinates: a positive radius, the singular partner minus `d` in the region of the Cartesian box it came from,
and for `wp` a point `w` with `w₁ > 0` -/
def KdOK : Kd → (Fin 4 → ℝ) → PQ → ℝ → ℝ → Prop
  | .cart, _, _, _, _ => True
  | .xp d1 d2 _ a1 b1 a2 b2, u, x, _, _ => 0 < u 0 ∧ InR (x - dPt d1 d2) a1 b1 a2 b2
  | .yp _ _ _ a1 b1 a2 b2, u, x, _, _ => 0 < u 0 ∧ InR x a1 b1 a2 b2
  | .wp d1 d2 q a1 b1 a2 b2, u, _, ψ, z => 0 < u 3 ∧ 0 < (dPt d1 d2 + circ (u 3 / 2 ^ 32) (Real.pi * (u 2 / 2 ^ 32 + q / 2))).1 ∧ InR (circ z ψ - dPt d1 d2) a1 b1 a2 b2

/-- the point lies in the box -/
def InBv (b : Bv) (x : PQ) (ψ z : ℝ) : Prop :=
  ∃ u : Fin 4 → ℝ, |u 0 - b.c0| ≤ b.h0 ∧ |u 1 - b.c1| ≤ b.h1 ∧ |u 2 - b.c2| ≤ b.h2 ∧ |u 3 - b.c3| ≤ b.h3 ∧ ptOf b.k u = (x, ψ, z) ∧ KdOK b.k u x ψ z

/-! ### The forms of the four kinds hold the point -/
variable {t : Fin 4 → ℝ}
theorem SOK_none (p : PQ) : SOK none t p := fun S h => by cases h

/-- a box skipped by `outS` has no point with `p - d` in the region -/
theorem out_false (ht : Cube t) {R C1 C2 : TM} {ρ α : ℝ} (h : PolM R C1 C2 t ρ α) (hρ : 0 < ρ) {d : I64 BB × I64 BB} {a1 b1 a2 b2 : ℤ}
    (ho : outS ⟨d, R, C1, C2⟩ a1 b1 a2 b2 = true) {p : PQ} (hp : p = circ ρ α) (hr : InR p a1 b1 a2 b2) : False := by
  obtain ⟨k1, k2, k3, k4⟩ := hr
  refine outS_false ht ho hρ h.hR h.h1 h.h2 (p1 := p.1) (p2 := p.2) ?_ ?_ k1 k2 k3 k4
  · rw [hp]; rfl
  · rw [hp]; unfold circ; dsimp only; ring

theorem outX_false (ht : Cube t) {X1 X2 : TM} {x : PQ} (m1 : Mem X1 t x.1) (m2 : Mem X2 t x.2) {a1 b1 a2 b2 : ℤ} (hr : InR x a1 b1 a2 b2)
    (h : outX X1 X2 a1 b1 a2 b2 = true) : False := by
  obtain ⟨k1, k2, k3, k4⟩ := hr
  have one : ∀ {X : TM} {v : ℝ} {a b : ℤ}, Mem X t v → (a : ℝ) / 2 ^ 32 ≤ v → v ≤ (b : ℝ) / 2 ^ 32 →
      (X.ok && (decide (64 * X.hi.z < a) || decide (b < 64 * X.lo.z))) = false := by
    intro X v a b m ha hb
    rw [div_le_iff₀ (by positivity)] at ha
    rw [le_div_iff₀ (by positivity)] at hb
    cases ho : X.ok
    · rfl
    · have u := m.le_hi ht ho; have l := m.lo_le ht ho
      simp only [Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
      constructor
      · have : (a : ℝ) ≤ 64 * (X.hi.z : ℝ) := by linarith
        exact_mod_cast this
      · have : 64 * (X.lo.z : ℝ) ≤ b := by linarith
        exact_mod_cast this
  unfold outX at h
  rw [one m1 k1 k2, one m2 k3 k4] at h
  cases h

theorem fmX {sg : Bool} (ht : Cube t) {d1 d2 : I64 BB} {P : TM × TM × TM} {W : TM × TM} {Z Ps S : TM} {ρ α : ℝ} (hP : PolM P.1 P.2.1 P.2.2 t ρ α) (hρ : 0 < ρ)
    {z0 z1 : ℤ} {x w : PQ} {ψ z : ℝ} (w1 : Mem W.1 t w.1) (w2 : Mem W.2 t w.2) (hz : Mem Z t z) (hp : Mem Ps t ψ) (hs : Mem S t ((z - z0 / 2 ^ 28) / ((z1 - z0) / 2 ^ 28)))
    (hx : x = dPt d1 d2 + circ ρ α) :
    FmOK sg ⟨(P.1.mul P.2.1).addc d1, (P.1.mul P.2.2).addc d2, W.1, W.2, Z, Ps, some ⟨(d1, d2), P.1, P.2.1, P.2.2⟩, none, none, S⟩ t z0 z1 x w ψ z where
  x1 := ((hP.m1 ht).addc d1).to (by rw [hx, Prod.fst_add]; unfold dPt; ring)
  x2 := ((hP.m2 ht).addc d2).to (by rw [hx, Prod.snd_add]; unfold dPt; ring)
  w1 := w1
  w2 := w2
  hz := hz
  hp := hp
  hs := hs
  sX := hP.sing hρ d1 d2 (by rw [hx]; exact add_sub_cancel_left _ _)
  sW := SOK_none _
  sY := fun _ => SOK_none _

theorem fmY {sg : Bool} (ht : Cube t) {d1 d2 : I64 BB} {P : TM × TM × TM} {W : TM × TM} {Z Ps S : TM} {ρ α : ℝ} (hP : PolM P.1 P.2.1 P.2.2 t ρ α) (hρ : sg = false → 0 < ρ)
    {z0 z1 : ℤ} {x w : PQ} {ψ z : ℝ} (w1 : Mem W.1 t w.1) (w2 : Mem W.2 t w.2) (hz : Mem Z t z) (hp : Mem Ps t ψ) (hs : Mem S t ((z - z0 / 2 ^ 28) / ((z1 - z0) / 2 ^ 28)))
    (hx : x = w + dPt d1 d2 + circ ρ α) :
    FmOK sg ⟨(W.1.add (P.1.mul P.2.1)).addc d1, (W.2.add (P.1.mul P.2.2)).addc d2, W.1, W.2, Z, Ps, none, none, some ⟨(d1, d2), P.1, P.2.1, P.2.2⟩, S⟩ t z0 z1 x w ψ z where
  x1 := ((w1.add (hP.m1 ht)).addc d1).to (by rw [hx, Prod.fst_add, Prod.fst_add]; unfold dPt; ring)
  x2 := ((w2.add (hP.m2 ht)).addc d2).to (by rw [hx, Prod.snd_add, Prod.snd_add]; unfold dPt; ring)
  w1 := w1
  w2 := w2
  hz := hz
  hp := hp
  hs := hs
  sX := SOK_none _
  sW := SOK_none _
  sY := fun h => hP.sing (hρ h) d1 d2 (by rw [hx]; show w + dPt d1 d2 + circ ρ α - w - dPt d1 d2 = _; abel)

theorem fmW0 {sg : Bool} (ht : Cube t) {X1 X2 W1 W2 : TM} {o : Option Sing} {z0 z1 : ℤ} {x w : PQ} (x1 : Mem X1 t x.1) (x2 : Mem X2 t x.2)
    (w1 : Mem W1 t w.1) (w2 : Mem W2 t w.2) (hs : SOK o t w) {Z Ps S : TM} (eZ : Z = sqrtTM (nsqT W1 W2)) (eP : Ps = atanTM ((s3TM W2).div W1))
    (eS : S = (Z.sub (cstQ z0)).div (cstQ (z1 - z0))) :
    FmOK sg ⟨X1, X2, W1, W2, Z, Ps, none, o, none, S⟩ t z0 z1 x w (Real.arctan (√3 * w.2 / w.1)) (√(nsq w)) := by
  have hZ : Mem Z t (√(nsq w)) := by rw [eZ]; exact U.mem_sqrtTM ht (nsqT_mem ht w1 w2)
  have hP : Mem Ps t (Real.arctan (√3 * w.2 / w.1)) := by rw [eP]; exact U.mem_atanTM ht ((U.mem_s3TM ht w2).div ht w1)
  have hS : Mem S t ((√(nsq w) - z0 / 2 ^ 28) / ((z1 - z0) / 2 ^ 28)) := by
    rw [eS]
    have := (hZ.sub (mem_cstQ z0)).div ht (mem_cstQ (z1 - z0))
    rwa [Int.cast_sub] at this
  exact { x1 := x1, x2 := x2, w1 := w1, w2 := w2, hz := hZ, hp := hP, hs := hS, sX := SOK_none _, sW := hs, sY := fun _ => SOK_none _ }

theorem fmW {sg : Bool} (ht : Cube t) {d1 d2 : I64 BB} {X1 X2 R C1 C2 : TM} {ρ α : ℝ} (hP : PolM R C1 C2 t ρ α) (hρ : 0 < ρ)
    {z0 z1 : ℤ} {x w : PQ} (x1 : Mem X1 t x.1) (x2 : Mem X2 t x.2) (hw : w = dPt d1 d2 + circ ρ α) {W1 W2 : TM} (e1 : W1 = (R.mul C1).addc d1) (e2 : W2 = (R.mul C2).addc d2) :
    FmOK sg ⟨X1, X2, W1, W2, sqrtTM (nsqT W1 W2), atanTM ((s3TM W2).div W1), none, some ⟨(d1, d2), R, C1, C2⟩, none,
      ((sqrtTM (nsqT W1 W2)).sub (cstQ z0)).div (cstQ (z1 - z0))⟩ t z0 z1 x w (Real.arctan (√3 * w.2 / w.1)) (√(nsq w)) := by
  have w1 : Mem W1 t w.1 := by rw [e1]; exact ((hP.m1 ht).addc d1).to (by rw [hw, Prod.fst_add]; unfold dPt; ring)
  have w2 : Mem W2 t w.2 := by rw [e2]; exact ((hP.m2 ht).addc d2).to (by rw [hw, Prod.snd_add]; unfold dPt; ring)
  exact fmW0 ht x1 x2 w1 w2 (hP.sing hρ d1 d2 (by rw [hw]; exact add_sub_cancel_left _ _)) rfl rfl rfl

/-- the forms of the coordinates at a point of the box -/
theorem coords (hC : OneB.Sm.CosOK) {z0 z1 : ℤ} (hz : z0 < z1) (b : Bv) {u : Fin 4 → ℝ} (i0 : |u 0 - b.c0| ≤ b.h0) (i1 : |u 1 - b.c1| ≤ b.h1)
    (i2 : |u 2 - b.c2| ≤ b.h2) (i3 : |u 3 - b.c3| ≤ b.h3) : ∃ t, Cube t ∧ Mem (xTM 0 b.c0 b.h0) t (u 0 / 2 ^ 32) ∧ Mem (xTM 1 b.c1 b.h1) t (u 1 / 2 ^ 32) ∧
    Mem (psiTM b.c2 b.h2) t (Real.pi * u 2 / 2 ^ 32) ∧ Mem (zTM b.c3 b.h3) t (u 3 / 2 ^ 32) ∧
    Mem (sTM b.c3 b.h3 z0 z1) t ((u 3 / 2 ^ 32 - z0 / 2 ^ 28) / ((z1 - z0) / 2 ^ 28)) ∧
    (Mem (wTM b.c2 b.h2 b.c3 b.h3).1 t (circ (u 3 / 2 ^ 32) (Real.pi * u 2 / 2 ^ 32)).1 ∧ Mem (wTM b.c2 b.h2 b.c3 b.h3).2 t (circ (u 3 / 2 ^ 32) (Real.pi * u 2 / 2 ^ 32)).2) ∧
    (∀ q : ℕ, PolM (polF b q).1 (polF b q).2.1 (polF b q).2.2 t (u 0 / 2 ^ 32) (Real.pi * (u 1 / 2 ^ 32 + q / 2))) ∧
    (∀ q : ℕ, PolM (zTM b.c3 b.h3) (rotQ q (cosTM b.c2 b.h2) (sinTM b.c2 b.h2)).1 (rotQ q (cosTM b.c2 b.h2) (sinTM b.c2 b.h2)).2.dsq3 t
      (u 3 / 2 ^ 32) (Real.pi * (u 2 / 2 ^ 32 + q / 2))) := by
  obtain ⟨s0, a0, e0⟩ := ex_t' i0
  obtain ⟨s1, a1, e1⟩ := ex_t' i1
  obtain ⟨s2, a2, e2⟩ := ex_t' i2
  obtain ⟨s3, a3, e3⟩ := ex_t' i3
  let t : Fin 4 → ℝ := ![s0, s1, s2, s3]
  have ht : Cube t := by intro i; fin_cases i <;> assumption
  refine ⟨t, ht, ?_, ?_, ?_, ?_, ?_, ?_, fun q => ?_, fun q => ?_⟩
  · rw [e0]; exact mem_xTM ht 0 b.c0 b.h0
  · rw [e1]; exact mem_xTM ht 1 b.c1 b.h1
  · rw [e2]; exact mem_psiTM ht b.c2 b.h2
  · rw [e3]; exact mem_zTM ht b.c3 b.h3
  · rw [e3]; exact sTM_mem ht b.c3 b.h3 z0 z1 hz
  · rw [e2, e3]; exact mem_wTM hC ht b.c2 b.h2 b.c3 b.h3
  · rw [e0, e1]; exact polF_mem hC ht b q
  · rw [e2, e3]; exact polW_mem hC ht b q

/-- the forms of a box hold each of its points, and a box with a point is not skipped by `out` -/
theorem fm_ok (hC : OneB.Sm.CosOK) {z0 z1 : ℤ} (hz : z0 < z1) {b : Bv} {x : PQ} {ψ z : ℝ} (hin : InBv b x ψ z) (sg : Bool) :
    ∃ t, Cube t ∧ FmOK sg (b.fm z0 z1) t z0 z1 x (circ z ψ) ψ z ∧ (b.out (b.fm z0 z1) = true → False) := by
  obtain ⟨u, i0, i1, i2, i3, hp, hk⟩ := hin
  obtain ⟨t, ht, m0, m1, m2, m3, mS, mW, mP, mQ⟩ := coords hC hz b i0 i1 i2 i3
  refine ⟨t, ht, ?_⟩
  have p32 : (0 : ℝ) < 2 ^ 32 := by positivity
  clear i0 i1 i2 i3
  unfold Bv.out Bv.fm
  generalize b.k = k at *
  cases k with
  | cart =>
    simp only [ptOf, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    exact ⟨⟨m0, m1, mW.1, mW.2, m3, m2, mS, SOK_none _, SOK_none _, fun _ => SOK_none _⟩, fun h => by cases h⟩
  | xp d1 d2 q r1 r2 r3 r4 =>
    have mP := mP q
    simp only [ptOf, Prod.mk.injEq] at hp
    obtain ⟨hx, rfl, rfl⟩ := hp
    obtain ⟨k0, k1⟩ := hk
    dsimp only
    generalize polF b q = P at *
    generalize wTM b.c2 b.h2 b.c3 b.h3 = W at *
    exact ⟨fmX ht mP (div_pos k0 p32) mW.1 mW.2 m3 m2 mS hx.symm, fun h => out_false ht mP (div_pos k0 p32) h (by rw [← hx]; exact add_sub_cancel_left _ _) k1⟩
  | yp d1 d2 q r1 r2 r3 r4 =>
    have mP := mP q
    simp only [ptOf, Prod.mk.injEq] at hp
    obtain ⟨hx, rfl, rfl⟩ := hp
    obtain ⟨k0, k1⟩ := hk
    dsimp only
    generalize polF b q = P at *
    generalize wTM b.c2 b.h2 b.c3 b.h3 = W at *
    have F := fmY (sg := sg) ht mP (fun _ => div_pos k0 p32) mW.1 mW.2 m3 m2 mS hx.symm
    exact ⟨F, fun h => outX_false ht F.x1 F.x2 k1 h⟩
  | wp d1 d2 q r1 r2 r3 r4 =>
    have mQ := mQ q
    simp only [ptOf, Prod.mk.injEq] at hp
    obtain ⟨hx, hψ, hz⟩ := hp
    obtain ⟨k0, k1, k2⟩ := hk
    dsimp only
    generalize rotQ q (cosTM b.c2 b.h2) (sinTM b.c2 b.h2) = U at *
    generalize U.2.dsq3 = C2 at *
    generalize hw : dPt d1 d2 + circ (u 3 / 2 ^ 32) (Real.pi * (u 2 / 2 ^ 32 + q / 2)) = w at *
    have cw : circ z ψ = w := by rw [← hψ, ← hz]; exact circ_arctan k1
    rw [cw] at k2 ⊢
    subst hx hψ hz
    exact ⟨fmW ht mQ (div_pos k0 p32) m0 m1 hw.symm rfl rfl, fun h => out_false ht mQ (div_pos k0 p32) h (by rw [← hw]; exact add_sub_cancel_left _ _) k2⟩

/-- the points `x - w = d` of a box `yp` (radius 0), for one corner, with `x` in the region of the box -/
def InY0 (b : Bv) (x : PQ) (ψ z : ℝ) : Prop :=
  ∃ (d1 d2 : I64 BB) (q : ℕ) (a1 b1 a2 b2 : ℤ) (u : Fin 4 → ℝ), b.k = .yp d1 d2 q a1 b1 a2 b2 ∧ InR x a1 b1 a2 b2 ∧ u 0 = 0 ∧
    |u 0 - b.c0| ≤ b.h0 ∧ |u 1 - b.c1| ≤ b.h1 ∧ |u 2 - b.c2| ≤ b.h2 ∧ |u 3 - b.c3| ≤ b.h3 ∧ ptOf b.k u = (x, ψ, z)

theorem fm_ok0 (hC : OneB.Sm.CosOK) {z0 z1 : ℤ} (hz : z0 < z1) {b : Bv} {x : PQ} {ψ z : ℝ} (hin : InY0 b x ψ z) :
    ∃ t, Cube t ∧ FmOK true (b.fm z0 z1) t z0 z1 x (circ z ψ) ψ z ∧ (b.out (b.fm z0 z1) = true → False) := by
  obtain ⟨d1, d2, q, r1, r2, r3, r4, u, hk, kr, u0, i0, i1, i2, i3, hp⟩ := hin
  obtain ⟨t, ht, m0, m1, m2, m3, mS, mW, mP, -⟩ := coords hC hz b i0 i1 i2 i3
  refine ⟨t, ht, ?_⟩
  clear i0 i1 i2 i3
  unfold Bv.out Bv.fm
  rw [hk] at hp ⊢
  have mP := mP q
  simp only [ptOf, Prod.mk.injEq] at hp
  obtain ⟨hx, rfl, rfl⟩ := hp
  dsimp only
  generalize polF b q = P at *
  generalize wTM b.c2 b.h2 b.c3 b.h3 = W at *
  have F := fmY (sg := true) ht mP (fun h => by cases h) mW.1 mW.2 m3 m2 mS hx.symm
  exact ⟨F, fun h => outX_false ht F.x1 F.x2 kr h⟩

/-- the points for the recursion -/
def InBs (sg : Bool) (b : Bv) (x : PQ) (ψ z : ℝ) : Prop := InBv b x ψ z ∨ (sg = true ∧ InY0 b x ψ z)

/-- **the check of one box** -/
theorem boxV_sound (hC : OneB.Sm.CosOK) {bp0 bp1 : Pp.BP} {F0 F1 : PQ → ℝ → ℝ} (h0 : PSpec bp0 F0) (h1 : PSpec bp1 F1) {z0 z1 : ℤ} (hz : z0 < z1) {single : Bool} {tol : Float} {b : Bv}
    (hb : boxV Pgen rules_gen p0_gen bp0 bp1 z0 z1 single tol b = true) {x : PQ} {ψ z : ℝ} (hin : InBs single b x ψ z)
    (hz0 : (z0 : ℝ) / 2 ^ 28 ≤ z) (hz1 : z ≤ (z1 : ℝ) / 2 ^ 28) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ Real.pi / 6) :
    Gs single x (circ z ψ) ≤ Bes.lin (z0 / 2 ^ 28) (z1 / 2 ^ 28) (F0 x ψ) (F1 x ψ) z := by
  have k : ∃ t, Cube t ∧ FmOK single (b.fm z0 z1) t z0 z1 x (circ z ψ) ψ z ∧ (b.out (b.fm z0 z1) = true → False) := by
    rcases hin with h | ⟨rfl, h⟩
    · exact fm_ok hC hz h single
    · exact fm_ok0 hC hz h
  obtain ⟨t, ht, hf, ho⟩ := k
  exact boxV_core h0 h1 hz hb ht hf ho hz0 hz1 hψ0 hψ1

/-! ### Halves -/
theorem half_cov' {u : ℝ} {c h : ℤ} (hu : |u - c| ≤ h) :
    |u - ((c - (h + 1) / 2 : ℤ) : ℝ)| ≤ (((h + 1) / 2 : ℤ) : ℝ) ∨ |u - ((c + (h + 1) / 2 : ℤ) : ℝ)| ≤ (((h + 1) / 2 : ℤ) : ℝ) := by
  have k : (h : ℝ) ≤ 2 * (((h + 1) / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : h ≤ 2 * ((h + 1) / 2))
  generalize (h + 1) / 2 = m at *
  push_cast
  simp only [abs_le] at hu ⊢
  obtain ⟨p1, p2⟩ := hu
  rcases le_total u (c : ℝ) with q | q
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem halvesV_cov {b : Bv} (k : ℕ) {x : PQ} {ψ z : ℝ} (hin : InBv b x ψ z) : InBv (b.halves k).1 x ψ z ∨ InBv (b.halves k).2 x ψ z := by
  obtain ⟨u, i0, i1, i2, i3, r⟩ := hin
  unfold Bv.halves
  split
  · exact (half_cov' i0).imp (fun h => ⟨u, h, i1, i2, i3, r⟩) (fun h => ⟨u, h, i1, i2, i3, r⟩)
  · exact (half_cov' i1).imp (fun h => ⟨u, i0, h, i2, i3, r⟩) (fun h => ⟨u, i0, h, i2, i3, r⟩)
  · exact (half_cov' i2).imp (fun h => ⟨u, i0, i1, h, i3, r⟩) (fun h => ⟨u, i0, i1, h, i3, r⟩)
  · exact (half_cov' i3).imp (fun h => ⟨u, i0, i1, i2, h, r⟩) (fun h => ⟨u, i0, i1, i2, h, r⟩)

theorem halvesY_cov {b : Bv} (k : ℕ) {x : PQ} {ψ z : ℝ} (hin : InY0 b x ψ z) : InY0 (b.halves k).1 x ψ z ∨ InY0 (b.halves k).2 x ψ z := by
  obtain ⟨d1, d2, q, r1, r2, r3, r4, u, hk, r, u0, i0, i1, i2, i3, e⟩ := hin
  unfold Bv.halves
  split
  · exact (half_cov' i0).imp (fun h => ⟨d1, d2, q, r1, r2, r3, r4, u, hk, r, u0, h, i1, i2, i3, e⟩) (fun h => ⟨d1, d2, q, r1, r2, r3, r4, u, hk, r, u0, h, i1, i2, i3, e⟩)
  · exact (half_cov' i1).imp (fun h => ⟨d1, d2, q, r1, r2, r3, r4, u, hk, r, u0, i0, h, i2, i3, e⟩) (fun h => ⟨d1, d2, q, r1, r2, r3, r4, u, hk, r, u0, i0, h, i2, i3, e⟩)
  · exact (half_cov' i2).imp (fun h => ⟨d1, d2, q, r1, r2, r3, r4, u, hk, r, u0, i0, i1, h, i3, e⟩) (fun h => ⟨d1, d2, q, r1, r2, r3, r4, u, hk, r, u0, i0, i1, h, i3, e⟩)
  · exact (half_cov' i3).imp (fun h => ⟨d1, d2, q, r1, r2, r3, r4, u, hk, r, u0, i0, i1, i2, h, e⟩) (fun h => ⟨d1, d2, q, r1, r2, r3, r4, u, hk, r, u0, i0, i1, i2, h, e⟩)
theorem halvesS_cov {sg : Bool} {b : Bv} (k : ℕ) {x : PQ} {ψ z : ℝ} (hin : InBs sg b x ψ z) : InBs sg (b.halves k).1 x ψ z ∨ InBs sg (b.halves k).2 x ψ z := by
  rcases hin with h | ⟨e, h⟩
  · exact (halvesV_cov k h).imp Or.inl Or.inl
  · exact (halvesY_cov k h).imp (fun h => Or.inr ⟨e, h⟩) (fun h => Or.inr ⟨e, h⟩)

/-! ### Covers -/
theorem sub_dPt_ne {d1 d2 : I64 BB} (hl : latOK d1 d2 = true) {p : PQ} (hp : ¬ isLat p) : p - dPt d1 d2 ≠ 0 := fun h => by
  obtain ⟨i, j, e⟩ := latOK_spec hl
  exact hp ⟨i, j, by rw [sub_eq_zero.1 h]; exact e⟩
theorem mem_sub_d {P1 P2 : TM} {p : PQ} (h1 : Mem P1 t p.1) (h2 : Mem P2 t p.2) (d1 d2 : I64 BB) :
    Mem (P1.addc (nw d1)) t (p - dPt d1 d2).1 ∧ Mem (P2.addc (nw d2)) t (p - dPt d1 d2).2 := by
  refine ⟨(h1.addc (nw d1)).to ?_, (h2.addc (nw d2)).to ?_⟩ <;> rw [z_nw] <;> simp only [dPt, Prod.fst_sub, Prod.snd_sub] <;> push_cast <;> ring

/-- the polar coordinates of `p - d` in units `2^-32`, in the ranges of the list of boxes -/
theorem polar_cov (ht : Cube t) {P1 P2 : TM} {p : PQ} (hp : p ≠ 0) (m1 : Mem P1 t p.1) (m2 : Mem P2 t p.2) (o1 : P1.ok = true) (o2 : P2.ok = true) {n : ℕ} (hn : n ≤ 20) :
    ∃ (q j : ℕ) (r a : ℝ), q < 4 ∧ j < 2 ^ n ∧ 0 < r ∧ p = circ (r / 2 ^ 32) (Real.pi * (a / 2 ^ 32 + q / 2)) ∧
      |r - (((rad (amax P1) (amax P2) + 1) / 2 : ℤ) : ℝ)| ≤ (((rad (amax P1) (amax P2) + 1) / 2 : ℤ) : ℝ) ∧
      |a - (((2 * (j : ℤ) + 1) * (2 ^ 30 / ((2 ^ n : ℕ) : ℤ)) - 2 ^ 30 : ℤ) : ℝ)| ≤ ((2 ^ 30 / ((2 ^ n : ℕ) : ℤ) : ℤ) : ℝ) := by
  obtain ⟨q, a, hq, ha, hr, e⟩ := polar_q hp
  obtain ⟨j, hj, hj'⟩ := ang_cov ha hn
  have R := rad_le (amax_le ht m1 o1) (amax_le ht m2 o2)
  have r0 : 0 < √(nsq p) * 2 ^ 32 := by positivity
  refine ⟨q, j, √(nsq p) * 2 ^ 32, a * 2 ^ 32, hq, hj, r0, ?_, rad_cov r0.le R, hj'⟩
  rw [mul_div_cancel_right₀ _ (by positivity), mul_div_cancel_right₀ _ (by positivity)]; exact e

theorem cover_cov (hC : OneB.Sm.CosOK) {z0 z1 : ℤ} (hz : z0 < z1) {b : Bv} {yq : Bool} {d1 d2 : I64 BB} {n : ℕ} {L : List Bv} (hL : cover z0 z1 b yq d1 d2 n = some L)
    {x : PQ} {ψ z : ℝ} (hin : InBv b x ψ z) {sg : Bool} (hx' : ¬ isLat x) (hp : sg = false → ¬ isLat (x - circ z ψ)) : ∃ b' ∈ L, InBs sg b' x ψ z := by
  obtain ⟨t, ht, hf, -⟩ := fm_ok hC hz hin true
  obtain ⟨u, i0, i1, i2, i3, hq, -⟩ := hin
  unfold cover at hL
  split at hL
  swap
  · cases hL
  rename_i hk
  dsimp only at hL
  generalize b.fm z0 z1 = f at *
  rw [hk] at hq
  simp only [ptOf, Prod.mk.injEq] at hq
  obtain ⟨hx, hψ, hz'⟩ := hq
  cases yq with
  | false =>
    simp only [Bool.false_eq_true, if_false] at hL
    split_ifs at hL with c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨⟨⟨⟨hl, o1⟩, o2⟩, -⟩, hn⟩ := c
    rw [Option.some.injEq] at hL
    subst hL
    obtain ⟨m1, m2⟩ := mem_sub_d hf.x1 hf.x2 d1 d2
    obtain ⟨q, j, r, a, hq, hj, r0, e, c0, c1⟩ := polar_cov ht (sub_dPt_ne hl hx') m1 m2 o1 o2 hn
    refine ⟨_, mem_polBoxes _ _ _ _ _ _ _ hq hj, Or.inl ⟨![r, a, u 2, u 3], c0, c1, i2, i3, ?_, r0, ?_⟩⟩
    · show (dPt d1 d2 + circ (r / 2 ^ 32) (Real.pi * (a / 2 ^ 32 + q / 2)), Real.pi * u 2 / 2 ^ 32, u 3 / 2 ^ 32) = (x, ψ, z)
      rw [← e, hψ, hz', add_sub_cancel]
    · obtain ⟨a1, a2⟩ := abs_le.1 i0
      obtain ⟨a3, a4⟩ := abs_le.1 i1
      unfold InR
      rw [← hx]; simp only [dPt, Prod.fst_sub, Prod.snd_sub]; push_cast
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | true =>
    simp only [if_true] at hL
    split_ifs at hL with c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨⟨⟨⟨hl, o1⟩, o2⟩, -⟩, hn⟩ := c
    rw [Option.some.injEq] at hL
    subst hL
    obtain ⟨m1, m2⟩ := mem_sub_d (p := x - circ z ψ) (hf.x1.sub hf.w1) (hf.x2.sub hf.w2) d1 d2
    have kx : InR x (b.c0 - b.h0) (b.c0 + b.h0) (b.c1 - b.h1) (b.c1 + b.h1) := by
      obtain ⟨a1, a2⟩ := abs_le.1 i0
      obtain ⟨a3, a4⟩ := abs_le.1 i1
      unfold InR
      rw [← hx]; push_cast
      refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [div_le_div_iff_of_pos_right (by positivity)]; rw [div_le_div_iff_of_pos_right (by positivity)];
        rw [div_le_div_iff_of_pos_right (by positivity)]; rw [div_le_div_iff_of_pos_right (by positivity)]] <;> linarith
    by_cases h0 : x - circ z ψ - dPt d1 d2 = 0
    · -- the point `x - w = d`: only with one corner
      have es : sg = true := by
        cases sg
        · exact (sub_dPt_ne hl (hp rfl) h0).elim
        · rfl
      obtain ⟨j, hj, hj'⟩ := ang_cov (a := 0) (by norm_num) hn
      refine ⟨_, mem_polBoxes _ _ _ _ _ _ _ (show 0 < 4 by norm_num) hj, Or.inr ⟨es, d1, d2, 0, _, _, _, _, ![0, 0 * 2 ^ 32, u 2, u 3], rfl, kx, rfl, rad_cov le_rfl (rad_nn _ _), hj', i2, i3, ?_⟩⟩
      show (circ (u 3 / 2 ^ 32) (Real.pi * u 2 / 2 ^ 32) + dPt d1 d2 + circ (0 / 2 ^ 32) (Real.pi * (0 * 2 ^ 32 / 2 ^ 32 + (0 : ℕ) / 2)), Real.pi * u 2 / 2 ^ 32, u 3 / 2 ^ 32) = (x, ψ, z)
      have c0 : ∀ α, circ (0 / 2 ^ 32) α = 0 := fun α => by unfold circ; ext <;> simp
      rw [c0, hψ, hz', add_zero]; congr 1
      rw [sub_sub, sub_eq_zero] at h0; exact h0.symm
    obtain ⟨q, j, r, a, hq, hj, r0, e, c0, c1⟩ := polar_cov ht h0 m1 m2 o1 o2 hn
    refine ⟨_, mem_polBoxes _ _ _ _ _ _ _ hq hj, Or.inl ⟨![r, a, u 2, u 3], c0, c1, i2, i3, ?_, r0, ?_⟩⟩
    · show (circ (u 3 / 2 ^ 32) (Real.pi * u 2 / 2 ^ 32) + dPt d1 d2 + circ (r / 2 ^ 32) (Real.pi * (a / 2 ^ 32 + q / 2)), Real.pi * u 2 / 2 ^ 32, u 3 / 2 ^ 32) = (x, ψ, z)
      rw [← e, hψ, hz']; congr 1; abel
    · exact kx

theorem coverW_cov (hC : OneB.Sm.CosOK) {z0 z1 : ℤ} (hz : z0 < z1) {b : Bv} {d1 d2 : I64 BB} {n : ℕ} {L : List Bv} (hL : coverW z0 z1 b d1 d2 n = some L)
    {x : PQ} {ψ z : ℝ} (hin : InBv b x ψ z) (hp : ¬ isLat (circ z ψ)) (hz0 : 0 < z) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ Real.pi / 6) : ∃ b' ∈ L, InBv b' x ψ z := by
  obtain ⟨t, ht, hf, -⟩ := fm_ok hC hz hin true
  obtain ⟨u, i0, i1, i2, i3, hq, -⟩ := hin
  unfold coverW at hL
  split at hL
  swap
  · cases hL
  rename_i hk
  dsimp only at hL
  generalize b.fm z0 z1 = f at *
  rw [hk] at hq
  simp only [ptOf, Prod.mk.injEq] at hq
  obtain ⟨hx, -, -⟩ := hq
  split_ifs at hL with c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨hl, o1⟩, o2⟩, -⟩, hn⟩ := c
  rw [Option.some.injEq] at hL
  subst hL
  have pp := Real.pi_pos
  have c0' : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have w0 : 0 < (circ z ψ).1 := mul_pos hz0 c0'
  have ez : √(nsq (circ z ψ)) = z := by rw [nsq_circ', Real.sqrt_sq hz0.le]
  have eψ : Real.arctan (√3 * (circ z ψ).2 / (circ z ψ).1) = ψ := by
    have s3 : (√3 : ℝ) ≠ 0 := by positivity
    have : √3 * (circ z ψ).2 / (circ z ψ).1 = Real.tan ψ := by rw [Real.tan_eq_sin_div_cos]; unfold circ; dsimp only; field_simp
    rw [this, Real.arctan_tan (by linarith) (by linarith)]
  obtain ⟨m1, m2⟩ := mem_sub_d hf.w1 hf.w2 d1 d2
  obtain ⟨q, j, r, a, hq, hj, r0, e, c0, c1⟩ := polar_cov ht (sub_dPt_ne hl hp) m1 m2 o1 o2 hn
  have ew : dPt d1 d2 + circ (r / 2 ^ 32) (Real.pi * (a / 2 ^ 32 + q / 2)) = circ z ψ := by rw [← e, add_sub_cancel]
  refine ⟨_, mem_polBoxesW _ _ _ _ _ _ _ hq hj, ![u 0, u 1, a, r], i0, i1, c1, c0, ?_, r0, ?_, ?_⟩
  · show ((u 0 / 2 ^ 32, u 1 / 2 ^ 32), Real.arctan (√3 * (dPt d1 d2 + circ (r / 2 ^ 32) (Real.pi * (a / 2 ^ 32 + q / 2))).2 / (dPt d1 d2 + circ (r / 2 ^ 32) (Real.pi * (a / 2 ^ 32 + q / 2))).1),
      √(nsq (dPt d1 d2 + circ (r / 2 ^ 32) (Real.pi * (a / 2 ^ 32 + q / 2))))) = (x, ψ, z)
    rw [ew, ez, eψ, hx]
  · show 0 < (dPt d1 d2 + circ (r / 2 ^ 32) (Real.pi * (a / 2 ^ 32 + q / 2))).1
    rw [ew]; exact w0
  · have r1 := range_64 ht m1 o1; have r2 := range_64 ht m2 o2
    exact ⟨r1.1, r1.2, r2.1, r2.2⟩

/-- **the recursion over boxes with polar covers** -/
theorem chkV_sound (hC : OneB.Sm.CosOK) {bp0 bp1 : Pp.BP} {F0 F1 : PQ → ℝ → ℝ} (h0 : PSpec bp0 F0) (h1 : PSpec bp1 F1)
    {z0 z1 : ℤ} (hz0p : 0 ≤ z0) (hz : z0 < z1) {single : Bool} {tol : Float} {sp : Bv → ℕ} {tr : Bv → I64 BB × I64 BB} {n d : ℕ} {b : Bv}
    (hb : chkV Pgen rules_gen p0_gen bp0 bp1 z0 z1 single tol sp tr n d b = true) {x : PQ} {ψ z : ℝ} (hin : InBv b x ψ z)
    (hz0 : (z0 : ℝ) / 2 ^ 28 ≤ z) (hz1 : z ≤ (z1 : ℝ) / 2 ^ 28) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ Real.pi / 6)
    (hx : ¬ isLat x) (hw : ¬ isLat (circ z ψ)) (hy : single = false → ¬ isLat (x - circ z ψ)) :
    Gs single x (circ z ψ) ≤ Bes.lin (z0 / 2 ^ 28) (z1 / 2 ^ 28) (F0 x ψ) (F1 x ψ) z := by
  have z0' : 0 < z := by
    have a : (0 : ℝ) ≤ z0 := by exact_mod_cast hz0p
    have b : 0 ≤ z := le_trans (by positivity) hz0
    refine lt_of_le_of_ne b fun e => hw ⟨0, 0, ?_⟩
    rw [← e]; ext <;> simp [circ, latPt]
  replace hin : InBs single b x ψ z := Or.inl hin
  induction d generalizing b with
  | zero => unfold chkV at hb; exact boxV_sound hC h0 h1 hz hb hin hz0 hz1 hψ0 hψ1
  | succ d ih =>
    unfold chkV at hb
    rcases Bool.or_eq_true_iff.1 hb with h | h
    · exact boxV_sound hC h0 h1 hz h hin hz0 hz1 hψ0 hψ1
    dsimp only at h
    split at h
    · have h := Bool.and_eq_true_iff.1 h
      rcases halvesS_cov (sp b) hin with i | i
      · exact ih h.1 i
      · exact ih h.2 i
    · split at h
      · rename_i L eL
        have key : ∃ b' ∈ L, InBs single b' x ψ z := by
          rcases hin with hin | ⟨-, d1, d2, q, r1, r2, r3, r4, u, hk, -⟩
          · split at eL
            · obtain ⟨b', hm, hi⟩ := coverW_cov hC hz eL hin hw z0' hψ0 hψ1
              exact ⟨b', hm, Or.inl hi⟩
            · exact cover_cov hC hz eL hin hx hy
          · exfalso
            split at eL
            · unfold coverW at eL; rw [hk] at eL; cases eL
            · unfold cover at eL; rw [hk] at eL; cases eL
        obtain ⟨b', hm, hi⟩ := key
        exact ih (List.all_eq_true.1 h b' hm) hi
      · cases h

end SigmaFifteen.FarR.Pair

#print axioms SigmaFifteen.FarR.Pair.chkV_sound
