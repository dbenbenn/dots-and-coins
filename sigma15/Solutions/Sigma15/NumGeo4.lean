import Solutions.Sigma15.NumGeo2
import Solutions.Sigma15.NumGeo3
/-!
# The data of a box, a cell, a lattice point and a table angle
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open SigmaFourteen Arcs Pol

theorem T160 : 2 ^ 28 ≤ 2 ^ 160 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
theorem lt_PM {k : ℕ} (h : k < 2 ^ 160) : k < PM := by
  rw [PM_eq]; exact h.trans_le (Nat.le_self_pow (by norm_num) _)
theorem rep_sub (m : ℕ) {k : ℕ} (h : k < 2 ^ 160) : Rep ((m +' neg k) %' PM) (cst ((m : ℤ) - k)) :=
  ((((Rq.cst m).add (Rep.neg ⟨lt_PM h, Rq.cst k⟩))).congr (by simp [cst, add, neg_def, sub_eq_add_neg])).mod

theorem Rep.congr {a : ℕ} {P Q : Pol} (h : Rep a P) (e : P = Q) : Rep a Q := e ▸ h

/-! ### The table -/
theorem trig {tab : ℕ} (ht : TabOK tab) (a : ℕ) : ∃ c s : ℤ, Rep (cosR (entry tab a)) (cst c) ∧ Rep (sinR (entry tab a)) (cst s) ∧ |c| ≤ 2 ^ 28 ∧ |s| ≤ 2 ^ 28 ∧
    |(c : ℝ) / 2 ^ 28 - Real.cos (tang a)| ≤ 1 / 2 ^ 28 ∧ |(s : ℝ) / 2 ^ 28 - Real.sin (tang a)| ≤ 1 / 2 ^ 28 := by
  have hN : 0 < NA := by norm_num [NA]
  have e : entry tab a = entry tab (a % NA) := by simp only [entry, mod', Nat.mod_mod]
  obtain ⟨h1, h2, h3, h4⟩ := ht (a % NA) (Nat.mod_lt _ hN)
  have ha : tang a = 2 * Real.pi * ((a % NA : ℕ) : ℝ) / NA + ((a / NA : ℕ) : ℝ) * (2 * Real.pi) := by
    have hN' : (NA : ℝ) ≠ 0 := by positivity
    have : (a : ℝ) = NA * ((a / NA : ℕ) : ℝ) + ((a % NA : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod a NA).symm
    rw [tang]; conv_lhs => rw [this]
    field_simp; ring
  rw [← e] at h1 h2 h3 h4
  have k : ∀ {m : ℕ} {v : ℝ}, |(m : ℝ) - 2 ^ 28 - 2 ^ 28 * v| ≤ 1 → |(((m : ℤ) - (268435456 : ℕ) : ℤ) : ℝ) / 2 ^ 28 - v| ≤ 1 / 2 ^ 28 := fun {m v} h => by
    rw [show (((m : ℤ) - (268435456 : ℕ) : ℤ) : ℝ) / 2 ^ 28 - v = ((m : ℝ) - 2 ^ 28 - 2 ^ 28 * v) / 2 ^ 28 by push_cast; ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 28)]
    gcongr
  refine ⟨_, _, rep_sub (entry tab a %' 1073741824) (by norm_num), rep_sub (entry tab a >>' 30) (by norm_num), ?_, ?_, ?_, ?_⟩
  · rw [mod', abs_le]; constructor <;> omega
  · rw [shr', abs_le]; constructor <;> omega
  · rw [ha, Real.cos_add_nat_mul_two_pi]; exact k h3
  · rw [ha, Real.sin_add_nat_mul_two_pi]; exact k (by rw [shr']; exact h4)

/-! ### Box, cell, lattice point -/
/-- everything known about the box, the cell `rc ± rho` and the lattice point `(2 i + j, √3 j)` -/
structure Ctx (b : Box) (C : Cell) (idx : ℕ) (η : PQ) (x y : ℝ) (Px Py Pq : Pol) (rc rho : ℕ) (i j : ℤ) : Prop where
  hC : C = mkCell rc rho
  rho1 : 1 ≤ rho
  rho2 : rho ≤ 2 ^ 27
  rc1 : rho + 1 ≤ rc
  rc2 : rc + rho ≤ 60 * 2 ^ 28
  Yx : Rep b.Yx Px
  Yy : Rep b.Yy Py
  NYx : Rep b.NYx (-Px)
  NYy : Rep b.NYy (-Py)
  Q : Rep b.Q Pq
  bdx : Px.Bd (2 ^ 29)
  bdy : Py.Bd (2 ^ 29)
  bdq : Pq.Bd (2 ^ 29)
  s1 : Px.s1 + Py.s1 ≤ b.a1
  s2 : Px.s2 + Py.s2 ≤ b.a2
  q2 : Pq.s2 ≤ b.q2
  hx : |x| ≤ 1
  hy : |y| ≤ 1
  ptY : ∀ z : ℝ, (η.1 - Px.ev x y z / 2 ^ 28) ^ 2 + (√3 * η.2 - Py.ev x y z / 2 ^ 28) ^ 2 ≤ ((b.eY : ℝ) / 2 ^ 28) ^ 2
  ptQ : ∀ z : ℝ, |√(nsq η) - Pq.ev x y z / 2 ^ 28| ≤ (b.eq : ℝ) / 2 ^ 28
  small : b.a1 ≤ 2 ^ 27 ∧ b.a2 ≤ 2 ^ 26 ∧ b.eY ≤ 2 ^ 24 ∧ b.q2 ≤ 2 ^ 26 ∧ b.eq ≤ 2 ^ 24
  l : ptL idx = (2 * (i : ℝ) + j, (j : ℝ))
  X : Rep (ptX idx) (cst ((2 * i + j) * 2 ^ 28))
  J : Rep (ptJ idx) (cst (j * S3))
  N : (ptN idx : ℤ) = (2 * i + j) ^ 2 + 3 * j ^ 2
  ann : (2 * (i : ℝ) + j) ^ 2 + (√3 * j) ^ 2 ≤ (((rc : ℝ) + rho) / 2 ^ 28 + 2.3095) ^ 2
  nq : η.1 ^ 2 + (√3 * η.2) ^ 2 ≤ 1.15471 ^ 2

theorem sq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem S3_near : |(S3 : ℝ) / 2 ^ 28 - √3| ≤ 1 / 2 ^ 28 := by
  have h := sq3
  have h0 := Real.sqrt_nonneg 3
  have h1 : (464943847 : ℝ) / 2 ^ 28 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : √3 ≤ (464943849 : ℝ) / 2 ^ 28 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [abs_le, S3]; constructor <;> norm_num at * <;> linarith

theorem pt_nsq {G : Reg} (hG : G.OK) {x y : ℝ} (hy : |y| ≤ 1) : nsq (G.pt x y) = (G.lo + G.hi) / 2 + (G.hi - G.lo) / 2 * y ∧ 1 ≤ nsq (G.pt x y) ∧ nsq (G.pt x y) ≤ G.hi := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  have := hG.lo; have := hG.lohi
  have a1 : G.lo ≤ (G.lo + G.hi) / 2 + (G.hi - G.lo) / 2 * y := by nlinarith
  have a2 : (G.lo + G.hi) / 2 + (G.hi - G.lo) / 2 * y ≤ G.hi := by nlinarith
  have e : nsq (G.pt x y) = (G.lo + G.hi) / 2 + (G.hi - G.lo) / 2 * y := by
    rw [Reg.pt, SectorAux.nsq_circ, Real.sq_sqrt (by linarith)]
  exact ⟨e, by linarith, by linarith⟩

/-- from a box and a set of triples (point, coordinates) -/
theorem ctx {b : Box} {C : Cell} {S : Set (PQ × ℝ × ℝ)} {idx : ℕ} (hpol : ∃ Px Py Pq : Pol, Rep b.Yx Px ∧ Rep b.Yy Py ∧ Rep b.NYx (-Px) ∧ Rep b.NYy (-Py) ∧ Rep b.Q Pq ∧
      Px.Bd (2 ^ 29) ∧ Py.Bd (2 ^ 29) ∧ Pq.Bd (2 ^ 29) ∧ Px.s1 + Py.s1 ≤ b.a1 ∧ Px.s2 + Py.s2 ≤ b.a2 ∧ Pq.s2 ≤ b.q2 ∧
      ∀ η x y, (η, x, y) ∈ S → ∀ z : ℝ,
        (η.1 - Px.ev x y z / 2 ^ 28) ^ 2 + (√3 * η.2 - Py.ev x y z / 2 ^ 28) ^ 2 ≤ ((b.eY : ℝ) / 2 ^ 28) ^ 2 ∧ |√(nsq η) - Pq.ev x y z / 2 ^ 28| ≤ (b.eq : ℝ) / 2 ^ 28)
    (hsm : b.a1 ≤ 2 ^ 27 ∧ b.a2 ≤ 2 ^ 26 ∧ b.eY ≤ 2 ^ 24 ∧ b.q2 ≤ 2 ^ 26 ∧ b.eq ≤ 2 ^ 24)
    (hpts : ∀ η x y, (η, x, y) ∈ S → |x| ≤ 1 ∧ |y| ≤ 1 ∧ nsq η ≤ 4 / 3) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) :
    ∃ Px Py Pq rc rho i j, ∀ η x y, (η, x, y) ∈ S → Ctx b C idx η x y Px Py Pq rc rho i j := by
  obtain ⟨Px, Py, Pq, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hpol
  obtain ⟨rc, rho, d1, d2, d3, d4, d5⟩ := hC.is
  have hdiv : idx / 128 < 128 := by omega
  have hN : (ptN idx : ℤ) = (2 * (ptI idx).1 + (ptI idx).2) ^ 2 + 3 * (ptI idx).2 ^ 2 := by
    have a1 := geo_adist_cast (2 *' (idx %' 128) +' idx /' 128) 192; have a2 := geo_adist_cast (idx /' 128) 64
    simp only [ptN, add', mul'] at a1 a2 ⊢; push_cast
    rw [a1, a2, abs_mul_abs_self, abs_mul_abs_self]; simp only [ptI, mod', div']; push_cast; ring
  refine ⟨Px, Py, Pq, rc, rho, (ptI idx).1, (ptI idx).2, fun η x y hη => ⟨d5, d1, d2, d3, d4, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, (hpts η x y hη).1, (hpts η x y hη).2.1,
    fun z => (c12 η x y hη z).1, fun z => (c12 η x y hη z).2, hsm, rfl, ?_, ?_, hN, ?_, ?_⟩⟩
  · rw [ptX]; refine Rep.congr (rep_sub ((2 *' (idx %' 128) +' idx /' 128) <<' 28) (k := 192 <<' 28) (by rw [shl']; norm_num)) (congrArg cst ?_)
    simp only [ptI, shl', mod', div', add', mul']; push_cast; ring
  · rw [ptJ]; refine Rep.congr (rep_sub ((idx /' 128) *' S3) (k := 64 *' S3) (by rw [mul', S3]; norm_num)) (congrArg cst ?_)
    simp only [ptI, div', mul']; push_cast; ring
  · have h := Nat.le_of_ble_eq_true ha
    rw [d5] at h; simp only [mkCell, shl', mul', add'] at h
    have h' : (ptN idx : ℝ) * 2 ^ 56 ≤ ((rc : ℝ) + rho + Q2) * (rc + rho + Q2) := by exact_mod_cast h
    have hN' : (ptN idx : ℝ) = (2 * ((ptI idx).1 : ℝ) + (ptI idx).2) ^ 2 + 3 * ((ptI idx).2 : ℝ) ^ 2 := by exact_mod_cast hN
    have hQ : (Q2 : ℝ) / 2 ^ 28 ≤ 2.3095 := by norm_num [Q2]
    have hQ0 : (0 : ℝ) ≤ Q2 := Nat.cast_nonneg _
    generalize (Q2 : ℝ) = q at *
    calc _ = (ptN idx : ℝ) := by rw [hN', mul_pow, sq3]
      _ ≤ (((rc : ℝ) + rho) / 2 ^ 28 + q / 2 ^ 28) ^ 2 := by
          rw [← add_div, div_pow, le_div_iff₀ (by norm_num)]; norm_num at h' ⊢; linarith
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 2
  · have h1 := (hpts η x y hη).2.2
    rw [mul_pow, sq3]; unfold nsq at h1; norm_num; linarith

theorem ctxG {b : Box} {C : Cell} {G : Reg} {idx : ℕ} (hb : b.OK G) (hG : G.OK) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ∃ Px Py Pq rc rho i j, Ctx b C idx (G.pt x y) x y Px Py Pq rc rho i j := by
  obtain ⟨Px, Py, Pq, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hb.pol
  obtain ⟨Px, Py, Pq, rc, rho, i, j, H⟩ := ctx (S := {t | |t.2.1| ≤ 1 ∧ |t.2.2| ≤ 1 ∧ t.1 = G.pt t.2.1 t.2.2})
    ⟨Px, Py, Pq, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, by rintro η x y ⟨h1, h2, h3⟩ z; dsimp only at h1 h2 h3; subst h3; exact c12 x y z h1 h2⟩ hb.small
    (by rintro η x y ⟨h1, h2, h3⟩; dsimp only at h1 h2 h3; subst h3; exact ⟨h1, h2, (pt_nsq hG h2).2.2.trans hG.hi.le⟩) hC hi ha
  exact ⟨Px, Py, Pq, rc, rho, i, j, H _ _ _ ⟨hx, hy, rfl⟩⟩

namespace Ctx
variable {b : Box} {C : Cell} {idx : ℕ} {η : PQ} {x y : ℝ} {Px Py Pq : Pol} {rc rho : ℕ} {i j : ℤ} (H : Ctx b C idx η x y Px Py Pq rc rho i j)
include H
theorem rp : C.rp = rc + rho := by rw [H.hC]; rfl
theorem crho : C.rho = rho := by rw [H.hC]; rfl
theorem rl : (C.rl : ℝ) = rc - rho := by
  have := H.rc1; rw [H.hC]; simp only [mkCell, sub']; rw [Nat.cast_sub (by omega)]
theorem Rp : C.Rp = rc + rho + 939524096 := by rw [H.hC]; rfl
theorem k0 : ∃ K : ℕ, (C.Rp : ℝ) / 2 ^ 28 ≤ K ∧ C.k0 = 8 * K * K + 4 * K * (K + 2) + 16 := by
  refine ⟨C.Rp / 2 ^ 28 + 1, ?_, ?_⟩
  · rw [div_le_iff₀ (by norm_num)]
    have := Nat.lt_div_mul_add (a := C.Rp) (b := 2 ^ 28) (by norm_num)
    have h : C.Rp ≤ (C.Rp / 2 ^ 28 + 1) * 2 ^ 28 := by rw [add_mul, one_mul]; exact this.le
    exact_mod_cast h
  · rw [H.Rp, H.hC]; simp only [mkCell, add', shr', mul']
theorem R : Rq C.R (pR rc rho) := by
  have e : ((rc + rho * 2 ^ 1600 : ℕ) : ℤ) = (pR rc rho).enc := by
    rw [enc_eq, pR, encT, show 2 ^ 1600 = (2 ^ 160) ^ 10 by rw [← pow_mul]]; push_cast; ring
  have e' : (mkCell rc rho).R = rc + rho * 2 ^ 1600 := by
    have : (mkCell rc rho).R = rc +' rho <<' 1600 := by simp only [mkCell]
    rw [this, add', shl']
  rw [H.hC, e']; unfold Rq; rw [e]
theorem R2 : Rq C.R2 (((pR rc rho).mul (pR rc rho)).smul (2 ^ 84)) := by
  have := (H.R.mul H.R).shl 84
  have e : (mkCell rc rho).R2 = ((mkCell rc rho).R *' (mkCell rc rho).R) <<' 84 := by simp only [mkCell]
  rw [H.hC] at this ⊢; rw [e]; exact this
theorem rr (p : ℝ) : C.rr p = ((rc : ℝ) + rho * (2 * p - 1)) / 2 ^ 28 := by
  unfold Cell.rr Cell.r0 Cell.r1; rw [H.rl, H.rp]; push_cast; ring
theorem rrg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : ((rc : ℝ) - rho) / 2 ^ 28 ≤ C.rr p ∧ C.rr p ≤ (rc + rho) / 2 ^ 28 ∧ 0 < ((rc : ℝ) - rho) / 2 ^ 28 := by
  have h1 : (rho : ℝ) + 1 ≤ rc := by exact_mod_cast H.rc1
  have h0 : (0 : ℝ) ≤ rho := by positivity
  rw [H.rr]
  refine ⟨?_, ?_, ?_⟩
  · gcongr; nlinarith [hp.1]
  · gcongr; nlinarith [hp.2]
  · exact div_pos (by linarith) (by norm_num)
/-- `|j|` -/
theorem jle : |(j : ℝ)| ≤ 0.5774 * (((rc : ℝ) + rho) / 2 ^ 28 + 2.3095) := by
  have := H.ann
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow √3, sq3] at this
  nlinarith [sq_nonneg (2 * (i : ℝ) + j), sq_nonneg (((rc : ℝ) + rho) / 2 ^ 28 + 2.3095)]
omit H in
theorem J2 : |((j * S3 : ℤ) : ℝ) / 2 ^ 28 - √3 * j| ≤ |(j : ℝ)| * (1 / 2 ^ 28) := by
  rw [show ((j * S3 : ℤ) : ℝ) / 2 ^ 28 - √3 * j = j * ((S3 : ℝ) / 2 ^ 28 - √3) by push_cast; ring, abs_mul]
  exact mul_le_mul_of_nonneg_left S3_near (abs_nonneg _)
theorem e16 : (b.eY : ℝ) / 2 ^ 28 ≤ 1 / 16 := by
  have h : (b.eY : ℝ) ≤ 2 ^ 24 := by exact_mod_cast H.small.2.2.1
  rw [div_le_iff₀ (by norm_num)]; linarith
section
variable (z : ℝ)
theorem ly : (2 * (i : ℝ) + j - η.1) ^ 2 + (√3 * j - √3 * η.2) ^ 2 ≤ (((rc : ℝ) + rho) / 2 ^ 28 + 3.46421) ^ 2 := by
  have := Model.UV.tri (by positivity) (by norm_num) H.ann (a' := -η.1) (b' := -(√3 * η.2)) (τ' := 1.15471) (by rw [neg_sq, neg_sq]; exact H.nq)
  refine le_of_eq_of_le ?_ (this.trans_eq ?_) <;> ring
theorem lY : (2 * (i : ℝ) + j - Px.ev x y z / 2 ^ 28) ^ 2 + (√3 * j - Py.ev x y z / 2 ^ 28) ^ 2 ≤ (((rc : ℝ) + rho) / 2 ^ 28 + 3.46421 + b.eY / 2 ^ 28) ^ 2 := by
  have := Model.UV.tri (by positivity) (by positivity) (H.ly) (H.ptY z)
  refine le_of_eq_of_le ?_ this; ring
theorem nY : (Px.ev x y z / 2 ^ 28) ^ 2 + (Py.ev x y z / 2 ^ 28) ^ 2 ≤ 1.22 ^ 2 := by
  have h := H.ptY z
  have := Model.UV.tri (by norm_num) (by positivity) (H.nq) (a' := Px.ev x y z / 2 ^ 28 - η.1) (b' := Py.ev x y z / 2 ^ 28 - √3 * η.2) (τ' := b.eY / 2 ^ 28)
    (by linarith [h, neg_sq (Px.ev x y z / 2 ^ 28 - η.1), sq_nonneg (0 : ℝ)])
  rw [add_sub_cancel, add_sub_cancel] at this
  refine this.trans ?_
  have := H.e16
  gcongr; linarith
end
theorem m_le : 1.4143 * (((rc : ℝ) + rho) / 2 ^ 28 + 3.46421 + b.eY / 2 ^ 28) + |(j : ℝ)| ≤ 2 * (((rc : ℝ) + rho) / 2 ^ 28 + 3.5) := by
  have := H.jle; have := H.e16; have : 0 ≤ ((rc : ℝ) + rho) / 2 ^ 28 := by positivity
  linarith

/-! ### Sizes -/
theorem size : |(2 * i + j) * 2 ^ 28| + Px.n1 + (|j * S3| + Py.n1) ≤ 133 * 2 ^ 28 ∧ |(2 * i + j) * 2 ^ 28| ≤ 63 * 2 ^ 28 ∧ |j * (S3 : ℤ)| ≤ 63 * 2 ^ 28 ∧ Px.n1 ≤ 2 ^ 30 ∧ Py.n1 ≤ 2 ^ 30 ∧ (ptN idx : ℤ) ≤ 3884 := by
  have hr : ((rc : ℝ) + rho) / 2 ^ 28 ≤ 60 := by
    have : (rc : ℝ) + rho ≤ 60 * 2 ^ 28 := by exact_mod_cast H.rc2
    rw [div_le_iff₀ (by norm_num)]; exact this
  have hr0 : 0 ≤ ((rc : ℝ) + rho) / 2 ^ 28 := by positivity
  have hj : |j| ≤ 35 := by
    have h : |(j : ℝ)| < 36 := by have := H.jle; linarith
    have : |j| < 36 := by exact_mod_cast h
    omega
  have hN : (2 * i + j) ^ 2 + 3 * j ^ 2 < 3884 := by
    have h := H.ann
    have : (((rc : ℝ) + rho) / 2 ^ 28 + 2.3095) ^ 2 ≤ (60 + 2.3095) ^ 2 := by gcongr
    rw [mul_pow, sq3] at h
    have : (2 * (i : ℝ) + j) ^ 2 + 3 * (j : ℝ) ^ 2 < 3884 := by norm_num at this ⊢; linarith
    exact_mod_cast this
  have hi : |2 * i + j| ≤ 62 := by
    have : |2 * i + j| < 63 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg j]) (by norm_num)
    omega
  have n : ∀ {P Q : Pol}, P.Bd (2 ^ 29) → P.s1 + Q.s1 ≤ b.a1 → P.s2 + Q.s2 ≤ b.a2 → P.n1 ≤ 2 ^ 30 := fun {P Q} h h1 h2 => by
    have := h.1; have := Q.s1_nonneg; have := Q.s2_nonneg; have := H.small.1; have := H.small.2.1; unfold n1; omega
  have hx := n H.bdx H.s1 H.s2; have hy := n (Q := Px) H.bdy (by linarith [H.s1]) (by linarith [H.s2])
  have e1 : |(2 * i + j) * 2 ^ 28| = |2 * i + j| * 2 ^ 28 := by rw [abs_mul]; norm_num
  have e2 : |j * (S3 : ℤ)| = |j| * 464943848 := by rw [abs_mul]; norm_num [S3]
  rw [e1, e2, H.N]
  refine ⟨?_, ?_, ?_, hx, hy, hN.le⟩ <;> norm_num at hx hy ⊢ <;> linarith
end Ctx
end SigmaFifteen.Num
