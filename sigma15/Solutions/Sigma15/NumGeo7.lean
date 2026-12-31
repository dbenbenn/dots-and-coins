import Solutions.Sigma15.NumGeo6
/-!
# A circle that misses the disk
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open SigmaFourteen Pol Arcs

variable {b : Box} {C : Cell} {G : Reg} {idx : ℕ}
theorem two_sub_one {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : |2 * p - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hp.1, hp.2]

/-- a circle that keeps away from the disk: `R² - q² - r² = |l|² - 2 y·l - r²` -/
theorem miss {r q R A B c s : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hR : 0 ≤ R) (hRq : q ≤ R) (hcs : c ^ 2 + s ^ 2 = 1) (hAB : A ^ 2 + B ^ 2 = R ^ 2)
    (h : 2 * r * q < R ^ 2 - q ^ 2 - r ^ 2 ∨ R ^ 2 - q ^ 2 - r ^ 2 < -(2 * r * q)) : 0 < r ^ 2 + R ^ 2 - q ^ 2 + 2 * r * (c * A + s * B) := by
  have k := (abs_le.1 (cs2 (by norm_num) hR (show c ^ 2 + s ^ 2 ≤ 1 ^ 2 by rw [hcs]; norm_num) hAB.le)).1
  have k2 : 2 * r * -(1 * R) ≤ 2 * r * (c * A + s * B) := mul_le_mul_of_nonneg_left k (by linarith)
  suffices h : q ^ 2 < (r - R) ^ 2 by linarith [sub_sq r R]
  rcases h with h | h
  · have : r + q < R := lt_of_pow_lt_pow_left₀ 2 hR (by linarith [add_sq r q])
    rw [show (r - R) ^ 2 = (R - r) ^ 2 by ring]
    exact pow_lt_pow_left₀ (by linarith) hq (by norm_num)
  · have h' : R ^ 2 < (r - q) ^ 2 := by linarith [sub_sq r q]
    have : q < r := by
      by_contra hc
      have h1 : (q - r) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h2 : q ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hq hRq 2
      linarith [show (q - r) ^ 2 = (r - q) ^ 2 by ring]
    have : R < r - q := lt_of_pow_lt_pow_left₀ 2 (by linarith) h'
    exact pow_lt_pow_left₀ (by linarith) hq (by norm_num)

theorem pt_mem_Hex (hG : G.OK) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : G.pt x y ∈ Hex := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  obtain ⟨e, -, n2⟩ := pt_nsq hG (x := x) hy
  have := hG.h0; have := hG.h01; have := hG.h1
  have u0 : G.u₀ ≤ (G.u₀ + G.u₁) / 2 + (G.u₁ - G.u₀) / 2 * x := by nlinarith
  have u1 : (G.u₀ + G.u₁) / 2 + (G.u₁ - G.u₀) / 2 * x ≤ G.u₁ := by nlinarith
  have pi0 := Real.pi_pos
  have pos : 0 ≤ (G.lo + G.hi) / 2 + (G.hi - G.lo) / 2 * y := by rw [← e]; unfold nsq; positivity
  rw [e] at n2
  unfold Reg.pt
  rw [SectorAux.circ_mem_Hex_iff (Real.sqrt_nonneg _) (by linarith) (by linarith)]
  have c0 : 0 ≤ Real.cos ((G.u₀ + G.u₁) / 2 + (G.u₁ - G.u₀) / 2 * x) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have c1 : Real.cos ((G.u₀ + G.u₁) / 2 + (G.u₁ - G.u₀) / 2 * x) ≤ Real.cos G.u₀ := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) u0
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [mul_pow, Real.sq_sqrt pos, one_pow]
  have hi0 : 0 ≤ G.hi := by linarith
  calc _ ≤ G.hi * Real.cos G.u₀ ^ 2 := by gcongr
    _ ≤ 1 := hG.full

/-- the polynomials of `noarc`: `|l|² - 2 y·l - r²` and `2 r q` at scale `2 ^ 56` -/
def nT (rc rho X J N : ℤ) (Px Py : Pol) : Pol :=
  ((cst N).smul (2 ^ 56)).add (-(((pR rc rho).mul (pR rc rho)).add ((((cst X).mul Px).add ((cst J).mul Py)).smul (2 ^ 1))))
def nQ (rc rho : ℤ) (Pq : Pol) : Pol := ((pR rc rho).mul Pq).smul (2 : ℕ)
theorem nT_ev (rc rho X J N : ℤ) (Px Py : Pol) (x y z : ℝ) : (nT rc rho X J N Px Py).ev x y z = 2 ^ 56 * N - (rc + rho * z) ^ 2 - 2 * (X * Px.ev x y z + J * Py.ev x y z) := by
  simp only [nT, cst_mul, ev_add, ev_smul, ev_cst, ev_neg, ev_mul, pR_ev, dr_lin _ _ _ (pR_s2 rc rho) (pR_s2 rc rho)]; push_cast; ring

/-- the test: `e` against the ranges -/
theorem noarc_cond {T Q E : ℕ} {PT PQ' : Pol} (rT : Rep T PT) (rQ : Rep Q PQ') (n1' : PT.n1 ≤ 2 ^ 80) (n2' : PQ'.n1 ≤ 2 ^ 80)
    (h : (Nat.blt (absSum (bias (T +' neg Q)) -' adist (lane (bias (T +' neg Q)) 0) c0 +' E) (lane (bias (T +' neg Q)) 0 -' c0) ||
      Nat.blt (absSum (bias (T +' Q)) -' adist (lane (bias (T +' Q)) 0) c0 +' E) (c0 -' lane (bias (T +' Q)) 0)) = true)
    {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) : (E : ℝ) < PT.ev x y z - PQ'.ev x y z ∨ PT.ev x y z + PQ'.ev x y z < -E := by
  have r1 := rT.q.add rQ.neg; have r2 := rT.q.add rQ.q
  have m1 : (PT.add (-PQ')).n1 < 2 ^ 157 := by have := n1_add PT (-PQ'); rw [n1_neg] at this; norm_num at *; linarith
  have m2 : (PT.add PQ').n1 < 2 ^ 157 := by have := n1_add PT PQ'; norm_num at *; linarith
  have vb : ∀ P : Pol, |P.ev x y z - P.b| ≤ ((P.n1 - |P.b| : ℤ) : ℝ) := fun P => by
    have a1 := lin_le hx hy hz P; have a2 := quad_le hx hy hz P
    have := abs_add_le (P.lin x y z) (P.quad x y z)
    rw [ev_eq, show (P.b : ℝ) + P.lin x y z + P.quad x y z - P.b = P.lin x y z + P.quad x y z by ring, n1]
    push_cast; linarith
  have ad : ∀ {a : ℕ} {P : Pol}, Rq a P → P.n1 < 2 ^ 157 → (adist (lane (bias a) 0) c0 : ℤ) = |P.b| := fun ra na => by rw [geo_adist_cast, lane0 ra na, add_sub_cancel_right]
  rcases Bool.or_eq_true_iff.1 h with h | h
  · left
    have h := Nat.blt_eq.mp h
    have a1 := absSum_eq r1 m1; have a2 := ad r1 m1; have a3 := lane0 r1 m1; have a4 := (PT.add (-PQ')).le_n1.1
    have : (PT.add (-PQ')).n1 - |(PT.add (-PQ')).b| + E < (PT.add (-PQ')).b := by
      simp only [add', sub'] at h a1 a2 a3 ⊢
      generalize c0 = c at *
      omega
    have q : (((PT.add (-PQ')).n1 - |(PT.add (-PQ')).b| : ℤ) : ℝ) + E < (PT.add (-PQ')).b := by exact_mod_cast this
    have := abs_le.1 (vb (PT.add (-PQ')))
    rw [ev_add, ev_neg] at this
    linarith
  · right
    have h := Nat.blt_eq.mp h
    have a1 := absSum_eq r2 m2; have a2 := ad r2 m2; have a3 := lane0 r2 m2; have a4 := (PT.add PQ').le_n1.1
    have : (PT.add PQ').n1 - |(PT.add PQ').b| + E < -(PT.add PQ').b := by
      simp only [add', sub'] at h a1 a2 a3 ⊢
      generalize c0 = c at *
      omega
    have q : (((PT.add PQ').n1 - |(PT.add PQ').b| : ℤ) : ℝ) + E < -(PT.add PQ').b := by exact_mod_cast this
    have := abs_le.1 (vb (PT.add PQ'))
    rw [ev_add] at this
    linarith

/-- The circle misses the closed disk. -/
theorem Ctx.noarc_pt {η : PQ} {x y : ℝ} {Px Py Pq : Pol} {rc rho : ℕ} {i j : ℤ} (H : Ctx b C idx η x y Px Py Pq rc rho i j) (hη : η ∈ Hex) (h : noarc b C idx = true)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (α : ℝ) : 0 < GG (C.rr p) α (ptL idx) η := by
  have hx := H.hx; have hy := H.hy
  have hz := two_sub_one hp
  have rT : Rep ((ptN idx <<' 56 +' neg ((C.R *' C.R +' (ptX idx *' b.Yx +' ptJ idx *' b.Yy) <<' 1) %' PM)) %' PM) (nT rc rho ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) Px Py) :=
    (((Rq.cst (ptN idx)).shl 56).add ((H.R.mul H.R).add (((H.X.q.mul H.Yx.q).add (H.J.q.mul H.Yy.q)).shl 1)).mod.neg).mod
  have rQ : Rep ((2 *' (C.R *' b.Q)) %' PM) (nQ rc rho Pq) := ((H.R.mul H.Q.q).nsmul 2).mod
  -- sizes
  obtain ⟨-, s2, s3, s4, s5, s6⟩ := H.size
  have hR' : (pR rc rho).n1 ≤ 60 * 2 ^ 28 := by
    rw [n1, pR_s1, pR_s2, add_zero]; show |(rc : ℤ)| + |(rho : ℤ)| ≤ _
    rw [Nat.abs_cast, Nat.abs_cast]; exact_mod_cast H.rc2
  have hQn : Pq.n1 ≤ 10 * 2 ^ 29 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := H.bdq
    unfold n1 Pol.s1 Pol.s2; linarith
  have hnT : (nT rc rho ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) Px Py).n1 ≤ 2 ^ 80 := by
    rw [nT, cst_mul, cst_mul]
    refine (n1_add _ _).trans ?_
    rw [n1_neg, n1_smul, n1_cst, Nat.abs_cast]
    have a1 := n1_add ((pR rc rho).mul (pR rc rho)) (((Px.smul ((2 * i + j) * 2 ^ 28)).add (Py.smul (j * S3))).smul (2 ^ 1))
    have a2 := (n1_mul (pR rc rho) (pR rc rho)).trans (mul_le_mul hR' hR' (n1_nonneg _) (by norm_num))
    have a3 := n1_add (Px.smul ((2 * i + j) * 2 ^ 28)) (Py.smul (j * S3))
    rw [n1_smul] at a1; rw [n1_smul, n1_smul] at a3
    have a4 := mul_le_mul s2 s4 (n1_nonneg _) (by norm_num); have a5 := mul_le_mul s3 s5 (n1_nonneg _) (by norm_num)
    generalize |j * (S3 : ℤ)| * Py.n1 = m1 at *
    generalize |(2 * i + j) * 2 ^ 28| * Px.n1 = m2 at *
    generalize (((Px.smul ((2 * i + j) * 2 ^ 28)).add (Py.smul (j * S3)))).n1 = m3 at *
    norm_num at a1 a2 a3 a4 a5 ⊢; linarith
  have hnQ : (nQ rc rho Pq).n1 ≤ 2 ^ 80 := by
    rw [nQ, n1_smul]
    have := (n1_mul (pR rc rho) Pq).trans (mul_le_mul hR' hQn (n1_nonneg _) (by norm_num))
    norm_num at this ⊢; linarith
  -- values
  obtain ⟨E, hE⟩ : ∃ E, E = (2 *' C.Rp *' (b.eY +' 4)) +' 2 *' (C.rp *' (b.eq +' 1)) +' 2 *' C.rho *' b.q2 +' 1 := ⟨_, rfl⟩
  have hE' : (E : ℝ) = 2 * C.Rp * (b.eY + 4) + 2 * (C.rp * (b.eq + 1)) + 2 * C.rho * b.q2 + 1 := by rw [hE]; simp only [add', mul']; push_cast; ring
  unfold noarc at h
  have cond := noarc_cond (E := E) rT rQ hnT hnQ (by rw [hE]; exact h) hx hy hz
  clear h rT rQ hnT hnQ hE
  -- in the plane
  obtain ⟨g1, g2, g3⟩ := H.rrg hp
  have hrr := H.rr p
  generalize 2 * p - 1 = z at *
  generalize C.rr p = r at *
  have hrz : (rc : ℝ) + rho * z = r * 2 ^ 28 := by rw [hrr]; ring
  have hrp' : (C.rp : ℝ) / 2 ^ 28 = (rc + rho) / 2 ^ 28 := by rw [H.rp]; push_cast; ring
  have hRp : (C.Rp : ℝ) / 2 ^ 28 = (rc + rho) / 2 ^ 28 + 3.5 := by rw [H.Rp]; push_cast; norm_num [add_div]
  have jle := H.jle
  have ann := H.ann
  obtain ⟨rp, hrp⟩ : ∃ rp : ℝ, rp = (rc + rho) / 2 ^ 28 := ⟨_, rfl⟩
  rw [← hrp] at hrp' hRp jle ann g2
  have rp0 : 0 ≤ rp := by linarith
  obtain ⟨y₁, hy₁⟩ : ∃ t, t = η.1 := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ t, t = √3 * η.2 := ⟨_, rfl⟩
  obtain ⟨l₁, hl₁⟩ : ∃ t, t = 2 * (i : ℝ) + j := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ t, t = √3 * (j : ℝ) := ⟨_, rfl⟩
  obtain ⟨Y₁, hY₁⟩ : ∃ t, t = Px.ev x y z / 2 ^ 28 := ⟨_, rfl⟩
  obtain ⟨Y₂, hY₂⟩ : ∃ t, t = Py.ev x y z / 2 ^ 28 := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ t, t = ((j * S3 : ℤ) : ℝ) / 2 ^ 28 := ⟨_, rfl⟩
  have hN : ((ptN idx : ℤ) : ℝ) = l₁ ^ 2 + l₂ ^ 2 := by rw [H.N, hl₁, hl₂, mul_pow, sq3]; push_cast; ring
  have eT : (nT rc rho ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) Px Py).ev x y z / 2 ^ 56 = l₁ ^ 2 + l₂ ^ 2 - r ^ 2 - 2 * (l₁ * Y₁ + L₂ * Y₂) := by
    rw [nT_ev, hN, Int.cast_natCast, Int.cast_natCast, hrz, hY₁, hY₂, hL₂, hl₁]; push_cast; ring
  have dq : |(nQ rc rho Pq).ev x y z / 2 ^ 56 - 2 * r * (Pq.ev x y z / 2 ^ 28)| ≤ 2 * ((rho : ℝ) / 2 ^ 28) * (b.q2 / 2 ^ 28) := by
    have a1 := dr_le hx hy hz (pR rc rho) Pq
    rw [pR_s1, pR_s2, Nat.abs_cast, Int.cast_zero, zero_mul, zero_mul, add_zero, add_zero, Int.cast_natCast] at a1
    have a2 : (Pq.s2 : ℝ) ≤ b.q2 := by exact_mod_cast H.q2
    have a3 : (rho : ℝ) * Pq.s2 ≤ rho * b.q2 := mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg _)
    have e : (nQ rc rho Pq).ev x y z / 2 ^ 56 - 2 * r * (Pq.ev x y z / 2 ^ 28) = -(2 * (pR rc rho).dr Pq x y z / 2 ^ 56) := by
      rw [nQ, ev_smul, ev_mul, pR_ev]; push_cast; rw [hrz]; ring
    rw [e, abs_neg, abs_div, abs_mul, abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 56), div_le_iff₀ (by norm_num)]
    have := a1.trans a3
    calc _ ≤ 2 * ((rho : ℝ) * b.q2) := by linarith
      _ = _ := by ring
  have hq := H.ptQ z
  have nY := H.nY z
  have dy := H.ptY z
  have far := Disks.center_far hη (ptI idx)
  have hnq : nsq η = y₁ ^ 2 + y₂ ^ 2 := by rw [hy₂, hy₁, mul_pow, sq3]; rfl
  have hR2 : nsq (η - latPt (ptI idx).1 (ptI idx).2) = (l₁ - y₁) ^ 2 + (l₂ - y₂) ^ 2 := by
    have e : latPt (ptI idx).1 (ptI idx).2 = (2 * (i : ℝ) + j, (j : ℝ)) := H.l
    rw [e]; simp only [nsq, Prod.fst_sub, Prod.snd_sub]
    rw [hl₁, hl₂, hy₁, hy₂, ← mul_sub, mul_pow, sq3]; ring
  have j2 := Ctx.J2 (j := j)
  rw [hR2, hnq] at far
  rw [hnq] at hq
  rw [GG_eq, H.l]
  simp only
  rw [← hy₁, ← hy₂] at dy ⊢
  rw [← hl₁, ← hl₂] at ann ⊢
  rw [← hY₁, ← hY₂] at dy nY
  rw [← hL₂, ← hl₂] at j2
  obtain ⟨q, hqd⟩ : ∃ q, q = √(y₁ ^ 2 + y₂ ^ 2) := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hqd]; positivity
  have q2 : q ^ 2 = y₁ ^ 2 + y₂ ^ 2 := by rw [hqd, Real.sq_sqrt (by positivity)]
  rw [← hqd] at hq
  have r0 : 0 < r := by linarith
  have dq2 : |2 * r * (q - Pq.ev x y z / 2 ^ 28)| ≤ 2 * rp * (b.eq / 2 ^ 28) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * r)]
    exact mul_le_mul (by linarith) hq (abs_nonneg _) (by linarith)
  have eY0 : 0 ≤ (b.eY : ℝ) / 2 ^ 28 := by positivity
  have ld : |l₁ * (Y₁ - y₁) + l₂ * (Y₂ - y₂)| ≤ (rp + 2.3095) * (b.eY / 2 ^ 28) :=
    cs2 (by linarith) eY0 ann (by rw [show (Y₁ - y₁) ^ 2 + (Y₂ - y₂) ^ 2 = (y₁ - Y₁) ^ 2 + (y₂ - Y₂) ^ 2 by ring]; exact dy)
  have hY2 : |Y₂| ≤ 1.22 := abs_le_of_sq_le_sq (by linarith [sq_nonneg Y₁]) (by norm_num)
  have lj : |(L₂ - l₂) * Y₂| ≤ 0.5774 * (rp + 2.3095) * (1 / 2 ^ 28) * 1.22 := by
    rw [abs_mul]
    exact mul_le_mul (j2.trans (mul_le_mul_of_nonneg_right jle (by norm_num))) hY2 (abs_nonneg _) (by positivity)
  -- the budget
  have hEs : (E : ℝ) / 2 ^ 56 = 2 * (rp + 3.5) * (b.eY / 2 ^ 28 + 4 / 2 ^ 28) + 2 * rp * (b.eq / 2 ^ 28 + 1 / 2 ^ 28) + 2 * (rho / 2 ^ 28) * (b.q2 / 2 ^ 28) + 1 / 2 ^ 56 := by
    rw [hE', ← hRp, ← hrp', H.crho]; ring
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = l₁ ^ 2 + l₂ ^ 2 - 2 * (l₁ * y₁ + l₂ * y₂) - r ^ 2 := ⟨_, rfl⟩
  have eτ : τ = (nT rc rho ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) Px Py).ev x y z / 2 ^ 56 + 2 * (l₁ * (Y₁ - y₁) + l₂ * (Y₂ - y₂)) + 2 * ((L₂ - l₂) * Y₂) := by rw [eT, hτ]; ring
  have slack : 2 * ((rp + 2.3095) * ((b.eY : ℝ) / 2 ^ 28)) + 2 * (0.5774 * (rp + 2.3095) * (1 / 2 ^ 28) * 1.22) ≤ 2 * (rp + 3.5) * (b.eY / 2 ^ 28 + 4 / 2 ^ 28) := by
    have : (rp + 2.3095) * ((b.eY : ℝ) / 2 ^ 28) ≤ (rp + 3.5) * (b.eY / 2 ^ 28) := mul_le_mul_of_nonneg_right (by linarith) eY0
    generalize (b.eY : ℝ) / 2 ^ 28 = e at *
    norm_num at this ⊢; linarith
  have u0 : (0 : ℝ) ≤ 2 * rp * (1 / 2 ^ 28) := by positivity
  have b1 := abs_le.1 ld; have b2 := abs_le.1 lj; have b3 := abs_le.1 dq; have b4 := abs_le.1 dq2
  have key : 2 * r * q < τ ∨ τ < -(2 * r * q) := by
    rcases cond with c | c
    · left
      have c' := div_lt_div_of_pos_right c (by norm_num : (0 : ℝ) < 2 ^ 56)
      rw [sub_div, hEs] at c'
      linarith
    · right
      have c' := div_lt_div_of_pos_right c (by norm_num : (0 : ℝ) < 2 ^ 56)
      rw [add_div, neg_div, hEs] at c'
      linarith
  have R2 : √((l₁ - y₁) ^ 2 + (l₂ - y₂) ^ 2) ^ 2 = (l₁ - y₁) ^ 2 + (l₂ - y₂) ^ 2 := Real.sq_sqrt (by positivity)
  have eR : √((l₁ - y₁) ^ 2 + (l₂ - y₂) ^ 2) ^ 2 - q ^ 2 - r ^ 2 = τ := by rw [R2, q2, hτ]; ring
  have := miss r0 q0 (Real.sqrt_nonneg _) (Real.le_sqrt_of_sq_le (by rw [q2]; exact far)) (Real.cos_sq_add_sin_sq α) R2.symm (by rw [eR]; exact key)
  refine this.trans_eq ?_
  rw [q2, R2]; simp only [gg]; ring
end SigmaFifteen.Num
