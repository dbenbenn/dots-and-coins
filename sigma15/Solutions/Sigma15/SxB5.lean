import Solutions.Sigma15.SxB4
/-!
# Tests with machine integers: no arc
`noarc_core` is the last part of the proof of `Num.Ctx.noarc_pt`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open SigmaFourteen Pol Arcs
/-- the circle misses the closed disk, from the inequality between the exact polynomials -/
theorem Ctx.noarc_core {b : Box} {C : Cell} {idx : ℕ} {η : PQ} {x y : ℝ} {Px Py Pq : Pol} {rc rho : ℕ} {i j : ℤ} (H : Ctx b C idx η x y Px Py Pq rc rho i j) (hη : η ∈ Hex)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (α : ℝ) {E : ℕ} (hE : E = 2 * C.Rp * (b.eY + 4) + 2 * (C.rp * (b.eq + 1)) + 2 * C.rho * b.q2 + 1)
    (cond : (E : ℝ) < (nT rc rho ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) Px Py).ev x y (2 * p - 1) - (nQ rc rho Pq).ev x y (2 * p - 1) ∨
      (nT rc rho ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) Px Py).ev x y (2 * p - 1) + (nQ rc rho Pq).ev x y (2 * p - 1) < -E) : 0 < GG (C.rr p) α (ptL idx) η := by
  have hx := H.hx; have hy := H.hy
  have hz := two_sub_one hp
  have hE' : (E : ℝ) = 2 * C.Rp * (b.eY + 4) + 2 * (C.rp * (b.eq + 1)) + 2 * C.rho * b.q2 + 1 := by rw [hE]; push_cast; ring
  clear hE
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
namespace SigmaFifteen.Sx
open SigmaFifteen.Num SigmaFifteen.Num.Pol SigmaFourteen Arcs
open SigmaFifteen.Num.Rg (Yof)

theorem nz_eq {A : ℕ} (p : P10 A) (h : A ≤ W63) : (nz p : ℤ) = p.pol.n1 - |p.a.v| := by
  unfold nz; push_cast
  rw [abs_cast _ h, abs_cast _ h, abs_cast _ h, abs_cast _ h, abs_cast _ h, abs_cast _ h, abs_cast _ h, abs_cast _ h, abs_cast _ h]
  simp only [n1, s1, s2, P10.pol]; ring
/-- the test of one polynomial -/
theorem nz_ev {A : ℕ} (p : P10 A) (h : A ≤ W63) {e : ℕ} (ht : nz p + e < p.a.abs) {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    (0 < p.a.x → (e : ℝ) < p.pol.ev x y z) ∧ (p.a.x < 0 → p.pol.ev x y z < -e) := by
  have h1 : (nz p : ℤ) + e < p.a.abs := by exact_mod_cast ht
  rw [nz_eq p h, abs_cast _ h] at h1
  have h2 : ((p.pol.n1 - |p.a.v| + e : ℤ) : ℝ) < ((|p.a.v| : ℤ) : ℝ) := Int.cast_lt.2 h1
  have v : |p.pol.ev x y z - p.a.v| ≤ ((p.pol.n1 - |p.a.v| : ℤ) : ℝ) := by
    have a1 := lin_le hx hy hz p.pol; have a2 := quad_le hx hy hz p.pol
    have := abs_add_le (p.pol.lin x y z) (p.pol.quad x y z)
    have eb : |p.a.v| = |p.pol.b| := rfl
    rw [ev_eq, show (p.pol.b : ℝ) + p.pol.lin x y z + p.pol.quad x y z - p.a.v = p.pol.lin x y z + p.pol.quad x y z by simp only [P10.pol]; ring, n1, eb]
    push_cast; linarith
  have v' := abs_le.1 v
  push_cast at h2 v'
  constructor
  · intro hp
    have hp : (0 : ℤ) < p.a.v := Int64.lt_iff_toInt_lt.1 hp
    rw [abs_of_pos (Int.cast_pos.2 hp)] at h2 v'
    linarith
  · intro hp
    have hp : p.a.v < (0 : ℤ) := Int64.lt_iff_toInt_lt.1 hp
    rw [abs_of_neg (Int.cast_lt_zero.2 hp)] at h2 v'
    linarith

theorem q40_pol (q : P6) : (q40 q).pol = q.pol.smul (2 ^ 13) := by
  have e : (⟨8192, by decide⟩ : I 8192).v = 8192 := rfl
  simp only [P10.pol, q40, P6.pol, Pol.smul, I.v_wk, I.v_mul, I.v_zero, e, Pol.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
/-- `2 r q` -/
theorem Q_ev {C : Ce} {rc rho : ℤ} (hC : CeV C rc rho) (q : P6) {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |2 ^ 16 * ((q40 q).mulL 170000000000000 510000000000000 C.R).pol.ev x y z - (nQ rc rho q.pol).ev x y z| ≤ 22 * 2 ^ 16 := by
  have h := ev_diff hx hy hz (mulL_n1 170000000000000 510000000000000 (q40 q) C.R (by decide) (by decide))
  have e : (q40 q).pol.mul C.R.pol = (nQ rc rho q.pol).smul (2 ^ 12) := by
    rw [q40_pol, hC.R, nQ]
    generalize pR rc rho = R; generalize q.pol = P
    simp only [Pol.smul, Pol.mul, Pol.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring
  rw [e, ev_smul] at h
  push_cast at h
  have h := abs_le.1 h
  rw [abs_le]; constructor <;> linarith

/-- **No arc** -/
theorem specNoarc : SpecNoarc := by
  intro b B C c S idx D hb hB hC hc hi ha hD h η hη p hp α
  obtain ⟨x, y, hη⟩ := hη
  obtain ⟨Px, Py, Pq, rc, rho, i, j, H⟩ := ctxS hb hC hi ha
  have H := H η x y hη
  have hx := H.hx; have hy := H.hy; have hz := two_sub_one hp
  obtain ⟨b0, b1, b2, b3⟩ := Bx_of H.Yx H.Yy H.Q H.bdx H.bdy H.bdq hB
  obtain ⟨c0, cv⟩ := Ce_of H.hC H.rc1 hc
  obtain ⟨d1, d2, d3, -⟩ := Dk_of H.l hD
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * C.Rp * (b.eY + 4) + 2 * (C.rp * (b.eq + 1)) + 2 * C.rho * b.q2 + 1 := ⟨_, rfl⟩
  refine H.noarc_core (hb.pts η x y hη).2.2.2.2 hp α hE ?_
  have t := ev_diff hx hy hz (ts_n1 cv b1 b2 d1 d2 d3)
  have q := Q_ev cv B.Q hx hy hz
  rw [b3] at q
  unfold noarc at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, b0, c0] at h
  rw [← hE] at h
  have s := shr_ge E 16
  have es : E >>> 16 = E >>' 16 := rfl
  rw [es] at h
  push_cast at t
  have t := abs_le.1 t; have q := abs_le.1 q
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have k := (nz_ev _ (by decide) h2 hx hy hz).1 h1
    rw [pol_sub, ev_add, ev_neg] at k; push_cast at k
    generalize ((E >>' 16 : ℕ) : ℝ) = s' at *
    norm_num at t q s k ⊢
    linarith
  · right
    have k := (nz_ev _ (by decide) h2 hx hy hz).2 h1
    rw [pol_add, ev_add] at k; push_cast at k
    generalize ((E >>' 16 : ℕ) : ℝ) = s' at *
    norm_num at t q s k ⊢
    linarith
end SigmaFifteen.Sx
