import Solutions.Sigma15.SxPTanQ
import Solutions.Sigma15.SxC4
import Solutions.Sigma15.SxB4
/-! # The tangent arc from plain coefficients is that of `Num.tan` -/
set_option autoImplicit false
namespace SigmaFifteen.Sx
open SigmaFifteen.Num SigmaFifteen.Num.Pol SigmaFourteen
section
variable {q : ℕ} {P : Pol} (h : Rq q P) (hP : P.n1 < 2 ^ 157)
theorem adist_na {a b : ℕ} {z : ℤ} (e : (a : ℤ) = z + b) : adist a b = z.natAbs := by
  have := geo_adist_cast a b; rw [e, add_sub_cancel_right, Int.abs_eq_natAbs] at this; exact_mod_cast this
include h hP
/-- sum of the absolute coefficients of degree 1 and 2 -/
theorem absS : absSum (bias q) - adist (lane (bias q) 0) c0 = P.x.natAbs + P.y.natAbs + P.z.natAbs + P.xx.natAbs + P.xy.natAbs + P.yy.natAbs + P.xz.natAbs + P.yz.natAbs + P.zz.natAbs := by
  have a := absSum_eq h hP; rw [adist_na (lane0 h hP)]; simp only [Pol.n1, Pol.s1, Pol.s2, Int.abs_eq_natAbs] at a; omega
theorem rngR_na : rngR (bias q) = 2 * (P.x.natAbs + P.y.natAbs + P.z.natAbs + P.xx.natAbs + P.xy.natAbs + P.yy.natAbs + P.xz.natAbs + P.yz.natAbs + P.zz.natAbs) - (P.xx.natAbs + P.yy.natAbs + P.zz.natAbs) := by
  have a := rngR_eq h hP; simp only [Pol.s1, Pol.s2, Int.abs_eq_natAbs] at a; omega
theorem rngC_na : adist (rngC (bias q)) (5 *' c0) = (2 * P.b + P.xx + P.yy + P.zz).natAbs :=
  adist_na (by rw [rngC_eq h hP]; rfl)
theorem rngC_lt (k : ℕ) : Nat.blt (rngC (bias q) + k) (5 *' c0) = decide (2 * P.b + P.xx + P.yy + P.zz + (k : ℤ) < 0) := by
  have a := rngC_eq h hP
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq, mul']; omega
end
theorem tanA_0 (b : Box) (C : Cell) (a z zU zV : ℕ) {cU cV : ℤ} (u1 : adist (rngC zU) (5 *' c0) = cU.natAbs) (u2 : ∀ k : ℕ, Nat.blt (rngC zU + k) (5 *' c0) = decide (cU + (k : ℤ) < 0))
    (v1 : adist (rngC zV) (5 *' c0) = cV.natAbs) (v2 : ∀ k : ℕ, Nat.blt (rngC zV + k) (5 *' c0) = decide (cV + (k : ℤ) < 0)) :
    Sx.tanA b C a z zU zV = tanA0 b C a (Num.absG z) cU (rngR zU) cV (rngR zV) (Sx.tanT z) := by
  have v0 := v2 0; rw [Nat.add_zero, Nat.cast_zero, add_zero] at v0
  unfold Sx.tanA tanA0
  dsimp only
  rw [u1, v1, v0]
  simp only [add', mul', sub', div', shl', shr'] at u2 ⊢
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, errG_eq, u2, Nat.reducePow, Nat.reduceMul, one_mul, K40, K96, K580, T37]
theorem tanT_0 {q : ℕ} {P : Pol} (h : Rq q P) (hP : P.n1 < 2 ^ 157) (eg gm lc dl w fc df : ℕ) (ok : Bool) : Sx.tanT (bias q) eg gm lc dl w fc df ok =
    tanT0 P.x.natAbs P.y.natAbs P.z.natAbs (K13 - (6 * P.b + 2 * P.xx + 2 * P.yy + 3 * P.zz)).toNat
      (P.x.natAbs + P.y.natAbs + P.z.natAbs + P.xx.natAbs + P.xy.natAbs + P.yy.natAbs + P.xz.natAbs + P.yz.natAbs + P.zz.natAbs) (decide (P.z < 0)) eg gm lc dl w fc df ok := by
  have l7 : (lane (bias q) 7 : ℤ) = P.x + c0 := by rw [lane_eq h hP 7 (by norm_num)]; exact lane_cast hP _ P.le_n1.2.1
  have l8 : (lane (bias q) 8 : ℤ) = P.y + c0 := by rw [lane_eq h hP 8 (by norm_num)]; exact lane_cast hP _ P.le_n1.2.2.1
  have l10 : (lane (bias q) 10 : ℤ) = P.z + c0 := by rw [lane_eq h hP 10 (by norm_num)]; exact lane_cast hP _ P.le_n1.2.2.2.1
  have l0 := lane0 h hP; have l14 := lane14 h hP; have l16 := lane16 h hP; have l20 := lane20 h hP
  have e0 : c0 = 2 ^ 158 := pow' 2 158
  have s6 : 26 *' c0 -' (6 *' lane (bias q) 0 +' 2 *' lane (bias q) 14 +' 2 *' lane (bias q) 16 +' 3 *' lane (bias q) 20) = (K13 - (6 * P.b + 2 * P.xx + 2 * P.yy + 3 * P.zz)).toNat := by
    simp only [add', mul', sub', K13]; omega
  have hz : Nat.blt (lane (bias q) 10) c0 = decide (P.z < 0) := by rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq]; omega
  unfold Sx.tanT tanT0
  dsimp only
  rw [s6, hz, adist_na l7, adist_na l8, adist_na l10]
  have ab := absS h hP
  simp only [add', mul', sub', div', shl', shr'] at ab ⊢
  rw [ab]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMul, one_mul, K13n, K6, T37, T44, e0]
theorem absG_c {q : ℕ} {P : Pol} (h : Rq q P) (hP : P.n1 < 2 ^ 157) : Num.absG (bias q) = ((2 * P.b + P.xx + P.yy + P.zz).natAbs +
    (2 * (P.x.natAbs + P.y.natAbs + P.z.natAbs + P.xx.natAbs + P.xy.natAbs + P.yy.natAbs + P.xz.natAbs + P.yz.natAbs + P.zz.natAbs) - (P.xx.natAbs + P.yy.natAbs + P.zz.natAbs))) >>> 113 + 1 := by
  unfold Num.absG; rw [rngC_na h hP, rngR_na h hP]; rfl
theorem v_co1 (c s : I B28) (a b : I BT) : co1 c s a b = c.v * a.v + s.v * b.v := by
  show (I.add (I.mul c a) (I.mul s b)).v = _; rw [I.v_add, I.v_mul, I.v_mul]
theorem v_co0 (c s : I B28) (X J : I BL) (a b : I BY) : co0 c s X J a b = c.v * (X.v - a.v) + s.v * (J.v - b.v) := by
  show (I.mul c (I.sub X a)).v + (I.mul s (I.sub J b)).v = _; rw [I.v_mul, I.v_mul, I.v_sub, I.v_sub]
theorem v_t1 (X J : I BL) (a b : I BT) : Sx.t1 X J a b = (X.v * a.v + J.v * b.v) * 2 ^ 28 := by
  show (I.add (I.mul X a) (I.mul J b)).v * 268435456 = _; rw [I.v_add, I.v_mul, I.v_mul]; norm_num
theorem v_t0 (X J : I BL) (a b : I BY) : Sx.t0 X J a b = (X.v * a.v + J.v * b.v) * 2 ^ 28 := by
  show ((I.mul X a).v + (I.mul J b).v) * 268435456 = _; rw [I.v_mul, I.v_mul]; norm_num
theorem iv_v {A : ℕ} (x : I A) : iv x = x.v := rfl
theorem na57 (x : ℤ) : na x * K57 = (x * 2 ^ 57).natAbs := by rw [Int.natAbs_mul]; rfl
set_option maxRecDepth 20000 in
theorem tab_v {tab : ℕ} (ht : TabOK tab) {a : ℕ} {c s : I B28} (h1 : (Tb.of tab).c[a % 3072]? = some c) (h2 : (Tb.of tab).s[a % 3072]? = some s) :
    Rep (cosR (entry tab a)) (cst c.v) ∧ Rep (sinR (entry tab a)) (cst s.v) := by
  have ha' : a % 3072 < 3072 := Nat.mod_lt _ (by norm_num)
  have hN : 0 < Num.NA := by norm_num [Num.NA]
  obtain ⟨g1, g2, -, -⟩ := ht (a % Num.NA) (Nat.mod_lt _ hN)
  have e : entry tab a = entry tab (a % Num.NA) := by unfold entry; rw [mod' a, mod' (a % Num.NA), Nat.mod_mod]
  have e1 : c.v = ((entry tab (a % Num.NA) % 1073741824 : ℕ) : ℤ) - (268435456 : ℕ) := by
    simp only [Tb.of, Array.getElem?_ofFn, dif_pos ha', Option.some.injEq] at h1
    rw [← h1]; exact cut_v (by decide) (by show (cosZ tab (a % Num.NA)).natAbs ≤ _; unfold cosZ B28; omega)
  have e2 : s.v = ((entry tab (a % Num.NA) / 1073741824 : ℕ) : ℤ) - (268435456 : ℕ) := by
    simp only [Tb.of, Array.getElem?_ofFn, dif_pos ha', Option.some.injEq] at h2
    rw [← h2]; exact cut_v (by decide) (by show (sinZ tab (a % Num.NA)).natAbs ≤ _; unfold sinZ B28; omega)
  rw [e, e1, e2]
  have k := rep_sub (entry tab (a % Num.NA) >>' 30) (k := 268435456) (by norm_num)
  refine ⟨rep_sub (entry tab (a % Num.NA) %' 1073741824) (by norm_num), ?_⟩
  rw [show entry tab (a % Num.NA) / 1073741824 = entry tab (a % Num.NA) >>' 30 by rw [shr', show (2 : ℕ) ^ 30 = 1073741824 by norm_num]]; exact k
theorem tanT_f {q : ℕ} {P : Pol} (h : Rq q P) (hP : P.n1 < 2 ^ 157) : Sx.tanT (bias q) = fun eg gm lc dl w fc df ok =>
    tanT0 P.x.natAbs P.y.natAbs P.z.natAbs (K13 - (6 * P.b + 2 * P.xx + 2 * P.yy + 3 * P.zz)).toNat
      (P.x.natAbs + P.y.natAbs + P.z.natAbs + P.xx.natAbs + P.xy.natAbs + P.yy.natAbs + P.xz.natAbs + P.yz.natAbs + P.zz.natAbs) (decide (P.z < 0)) eg gm lc dl w fc df ok := by
  funext eg gm lc dl w fc df ok; exact tanT_0 h hP eg gm lc dl w fc df ok
/-- `tan` for polynomials -/
theorem tan_pol {b : Box} {C : Cell} {a qG qU qV : ℕ} {G U V : Pol} (hG : Rq qG G) (hU : Rq qU U) (hV : Rq qV V) (nG : G.n1 < 2 ^ 157) (nU : U.n1 < 2 ^ 157) (nV : V.n1 < 2 ^ 157) :
    Sx.tanA b C a (bias qG) (bias qU) (bias qV) = tanA0 b C a (((2 * G.b + G.xx + G.yy + G.zz).natAbs +
      (2 * (G.x.natAbs + G.y.natAbs + G.z.natAbs + G.xx.natAbs + G.xy.natAbs + G.yy.natAbs + G.xz.natAbs + G.yz.natAbs + G.zz.natAbs) - (G.xx.natAbs + G.yy.natAbs + G.zz.natAbs))) >>> 113 + 1)
      (2 * U.b + U.xx + U.yy + U.zz) (2 * (U.x.natAbs + U.y.natAbs + U.z.natAbs + U.xx.natAbs + U.xy.natAbs + U.yy.natAbs + U.xz.natAbs + U.yz.natAbs + U.zz.natAbs) - (U.xx.natAbs + U.yy.natAbs + U.zz.natAbs))
      (2 * V.b + V.xx + V.yy + V.zz) (2 * (V.x.natAbs + V.y.natAbs + V.z.natAbs + V.xx.natAbs + V.xy.natAbs + V.yy.natAbs + V.xz.natAbs + V.yz.natAbs + V.zz.natAbs) - (V.xx.natAbs + V.yy.natAbs + V.zz.natAbs))
      fun eg gm lc dl w fc df ok => tanT0 G.x.natAbs G.y.natAbs G.z.natAbs (K13 - (6 * G.b + 2 * G.xx + 2 * G.yy + 3 * G.zz)).toNat
        (G.x.natAbs + G.y.natAbs + G.z.natAbs + G.xx.natAbs + G.xy.natAbs + G.yy.natAbs + G.xz.natAbs + G.yz.natAbs + G.zz.natAbs) (decide (G.z < 0)) eg gm lc dl w fc df ok := by
  rw [tanA_0 b C a (bias qG) (bias qU) (bias qV) (rngC_na hU nU) (rngC_lt hU nU) (rngC_na hV nV) (rngC_lt hV nV), absG_c hG nG, rngR_na hU nU, rngR_na hV nV, tanT_f hG nG]
theorem tanI_eq (b : Box) (C : Cell) (a : ℕ) {G U V : Pol} {gb gx gy gz g1 g2 g3 g4 g5 g6 ub ux uy u1 u2 u3 vb vx vy v1 v2 v3 : ℤ}
    (hG : G = ⟨gb * 2 ^ 57, gx * 2 ^ 57, gy * 2 ^ 57, gz * 2 ^ 57, g1 * 2 ^ 57, g2 * 2 ^ 57, g3 * 2 ^ 57, -(g4 * 2 ^ 57), -(g5 * 2 ^ 57), g6 * 2 ^ 57⟩)
    (hU : U = ⟨ub, -ux, -uy, 0, -u1, -u2, -u3, 0, 0, 0⟩) (hV : V = ⟨vb, -vx, -vy, 0, -v1, -v2, -v3, 0, 0, 0⟩) :
    tanI b C a gb gx gy gz g1 g2 g3 g4 g5 g6 ub ux uy u1 u2 u3 vb vx vy v1 v2 v3 = tanA0 b C a (((2 * G.b + G.xx + G.yy + G.zz).natAbs +
      (2 * (G.x.natAbs + G.y.natAbs + G.z.natAbs + G.xx.natAbs + G.xy.natAbs + G.yy.natAbs + G.xz.natAbs + G.yz.natAbs + G.zz.natAbs) - (G.xx.natAbs + G.yy.natAbs + G.zz.natAbs))) >>> 113 + 1)
      (2 * U.b + U.xx + U.yy + U.zz) (2 * (U.x.natAbs + U.y.natAbs + U.z.natAbs + U.xx.natAbs + U.xy.natAbs + U.yy.natAbs + U.xz.natAbs + U.yz.natAbs + U.zz.natAbs) - (U.xx.natAbs + U.yy.natAbs + U.zz.natAbs))
      (2 * V.b + V.xx + V.yy + V.zz) (2 * (V.x.natAbs + V.y.natAbs + V.z.natAbs + V.xx.natAbs + V.xy.natAbs + V.yy.natAbs + V.xz.natAbs + V.yz.natAbs + V.zz.natAbs) - (V.xx.natAbs + V.yy.natAbs + V.zz.natAbs))
      fun eg gm lc dl w fc df ok => tanT0 G.x.natAbs G.y.natAbs G.z.natAbs (K13 - (6 * G.b + 2 * G.xx + 2 * G.yy + 3 * G.zz)).toNat
        (G.x.natAbs + G.y.natAbs + G.z.natAbs + G.xx.natAbs + G.xy.natAbs + G.yy.natAbs + G.xz.natAbs + G.yz.natAbs + G.zz.natAbs) (decide (G.z < 0)) eg gm lc dl w fc df ok := by
  subst hG hU hV
  unfold tanI
  dsimp only
  simp only [Int.natAbs_neg, ← na57, Int.natAbs_zero, add_zero]
  have k : ((K57 : ℕ) : ℤ) = 2 ^ 57 := by norm_num [K57]
  have e1 : 2 * (gb * 2 ^ 57) + g1 * 2 ^ 57 + g3 * 2 ^ 57 + g6 * 2 ^ 57 = (2 * gb + g1 + g3 + g6) * 2 ^ 57 := by ring
  have e2 : 6 * (gb * 2 ^ 57) + 2 * (g1 * 2 ^ 57) + 2 * (g3 * 2 ^ 57) + 3 * (g6 * 2 ^ 57) = (6 * gb + 2 * g1 + 2 * g3 + 3 * g6) * 2 ^ 57 := by ring
  have e3 : decide (gz * 2 ^ 57 < 0) = decide (gz < 0) := by congr 1; exact propext (by omega)
  have e4 : na gx * K57 + na gy * K57 + na gz * K57 + na g1 * K57 + na g2 * K57 + na g3 * K57 + na g4 * K57 + na g5 * K57 + na g6 * K57 =
    na gx * K57 + na gy * K57 + na gz * K57 + (na g1 + na g3 + na g6) * K57 + (na g2 + na g4 + na g5) * K57 := by ring
  have e5 : na g1 * K57 + na g3 * K57 + na g6 * K57 = (na g1 + na g3 + na g6) * K57 := by ring
  rw [e1, ← na57, e2, e3, e4, e5, k]
  simp only [na, sub_eq_add_neg]
set_option maxHeartbeats 1000000 in
/-- **the same tangent arc** -/
theorem tanC_eq {tab : ℕ} {b : Box} {B : Bx} {C : Cell} {cc : Ce} {S : Set (PQ × ℝ × ℝ)} {idx : ℕ} {D : Dk} (hS : S.Nonempty) (ht : TabOK tab) (hb : b.OKS S) (hB : Bx.of b = some B) (hC : C.OK)
    (hc : Ce.of C = some cc) (hi : idx < 16384) (ha : annIn C idx = true) (hD : Dk.of idx = some D) {a : ℕ} {c s : I B28} (h1 : (Tb.of tab).c[a % 3072]? = some c) (h2 : (Tb.of tab).s[a % 3072]? = some s) :
    tanC cc B D c s a = Sx.tan tab b C idx a := by
  obtain ⟨Px, Py, Pq, rc, rho, i, j, H⟩ := ctxS hb hC hi ha
  obtain ⟨⟨η, x, y⟩, hη⟩ := hS
  have H := H η x y hη
  obtain ⟨t1, t2⟩ := tab_v ht h1 h2
  obtain ⟨m1, m2, -, -⟩ := trig' ht h1 h2
  obtain ⟨b0, b1, b2, -⟩ := Bx_of H.Yx H.Yy H.Q H.bdx H.bdy H.bdq hB
  obtain ⟨d1, d2, -, d4⟩ := Dk_of H.l hD
  obtain ⟨c0, c1⟩ := Ce_of H.hC H.rc1 hc
  have r1 : cc.R.a.v = rc := congrArg Pol.b c1.R
  have r2 : cc.R.z.v = rho := congrArg Pol.z c1.R
  have hG := gP0_rep (N := ptN idx) H.Yx H.Yy H.NYx H.NYy H.X H.J t1 t2 H.R H.R2
  have hU := gU_rep H.NYx H.NYy H.X H.J t1 t2
  have hV := gV_rep H.NYx H.NYy H.X H.J t1 t2
  have nG := H.n1_G m1 m2 (Θ := cst 0) (t := 0) (by simp [n1, s1, s2, cst]) (by norm_num)
  have nV := H.n1_V m1 m2
  have nU : (pU ((2 * i + j) * 2 ^ 28) (j * S3) c.v s.v B.X.pol B.Y.pol).n1 < 2 ^ 157 := by rw [b1, b2]; exact (pU_n1 (by norm_num) m1 m2 H.size.1).trans_lt (by norm_num)
  rw [b1, b2] at nU
  have e : Sx.tan tab b C idx a = Sx.tanA b C a (bias (gP0 b C (ptX idx) (ptJ idx) (ptN idx) (cosR (entry tab a)) (sinR (entry tab a)))) (bias (gU b (ptX idx) (ptJ idx) (cosR (entry tab a)) (sinR (entry tab a))))
    (bias (gV b (ptX idx) (ptJ idx) (cosR (entry tab a)) (sinR (entry tab a)))) := rfl
  rw [e, tan_pol hG hU hV nG nU nV, pG, pW_zero]
  subst b1 b2
  rw [show tanC cc B D c s a = _ from rfl]
  refine c0 ▸ b0 ▸ tanI_eq _ _ a ?_ ?_ ?_
  · simp only [pU, pT, pR, cst, Pol.mul, Pol.add, Pol.smul, neg_def, P6.pol, ← d1, ← d2, ← d4, v_t1, v_t0, v_co1, v_co0, iv_v, r1, r2, Pol.mk.injEq, K83]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · simp only [pU, cst, Pol.mul, Pol.add, neg_def, P6.pol, ← d1, ← d2, v_co1, v_co0, Pol.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · simp only [pV, cst, Pol.mul, Pol.add, neg_def, P6.pol, ← d1, ← d2, v_co1, v_co0, I.v_neg, Pol.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
#print axioms tanC_eq
end SigmaFifteen.Sx
