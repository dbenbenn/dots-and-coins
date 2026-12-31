import Solutions.Sigma15.SxB2
/-!
# Tests with machine integers: numbers, cells, lattice points, the table
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num SigmaFifteen.Num.Pol

theorem errA_eq (b : Box) (C : Cell) (t : ℕ) : errA b C t = Num.errA b C t := rfl
theorem errG_eq (b : Box) (C : Cell) (t g : ℕ) : errG b C t g = Num.errG b C t g := rfl
theorem errN_eq (b : Box) (C : Cell) (N t g : ℕ) : errN b C N t g = Num.errN b C N t g := by
  have e : ∀ q : ℕ, q +' 2 *' C.rp +' C.rho = q + 2 * C.rp + C.rho := fun _ => rfl
  have e2 : ∀ k : ℕ, Num.errA b C t +' Num.up (b.eY *' k) = errA b C t + up (b.eY * k) := fun _ => rfl
  unfold errN Num.errN
  simp only [errG_eq, e, e2]
  by_cases h : N ≤ 4
  · rw [if_pos h, show Nat.ble N 4 = true from Nat.ble_eq_true_of_le h, cond_true]
    have h0 : (cond (Nat.beq N 0) 0 1073741824 : ℕ) = if N = 0 then 0 else 1073741824 := by
      by_cases h : N = 0
      · subst h; rfl
      · rw [if_neg h, show Nat.beq N 0 = false from Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e), cond_false]
    rw [h0]
    by_cases hk : (if N = 0 then 0 else 1073741824) + 2 * C.rp + C.rho ≤ 1879048192
    · rw [if_pos hk, show Nat.ble _ 1879048192 = true from Nat.ble_eq_true_of_le hk, cond_true]
    · rw [if_neg hk, show Nat.ble _ 1879048192 = false from Bool.eq_false_iff.2 fun e => hk (Nat.le_of_ble_eq_true e), cond_false]
  · rw [if_neg h, show Nat.ble N 4 = false from Bool.eq_false_iff.2 fun e => h (Nat.le_of_ble_eq_true e), cond_false]
theorem devK_eq (rl Rp tot v e : ℕ) : devK rl Rp tot v e = Num.devK rl Rp tot v e := by
  obtain ⟨d0, hd0⟩ : ∃ d0, d0 = (tot <<' 28) /' ((2 *' rl *' v) >>' 28 +' 1) +' 1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (2 *' rl *' (v -' ((Rp *' (2 *' d0)) >>' 28 +' 1))) >>' 28 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (tot <<' 28) /' w +' 1 := ⟨_, rfl⟩
  have e0 : Num.devK rl Rp tot v e = cond (Nat.ble d (2 *' d0) && Nat.ble 1 w) (d *' 4096 +' e) 0 := by rw [hd, hw, hd0]; rfl
  have e1 : devK rl Rp tot v e = if w = 0 then 0 else if d ≤ 2 * d0 then d * 4096 + e else 0 := by rw [hd, hw, hd0]; rfl
  rw [e0, e1]
  by_cases h : w = 0
  · rw [if_pos h, h, show Nat.ble 1 0 = false from rfl, Bool.and_false, cond_false]
  · rw [if_neg h, show Nat.ble 1 w = true from Nat.ble_eq_true_of_le (by omega), Bool.and_true]
    by_cases h' : d ≤ 2 * d0
    · rw [if_pos h', show Nat.ble d (2 *' d0) = true from Nat.ble_eq_true_of_le h']; rfl
    · rw [if_neg h', show Nat.ble d (2 *' d0) = false from Bool.eq_false_iff.2 fun e => h' (Nat.le_of_ble_eq_true e)]; rfl

/-! ### Absolute values -/
theorem abs_cast {A : ℕ} (a : I A) (h : A ≤ W63) : (a.abs : ℤ) = |a.v| := by rw [I.abs_eq a h, Int.natCast_natAbs]
/-- **The bound of a polynomial**, with room for the rounding -/
theorem absG_ge' (p : P10 BG) {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) : (|p.pol.ev x y z| + 8192) / 2 ^ 40 ≤ (absG p : ℝ) / 2 ^ 28 := by
  have r := ev_range hx hy hz p.pol
  have hG : BG ≤ W63 := by decide
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (I.add (I.add (I.add p.a p.a) p.xx) (I.add p.yy p.zz)).abs + (p.x.abs + p.y.abs + p.z.abs + p.xy.abs + p.xz.abs + p.yz.abs) * 2 + p.xx.abs + p.yy.abs + p.zz.abs := ⟨_, rfl⟩
  have e : absG p = M >>' 13 + 6 := by rw [hM]; rfl
  have hM' : (M : ℤ) = |p.a.v + p.a.v + p.xx.v + (p.yy.v + p.zz.v)| + (|p.x.v| + |p.y.v| + |p.z.v| + |p.xy.v| + |p.xz.v| + |p.yz.v|) * 2 + |p.xx.v| + |p.yy.v| + |p.zz.v| := by
    rw [hM]; push_cast
    rw [abs_cast _ (by decide), abs_cast _ hG, abs_cast _ hG, abs_cast _ hG, abs_cast _ hG, abs_cast _ hG, abs_cast _ hG, abs_cast _ hG, abs_cast _ hG, abs_cast _ hG]
    simp only [I.v_add]
  have hM2 : (M : ℝ) = |2 * (p.pol.b : ℝ) + p.pol.xx + p.pol.yy + p.pol.zz| + (2 * (p.pol.s1 + p.pol.s2) - (|(p.pol.xx : ℝ)| + |(p.pol.yy : ℝ)| + |(p.pol.zz : ℝ)|)) := by
    have := congrArg (Int.cast (R := ℝ)) hM'
    rw [Int.cast_natCast] at this
    rw [this]; simp only [P10.pol, s1, s2]; push_cast
    rw [show (p.a.v : ℝ) + p.a.v + p.xx.v + (p.yy.v + p.zz.v) = 2 * p.a.v + p.xx.v + p.yy.v + p.zz.v by ring]; ring
  have k : |2 * p.pol.ev x y z| ≤ M := by
    rw [hM2]
    have := abs_add_le (2 * p.pol.ev x y z - (2 * p.pol.b + p.pol.xx + p.pol.yy + p.pol.zz)) (2 * p.pol.b + p.pol.xx + p.pol.yy + p.pol.zz)
    rw [sub_add_cancel] at this; push_cast at r; linarith
  rw [abs_mul, abs_two] at k
  have q := shr_ge M 13
  rw [e, Nat.cast_add]
  generalize ((M >>' 13 : ℕ) : ℝ) = q' at *
  norm_num at q ⊢; linarith

/-! ### Conversions -/
theorem Ce_of {C : Cell} {c : Ce} {rc rho : ℕ} (hC : C = mkCell rc rho) (h : rho + 1 ≤ rc) (e : Ce.of C = some c) : c.C = C ∧ CeV c rc rho := by
  have h1 : ((C.rl : ℕ) : ℤ) = rc - rho := by rw [hC]; simp only [mkCell, sub']; omega
  have h2 : C.rho = rho := by rw [hC]; rfl
  unfold Ce.of at e
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, h1, h2, sub_add_cancel] at e
  obtain ⟨x0, e0, x1, e1, x2, e2, x3, e3, x4, e4, rfl⟩ := e
  refine ⟨rfl, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [L4.pol, pR, I.of?_v e0, I.of?_v e1, I.v_zero]
  · rw [I.of?_v e2]; norm_num
  · rw [I.of?_v e3]; norm_num
  · rw [I.of?_v e4]; norm_num
theorem Dk_of {idx : ℕ} {D : Dk} {i j : ℤ} (hl : ptL idx = (2 * (i : ℝ) + j, (j : ℝ))) (e : Dk.of idx = some D) :
    D.X.v = (2 * i + j) * 2 ^ 28 ∧ D.J.v = j * S3 ∧ D.N.v = (ptN idx : ℤ) * 2 ^ 40 ∧ D.n = ptN idx := by
  have hl' : ((2 * ((ptI idx).1 : ℝ) + (ptI idx).2, ((ptI idx).2 : ℝ)) : ℝ × ℝ) = (2 * (i : ℝ) + j, (j : ℝ)) := hl
  obtain ⟨a1, a2⟩ := Prod.mk.inj hl'
  have b2 : (ptI idx).2 = j := by exact_mod_cast a2
  have b1 : (ptI idx).1 = i := by rw [a2] at a1; have : ((ptI idx).1 : ℝ) = i := by linarith
                                  exact_mod_cast this
  unfold Dk.of at e
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨x0, e0, x1, e1, x2, e2, rfl⟩ := e
  subst b1 b2
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [I.of?_v e0]; norm_num [ptI]
  · rw [I.of?_v e1]; rfl
  · rw [I.of?_v e2]; norm_num
theorem Bx_of {b : Box} {B : Bx} {Px Py Pq : Pol} (hx : Rep b.Yx Px) (hy : Rep b.Yy Py) (hq : Rep b.Q Pq) (bx : Px.Bd (2 ^ 29)) (by' : Py.Bd (2 ^ 29)) (bq : Pq.Bd (2 ^ 29))
    (e : Bx.of b = some B) : B.b = b ∧ B.X.pol = Px ∧ B.Y.pol = Py ∧ B.Q.pol = Pq := by
  unfold Bx.of at e
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨x0, e0, x1, e1, x2, e2, rfl⟩ := e
  exact ⟨rfl, P6_of hx.q (bd_n1 bx) e0, P6_of hy.q (bd_n1 by') e1, P6_of hq.q (bd_n1 bq) e2⟩

theorem cut_v {B : ℕ} {z : ℤ} (hB : B ≤ W63) (h : z.natAbs ≤ B) : (I.cut B (Int64.ofInt z)).v = z := by
  have e := I.of_h h hB
  unfold I.cut; rw [dif_pos (by rw [e]; exact h)]; exact e
/-- the table -/
theorem trig' {tab : ℕ} (ht : TabOK tab) {a : ℕ} {co si : I B28} (h1 : (Tb.of tab).c[a % 3072]? = some co) (h2 : (Tb.of tab).s[a % 3072]? = some si) :
    |co.v| ≤ 2 ^ 28 ∧ |si.v| ≤ 2 ^ 28 ∧ |(co.v : ℝ) / 2 ^ 28 - Real.cos (tang a)| ≤ 1 / 2 ^ 28 ∧ |(si.v : ℝ) / 2 ^ 28 - Real.sin (tang a)| ≤ 1 / 2 ^ 28 := by
  have ha' : a % 3072 < 3072 := Nat.mod_lt _ (by norm_num)
  have hN : 0 < Num.NA := by norm_num [Num.NA]
  obtain ⟨g1, g2, g3, g4⟩ := ht (a % Num.NA) (Nat.mod_lt _ hN)
  have e1 : co.v = ((entry tab (a % Num.NA) % 1073741824 : ℕ) : ℤ) - 268435456 := by
    simp only [Tb.of, Array.getElem?_ofFn, dif_pos ha', Option.some.injEq] at h1
    rw [← h1]; exact cut_v (by decide) (by show (cosZ tab (a % Num.NA)).natAbs ≤ _; unfold cosZ B28; omega)
  have e2 : si.v = ((entry tab (a % Num.NA) / 1073741824 : ℕ) : ℤ) - 268435456 := by
    simp only [Tb.of, Array.getElem?_ofFn, dif_pos ha', Option.some.injEq] at h2
    rw [← h2]; exact cut_v (by decide) (by show (sinZ tab (a % Num.NA)).natAbs ≤ _; unfold sinZ B28; omega)
  have ha : tang a = 2 * Real.pi * ((a % Num.NA : ℕ) : ℝ) / Num.NA + ((a / Num.NA : ℕ) : ℝ) * (2 * Real.pi) := by
    have hN' : (Num.NA : ℝ) ≠ 0 := by positivity
    have : (a : ℝ) = Num.NA * ((a / Num.NA : ℕ) : ℝ) + ((a % Num.NA : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod a Num.NA).symm
    rw [tang]; conv_lhs => rw [this]
    field_simp; ring
  have k : ∀ {m : ℕ} {v : ℝ}, |(m : ℝ) - 2 ^ 28 - 2 ^ 28 * v| ≤ 1 → |(((m : ℤ) - 268435456 : ℤ) : ℝ) / 2 ^ 28 - v| ≤ 1 / 2 ^ 28 := fun {m v} h => by
    rw [show (((m : ℤ) - 268435456 : ℤ) : ℝ) / 2 ^ 28 - v = ((m : ℝ) - 2 ^ 28 - 2 ^ 28 * v) / 2 ^ 28 by push_cast; ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 28)]
    gcongr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, abs_le]; constructor <;> omega
  · rw [e2, abs_le]; constructor <;> omega
  · rw [e1, ha, Real.cos_add_nat_mul_two_pi]; exact k g3
  · rw [e2, ha, Real.sin_add_nat_mul_two_pi]; exact k g4
end SigmaFifteen.Sx
