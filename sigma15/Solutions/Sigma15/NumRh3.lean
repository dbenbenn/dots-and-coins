import Solutions.Sigma15.NumRh2
import Solutions.Sigma15.NumRg7
/-!
# The integer checker, better units: one step of the second pass
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num.Rg
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs
attribute [local irreducible] STEP TU ucrude uend endP Num.utan Num.ugap endOK
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {S : Set (PQ × ℝ × ℝ)} {φ : Ω → ℝ × ℝ}
variable {C : Cell} {F : Fmt} {Y : Set PQ}

/-! ### Tests -/
/-- `pair2` with the tests and the four gaps as variables -/
def pair2F (ua ub sla sha ela eha slb shb elb ehb : ℕ) (c1 c1' c2 c2' rr : Bool) (G1 G2 G3 G4 : Acc → Acc) (cr : Acc → Acc) (s : PS) : PS :=
    (fun ok => cond (c1 || c1' || c2 || c2')
      (cond (c1 && c1' && !c2 && !c2')
        ⟨ok && Nat.ble sha slb && Nat.ble eha elb && (rr || Nat.ble shb ela), (fun A => cond (Nat.ble shb ela) A (G1 A)) (cond (Nat.beq ub 0) (cond (Nat.beq ua 0) s.A (s.A.turn true)) (s.A.turn false)), s.nc +' 1⟩
        (cond (c2 && c2' && !c1 && !c1')
          ⟨ok && Nat.ble shb sla && Nat.ble ehb ela && (rr || Nat.ble sha elb), (fun A => cond (Nat.ble sha elb) A (G2 A)) (cond (Nat.beq ua 0) (cond (Nat.beq ub 0) s.A (s.A.turn true)) (s.A.turn false)), s.nc +' 1⟩
          (cond (c1 && c2' && !c1' && !c2) ⟨ok && Nat.ble shb sla && Nat.ble eha elb, s.A, s.nc +' 1⟩
            ⟨ok && (c1' && c2 && !c1 && !c2') && Nat.ble sha slb && Nat.ble ehb ela, s.A, s.nc +' 1⟩)))
      (cond (Nat.ble eha slb || Nat.ble ehb sla) ⟨ok, s.A, s.nc⟩
        (cond (rr && Nat.ble sha slb && Nat.ble eha elb) ⟨ok, G3 s.A, s.nc⟩
          (cond (rr && Nat.ble shb sla && Nat.ble ehb ela) ⟨ok, G4 s.A, s.nc⟩ ⟨ok, cr s.A, s.nc⟩))))
    (s.ok && Nat.blt ehb (sla +' TU) && Nat.blt eha (slb +' TU))

theorem pair2_eq (F : Fmt) (d ha hb ea eb ua ub : ℕ) (s : PS) : pair2 F d ha hb ea eb ua ub s =
    pair2F ua ub (gsl ea + ua) (gsh ea + ua) (gel ea + ua) (geh ea + ua) (gsl eb + ub) (gsh eb + ub) (gel eb + ub) (geh eb + ub)
      (Nat.beq (gfE ea) (d + 1)) (Nat.beq (gfS eb) (d + 4)) (Nat.beq (gfE eb) (d + 4)) (Nat.beq (gfS ea) (d + 1)) (Nat.beq (rf ea 223 1) 1 && Nat.beq (rf eb 223 1) 1)
      (Num.ugap F true (rf ha 174 125) (rf hb 49 125) (gel ea + ua) (geh ea + ua) (gsl eb + ub) (gsh eb + ub) ua ub)
      (Num.ugap F true (rf hb 174 125) (rf ha 49 125) (gel eb + ub) (geh eb + ub) (gsl ea + ua) (gsh ea + ua) ub ua)
      (Num.ugap F true (rf hb 49 125) (rf ha 174 125) (gsl eb + ub) (gsh eb + ub) (gel ea + ua) (geh ea + ua) ub ua)
      (Num.ugap F true (rf ha 49 125) (rf hb 174 125) (gsl ea + ua) (gsh ea + ua) (gel eb + ub) (geh eb + ub) ua ub)
      (ucrude F true (nmax (gsl ea + ua) (gsl eb + ub)) (nmax (gsh ea + ua) (gsh eb + ub)) (nmin (gel ea + ua) (gel eb + ub)) (nmin (geh ea + ua) (geh eb + ub))) s := rfl

theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hc; rw [Nat.ble_eq_true_of_le (not_lt.1 hc)] at h; exact absurd h (by simp)

theorem pair2F_out {ua ub sla sha ela eha slb shb elb ehb : ℕ} {c1 c1' c2 c2' rr : Bool} {G1 G2 G3 G4 cr : Acc → Acc} {s s' : PS}
    (hs : s' = pair2F ua ub sla sha ela eha slb shb elb ehb c1 c1' c2 c2' rr G1 G2 G3 G4 cr s) (h : s'.ok = true) :
    s.ok = true ∧ ehb < sla + TU ∧ eha < slb + TU ∧
      ((c1 = true ∧ c1' = true ∧ c2 = false ∧ c2' = false ∧ sha ≤ slb ∧ eha ≤ elb ∧ s'.nc = s.nc + 1 ∧
          ((shb ≤ ela ∧ s'.A = cond (Nat.beq ub 0) (cond (Nat.beq ua 0) s.A (s.A.turn true)) (s.A.turn false)) ∨
            (rr = true ∧ s'.A = G1 (cond (Nat.beq ub 0) (cond (Nat.beq ua 0) s.A (s.A.turn true)) (s.A.turn false))))) ∨
       (c1 = false ∧ c1' = false ∧ c2 = true ∧ c2' = true ∧ shb ≤ sla ∧ ehb ≤ ela ∧ s'.nc = s.nc + 1 ∧
          ((sha ≤ elb ∧ s'.A = cond (Nat.beq ua 0) (cond (Nat.beq ub 0) s.A (s.A.turn true)) (s.A.turn false)) ∨
            (rr = true ∧ s'.A = G2 (cond (Nat.beq ua 0) (cond (Nat.beq ub 0) s.A (s.A.turn true)) (s.A.turn false))))) ∨
       (c1 = true ∧ c1' = false ∧ c2 = false ∧ c2' = true ∧ shb ≤ sla ∧ eha ≤ elb ∧ s'.nc = s.nc + 1 ∧ s'.A = s.A) ∨
       (c1 = false ∧ c1' = true ∧ c2 = true ∧ c2' = false ∧ sha ≤ slb ∧ ehb ≤ ela ∧ s'.nc = s.nc + 1 ∧ s'.A = s.A) ∨
       (c1 = false ∧ c1' = false ∧ c2 = false ∧ c2' = false ∧ s'.nc = s.nc ∧ (((eha ≤ slb ∨ ehb ≤ sla) ∧ s'.A = s.A) ∨ (rr = true ∧ sha ≤ slb ∧ eha ≤ elb ∧ s'.A = G3 s.A) ∨
          (rr = true ∧ shb ≤ sla ∧ ehb ≤ ela ∧ s'.A = G4 s.A) ∨ (slb < eha ∧ sla < ehb ∧ s'.A = cr s.A)))) := by
  obtain ⟨ok, hok⟩ : ∃ ok, ok = (s.ok && Nat.blt ehb (sla +' TU) && Nat.blt eha (slb +' TU)) := ⟨_, rfl⟩
  have hk : ok = true → s.ok = true ∧ ehb < sla + TU ∧ eha < slb + TU := by
    intro h; rw [hok] at h; simp only [Bool.and_eq_true, blt_iff, add'] at h; exact ⟨h.1.1, h.1.2, h.2⟩
  unfold pair2F at hs; beta_reduce at hs; rw [← hok] at hs
  generalize cond (Nat.beq ub 0) (cond (Nat.beq ua 0) s.A (s.A.turn true)) (s.A.turn false) = Y at *
  generalize cond (Nat.beq ua 0) (cond (Nat.beq ub 0) s.A (s.A.turn true)) (s.A.turn false) = Z at *
  clear hok
  have hs1 := congrArg PS.ok hs; have hs2 := congrArg PS.A hs; have hs3 := congrArg PS.nc hs
  rw [h] at hs1; clear hs h
  have gap : ∀ {A X : Acc} {G : Acc → Acc} {a b : ℕ}, (rr || Nat.ble a b) = true → X = cond (Nat.ble a b) A (G A) → (a ≤ b ∧ X = A) ∨ (rr = true ∧ X = G A) := by
    intro A X G a b h1 h2
    cases hz : Nat.ble a b
    · rw [hz] at h1 h2; rw [Bool.or_false] at h1; exact Or.inr ⟨h1, h2⟩
    · rw [hz] at h2; exact Or.inl ⟨Nat.le_of_ble_eq_true hz, h2⟩
  cases c1 <;> cases c1' <;> cases c2 <;> cases c2' <;>
    simp only [Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.not_true, Bool.not_false, cond_true, cond_false, add'] at hs1 hs2 hs3 <;>
    first
    | (exfalso; simp at hs1; done)
    | skip
  · cases hz : (Nat.ble eha slb || Nat.ble ehb sla)
    · rw [hz] at hs1 hs2 hs3
      rw [Bool.or_eq_false_iff] at hz
      have z1 := ble_false hz.1; have z2 := ble_false hz.2
      cases h3 : (rr && Nat.ble sha slb && Nat.ble eha elb)
      · rw [h3] at hs1 hs2 hs3
        cases h4 : (rr && Nat.ble shb sla && Nat.ble ehb ela)
        · rw [h4] at hs1 hs2 hs3
          obtain ⟨k1, k2, k3⟩ := hk hs1.symm
          exact ⟨k1, k2, k3, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, hs3, Or.inr (Or.inr (Or.inr ⟨z1, z2, hs2⟩))⟩)))⟩
        · rw [h4] at hs1 hs2 hs3
          simp only [Bool.and_eq_true, Nat.ble_eq] at h4
          obtain ⟨k1, k2, k3⟩ := hk hs1.symm
          exact ⟨k1, k2, k3, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, hs3, Or.inr (Or.inr (Or.inl ⟨h4.1.1, h4.1.2, h4.2, hs2⟩))⟩)))⟩
      · rw [h3] at hs1 hs2 hs3
        simp only [Bool.and_eq_true, Nat.ble_eq] at h3
        obtain ⟨k1, k2, k3⟩ := hk hs1.symm
        exact ⟨k1, k2, k3, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, hs3, Or.inr (Or.inl ⟨h3.1.1, h3.1.2, h3.2, hs2⟩)⟩)))⟩
    · rw [hz] at hs1 hs2 hs3
      simp only [Bool.or_eq_true, Nat.ble_eq] at hz
      obtain ⟨k1, k2, k3⟩ := hk hs1.symm
      exact ⟨k1, k2, k3, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, hs3, Or.inl ⟨hz, hs2⟩⟩)))⟩
  · have hs1 := hs1.symm
    rw [Bool.and_eq_true] at hs1
    obtain ⟨hs1, l3⟩ := hs1
    simp only [Bool.and_eq_true, Nat.ble_eq] at hs1
    obtain ⟨⟨o, l1⟩, l2⟩ := hs1
    obtain ⟨k1, k2, k3⟩ := hk o
    exact ⟨k1, k2, k3, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, l1, l2, hs3, gap l3 hs2⟩)⟩
  · have hs1 := hs1.symm
    simp only [Bool.and_eq_true, Nat.ble_eq] at hs1
    obtain ⟨⟨o, l1⟩, l2⟩ := hs1
    obtain ⟨k1, k2, k3⟩ := hk o
    exact ⟨k1, k2, k3, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, l1, l2, hs3, hs2⟩)))⟩
  · have hs1 := hs1.symm
    simp only [Bool.and_eq_true, Nat.ble_eq] at hs1
    obtain ⟨⟨o, l1⟩, l2⟩ := hs1
    obtain ⟨k1, k2, k3⟩ := hk o
    exact ⟨k1, k2, k3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, l1, l2, hs3, hs2⟩))⟩
  · have hs1 := hs1.symm
    rw [Bool.and_eq_true] at hs1
    obtain ⟨hs1, l3⟩ := hs1
    simp only [Bool.and_eq_true, Nat.ble_eq] at hs1
    obtain ⟨⟨o, l1⟩, l2⟩ := hs1
    obtain ⟨k1, k2, k3⟩ := hk o
    exact ⟨k1, k2, k3, Or.inl ⟨rfl, rfl, rfl, rfl, l1, l2, hs3, gap l3 hs2⟩⟩

/-! ### Lenses -/
omit [IsProbabilityMeasure μ] in
theorem LS_symm (ea eb t t' : ℕ) (p : ℝ) (i : ℤ) : LS F C μ E ea eb t t' p i = LS F C μ E eb ea t' t p i := by
  have e1 : ∀ u v : PQ → ℝ, lst u v = lst v u := fun u v => by funext y; exact max_comm _ _
  have e2 : ∀ s e s' e' : PQ → ℝ, len s e s' e' = len s' e' s e := fun s e s' e' => by funext y; unfold len; rw [e1 s s', min_comm]
  unfold LS; rw [e1 (gs' F C ea t p), e2 (gs' F C ea t p)]

section
variable {ea eb t t' : ℕ} {p : ℝ}
/-- a swallowed arc: the lens is the arc of `a` -/
theorem LS_sw (hR : Pts μ E Y) (hF : F.OK) (ga : GR F C Y ea) (gb : GR F C Y eb) (ht : t ≤ 1)
    (h1 : gsh eb + t' * TU ≤ gsl ea + t * TU) (h3 : geh ea + t * TU ≤ gel eb + t' * TU) (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) :
    LS F C μ E ea eb t t' p i = dE F C μ E ea p i - dB F C μ E ea p i := by
  have T0 := hF.rT_pos
  have hn : 0 < F.n := by have := hF.n64; omega
  have m : ∀ {u v : ℕ}, u ≤ v → (u : ℝ) / F.T ≤ (v : ℝ) / F.T := fun h => div_le_div_of_nonneg_right (by exact_mod_cast h) T0.le
  have m1 := m h1; have m3 := m h3
  have ey : ∀ y ∈ Y, lst (gs' F C ea t p) (gs' F C eb t' p) y = gs' F C ea t p y ∧ len (gs' F C ea t p) (ge' F C ea t p) (gs' F C eb t' p) (ge' F C eb t' p) y = ge' F C ea t p y := by
    intro y hy
    obtain ⟨a1, a2, a3, a4, a5⟩ := ga.shift hF t hy hp
    obtain ⟨b1, b2, b3, b4, b5⟩ := gb.shift hF t' hy hp
    have l1 : lst (gs' F C ea t p) (gs' F C eb t' p) y = gs' F C ea t p y := max_eq_left (by linarith)
    refine ⟨l1, ?_⟩
    unfold len; rw [l1, min_eq_left (by linarith), max_eq_right (by linarith)]
  unfold LS
  rw [arcStr_dg, dg_congr (hR.mem.mono fun ω hy => (ey _ hy).1), dg_congr (hR.mem.mono fun ω hy => (ey _ hy).2)]
  unfold gs' ge' dE dB
  rw [dg_shift hn (hR.mem.mono fun ω hy => (ga.pos hF hy hp).2) ht, dg_shift hn (hR.mem.mono fun ω hy => (ga.pos hF hy hp).1) ht]; ring

omit [IsProbabilityMeasure μ] in
/-- the lens is `[start of b, max (start of b, end of a)]` -/
theorem LS_max (hR : Pts μ E Y) (hF : F.OK) (ga : GR F C Y ea) (gb : GR F C Y eb)
    (h1 : gsh ea + t * TU ≤ gsl eb + t' * TU) (h3 : geh ea + t * TU ≤ gel eb + t' * TU) (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) :
    LS F C μ E ea eb t t' p i = dg μ F.n (fun ω => max (gs' F C eb t' p (E ω)) (ge' F C ea t p (E ω))) i - dg μ F.n (fun ω => gs' F C eb t' p (E ω)) i := by
  have T0 := hF.rT_pos
  have m : ∀ {u v : ℕ}, u ≤ v → (u : ℝ) / F.T ≤ (v : ℝ) / F.T := fun h => div_le_div_of_nonneg_right (by exact_mod_cast h) T0.le
  have m1 := m h1; have m3 := m h3
  have ey : ∀ y ∈ Y, lst (gs' F C ea t p) (gs' F C eb t' p) y = gs' F C eb t' p y ∧
      len (gs' F C ea t p) (ge' F C ea t p) (gs' F C eb t' p) (ge' F C eb t' p) y = max (gs' F C eb t' p y) (ge' F C ea t p y) := by
    intro y hy
    obtain ⟨a1, a2, a3, a4, a5⟩ := ga.shift hF t hy hp
    obtain ⟨b1, b2, b3, b4, b5⟩ := gb.shift hF t' hy hp
    have l1 : lst (gs' F C ea t p) (gs' F C eb t' p) y = gs' F C eb t' p y := max_eq_right (by linarith)
    refine ⟨l1, ?_⟩
    unfold len; rw [l1, min_eq_left (by linarith)]
  unfold LS
  rw [arcStr_dg, dg_congr (hR.mem.mono fun ω hy => (ey _ hy).1), dg_congr (hR.mem.mono fun ω hy => (ey _ hy).2)]
end

/-! ### Gaps -/
/-- a linear end with the hint `h` and the range `[lo, hi]` -/
def Lin (F : Fmt) (S : Set (PQ × ℝ × ℝ)) (z : ℝ → PQ → ℝ) (h lo hi : ℕ) : Prop :=
  ∃ k, endOK h k = true ∧ lo = (endP h k).lo ∧ hi = (endP h k).hi ∧ ∀ y u v, (y, u, v) ∈ S → ∀ p ∈ Set.Icc (0 : ℝ) 1, |z p y - posE h u v p / F.T| ≤ k / F.T
theorem LR.start {g h : ℕ} (H : LR F C S g h) : Lin F S (gzs F C g) (rf h 49 125) (gsl g) (gsh g) := by
  obtain ⟨ks, ke, h1, h2, h3, h4, h5, h6, h7⟩ := H; exact ⟨ks, h1, h3, h4, fun y u v hS p hp => (h7 y u v hS p hp).1⟩
theorem LR.stop {g h : ℕ} (H : LR F C S g h) : Lin F S (gze F C g) (rf h 174 125) (gel g) (geh g) := by
  obtain ⟨ks, ke, h1, h2, h3, h4, h5, h6, h7⟩ := H; exact ⟨ke, h2, h5, h6, fun y u v hS p hp => (h7 y u v hS p hp).2⟩

theorem gap_good (hL : Law μ S E φ) (hF : F.OK) {za zb : ℝ → PQ → ℝ} {ha la la' hb lb lb' t t' : ℕ} (Ha : Lin F S za ha la la') (Hb : Lin F S zb hb lb lb') (ma : ∀ p, Measurable (za p))
    (mb : ∀ p, Measurable (zb p)) (ht : t ≤ 1) (ht' : t' ≤ 1) (n1 : la' + t * TU ≤ 4 * TU) (n2 : lb' + t' * TU ≤ 4 * TU) (n3 : max (la' + t * TU) (lb' + t' * TU) ≤ la + t * TU + TU)
    {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (hN : Good F N A a) :
    Good F (N + (F.n + 2)) (Num.ugap F true ha hb (la + t * TU) (la' + t * TU) (lb + t' * TU) (lb' + t' * TU) (t * TU) (t' * TU) A)
      fun p i => a p i + sgn true * (dg μ F.n (fun ω => max (za p (E ω) + F.n * t) (zb p (E ω) + F.n * t')) i - dg μ F.n (fun ω => za p (E ω) + F.n * t) i) := by
  obtain ⟨ka, a1, rfl, rfl, a2⟩ := Ha
  obtain ⟨kb, b1, rfl, rfl, b2⟩ := Hb
  have T0 := hF.rT_pos
  have tt : ∀ {t : ℕ}, t ≤ 1 → t * TU = 0 ∨ t * TU = TU := fun {t} h => by
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · exact Or.inl (Nat.zero_mul _)
    · exact Or.inr (Nat.one_mul _)
  have e : ∀ (z P : ℝ) (t : ℕ), z + F.n * t - (P + ((t * TU : ℕ) : ℝ)) / F.T = z - P / F.T := fun z P t => by
    push_cast; rw [← hF.rTnR]; field_simp; ring
  exact hN.ugap hF (μ := μ) true a1 b1 (tt ht) (tt ht') ⟨n1, n2⟩ n3 hL.law (za := fun p ω => za p (E ω) + F.n * t) (zb := fun p ω => zb p (E ω) + F.n * t')
    (fun p => ((ma p).comp hL.meas).add_const _) (fun p => ((mb p).comp hL.meas).add_const _)
    (fun p hp => hL.mem.mono fun ω h => by rw [e]; exact a2 _ _ _ h p hp) (fun p hp => hL.mem.mono fun ω h => by rw [e]; exact b2 _ _ _ h p hp)

theorem gap_num {T M u v sa sa' ea ea' sb sb' eb' : ℕ} (g1 : ea' < M) (g2 : eb' < M) (g3 : M ≤ 3 * T) (u1 : u ≤ T) (u2 : v ≤ T) (a1 : sa ≤ sa') (a3 : sa' ≤ ea') (a4 : sa ≤ ea) (a5 : ea' < sa + T)
    (b3 : sb' ≤ eb') (b5 : eb' < sb + T) (h1 : eb' + v < sa + u + T) (h2 : ea' + u < sb + v + T) :
    ea' + u ≤ 4 * T ∧ sb' + v ≤ 4 * T ∧ max (ea' + u) (sb' + v) ≤ ea + u + T ∧ max (sb' + v) (ea' + u) ≤ sb + v + T := by omega

/-- the two gaps of the end of `a` and the start of `b` -/
theorem two_gaps (hL : Law μ S E φ) (hF : F.OK) {ea eb ha hb t t' : ℕ} (ga : GR F C Y ea) (gb : GR F C Y eb) (La : LR F C S ea ha) (Lb : LR F C S eb hb) (ht : t ≤ 1) (ht' : t' ≤ 1)
    (n1 : geh eb + t' * TU < gsl ea + t * TU + TU) (n2 : geh ea + t * TU < gsl eb + t' * TU + TU) {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (hN : Good F N A a) :
    Good F (N + (F.n + 2)) (Num.ugap F true (rf ha 174 125) (rf hb 49 125) (gel ea + t * TU) (geh ea + t * TU) (gsl eb + t' * TU) (gsh eb + t' * TU) (t * TU) (t' * TU) A)
      (fun p i => a p i + (dg μ F.n (fun ω => max (gs' F C eb t' p (E ω)) (ge' F C ea t p (E ω))) i - dg μ F.n (fun ω => ge' F C ea t p (E ω)) i)) ∧
    Good F (N + (F.n + 2)) (Num.ugap F true (rf hb 49 125) (rf ha 174 125) (gsl eb + t' * TU) (gsh eb + t' * TU) (gel ea + t * TU) (geh ea + t * TU) (t' * TU) (t * TU) A)
      (fun p i => a p i + (dg μ F.n (fun ω => max (gs' F C eb t' p (E ω)) (ge' F C ea t p (E ω))) i - dg μ F.n (fun ω => gs' F C eb t' p (E ω)) i)) := by
  have u1 : t * TU ≤ TU := (Nat.mul_le_mul_right TU ht).trans (Nat.one_mul TU).le
  have u2 : t' * TU ≤ TU := (Nat.mul_le_mul_right TU ht').trans (Nat.one_mul TU).le
  obtain ⟨m1, m2, m3, m4⟩ := gap_num (geh_lt ea) (geh_lt eb) tu44 u1 u2 ga.hs ga.sh ga.sl ga.turn gb.sh gb.turn n1 n2
  have me : ∀ g p, Measurable (gze F C g p) := fun g p => measurable_ze F C _ _ _ p
  have ms : ∀ g p, Measurable (gzs F C g p) := fun g p => measurable_zs F C _ _ _ p
  have G1 := gap_good hL hF La.stop Lb.start (me ea) (ms eb) ht ht' m1 m2 m3 hN
  have G2 := gap_good hL hF Lb.start La.stop (ms eb) (me ea) ht' ht m2 m1 m4 hN
  have s1 : ∀ x : ℝ, sgn true * x = x := fun x => by simp [sgn]
  simp only [s1] at G1 G2
  have c : ∀ p ω, max (gze F C ea p (E ω) + F.n * t) (gzs F C eb p (E ω) + F.n * t') = max (gzs F C eb p (E ω) + F.n * t') (gze F C ea p (E ω) + F.n * t) := fun p ω => max_comm _ _
  simp only [c] at G1
  exact ⟨G1, G2⟩

/-! ### One pair -/
theorem pair2_step (hL : Law μ S E φ) (hR : Pts μ E Y) (hF : F.OK) {d ha hb ea eb t t' : ℕ} (ga : GR F C Y ea) (gb : GR F C Y eb)
    (La : rf ea 223 1 = 1 → LR F C S ea ha) (Lb : rf eb 223 1 = 1 → LR F C S eb hb) (ht : t ≤ 1) (ht' : t' ≤ 1) (h0 : t = 0 ∨ t' = 0) {s s' : PS}
    (hs : s' = pair2 F d ha hb ea eb (t * TU) (t' * TU) s) (h : s'.ok = true) : PairOK F C μ E Y d ea eb t t' s s' := by
  rw [pair2_eq] at hs
  obtain ⟨rr, hrr⟩ : ∃ rr, rr = (Nat.beq (rf ea 223 1) 1 && Nat.beq (rf eb 223 1) 1) := ⟨_, rfl⟩
  rw [← hrr] at hs
  have hr : rr = true → LR F C S ea ha ∧ LR F C S eb hb := fun h => by
    rw [hrr, Bool.and_eq_true, beq_iff, beq_iff] at h; exact ⟨La h.1, Lb h.2⟩
  clear hrr La Lb
  obtain ⟨o, n1, n2, H⟩ := pair2F_out hs h
  clear hs
  have near := pair_near hF ga gb n1 n2
  have hn : 0 < F.n := by have := hF.n64; omega
  have sE : ∀ {g t : ℕ}, GR F C Y g → t ≤ 1 → ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i, dg μ F.n (fun ω => ge' F C g t p (E ω)) i = dE F C μ E g p i + t := fun hg ht p hp i =>
    dg_shift hn (hR.mem.mono fun ω hy => (hg.pos hF hy hp).2) ht i
  have sB : ∀ {g t : ℕ}, GR F C Y g → t ≤ 1 → ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i, dg μ F.n (fun ω => gs' F C g t p (E ω)) i = dB F C μ E g p i + t := fun hg ht p hp i =>
    dg_shift hn (hR.mem.mono fun ω hy => (hg.pos hF hy hp).1) ht i
  rcases H with ⟨c1, c1', c2, c2', l1, l3, hn, H⟩ | ⟨c1, c1', c2, c2', l1, l3, hn, H⟩ | ⟨c1, c1', c2, c2', l1, l3, hn, hA⟩ | ⟨c1, c1', c2, c2', l1, l3, hn, hA⟩ | ⟨c1, c1', c2, c2', hn, H⟩
  · rw [beq_iff] at c1 c1'; rw [beq_false_iff] at c2'
    have k : ct d ea eb = 1 := by unfold ct; rw [if_pos ⟨c1, c1'⟩]
    refine ⟨o, ⟨⟨ht, ht'⟩, near⟩, by rw [k, hn]; rfl, ?_⟩
    rcases H with ⟨l2, hA⟩ | ⟨r, hA⟩
    · refine ⟨fun _ _ => (t : ℝ) - t', fun N a hN => ?_, fun p hp i => ?_⟩
      · rw [hA]; exact (good_turns hF ht ht' h0 hN).mono (by omega)
      · rw [LS_can hR hF ga gb ht ht' l1 l2 l3 hp i, CC, k, if_neg (by norm_num), eE, eS, if_pos c1, if_neg c2']; ring
    · refine ⟨fun p i => ((t : ℝ) - t') + (dg μ F.n (fun ω => max (gs' F C eb t' p (E ω)) (ge' F C ea t p (E ω))) i - dg μ F.n (fun ω => ge' F C ea t p (E ω)) i), fun N a hN => ?_, fun p hp i => ?_⟩
      · rw [hA]
        have := (two_gaps hL hF ga gb (hr r).1 (hr r).2 ht ht' n1 n2 (good_turns hF ht ht' h0 hN)).1
        simp only [add_assoc] at this
        exact this.mono (by omega)
      · beta_reduce; rw [LS_max hR hF ga gb l1 l3 hp i, CC, k, if_neg (by norm_num), eE, eS, if_pos c1, if_neg c2', sE ga ht p hp, sB gb ht' p hp]; ring
  · rw [beq_iff] at c2 c2'; rw [beq_false_iff] at c1
    have k : ct d ea eb = 2 := by unfold ct; rw [if_neg (fun h => c1 h.1), if_pos ⟨c2, c2'⟩]
    refine ⟨o, ⟨⟨ht, ht'⟩, near⟩, by rw [k, hn]; rfl, ?_⟩
    rcases H with ⟨l2, hA⟩ | ⟨r, hA⟩
    · refine ⟨fun _ _ => (t' : ℝ) - t, fun N a hN => ?_, fun p hp i => ?_⟩
      · rw [hA]; exact (good_turns hF ht' ht h0.symm hN).mono (by omega)
      · rw [LS_can' hR hF ga gb ht ht' l1 l2 l3 hp i, CC, k, if_neg (by norm_num), eE, eS, if_neg c1, if_pos c2']; ring
    · refine ⟨fun p i => ((t' : ℝ) - t) + (dg μ F.n (fun ω => max (gs' F C ea t p (E ω)) (ge' F C eb t' p (E ω))) i - dg μ F.n (fun ω => ge' F C eb t' p (E ω)) i), fun N a hN => ?_, fun p hp i => ?_⟩
      · rw [hA]
        have := (two_gaps hL hF gb ga (hr r).2 (hr r).1 ht' ht n2 n1 (good_turns hF ht' ht h0.symm hN)).1
        simp only [add_assoc] at this
        exact this.mono (by omega)
      · beta_reduce; rw [LS_symm, LS_max hR hF gb ga l1 l3 hp i, CC, k, if_neg (by norm_num), eE, eS, if_neg c1, if_pos c2', sE gb ht' p hp, sB ga ht p hp]; ring
  · rw [beq_iff] at c1 c2'; rw [beq_false_iff] at c1' c2
    have k : ct d ea eb = 3 := by unfold ct; rw [if_neg (fun h => c1' h.2), if_neg (fun h => c2 h.1), if_pos ⟨c1, c2'⟩]
    refine ⟨o, ⟨⟨ht, ht'⟩, near⟩, by rw [k, hn]; rfl, fun _ _ => 0, fun N a hN => ?_, fun p hp i => ?_⟩
    · rw [hA]; simpa only [add_zero] using hN.mono (Nat.le_add_right N _)
    · rw [LS_sw hR hF ga gb ht l1 l3 hp i, CC, k, if_neg (by norm_num), eE, eS, if_pos c1, if_pos c2', sub_self]
  · rw [beq_iff] at c1' c2; rw [beq_false_iff] at c1 c2'
    have k : ct d ea eb = 4 := by unfold ct; rw [if_neg (fun h => c1 h.1), if_neg (fun h => c2' h.2), if_neg (fun h => c1 h.1), if_pos ⟨c2, c1'⟩]
    refine ⟨o, ⟨⟨ht, ht'⟩, near⟩, by rw [k, hn]; rfl, fun _ _ => 0, fun N a hN => ?_, fun p hp i => ?_⟩
    · rw [hA]; simpa only [add_zero] using hN.mono (Nat.le_add_right N _)
    · rw [LS_symm, LS_sw hR hF gb ga ht' l1 l3 hp i, CC, k, if_neg (by norm_num), eE, eS, if_neg c1, if_neg c2', sub_self]
  · rw [beq_false_iff] at c1 c2
    have k : ct d ea eb = 0 := by unfold ct; rw [if_neg (fun h => c1 h.1), if_neg (fun h => c2 h.1), if_neg (fun h => c1 h.1), if_neg (fun h => c2 h.1)]
    have kC : ∀ p i, CC F C μ E d ea eb p i = 0 := fun p i => by rw [CC, k, if_pos rfl]
    refine ⟨o, ⟨⟨ht, ht'⟩, near⟩, by rw [k, hn]; rfl, ?_⟩
    rcases H with ⟨l, hA⟩ | ⟨r, l1, l3, hA⟩ | ⟨r, l1, l3, hA⟩ | ⟨l1, l2, hA⟩
    · refine ⟨fun _ _ => 0, fun N a hN => ?_, fun p hp i => ?_⟩
      · rw [hA]; simpa only [add_zero] using hN.mono (Nat.le_add_right N (2 * (F.n + 2)))
      · rw [LS_empty hR hF ga gb l hp i, kC, sub_zero]
    · refine ⟨fun p i => dg μ F.n (fun ω => max (gs' F C eb t' p (E ω)) (ge' F C ea t p (E ω))) i - dg μ F.n (fun ω => gs' F C eb t' p (E ω)) i, fun N a hN => ?_, fun p hp i => ?_⟩
      rotate_left
      · rw [LS_max hR hF ga gb l1 l3 hp i, kC, sub_zero]
      · rw [hA]; exact (two_gaps hL hF ga gb (hr r).1 (hr r).2 ht ht' n1 n2 hN).2.mono (by omega)
    · refine ⟨fun p i => dg μ F.n (fun ω => max (gs' F C ea t p (E ω)) (ge' F C eb t' p (E ω))) i - dg μ F.n (fun ω => gs' F C ea t p (E ω)) i, fun N a hN => ?_, fun p hp i => ?_⟩
      rotate_left
      · rw [LS_symm, LS_max hR hF gb ga l1 l3 hp i, kC, sub_zero]
      · rw [hA]; exact (two_gaps hL hF gb ga (hr r).2 (hr r).1 ht' ht n2 n1 hN).2.mono (by omega)
    · refine ⟨LS F C μ E ea eb t t', fun N a hN => ?_, fun p _ i => by rw [kC, sub_zero]⟩
      rw [hA]; simp only [nmax_eq, nmin_eq]; exact (LS_crude hR hF ga gb ht ht' l1 l2 hN).mono (by omega)
end SigmaFifteen.Num.Rg
