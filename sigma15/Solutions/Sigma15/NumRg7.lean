import Solutions.Sigma15.NumRg6
/-!
# The integer checker: one step of the second pass
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num.Rg
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs
attribute [local irreducible] TU STEP ucrude uend endP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {Y : Set PQ} {C : Cell} {F : Fmt}

/-- `pair` with the tests as variables -/
def pairF (F : Fmt) (ua ub sla sha ela eha slb shb elb ehb : ℕ) (c1 c1' c2 c2' : Bool) (s : PS) : PS :=
    (fun ok => cond (c1 || c1' || c2 || c2')
      (cond (c1 && c1' && !c2 && !c2')
        ⟨ok && Nat.ble sha slb && Nat.ble shb ela && Nat.ble eha elb, cond (Nat.beq ub 0) (cond (Nat.beq ua 0) s.A (s.A.turn true)) (s.A.turn false), s.nc +' 1⟩
        ⟨ok && (c2 && c2' && !c1 && !c1') && Nat.ble shb sla && Nat.ble sha elb && Nat.ble ehb ela, cond (Nat.beq ua 0) (cond (Nat.beq ub 0) s.A (s.A.turn true)) (s.A.turn false), s.nc +' 1⟩)
      (cond (Nat.ble eha slb || Nat.ble ehb sla) ⟨ok, s.A, s.nc⟩
        ⟨ok, ucrude F true (nmax sla slb) (nmax sha shb) (nmin ela elb) (nmin eha ehb) s.A, s.nc⟩))
    (s.ok && Nat.ble (2 *' ehb) (2 *' sla +' TU) && Nat.ble (2 *' eha) (2 *' slb +' TU))

theorem pair_eq (F : Fmt) (d ea eb ua ub : ℕ) (s : PS) : pair F d ea eb ua ub s =
    pairF F ua ub (gsl ea + ua) (gsh ea + ua) (gel ea + ua) (geh ea + ua) (gsl eb + ub) (gsh eb + ub) (gel eb + ub) (geh eb + ub)
      (Nat.beq (gfE ea) (d + 1)) (Nat.beq (gfS eb) (d + 4)) (Nat.beq (gfE eb) (d + 4)) (Nat.beq (gfS ea) (d + 1)) s := rfl

theorem pairF_out {F : Fmt} {ua ub sla sha ela eha slb shb elb ehb : ℕ} {c1 c1' c2 c2' : Bool} {s s' : PS} (hs : s' = pairF F ua ub sla sha ela eha slb shb elb ehb c1 c1' c2 c2' s) (h : s'.ok = true) :
    s.ok = true ∧ 2 * ehb ≤ 2 * sla + TU ∧ 2 * eha ≤ 2 * slb + TU ∧
      ((c1 = true ∧ c1' = true ∧ c2 = false ∧ c2' = false ∧ sha ≤ slb ∧ shb ≤ ela ∧ eha ≤ elb ∧ s'.A = cond (Nat.beq ub 0) (cond (Nat.beq ua 0) s.A (s.A.turn true)) (s.A.turn false) ∧ s'.nc = s.nc + 1) ∨
       (c1 = false ∧ c1' = false ∧ c2 = true ∧ c2' = true ∧ shb ≤ sla ∧ sha ≤ elb ∧ ehb ≤ ela ∧ s'.A = cond (Nat.beq ua 0) (cond (Nat.beq ub 0) s.A (s.A.turn true)) (s.A.turn false) ∧ s'.nc = s.nc + 1) ∨
       (c1 = false ∧ c1' = false ∧ c2 = false ∧ c2' = false ∧ s'.nc = s.nc ∧ (((eha ≤ slb ∨ ehb ≤ sla) ∧ s'.A = s.A) ∨
          (slb < eha ∧ sla < ehb ∧ s'.A = ucrude F true (max sla slb) (max sha shb) (min ela elb) (min eha ehb) s.A)))) := by
  obtain ⟨ok, hok⟩ : ∃ ok, ok = (s.ok && Nat.ble (2 *' ehb) (2 *' sla +' TU) && Nat.ble (2 *' eha) (2 *' slb +' TU)) := ⟨_, rfl⟩
  have hk : ok = true → s.ok = true ∧ 2 * ehb ≤ 2 * sla + TU ∧ 2 * eha ≤ 2 * slb + TU := by
    intro h; rw [hok] at h; simp only [Bool.and_eq_true, Nat.ble_eq, add', mul'] at h; exact ⟨h.1.1, h.1.2, h.2⟩
  unfold pairF at hs; beta_reduce at hs; rw [← hok] at hs
  rw [← nmax_eq, ← nmax_eq, ← nmin_eq, ← nmin_eq]
  generalize ucrude F true (nmax sla slb) (nmax sha shb) (nmin ela elb) (nmin eha ehb) s.A = X at *
  generalize cond (Nat.beq ub 0) (cond (Nat.beq ua 0) s.A (s.A.turn true)) (s.A.turn false) = Y at *
  generalize cond (Nat.beq ua 0) (cond (Nat.beq ub 0) s.A (s.A.turn true)) (s.A.turn false) = Z at *
  clear hok
  have hs1 := congrArg PS.ok hs; have hs2 := congrArg PS.A hs; have hs3 := congrArg PS.nc hs
  rw [h] at hs1; clear hs h
  cases c1 <;> cases c1' <;> cases c2 <;> cases c2' <;>
    simp only [Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.not_true, Bool.not_false, cond_true, cond_false, add'] at hs1 hs2 hs3 <;>
    first
    | (exfalso; simp at hs1; done)
    | skip
  · cases hz : (Nat.ble eha slb || Nat.ble ehb sla)
    · rw [hz] at hs1 hs2 hs3
      rw [Bool.or_eq_false_iff] at hz
      have z1 : slb < eha := by have := hz.1; by_contra hc; rw [Nat.ble_eq_true_of_le (not_lt.1 hc)] at this; simp at this
      have z2 : sla < ehb := by have := hz.2; by_contra hc; rw [Nat.ble_eq_true_of_le (not_lt.1 hc)] at this; simp at this
      obtain ⟨k1, k2, k3⟩ := hk hs1.symm
      exact ⟨k1, k2, k3, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, hs3, Or.inr ⟨z1, z2, hs2⟩⟩)⟩
    · rw [hz] at hs1 hs2 hs3
      simp only [Bool.or_eq_true, Nat.ble_eq] at hz
      obtain ⟨k1, k2, k3⟩ := hk hs1.symm
      exact ⟨k1, k2, k3, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, hs3, Or.inl ⟨hz, hs2⟩⟩)⟩
  · have hs1 := hs1.symm
    simp only [Bool.and_eq_true, Nat.ble_eq] at hs1
    obtain ⟨⟨⟨o, l1⟩, l2⟩, l3⟩ := hs1
    obtain ⟨k1, k2, k3⟩ := hk o
    exact ⟨k1, k2, k3, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, l1, l2, l3, hs2, hs3⟩)⟩
  · have hs1 := hs1.symm
    simp only [Bool.and_eq_true, Nat.ble_eq] at hs1
    obtain ⟨⟨⟨o, l1⟩, l2⟩, l3⟩ := hs1
    obtain ⟨k1, k2, k3⟩ := hk o
    exact ⟨k1, k2, k3, Or.inl ⟨rfl, rfl, rfl, rfl, l1, l2, l3, hs2, hs3⟩⟩

theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by rw [beq_dec, decide_eq_false_iff_not]
theorem tTU (t : ℕ) : Nat.beq (t * TU) 0 = Nat.beq t 0 := by
  have h : TU ≠ 0 := by have := TU_pos; intro h; rw [h] at this; simp at this
  rw [Bool.eq_iff_iff, beq_iff, beq_iff]; simp [h]
theorem good_turns (hF : F.OK) {t t' : ℕ} (ht : t ≤ 1) (ht' : t' ≤ 1) (h : t = 0 ∨ t' = 0) {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (hN : Good F N A a) :
    Good F (N + (F.n + 2)) (cond (Nat.beq (t' * TU) 0) (cond (Nat.beq (t * TU) 0) A (A.turn true)) (A.turn false)) fun p i => a p i + ((t : ℝ) - t') := by
  rw [tTU, tTU]
  have h1 := (hN.turn hF true).mono (N' := N + (F.n + 2)) (by omega)
  have h2 := (hN.turn hF false).mono (N' := N + (F.n + 2)) (by omega)
  have h3 := hN.mono (N' := N + (F.n + 2)) (by omega)
  generalize A.turn true = X at *
  generalize A.turn false = Y at *
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · obtain rfl | rfl : t' = 0 ∨ t' = 1 := by omega
    · show Good F _ A _; simpa using h3
    · show Good F _ Y _; simpa [sgn] using h2
  · obtain rfl : t' = 0 := by omega
    show Good F _ X _; simpa [sgn] using h1

theorem half_full {T m n : ℕ} (h : 0 < T) (h1 : 2 * m ≤ 2 * n + T) : m < n + T := by omega
theorem near_num {T a b a' b' u v : ℕ} (h1 : b' + v < a + u + T) (h2 : b + u < a' + v + T) : ((b' : ℝ) + v) - (a + u) < T ∧ ((b : ℝ) + u) - (a' + v) < T := by
  have h1 : ((b' : ℝ) + v) < a + u + T := by exact_mod_cast h1
  have h2 : ((b : ℝ) + u) < a' + v + T := by exact_mod_cast h2
  constructor <;> linarith

/-- the two arcs do not reach each other around the turn -/
theorem pair_near (hF : F.OK) {ea eb t t' : ℕ} (ga : GR F C Y ea) (gb : GR F C Y eb) (n1 : geh eb + t' * TU < gsl ea + t * TU + TU) (n2 : geh ea + t * TU < gsl eb + t' * TU + TU) :
    ∀ y ∈ Y, ∀ p ∈ Set.Icc (0 : ℝ) 1, |(cen (gi ea) (gsl ea) (geh ea) y + 2 * Real.pi * t) - (cen (gi eb) (gsl eb) (geh eb) y + 2 * Real.pi * t')| +
      Disks.hw (nsq y) (Rn (ptI (gi ea)) y) (C.rr p) + Disks.hw (nsq y) (Rn (ptI (gi eb)) y) (C.rr p) < 2 * Real.pi := by
  intro y hy p hp
  obtain ⟨a1, a2⟩ := ga.arc_mem hF hy hp
  obtain ⟨b1, b2⟩ := gb.arc_mem hF hy hp
  obtain ⟨m1, m2⟩ := near_num n1 n2
  have e : ∀ a k : ℕ, rad ((a : ℝ) + ((k * TU : ℕ) : ℝ)) = rad a + 2 * Real.pi * k := fun a k => by
    rw [rad_add, ← rad_TU]; congr 1; unfold rad; push_cast; ring
  have m1 := rad_lt.2 m1; have m2 := rad_lt.2 m2
  rw [rad_sub, e, e, rad_TU] at m1 m2
  rcases abs_cases ((cen (gi ea) (gsl ea) (geh ea) y + 2 * Real.pi * t) - (cen (gi eb) (gsl eb) (geh eb) y + 2 * Real.pi * t')) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

theorem pair_step (hR : Pts μ E Y) (hF : F.OK) {d ea eb t t' : ℕ} (ga : GR F C Y ea) (gb : GR F C Y eb) (ht : t ≤ 1) (ht' : t' ≤ 1) (h0 : t = 0 ∨ t' = 0) {s s' : PS}
    (hs : s' = pair F d ea eb (t * TU) (t' * TU) s) (h : s'.ok = true) : PairOK F C μ E Y d ea eb t t' s s' := by
  rw [pair_eq] at hs
  obtain ⟨o, n1, n2, H⟩ := pairF_out hs h
  have T0 : 0 < TU := by exact_mod_cast TU_pos
  have near := pair_near hF ga gb (half_full T0 n1) (half_full T0 n2)
  rcases H with ⟨c1, c1', c2, c2', l1, l2, l3, hA, hn⟩ | ⟨c1, c1', c2, c2', l1, l2, l3, hA, hn⟩ | ⟨c1, c1', c2, c2', hn, H⟩
  · rw [beq_iff] at c1 c1'; rw [beq_false_iff] at c2'
    have k : ct d ea eb = 1 := by unfold ct; rw [if_pos ⟨c1, c1'⟩]
    refine ⟨o, ⟨⟨ht, ht'⟩, near⟩, by rw [k, hn]; rfl, fun _ _ => (t : ℝ) - t', fun N a hN => ?_, fun p hp i => ?_⟩
    · rw [hA]; exact (good_turns hF ht ht' h0 hN).mono (by omega)
    · rw [LS_can hR hF ga gb ht ht' l1 l2 l3 hp i, CC, k, if_neg (by norm_num), eE, eS, if_pos c1, if_neg c2']; ring
  · rw [beq_iff] at c2 c2'; rw [beq_false_iff] at c1
    have k : ct d ea eb = 2 := by unfold ct; rw [if_neg (fun h => c1 h.1), if_pos ⟨c2, c2'⟩]
    refine ⟨o, ⟨⟨ht, ht'⟩, near⟩, by rw [k, hn]; rfl, fun _ _ => (t' : ℝ) - t, fun N a hN => ?_, fun p hp i => ?_⟩
    · rw [hA]; exact (good_turns hF ht' ht h0.symm hN).mono (by omega)
    · rw [LS_can' hR hF ga gb ht ht' l1 l2 l3 hp i, CC, k, if_neg (by norm_num), eE, eS, if_neg c1, if_pos c2']; ring
  · rw [beq_false_iff] at c1 c2
    have k : ct d ea eb = 0 := by unfold ct; rw [if_neg (fun h => c1 h.1), if_neg (fun h => c2 h.1), if_neg (fun h => c1 h.1), if_neg (fun h => c2 h.1)]
    have kC : ∀ p i, CC F C μ E d ea eb p i = 0 := fun p i => by rw [CC, k, if_pos rfl]
    refine ⟨o, ⟨⟨ht, ht'⟩, near⟩, by rw [k, hn]; rfl, ?_⟩
    rcases H with ⟨l, hA⟩ | ⟨l1, l2, hA⟩
    · refine ⟨fun _ _ => 0, fun N a hN => ?_, fun p hp i => ?_⟩
      · rw [hA]; simpa only [add_zero] using hN.mono (Nat.le_add_right N (2 * (F.n + 2)))
      · rw [LS_empty hR hF ga gb l hp i, kC, sub_zero]
    · refine ⟨LS F C μ E ea eb t t', fun N a hN => ?_, fun p _ i => by rw [kC, sub_zero]⟩
      rw [hA]; exact (LS_crude hR hF ga gb ht ht' l1 l2 hN).mono (by omega)

/-- the turns chosen by `pairT` -/
def tr (ea eb : ℕ) : ℕ × ℕ := if gsl eb + geh eb + TU < gsl ea + geh ea then (0, 1) else if gsl ea + geh ea + TU < gsl eb + geh eb then (1, 0) else (0, 0)

theorem pairT_eq (F : Fmt) (d ea eb : ℕ) (s : PS) : pairT F d ea eb s = pair F d ea eb ((tr ea eb).1 * TU) ((tr ea eb).2 * TU) s := by
  have e : pairT F d ea eb s = cond (Nat.blt (gsl eb + geh eb + TU) (gsl ea + geh ea)) (pair F d ea eb 0 TU s) (cond (Nat.blt (gsl ea + geh ea + TU) (gsl eb + geh eb)) (pair F d ea eb TU 0 s) (pair F d ea eb 0 0 s)) := rfl
  have c : ∀ (a b : ℕ) (X Y : PS), cond (Nat.blt a b) X Y = if a < b then X else Y := fun a b X Y => by
    split_ifs with h
    · rw [(blt_iff a b).2 h]; rfl
    · rw [show Nat.blt a b = false by rw [← Bool.not_eq_true, blt_iff]; exact h]; rfl
  rw [e, c, c, tr]
  split_ifs <;> simp only [zero_mul, one_mul]
theorem tr_le (ea eb : ℕ) : (tr ea eb).1 ≤ 1 ∧ (tr ea eb).2 ≤ 1 ∧ ((tr ea eb).1 = 0 ∨ (tr ea eb).2 = 0) := by
  unfold tr; split_ifs <;> simp

/-- index of the neighbor in the direction `d` -/
def nb (d i : ℕ) : ℕ := if d = 0 then i + 1 else if d = 1 then i + 128 else i - 127

def chk (i eb : ℕ) (s : PS) : PS := ⟨s.ok && Nat.beq (gi eb) i, s.A, s.nc⟩
theorem pstep_eq (F : Fmt) (X RG d i kb ea : ℕ) (s : PS) :
    pstep F X RG d i kb ea s = cond (Nat.beq (rf X i 1) 0) s (chk i (rf RG (224 * kb) 224) (pairT F d ea (rf RG (224 * kb) 224) s)) := rfl
theorem pstep_out {X i eb : ℕ} {s s' s'' : PS} (hs : s' = cond (Nat.beq (rf X i 1) 0) s (chk i eb s'')) (h : s'.ok = true) :
    (X.testBit i = false ∧ s' = s) ∨ (X.testBit i = true ∧ gi eb = i ∧ s''.ok = true ∧ s'.A = s''.A ∧ s'.nc = s''.nc) := by
  have hb : rf X i 1 = if X.testBit i then 1 else 0 := by
    rw [rf_eq, pow_one, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (X / 2 ^ i) with h | h <;> simp [h]
  cases hx : X.testBit i
  · rw [hb, hx] at hs; exact Or.inl ⟨rfl, hs⟩
  · rw [hb, hx, if_pos rfl] at hs
    replace hs : s' = chk i eb s'' := hs
    subst hs
    replace h : (s''.ok && Nat.beq (gi eb) i) = true := h
    rw [Bool.and_eq_true, beq_iff] at h
    exact Or.inr ⟨rfl, h.2, h.1, rfl, rfl⟩

theorem pstep_step (hR : Pts μ E Y) (hF : F.OK) {X RG d i kb ea : ℕ} {s s' : PS} (hs : s' = pstep F X RG d i kb ea s) (h : s'.ok = true)
    (ga : GR F C Y ea) (gb : X.testBit i = true → gi (rf RG (224 * kb) 224) = i → GR F C Y (rf RG (224 * kb) 224)) :
    (X.testBit i = false ∧ s' = s) ∨ (X.testBit i = true ∧ gi (rf RG (224 * kb) 224) = i ∧
      PairOK F C μ E Y d ea (rf RG (224 * kb) 224) (tr ea (rf RG (224 * kb) 224)).1 (tr ea (rf RG (224 * kb) 224)).2 s s') := by
  rw [pstep_eq] at hs
  generalize rf RG (224 * kb) 224 = eb at *
  obtain ⟨s'', e⟩ : ∃ s'', s'' = pairT F d ea eb s := ⟨_, rfl⟩
  rw [← e] at hs
  rcases pstep_out hs h with H | ⟨hx, hi, o, a1, a2⟩
  · exact Or.inl H
  · obtain ⟨t1, t2, t3⟩ := tr_le ea eb
    have P := pair_step (C := C) hR hF ga (gb hx hi) t1 t2 t3 (e.trans (pairT_eq F d ea eb s)) o
    exact Or.inr ⟨hx, hi, ⟨P.ok, P.f, by rw [a2]; exact P.nc, by rw [a1]; exact P.good⟩⟩
end SigmaFifteen.Num.Rg
