import Solutions.Sigma15R.PrM
/-! # Pairs: the checker of a cell is sound

`DOK e t c`: the disc `e` of the program holds the disc of the point `c`. `par_spec`: the thirteen discs of a partner, shifted by a lattice vector.
`aok`: the acts of a chart satisfy `AOK`. `corner_le`: a corner. `cell_sound`: the cell. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Pair
open MeasureTheory TM SigmaFourteen Finset SigmaFifteen SigmaFifteen.One
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
/-- the checker of a cell with the invariant of `PrM` -/
def cellG (X1 X2 W1 W2 Z : TM) (single : Bool) (tol : Float) : Option (CellR Pgen X1 X2 W1 W2 Z single) := cellP Pgen rules_gen p0_gen X1 X2 W1 W2 Z single tol

variable {t : Fin 4 → ℝ}

/-! ### Discs -/
/-- the disc `e` of the program holds the disc of the point `c` -/
structure DOK (e : Dsc) (t : Fin 4 → ℝ) (c : PQ) : Prop where
  hN : Mem e.N t (nsq c)
  a0 : Mem e.f0.1 t (2 * c.1)
  b0 : Mem e.f0.2 t (2 * c.2)
  a1 : Mem e.f1.1 t (c.1 + 3 * c.2)
  b1 : Mem e.f1.2 t (c.2 - c.1)
  a2 : Mem e.f2.1 t (3 * c.2 - c.1)
  b2 : Mem e.f2.2 t (-(c.1 + c.2))
  far : e.far = true → 4 ≤ nsq c

theorem TM.Mem.to {T : TM} {f g : ℝ} (h : Mem T t f) (e : f = g) : Mem T t g := e ▸ h
theorem z_three : (three.z : ℝ) = 3 := by norm_num [three, z]; rfl
theorem z_two8 : (two8.z : ℝ) = 2 := by norm_num [two8, z]; rfl

theorem nsqT_mem (ht : Cube t) {q1 q2 : TM} {c : PQ} (h1 : Mem q1 t c.1) (h2 : Mem q2 t c.2) : Mem (nsqT q1 q2) t (nsq c) :=
  TM.Mem.to ((h1.sqr ht).add ((h2.sqr ht).muli three)) (by rw [z_three]; unfold nsq; ring)

theorem farT_spec (ht : Cube t) {N q1 q2 : TM} {c : PQ} (hN : Mem N t (nsq c)) (h1 : Mem q1 t c.1) (h2 : Mem q2 t c.2) (h : farT N q1 q2 = true) : 4 ≤ nsq c := by
  have lo : ∀ {T : TM} {f : ℝ} {m : ℤ} {k : Int64}, k.toInt = m → Mem T t f → T.ok = true → k ≤ T.lo.v → (m : ℝ) ≤ 2 ^ 26 * f := fun {T f m k} e hT ho hk => by
    have l := hT.lo_le ht ho
    have := Int64.le_iff_toInt_le.1 hk; rw [e] at this
    have : (m : ℝ) ≤ T.lo.z := by exact_mod_cast this
    linarith
  have hi : ∀ {T : TM} {f : ℝ} {m : ℤ} {k : Int64}, k.toInt = m → Mem T t f → T.ok = true → T.hi.v ≤ k → 2 ^ 26 * f ≤ (m : ℝ) := fun {T f m k} e hT ho hk => by
    have l := hT.le_hi ht ho
    have := Int64.le_iff_toInt_le.1 hk; rw [e] at this
    have : (T.hi.z : ℝ) ≤ m := by exact_mod_cast this
    linarith
  unfold farT at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at h
  rcases h with (⟨o, h⟩ | ⟨o, h | h⟩) | ⟨o, h | h⟩
  · have := lo (m := 268435456) (by decide) hN o h
    norm_num at this; linarith
  · have := lo (m := 134217728) (by decide) h1 o h
    norm_num at this; unfold nsq; nlinarith [sq_nonneg c.2]
  · have := hi (m := -134217728) (by decide) h1 o h
    norm_num at this; unfold nsq; nlinarith [sq_nonneg c.2]
  · have := lo (m := 77490642) (by decide) h2 o h
    have k : (77490642 : ℝ) / 67108864 ≤ c.2 := by rw [div_le_iff₀ (by norm_num)]; norm_num at this; linarith
    have := pow_le_pow_left₀ (by norm_num) k 2
    norm_num at this; unfold nsq; nlinarith [sq_nonneg c.1]
  · have := hi (m := -77490642) (by decide) h2 o h
    have k : (77490642 : ℝ) / 67108864 ≤ -c.2 := by rw [div_le_iff₀ (by norm_num)]; norm_num at this; linarith
    have := pow_le_pow_left₀ (by norm_num) k 2
    norm_num at this; unfold nsq; nlinarith [sq_nonneg c.1]

/-! ### Charts -/
/-- the symmetry of the chart `k` -/
def gC (k : ℕ) : PQ → PQ := if k < 6 then rotL^[k] else refL ∘ rotL^[k - 6]
theorem sym_gC (k : ℕ) : PartC1.Sym (gC k) := by
  unfold gC; split_ifs
  · exact PartC1.sym_rotL.iterate k
  · exact PartC1.sym_refL.comp (PartC1.sym_rotL.iterate _)

theorem rotL_vals (c : PQ) : 2 * (rotL^[0] c).1 = 2 * c.1 ∧ 2 * (rotL^[0] c).2 = 2 * c.2 ∧ 2 * (rotL^[1] c).1 = c.1 + 3 * c.2 ∧ 2 * (rotL^[1] c).2 = c.2 - c.1 ∧
    2 * (rotL^[2] c).1 = 3 * c.2 - c.1 ∧ 2 * (rotL^[2] c).2 = -(c.1 + c.2) ∧ 2 * (rotL^[3] c).1 = -(2 * c.1) ∧ 2 * (rotL^[3] c).2 = -(2 * c.2) ∧
    2 * (rotL^[4] c).1 = -(c.1 + 3 * c.2) ∧ 2 * (rotL^[4] c).2 = -(c.2 - c.1) ∧ 2 * (rotL^[5] c).1 = -(3 * c.2 - c.1) ∧ 2 * (rotL^[5] c).2 = - -(c.1 + c.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, rotL] <;> ring

theorem forms_spec {e : Dsc} {c : PQ} (h : DOK e t c) {k : ℕ} (hk : k < 12) : Mem (forms e k).1 t (2 * (gC k c).1) ∧ Mem (forms e k).2 t (2 * (gC k c).2) := by
  obtain ⟨r0, s0, r1, s1, r2, s2, r3, s3, r4, s4, r5, s5⟩ := rotL_vals c
  have n : ∀ x : PQ, 2 * (refL x).2 = -(2 * x.2) := fun x => by unfold refL; ring
  have m : ∀ x : PQ, 2 * (refL x).1 = 2 * x.1 := fun x => rfl
  interval_cases k
  · exact ⟨h.a0.to r0.symm, h.b0.to s0.symm⟩
  · exact ⟨h.a1.to r1.symm, h.b1.to s1.symm⟩
  · exact ⟨h.a2.to r2.symm, h.b2.to s2.symm⟩
  · exact ⟨h.a0.neg.to r3.symm, h.b0.neg.to s3.symm⟩
  · exact ⟨h.a1.neg.to r4.symm, h.b1.neg.to s4.symm⟩
  · exact ⟨h.a2.neg.to r5.symm, h.b2.neg.to s5.symm⟩
  · exact ⟨h.a0.to ((m _).trans r0).symm, h.b0.neg.to ((n _).trans (congrArg _ s0)).symm⟩
  · exact ⟨h.a1.to ((m _).trans r1).symm, h.b1.neg.to ((n _).trans (congrArg _ s1)).symm⟩
  · exact ⟨h.a2.to ((m _).trans r2).symm, h.b2.neg.to ((n _).trans (congrArg _ s2)).symm⟩
  · exact ⟨h.a0.neg.to ((m _).trans r3).symm, h.b0.to (((n _).trans (congrArg _ s3)).trans (neg_neg _)).symm⟩
  · exact ⟨h.a1.neg.to ((m _).trans r4).symm, h.b1.to (((n _).trans (congrArg _ s4)).trans (neg_neg _)).symm⟩
  · exact ⟨h.a2.neg.to ((m _).trans r5).symm, h.b2.to (((n _).trans (congrArg _ s5)).trans (neg_neg _)).symm⟩

/-- Cauchy–Schwarz -/
theorem cs {g : PQ → PQ} (hg : PartC1.Sym g) (c : PQ) (u : ℝ) : (2 * (g c).1 + u * (2 * (g c).2)) ^ 2 ≤ 4 * nsq c * ww u := by
  rw [← hg.nsq c]; unfold nsq ww
  nlinarith [sq_nonneg (3 * (g c).2 - u * (g c).1)]

/-- `actOf` without the hints -/
theorem actOf_eq (e : Dsc) (k pt : ℕ) : ∃ (lo hi nf af bf : Float) (C : Bool), actOf e k pt = if (e.far && !e.N.ok) = true then none else
    if ((e.far || never e.N (forms e k).1 (forms e k).2) && C) = true then none else
      some ⟨e.N, (forms e k).1, (forms e k).2, !(e.far || never e.N (forms e k).1 (forms e k).2), pt, lo, hi, nf, af, bf⟩ := ⟨_, _, _, _, _, _, rfl⟩
/-- the act of a disc holds the disc; a disc without an act that is marked as cutting never cuts -/
theorem actOf_spec (ht : Cube t) {e : Dsc} {c : PQ} (h : DOK e t c) {k : ℕ} (hk : k < 12) (pt : ℕ) :
    (∀ d, actOf e k pt = some d → d.pt = pt ∧ ActM d t (nsq c) (2 * (gC k c).1) (2 * (gC k c).2)) ∧
    ((∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ FF (nsq c) (2 * (gC k c).1) (2 * (gC k c).2) u) ∨ ∃ d, actOf e k pt = some d ∧ d.cut = true) := by
  obtain ⟨ha, hb⟩ := forms_spec h hk
  have n0 : 0 ≤ nsq c := by unfold nsq; positivity
  have hab := cs (sym_gC k) c
  have fa : e.far = true → ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ FF (nsq c) (2 * (gC k c).1) (2 * (gC k c).2) u := fun hf u _ => good_far (h.far hf) (hab u)
  obtain ⟨lo, hi, nf, af, bf, C, q⟩ := actOf_eq e k pt
  rw [q]; clear q
  generalize (forms e k).1 = a at ha ⊢
  generalize (forms e k).2 = b at hb ⊢
  split_ifs with h1 h2
  · exact ⟨fun d hd => (by cases hd), Or.inl (fa (by rw [Bool.and_eq_true] at h1; exact h1.1))⟩
  · refine ⟨fun d hd => (by cases hd), Or.inl ?_⟩
    rw [Bool.and_eq_true, Bool.or_eq_true] at h2
    rcases h2.1 with h | h'
    · exact fa h
    · exact fun u hu => never_spec ht h.hN ha hb n0 hab h' u hu
  · refine ⟨fun d hd => ?_, ?_⟩
    · rw [Option.some.injEq] at hd; subst hd
      exact ⟨rfl, h.hN, ha, hb, n0⟩
    · by_cases hn : (e.far || never e.N a b) = true
      · left; rw [Bool.or_eq_true] at hn
        rcases hn with h | h'
        · exact fa h
        · exact fun u hu => never_spec ht h.hN ha hb n0 hab h' u hu
      · right; exact ⟨_, rfl, by simpa using hn⟩

/-- the discs of a partner `x` (after the shift) -/
structure POK (P : Array Dsc) (t : Fin 4 → ℝ) (x : PQ) : Prop where
  mem : ∀ e ∈ P, ∃ j < 13, DOK e t (x + off13 j)
  cov : ∀ j < 13, ∃ e ∈ P, DOK e t (x + off13 j)

theorem mem_get {A : Array Act} {i : ℕ} (hi : i < A.size) : A[i]! ∈ A := by rw [getElem!_pos A i hi]; exact Array.getElem_mem hi
theorem get_mem {A : Array Act} {d : Act} (h : d ∈ A) : ∃ i < A.size, A[i]! = d := by
  obtain ⟨i, hi, e⟩ := Array.getElem_of_mem h
  exact ⟨i, hi, by rw [getElem!_pos A i hi]; exact e⟩

theorem aok (ht : Cube t) {PX PY : Array Dsc} {x y : PQ} (hX : POK PX t x) (hY : POK PY t y) {k : ℕ} (hk : k < 12) :
    AOK (acts PX PY k) t (fun j => nsq (x + off13 j)) (fun j => 2 * (gC k (x + off13 j)).1) (fun j => 2 * (gC k (x + off13 j)).2)
      (fun j => nsq (y + off13 j)) (fun j => 2 * (gC k (y + off13 j)).1) (fun j => 2 * (gC k (y + off13 j)).2) := by
  have M : ∀ d, d ∈ acts PX PY k ↔ (∃ e ∈ PX, actOf e k 0 = some d) ∨ ∃ e ∈ PY, actOf e k 1 = some d := fun d => by
    unfold acts; simp only [Array.mem_append, Array.mem_filterMap]
  refine ⟨fun i hi => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rcases (M _).1 (mem_get hi) with ⟨e, he, h⟩ | ⟨e, he, h⟩
    · obtain ⟨j, hj, hd⟩ := hX.mem e he
      obtain ⟨p, m⟩ := (actOf_spec ht hd hk 0).1 _ h
      exact Or.inl ⟨p, j, hj, m⟩
    · obtain ⟨j, hj, hd⟩ := hY.mem e he
      obtain ⟨p, m⟩ := (actOf_spec ht hd hk 1).1 _ h
      exact Or.inr ⟨p, j, hj, m⟩
  · obtain ⟨e, he, hd⟩ := hX.cov j hj
    obtain ⟨s1, s2⟩ := actOf_spec ht hd hk 0
    refine s2.imp id fun ⟨d, h, hc⟩ => ?_
    obtain ⟨i, hi, q⟩ := get_mem ((M d).2 (Or.inl ⟨e, he, h⟩))
    exact ⟨i, hi, by rw [q]; exact hc, by rw [q]; exact (s1 d h).2⟩
  · obtain ⟨e, he, hd⟩ := hY.cov j hj
    obtain ⟨s1, s2⟩ := actOf_spec ht hd hk 1
    refine s2.imp id fun ⟨d, h, hc⟩ => ?_
    obtain ⟨i, hi, q⟩ := get_mem ((M d).2 (Or.inr ⟨e, he, h⟩))
    exact ⟨i, hi, by rw [q]; exact hc, by rw [q]; exact (s1 d h).2⟩

/-! ### Partners -/
/-- the disc `j` of a partner -/
def dscOf (p1 p2 : TM) (z0 : ℕ) (N0 : TM) (j : ℕ) : Dsc :=
  let e := offA[j]!
  let q1 := p1.addc e.1; let q2 := p2.addc e.2
  let N := if j == z0 then N0 else nsqT q1 q2
  let r := Float.sqrt (toF N.c)
  ⟨q1, q2, N, Float.atan2 (k1p7320508075688772 * toF q2.c) (toF q1.c) * 6 / pi', if r < 2 then Float.acos (r / 2) * 6 / pi' else 0,
      farT N q1 q2, (q1.muli two8, q2.muli two8), (q1.add (q2.muli three), q2.sub q1), ((q2.muli three).sub q1, (q1.add q2).neg)⟩
theorem mkPar_mem (p1 p2 : TM) (z0 : ℕ) (N0 : TM) (e : Dsc) : e ∈ mkPar p1 p2 z0 N0 ↔ ∃ j < 13, e = dscOf p1 p2 z0 N0 j := by
  have k : mkPar p1 p2 z0 N0 = (List.range 13).foldl (fun o j => o.push (dscOf p1 p2 z0 N0 j)) #[] := by
    unfold mkPar
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.size, List.range_eq_range']
    rfl
  rw [k]
  have g : ∀ (l : List ℕ) (o : Array Dsc), e ∈ l.foldl (fun o j => o.push (dscOf p1 p2 z0 N0 j)) o ↔ e ∈ o ∨ ∃ j ∈ l, e = dscOf p1 p2 z0 N0 j := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => intro o; rw [List.foldl_cons, ih]; simp [or_assoc]
  rw [g]; simp

theorem offA_spec {j : ℕ} (hj : j < 13) : ((offA[j]!).1.z : ℝ) / 2 ^ 26 = (off13 j).1 ∧ ((offA[j]!).2.z : ℝ) / 2 ^ 26 = (off13 j).2 := by
  have k : ∀ {x : I64 BB} {m : ℤ} {r : ℝ}, x.z = m → (m : ℝ) = r * 2 ^ 26 → (x.z : ℝ) / 2 ^ 26 = r := fun h e => by rw [h, e]; field_simp
  interval_cases j
  · exact ⟨k (m := 0) (by decide) (by norm_num [off13]), k (m := 0) (by decide) (by norm_num [off13])⟩
  · exact ⟨k (m := 134217728) (by decide) (by norm_num [off13]), k (m := 0) (by decide) (by norm_num [off13])⟩
  · exact ⟨k (m := -134217728) (by decide) (by norm_num [off13]), k (m := 0) (by decide) (by norm_num [off13])⟩
  · exact ⟨k (m := 67108864) (by decide) (by norm_num [off13]), k (m := 67108864) (by decide) (by norm_num [off13])⟩
  · exact ⟨k (m := -67108864) (by decide) (by norm_num [off13]), k (m := 67108864) (by decide) (by norm_num [off13])⟩
  · exact ⟨k (m := 67108864) (by decide) (by norm_num [off13]), k (m := -67108864) (by decide) (by norm_num [off13])⟩
  · exact ⟨k (m := -67108864) (by decide) (by norm_num [off13]), k (m := -67108864) (by decide) (by norm_num [off13])⟩
  · exact ⟨k (m := 201326592) (by decide) (by norm_num [off13]), k (m := 67108864) (by decide) (by norm_num [off13])⟩
  · exact ⟨k (m := 201326592) (by decide) (by norm_num [off13]), k (m := -67108864) (by decide) (by norm_num [off13])⟩
  · exact ⟨k (m := -201326592) (by decide) (by norm_num [off13]), k (m := 67108864) (by decide) (by norm_num [off13])⟩
  · exact ⟨k (m := -201326592) (by decide) (by norm_num [off13]), k (m := -67108864) (by decide) (by norm_num [off13])⟩
  · exact ⟨k (m := 0) (by decide) (by norm_num [off13]), k (m := 134217728) (by decide) (by norm_num [off13])⟩
  · exact ⟨k (m := 0) (by decide) (by norm_num [off13]), k (m := -134217728) (by decide) (by norm_num [off13])⟩

theorem dok_mk (ht : Cube t) {q1 q2 N : TM} {c : PQ} (mN : Mem N t (nsq c)) (m1 : Mem q1 t c.1) (m2 : Mem q2 t c.2) (ph th : Float) :
    DOK ⟨q1, q2, N, ph, th, farT N q1 q2, (q1.muli two8, q2.muli two8), (q1.add (q2.muli three), q2.sub q1), ((q2.muli three).sub q1, (q1.add q2).neg)⟩ t c where
  hN := mN
  a0 := (m1.muli two8).to (by rw [z_two8]; ring)
  b0 := (m2.muli two8).to (by rw [z_two8]; ring)
  a1 := (m1.add (m2.muli three)).to (by rw [z_three]; ring)
  b1 := m2.sub m1
  a2 := ((m2.muli three).sub m1).to (by rw [z_three]; ring)
  b2 := (m1.add m2).neg
  far := farT_spec ht mN m1 m2
theorem dscOf_ok (ht : Cube t) {q1 q2 N0 : TM} {z0 : ℕ} {x : PQ} (h1 : Mem q1 t x.1) (h2 : Mem q2 t x.2) (h0 : z0 < 13 → Mem N0 t (nsq (x + off13 z0))) {j : ℕ} (hj : j < 13) :
    DOK (dscOf q1 q2 z0 N0 j) t (x + off13 j) := by
  obtain ⟨o1, o2⟩ := offA_spec hj
  have m1 : Mem (q1.addc (offA[j]!).1) t (x + off13 j).1 := (h1.addc _).to (by rw [o1]; rfl)
  have m2 : Mem (q2.addc (offA[j]!).2) t (x + off13 j).2 := (h2.addc _).to (by rw [o2]; rfl)
  have mN : Mem (if j == z0 then N0 else nsqT (q1.addc (offA[j]!).1) (q2.addc (offA[j]!).2)) t (nsq (x + off13 j)) := by
    split_ifs with h
    · rw [beq_iff_eq] at h; subst h; exact h0 hj
    · exact nsqT_mem ht m1 m2
  unfold dscOf; simp only []
  exact dok_mk ht mN m1 m2 _ _

/-- the shift is a lattice vector -/
theorem latOK_spec {d1 d2 : I64 BB} (h : latOK d1 d2 = true) : ∃ i j : ℤ, ((d1.z : ℝ) / 2 ^ 26, (d2.z : ℝ) / 2 ^ 26) = latPt i j := by
  unfold latOK at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e1 : d1.z.tmod 67108864 = 0 := by have := congrArg Int64.toInt h1; rwa [Int64.toInt_mod] at this
  have e2 : d2.z.tmod 67108864 = 0 := by have := congrArg Int64.toInt h2; rwa [Int64.toInt_mod] at this
  have e3 : (d1.z - d2.z).tmod 134217728 = 0 := by
    have := congrArg Int64.toInt h3; rw [Int64.toInt_mod] at this
    have s := z_sub d1 d2 (by decide)
    rw [← s]; exact this
  obtain ⟨a, ha⟩ := Int.dvd_of_tmod_eq_zero e1
  obtain ⟨b, hb⟩ := Int.dvd_of_tmod_eq_zero e2
  obtain ⟨c, hc⟩ := Int.dvd_of_tmod_eq_zero e3
  refine ⟨c, b, ?_⟩
  have : a = 2 * c + b := by omega
  rw [ha, hb, this]; unfold latPt
  ext <;> push_cast <;> field_simp <;> ring

/-- the number of the disc of the point itself -/
theorem z0_spec (d : I64 BB × I64 BB) : ∀ z : ℕ, (Id.run do
      let mut z := 99
      for j in [0:13] do
        let e := offA[j]!
        if e.1.v == d.1.v && e.2.v == d.2.v then z := j
      return z) = z → z < 13 → (offA[z]!).1.v = d.1.v ∧ (offA[z]!).2.v = d.2.v := by
  intro z hz h13
  have k : (List.range 13).foldl (fun z j => if (offA[j]!).1.v == d.1.v && (offA[j]!).2.v == d.2.v then j else z) 99 = z := by
    rw [← hz]
    have y : ∀ (c : Prop) [Decidable c] (a b : ℕ), (if c then pure (ForInStep.yield a) else pure (ForInStep.yield b) : Id (ForInStep ℕ)) = pure (ForInStep.yield (if c then a else b)) :=
      fun c _ a b => by split_ifs <;> rfl
    simp only [y, List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range_eq_range']
    rfl
  have g : ∀ (l : List ℕ) (z : ℕ), (z < 13 → (offA[z]!).1.v = d.1.v ∧ (offA[z]!).2.v = d.2.v) →
      let r := l.foldl (fun z j => if (offA[j]!).1.v == d.1.v && (offA[j]!).2.v == d.2.v then j else z) z
      r < 13 → (offA[r]!).1.v = d.1.v ∧ (offA[r]!).2.v = d.2.v := by
    intro l; induction l with
    | nil => intro z h; exact h
    | cons a l ih =>
      intro z h; refine ih _ ?_
      beta_reduce
      split_ifs with c
      · intro _; simpa using c
      · exact h
  have := g (List.range 13) 99 (by omega)
  rw [k] at this; exact this h13

/-- **a partner**: shifted by a lattice vector it has `nsq ≤ 2`, and the program has its discs -/
theorem par_spec (ht : Cube t) {p1 p2 ZZ : TM} {sg : Bool} {P : Array Dsc} (h : par p1 p2 sg ZZ = some P) {x : PQ} (h1 : Mem p1 t x.1) (h2 : Mem p2 t x.2)
    (hZ : sg = true → Mem ZZ t (nsq x)) : ∃ (x' : PQ) (i j : ℤ), x = x' + latPt i j ∧ nsq x' ≤ 2 ∧ POK P t x' := by
  unfold par at h; simp only [] at h
  generalize red p1 p2 = d at h
  split at h
  swap
  · cases h
  rename_i c
  simp only [Bool.and_eq_true, decide_eq_true_iff] at c
  obtain ⟨⟨hl, ho⟩, hi⟩ := c
  obtain ⟨i, j, hij⟩ := latOK_spec hl
  have m1 : Mem (p1.sub (TM.cst d.1)) t (x - latPt i j).1 := (h1.sub (mem_cst d.1)).to (by rw [← hij]; rfl)
  have m2 : Mem (p2.sub (TM.cst d.2)) t (x - latPt i j).2 := (h2.sub (mem_cst d.2)).to (by rw [← hij]; rfl)
  refine ⟨x - latPt i j, i, j, (sub_add_cancel _ _).symm, ?_, ?_⟩
  · have l := (nsqT_mem ht m1 m2).le_hi ht ho
    have k := Int64.le_iff_toInt_le.1 hi
    have e : (134217728 : Int64).toInt = 134217728 := by decide
    rw [e] at k
    have k : (((nsqT (p1.sub (TM.cst d.1)) (p2.sub (TM.cst d.2))).hi.z : ℤ) : ℝ) ≤ 134217728 := by exact_mod_cast k
    have := l.trans k
    norm_num at this; linarith
  · rw [Option.some.injEq] at h; subst h
    generalize hz : (if sg = true then _ else 99 : ℕ) = z0
    have h0 : z0 < 13 → Mem ZZ t (nsq (x - latPt i j + off13 z0)) := fun h13 => by
      cases sg
      · rw [if_neg (by decide)] at hz; omega
      · rw [if_pos rfl] at hz
        obtain ⟨k1, k2⟩ := z0_spec d z0 hz h13
        obtain ⟨o1, o2⟩ := offA_spec h13
        have e : off13 z0 = latPt i j := by
          rw [← hij]; ext
          · rw [← o1]; unfold z; rw [k1]
          · rw [← o2]; unfold z; rw [k2]
        rw [e, sub_add_cancel]; exact hZ rfl
    refine ⟨fun e he => ?_, fun j hj => ⟨_, (mkPar_mem _ _ _ _ _).2 ⟨j, hj, rfl⟩, dscOf_ok ht m1 m2 h0 hj⟩⟩
    obtain ⟨j, hj, rfl⟩ := (mkPar_mem _ _ _ _ _).1 he
    exact ⟨j, hj, dscOf_ok ht m1 m2 h0 hj⟩

/-! ### Corners -/
theorem fDN_add_lat (k : Fin 2) (x y : PQ) (i j : ℤ) : fDN k (x + latPt i j) y = fDN k x y := by
  unfold fDN; rw [OneB.fM_add_lat, OneB.fN_add_lat]
theorem Fp_add_lat (x y : PQ) (i j k l : ℤ) : Fp (x + latPt i j) (y + latPt k l) = Fp x y := by
  unfold Fp Pr; simp only [fDN_add_lat]

theorem sums_le (ht : Cube t) {PX PY : Array Dsc} {x y : PQ} (hX : POK PX t x) (hY : POK PY t y) (hx : nsq x ≤ 2) (hy : nsq y ≤ 2) {n : ℕ} {R : TM}
    (h : Sums Pgen PX PY n R) : n ≤ 12 → R.ok = true → 2 * ∑ k ∈ range n, ∫ u in (0 : ℝ)..1, Jd (gC k x) (gC k y) u ≤ R.up t / 2 ^ 8 := by
  induction h with
  | zero => intro _ _; unfold TM.up ev; simp [TM.cst, TM.zz, I64.z]
  | @succ n R r _ hr ih =>
    intro hn ho
    obtain ⟨o1, o2, e⟩ := up_add (t := t) ho
    have a := ih (by omega) o1
    have b := (hr t ht _ _ _ _ _ _ _ _ (pd13 (sym_gC n) hx) (pd13 (sym_gC n) hy) (aok ht hX hY (by omega))).2 o2
    have e1 : uR p1 = 1 := by unfold uR; simp [I64.z]; norm_num
    rw [e1] at b
    rw [e, Finset.sum_range_succ]; linarith

theorem Fp_charts (x y : PQ) : Fp x y = κ / 3 * ∑ k ∈ range 12, ∫ u in (0 : ℝ)..1, Jd (gC k x) (gC k y) u := by
  rw [Fp_eq]; simp only [(Gh_eq _ _).2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gC]
  norm_num only [Function.comp, if_true, if_false]
  ring

/-- **a corner** -/
theorem corner_le (ht : Cube t) {PX PY : Array Dsc} {x y x' y' : PQ} {i j k l : ℤ} (ex : x = x' + latPt i j) (ey : y = y' + latPt k l) (hx : nsq x' ≤ 2) (hy : nsq y' ≤ 2)
    (hX : POK PX t x') (hY : POK PY t y') {R : TM} (h : Sums Pgen PX PY 12 R) (ho : R.ok = true) : Fp x y ≤ κ / 6 * (R.up t / 2 ^ 8) := by
  rw [ex, ey, Fp_add_lat, Fp_charts]
  have s := sums_le ht hX hY hx hy h le_rfl ho
  have k0 : 0 ≤ κ := by unfold κ; positivity
  have := mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ κ / 6)
  linarith

/-- **the checker of a cell is sound** -/
theorem cell_sound {X1 X2 W1 W2 Z : TM} {single : Bool} {tol : Float} {c : CellR Pgen X1 X2 W1 W2 Z single} (h : cellG X1 X2 W1 W2 Z single tol = some c)
    {t : Fin 4 → ℝ} (ht : Cube t) {x w : PQ} {z : ℝ} (hx1 : Mem X1 t x.1) (hx2 : Mem X2 t x.2) (hw1 : Mem W1 t w.1) (hw2 : Mem W2 t w.2) (hz : Mem Z t z)
    (hzw : nsq w = z ^ 2) (hR : c.R.ok = true) :
    (if single then Fp x w else Hs x w) ≤ κ / 6 * (c.R.up t / 2 ^ 8) := by
  have zz : Mem Z.sqr t (nsq w) := (hz.sqr ht).to hzw.symm
  have nn : nsq (-w) = nsq w := by unfold nsq; simp
  obtain ⟨x', i1, j1, ex, nx, kx⟩ := par_spec ht c.hX hx1 hx2 (fun h => by cases h)
  obtain ⟨w', i2, j2, ew, nw, kw⟩ := par_spec ht c.hW hw1 hw2 (fun _ => zz)
  have e := c.hR
  cases single
  · rw [if_neg (by decide)] at e ⊢
    obtain ⟨m', i3, j3, em, nm, km⟩ := par_spec ht (x := -w) (c.hM rfl) hw1.neg hw2.neg (fun _ => by rw [nn]; exact zz)
    obtain ⟨y', i4, j4, ey, ny, ky⟩ := par_spec ht (x := x - w) (c.hY rfl) (hx1.sub hw1) (hx2.sub hw2) (fun h => by cases h)
    rw [e] at hR ⊢
    obtain ⟨o1, o2, e1⟩ := up_add (t := t) hR
    obtain ⟨o3, o4, e2⟩ := up_add (t := t) o1
    have a := corner_le ht ex ew nx nw kx kw c.ha o3
    have b := corner_le ht ey em ny nm ky km (c.hb rfl) o4
    have d := corner_le ht ex ey nx ny kx ky (c.hc rfl) o2
    rw [e1, e2]; unfold Hs; linarith
  · rw [if_pos rfl] at e ⊢
    rw [e] at hR ⊢
    exact corner_le ht ex ew nx nw kx kw c.ha hR
end SigmaFifteen.FarR.Pair
#print axioms SigmaFifteen.FarR.Pair.cell_sound
