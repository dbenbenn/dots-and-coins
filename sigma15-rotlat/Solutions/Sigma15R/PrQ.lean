import Solutions.Sigma15R.PrNs
import Solutions.Sigma15R.PrQp
/-! # Pairs: the checker of a cell near lattice points is sound

A disc may be given up to a positive factor. `EOK e t s c`: the acts of the disc `e` hold the disc of the point `c`, scaled by `s`.
`parG_spec`: a partner, ordinary or with a scaled disc 0. `cellQ_sound`: the cell. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Pair
open MeasureTheory TM SigmaFourteen Finset SigmaFifteen SigmaFifteen.One
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64

/-- the lattice point of a scaled disc -/
def dP (S : Sing) : PQ := ((S.d.1.z : ℝ) / 2^26, (S.d.2.z : ℝ) / 2^26)
/-- the forms hold the disc of `p - dP S` up to a positive factor -/
def SingOK (S : Sing) (t : Fin 4 → ℝ) (p : PQ) : Prop := ∃ s : ℝ, 0 < s ∧ Mem S.N t (s * nsq (p - dP S)) ∧ Mem S.C1 t (s * (p - dP S).1) ∧ Mem S.C2 t (s * (p - dP S).2)
def SOK (o : Option Sing) (t : Fin 4 → ℝ) (p : PQ) : Prop := ∀ S, o = some S → SingOK S t p

variable {t : Fin 4 → ℝ}

/-! ### Factors -/
theorem FF_smul (s N a b u : ℝ) : FF (s * N) (s * a) (s * b) u = s * FF N a b u := by unfold FF; ring
/-- `Pd` does not change when each disc is multiplied by a positive factor -/
theorem _root_.SigmaFifteen.FarR.Pd.scale {x : PQ} {N a b : ℕ → ℝ} (h : Pd x N a b) {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j) :
    Pd x (fun j => σ j * N j) (fun j => σ j * a j) (fun j => σ j * b j) where
  n0 j hj := mul_nonneg (hσ j).le (h.n0 j hj)
  near j hj u s hs hf := by
    have := mul_lt_mul_of_pos_left (h.near j hj u s hs hf) (hσ j)
    refine lt_of_eq_of_lt ?_ this; ring
  bad j hj u hF s hs := by
    refine h.bad j hj u ?_ s hs
    rw [FF_smul] at hF
    by_contra c; push Not at c
    linarith [mul_nonneg (hσ j).le c]
  good u hu s hs := by
    refine h.good u (fun j hj => ?_) s hs
    have := hu j hj; rw [FF_smul] at this
    exact nonneg_of_mul_nonneg_right this (hσ j)

theorem rotL_it_smul (k : ℕ) (s : ℝ) (c : PQ) : rotL^[k] (s • c) = s • rotL^[k] c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    have e : rotL (s • c) = s • rotL c := by ext <;> simp only [rotL, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e, ih]
theorem gC_smul (k : ℕ) (s : ℝ) (c : PQ) : gC k (s • c) = s • gC k c := by
  unfold gC; split_ifs
  · exact rotL_it_smul k s c
  · simp only [Function.comp, rotL_it_smul]
    ext <;> simp [refL]

/-- `never_spec` for `n < 4` -/
theorem never_small (ht : Cube t) {N a b : TM} {n α β : ℝ} (hN : Mem N t n) (ha : Mem a t α) (hb : Mem b t β) (hn : 0 ≤ n) (h4 : n < 4)
    (h : never N a b = true) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ FF n α β u := by
  unfold never at h; rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exfalso
    rw [Bool.and_eq_true, decide_eq_true_iff, Int64.le_iff_toInt_le] at h
    have e : (268435456 : Int64).toInt = 268435456 := by decide
    have k := h.2; rw [e] at k
    have k : (268435456 : ℝ) ≤ N.lo.z := by exact_mod_cast k
    have l := hN.lo_le ht h.1
    norm_num at l; linarith
  · simp only [Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨⟨⟨oa, ob⟩, h0⟩, h1⟩ := h
    have a0 := ha.np ht oa h0
    have h1 := np_zR h1; rw [z_add] at h1; push_cast at h1
    have la := ha.le_hi ht oa; have lb := hb.le_hi ht ob
    norm_num at la lb
    have s : α + β ≤ 0 := by linarith
    have := mul_nonneg (rho_pos u).le hn
    unfold FF
    nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (neg_nonneg.2 a0), mul_nonneg hu.1 (neg_nonneg.2 s)]
  · exact goodI_spec ht hN ha hb hn (by decide) (by decide) h hu
  · rw [Bool.and_eq_true] at h
    exact goodAll_spec ht hN ha hb hn h.2 hu

/-! ### Discs up to a factor -/
/-- the acts of `e` hold the disc of `c`, scaled by `s`; without an act that is marked as cutting the disc never cuts -/
def EOK (e : Dsc) (t : Fin 4 → ℝ) (s : ℝ) (c : PQ) : Prop := ∀ k < 12, ∀ pt : ℕ,
  (∀ d, actOf e k pt = some d → d.pt = pt ∧ ActM d t (s * nsq c) (s * (2 * (gC k c).1)) (s * (2 * (gC k c).2))) ∧
    ((∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ FF (s * nsq c) (s * (2 * (gC k c).1)) (s * (2 * (gC k c).2)) u) ∨ ∃ d, actOf e k pt = some d ∧ d.cut = true)

theorem DOK.eok (ht : Cube t) {e : Dsc} {c : PQ} (h : DOK e t c) : EOK e t 1 c := fun k hk pt => by
  simp only [one_mul]; exact actOf_spec ht h hk pt

theorem scD_eok (ht : Cube t) {S : Sing} {s : ℝ} {c : PQ} (hs : 0 < s) (hN : Mem S.N t (s * nsq c)) (h1 : Mem S.C1 t (s * c.1)) (h2 : Mem S.C2 t (s * c.2))
    (h4 : s * nsq c < 4) : EOK (scD S) t s c := fun k hk pt => by
  have n0 : 0 ≤ s * nsq c := by unfold nsq; positivity
  -- the forms do not depend on `N`
  have D : DOK { scD S with N := TM.bad } t (s • c) :=
    { hN := fun h => by cases h
      a0 := (h1.muli two8).to (by rw [z_two8]; simp only [Prod.smul_fst, smul_eq_mul]; ring)
      b0 := (h2.muli two8).to (by rw [z_two8]; simp only [Prod.smul_snd, smul_eq_mul]; ring)
      a1 := (h1.add (h2.muli three)).to (by rw [z_three]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      b1 := h2.sub h1
      a2 := ((h2.muli three).sub h1).to (by rw [z_three]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      b2 := (h1.add h2).neg
      far := fun h => by cases h }
  obtain ⟨ha, hb⟩ := forms_spec D hk
  have ha : Mem (forms (scD S) k).1 t (s * (2 * (gC k c).1)) := TM.Mem.to ha (by rw [gC_smul]; simp only [Prod.smul_fst, smul_eq_mul]; ring)
  have hb : Mem (forms (scD S) k).2 t (s * (2 * (gC k c).2)) := TM.Mem.to hb (by rw [gC_smul]; simp only [Prod.smul_snd, smul_eq_mul]; ring)
  have hN : Mem (scD S).N t (s * nsq c) := hN
  have hf : (scD S).far = false := rfl
  clear D h1 h2
  obtain ⟨lo, hi, nf, af, bf, C, q⟩ := actOf_eq (scD S) k pt
  rw [q, hf]; clear q
  generalize (forms (scD S) k).1 = a at ha ⊢
  generalize (forms (scD S) k).2 = b at hb ⊢
  generalize (scD S).N = N at hN ⊢
  simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, if_false]
  split_ifs with h
  · rw [Bool.and_eq_true] at h
    exact ⟨fun d hd => (by cases hd), Or.inl fun u hu => never_small ht hN ha hb n0 h4 h.1 u hu⟩
  · refine ⟨fun d hd => ?_, ?_⟩
    · rw [Option.some.injEq] at hd; subst hd
      exact ⟨rfl, hN, ha, hb, n0⟩
    · by_cases hn : never N a b = true
      · exact Or.inl fun u hu => never_small ht hN ha hb n0 h4 hn u hu
      · exact Or.inr ⟨_, rfl, by simpa using hn⟩

/-- the discs of a partner `x` (after the shift), with factors -/
structure PGK (P : Array Dsc) (t : Fin 4 → ℝ) (σ : ℕ → ℝ) (x : PQ) : Prop where
  pos : ∀ j, 0 < σ j
  mem : ∀ e ∈ P, ∃ j < 13, EOK e t (σ j) (x + off13 j)
  cov : ∀ j < 13, ∃ e ∈ P, EOK e t (σ j) (x + off13 j)

theorem POK.pgk (ht : Cube t) {P : Array Dsc} {x : PQ} (h : POK P t x) : PGK P t (fun _ => 1) x where
  pos _ := one_pos
  mem e he := by obtain ⟨j, hj, d⟩ := h.mem e he; exact ⟨j, hj, d.eok ht⟩
  cov j hj := by obtain ⟨e, he, d⟩ := h.cov j hj; exact ⟨e, he, d.eok ht⟩

theorem aokG {PX PY : Array Dsc} {x y : PQ} {σ τ : ℕ → ℝ} (hX : PGK PX t σ x) (hY : PGK PY t τ y) {k : ℕ} (hk : k < 12) :
    AOK (acts PX PY k) t (fun j => σ j * nsq (x + off13 j)) (fun j => σ j * (2 * (gC k (x + off13 j)).1)) (fun j => σ j * (2 * (gC k (x + off13 j)).2))
      (fun j => τ j * nsq (y + off13 j)) (fun j => τ j * (2 * (gC k (y + off13 j)).1)) (fun j => τ j * (2 * (gC k (y + off13 j)).2)) := by
  have M : ∀ d, d ∈ acts PX PY k ↔ (∃ e ∈ PX, actOf e k 0 = some d) ∨ ∃ e ∈ PY, actOf e k 1 = some d := fun d => by
    unfold acts; simp only [Array.mem_append, Array.mem_filterMap]
  refine ⟨fun i hi => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rcases (M _).1 (mem_get hi) with ⟨e, he, h⟩ | ⟨e, he, h⟩
    · obtain ⟨j, hj, hd⟩ := hX.mem e he
      obtain ⟨p, m⟩ := (hd k hk 0).1 _ h
      exact Or.inl ⟨p, j, hj, m⟩
    · obtain ⟨j, hj, hd⟩ := hY.mem e he
      obtain ⟨p, m⟩ := (hd k hk 1).1 _ h
      exact Or.inr ⟨p, j, hj, m⟩
  · obtain ⟨e, he, hd⟩ := hX.cov j hj
    obtain ⟨s1, s2⟩ := hd k hk 0
    refine s2.imp id fun ⟨d, h, hc⟩ => ?_
    obtain ⟨i, hi, q⟩ := get_mem ((M d).2 (Or.inl ⟨e, he, h⟩))
    exact ⟨i, hi, by rw [q]; exact hc, by rw [q]; exact (s1 d h).2⟩
  · obtain ⟨e, he, hd⟩ := hY.cov j hj
    obtain ⟨s1, s2⟩ := hd k hk 1
    refine s2.imp id fun ⟨d, h, hc⟩ => ?_
    obtain ⟨i, hi, q⟩ := get_mem ((M d).2 (Or.inr ⟨e, he, h⟩))
    exact ⟨i, hi, by rw [q]; exact hc, by rw [q]; exact (s1 d h).2⟩

/-! ### Partners -/
theorem mkPar_eq (p1 p2 : TM) (z0 : ℕ) (N0 : TM) : mkPar p1 p2 z0 N0 = ((List.range 13).map (dscOf p1 p2 z0 N0)).toArray := by
  have k : mkPar p1 p2 z0 N0 = (List.range 13).foldl (fun o j => o.push (dscOf p1 p2 z0 N0 j)) #[] := by
    unfold mkPar
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.size, List.range_eq_range']
    rfl
  rw [k]
  have g : ∀ (l : List ℕ) (o : Array Dsc), l.foldl (fun o j => o.push (dscOf p1 p2 z0 N0 j)) o = o ++ (l.map (dscOf p1 p2 z0 N0)).toArray := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => intro o; rw [List.foldl_cons, ih]; apply Array.ext'; simp
  rw [g]; simp
theorem set_mem (p1 p2 : TM) (z0 : ℕ) (N0 : TM) (D e : Dsc) : e ∈ (mkPar p1 p2 z0 N0).set! 0 D ↔ e = D ∨ ∃ j < 13, j ≠ 0 ∧ e = dscOf p1 p2 z0 N0 j := by
  have r : List.range 13 = 0 :: (List.range 12).map Nat.succ := List.range_succ_eq_map
  rw [mkPar_eq, r]
  generalize dscOf p1 p2 z0 N0 = f
  have q : ((List.map f (0 :: (List.range 12).map Nat.succ)).toArray.set! 0 D) = (D :: ((List.range 12).map Nat.succ).map f).toArray := by
    apply Array.ext'; simp
  rw [q, List.mem_toArray, List.mem_cons]
  refine or_congr Iff.rfl ?_
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i + 1, by omega, by omega, rfl⟩
  · rintro ⟨j, hj, j0, rfl⟩; exact ⟨j, ⟨j - 1, by omega, by omega⟩, rfl⟩

/-- a form with `hi ≤ 2` -/
theorem le_two (ht : Cube t) {T : TM} {f : ℝ} (h : Mem T t f) (ho : T.ok = true) (hi : T.hi.v ≤ 134217728) : f ≤ 2 := by
  have l := h.le_hi ht ho
  have k := Int64.le_iff_toInt_le.1 hi
  have e : (134217728 : Int64).toInt = 134217728 := by decide
  rw [e] at k
  have k : ((T.hi.z : ℤ) : ℝ) ≤ 134217728 := by exact_mod_cast k
  have := l.trans k
  norm_num at this; linarith

/-- **a partner near a lattice point** -/
theorem parS_spec (ht : Cube t) {p1 p2 ZZ : TM} {sg : Bool} {S : Sing} {P : Array Dsc} (h : parS p1 p2 sg ZZ S = some P) {x : PQ} (h1 : Mem p1 t x.1) (h2 : Mem p2 t x.2)
    (hZ : sg = true → Mem ZZ t (nsq x)) (hS : SingOK S t x) : ∃ (x' : PQ) (i j : ℤ) (σ : ℕ → ℝ), x = x' + latPt i j ∧ nsq x' ≤ 2 ∧ PGK P t σ x' := by
  unfold parS at h; simp only [] at h
  generalize hz : (if sg = true then zIdx S.d else 99 : ℕ) = z0 at h
  split at h
  swap
  · cases h
  rename_i c
  simp only [Bool.and_eq_true, decide_eq_true_iff] at c
  obtain ⟨⟨⟨⟨⟨hl, ho⟩, hi⟩, so⟩, shi⟩, -⟩ := c
  obtain ⟨i, j, hij⟩ := latOK_spec hl
  have hd : dP S = latPt i j := hij
  have m1 : Mem (p1.sub (TM.cst S.d.1)) t (x - latPt i j).1 := (h1.sub (mem_cst S.d.1)).to (by rw [← hij]; rfl)
  have m2 : Mem (p2.sub (TM.cst S.d.2)) t (x - latPt i j).2 := (h2.sub (mem_cst S.d.2)).to (by rw [← hij]; rfl)
  obtain ⟨s, s0, sN, s1, s2⟩ := hS
  rw [hd] at sN s1 s2
  have h0 : z0 < 13 → Mem ZZ t (nsq (x - latPt i j + off13 z0)) := fun h13 => by
    cases sg
    · rw [if_neg (by decide)] at hz; omega
    · rw [if_pos rfl] at hz
      obtain ⟨k1, k2⟩ := z0_spec S.d z0 hz h13
      obtain ⟨o1, o2⟩ := offA_spec h13
      have e : off13 z0 = latPt i j := by
        rw [← hij]; ext
        · rw [← o1]; unfold z; rw [k1]
        · rw [← o2]; unfold z; rw [k2]
      rw [e, sub_add_cancel]; exact hZ rfl
  have E0 : EOK (scD S) t s (x - latPt i j + off13 0) := by
    rw [show off13 0 = 0 from rfl, add_zero]
    exact scD_eok ht s0 sN s1 s2 ((le_two ht sN so shi).trans_lt (by norm_num))
  rw [Option.some.injEq] at h; subst h
  refine ⟨x - latPt i j, i, j, fun j => if j = 0 then s else 1, (sub_add_cancel _ _).symm, le_two ht (nsqT_mem ht m1 m2) ho hi, ?_, ?_, ?_⟩
  · intro j; split_ifs
    · exact s0
    · exact one_pos
  · intro e he
    rcases (set_mem _ _ _ _ _ _).1 he with rfl | ⟨j, hj, j0, rfl⟩
    · exact ⟨0, by norm_num, by rw [if_pos rfl]; exact E0⟩
    · exact ⟨j, hj, by rw [if_neg j0]; exact (dscOf_ok ht m1 m2 h0 hj).eok ht⟩
  · intro j hj
    by_cases j0 : j = 0
    · subst j0; exact ⟨_, (set_mem _ _ _ _ _ _).2 (Or.inl rfl), by rw [if_pos rfl]; exact E0⟩
    · exact ⟨_, (set_mem _ _ _ _ _ _).2 (Or.inr ⟨j, hj, j0, rfl⟩), by rw [if_neg j0]; exact (dscOf_ok ht m1 m2 h0 hj).eok ht⟩

/-- **a partner** -/
theorem parG_spec (ht : Cube t) {p1 p2 ZZ : TM} {sg : Bool} {o : Option Sing} {P : Array Dsc} (h : parG p1 p2 sg ZZ o = some P) {x : PQ} (h1 : Mem p1 t x.1) (h2 : Mem p2 t x.2)
    (hZ : sg = true → Mem ZZ t (nsq x)) (hS : SOK o t x) : ∃ (x' : PQ) (i j : ℤ) (σ : ℕ → ℝ), x = x' + latPt i j ∧ nsq x' ≤ 2 ∧ PGK P t σ x' := by
  cases o with
  | none =>
    obtain ⟨x', i, j, e, n, k⟩ := par_spec ht h h1 h2 hZ
    exact ⟨x', i, j, _, e, n, k.pgk ht⟩
  | some S => exact parS_spec ht h h1 h2 hZ (hS S rfl)

theorem SOK.neg {o : Option Sing} {x : PQ} (h : SOK o t x) : SOK (o.map Sing.neg) t (-x) := fun S' e => by
  rw [Option.map_eq_some_iff] at e
  obtain ⟨S, hS, rfl⟩ := e
  obtain ⟨s, s0, sN, s1, s2⟩ := h S hS
  have d : -x - dP S.neg = -(x - dP S) := by
    ext <;> simp only [dP, Sing.neg, z_nw, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Int.cast_neg] <;> ring
  refine ⟨s, s0, ?_, ?_, ?_⟩
  · rw [d]; exact sN.to (by unfold nsq; simp only [Prod.fst_neg, Prod.snd_neg]; ring)
  · rw [d]; exact s1.neg.to (by simp only [Prod.fst_neg]; ring)
  · rw [d]; exact s2.neg.to (by simp only [Prod.snd_neg]; ring)

/-! ### Corners -/
theorem sumsG_le (ht : Cube t) {PX PY : Array Dsc} {x y : PQ} {σ τ : ℕ → ℝ} (hX : PGK PX t σ x) (hY : PGK PY t τ y) (hx : nsq x ≤ 2) (hy : nsq y ≤ 2) {n : ℕ} {R : TM}
    (h : Sums Pgen PX PY n R) : n ≤ 12 → R.ok = true → 2 * ∑ k ∈ range n, ∫ u in (0 : ℝ)..1, Jd (gC k x) (gC k y) u ≤ R.up t / 2 ^ 8 := by
  induction h with
  | zero => intro _ _; unfold TM.up ev; simp [TM.cst, TM.zz, I64.z]
  | @succ n R r _ hr ih =>
    intro hn ho
    obtain ⟨o1, o2, e⟩ := up_add (t := t) ho
    have a := ih (by omega) o1
    have b := (hr t ht _ _ _ _ _ _ _ _ ((pd13 (sym_gC n) hx).scale hX.pos) ((pd13 (sym_gC n) hy).scale hY.pos) (aokG hX hY (by omega))).2 o2
    have e1 : uR p1 = 1 := by unfold uR; simp [I64.z]; norm_num
    rw [e1] at b
    rw [e, Finset.sum_range_succ]; linarith

theorem cornerG_le (ht : Cube t) {PX PY : Array Dsc} {x y x' y' : PQ} {i j k l : ℤ} {σ τ : ℕ → ℝ} (ex : x = x' + latPt i j) (ey : y = y' + latPt k l) (hx : nsq x' ≤ 2)
    (hy : nsq y' ≤ 2) (hX : PGK PX t σ x') (hY : PGK PY t τ y') {R : TM} (h : Sums Pgen PX PY 12 R) (ho : R.ok = true) : Fp x y ≤ κ / 6 * (R.up t / 2 ^ 8) := by
  rw [ex, ey, Fp_add_lat, Fp_charts]
  have s := sumsG_le ht hX hY hx hy h le_rfl ho
  have k0 : 0 ≤ κ := by unfold κ; positivity
  have := mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ κ / 6)
  linarith

/-- **the checker of a cell near lattice points is sound** -/
theorem cellQ_sound {X1 X2 W1 W2 Z : TM} {sX sW sY : Option Sing} {single : Bool} {tol : Float} {c : CellG Pgen X1 X2 W1 W2 Z sX sW sY single}
    (h : cellQ Pgen rules_gen p0_gen X1 X2 W1 W2 Z sX sW sY single tol = some c) {t : Fin 4 → ℝ} (ht : Cube t) {x w : PQ} {z : ℝ}
    (hx1 : Mem X1 t x.1) (hx2 : Mem X2 t x.2) (hw1 : Mem W1 t w.1) (hw2 : Mem W2 t w.2) (hz : Mem Z t z) (hzw : nsq w = z ^ 2)
    (hsX : SOK sX t x) (hsW : SOK sW t w) (hsY : SOK sY t (x - w)) (hR : c.R.ok = true) :
    (if single then Fp x w else Hs x w) ≤ κ / 6 * (c.R.up t / 2 ^ 8) := by
  have zz : Mem Z.sqr t (nsq w) := (hz.sqr ht).to hzw.symm
  have nn : nsq (-w) = nsq w := by unfold nsq; simp
  obtain ⟨x', i1, j1, σ1, ex, nx, kx⟩ := parG_spec ht c.hX hx1 hx2 (fun h => by cases h) hsX
  obtain ⟨w', i2, j2, σ2, ew, nw, kw⟩ := parG_spec ht c.hW hw1 hw2 (fun _ => zz) hsW
  have e := c.hR
  cases single
  · rw [if_neg (by decide)] at e ⊢
    obtain ⟨m', i3, j3, σ3, em, nm, km⟩ := parG_spec ht (x := -w) (c.hM rfl) hw1.neg hw2.neg (fun _ => by rw [nn]; exact zz) hsW.neg
    obtain ⟨y', i4, j4, σ4, ey, ny, ky⟩ := parG_spec ht (x := x - w) (c.hY rfl) (hx1.sub hw1) (hx2.sub hw2) (fun h => by cases h) hsY
    rw [e] at hR ⊢
    obtain ⟨o1, o2, e1⟩ := up_add (t := t) hR
    obtain ⟨o3, o4, e2⟩ := up_add (t := t) o1
    have a := cornerG_le ht ex ew nx nw kx kw c.ha o3
    have b := cornerG_le ht ey em ny nm ky km (c.hb rfl) o4
    have d := cornerG_le ht ex ey nx ny kx ky (c.hc rfl) o2
    rw [e1, e2]; unfold Hs; linarith
  · rw [if_pos rfl] at e ⊢
    rw [e] at hR ⊢
    exact cornerG_le ht ex ew nx nw kx kw c.ha hR
end SigmaFifteen.FarR.Pair
#print axioms SigmaFifteen.FarR.Pair.cellQ_sound
