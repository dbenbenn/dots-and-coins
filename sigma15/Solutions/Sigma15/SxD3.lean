import Solutions.Sigma15.SxD2
/-!
# The loops over pairs and disks: `SpecRegion` from `SpecArr`
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num hiding Fmt posE endP endOK
open SigmaFifteen.NF.Rg
open SigmaFifteen.Num.Rg (Yof Pts nb)
open MeasureTheory SigmaFourteen Arcs
open SigmaFifteen.NF (Fmt posE endP endOK)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {S : Set (PQ × ℝ × ℝ)} {φ : Ω → ℝ × ℝ} {C : Cell} {F : Fmt}

/-! ### Deposits of single disks -/
section
variable (hA : SpecArr) (hF : F.OK) (hL : Law μ S E φ) (hR : Pts μ E (Yof S)) {ix g h : ℕ} {r : Rc} (D : RD F C S ix r g h) (H : RcOK F C S ix r) {X : Array ℕ} {z : ℝ → ℤ → ℝ} {w : ℕ} {σ : Bool}
include hF hL D H hA
omit H in
theorem dE_eq (p : ℝ) (i : ℤ) : dE F C μ E g p i = dg μ F.n (fun ω => ze F C ix r.sl r.eh p (E ω)) i ∧ dB F C μ E g p i = dg μ F.n (fun ω => zs F C ix r.sl r.eh p (E ω)) i := by
  unfold dE dB gze gzs; rw [D.gi, D.sl, D.eh]; exact ⟨rfl, rfl⟩
theorem GX.ends (k1 : r.kind = 1) (hX : GX F X z) : GX F (Sx.uend F.n F.T w σ r.s X) (fun p i => z p i + sgn σ * w * dB F C μ E g p i) ∧
    GX F (Sx.uend F.n F.T w (!σ) r.e X) (fun p i => z p i + sgn σ * w * -dE F C μ E g p i) := by
  obtain ⟨hs, ks, he, ke, e1, e2, e3, e4, e5, e6, e7⟩ := H.lin k1
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := H.ord (by omega)
  have tu : 2 ^ 44 ≤ 4 * NF.TU := by rw [← TU_eq_nf]; norm_num [TU]
  have l1 := e1.lohi; have l2 := e2.lohi
  have G1 := (NF.good_zero hF).uend hF (μ := μ) true e1.ok (by omega) (by omega) hL.law (z := fun p ω => zs F C ix r.sl r.eh p (E ω)) (fun p => (measurable_zs _ _ _ _ _ _).comp hL.meas)
    fun p hp => hL.mem.mono fun ω h => (e7 _ _ _ h p hp).1
  have G2 := (NF.good_zero hF).uend hF (μ := μ) false e2.ok (by omega) (by omega) hL.law (z := fun p ω => ze F C ix r.sl r.eh p (E ω)) (fun p => (measurable_ze _ _ _ _ _ _).comp hL.meas)
    fun p hp => hL.mem.mono fun ω h => (e7 _ _ _ h p hp).2
  constructor
  · exact (GX.op ((hA F hF w σ true).2.1 _ _ _ e1) G1 hX).congr fun p _ i => by rw [(dE_eq hA hF hL D p i).2]; simp [sgn]
  · exact (GX.op ((hA F hF w σ false).2.1 _ _ _ e2) G2 hX).congr fun p _ i => by rw [(dE_eq hA hF hL D p i).1]; simp [sgn]
include hR
theorem GX.cru (h0 : r.kind ≠ 0) (hX : GX F X z) :
    GX F (Sx.ucrude F.n F.T w (!σ) r.sl r.sh r.el r.eh X) fun p i => z p i + sgn σ * w * -(dE F C μ E g p i - dB F C μ E g p i) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := H.ord h0
  have K := dep_crude (μ := μ) (E := E) hR hF (H.rng h0) o1 o2 o5 (by omega) o6 NF.Acc.zero 0 _ (NF.good_zero hF)
  exact (GX.op ((hA F hF w σ false).2.2.1 _ _ _ _) K hX).congr fun p _ i => by rw [(dE_eq hA hF hL D p i).1, (dE_eq hA hF hL D p i).2]; simp [sgn]
theorem GX.tan (k2 : r.kind = 2) (hX : GX F X z) :
    GX F (Sx.utanA F.n F.T w (!σ) r.t (rts r.t) X) fun p i => z p i + sgn σ * w * -(dE F C μ E g p i - dB F C μ E g p i) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := H.ord (by omega)
  obtain ⟨t1, t2, t3, t4, t5, t6, u, hu, key⟩ := H.tan k2
  have tu : 2 ^ 44 ≤ 4 * NF.TU := by rw [← TU_eq_nf]; norm_num [TU]
  have T0 := hF.rT_pos
  have K := (NF.good_zero hF).utan hF (μ := μ) false t1 t2 (by omega) (by omega) (by omega) t6 hL.law hu (s := fun p ω => zs F C ix r.sl r.eh p (E ω)) (e := fun p ω => ze F C ix r.sl r.eh p (E ω))
    (fun p => (measurable_zs _ _ _ _ _ _).comp hL.meas) (fun p => (measurable_ze _ _ _ _ _ _).comp hL.meas) fun p hp => hL.mem.mono fun ω h => by
      obtain ⟨r1, r2, r3, r4, r5⟩ := H.rng (by omega) _ ⟨_, _, h⟩ p hp
      refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) T0.le) r1, r4.trans ?_, ?_⟩
      · rw [div_le_iff₀ T0, mul_assoc, mul_comm (F.n : ℝ), hF.rTnR]
        exact_mod_cast (by omega : r.eh ≤ 4 * NF.TU)
      · obtain ⟨c, τ, s1, s2, H⟩ := key _ _ _ h p hp
        refine ⟨c, τ, s1, s2, H.imp (fun h => ⟨h.1, h.2.1.trans h.2.2.symm⟩) fun h => ⟨h.1, ?_, ?_⟩⟩
        · rw [h.2.1]; field_simp
        · rw [h.2.2]; field_simp
  exact (GX.op ((hA F hF w σ false).2.2.2.1 _) K hX).congr fun p _ i => by rw [(dE_eq hA hF hL D p i).1, (dE_eq hA hF hL D p i).2]; simp [sgn]
end

/-! ### The loop over pairs -/
theorem pairU_down (n T w : ℕ) (σ : Bool) (ka kb : ℕ) (a b : Rc) (ua ub : ℕ) (c : Array Bool) (A : Array ℕ) : (pairU n T w σ ka kb a b ua ub c A false).ok = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  unfold pairU at h; dsimp only at h
  split_ifs at h <;> exact absurd h Bool.false_ne_true
section
variable (hA : SpecArr) (hF : F.OK) (hL : Law μ S E φ) (hR : Pts μ E (Yof S)) {J : Finset ℕ} {g h : ℕ → ℕ} {R : Array Rc} {ix : ℕ → ℕ} {nx : ℕ → ℕ → ℕ}
  (hJ : ∀ j, j ∈ J ↔ j < R.size ∧ R[j]!.kind ≠ 0)
  (hD : ∀ j ∈ J, RD F C S (ix j) R[j]! (g j) (h j)) (hr : ∀ j ∈ J, RcOK F C S (ix j) R[j]!) {w : ℕ} {σ : Bool} {a : ℝ → ℤ → ℝ}
/-- the pairs -/
def PK (J : Finset ℕ) (nx : ℕ → ℕ → ℕ) (K : ℕ) : Finset ℕ := (Finset.range (3 * K)).filter fun m => m / 3 ∈ J ∧ nx (m / 3) (m % 3) ∈ J
def pT (g : ℕ → ℕ) (nx : ℕ → ℕ → ℕ) (m : ℕ) : ℕ × ℕ := NF.Rg.tr (g (m / 3)) (g (nx (m / 3) (m % 3)))
def pL (F : Fmt) (C : Cell) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → PQ) (g : ℕ → ℕ) (nx : ℕ → ℕ → ℕ) (m : ℕ) (p : ℝ) (i : ℤ) : ℝ :=
  LS F C μ E (g (m / 3)) (g (nx (m / 3) (m % 3))) (pT g nx m).1 (pT g nx m).2 p i
/-- after the pairs before `m` -/
def InvP (F : Fmt) (C : Cell) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → PQ) (S : Set (PQ × ℝ × ℝ)) (J : Finset ℕ) (g : ℕ → ℕ) (nx : ℕ → ℕ → ℕ) (K w : ℕ) (σ : Bool) (a : ℝ → ℤ → ℝ) (m : ℕ) (s : Pst) : Prop :=
  s.ok = true → s.c.size = 2 * K ∧ (∀ x ∈ PK J nx K, x < m → PairF C (Yof S) (g (x / 3)) (g (nx (x / 3) (x % 3))) (pT g nx x).1 (pT g nx x).2) ∧
    GX F s.A fun p i => a p i + sgn σ * w * ((1 + ∑ x ∈ (PK J nx K).filter (· < m), pL F C μ E g nx x p i) - val F C μ E J g s.c p i)
omit [IsProbabilityMeasure μ] in
theorem InvP.skip {K m : ℕ} {s : Pst} (H : InvP F C μ E S J g nx K w σ a m s) (hm : m ∉ PK J nx K) : InvP F C μ E S J g nx K w σ a (m + 1) s := fun hok => by
  obtain ⟨h1, h2, h3⟩ := H hok
  refine ⟨h1, fun x hx hl => h2 x hx (lt_of_le_of_ne (by omega) fun e => hm (e ▸ hx)), ?_⟩
  have : (PK J nx K).filter (· < m + 1) = (PK J nx K).filter (· < m) := Finset.filter_congr fun x hx => by
    have : x ≠ m := fun e => hm (e ▸ hx)
    omega
  rw [this]; exact h3
include hA hF hL hR hJ hD hr
theorem InvP.pair {k q : ℕ} (hk : k ∈ J) (hq : q < 3) {s : Pst} (H : InvP F C μ E S J g nx R.size w σ a (3 * k + q) s) :
    InvP F C μ E S J g nx R.size w σ a (3 * k + q + 1) (Sx.pair F.n F.T w σ R k (nx k q) s) := by
  have hkK := ((hJ k).1 hk).1
  have d1 : (3 * k + q) / 3 = k := by omega
  have d2 : (3 * k + q) % 3 = q := by omega
  have mem : 3 * k + q ∈ PK J nx R.size ↔ nx k q ∈ J := by
    unfold PK; rw [Finset.mem_filter, Finset.mem_range, d1, d2]
    exact ⟨fun h => h.2.2, fun h => ⟨by omega, hk, h⟩⟩
  obtain ⟨c, A, ok⟩ := s
  by_cases hn : nx k q ∈ J
  swap
  · have e : Sx.pair F.n F.T w σ R k (nx k q) ⟨c, A, ok⟩ = ⟨c, A, ok⟩ := by
      unfold Sx.pair; dsimp only
      split_ifs with h1 h2
      all_goals first | exact absurd ((hJ _).2 ⟨h1, h2⟩) hn | rfl
    rw [e]; exact H.skip (fun h => hn (mem.1 h))
  · have hn' := (hJ _).1 hn
    have Da := hD k hk; have Db := hD _ hn
    have e : Sx.pair F.n F.T w σ R k (nx k q) ⟨c, A, ok⟩ = pairU F.n F.T w σ k (nx k q) R[k]! R[nx k q]! ((NF.Rg.tr (g k) (g (nx k q))).1 * TU) ((NF.Rg.tr (g k) (g (nx k q))).2 * TU) c A ok := by
      unfold Sx.pair NF.Rg.tr; dsimp only
      rw [if_pos hn'.1, if_neg hn'.2, Da.sl, Da.eh, Db.sl, Db.eh, ← TU_eq_nf]
      split_ifs <;> simp only [zero_mul, one_mul]
    intro hok
    obtain ⟨t1, t2, t3⟩ := tr_le (g k) (g (nx k q))
    have hsz : ok = true → c.size = 2 * R.size := fun h => (H h).1
    have hok1 : ok = true := by
      by_contra hf
      have hf : ok = false := by simpa using hf
      rw [e, hf, pairU_down] at hok
      exact absurd hok Bool.false_ne_true
    have P := pairU_ok hA hF hL hR (J := J) (K := R.size) (fun j hj => ((hJ j).1 hj).1) hD hr (fun j hj => ((hJ j).1 hj).2) hk hn t1 t2 t3 (hsz hok1) e hok
    obtain ⟨h1, h2, h3⟩ := H hok1
    refine ⟨P.size.trans h1, fun x hx hl => ?_, ?_⟩
    · rcases (by omega : x < 3 * k + q ∨ x = 3 * k + q) with hx' | rfl
      · exact h2 x hx hx'
      · unfold pT; rw [d1, d2]; exact P.pf
    · have : (PK J nx R.size).filter (· < 3 * k + q + 1) = insert (3 * k + q) ((PK J nx R.size).filter (· < 3 * k + q)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨u1, u2⟩
          by_cases hx : x = 3 * k + q
          · exact Or.inl hx
          · exact Or.inr ⟨u1, by omega⟩
        · rintro (rfl | ⟨u1, u2⟩)
          · exact ⟨mem.2 hn, by omega⟩
          · exact ⟨u1, by omega⟩
      rw [this]
      refine (P.good a (fun p i => 1 + ∑ x ∈ (PK J nx R.size).filter (· < 3 * k + q), pL F C μ E g nx x p i) h3).congr fun p hp i => ?_
      rw [Finset.sum_insert (by simp)]
      have : pL F C μ E g nx (3 * k + q) p i = LS F C μ E (g k) (g (nx k q)) (NF.Rg.tr (g k) (g (nx k q))).1 (NF.Rg.tr (g k) (g (nx k q))).2 p i := by unfold pL pT; rw [d1, d2]
      rw [this]; ring
theorem InvP.loop : ∀ (fuel k : ℕ) (s : Pst), k + fuel = R.size → InvP F C μ E S J g nx R.size w σ a (3 * k) s →
    InvP F C μ E S J g nx R.size w σ a (3 * R.size) (pairs F.n F.T w σ nx R fuel k s)
  | 0, k, s, e, H => by rw [show 3 * R.size = 3 * k by omega]; exact H
  | fuel + 1, k, s, e, H => by
    unfold pairs
    refine InvP.loop fuel (k + 1) _ (by omega) ?_
    split_ifs with h0
    · have no : ∀ q < 3, 3 * k + q ∉ PK J nx R.size := fun q hq hx => by
        unfold PK at hx; rw [Finset.mem_filter, show (3 * k + q) / 3 = k by omega] at hx
        exact ((hJ k).1 hx.2.1).2 h0
      have := ((H.skip (no 0 (by norm_num))).skip (no 1 (by norm_num))).skip (no 2 (by norm_num))
      exact this
    · have hk : k ∈ J := (hJ k).2 ⟨by omega, h0⟩
      exact InvP.pair hA hF hL hR hJ hD hr hk (q := 2) (by norm_num) (InvP.pair hA hF hL hR hJ hD hr hk (q := 1) (by norm_num) (InvP.pair hA hF hL hR hJ hD hr hk (q := 0) (by norm_num) H))

/-! ### The loop over disks -/
omit hR hr hD hA hF hL hJ [IsProbabilityMeasure μ] in
theorem sgn_not (σ : Bool) : sgn (!σ) = -sgn σ := by cases σ <;> simp [sgn]
/-- after the disks before `k`: what is left of the canceled ends -/
def rest (F : Fmt) (C : Cell) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → PQ) (J : Finset ℕ) (g : ℕ → ℕ) (c : Array Bool) (k : ℕ) (p : ℝ) (i : ℤ) : ℝ :=
  ∑ j ∈ J, if j < k then dE F C μ E (g j) p i - dB F C μ E (g j) p i else cv c (2 * j) * dE F C μ E (g j) p i - cv c (2 * j + 1) * dB F C μ E (g j) p i
omit hR hr hD hA hF hL hJ [IsProbabilityMeasure μ] in
theorem rest_succ (c : Array Bool) (k : ℕ) (p : ℝ) (i : ℤ) : rest F C μ E J g c (k + 1) p i = rest F C μ E J g c k p i +
    if k ∈ J then (1 - cv c (2 * k)) * dE F C μ E (g k) p i - (1 - cv c (2 * k + 1)) * dB F C μ E (g k) p i else 0 := by
  unfold rest
  rw [← Finset.sum_ite_eq' J k fun j => (1 - cv c (2 * j)) * dE F C μ E (g j) p i - (1 - cv c (2 * j + 1)) * dB F C μ E (g j) p i, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j k with h | rfl | h
  · rw [if_pos (by omega), if_pos h, if_neg (by omega), add_zero]
  · rw [if_pos (by omega), if_neg (by omega), if_pos rfl]; ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]
theorem fin1_ok {B : ℝ → ℤ → ℝ} {c : Array Bool} {k : ℕ} (hk : k < R.size) {s : Array ℕ × Bool}
    (H : s.2 = true → GX F s.1 fun p i => a p i + sgn σ * w * (B p i - rest F C μ E J g c k p i)) :
    (fin1 F.n F.T w σ R c k s).2 = true → GX F (fin1 F.n F.T w σ R c k s).1 fun p i => a p i + sgn σ * w * (B p i - rest F C μ E J g c (k + 1) p i) := by
  obtain ⟨A, ok⟩ := s
  dsimp only at H
  have R1 := rest_succ (F := F) (C := C) (μ := μ) (E := E) (J := J) (g := g) c k
  by_cases h0 : R[k]!.kind = 0
  · have hn : k ∉ J := fun h => ((hJ k).1 h).2 h0
    have e : fin1 F.n F.T w σ R c k (A, ok) = (A, ok) := by unfold fin1; dsimp only; rw [if_pos h0]
    rw [e]; intro hok
    exact (H hok).congr fun p _ i => by rw [R1, if_neg hn, add_zero]
  have hk : k ∈ J := (hJ k).2 ⟨hk, h0⟩
  have D := hD k hk; have r := hr k hk
  simp only [if_pos hk] at R1
  unfold fin1; dsimp only; rw [if_neg h0]
  have cE : cv c (2 * k) = if c[2 * k]! = true then 1 else 0 := rfl
  have cS : cv c (2 * k + 1) = if c[2 * k + 1]! = true then 1 else 0 := rfl
  generalize c[2 * k]! = u at *
  generalize c[2 * k + 1]! = v at *
  by_cases h1 : R[k]!.kind = 1
  · rw [if_pos h1]; intro hok; dsimp only at hok ⊢
    have G0 := H hok
    have G1 : GX F (if v = true then A else uend F.n F.T w σ R[k]!.s A) fun p i => a p i + sgn σ * w * (B p i - rest F C μ E J g c k p i + (1 - cv c (2 * k + 1)) * dB F C μ E (g k) p i) := by
      cases v
      · exact (GX.ends hA hF hL D r h1 G0).1.congr fun p _ i => by rw [cS]; simp only [if_true, if_false, Bool.false_eq_true]; ring
      · exact G0.congr fun p _ i => by rw [cS]; simp only [if_true]; ring
    generalize (if v = true then A else uend F.n F.T w σ R[k]!.s A) = A1 at *
    cases u
    · exact (GX.ends hA hF hL D r h1 G1).2.congr fun p _ i => by rw [R1, cE]; simp only [if_true, if_false, Bool.false_eq_true]; ring
    · exact G1.congr fun p _ i => by rw [R1, cE]; simp only [if_true, if_false, Bool.false_eq_true]; ring
  · rw [if_neg h1]
    cases u <;> cases v
    · simp only [Bool.false_eq_true, and_self, if_false, if_true]
      split_ifs with h2 h3
      · intro hok
        exact (GX.tan hA hF hL hR D r h2 (H hok)).congr fun p _ i => by rw [R1, cE, cS]; simp only [if_true, if_false, Bool.false_eq_true]; ring
      · intro hok
        exact (GX.cru hA hF hL hR D r h0 (H hok)).congr fun p _ i => by rw [R1, cE, cS]; simp only [if_true, if_false, Bool.false_eq_true]; ring
      · intro hok; exact absurd hok (by simp)
    · simp
    · simp
    · simp only [and_self, if_true]
      intro hok
      exact (H hok).congr fun p _ i => by rw [R1, cE, cS]; simp only [if_true]; ring
theorem fins_ok {B : ℝ → ℤ → ℝ} {c : Array Bool} : ∀ (fuel k : ℕ) (s : Array ℕ × Bool), k + fuel = R.size →
    (s.2 = true → GX F s.1 fun p i => a p i + sgn σ * w * (B p i - rest F C μ E J g c k p i)) →
    (fins F.n F.T w σ R c fuel k s).2 = true → GX F (fins F.n F.T w σ R c fuel k s).1 fun p i => a p i + sgn σ * w * (B p i - rest F C μ E J g c R.size p i)
  | 0, k, s, e, H => by rw [show k = R.size by omega] at H; exact H
  | fuel + 1, k, s, e, H => by
    unfold fins
    exact fins_ok fuel (k + 1) _ (by omega) (fin1_ok hA hF hL hR hJ hD hr (by omega) H)
end

/-! ### All lattice points that matter -/
open Num.Rg in
theorem annOK_of {C : Cell} {AN : ℕ} : ∀ fuel idx, (∀ i, idx ≤ i → i < idx + fuel → (AN.testBit i = true → annIn C i = true) ∧ (AN.testBit i = false → annLo C i = true ∨ annIn C i = false)) → annOK C AN fuel idx = true
  | 0, _, _ => rfl
  | fuel + 1, idx, h => by
    rw [annOK_succ, Bool.and_eq_true, rf_bit]
    refine ⟨?_, annOK_of fuel (idx + 1) fun i h1 h2 => h i (by omega) (by omega)⟩
    obtain ⟨h1, h2⟩ := h idx le_rfl (by omega)
    cases hb : AN.testBit idx
    · rcases h2 hb with h | h <;> simp [h, hb]
    · simp [h1 hb, hb]
theorem cover_L {b : Box} {L : List ℕ} {nx : ℕ → ℕ → ℕ} (hb : b.OKS S) (hC : C.OK) (hc : CellOK C L nx) {y : PQ} (hy : y ∈ Yof S) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} {l : ℤ × ℤ}
    (h : nsq (circ (C.rr p) α + latPt l.1 l.2 - y) ≤ nsq y) : ∃ i ∈ L, ptI i = l := by
  obtain ⟨AN, hAN⟩ : ∃ AN : ℕ, ∀ i, AN.testBit i = decide (i ∈ L) := by
    refine ⟨Nat.ofBits fun i : Fin 16384 => decide (i.1 ∈ L), fun i => ?_⟩
    by_cases hi : i < 16384
    · rw [Nat.testBit_ofBits_lt _ _ hi]
    · rw [Nat.testBit_ofBits_ge _ _ (by omega)]
      exact (decide_eq_false fun h => hi (hc.mem i h).1).symm
  obtain ⟨i, h1, h2⟩ := Num.Rg.cover (AN := AN) (X := AN) (Q := 0) hb hC (annOK_of 16384 0 fun i _ hi => ⟨fun h => (hc.mem i (by simpa [hAN] using h)).2, fun h => by
      cases ha : annIn C i
      · exact Or.inr rfl
      · exact Or.inl (hc.all i (by omega) ha (by simpa [hAN] using h))⟩) (by simp) (by simp) hy hp h
  exact ⟨i, by simpa [hAN] using h1, h2⟩

theorem specRegion (hA : SpecArr) : SpecRegion := by
  intro F hF b C S Ω _ μ _ E φ L nx R X a w σ hb hL hC hc hlen hR9 hX hok
  classical
  have hR := Num.Rg.pts hb hL
  obtain ⟨J, eJ⟩ : ∃ J : Finset ℕ, J = (Finset.range R.size).filter fun j => R[j]!.kind ≠ 0 := ⟨_, rfl⟩
  have hJ : ∀ j, j ∈ J ↔ j < R.size ∧ R[j]!.kind ≠ 0 := fun j => by rw [eJ, Finset.mem_filter, Finset.mem_range]
  unfold region at hok ⊢; dsimp only at hok ⊢
  obtain ⟨o3, ho3⟩ : ∃ o3, o3 = R.all fun r => decide (r.kind ≤ 3) := ⟨_, rfl⟩
  rw [← ho3] at hok ⊢
  -- the flag stays down
  have down1 : ∀ k q s, (Sx.pair F.n F.T w σ R k q s).ok = true → s.ok = true := by
    rintro k q ⟨c, A, ok⟩ h
    unfold Sx.pair at h; dsimp only at h
    by_contra hf
    have hf : ok = false := by simpa using hf
    subst hf
    split_ifs at h <;> first | (rw [pairU_down] at h; exact absurd h Bool.false_ne_true) | exact absurd h Bool.false_ne_true
  have down2 : ∀ fuel k s, (pairs F.n F.T w σ nx R fuel k s).ok = true → s.ok = true := by
    intro fuel
    induction fuel with
    | zero => intro k s h; exact h
    | succ fuel ih =>
      intro k s h
      unfold pairs at h
      have := ih _ _ h
      split_ifs at this
      · exact this
      · exact down1 _ _ _ (down1 _ _ _ (down1 _ _ _ this))
  have down3 : ∀ c fuel k (s : Array ℕ × Bool), (fins F.n F.T w σ R c fuel k s).2 = true → s.2 = true := by
    intro c fuel
    induction fuel with
    | zero => intro k s h; exact h
    | succ fuel ih =>
      rintro k ⟨A, ok⟩ h
      unfold fins at h
      have := ih _ _ h
      unfold fin1 at this; dsimp only at this
      split_ifs at this <;> first | exact this | exact absurd this (by simp)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = pairs F.n F.T w σ nx R R.size 0 ⟨Array.replicate (2 * R.size) false, Sx.turn F.n w σ 1 X, o3⟩ := ⟨_, rfl⟩
  rw [← hs1] at hok ⊢
  have ok1 : s1.ok = true := down3 _ _ _ _ hok
  have ok3 : o3 = true := by rw [hs1] at ok1; exact down2 _ _ _ ok1
  have k3 : ∀ k (h : k < R.size), R[k]!.kind ≤ 3 := fun k hk => by
    rw [ok3, eq_comm, Array.all_eq_true] at ho3
    have := ho3 k hk
    rw [getElem!_pos R k hk]; simpa using this
  have hrc : ∀ k (h : k < L.length), RcOK F C S L[k] R[k]! := fun k hk => (hR9 k hk).resolve_left fun h => by have := k3 k (by omega); omega
  have hrL : ∀ j ∈ J, RcOK F C S (L.getD j 0) R[j]! ∧ L.getD j 0 < 16384 ∧ annIn C (L.getD j 0) = true := fun j hj => by
    have hj := ((hJ j).1 hj).1
    have hj' : j < L.length := by omega
    rw [List.getD_eq_getElem _ _ hj']
    exact ⟨hrc j hj', hc.mem _ (List.getElem_mem _)⟩
  have ex : ∀ j, ∃ g h, j ∈ J → RD F C S (L.getD j 0) R[j]! g h := fun j => by
    by_cases hj : j ∈ J
    · obtain ⟨g, h, H⟩ := (hrL j hj).1.pack ((hJ j).1 hj).2 (hrL j hj).2.1
      exact ⟨g, h, fun _ => H⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose g h hD using ex
  have hr := fun j hj => (hrL j hj).1
  have I0 : InvP F C μ E S J g nx R.size w σ a (3 * 0) ⟨Array.replicate (2 * R.size) false, Sx.turn F.n w σ 1 X, o3⟩ := fun _ => by
    refine ⟨by simp, fun x _ hx => by omega, ?_⟩
    refine (GX.turn hA hF hX true).congr fun p _ i => ?_
    have v0 : val F C μ E J g (Array.replicate (2 * R.size) false) p i = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have := ((hJ j).1 hj).1
      have c0 : ∀ x < 2 * R.size, cv (Array.replicate (2 * R.size) false) x = 0 := fun x hx => by
        unfold cv; rw [getElem!_pos _ x (by simpa using hx)]; simp
      rw [c0 _ (by omega), c0 _ (by omega)]; ring
    rw [v0]; simp [sgn]
  have I1 := InvP.loop hA hF hL hR hJ hD hr R.size 0 _ (by omega) I0
  rw [← hs1] at I1
  obtain ⟨sz, pf, G⟩ := I1 ok1
  have r0 : ∀ p i, val F C μ E J g s1.c p i = rest F C μ E J g s1.c 0 p i := fun p i => by
    unfold val rest; exact Finset.sum_congr rfl fun j _ => by rw [if_neg (by omega)]
  refine (fins_ok hA hF hL hR hJ hD hr (B := fun p i => 1 + ∑ x ∈ (PK J nx R.size).filter (· < 3 * R.size), pL F C μ E g nx x p i) R.size 0 (s1.A, s1.ok) (by omega)
    (fun _ => G.congr fun p _ i => by rw [r0]) hok).congr fun p hp i => ?_
  have mPK : ∀ m, m ∈ PK J nx R.size ↔ m / 3 ∈ J ∧ nx (m / 3) (m % 3) ∈ J := fun m => by
    unfold PK; rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by have := ((hJ _).1 h.1).1; omega, h⟩⟩
  have fl : (PK J nx R.size).filter (· < 3 * R.size) = PK J nx R.size := Finset.filter_true_of_mem fun x hx => by
    unfold PK at hx; rw [Finset.mem_filter, Finset.mem_range] at hx; exact hx.1
  have rK : rest F C μ E J g s1.c R.size p i = ∑ j ∈ J, (dE F C μ E (g j) p i - dB F C μ E (g j) p i) :=
    Finset.sum_congr rfl fun j hj => by rw [if_pos ((hJ j).1 hj).1]
  have gL : ∀ j ∈ J, ∃ hj : j < L.length, gi (g j) = L[j] := fun j hj => by
    have h1 := ((hJ j).1 hj).1
    have h2 : j < L.length := by omega
    exact ⟨h2, by rw [(hD j hj).gi, List.getD_eq_getElem _ _ h2]⟩
  have H := dN_records (μ := μ) (E := E) hR hF hC (J := J) (D := g) (ib := fun m => nx (m / 3) (m % 3)) (T := pT g nx) (fun j hj => (hD j hj).gr)
    (fun j hj j' hj' e => by
      obtain ⟨h1, h2⟩ := gL j hj; obtain ⟨h1', h2'⟩ := gL j' hj'
      exact (hc.nodup.getElem_inj_iff).1 (by rw [← h2, ← h2', e]))
    (fun j hj => by rw [(hD j hj).gi]; exact (hrL j hj).2.2) (PK := PK J nx R.size)
    (fun m => by
      rw [mPK]
      refine and_congr_right fun hm => ?_
      obtain ⟨h1, h2⟩ := gL _ hm
      obtain ⟨n1, n2⟩ := hc.nx (m / 3) h1 (m % 3) (Nat.mod_lt _ (by norm_num))
      constructor
      · intro hn
        obtain ⟨h3, h4⟩ := gL _ hn
        exact ⟨_, hn, by rw [h4, h2]; exact n1 h3⟩
      · rintro ⟨j, hj, e⟩
        obtain ⟨h3, h4⟩ := gL _ hj
        rw [h2, h4] at e
        by_cases hx : nx (m / 3) (m % 3) < L.length
        · have := (hc.nodup.getElem_inj_iff).1 ((n1 hx).trans e.symm)
          rw [this]; exact hj
        · exact absurd (e ▸ List.getElem_mem h3) (n2 (by omega)))
    (fun m hm => by
      obtain ⟨m1, m2⟩ := (mPK m).1 hm
      obtain ⟨h1, h2⟩ := gL _ m1; obtain ⟨h3, h4⟩ := gL _ m2
      exact ⟨m2, by rw [h4, h2]; exact (hc.nx (m / 3) h1 (m % 3) (Nat.mod_lt _ (by norm_num))).1 h3⟩)
    (fun m hm => pf m hm (by have := ((hJ _).1 ((mPK m).1 hm).1).1; omega)) hp
    (fun y hy α l hl => by
      obtain ⟨i, hi, e⟩ := cover_L hb hC hc hy hp hl
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
      by_cases h0 : R[j]!.kind = 0
      · exfalso
        have := (hrc j hj).zero h0 y hy p hp α
        unfold GG ptL at this; rw [e] at this; linarith
      · have jJ : j ∈ J := (hJ j).2 ⟨by omega, h0⟩
        obtain ⟨_, h2⟩ := gL j jJ
        exact ⟨j, jJ, by rw [h2, e]⟩) i
  rw [H, rK, fl]; unfold pL; ring
end SigmaFifteen.Sx
#print axioms SigmaFifteen.Sx.specRegion
