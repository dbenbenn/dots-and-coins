import Solutions.Sigma15R.OneBv
import Solutions.Sigma15R.OneAsm
/-! # The program of the products: soundness

`ivalB_sound`: `ivalB` on boxes; `coneB_sound`: `coneB` on the thin cones; `boxOK_FB`, `coneOK_FB`: the bounds of `FB`. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open MeasureTheory SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen I64

/-! ### The program -/
theorem qq_ok {N : I64 77309411328} {a : I64 1610612736} {q : I64 2097152} (h : qq N a = some q) : 1 ≤ a.z ∧ 0 ≤ q.z ∧ 16384 * N.z ≤ q.z * a.z := by
  unfold qq at h; dsimp only at h
  have e1 : (1 : Int64).toInt = 1 := rfl
  have e0 : (0 : Int64).toInt = 0 := rfl
  have e2 : (16384 : Int64).toInt = 16384 := rfl
  split_ifs at h with k
  · obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, le_iff, z_mul, z_c, e0, e1, e2] at k
    exact ⟨k.1.1, k.1.2, by linarith [k.2]⟩
theorem nV_z (x : I64 196608) (y : I64 98304) : (nV x y).z = x.z * x.z + 3 * (y.z * y.z) := by unfold nV; rw [z_add, z_mul, z_mul, z_mul]; rfl
theorem aV_z (A B : I64 5120) (x : I64 196608) (y : I64 98304) : (aV A B x y).z = A.z * x.z + B.z * y.z := by unfold aV; rw [z_add, z_mul, z_mul]

/-- what a value `q` at a vertex means -/
def QV (A B x y r : ℤ) : Prop := 1 ≤ A * x + B * y ∧ 0 ≤ r ∧ 16384 * (x * x + 3 * (y * y)) ≤ r * (A * x + B * y)
theorem qq_QV {A B : I64 5120} {x : I64 196608} {y : I64 98304} {q : I64 2097152} (h : qq (wk (nV x y) _) (wk (aV A B x y) _) = some q) : QV A.z B.z x.z y.z q.z := by
  have := qq_ok h
  rw [z_wk, z_wk, nV_z, aV_z] at this; exact this

theorem cornB_ok {n : Nd} {V1 V2 U1 U2 : I64 5120} {x : I64 196608} {y : I64 98304} {r} (h : cornB n V1 V2 U1 U2 x y = some r) :
    ∃ q q', QV V1.z V2.z x.z y.z q.z ∧ QV U1.z U2.z x.z y.z q'.z ∧ r = trB n (yB (sq q) n.b00 n.b10 n.b20) (yB (sq q') n.b01 n.b11 n.b21) := by
  unfold cornB at h
  split at h
  · cases h
  · rename_i q hq
    split at h
    · cases h
    · rename_i q' hq'
      exact ⟨q, q', qq_QV hq, qq_QV hq', (Option.some.inj h).symm⟩
theorem valB_ok {n : Nd} {V1 V2 U1 U2 : I64 5120} {x0 x1 : I64 196608} {y0 y1 : I64 98304} {r} (h : valB n V1 V2 U1 U2 x0 x1 y0 y1 = some r) :
    ∃ q : Q8 (I64 2097152), r = rB n (q.map sq) ∧ (QV V1.z V2.z x0.z y0.z q.a0.z ∧ QV V1.z V2.z x1.z y0.z q.b0.z ∧ QV V1.z V2.z x0.z y1.z q.c0.z ∧ QV V1.z V2.z x1.z y1.z q.d0.z) ∧
      QV U1.z U2.z x0.z y0.z q.a1.z ∧ QV U1.z U2.z x1.z y0.z q.b1.z ∧ QV U1.z U2.z x0.z y1.z q.c1.z ∧ QV U1.z U2.z x1.z y1.z q.d1.z := by
  unfold valB at h
  split at h
  · rename_i a b c d ha hb hc hd
    obtain ⟨a0, a1, p0, p1, rfl⟩ := cornB_ok ha
    obtain ⟨b0, b1, p2, p3, rfl⟩ := cornB_ok hb
    obtain ⟨c0, c1, p4, p5, rfl⟩ := cornB_ok hc
    obtain ⟨d0, d1, p6, p7, rfl⟩ := cornB_ok hd
    exact ⟨⟨a0, b0, c0, d0, a1, b1, c1, d1⟩, (Option.some.inj h).symm, ⟨p0, p2, p4, p6⟩, p1, p3, p5, p7⟩
  · cases h

/-- the shape of `ivalB` -/
theorem shapeB {C L : Prop} [Decidable C] [Decidable L] {j : ℕ} {v : Option R4} {t : R4 → Bool} {fu r : R4} {ms : UInt8}
    (h : (if C then if j < 7 then match v with
        | some r => if t r then some (Res.val r) else if L then some (.val fu) else some (.split ms)
        | none => if L then some (.val fu) else some (.split ms)
      else some (.val fu) else some (.split ms)) = some (.val r)) : r = fu ∨ j < 7 ∧ v = some r := by
  rcases v with _ | v <;> dsimp only at h <;> split_ifs at h with h1 h2 h3 <;> simp only [Option.some.injEq, Res.val.injEq, reduceCtorEq] at h <;> subst h
  all_goals first | exact Or.inl rfl | exact Or.inr ⟨h2, rfl⟩
theorem ivalB_cases {P : Par} {n : Nd} {lev : ℕ} {V1 V2 U1 U2 : I64 5120} {b : Bx} {m : UInt8} {r : R4} (h : ivalB P n lev V1 V2 U1 U2 b m = some (.val r)) :
    r = rB n ⟨wk n.f0 _, wk n.f0 _, wk n.f0 _, wk n.f0 _, wk n.f1 _, wk n.f1 _, wk n.f1 _, wk n.f1 _⟩ ∨
    ∃ j < 7, valB n V1 V2 U1 U2 (add b.x0 (offX j)) (add b.x1 (offX j)) (add b.y0 (offY j)) (add b.y1 (offY j)) = some r := by
  unfold ivalB at h
  rcases shapeB (t := fun r => le (mx4 r.va r.vb r.vc r.vd) (trB n (yB (wk n.f0 _) n.b00 n.b10 n.b20) (yB (wk n.f1 _) n.b01 n.b11 n.b21))) h with e | ⟨hj, hv⟩
  · exact Or.inl e
  · exact Or.inr ⟨_, hj, hv⟩

theorem off_z : ∀ j < 7, ((offX j).z : ℝ) = 65536 * (off j).1 ∧ ((offY j).z : ℝ) = 65536 * (off j).2 := by
  have e0 : (0 : Int64).toInt = 0 := rfl
  have e1 : (131072 : Int64).toInt = 131072 := rfl
  have e2 : (-131072 : Int64).toInt = -131072 := rfl
  have e3 : (65536 : Int64).toInt = 65536 := rfl
  have e4 : (-65536 : Int64).toInt = -65536 := rfl
  intro j hj
  interval_cases j <;> simp only [offX, offY, off, z_c, e0, e1, e2, e3, e4] <;> norm_num

/-! ### Soundness -/
theorem fN_01 (x y : PQ) (h : fN x y ≠ 0) : fN x y = 1 := by unfold fN at h ⊢; split_ifs at h ⊢ <;> simp_all

/-- the value of one partner -/
theorem valB_sound {b : Bx} (hx : b.x0.z < b.x1.z) (hy : b.y0.z < b.y1.z) {k : ℕ} (hk : k < 12) {n : Nd} (hn : NdOK n) {j : ℕ} (hj : j < 7) {r : R4}
    (h : valB n (vat (frm k).A1 (frm k).B1 n.j0) (vat (frm k).A2 (frm k).B2 n.j0) (vat (frm k).A1 (frm k).B1 n.j1) (vat (frm k).A2 (frm k).B2 n.j1)
      (add b.x0 (offX j)) (add b.x1 (offX j)) (add b.y0 (offY j)) (add b.y1 (offY j)) = some r) {x : PQ} (h1 : inBx b x) :
    ∫ t in ((n.j0.z : ℝ) / 3072)..((n.j1.z : ℝ) / 3072), Gd 0 kB (gF k x) t ≤ bilR b r x / (12 * 2 ^ 38) := by
  obtain ⟨s1, s2, p1, p2, p3, p4, hr, e1, e2⟩ := box_st hx hy h1
  obtain ⟨q, rfl, ⟨a0, b0, c0, d0⟩, a1, b1', c1, d1⟩ := valB_ok h
  rw [hr]
  refine int_B hn ⟨p1, p2, p3, p4⟩ _ fun u u0 u1 s s0 _ _ hN => ?_
  have hp : I3 s1 s2 u := ⟨p1, p2, p3, p4, u0, u1⟩
  have key := quo8 (q := q.map z) (by
    intro x y A B r h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    exacts [a0, b0, c0, d0, a1, b1', c1, d1]) hp
  have ec : cP (add b.x0 (offX j)).z (add b.x1 (offX j)).z (add b.y0 (offY j)).z (add b.y1 (offY j)).z s1 s2 = x + off j := by
    obtain ⟨o1, o2⟩ := off_z j hj
    unfold cP; simp only [z_add]; push_cast; rw [o1, o2]
    exact Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp only [Prod.snd_add]; linarith)
  rw [ec, ← aa_ends hk] at key
  obtain ⟨ap, hq⟩ := key
  set Q := ev8 ((q.map z).map fun v : ℤ => (v : ℝ)) s1 s2 u with hQ
  have sQ : s < Q / 2 ^ 20 := by
    by_contra hh
    have z0 := fN_zero (sym_gF k) (x := x) (s := s) (t := tAt n u) j (hq.trans (mul_le_mul_of_nonneg_right (not_lt.1 hh) ap.le))
    rw [z0] at hN; norm_num at hN
  have e : (Q8.R (q.map sq)) = ((q.map z).map fun v : ℤ => (v : ℝ)).map fun v => v ^ 2 := by
    simp only [Q8.R, Q8.map, sq_z]; push_cast; simp only [pow_two]
  have j8 := ev8_sq ((q.map z).map fun v : ℤ => (v : ℝ)) hp
  rw [← e, ← hQ] at j8
  calc s ^ 2 ≤ (Q / 2 ^ 20) ^ 2 := pow_le_pow_left₀ s0.le sQ.le 2
    _ = Q ^ 2 / 2 ^ 40 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right j8 (by norm_num)

/-- **the program on an interval**, for any mask -/
theorem ivalB_val {P : Par} {b : Bx} (hx : b.x0.z < b.x1.z) (hy : b.y0.z < b.y1.z) {k : ℕ} (hk : k < 12) {n : Nd} (hn : NdOK n) {lev : ℕ} {m : UInt8} {r : R4}
    (h : ivalB P n lev (vat (frm k).A1 (frm k).B1 n.j0) (vat (frm k).A2 (frm k).B2 n.j0) (vat (frm k).A1 (frm k).B1 n.j1) (vat (frm k).A2 (frm k).B2 n.j1) b m = some (.val r))
    {x : PQ} (h1 : inBx b x) : ∫ t in ((n.j0.z : ℝ) / 3072)..((n.j1.z : ℝ) / 3072), Gd 0 kB (gF k x) t ≤ bilR b r x / (12 * 2 ^ 38) := by
  rcases ivalB_cases h with rfl | ⟨j, hj, hv⟩
  · obtain ⟨s1, s2, p1, p2, p3, p4, hr, _, _⟩ := box_st hx hy h1
    rw [hr]; exact fu_ok hn ⟨p1, p2, p3, p4⟩ (gF k x) (z_wk _ _ _) (z_wk _ _ _)
  · exact valB_sound hx hy hk hn hj hv h1

theorem ivalB_sound (P : Par) (b : Bx) (hx : b.x0.z < b.x1.z) (hy : b.y0.z < b.y1.z) : IvSound (Gd 0 kB) (12 * 2 ^ 38) (OmB b) PmT (ivalB P) b := by
  intro k hk n lev m res hn _ h
  exact ⟨fun r e x hx' => ivalB_val hx hy hk hn (e ▸ h) hx'.1, fun _ _ => trivial⟩

/-- a partner that kills `M` on the interval -/
theorem Gd_kill (p q : ℕ → ℝ) {k : ℕ} {x : PQ} {t : ℝ} {j : ℕ} (h : KillP k x t j) : Gd p q (gF k x) t = 0 :=
  Gd_zero p q fun _ s0 _ hw => ⟨fM_zero (sym_gF k) s0 j h, fN_zero_of_M (sym_gF k) s0 hw j h⟩

theorem coneB_sound (P : Par) (b : Bx) (k : ℕ) (k0 k1 : I64 1024) (e0 : k0.z = k) (e1 : k1.z = k + 1) (hx : b.x0.z < b.x1.z) (hy : b.y0.z < b.y1.z) :
    IvSound (Gd 0 kB) (12 * 2 ^ 38) (OmC b k) PmT (coneB P k0 k1) b := by
  intro k' hk n lev m res hn _ h
  refine ⟨fun r e x hx' => ?_, fun _ _ => trivial⟩
  subst e
  unfold coneB at h
  split at h
  · exact ivalB_val hx hy hk hn h hx'.1
  · split at h
    · rename_i hc
      injection h with h; injection h with h; subst h
      have le : (n.j0.z : ℝ) / 3072 ≤ (n.j1.z : ℝ) / 3072 := by
        have : (n.j0.z : ℝ) ≤ n.j1.z := by exact_mod_cast hn.j01.le
        linarith
      rw [bilR_zero, zero_div, intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => by
        rw [Set.uIcc_of_le le] at ht
        exact Gd_kill 0 kB (coneT_kill hn e0 e1 hx' hk ht.1 ht.2 hc)]
      simp
    · exact ivalB_val hx hy hk hn h hx'.1
    · split at h
      · cases h
      · exact ivalB_val hx hy hk hn h hx'.1

/-- **the bounds of `FB`** by the program -/
theorem boxOK_FB : BoxOK FB (12 * 2 ^ 58) cvB := boxOK_B fun b hx hy => ivalB_sound parB b hx hy
theorem coneOK_FB : ConeOK FB (12 * 2 ^ 58) ccB := coneOK_B fun b k k0 k1 e0 e1 hx hy => coneB_sound parB b k k0 k1 e0 e1 hx hy
end SigmaFifteen.FarR.OneB
#print axioms SigmaFifteen.FarR.OneB.ivalB_sound
#print axioms SigmaFifteen.FarR.OneB.coneB_sound
#print axioms SigmaFifteen.FarR.OneB.boxOK_FB
#print axioms SigmaFifteen.FarR.OneB.coneOK_FB
