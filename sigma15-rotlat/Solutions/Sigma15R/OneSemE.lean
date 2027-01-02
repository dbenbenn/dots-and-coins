import Solutions.Sigma15R.OneSemD
/-! # One far partner: semantics of the program, part E (one call of `part`)

`geoOf`: the Geo of a call. `stQ`: the lower bounds of a state. `PartOK G s bit`: after the call the partner is irrelevant,
or it is in the mask, its lower bounds are those of the state (unless poor), and it does not kill `M` unless it is in `un`.
`Stab s s'`: the state only grew (masks, poor) and its lower bounds only decreased. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen I64

def geoOf (n : Nd) (V1 V2 U1 U2 : I64 5120) (x0 x1 : I64 196608) (y0 y1 : I64 98304) : Geo := ⟨n, x0.z, x1.z, y0.z, y1.z, V1.z, V2.z, U1.z, U2.z⟩

def stQ (s : St) : Q8 ℝ := ⟨s.a0.z, s.b0.z, s.c0.z, s.d0.z, s.a1.z, s.b1.z, s.c1.z, s.d1.z⟩

def PartOK (Ok : ℝ → ℝ → Prop) (G : Geo) (s : St) (bit : UInt8) : Prop :=
  G.IrrOn Ok ∨ (s.ms &&& bit ≠ 0 ∧ (s.poor = false → G.Rel (stQ s)) ∧ (s.un &&& bit = 0 → G.NoKill))

def Stab (s s' : St) : Prop :=
  (∀ b : UInt8, s.ms &&& b ≠ 0 → s'.ms &&& b ≠ 0) ∧ (∃ e : UInt8, s'.un = s.un ||| e) ∧ (s'.poor = false → s.poor = false) ∧ (stQ s').le (stQ s)

theorem Q8.le_refl (q : Q8 ℝ) : q.le q := by unfold Q8.le; simp
theorem Q8.le_trans {q q' q'' : Q8 ℝ} (h : q.le q') (h' : q'.le q'') : q.le q'' := by
  obtain ⟨a, b, c, d, e, f, g, k⟩ := h; obtain ⟨a', b', c', d', e', f', g', k'⟩ := h'
  exact ⟨a.trans a', b.trans b', c.trans c', d.trans d', e.trans e', f.trans f', g.trans g', k.trans k'⟩

theorem Stab.refl (s : St) : Stab s s := ⟨fun _ h => h, ⟨0, by simp⟩, id, Q8.le_refl _⟩
theorem Stab.trans {s s' s'' : St} (h : Stab s s') (h' : Stab s' s'') : Stab s s'' := by
  obtain ⟨a, ⟨e, he⟩, c, d⟩ := h; obtain ⟨a', ⟨e', he'⟩, c', d'⟩ := h'
  exact ⟨fun b k => a' b (a b k), ⟨e ||| e', by rw [he', he, UInt8.or_assoc]⟩, fun k => c (c' k), Q8.le_trans d' d⟩

theorem u8_zero {a : UInt8} : a = 0 ↔ ∀ i : ℕ, a.toBitVec.getLsbD i = false := by
  constructor
  · rintro rfl i; simp
  · intro h; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _; rw [h i]; simp
theorem un_or_zero {u e b : UInt8} (h : (u ||| e) &&& b = 0) : u &&& b = 0 := by
  rw [u8_zero] at h ⊢; intro i; have := h i
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at this ⊢
  revert this; cases u.toBitVec.getLsbD i <;> cases e.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> decide

theorem PartOK.stab {Ok : ℝ → ℝ → Prop} {G : Geo} {s s' : St} {bit : UInt8} (h : PartOK Ok G s bit) (hs : Stab s s') : PartOK Ok G s' bit := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · obtain ⟨a, ⟨e, he⟩, c, d⟩ := hs
    refine Or.inr ⟨a _ h1, fun k => G.rel_mono (h2 (c k)) d, fun k => h3 ?_⟩
    rw [he] at k; exact un_or_zero k

/-! ### Vertex values -/
theorem all_ends {N M : Nat} {q : Q8 (I64 N)} {e0 e1 : I64 M} (h : q.all (fun v e => le e v) e0 e1 = true) : (Q8.ends (e0.z : ℝ) e1.z).le q.R := by
  simp only [Q8.all, Bool.and_eq_true, le_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, k⟩ := h
  unfold Q8.le Q8.ends Q8.R Q8.map; simp only
  exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c, by exact_mod_cast d, by exact_mod_cast e, by exact_mod_cast f, by exact_mod_cast g, by exact_mod_cast k⟩

theorem all_lo {N : Nat} {q : Q8 (I64 N)} (h : q.all (fun v _ => le lo45 v) () () = true) :
    -35184372088832 ≤ q.a0.z ∧ -35184372088832 ≤ q.b0.z ∧ -35184372088832 ≤ q.c0.z ∧ -35184372088832 ≤ q.d0.z ∧
    -35184372088832 ≤ q.a1.z ∧ -35184372088832 ≤ q.b1.z ∧ -35184372088832 ≤ q.c1.z ∧ -35184372088832 ≤ q.d1.z := by
  have e : lo45.z = -35184372088832 := by decide
  simp only [Q8.all, Bool.and_eq_true, le_iff, e] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, k⟩ := h
  exact ⟨a, b, c, d, e, f, g, k⟩

theorem LS_z (Y1 Y2 : I64 1610612) (W : I64 2147483648) (R : I64 1048576) (x : I64 196608) (y : I64 98304) (A B : I64 5120) :
    ((LS Y1 Y2 W R x y A B).z : ℝ) = LSv Y1.z Y2.z W.z R.z x.z y.z A.z B.z := by
  unfold LS lw LSv
  simp only [z_sub, z_add, z_wk, z_mul, z_c]
  have e1 : (65536 : Int64).toInt = 65536 := rfl
  have e2 : (32 : Int64).toInt = 32 := rfl
  rw [e1, e2]; push_cast; ring

theorem map8_LS (Y1 Y2 : I64 1610612) (W : I64 2147483648) (R : I64 1048576) (n : Nd) (V1 V2 U1 U2 : I64 5120) (x0 x1 : I64 196608) (y0 y1 : I64 98304) :
    (map8 (LS Y1 Y2 W R) x0 x1 y0 y1 V1 V2 U1 U2).R = Q8.mk8 (LSv Y1.z Y2.z W.z R.z) (geoOf n V1 V2 U1 U2 x0 x1 y0 y1) := by
  unfold map8 Q8.R Q8.map Q8.mk8 geoOf; simp only [LS_z]

theorem up64_le (z : I64 (8192 * (8192 * 2097152 + 5120 * 34359738368) + 8192 * (8192 * 2097152 + 5120 * 34359738368) + 2 * (524288 * 524288)))
    (h : -35184372088832 ≤ (up64 z).z) : (up64 z).z ≤ 64 * z.z := by
  unfold up64 at h ⊢
  split
  · rename_i w hc
    have := z_cut? hc
    simp only [z_wk, z_mul, z_c]; unfold I64.z; rw [this]; exact le_of_eq rfl
  · rename_i hc
    rw [hc] at h; simp only at h
    unfold cut? at hc
    split_ifs at hc with k2
    have l1 : (-2199023255552 : Int64).toInt = -2199023255552 := by decide
    have l2 : (2199023255552 : Int64).toInt = 2199023255552 := by decide
    rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le, l1, l2] at k2
    split_ifs at h ⊢ with k
    · rw [lt_iff] at k
      have e : (wk hi47' (2486616182048784384 + 2486616182048784384 + 35184372088832)).z = 140737488355328 := by decide
      have e0 : (c 0 0).z = 0 := rfl
      rw [e]; rw [e0] at k; unfold I64.z at k ⊢; omega
    · have e : (wk lo47' (2486616182048784384 + 2486616182048784384 + 35184372088832)).z = -140737488355328 := by decide
      rw [e] at h; omega

/-- the small scale: a value above `- 2^45` is below `64` times the exact value -/
theorem LT_le (Y1 Y2 : I64 2097152) (W : I64 34359738368) (R : I64 524288) (x y : I64 8192) (A B : I64 5120)
    (h : -35184372088832 ≤ (LT Y1 Y2 W R x y A B).z) : ((LT Y1 Y2 W R x y A B).z : ℝ) ≤ 64 * LTv Y1.z Y2.z W.z R.z x.z y.z A.z B.z := by
  have ez : (sub (add (mul x (sub (mul (c 8192 8192) Y1) (mul A W))) (mul y (sub (mul (c 8192 8192) Y2) (mul B W)))) (mul (c 2 2) (mul R R))).z =
      x.z * (8192 * Y1.z - A.z * W.z) + y.z * (8192 * Y2.z - B.z * W.z) - 2 * (R.z * R.z) := by
    simp only [z_sub, z_add, z_mul, z_c]
    have e1 : (8192 : Int64).toInt = 8192 := rfl
    have e2 : (2 : Int64).toInt = 2 := rfl
    rw [e1, e2]
  have k := up64_le _ h
  unfold LT at k ⊢
  rw [ez] at k
  unfold LTv; exact_mod_cast k

theorem map8_LT {Y1 Y2 : I64 2097152} {W : I64 34359738368} {R : I64 524288} {n : Nd} {V1 V2 U1 U2 : I64 5120} {x0 x1 : I64 196608} {y0 y1 : I64 98304}
    {x0' x1' y0' y1' : I64 8192} (ex0 : x0'.z = x0.z) (ex1 : x1'.z = x1.z) (ey0 : y0'.z = y0.z) (ey1 : y1'.z = y1.z)
    (h : (map8 (LT Y1 Y2 W R) x0' x1' y0' y1' V1 V2 U1 U2).all (fun v _ => le lo45 v) () () = true) :
    (map8 (LT Y1 Y2 W R) x0' x1' y0' y1' V1 V2 U1 U2).R.le (Q8.mk8 (fun x y A B => 64 * LTv Y1.z Y2.z W.z R.z x y A B) (geoOf n V1 V2 U1 U2 x0 x1 y0 y1)) := by
  obtain ⟨a, b, c, d, e, f, g, k⟩ := all_lo h
  unfold map8 at a b c d e f g k
  unfold map8 Q8.R Q8.map Q8.mk8 geoOf Q8.le; simp only
  rw [← ex0, ← ex1, ← ey0, ← ey1]
  exact ⟨LT_le _ _ _ _ _ _ _ _ a, LT_le _ _ _ _ _ _ _ _ b, LT_le _ _ _ _ _ _ _ _ c, LT_le _ _ _ _ _ _ _ _ d,
    LT_le _ _ _ _ _ _ _ _ e, LT_le _ _ _ _ _ _ _ _ f, LT_le _ _ _ _ _ _ _ _ g, LT_le _ _ _ _ _ _ _ _ k⟩
end SigmaFifteen.FarR.OneB
