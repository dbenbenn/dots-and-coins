import Solutions.Sigma14.PartA4
import Solutions.Sigma14.PartC7
import Solutions.Sigma14.PartK0
import Solutions.Sigma14.PartB30
import Solutions.Sigma14R.RA
import Solutions.Sigma14R.RK
import Solutions.Sigma14R.RO
/-! The parts of the proof that do not depend on the data: from the checks to the bound of `Kbar`, and from `NegAll` to one copy of the packing. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace SigmaFourteen.Rotlat
open Finset PartB BundoNakai Metric PartA4

/-- one entry of the cosine table -/
def cosOK (TB j : ℕ) : Bool := srok ((P60 * j) ^ 2) (wc ((2 ^ 71) ^ 2)) 14 (2 ^ 24) (ci0 TB j)
theorem cosTab_of {TB : ℕ} (h : ∀ j < 2049, cosOK TB j = true) : CosTab TB := by
  refine tabok_sound ?_
  unfold tabok; refine allB_of fun j hj => ?_
  have := h j hj; unfold cosOK at this; exact this

/-- the shortfall is below the polynomial on the strip number `b` of the triangle -/
def Strip (p0 : ℕ) (l : List Orb) (b : ℕ) : Prop := ∀ x : PQ, (b : ℝ) ≤ 2048 * x.2 → 2048 * x.2 ≤ b + 1 → 3 * x.2 ≤ x.1 → x.1 ≤ 1 → 0 < x.1 → K x * (16 * 3072 * 2 ^ 16) ≤ Pl p0 l x

theorem sum_getD {β : Type} (f : β → ℝ) (d : β) : ∀ l : List β, ∑ i ∈ range l.length, f (l.getD i d) = (l.map f).sum
  | [] => by simp
  | a :: l => by
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← sum_getD f d l]
    simp [add_comm]

theorem sum_div' {β : Type} (f : β → ℝ) (N : ℝ) : ∀ l : List β, (l.map f).sum / N = (l.map fun a => f a / N).sum
  | [] => by simp
  | a :: l => by rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← sum_div' f N l, add_div]

/-- **the averaged shortfall beyond `52`**, from the strips and the sum of the waves -/
theorem Kbar_le_of_strips {p0 κ B : ℕ} {OL : List Orb} {WL : List Wv} (hS : ∀ j < 683, Strip p0 OL j) (same : ((OL.map fun o => (o.m * o.m + o.m * o.k + o.k * o.k, o.c)) == WL.map fun w => (w.q, w.c)) = true)
    (hw : ∀ r : ℝ, 52 ≤ r → Fr WL r ≤ κ) (hB : Nat.ble (Nat.mul (Nat.add p0 κ) (10 ^ 7)) (Nat.mul B 3221225472) = true) {r : ℝ} (hr : 52 < r) : Kbar r ≤ B / 10 ^ 7 := by
  have K_poly : ∀ x : PQ, 0 ≤ x.2 → 3 * x.2 ≤ x.1 → x.1 ≤ 1 → 0 < x.1 → K x * (16 * 3072 * 2 ^ 16) ≤ Pl p0 OL x := fun x h1 h2 h3 h4 => by
    have p : 0 ≤ 2048 * x.2 := by linarith
    exact hS ⌊2048 * x.2⌋₊ ((Nat.floor_lt p).2 (by push_cast; linarith)) x (Nat.floor_le p) (Nat.lt_floor_add_one _).le h2 h3 h4
  set N : ℝ := 16 * 3072 * 2 ^ 16 with hN
  have N0 : 0 < N := by rw [hN]; positivity
  let d : Orb := ⟨0, 0, 0, 0, 0, 0⟩
  have h := Kbar_le_poly (p0 / N) OL.length (fun i => (OL.getD i d).m) (fun i => (OL.getD i d).k) (fun i => (OL.getD i d).c / N) (fun x h1 h2 h3 h4 => by
    have h := K_poly x h1 h2 h3 h4
    rw [sum_getD (fun o : Orb => (o.c : ℝ) / N * A o.m o.k x) d OL]
    have e : (OL.map fun o : Orb => (o.c : ℝ) / N * A o.m o.k x).sum = (OL.map fun o : Orb => (o.c : ℝ) * A o.m o.k x).sum / N := by
      rw [sum_div']; congr 1; exact List.map_congr_left fun o _ => by ring
    rw [e, ← add_div, le_div_iff₀ N0]; exact h) (show 0 < r by linarith)
  rw [sum_getD (fun o : Orb => (o.c : ℝ) / N * (3 * J (om o.m o.k * r))) d OL] at h
  have e : (OL.map fun o : Orb => (o.c : ℝ) / N * (3 * J (om o.m o.k * r))).sum = Fr WL r / N := by
    have s : (OL.map fun o => (o.m * o.m + o.m * o.k + o.k * o.k, o.c)) = WL.map fun w => (w.q, w.c) := eq_of_beq same
    have t := congrArg (fun l : List (ℕ × ℤ) => (l.map fun e => 3 * (e.2 : ℝ) * J (omq e.1 * r)).sum) s
    simp only [List.map_map] at t
    unfold Fr
    rw [show (WL.map fun w => 3 * (w.c : ℝ) * J (omq w.q * r)).sum = _ from t.symm, sum_div']
    congr 1; refine List.map_congr_left fun o _ => ?_
    have : om o.m o.k = omq (o.m * o.m + o.m * o.k + o.k * o.k) := by unfold om omq; push_cast; ring_nf
    simp only [Function.comp]; rw [this]; ring
  rw [e, ← add_div] at h
  have w := hw r hr.le
  refine h.trans ?_
  rw [div_le_div_iff₀ N0 (by positivity), hN]
  have hB := Nat.le_of_ble_eq_true hB
  have hB : ((p0 : ℝ) + κ) * 10 ^ 7 ≤ B * 3221225472 := by exact_mod_cast hB
  linarith

/-- the bounds that the triangle certificate needs beyond `52` -/
theorem far_bounds (h : ∀ r : ℝ, 52 < r → Kbar r ≤ (20954 : ℕ) / 10 ^ 7) : (∀ r : ℝ, 52 < r → 10 ^ 7 * (Kbar r - budget) ≤ -3614) ∧ ∀ r : ℝ, 52 < r → 0 ≤ Ebar r :=
  ⟨fun r hr => by have h1 := h r hr; have h2 := PartC7.budget_ge; norm_num at h1 h2 ⊢; linarith, fun r _ => PartK.Ebar_nonneg r⟩

/-- the motion `x ↦ rot α x - u` -/
noncomputable def mot (α : ℝ) (u : PQ) : Plane ≃ᵢ Plane :=
  IsometryEquiv.mk' (fun x => ofPQ (rot α (toPQ x) - u)) (fun y => ofPQ (rot (-α) (toPQ y + u))) (fun y => by
    apply toPQ_injective; rw [toPQ_ofPQ, toPQ_ofPQ, rot_rot_neg, add_sub_cancel_right]) (Isometry.of_dist_eq fun x y => by
    have h := nsq_toPQ (ofPQ (rot α (toPQ x) - u)) (ofPQ (rot α (toPQ y) - u))
    rw [toPQ_ofPQ, toPQ_ofPQ, sub_sub_sub_cancel_right, nsq_rot, nsq_toPQ] at h
    exact ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 h).symm)

/-- **every set of at most fourteen points lies in a turned and shifted copy of the densest lattice packing** -/
theorem copy_of_negAll (hF : NegAll) (X : Finset Plane) (hX : X.card ≤ 14) : ∃ φ : Plane ≃ᵢ Plane, (X : Set Plane) ⊆ φ '' densestPacking := by
  classical
  have : Infinite Plane := Infinite.of_injective (fun r : ℝ => ofPQ (r, 0)) fun a b h => by
    have := congrArg toPQ h; simp only [toPQ_ofPQ] at this; exact (Prod.ext_iff.1 this).1
  obtain ⟨Y, hXY, hY⟩ := Infinite.exists_superset_card_eq X 14 hX
  let e : Y ≃ Fin 14 := Y.equivFinOfCardEq hY
  obtain ⟨α, u, h⟩ := one_copy hF (fun k => toPQ (e.symm k)) (fun a b hab => e.symm.injective (Subtype.ext (toPQ_injective hab)))
  refine ⟨(mot α u).symm, fun x hx => ⟨mot α u x, ?_, (mot α u).symm_apply_apply x⟩⟩
  obtain ⟨i, j, hij⟩ := h (e ⟨x, hXY hx⟩)
  rw [Equiv.symm_apply_apply] at hij
  refine Set.mem_iUnion₂.2 ⟨pt (2 * i + j) (√3 * j), ⟨i, j, rfl⟩, ?_⟩
  have t : toPQ (pt (2 * i + j) (√3 * j)) = latPt i j := by
    have := sqrt3_ne
    ext <;> simp [toPQ, pt, latPt]
  have n := nsq_toPQ (mot α u x) (pt (2 * i + j) (√3 * j))
  have m : toPQ (mot α u x) = rot α (toPQ x) - u := toPQ_ofPQ _
  rw [t, m] at n
  rw [mem_ball]
  rw [n] at hij
  exact (sq_lt_one_iff₀ dist_nonneg).1 hij

end SigmaFourteen.Rotlat
