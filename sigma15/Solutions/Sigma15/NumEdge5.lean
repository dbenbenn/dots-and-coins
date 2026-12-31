import Solutions.Sigma15.NumEdge4
/-!
# The polynomials of a box against the exact point
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open SigmaFourteen

theorem ev_nil (x : ℝ) : ev [] x = 0 := rfl
theorem ev2_nil (x y : ℝ) : ev2 [] x y = 0 := rfl
theorem polC_neg (p0 p1 p2 p3 p4 p5 n0 n1 n2 n3 n4 n5 : ℕ) : polC n0 n1 n2 n3 n4 n5 p0 p1 p2 p3 p4 p5 = -polC p0 p1 p2 p3 p4 p5 n0 n1 n2 n3 n4 n5 := by
  change _ = Pol.mk _ _ _ _ _ _ _ _ _ _
  simp [polC]
/-- the polynomial of a biased number -/
def pE (z : ℕ) : Pol := polC (ceP z 0) (ceP z 7) (ceP z 8) (ceP z 14) (ceP z 15) (ceP z 16) (ceN z 0) (ceN z 7) (ceN z 8) (ceN z 14) (ceN z 15) (ceN z 16)
/-- its value -/
def eE (z : ℕ) (x y : ℝ) : ℝ := ev2 (rowsE z) x y
theorem ceZ_eq (z k : ℕ) : ceZ z k = (ceP z k : ℤ) - ceN z k := Int.subNatNat_eq_coe
theorem pE_ev (z : ℕ) (x y w : ℝ) : (pE z).ev x y w = eE z x y := by
  simp only [pE, polC, Pol.ev, eE, rowsE, ev2_cons, ev_cons, ceZ_eq, ev2_nil, ev_nil]
  push_cast; ring
theorem polE_ok {a z : ℕ} (h : polE a z = true) : Rep a (pE z) ∧ (pE z).Bd (2 ^ 29) := by
  simp only [polE, Bool.and_eq_true, Nat.ble_eq, ceA, add'] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨repC_ok h1, ?_⟩
  simp only [Pol.Bd, pE, polC, abs_le]; omega
theorem polN_ok {a z : ℕ} (h : polN a z = true) : Rep a (-pE z) := by
  have := repC_ok (show repC a (pk _ _ _ _ _ _) (pk _ _ _ _ _ _) = true from h)
  rwa [pE, ← polC_neg]
theorem pE_s (z : ℕ) : (pE z).s1 ≤ lin1 z ∧ (pE z).s2 ≤ quad2 z := by
  have a : ∀ p n : ℕ, |(p : ℤ) - n| ≤ p + n := fun p n => abs_le.2 ⟨by omega, by omega⟩
  have a1 := a (ceP z 7) (ceN z 7); have a2 := a (ceP z 8) (ceN z 8); have a3 := a (ceP z 14) (ceN z 14); have a4 := a (ceP z 15) (ceN z 15); have a5 := a (ceP z 16) (ceN z 16)
  simp only [Pol.s1, Pol.s2, pE, polC, lin1, quad2, ceA, add', abs_zero]
  push_cast
  constructor <;> linarith
/-- the lower bound of a polynomial on the square -/
theorem lowE_ok {z : ℕ} {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : 1 ≤ lowE z) : (lowE z : ℝ) ≤ eE z x y := by
  have e : ceP z 0 = lowE z + (ceN z 0 + (lin1 z + quad2 z)) := by unfold lowE at h ⊢; simp only [add', sub'] at h ⊢; omega
  have e := congrArg (Nat.cast (R := ℝ)) e
  simp only [lin1, quad2, ceA, add'] at e
  push_cast at e
  have mm : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun h h' => by rw [abs_mul]; exact mul_le_one₀ h (abs_nonneg _) h'
  have k : ∀ (k : ℕ) {m : ℝ}, |m| ≤ 1 → -((ceP z k : ℝ) + ceN z k) ≤ ((ceP z k : ℝ) - ceN z k) * m := fun k m hm => by
    have a := abs_le.1 hm
    have b := mul_le_mul_of_nonneg_left a.1 (Nat.cast_nonneg (α := ℝ) (ceP z k)); have c := mul_le_mul_of_nonneg_left a.2 (Nat.cast_nonneg (α := ℝ) (ceN z k))
    linarith
  have k1 := k 7 hx; have k2 := k 8 hy; have k3 := k 14 (mm hx hx); have k4 := k 15 (mm hx hy); have k5 := k 16 (mm hy hy)
  simp only [eE, rowsE, ev2_cons, ev_cons, ceZ_eq, ev2_nil, ev_nil]
  push_cast; linarith

/-- **A box from estimates of the points** -/
theorem frmE_ok {b : Box} {X Y Q : ℕ} {S : Set (PQ × ℝ × ℝ)} (h : frmE b X Y Q = true) (hp : ∀ η x y, (η, x, y) ∈ S → |x| ≤ 1 ∧ |y| ≤ 1 ∧ 1 ≤ nsq η ∧ nsq η < 4 / 3 ∧ η ∈ Hex)
    (hS : ∀ η x y, (η, x, y) ∈ S → (η.1 - eE X x y / 2 ^ 28) ^ 2 + (√3 * η.2 - eE Y x y / 2 ^ 28) ^ 2 ≤ ((b.eY : ℝ) / 2 ^ 28) ^ 2 ∧ |√(nsq η) - eE Q x y / 2 ^ 28| ≤ (b.eq : ℝ) / 2 ^ 28) :
    b.OKS S := by
  simp only [frmE, Bool.and_eq_true, Nat.ble_eq, add'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := h
  obtain ⟨r1, b1⟩ := polE_ok h1; obtain ⟨r2, b2⟩ := polE_ok h2; obtain ⟨r3, b3⟩ := polE_ok h3
  have s1 := pE_s X; have s2 := pE_s Y; have s3 := pE_s Q
  refine ⟨⟨_, _, _, r1, r2, polN_ok h4, polN_ok h5, r3, b1, b2, b3, by omega, by omega, by omega, fun η x y hm z => ?_⟩, ⟨a4, a5, a6, a7, a8⟩, hp⟩
  rw [pE_ev, pE_ev, pE_ev]; exact hS η x y hm

/-- the distance -/
theorem qChk_ok {Q dn m1 et eq : ℕ} {σ : List (List ℤ)} {x y s s' : ℝ} (h : qChk Q σ dn m1 et eq = true) (hd : 0 < dn) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hσ : ev2 σ x y = dn * (2 ^ 40 * 2 ^ 40) * s')
    (hs : 1 ≤ s) (hss : |s' - s| ≤ 2 * (m1 / 2 ^ 40) * (et / 2 ^ 40)) : |√s - eE Q x y / 2 ^ 28| ≤ (eq : ℝ) / 2 ^ 28 := by
  simp only [qChk, Bool.and_eq_true, Nat.ble_eq, add', mul'] at h
  obtain ⟨h1, h2⟩ := h
  have b := bd2_ok hx hy (addR (smR (dn * 16777216) (mulR (rowsE Q) (rowsE Q))) (negR σ))
  generalize bd2 (addR (smR (dn * 16777216) (mulR (rowsE Q) (rowsE Q))) (negR σ)) = A at b h2
  rw [ev2_addR, ev2_smR, ev2_mulR, ev2_negR, hσ] at b
  have l := lowE_ok hx hy h1
  change |_ * (eE Q x y * eE Q x y) + _| ≤ _ at b
  generalize eE Q x y = p at b l ⊢
  have l1 : (1 : ℝ) ≤ lowE Q := by exact_mod_cast h1
  generalize lowE Q = l0 at l l1 h2
  have h2 : (72057594037927936 : ℝ) * (A + 2 * dn * m1 * et) ≤ dn * U80 * eq * (l0 + 268435456) := by exact_mod_cast h2
  rw [U80_cast] at h2
  have d0 : (0 : ℝ) < dn := by exact_mod_cast hd
  push_cast at b
  obtain ⟨q, hq⟩ : ∃ q, q = √s := ⟨_, rfl⟩
  have q2 : q ^ 2 = s := by rw [hq]; exact Real.sq_sqrt (by linarith)
  have q1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.2 hs
  rw [← hq]
  have T : 0 < p / 2 ^ 28 + q := add_pos_of_nonneg_of_pos (div_nonneg (by linarith) (by positivity)) (by linarith)
  have k : |(p / 2 ^ 28) ^ 2 - q ^ 2| ≤ (A : ℝ) / (dn * (2 ^ 40 * 2 ^ 40)) + 2 * (m1 / 2 ^ 40) * (et / 2 ^ 40) := by
    have k1 : |(p / 2 ^ 28) ^ 2 - s'| ≤ (A : ℝ) / (dn * (2 ^ 40 * 2 ^ 40)) := by
      rw [le_div_iff₀ (by positivity), ← abs_of_pos (by positivity : (0 : ℝ) < dn * (2 ^ 40 * 2 ^ 40)), ← abs_mul]
      refine le_trans (le_of_eq ?_) b
      congr 1; ring
    have k1 := abs_le.1 k1; have k2 := abs_le.1 hss
    rw [q2, abs_le]; constructor <;> linarith
  have f : |q - p / 2 ^ 28| * (p / 2 ^ 28 + q) ≤ (eq : ℝ) / 2 ^ 28 * (p / 2 ^ 28 + q) := by
    rw [abs_sub_comm, ← abs_of_pos T, ← abs_mul, abs_of_pos T, show (p / 2 ^ 28 - q) * (p / 2 ^ 28 + q) = (p / 2 ^ 28) ^ 2 - q ^ 2 by ring]
    have t : (A : ℝ) / (dn * (2 ^ 40 * 2 ^ 40)) + 2 * ((m1 : ℝ) / 2 ^ 40) * (et / 2 ^ 40) ≤ (eq : ℝ) / 2 ^ 28 * (l0 / 2 ^ 28 + 1) := by
      rw [show (A : ℝ) / (dn * (2 ^ 40 * 2 ^ 40)) + 2 * ((m1 : ℝ) / 2 ^ 40) * (et / 2 ^ 40) = (A + 2 * dn * m1 * et) / (dn * (2 ^ 40 * 2 ^ 40)) by field_simp, div_le_iff₀ (by positivity)]
      linarith
    exact k.trans (t.trans (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right l (by positivity)) q1) (by positivity)))
  exact le_of_mul_le_mul_right f T

/-- the exact point moves by at most four times the change of the tangent -/
theorem pt_shift {A B v τ X ξ : ℝ} (hA : 0 ≤ A) (hA2 : A ≤ 13 / 9) (hB : 0 ≤ B) (hAB : 1 ≤ A + B) (hv : 0 ≤ v ∧ v ≤ 2 / 3) (hτ : 0 ≤ τ ∧ τ ≤ 2 / 3) (hX : 0 ≤ X) (hξ : 0 ≤ ξ)
    (eX : X ^ 2 = A / (1 + v ^ 2) + B) (eξ : ξ ^ 2 = A / (1 + τ ^ 2) + B) (h1 : ξ ≤ 1) : |X - ξ| + |v * X - τ * ξ| ≤ 4 * |v - τ| := by
  obtain ⟨hv0, hv1⟩ := hv; obtain ⟨ht0, ht1⟩ := hτ
  have low : ∀ {w Z : ℝ}, 0 ≤ w → w ≤ 2 / 3 → 0 ≤ Z → Z ^ 2 = A / (1 + w ^ 2) + B → 4 / 5 ≤ Z := fun {w Z} h0 h1 hZ e => by
    have w2 : w ^ 2 ≤ 4 / 9 := by nlinarith
    have k : (A + B) / (1 + w ^ 2) ≤ Z ^ 2 := by
      rw [e, add_div]; exact add_le_add le_rfl (div_le_self hB (by nlinarith [sq_nonneg w]))
    rw [div_le_iff₀ (by positivity)] at k
    by_contra hh
    have : Z ^ 2 ≤ (4 / 5) ^ 2 := pow_le_pow_left₀ hZ (not_le.1 hh).le 2
    nlinarith [sq_nonneg w]
  have l1 := low hv0 hv1 hX eX; have l2 := low ht0 ht1 hξ eξ
  have d0 := abs_nonneg (v - τ)
  have k : |X - ξ| * (X + ξ) ≤ 13 / 9 * (4 / 3) * |v - τ| := by
    have T : 0 < X + ξ := by linarith
    rw [← abs_of_pos T, ← abs_mul, show (X - ξ) * (X + ξ) = X ^ 2 - ξ ^ 2 by ring, eX, eξ]
    have : A / (1 + v ^ 2) + B - (A / (1 + τ ^ 2) + B) = A * ((τ + v) / ((1 + v ^ 2) * (1 + τ ^ 2))) * (τ - v) := by field_simp; ring
    rw [this, abs_mul, abs_sub_comm v]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity)]
    refine mul_le_mul hA2 ?_ (by positivity) (by norm_num)
    refine (div_le_self (by positivity) ?_).trans (by linarith)
    nlinarith [sq_nonneg v, sq_nonneg τ, mul_nonneg (sq_nonneg v) (sq_nonneg τ)]
  have k1 : |X - ξ| ≤ 5 / 4 * |v - τ| := by
    have := mul_le_mul_of_nonneg_left (show 8 / 5 ≤ X + ξ by linarith) (abs_nonneg (X - ξ)); linarith
  have k2 : |v * X - τ * ξ| ≤ 2 / 3 * |X - ξ| + |v - τ| := by
    rw [show v * X - τ * ξ = v * (X - ξ) + (v - τ) * ξ by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hv0]; exact mul_le_mul_of_nonneg_right hv1 (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg hξ]; exact mul_le_of_le_one_right d0 h1
  linarith

/-- the first coordinate -/
theorem fst_near {A B v p C l0 dn m0 ex Z : ℝ} (hB : 0 ≤ B) (hAB : 1 ≤ A + B) (d0 : 0 < dn) (hm : 0 ≤ m0) (hex : 0 ≤ ex) (hr : m0 / 2 ^ 40 ≤ v) (Z0 : 0 ≤ Z) (Z3 : Z ^ 2 * (1 + v ^ 2) = A + B * (1 + v ^ 2))
    (l : l0 ≤ p) (l1 : 1 ≤ l0) (b1 : |dn * 16777216 * (p * p * ((2 ^ 40) ^ 2 * (1 + v ^ 2))) + -(2 ^ 40 * 2 ^ 40 * (dn * (2 ^ 40 * 2 ^ 40) * (A + B * (1 + v ^ 2))))| ≤ C)
    (k1 : 72057594037927936 * C ≤ ex * ((2 ^ 40 * 2 ^ 40 + m0 * m0) * l0 + 2 ^ 40 * 2 ^ 40 * 268435456) * (dn * (2 ^ 40 * 2 ^ 40))) : |p / 2 ^ 28 - Z| ≤ ex / 2 ^ 28 := by
  have Z4 : 1 ≤ (1 + v ^ 2) * Z := by
    by_contra hh
    have h2 : ((1 + v ^ 2) * Z) ^ 2 < 1 := by have := not_le.1 hh; have : 0 ≤ (1 + v ^ 2) * Z := by positivity
                                              nlinarith
    have : ((1 + v ^ 2) * Z) ^ 2 = (A + B * (1 + v ^ 2)) * (1 + v ^ 2) := by rw [← Z3]; ring
    have a1 : 1 ≤ A + B * (1 + v ^ 2) := by nlinarith [mul_nonneg hB (sq_nonneg v)]
    nlinarith [sq_nonneg v]
  have m0v : 1 + ((m0 : ℝ) / 2 ^ 40) ^ 2 ≤ 1 + v ^ 2 := by have := pow_le_pow_left₀ (by positivity) hr 2; linarith
  have T1 : (1 + ((m0 : ℝ) / 2 ^ 40) ^ 2) * (l0 / 2 ^ 28) + 1 ≤ (1 + v ^ 2) * (p / 2 ^ 28 + Z) := by
    rw [mul_add]; exact add_le_add (mul_le_mul m0v (div_le_div_of_nonneg_right l (by positivity)) (by positivity) (by positivity)) Z4
  have T0 : 0 < (1 + v ^ 2) * (p / 2 ^ 28 + Z) := lt_of_lt_of_le (by positivity) T1
  have f : |p / 2 ^ 28 - Z| * ((1 + v ^ 2) * (p / 2 ^ 28 + Z)) ≤ ex / 2 ^ 28 * ((1 + v ^ 2) * (p / 2 ^ 28 + Z)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left T1 (by positivity))
    nth_rewrite 1 [← abs_of_pos T0]
    rw [← abs_mul, show (p / 2 ^ 28 - Z) * ((1 + v ^ 2) * (p / 2 ^ 28 + Z)) = (p / 2 ^ 28) ^ 2 * (1 + v ^ 2) - Z ^ 2 * (1 + v ^ 2) by ring, Z3]
    have g : |(p / 2 ^ 28) ^ 2 * (1 + v ^ 2) - (A + B * (1 + v ^ 2))| ≤ C / (dn * (2 ^ 40) ^ 4) := by
      rw [le_div_iff₀ (by positivity), ← abs_of_pos (by positivity : (0 : ℝ) < dn * (2 ^ 40) ^ 4), ← abs_mul]
      refine le_trans (le_of_eq ?_) b1
      congr 1; ring
    refine g.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact le_of_mul_le_mul_right f T0

/-- **The point** `(ξ, τ ξ)`, `ξ² = A / (1 + τ²) + B` -/
theorem pChk_ok {X Y dn m0 m1 et ex eY : ℕ} {V : List ℤ} {σ : List (List ℤ)} {x y A B τ ξ : ℝ} (h : pChk X Y V (onep V) σ dn m0 m1 et ex eY = true) (hd : 0 < dn) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hσ : ev2 σ x y = dn * (2 ^ 40 * 2 ^ 40) * (A + B * (1 + (ev V x / 2 ^ 40) ^ 2))) (hr : (m0 : ℝ) / 2 ^ 40 ≤ ev V x / 2 ^ 40 ∧ ev V x / 2 ^ 40 ≤ m1 / 2 ^ 40) (h1 : (m1 : ℝ) / 2 ^ 40 ≤ 2 / 3)
    (hτ : 0 ≤ τ ∧ τ ≤ 2 / 3) (hn : |ev V x / 2 ^ 40 - τ| ≤ (et : ℝ) / 2 ^ 40) (hA : 0 ≤ A) (hA2 : A ≤ 13 / 9) (hB : 0 ≤ B) (hAB : 1 ≤ A + B) (hξ : 0 ≤ ξ) (eξ : ξ ^ 2 = A / (1 + τ ^ 2) + B) (hξ1 : ξ ≤ 1) :
    (ξ - eE X x y / 2 ^ 28) ^ 2 + (τ * ξ - eE Y x y / 2 ^ 28) ^ 2 ≤ ((eY : ℝ) / 2 ^ 28) ^ 2 := by
  simp only [pChk, Bool.and_eq_true, Nat.ble_eq, add', mul', sub', div'] at h
  obtain ⟨⟨⟨k1, k0⟩, k2⟩, k3⟩ := h
  have b1 := bd2_ok hx hy (addR (smR (dn * 16777216) (mulR (mulR (rowsE X) (rowsE X)) [onep V])) (negR (smR U80 σ)))
  have b2 := bd2_ok hx hy (addR (smR U40 (rowsE Y)) (negR (mulR (rowsE X) [V])))
  generalize bd2 (addR (smR (dn * 16777216) (mulR (mulR (rowsE X) (rowsE X)) [onep V])) (negR (smR U80 σ))) = C at b1 k1
  generalize bd2 (addR (smR U40 (rowsE Y)) (negR (mulR (rowsE X) [V]))) = D at b2 k3
  rw [ev2_addR, ev2_smR, ev2_mulR, ev2_mulR, ev2_negR, ev2_smR, ev2_one, ev_onep, hσ] at b1
  rw [ev2_addR, ev2_smR, ev2_negR, ev2_mulR, ev2_one] at b2
  have l := lowE_ok hx hy k0
  change |_ * (eE X x y * eE X x y * _) + _| ≤ _ at b1
  change |_ * eE Y x y + -(eE X x y * _)| ≤ _ at b2
  generalize eE X x y = p at b1 b2 l ⊢
  generalize eE Y x y = q at b2 ⊢
  have l1 : (1 : ℝ) ≤ lowE X := by exact_mod_cast k0
  generalize lowE X = l0 at l l1 k1
  obtain ⟨v, hv⟩ : ∃ v, v = ev V x / 2 ^ 40 := ⟨_, rfl⟩
  have hv' : ev V x = 2 ^ 40 * v := by rw [hv]; ring
  rw [← hv] at b1 hr hn
  rw [hv'] at b2
  obtain ⟨z, hz⟩ : ∃ z, z = et / 1024 + 1 := ⟨_, rfl⟩
  rw [← hz] at k2 k3
  have z1 : 4 * ((et : ℝ) / 2 ^ 40) ≤ z / 2 ^ 28 := by
    have := div_up (a := (et : ℝ)) (n := et) (d := 1024) (by norm_num) le_rfl
    have e : (z : ℝ) = ((et / 1024 : ℕ) : ℝ) + 1 := by rw [hz]; push_cast; rfl
    rw [← e] at this
    push_cast at this
    linarith
  have k3 : (ex * ex * U80 + (ex * m1 + D) * (ex * m1 + D) : ℝ) ≤ (eY - z) * (eY - z) * U80 := by rw [← Nat.cast_sub k2]; exact_mod_cast k3
  have k1 : (72057594037927936 : ℝ) * C ≤ ex * ((U80 + m0 * m0) * l0 + U80 * 268435456) * (dn * U80) := by exact_mod_cast k1
  rw [U80_cast] at b1 k1 k3
  rw [U40_cast] at b2
  push_cast at b1
  have d0 : (0 : ℝ) < dn := by exact_mod_cast hd
  have v0 : 0 ≤ v := (by positivity : (0 : ℝ) ≤ m0 / 2 ^ 40).trans hr.1
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = √(A / (1 + v ^ 2) + B) := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := hZ ▸ Real.sqrt_nonneg _
  have Z2 : Z ^ 2 = A / (1 + v ^ 2) + B := by rw [hZ]; exact Real.sq_sqrt (by positivity)
  have Z3 : Z ^ 2 * (1 + v ^ 2) = A + B * (1 + v ^ 2) := by rw [Z2]; field_simp
  have sh := pt_shift hA hA2 hB hAB ⟨v0, hr.2.trans h1⟩ hτ Z0 hξ Z2 eξ hξ1
  -- the first coordinate
  have dx : |p / 2 ^ 28 - Z| ≤ (ex : ℝ) / 2 ^ 28 := fst_near hB hAB d0 (Nat.cast_nonneg m0) (Nat.cast_nonneg ex) hr.1 Z0 Z3 l l1 b1 k1
  have dy : |q / 2 ^ 28 - p / 2 ^ 28 * v| ≤ (D : ℝ) / 2 ^ 40 / 2 ^ 28 := by
    rw [div_div, le_div_iff₀ (by positivity), ← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40 * 2 ^ 28), ← abs_mul]
    refine le_trans (le_of_eq ?_) b2
    congr 1; ring
  have dy2 : |q / 2 ^ 28 - v * Z| ≤ ((ex : ℝ) * (m1 / 2 ^ 40) + D / 2 ^ 40) / 2 ^ 28 := by
    rw [show q / 2 ^ 28 - v * Z = (q / 2 ^ 28 - p / 2 ^ 28 * v) + (p / 2 ^ 28 - Z) * v by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg v0]
    have := mul_le_mul dx hr.2 v0 (by positivity)
    have e : ((ex : ℝ) * (m1 / 2 ^ 40) + D / 2 ^ 40) / 2 ^ 28 = D / 2 ^ 40 / 2 ^ 28 + ex / 2 ^ 28 * (m1 / 2 ^ 40) := by ring
    rw [e]; exact add_le_add dy this
  have zE : (0 : ℝ) ≤ (eY - z) / 2 ^ 28 := div_nonneg (sub_nonneg.2 (by exact_mod_cast k2)) (by positivity)
  have n1 : (Z - p / 2 ^ 28) ^ 2 + (v * Z - q / 2 ^ 28) ^ 2 ≤ (((eY : ℝ) - z) / 2 ^ 28) ^ 2 := by
    have a1 := pow_le_pow_left₀ (abs_nonneg _) dx 2; have a2 := pow_le_pow_left₀ (abs_nonneg _) dy2 2
    rw [sq_abs] at a1 a2
    have a3 : ((ex : ℝ) / 2 ^ 28) ^ 2 + ((ex * (m1 / 2 ^ 40) + D / 2 ^ 40) / 2 ^ 28) ^ 2 ≤ ((eY - z) / 2 ^ 28) ^ 2 := by linarith
    linarith
  have n2 : (ξ - Z) ^ 2 + (τ * ξ - v * Z) ^ 2 ≤ ((z : ℝ) / 2 ^ 28) ^ 2 := by
    have a : |Z - ξ| + |v * Z - τ * ξ| ≤ (z : ℝ) / 2 ^ 28 := sh.trans (by linarith)
    have a1 := pow_le_pow_left₀ (by positivity) a 2
    have := sq_abs (Z - ξ); have := sq_abs (v * Z - τ * ξ)
    have : 0 ≤ |Z - ξ| * |v * Z - τ * ξ| := by positivity
    linarith
  have := Model.UV.tri zE (by positivity) n1 n2
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
end SigmaFifteen.Num
