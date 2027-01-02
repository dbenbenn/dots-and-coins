import Solutions.Sigma14R.RI
import Solutions.Sigma14.PartJN3D
import Solutions.Sigma14.PartS2
/-! The records of the table against the bounds at the nodes of the grid. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace SigmaFourteen.Rotlat
open Finset PartB PartH MeasureTheory

/-! ### The shortfall near `0` -/

theorem polar (x : PQ) : ∃ α, x = circ √(nsq x) α := by
  set w : ℂ := ⟨x.1, √3 * x.2⟩
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : √3 ≠ 0 := by positivity
  have hn : ‖w‖ = √(nsq x) := by rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp only [w, nsq]; linear_combination x.2 ^ 2 * s3
  refine ⟨w.arg, ?_⟩
  rw [← hn]; ext <;> simp only [circ]
  · exact (Complex.norm_mul_cos_arg w).symm
  · rw [Complex.norm_mul_sin_arg w]; simp only [w]; field_simp

theorem K_near {x : PQ} (h0 : 0 < nsq x) (h1 : nsq x ≤ (1 / 80) ^ 2) : K x ≤ √(nsq x) / 2 := by
  set r := √(nsq x)
  have hr0 : 0 < r := Real.sqrt_pos.2 h0
  have hr : r ≤ 1 / 80 := Real.sqrt_le_iff.2 ⟨by norm_num, h1⟩
  have hr2 : r ^ 2 = nsq x := Real.sq_sqrt h0.le
  have g : ∀ y, nsq y = nsq x → volume.real (KSet y ∩ Sec) ≤ PartS2.G r y := fun y hy => by
    obtain ⟨α, hα⟩ := polar y
    rw [hy] at hα
    have := PartS2.SK_le_G hr0 hr α
    rw [← hα] at this; exact this
  have rot : ∀ y, nsq (rotL y) = nsq y := fun y => by simp only [rotL, nsq]; ring
  have ref : ∀ y, nsq (refL y) = nsq y := fun y => by simp only [refL, nsq]; ring
  have itr : ∀ k, nsq (rotL^[k] x) = nsq x := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', rot, ih]
  refine (PartC1.K_le_sectors x).trans ((sum_le_sum fun k _ => add_le_add (g _ (itr k)) (g _ ((ref _).trans (itr k)))).trans ?_)
  have e : x.1 ^ 2 + 3 * x.2 ^ 2 = r ^ 2 := hr2.symm
  simp only [sum_range_succ, range_zero, sum_empty, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, PartS2.G, PartS2.U, PartS2.V, rotL, refL]
  have e' : x.1 ^ 2 / r + 3 * x.2 ^ 2 / r = r := by rw [← add_div, e]; field_simp
  ring_nf at e' ⊢
  nlinarith [e', hr0]

/-! ### Records -/

/-- the fields of a record -/
def fW (rc : ℕ) : ℕ := Nat.land rc (Nat.sub (2 ^ 96) 1)
def f1 (rc : ℕ) : ℕ := Nat.land (Nat.shiftRight rc 96) (Nat.sub (2 ^ 20) 1)
def f2 (rc : ℕ) : ℕ := Nat.land (Nat.shiftRight rc 116) (Nat.sub (2 ^ 20) 1)
def g1 (rc : ℕ) : ℕ := Nat.land (Nat.shiftRight rc 136) (Nat.sub (2 ^ 60) 1)
def e1 (rc : ℕ) : ℕ := Nat.land (Nat.shiftRight rc 196) (Nat.sub (2 ^ 60) 1)
def g2 (rc : ℕ) : ℕ := Nat.land (Nat.shiftRight rc 256) (Nat.sub (2 ^ 60) 1)
def e2 (rc : ℕ) : ℕ := Nat.shiftRight rc 316

theorem lm (x n : ℕ) : Nat.land x (Nat.sub (2 ^ n) 1) = x % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod x n
theorem sr' (x n : ℕ) : Nat.shiftRight x n = x / 2 ^ n := Nat.shiftRight_eq_div_pow x n
theorem fW_eq (rc : ℕ) : rW rc = fW rc := (lm rc 96).symm
theorem f1_eq (rc : ℕ) : rb1 rc = f1 rc := by unfold f1; rw [lm, sr']; rfl
theorem f2_eq (rc : ℕ) : rb2 rc = f2 rc := by unfold f2; rw [lm, sr']; rfl
theorem g1_eq (rc : ℕ) : rl1 rc = g1 rc := by unfold g1; rw [lm, sr']; rfl
theorem e1_eq (rc : ℕ) : rh1 rc = e1 rc := by unfold e1; rw [lm, sr']; rfl
theorem g2_eq (rc : ℕ) : rl2 rc = g2 rc := by unfold g2; rw [lm, sr']; rfl
theorem e2_eq (rc : ℕ) : rh2 rc = e2 rc := by unfold e2; rw [sr']; rfl

/-- `192 2^46` -/
def OF : ℕ := 13510798882111488
/-- widening of the boxes -/
def w1 : ℕ := 18700141921
def w2 : ℕ := 10796531972

/-- the box `[s1, t1] × [s2, t2]` is inside the widened box of the record -/
noncomputable def regok (rc s1 t1 s2 t2 : ℕ) : Bool :=
  and' (and' (Nat.ble (g1 rc) (Nat.add s1 w1)) (Nat.ble t1 (Nat.add (e1 rc) w1))) (and' (Nat.ble (g2 rc) (Nat.add s2 w2)) (Nat.ble t2 (Nat.add (e2 rc) w2)))
/-- the bound of the record at the point `(X, Y)` is below `U - 1` -/
noncomputable def nok1 (W b1 b2 l1 l2 X Y U : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.add W (Nat.mul 256 (Nat.add (Nat.mul b1 X) (Nat.mul b2 Y)))) (Nat.mul 134217728 (Nat.add l1 l2))) (2 ^ 46))
    (Nat.add (Nat.add (Nat.mul (2 ^ 46) U) (Nat.mul 256 (Nat.add (Nat.mul b1 l1) (Nat.mul b2 l2)))) (Nat.mul 134217728 (Nat.add X Y)))
noncomputable def nok (rc a b u : ℕ) : Bool := nok1 (fW rc) (f1 rc) (f2 rc) (g1 rc) (g2 rc) (Nat.add (Nat.mul a (2 ^ 36)) OF) (Nat.add (Nat.mul b (2 ^ 35)) OF) (ul u a)

/-- the affine bound of a record, in units `1 / (3072 2^16)` -/
noncomputable def aff (rc : ℕ) (x : PQ) : ℝ :=
  ((fW rc : ℝ) + 256 * (((f1 rc : ℝ) - 2 ^ 19) * (2 ^ 46 * x.1 + OF - g1 rc) + ((f2 rc : ℝ) - 2 ^ 19) * (2 ^ 46 * x.2 + OF - g2 rc))) / 2 ^ 46

theorem nok_sound {rc a b u : ℕ} (h : nok rc a b u = true) : aff rc (a / 1024, b / 2048) ≤ (ul u a : ℝ) - 1 := by
  have h := Nat.le_of_ble_eq_true h
  simp only [Nat.add_eq, Nat.mul_eq] at h
  have h := (Nat.cast_le (α := ℝ)).2 h
  push_cast at h
  unfold aff; simp only
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem regok_sound {rc s1 t1 s2 t2 : ℕ} (h : regok rc s1 t1 s2 t2 = true) (hr : RecOK K PartJ.N3.rho rc) {x : PQ}
    (h1 : (s1 : ℝ) ≤ 2 ^ 46 * x.1 + OF) (h2 : 2 ^ 46 * x.1 + OF ≤ t1) (h3 : (s2 : ℝ) ≤ 2 ^ 46 * x.2 + OF) (h4 : 2 ^ 46 * x.2 + OF ≤ t2) : K x * (3072 * 2 ^ 16) ≤ aff rc x := by
  obtain ⟨ha, hb⟩ := and'_iff.1 h
  obtain ⟨a1, a2⟩ := and'_iff.1 ha
  obtain ⟨b1, b2⟩ := and'_iff.1 hb
  have a1 : g1 rc ≤ s1 + w1 := Nat.le_of_ble_eq_true a1
  have a2 : t1 ≤ e1 rc + w1 := Nat.le_of_ble_eq_true a2
  have b1 : g2 rc ≤ s2 + w2 := Nat.le_of_ble_eq_true b1
  have b2 : t2 ≤ e2 rc + w2 := Nat.le_of_ble_eq_true b2
  have a1 : (g1 rc : ℝ) ≤ s1 + w1 := by exact_mod_cast a1
  have a2 : (t1 : ℝ) ≤ e1 rc + w1 := by exact_mod_cast a2
  have b1 : (g2 rc : ℝ) ≤ s2 + w2 := by exact_mod_cast b1
  have b2 : (t2 : ℝ) ≤ e2 rc + w2 := by exact_mod_cast b2
  have r1 : (w1 : ℝ) ≤ PartJ.N3.rho * 2 ^ 46 := by unfold w1 PartJ.N3.rho; norm_num
  have r2 : (w2 : ℝ) ≤ PartJ.N3.rho / √3 * 2 ^ 46 := by
    have : √3 ≤ 17320508076 / 10 ^ 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have p : (0:ℝ) < √3 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ p]
    calc (w2 : ℝ) * √3 ≤ w2 * (17320508076 / 10 ^ 10) := by gcongr
      _ ≤ _ := by unfold w2 PartJ.N3.rho; norm_num
  have o : (OF : ℝ) = 192 * 2 ^ 46 := by unfold OF; norm_num
  rw [o] at h1 h2 h3 h4
  have := hr x (by rw [g1_eq]; linarith) (by rw [e1_eq]; linarith) (by rw [g2_eq]; linarith) (by rw [e2_eq]; linarith)
  rw [fW_eq, f1_eq, f2_eq, g1_eq, g2_eq, le_div_iff₀ (by positivity)] at this
  unfold aff; rw [le_div_iff₀ (by positivity), o]; linarith

/-- the bound of `K` on the square `(a, b)` by the four bounds at its corners -/
def Good (u u' b a : ℕ) : Prop := ∀ x : PQ, (a : ℝ) ≤ 1024 * x.1 → 1024 * x.1 ≤ a + 1 → (b : ℝ) ≤ 2048 * x.2 → 2048 * x.2 ≤ b + 1 → 0 < x.1 → 3 * x.2 ≤ x.1 →
  (ul u a ≠ 0 ∧ ul u (a + 1) ≠ 0 ∧ ul u' a ≠ 0 ∧ ul u' (a + 1) ≠ 0) ∧
  K x * (3072 * 2 ^ 16) ≤ bil (1024 * x.1 - a) (2048 * x.2 - b) (ul u a - 1) (ul u (a + 1) - 1) (ul u' a - 1) (ul u' (a + 1) - 1)

theorem aff_bil (rc a b : ℕ) (x : PQ) : aff rc x = bil (1024 * x.1 - a) (2048 * x.2 - b) (aff rc (a / 1024, b / 2048)) (aff rc (((a + 1 : ℕ) : ℝ) / 1024, b / 2048))
    (aff rc (a / 1024, ((b + 1 : ℕ) : ℝ) / 2048)) (aff rc (((a + 1 : ℕ) : ℝ) / 1024, ((b + 1 : ℕ) : ℝ) / 2048)) := by
  unfold aff bil; push_cast; ring

/-- a square whose record bound lies below all four values -/
theorem good_of {rc u u' b a : ℕ} (z1 : Nat.blt 0 (ul u a) = true) (z2 : Nat.blt 0 (ul u (a + 1)) = true) (z3 : Nat.blt 0 (ul u' a) = true) (z4 : Nat.blt 0 (ul u' (a + 1)) = true)
    (n1 : nok rc a b u = true) (n2 : nok rc (a + 1) b u = true) (n3 : nok rc a (b + 1) u' = true) (n4 : nok rc (a + 1) (b + 1) u' = true)
    {x : PQ} (h1 : (a : ℝ) ≤ 1024 * x.1) (h2 : 1024 * x.1 ≤ a + 1) (h3 : (b : ℝ) ≤ 2048 * x.2) (h4 : 2048 * x.2 ≤ b + 1) (hK : K x * (3072 * 2 ^ 16) ≤ aff rc x) :
    (ul u a ≠ 0 ∧ ul u (a + 1) ≠ 0 ∧ ul u' a ≠ 0 ∧ ul u' (a + 1) ≠ 0) ∧
    K x * (3072 * 2 ^ 16) ≤ bil (1024 * x.1 - a) (2048 * x.2 - b) (ul u a - 1) (ul u (a + 1) - 1) (ul u' a - 1) (ul u' (a + 1) - 1) := by
  have z : ∀ n, Nat.blt 0 n = true → n ≠ 0 := fun n h => by have : 0 < n := Nat.le_of_ble_eq_true h; omega
  refine ⟨⟨z _ z1, z _ z2, z _ z3, z _ z4⟩, hK.trans ?_⟩
  rw [aff_bil rc a b x]
  exact bil_mono (by linarith) (by linarith) (by linarith) (by linarith) (nok_sound n1) (nok_sound n2) (nok_sound n3) (nok_sound n4)

/-! ### Rows -/

noncomputable def fetch (T : Tr) (id : ℕ) : ℕ := trec (trGet T (Nat.shiftRight id 6)) (Nat.land id 63)
theorem fetch_ok {T : Tr} {f : PQ → ℝ} {ρ : ℝ} (hT : BlkOK f ρ T) {id : ℕ} (h : Nat.ble id 524287 = true) (h0 : Nat.blt 0 (fetch T id) = true) : RecOK f ρ (fetch T id) := by
  have h : id ≤ 524287 := Nat.le_of_ble_eq_true h
  have h0 : 0 < fetch T id := Nat.le_of_ble_eq_true h0
  have a1 : Nat.shiftRight id 6 < 8192 := by rw [sr']; omega
  have a2 : Nat.land id 63 < 64 := by rw [show Nat.land id 63 = id % 64 from Nat.and_two_pow_sub_one_eq_mod id 6]; exact Nat.mod_lt _ (by norm_num)
  rcases hT _ a1 _ a2 with h | h
  · unfold fetch at h0; omega
  · exact h

noncomputable def nd (rc u u' b a : ℕ) : Bool := and' (and' (Nat.blt 0 (ul u a)) (Nat.blt 0 (ul u' a))) (and' (nok rc a b u) (nok rc a (Nat.add b 1) u'))

/-- `n` squares from `a` on under one record -/
noncomputable def ent0 (T : Tr) (u u' b a n id : ℕ) : Bool :=
  and' (Nat.ble id 524287) (force (fun rc => and' (Nat.blt 0 rc) (and'
    (regok rc (Nat.add (Nat.mul a (2 ^ 36)) OF) (Nat.add (Nat.mul (Nat.add a n) (2 ^ 36)) OF) (Nat.add (Nat.mul b (2 ^ 35)) OF) (Nat.add (Nat.mul (Nat.add b 1) (2 ^ 35)) OF))
    (allB (Nat.add n 1) fun t => nd rc u u' b (Nat.add a t)))) (fetch T id))

theorem ent0_sound {T : Tr} (hT : BlkOK K PartJ.N3.rho T) {u u' b a n id : ℕ} (h : ent0 T u u' b a n id = true) : ∀ a', a ≤ a' → a' < a + n → Good u u' b a' := by
  intro a' h1 h2 x x1 x2 x3 x4 _ _
  obtain ⟨i1, h⟩ := and'_iff.1 h
  rw [force_eq] at h
  obtain ⟨i2, h⟩ := and'_iff.1 h
  obtain ⟨i3, h⟩ := and'_iff.1 h
  have hr := fetch_ok hT i1 i2
  generalize fetch T id = rc at *
  have q1 := allB_iff h (a' - a) (by change a' - a < n + 1; omega)
  have q2 := allB_iff h (a' + 1 - a) (by change a' + 1 - a < n + 1; omega)
  rw [show Nat.add a (a' - a) = a' by change a + (a' - a) = a'; omega] at q1
  rw [show Nat.add a (a' + 1 - a) = a' + 1 by change a + (a' + 1 - a) = a' + 1; omega] at q2
  obtain ⟨p, q⟩ := and'_iff.1 q1; obtain ⟨p1, p2⟩ := and'_iff.1 p; obtain ⟨p3, p4⟩ := and'_iff.1 q
  obtain ⟨p, q⟩ := and'_iff.1 q2; obtain ⟨q1, q2⟩ := and'_iff.1 p; obtain ⟨q3, q4⟩ := and'_iff.1 q
  refine good_of p1 q1 p2 q2 p3 q3 p4 q4 x1 x2 x3 x4 (regok_sound i3 hr ?_ ?_ ?_ ?_)
  · have : (a : ℝ) ≤ a' := by exact_mod_cast h1
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast; linarith
  · have : (a' : ℝ) + 1 ≤ a + n := by exact_mod_cast h2
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast; linarith
  · simp only [Nat.add_eq, Nat.mul_eq]; push_cast; linarith
  · simp only [Nat.add_eq, Nat.mul_eq]; push_cast; linarith

/-- one square, divided in `8 × 8` parts with their own records (parts beyond the line `x₁ = 3 x₂` are skipped) -/
noncomputable def ent2 (T : Tr) (u u' b a ids : ℕ) : Bool :=
  allB 8 fun i => allB 8 fun j => or' (Nat.blt (Nat.mul 2 (Nat.add (Nat.add (Nat.mul 8 a) i) 1)) (Nat.mul 3 (Nat.add (Nat.mul 8 b) j))) ((fun id => and' (Nat.ble id 524287) (force (fun rc => and' (Nat.blt 0 rc) (and'
    (regok rc (Nat.add (Nat.mul (Nat.add (Nat.mul 8 a) i) (2 ^ 33)) OF) (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 8 a) i) 1) (2 ^ 33)) OF)
      (Nat.add (Nat.mul (Nat.add (Nat.mul 8 b) j) (2 ^ 32)) OF) (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 8 b) j) 1) (2 ^ 32)) OF))
    (and' (nd rc u u' b a) (nd rc u u' b (Nat.add a 1))))) (fetch T id))) (Nat.land (Nat.shiftRight ids (Nat.mul 15 (Nat.add (Nat.mul 8 i) j))) 32767))

theorem part8 {y : ℝ} {a : ℕ} (h1 : (a : ℝ) ≤ y) (h2 : y ≤ a + 1) : ∃ i < 8, ((8 * a + i : ℕ) : ℝ) ≤ 8 * y ∧ 8 * y ≤ ((8 * a + i + 1 : ℕ) : ℝ) := by
  by_cases h : 8 * y < 8 * a + 7
  · have p : 0 ≤ 8 * y - 8 * a := by linarith
    refine ⟨⌊8 * y - 8 * a⌋₊, ?_, ?_, ?_⟩
    · have := (Nat.floor_lt p).2 (show 8 * y - 8 * a < (8 : ℕ) by push_cast; linarith); exact this
    · have := Nat.floor_le p; push_cast; linarith
    · have := Nat.lt_floor_add_one (8 * y - 8 * a); push_cast; linarith
  · exact ⟨7, by norm_num, by push_cast; linarith, by push_cast; linarith⟩

theorem ent2_sound {T : Tr} (hT : BlkOK K PartJ.N3.rho T) {u u' b a ids : ℕ} (h : ent2 T u u' b a ids = true) : Good u u' b a := by
  intro x x1 x2 x3 x4 _ x6
  obtain ⟨i, hi, i1, i2⟩ := part8 x1 x2
  obtain ⟨j, hj, j1, j2⟩ := part8 x3 x4
  have h := (or'_iff.1 (allB_iff (allB_iff h i hi) j hj)).resolve_left fun h => by
    have h : 2 * (8 * a + i + 1) < 3 * (8 * b + j) := Nat.le_of_ble_eq_true h
    have h : (2 * (8 * a + i + 1) : ℝ) < 3 * (8 * b + j) := by exact_mod_cast h
    push_cast at i2 j1; linarith
  simp only at h
  generalize Nat.land (Nat.shiftRight ids (Nat.mul 15 (Nat.add (Nat.mul 8 i) j))) 32767 = id at h
  obtain ⟨k1, h⟩ := and'_iff.1 h
  rw [force_eq] at h
  obtain ⟨k2, h⟩ := and'_iff.1 h
  obtain ⟨k3, h⟩ := and'_iff.1 h
  have hr := fetch_ok hT k1 k2
  generalize fetch T id = rc at *
  obtain ⟨q1, q2⟩ := and'_iff.1 h
  obtain ⟨p, q⟩ := and'_iff.1 q1; obtain ⟨p1, p2⟩ := and'_iff.1 p; obtain ⟨p3, p4⟩ := and'_iff.1 q
  obtain ⟨p, q⟩ := and'_iff.1 q2; obtain ⟨q1, q2⟩ := and'_iff.1 p; obtain ⟨q3, q4⟩ := and'_iff.1 q
  push_cast at i1 i2 j1 j2
  refine good_of p1 q1 p2 q2 p3 q3 p4 q4 x1 x2 x3 x4 (regok_sound k3 hr ?_ ?_ ?_ ?_) <;> simp only [Nat.add_eq, Nat.mul_eq] <;> push_cast <;> linarith

/-- a square near `0`: the bounds are at least the distances of the corners from `0`, in units `1 / (6144 2^16)` -/
noncomputable def nr (u a b : ℕ) : Bool := and' (Nat.blt 0 (ul u a)) (Nat.ble (Nat.mul 2415919104 (Nat.add (Nat.mul (Nat.mul 4 a) a) (Nat.mul (Nat.mul 3 b) b))) (Nat.mul (Nat.sub (ul u a) 1) (Nat.sub (ul u a) 1)))
noncomputable def ent1 (u u' b a : ℕ) : Bool :=
  and' (Nat.ble (Nat.add (Nat.mul (Nat.mul 4 (Nat.add a 1)) (Nat.add a 1)) (Nat.mul (Nat.mul 3 (Nat.add b 1)) (Nat.add b 1))) 655)
    (and' (and' (nr u a b) (nr u (Nat.add a 1) b)) (and' (nr u' a (Nat.add b 1)) (nr u' (Nat.add a 1) (Nat.add b 1))))

theorem nr_sound {u a b : ℕ} (h : nr u a b = true) (x : PQ) : ul u a ≠ 0 ∧ ip x (a / 1024, b / 2048) * (3072 * 2 ^ 15) ≤ √(nsq x) * ((ul u a : ℝ) - 1) := by
  obtain ⟨h0, h⟩ := and'_iff.1 h
  have h0 : 0 < ul u a := Nat.le_of_ble_eq_true h0
  refine ⟨by omega, ?_⟩
  have h := Nat.le_of_ble_eq_true h
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  have h := (Nat.cast_le (α := ℝ)).2 h
  rw [Nat.cast_mul (_ - _), Nat.cast_sub (show 1 ≤ ul u a from h0)] at h
  push_cast at h
  have U0 : (0:ℝ) ≤ (ul u a : ℝ) - 1 := by have : (1:ℝ) ≤ ul u a := by exact_mod_cast h0
                                           linarith
  have n0 : 0 ≤ nsq x := by unfold nsq; positivity
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) U0)
  rw [mul_pow (√(nsq x)), Real.sq_sqrt n0]
  have cs : (ip x (a / 1024, b / 2048)) ^ 2 ≤ nsq x * ((4 * a * a + 3 * b * b) / 2 ^ 22) := by
    unfold ip nsq; simp only
    nlinarith [sq_nonneg (x.1 * (b / 2048 : ℝ) - x.2 * (a / 1024))]
  calc (ip x (a / 1024, b / 2048) * (3072 * 2 ^ 15)) ^ 2 = (ip x (a / 1024, b / 2048)) ^ 2 * (3072 * 2 ^ 15) ^ 2 := by ring
    _ ≤ nsq x * ((4 * a * a + 3 * b * b) / 2 ^ 22) * (3072 * 2 ^ 15) ^ 2 := by gcongr
    _ = nsq x * (2415919104 * (4 * a * a + 3 * b * b)) := by ring
    _ ≤ nsq x * (((ul u a : ℝ) - 1) * ((ul u a : ℝ) - 1)) := by gcongr
    _ = _ := by ring

theorem ent1_sound {u u' b a : ℕ} (h : ent1 u u' b a = true) : Good u u' b a := by
  intro x x1 x2 x3 x4 x0 _
  obtain ⟨h0, h⟩ := and'_iff.1 h
  obtain ⟨h1, h2⟩ := and'_iff.1 h
  obtain ⟨a1, a2⟩ := and'_iff.1 h1
  obtain ⟨a3, a4⟩ := and'_iff.1 h2
  obtain ⟨b1, c1⟩ := nr_sound a1 x
  obtain ⟨b2, c2⟩ := nr_sound a2 x
  obtain ⟨b3, c3⟩ := nr_sound a3 x
  obtain ⟨b4, c4⟩ := nr_sound a4 x
  refine ⟨⟨b1, b2, b3, b4⟩, ?_⟩
  have h0 := Nat.le_of_ble_eq_true h0
  simp only [Nat.add_eq, Nat.mul_eq] at h0
  have h0 := (Nat.cast_le (α := ℝ)).2 h0
  push_cast at h0
  have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have b0 : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have p : 0 < nsq x := by unfold nsq; positivity
  have q : nsq x ≤ (1 / 80) ^ 2 := by
    have q1 : (1024 * x.1) ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ (by linarith) x2 2
    have q2 : (2048 * x.2) ^ 2 ≤ (b + 1) ^ 2 := pow_le_pow_left₀ (by linarith) x4 2
    unfold nsq; nlinarith
  have hK := K_near p q
  have r0 : 0 < √(nsq x) := Real.sqrt_pos.2 p
  have rr : √(nsq x) ^ 2 = nsq x := Real.sq_sqrt p.le
  have m := bil_mono (s := 1024 * x.1 - a) (t := 2048 * x.2 - b) (by linarith) (by linarith) (by linarith) (by linarith) c1 c2 c3 c4
  have l1 : bil (1024 * x.1 - a) (2048 * x.2 - b) (ip x (a / 1024, b / 2048) * (3072 * 2 ^ 15)) (ip x (((a.add 1 : ℕ) : ℝ) / 1024, b / 2048) * (3072 * 2 ^ 15))
      (ip x (a / 1024, ((b.add 1 : ℕ) : ℝ) / 2048) * (3072 * 2 ^ 15)) (ip x (((a.add 1 : ℕ) : ℝ) / 1024, ((b.add 1 : ℕ) : ℝ) / 2048) * (3072 * 2 ^ 15)) = nsq x * (3072 * 2 ^ 15) := by
    simp only [Nat.add_eq]; unfold bil ip nsq; push_cast; ring
  rw [l1] at m
  have l2 : ∀ A B C D : ℝ, bil (1024 * x.1 - a) (2048 * x.2 - b) (√(nsq x) * A) (√(nsq x) * B) (√(nsq x) * C) (√(nsq x) * D) = √(nsq x) * bil (1024 * x.1 - a) (2048 * x.2 - b) A B C D := fun A B C D => by
    unfold bil; ring
  rw [l2] at m
  have m' : √(nsq x) * (√(nsq x) * (3072 * 2 ^ 15)) ≤ √(nsq x) * bil (1024 * x.1 - a) (2048 * x.2 - b) (ul u a - 1) (ul u (a + 1) - 1) (ul u' a - 1) (ul u' (a + 1) - 1) := by
    refine le_trans (le_of_eq ?_) m; rw [← mul_assoc, ← sq, rr]
  have := le_of_mul_le_mul_left m' r0
  linarith

/-- an entry: `n + 2048 (tag + 4 payload)` -/
noncomputable def ent (T : Tr) (u u' b a e : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool)
    (and' (Nat.beq (Nat.land e 2047) 1) (@Bool.rec (fun _ => Bool) (ent2 T u u' b a (Nat.shiftRight e 13)) (ent1 u u' b a) (Nat.beq (Nat.land (Nat.shiftRight e 11) 3) 1)))
    (ent0 T u u' b a (Nat.land e 2047) (Nat.shiftRight e 13)) (Nat.beq (Nat.land (Nat.shiftRight e 11) 3) 0)

theorem ent_sound {T : Tr} (hT : BlkOK K PartJ.N3.rho T) {u u' b a e : ℕ} (h : ent T u u' b a e = true) : ∀ a', a ≤ a' → a' < a + Nat.land e 2047 → Good u u' b a' := by
  intro a' h1 h2
  unfold ent at h
  cases c : Nat.beq (Nat.land (Nat.shiftRight e 11) 3) 0 with
  | true => rw [c] at h; exact ent0_sound hT h a' h1 h2
  | false =>
    rw [c] at h
    obtain ⟨l, h⟩ := and'_iff.1 h
    have l := Nat.eq_of_beq_eq_true l
    have : a' = a := by omega
    subst this
    cases d : Nat.beq (Nat.land (Nat.shiftRight e 11) 3) 1 with
    | true => rw [d] at h; exact ent1_sound h
    | false => rw [d] at h; exact ent2_sound hT h

/-- all squares of the row `b` from `a` to `1023` -/
noncomputable def rowK (T : Tr) (u u' b : ℕ) (l : List ℕ) : ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → Bool) (fun a => Nat.beq a 1024) (fun e _ ih a => and' (ent T u u' b a e) (ih (Nat.add a (Nat.land e 2047)))) l

theorem rowK_sound {T : Tr} (hT : BlkOK K PartJ.N3.rho T) {u u' b : ℕ} : ∀ (l : List ℕ) (a : ℕ), rowK T u u' b l a = true → ∀ a', a ≤ a' → a' < 1024 → Good u u' b a'
  | [], a, h, a', h1, h2 => by have : a = 1024 := Nat.eq_of_beq_eq_true h; omega
  | e :: l, a, h, a', h1, h2 => by
    obtain ⟨p, q⟩ := and'_iff.1 (show and' (ent T u u' b a e) (rowK T u u' b l (Nat.add a (Nat.land e 2047))) = true from h)
    rcases Nat.lt_or_ge a' (a + Nat.land e 2047) with c | c
    · exact ent_sound hT p a' h1 c
    · exact rowK_sound hT l _ q a' c h2
end SigmaFourteen.Rotlat
