import Solutions.Sigma15R.PpSd
/-! # Polynomial side: the three stages -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Pair.Pp
open Finset

/-! ### The arrays of the preparation -/
theorem flatMap_get {α β : Type} (f : α → List β) (c : ℕ) (hf : ∀ x, (f x).length = c) : ∀ (l : List α) (p m : ℕ) (hp : p < l.length), m < c → (l.flatMap f)[c * p + m]? = (f l[p])[m]?
  | [], _, _, hp, _ => absurd hp (by simp)
  | x :: l, 0, m, _, hm => by rw [List.flatMap_cons, List.getElem?_append_left (by rw [hf]; omega)]; simp
  | x :: l, p + 1, m, hp, hm => by
    have : c * (p + 1) + m = c * p + m + c := by ring
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, this]; omega), hf, this, Nat.add_sub_cancel, flatMap_get f c hf l p m (by simpa using hp) hm]; rfl

/-- the coefficient of the mode `m` -/
def gam (g : Gr) (m : ℕ) : ℂ := gm (zt g.a g.b) (g.c.getD m (0, 0)) m
def gl (g : Gr) : List (Int64 × Int64) := pad (rot (unit80 g.a g.b) (1208925819614629174706176, 0) g.c)

theorem ok_spec {g : Gr} (h : g.ok = true) : (g.a + g.b) % 2 = 0 ∧ g.a.natAbs ≤ 48 ∧ g.b.natAbs ≤ 83 ∧ g.c.length ≤ 61 ∧ ∀ t ∈ g.c, t.1.natAbs ≤ 1099511627776 ∧ t.2.natAbs ≤ 1099511627776 := by
  unfold Gr.ok at h; simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem gl_get {g : Gr} (h : g.ok = true) {m : ℕ} (hm : m < 61) : ∃ t, (gl g)[m]? = some t ∧ ‖ci t 32 - gam g m‖ ≤ 4 / 5 / 2 ^ 32 := by
  obtain ⟨-, -, -, h1, h2⟩ := ok_spec h
  unfold gl pad
  by_cases hi : m < g.c.length
  · refine ⟨_, by rw [List.getElem?_append_left (by rw [rot_length]; exact hi), List.getElem?_eq_getElem (by rw [rot_length]; exact hi)], ?_⟩
    have := rot_get (zt_norm g.a g.b) (unit80_near g.a g.b) g.c (1208925819614629174706176, 0) 0 (by omega) (by
      have e : zc (1208925819614629174706176, 0) 80 = 1 := by unfold zc; apply Complex.ext <;> norm_num
      rw [e]; simp) h2 m hi
    rw [zero_add] at this
    unfold gam; rw [List.getD_eq_getElem _ _ hi]; exact this
  · refine ⟨(0, 0), ?_, ?_⟩
    · rw [List.getElem?_append_right (by rw [rot_length]; omega), rot_length, List.getElem?_replicate, if_pos (by omega)]
    · unfold gam; rw [List.getD_eq_default _ _ (by omega)]
      have : ci (0, 0) 32 - gm (zt g.a g.b) (0, 0) m = 0 := by unfold ci gm; apply Complex.ext <;> simp
      rw [this, norm_zero]; positivity
theorem gl_len {g : Gr} : g.c.length ≤ 61 → (gl g).length = 61 := fun h => by
  unfold gl pad; rw [List.length_append, List.length_replicate, rot_length]; omega

/-- the sign -/
def sb (g : Gr) : ℤ := if g.a < 0 then -g.b else g.b
theorem flatMap_get' {L : List Gr} (hL : ∀ g ∈ L, g.ok = true) {p m : ℕ} (hp : p < L.length) (hm : m < 61) : (L.flatMap gl)[61 * p + m]? = (gl L[p])[m]? := by
  induction L generalizing p with
  | nil => simp at hp
  | cons x l ih =>
    have hx := gl_len (ok_spec (hL x List.mem_cons_self)).2.2.2.1
    cases p with
    | zero => rw [List.flatMap_cons, List.getElem?_append_left (by omega)]; simp
    | succ p =>
      have : 61 * (p + 1) + m = 61 * p + m + 61 := by ring
      rw [List.flatMap_cons, List.getElem?_append_right (by omega), hx, this, Nat.add_sub_cancel, ih (fun g h => hL g (List.mem_cons_of_mem _ h)) (by simpa using hp)]; rfl

theorem mkAG_get {L : List Gr} (hL : ∀ g ∈ L, g.ok = true) {p : ℕ} (hp : p < L.length) :
    (∀ m < 61, ‖cx 32 (mkAG L).gr (mkAG L).gi (61 * p + m) - gam L[p]! m‖ ≤ 4 / 5 / 2 ^ 32) ∧ (mkAG L).bi[p]! = (sb L[p]! + 83).toNat ∧ (mkAG L).fl[p]! = decide (L[p]!.a < 0) := by
  have e : L[p]! = L[p] := getElem!_pos L p hp
  rw [e]
  refine ⟨fun m hm => ?_, ?_, ?_⟩
  · obtain ⟨t, h1, h2⟩ := gl_get (hL _ (List.getElem_mem hp)) hm
    rw [← flatMap_get' hL hp hm] at h1
    have h1 : (L.flatMap fun g => pad (rot (unit80 g.a g.b) (1208925819614629174706176, 0) g.c))[61 * p + m]? = some t := h1
    have g1 : (mkAG L).gr[61 * p + m]! = t.1 := by unfold mkAG; dsimp only; rw [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map, h1]; rfl
    have g2 : (mkAG L).gi[61 * p + m]! = t.2 := by unfold mkAG; dsimp only; rw [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map, h1]; rfl
    unfold cx; rw [g1, g2]; exact h2
  · unfold mkAG; dsimp only; rw [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp]; rfl
  · unfold mkAG; dsimp only; rw [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp]; rfl

/-! ### Stage 1 -/
/-- conjugation if `a < 0` -/
def cj (g : Gr) (z : ℂ) : ℂ := if g.a < 0 then starRingEnd ℂ z else z
theorem cj_norm (g : Gr) (z : ℂ) : ‖cj g z‖ = ‖z‖ := by unfold cj; split_ifs <;> simp
theorem cj_sub (g : Gr) (z w : ℂ) : cj g z - cj g w = cj g (z - w) := by unfold cj; split_ifs <;> simp
/-- the sum over the modes -/
def Vg (hs J : ℕ) (g : Gr) (k : ℕ) : ℂ := ∑ m ∈ range 61, gam g m * tau (m / 2 ^ hs) (m * (Real.pi * J / 65536)) k
def Ag (g : Gr) : ℝ := ∑ m ∈ range 61, ‖gam g m‖
theorem Ag_nn (g : Gr) : 0 ≤ Ag g := sum_nonneg fun _ _ => norm_nonneg _
def tk (k : ℕ) : ℝ := (47 / 100) ^ k / k.factorial
def tj (k : ℕ) : ℝ := (13 / 25) ^ k / k.factorial
def ti (k : ℕ) : ℝ := (3 / 5) ^ k / k.factorial
/-- the error of a table -/
def ep : ℝ := 4 / 5 / 2 ^ 26
theorem ep_nn : 0 ≤ ep := by unfold ep; positivity
theorem tau_le {θ Θ φ : ℝ} (h : |θ| ≤ Θ) (k : ℕ) : ‖tau θ φ k‖ ≤ Θ ^ k / k.factorial := by
  rw [tau_norm]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h k) (by positivity)
theorem near_le {z w : ℂ} {e t : ℝ} (h : ‖z - w‖ ≤ e) (h' : ‖w‖ ≤ t) : ‖z‖ ≤ t + e := by
  have := norm_add_le (z - w) w; rw [sub_add_cancel] at this; linarith

theorem Vg_le {hs J : ℕ} (h : 7 ≤ hs) (g : Gr) (k : ℕ) : ‖Vg hs J g k‖ ≤ Ag g * tk k := by
  unfold Vg Ag; rw [sum_mul]
  refine norm_sum_le_of_le _ fun m hm => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (tau_le (by rw [abs_of_nonneg (by positivity)]; exact m_hs h (by have := mem_range.1 hm; omega)) k) (norm_nonneg _)

def E1 (g : Gr) (k : ℕ) : ℝ := (tk k + ep) * (61 * (4 / 5 / 2 ^ 32)) + ep * Ag g + 3 / 4 / 2 ^ 30

/-- what `slice` computes for one `|a|` -/
theorem v_near {L : List Gr} (hL : ∀ g ∈ L, g.ok = true) {hs J : ℕ} (h7 : 7 ≤ hs) (h12 : hs ≤ 12) (hlim : ∀ p < L.length, lim (mkAG L).gr (mkAG L).gi (61 * p) 61 = true)
    {re im : Array Int64} (hre : re = Array.ofFn (n := 8 * L.length) fun t => rs 28 (dot2 (mkAG L).gr (mkAG L).gi (tab3 hs J 0 false) (tab3 hs J 3 true) (61 * (t.1 % L.length)) (61 * (t.1 / L.length)) 61 0))
    (him : im = Array.ofFn (n := 8 * L.length) fun t => let x := rs 28 (dot2 (mkAG L).gr (mkAG L).gi (tab3 hs J 3 false) (tab3 hs J 0 false) (61 * (t.1 % L.length)) (61 * (t.1 / L.length)) 61 0); if (mkAG L).fl[t.1 % L.length]! then 0 - x else x)
    {k p : ℕ} (hk : k < 8) (hp : p < L.length) : ‖cx 30 re im (k * L.length + p) - cj L[p]! (Vg hs J L[p]! k)‖ ≤ E1 L[p]! k := by
  obtain ⟨g1, -, g3⟩ := mkAG_get hL hp
  set g := L[p]!
  have tb := fun m (hm : m < 61) => tab3_ok (J := J) h7 h12 hk hm
  have hidx : k * L.length + p < 8 * L.length := by nlinarith
  have m1 : (k * L.length + p) % L.length = p := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hp
  have d1 : (k * L.length + p) / L.length = k := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp, add_zero]
  obtain ⟨s1, s2⟩ := stage (A := (mkAG L).gr) (B := (mkAG L).gi) (C := tab3 hs J 0 false) (D := tab3 hs J 3 false) (N := tab3 hs J 3 true) (oa := 61 * p) (oc := 61 * k) (n := 61) (sv := 32) (s := 28) (so := 30) (by norm_num) (by norm_num) (by norm_num) (hlim p hp)
    (fun m hm => (tb m hm).c) (fun m hm => (tb m hm).s) (fun m hm => (tb m hm).n)
  set x := rs 28 (dot2 (mkAG L).gr (mkAG L).gi (tab3 hs J 0 false) (tab3 hs J 3 true) (61 * p) (61 * k) 61 0)
  set y := rs 28 (dot2 (mkAG L).gr (mkAG L).gi (tab3 hs J 3 false) (tab3 hs J 0 false) (61 * p) (61 * k) 61 0)
  set Z : ℂ := ⟨(x.toInt : ℝ) / 2 ^ 30, (y.toInt : ℝ) / 2 ^ 30⟩ with hZ
  have a1 : ‖Z - ∑ i ∈ range 61, cx 32 (mkAG L).gr (mkAG L).gi (61 * p + i) * cx 26 (tab3 hs J 0 false) (tab3 hs J 3 false) (61 * k + i)‖ ≤ 3 / 4 / 2 ^ 30 := (nrm s1 s2).trans (by norm_num)
  have tl : ∀ m : ℕ, m < 61 → ‖tau (m / 2 ^ hs) (m * (Real.pi * J / 65536)) k‖ ≤ tk k := fun m hm => tau_le (by rw [abs_of_nonneg (by positivity)]; exact m_hs h7 (by omega)) k
  have a2 := sum_est (n := 61) (V := gam g) (T := fun m => tau (m / 2 ^ hs) (m * (Real.pi * J / 65536)) k) (V' := fun i => cx 32 (mkAG L).gr (mkAG L).gi (61 * p + i)) (T' := fun i => cx 26 (tab3 hs J 0 false) (tab3 hs J 3 false) (61 * k + i))
    (e := fun _ => 4 / 5 / 2 ^ 32) (v := fun m => ‖gam g m‖) (q := tk k + ep) (ε := ep) g1 (fun m hm => near_le (tb m hm).e (tl m hm)) (fun m _ => le_rfl) (fun m hm => (tb m hm).e)
  have Q : ‖Z - Vg hs J g k‖ ≤ E1 g k := by
    have := (norm_add_le _ _).trans (add_le_add a1 a2); rw [sub_add_sub_cancel] at this
    refine this.trans (le_of_eq ?_); unfold E1 Ag; rw [sum_const, card_range]; simp only [nsmul_eq_mul]; push_cast; ring
  have r1 : re[k * L.length + p]! = x := by rw [hre, getElem!_pos _ _ (by simpa using hidx), Array.getElem_ofFn]; dsimp only; rw [m1, d1]
  have r2 : im[k * L.length + p]! = if g.a < 0 then 0 - y else y := by
    rw [him, getElem!_pos _ _ (by simpa using hidx), Array.getElem_ofFn]; dsimp only; rw [m1, d1, g3]; simp only [decide_eq_true_eq]; rfl
  have fin : cx 30 re im (k * L.length + p) = cj g Z := by
    unfold cx cj; rw [r1, r2, hZ]
    split_ifs with h
    · have yb : (0 - y).toInt = -y.toInt := by
        rw [Int64.toInt_sub]; have e : (0 : Int64).toInt = 0 := rfl
        have M : |y.toInt| < 2 ^ 62 := by
          have hb : |∑ i ∈ range 61, ((mkAG L).gr[61 * p + i]!.toInt * (tab3 hs J 3 false)[61 * k + i]!.toInt + (mkAG L).gi[61 * p + i]!.toInt * (tab3 hs J 0 false)[61 * k + i]!.toInt)| ≤ 137438949376 * 67108865 :=
            dot_bound (hlim p hp) (fun m hm => (tb m hm).s) (fun m hm => (tb m hm).c)
          have ey : y = rs 28 (Int64.ofInt (∑ i ∈ range 61, ((mkAG L).gr[61 * p + i]!.toInt * (tab3 hs J 3 false)[61 * k + i]!.toInt + (mkAG L).gi[61 * p + i]!.toInt * (tab3 hs J 0 false)[61 * k + i]!.toInt))) := by
            show rs 28 _ = _; rw [show (0 : Int64) = Int64.ofInt 0 from rfl, dot2_eq, zero_add]
          have r := rs_near (s := 28) (by norm_num) (by norm_num) hb
          rw [← ey] at r
          generalize (∑ i ∈ range 61, ((mkAG L).gr[61 * p + i]!.toInt * (tab3 hs J 3 false)[61 * k + i]!.toInt + (mkAG L).gi[61 * p + i]!.toInt * (tab3 hs J 0 false)[61 * k + i]!.toInt)) = S at hb r
          have hb : |(S : ℝ)| ≤ 137438949376 * 67108865 := by exact_mod_cast hb
          have hb := abs_le.1 hb; have r := abs_le.1 r
          have : |(y.toInt : ℝ)| < 2 ^ 62 := by rw [abs_lt]; constructor <;> norm_num at r ⊢ <;> linarith [r.1, r.2, hb.1, hb.2]
          exact_mod_cast this
        rw [abs_lt] at M; norm_num at M
        rw [e]; exact (Int.bmod_eq_of_le (by omega) (by omega)).trans (by ring)
      rw [yb]; apply Complex.ext
      · simp
      · simp; ring
    · rfl
  rw [fin, cj_sub, cj_norm]; exact Q
end SigmaFifteen.FarR.Pair.Pp
