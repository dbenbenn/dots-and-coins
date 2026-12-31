import Solutions.Sigma15.NumSpec2
import Solutions.Sigma15.NumGood2
import Solutions.Sigma15.NumPair1
import Solutions.Sigma15.NumDer
/-!
# The integer checker: mixtures, differences, stored strings
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

/-- the strings `t` as functions, for lanes that are at most `W` times those of one region -/
structure WS (F : Fmt) (W : ℕ) (t : S4) (a : ℝ → ℤ → ℝ) (x0 x1 d r : ℤ → ℕ) : Prop where
  m0 : Pk F t.m0 x0 (W * F.T)
  m1 : Pk F t.m1 x1 (W * F.T)
  dl : Pk F t.dl d (W * 2 ^ 48)
  rs : Pk F t.rs r (W * 2 ^ 48)
  dec : ∀ p ∈ Set.Icc (0 : ℝ) 1, Dec F.n (a p) (fun i => (1 - p) * ((x0 i : ℝ) / F.T) + p * ((x1 i : ℝ) / F.T)) (fun i => (d i : ℝ) / F.T) (fun i => (r i : ℝ) / F.T)

theorem S4.Spec.ws {F : Fmt} (hF : F.OK) {s : S4} {a : ℝ → ℤ → ℝ} (h : s.Spec F a) : ∃ x0 x1 d r, WS F 1 s a x0 x1 d r := by
  obtain ⟨x0, h0⟩ := h.m0.pk hF
  obtain ⟨x1, h1⟩ := h.m1.pk hF
  obtain ⟨d, hd⟩ := h.dl.pk hF
  obtain ⟨r, hr⟩ := h.rs.pk hF
  have hT : F.T < 2 ^ 127 := hF.T_le.trans_lt (by norm_num)
  refine ⟨x0, x1, d, r, by simpa using h0, by simpa using h1, by simpa using hd, by simpa using hr, fun p hp => ?_⟩
  have := h.dec p hp
  simpa only [h0.lan hF hT, h1.lan hF hT, funext fun i => hd.lan hF (by norm_num) i, funext fun i => hr.lan hF (by norm_num) i] using this

/-- from functions to the specification -/
theorem WS.spec {F : Fmt} (hF : F.OK) {W : ℕ} (hW : W ≤ 2 ^ 17) {s : S4} {a : ℝ → ℤ → ℝ} {x0 x1 d r : ℤ → ℕ} (h : WS F W s a x0 x1 d r)
    (l0 : ∀ i, x0 i ≤ F.T) (l1 : ∀ i, x1 i ≤ F.T) (h4 : s4OK F s = true) : s.Spec F a := by
  have hT := hF.T_le
  have k1 : W * F.T < 2 ^ 127 := (Nat.mul_le_mul hW hT).trans_lt (by norm_num)
  have k2 : W * 2 ^ 48 < 2 ^ 100 := (Nat.mul_le_mul hW le_rfl).trans_lt (by norm_num)
  simp only [s4OK, Bool.and_eq_true] at h4
  have hd := h.dl.eq
  have hr := h.rs.eq
  refine ⟨h.m0.bd l0, h.m1.bd l1, ⟨_, hd, lane_le hF (fun i _ => (h.dl.le i).trans_lt k2) (by rw [← hd]; exact h4.1)⟩,
    ⟨_, hr, lane_le hF (fun i _ => (h.rs.le i).trans_lt k2) (by rw [← hr]; exact h4.2)⟩, fun p hp => ?_⟩
  have := h.dec p hp
  simpa only [h.m0.lan hF k1, h.m1.lan hF k1, funext fun i => h.dl.lan hF (k2.trans (by norm_num)) i, funext fun i => h.rs.lan hF (k2.trans (by norm_num)) i] using this

theorem ws_zero (F : Fmt) : WS F 0 S4.zero (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) fun _ => 0 := by
  have z : Pk F 0 (fun _ => 0) 0 := ⟨by simp [val], fun _ => rfl, fun _ => le_rfl⟩
  refine ⟨by simpa [S4.zero] using z, by simpa [S4.zero] using z, by simpa [S4.zero] using z, by simpa [S4.zero] using z, fun p _ => ⟨fun _ => 0, fun _ => 0, fun _ => rfl, fun i => ?_⟩⟩
  simp

theorem WS.addw {F : Fmt} (hF : F.OK) {W : ℕ} {s t : S4} {a b : ℝ → ℤ → ℝ} {x0 x1 d r y0 y1 d' r' : ℤ → ℕ} (h : WS F 1 s a x0 x1 d r) (h' : WS F W t b y0 y1 d' r') (w : ℕ) :
    WS F (W + w) (S4.addw w s t) (fun p i => b p i + w * a p i) (fun i => y0 i + w * x0 i) (fun i => y1 i + w * x1 i) (fun i => d' i + w * d i) (fun i => r' i + w * r i) := by
  have hT : (0 : ℝ) < F.T := by exact_mod_cast hF.T_pos
  have c : ∀ M, W * M + w * (1 * M) = (W + w) * M := fun M => by ring
  refine ⟨c F.T ▸ h'.m0.add (h.m0.smul w), c F.T ▸ h'.m1.add (h.m1.smul w), c (2 ^ 48) ▸ h'.dl.add (h.dl.smul w), c (2 ^ 48) ▸ h'.rs.add (h.rs.smul w), fun p hp => ?_⟩
  obtain ⟨E, ρ, pE, e⟩ := h.dec p hp
  obtain ⟨E', ρ', pE', e'⟩ := h'.dec p hp
  refine ⟨fun i => E' i + w * E i, fun i => ρ' i + w * ρ i, fun i => by simp only [pE, pE'], fun i => ?_⟩
  obtain ⟨a1, a2, a3⟩ := e i
  obtain ⟨b1, b2, b3⟩ := e' i
  have hw : (0 : ℝ) ≤ w := by positivity
  refine ⟨by dsimp only at a1 b1 ⊢; rw [a1, b1]; push_cast; ring, ?_, ?_⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hw]; push_cast
    have := mul_le_mul_of_nonneg_left a2 hw
    rw [add_div, mul_div_assoc]; linarith
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hw]; push_cast
    have := mul_le_mul_of_nonneg_left a3 hw
    rw [add_div, mul_div_assoc]; linarith

theorem ws_sum {F : Fmt} (hF : F.OK) (L : List (ℕ × S4)) (d : ℕ → ℝ → ℤ → ℝ) (hL : ∀ j (hj : j < L.length), (L[j]).2.Spec F (d j)) :
    ∃ x0 x1 e r, WS F (L.map Prod.fst).sum (L.foldr (fun x t => S4.addw x.1 x.2 t) S4.zero) (fun p i => ∑ j : Fin L.length, ((L[j]).1 : ℝ) * d j p i) x0 x1 e r := by
  induction L generalizing d with
  | nil => exact ⟨_, _, _, _, by simpa using ws_zero F⟩
  | cons y L ih =>
    obtain ⟨x0, x1, e, r, h⟩ := ih (fun j => d (j + 1)) fun j hj => hL (j + 1) (by simpa using hj)
    obtain ⟨y0, y1, e', r', h'⟩ := (hL 0 (by simp)).ws hF
    have := h'.addw hF h y.1
    refine ⟨fun i => x0 i + y.1 * y0 i, fun i => x1 i + y.1 * y1 i, fun i => e i + y.1 * e' i, fun i => r i + y.1 * r' i, ?_⟩
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [add_comm y.1]
    refine ⟨this.m0, this.m1, this.dl, this.rs, fun p hp => ?_⟩
    have e2 : ∀ i, (∑ j : Fin (y :: L).length, (((y :: L)[j]).1 : ℝ) * d j p i) = ∑ j : Fin L.length, ((L[j]).1 : ℝ) * d (j + 1) p i + y.1 * d 0 p i := fun i => by
      rw [show (∑ j : Fin (y :: L).length, (((y :: L)[j]).1 : ℝ) * d j p i) = ∑ j : Fin (L.length + 1), (((y :: L)[j]).1 : ℝ) * d j p i from rfl, Fin.sum_univ_succ, add_comm]
      rfl
    simp only [e2]
    exact this.dec p hp

/-- the lanes of a number -/
theorem val_lanes (w n a : ℕ) (h : a < 2 ^ (w * n)) : a = val w n fun i => a / 2 ^ (w * i) % 2 ^ w := by
  induction n generalizing a with
  | zero => simp at h; simp [val, h]
  | succ n ih =>
    rw [val_succ]
    have h1 : a / 2 ^ w < 2 ^ (w * n) := by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact h
    have h2 := ih _ h1
    rw [val_congr (g := fun i => a / 2 ^ w / 2 ^ (w * i) % 2 ^ w) fun i _ => by rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ, add_comm w], ← h2]
    simp only [mul_zero, pow_zero, Nat.div_one]
    exact (Nat.mod_add_div a _).symm

/-- fields of `k` bits at the bit `o` of every lane -/
theorem val_fld {w n o k : ℕ} (hk : o + k ≤ w) {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ w) :
    val w n f / 2 ^ o &&& val w n (fun _ => 2 ^ k - 1) = val w n fun i => f i / 2 ^ o % 2 ^ k := by
  have hl : val w n f / 2 ^ o < 2 ^ (w * n) := (Nat.div_le_self _ _).trans_lt (val_lt hf)
  have p2 : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p3 := Nat.two_pow_pos k
  rw [val_lanes w n _ hl, val_and (fun i _ => Nat.mod_lt _ (by positivity)) fun i _ => by omega]
  refine val_congr fun i hi => ?_
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
  conv_rhs => rw [← val_lane hf hi]
  rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  generalize val w n f / 2 ^ (w * i) = z
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hk
  have : z % 2 ^ w / 2 ^ o = z / 2 ^ o % 2 ^ (k + c) := by rw [hc, add_assoc, pow_add 2 o, Nat.mod_mul_right_div_self]
  rw [this, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]

theorem Pk.shr16 {F : Fmt} (hF : F.OK) {a M : ℕ} {x : ℤ → ℕ} (h : Pk F a x M) (hM : M < 2 ^ 127) : Pk F (Num.shr16 F a) (fun i => x i / 2 ^ 16) (M / 2 ^ 16) := by
  refine ⟨?_, fun i => by rw [h.per], fun i => Nat.div_le_div_right (h.le i)⟩
  have hb : ∀ i < F.n, x i < 2 ^ F.w := fun i _ => (h.le i).trans_lt (by have := hF.big' hM; omega)
  have hw := hF.w
  simp only [Num.shr16, mul', shl', sub', shr', land', one_mul]
  rw [hF.J, mul_comm (val _ _ _), val_mul]
  simp only [mul_one]
  conv_lhs => rw [h.eq]
  rw [val_fld (by omega) hb]
  refine val_congr fun i hi => Nat.mod_eq_of_lt ?_
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
  exact hb i hi

/-- **A mixture** of digits `d x` with weights `w / 2 ^ 16`, up to `e` units. -/
theorem mix_spec {F : Fmt} (hF : F.OK) (L : List (ℕ × S4)) (d : ℕ → ℝ → ℤ → ℝ) (hL : ∀ j (hj : j < L.length), (L[j]).2.Spec F (d j)) (hw : (L.map Prod.fst).sum ≤ 2 ^ 16)
    {e : ℕ} (he : e ≤ 2 ^ 47) {a : ℝ → ℤ → ℝ} (ha : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i, |a p i - ∑ j : Fin L.length, ((L[j]).1 : ℝ) / 2 ^ 16 * d j p i| ≤ e / F.T)
    (h4 : s4OK F (S4.mix F e (L.foldr (fun x t => S4.addw x.1 x.2 t) S4.zero)) = true) : (S4.mix F e (L.foldr (fun x t => S4.addw x.1 x.2 t) S4.zero)).Spec F a := by
  obtain ⟨x0, x1, dl, r, h⟩ := ws_sum hF L d hL
  set t := L.foldr (fun x t => S4.addw x.1 x.2 t) S4.zero
  set W := (L.map Prod.fst).sum
  have hT := hF.T_le
  have hTp := hF.T_pos
  have hTr : (0 : ℝ) < F.T := by exact_mod_cast hTp
  have k1 : W * F.T ≤ 2 ^ 16 * F.T := Nat.mul_le_mul hw le_rfl
  have k1' : W * F.T < 2 ^ 127 := (Nat.mul_le_mul hw hT).trans_lt (by norm_num)
  have k2 : W * 2 ^ 48 ≤ 2 ^ 16 * 2 ^ 48 := Nat.mul_le_mul hw le_rfl
  have p0 := h.m0.shr16 hF k1'
  have p1 := h.m1.shr16 hF k1'
  have pd := (h.dl.shr16 hF (k2.trans_lt (by norm_num))).add (Pk.const hF 1)
  have pr := (h.rs.shr16 hF (k2.trans_lt (by norm_num))).add (Pk.const hF (e + 2))
  have q0 : ∀ i, x0 i / 2 ^ 16 ≤ F.T := fun i => Nat.div_le_of_le_mul ((h.m0.le i).trans k1)
  have q1 : ∀ i, x1 i / 2 ^ 16 ≤ F.T := fun i => Nat.div_le_of_le_mul ((h.m1.le i).trans k1)
  have key : WS F 4 (S4.mix F e t) a (fun i => x0 i / 2 ^ 16) (fun i => x1 i / 2 ^ 16) (fun i => dl i / 2 ^ 16 + 1) (fun i => r i / 2 ^ 16 + (e + 2)) := by
    refine ⟨p0.imp fun i => (q0 i).trans (by omega), p1.imp fun i => (q1 i).trans (by omega), ?_, ?_, fun p hp => ?_⟩
    · rw [show (S4.mix F e t).dl = Num.shr16 F t.dl + 1 * F.J by simp only [S4.mix, add', one_mul]]
      exact pd.imp fun i => (pd.le i).trans (by omega)
    · exact pr.imp fun i => (pr.le i).trans (by omega)
    obtain ⟨E, ρ, pE, hE⟩ := h.dec p hp
    have fl : ∀ m : ℕ, ((m / 2 ^ 16 : ℕ) : ℝ) ≤ (m : ℝ) / 2 ^ 16 ∧ (m : ℝ) / 2 ^ 16 ≤ ((m / 2 ^ 16 : ℕ) : ℝ) + 1 := fun m => by
      have p16 : ((2 ^ 16 : ℕ) : ℝ) = 2 ^ 16 := by norm_num
      constructor
      · rw [le_div_iff₀ (by positivity)]; rw [← p16, ← Nat.cast_mul, Nat.cast_le]; exact Nat.div_mul_le_self _ _
      · rw [div_le_iff₀ (by positivity)]; rw [← p16, ← Nat.cast_add_one, ← Nat.cast_mul, Nat.cast_le]; rw [Nat.add_mul, one_mul]; exact (Nat.lt_div_mul_add (by norm_num)).le
    have es : ∀ i, ∑ j : Fin L.length, ((L[j]).1 : ℝ) / 2 ^ 16 * d j p i = (∑ j : Fin L.length, ((L[j]).1 : ℝ) * d j p i) / 2 ^ 16 := fun i => by
      rw [sum_div]; exact sum_congr rfl fun j _ => by ring
    refine ⟨fun i => E i / 2 ^ 16, fun i => a p i - ((1 - p) * (((x0 i / 2 ^ 16 : ℕ) : ℝ) / F.T) + p * (((x1 i / 2 ^ 16 : ℕ) : ℝ) / F.T)) - (E i / 2 ^ 16 - E (i - 1) / 2 ^ 16),
      fun i => by simp only [pE], fun i => ⟨by ring, ?_, ?_⟩⟩
    · rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 16 by norm_num)]
      refine (div_le_div_of_nonneg_right (hE i).2.1 (by norm_num)).trans ?_
      rw [div_right_comm]; push_cast; exact div_le_div_of_nonneg_right (fl _).2 hTr.le
    · have a1 := ha p hp i
      have a0 := (hE i).1
      dsimp only at a0
      rw [es, a0] at a1
      have a3 := (hE i).2.2
      dsimp only at a3
      have u0 := div_le_div_of_nonneg_right (fl (x0 i)).1 hTr.le
      have u0' := div_le_div_of_nonneg_right (fl (x0 i)).2 hTr.le
      have u1 := div_le_div_of_nonneg_right (fl (x1 i)).1 hTr.le
      have u1' := div_le_div_of_nonneg_right (fl (x1 i)).2 hTr.le
      have ur := div_le_div_of_nonneg_right (fl (r i)).2 hTr.le
      rw [add_div] at u0' u1' ur
      rw [div_right_comm] at u0 u0' u1 u1' ur
      push_cast
      rw [add_div, add_div]
      generalize ((x0 i / 2 ^ 16 : ℕ) : ℝ) / F.T = y0 at *
      generalize ((x1 i / 2 ^ 16 : ℕ) : ℝ) / F.T = y1 at *
      generalize ((r i / 2 ^ 16 : ℕ) : ℝ) / F.T = yr at *
      generalize (x0 i : ℝ) / F.T = X0 at *
      generalize (x1 i : ℝ) / F.T = X1 at *
      generalize (r i : ℝ) / F.T = Xr at *
      have hp0 := hp.1
      have hp1 := sub_nonneg.2 hp.2
      have m0 := mul_nonneg hp1 (sub_nonneg.2 u0)
      have m1 := mul_nonneg hp0 (sub_nonneg.2 u1)
      have m0' := mul_nonneg hp1 (sub_nonneg.2 u0')
      have m1' := mul_nonneg hp0 (sub_nonneg.2 u1')
      have g : (0 : ℝ) < 1 / F.T := by positivity
      have e2 : (2 : ℝ) / F.T = 2 * (1 / F.T) := by ring
      rw [e2]
      rw [abs_le] at *
      constructor <;> nlinarith
  exact key.spec hF (by norm_num) q0 q1 h4

theorem triv_spec {F : Fmt} (hF : F.OK) {a : ℝ → ℤ → ℝ} (ha : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i, a p i ∈ Set.Icc (0 : ℝ) 1) : (S4.triv F).Spec F a := by
  have hT := hF.T_le
  have hTr : (0 : ℝ) < F.T := by exact_mod_cast hF.T_pos
  have c1 := Pk.const hF (F.T / 2)
  have c2 := Pk.const hF (F.T / 2 + 1)
  have c0 : Pk F 0 (fun _ => 0) 0 := by simpa using Pk.const hF 0
  refine ⟨c1.bd fun _ => by omega, c1.bd fun _ => by omega, c0.bd fun _ => by omega, c2.bd fun _ => by omega, fun p hp => ⟨fun _ => 0, fun i => a p i - ((F.T / 2 : ℕ) : ℝ) / F.T, fun _ => rfl, fun i => ?_⟩⟩
  have e0 : lan F (S4.triv F).m0 i = ((F.T / 2 : ℕ) : ℝ) / F.T := c1.lan hF (by omega) i
  have e1 : lan F (S4.triv F).m1 i = ((F.T / 2 : ℕ) : ℝ) / F.T := c1.lan hF (by omega) i
  have e2 : lan F (S4.triv F).rs i = ((F.T / 2 + 1 : ℕ) : ℝ) / F.T := c2.lan hF (by omega) i
  have e3 : lan F (S4.triv F).dl i = ((0 : ℕ) : ℝ) / F.T := c0.lan hF (by omega) i
  simp only [e0, e1, e2, e3]
  refine ⟨by ring, by simp, ?_⟩
  obtain ⟨h0, h1⟩ := ha p hp i
  have b1 : ((F.T / 2 : ℕ) : ℝ) / F.T ≤ ((F.T / 2 + 1 : ℕ) : ℝ) / F.T := div_le_div_of_nonneg_right (by push_cast; linarith) hTr.le
  have b2 : 1 ≤ ((F.T / 2 : ℕ) : ℝ) / F.T + ((F.T / 2 + 1 : ℕ) : ℝ) / F.T := by
    rw [← add_div, le_div_iff₀ hTr]; exact_mod_cast (show 1 * F.T ≤ F.T / 2 + (F.T / 2 + 1) by omega)
  rw [abs_le]; constructor <;> linarith

/-- **A difference** of digits that is itself a string of digits. -/
theorem diff_spec {F : Fmt} (hF : F.OK) {s t : S4} {a a' : ℝ → ℤ → ℝ} (hs : s.Spec F a) (ht : t.Spec F a')
    (h4 : s4OK F (S4.diff F s t) = true) : (S4.diff F s t).Spec F fun p i => a p i - a' p i := by
  obtain ⟨x0, x1, d, r, h⟩ := hs.ws hF
  obtain ⟨y0, y1, d', r', h'⟩ := ht.ws hF
  have hT := hF.T_le
  have hTr : (0 : ℝ) < F.T := by exact_mod_cast hF.T_pos
  have k1 : 1 * F.T < 2 ^ 127 := by omega
  have m0 := h.m0.monus hF h'.m0 k1 k1
  have m1 := h.m1.monus hF h'.m1 k1 k1
  have m0' := h'.m0.monus hF h.m0 k1 k1
  have m1' := h'.m1.monus hF h.m1 k1 k1
  have pr := ((h.rs.add h'.rs).add m0').add m1'
  have l0 : ∀ i, x0 i - y0 i ≤ F.T := fun i => (m0.le i).trans (by omega)
  have l1 : ∀ i, x1 i - y1 i ≤ F.T := fun i => (m1.le i).trans (by omega)
  have key : WS F 4 (S4.diff F s t) (fun p i => a p i - a' p i) (fun i => x0 i - y0 i) (fun i => x1 i - y1 i) (fun i => d i + d' i) (fun i => r i + r' i + (y0 i - x0 i) + (y1 i - x1 i)) := by
    refine ⟨m0.imp fun i => (l0 i).trans (by omega), m1.imp fun i => (l1 i).trans (by omega), (h.dl.add h'.dl).imp fun i => ((h.dl.add h'.dl).le i).trans (by omega),
      pr.imp fun i => (pr.le i).trans (by omega), fun p hp => ?_⟩
    obtain ⟨E, ρ, pE, e⟩ := h.dec p hp
    obtain ⟨E', ρ', pE', e'⟩ := h'.dec p hp
    refine ⟨fun i => E i - E' i, fun i => ρ i - ρ' i - ((1 - p) * (((y0 i - x0 i : ℕ) : ℝ) / F.T) + p * (((y1 i - x1 i : ℕ) : ℝ) / F.T)), fun i => by simp only [pE, pE'], fun i => ?_⟩
    obtain ⟨a1, a2, a3⟩ := e i
    obtain ⟨b1, b2, b3⟩ := e' i
    have c : ∀ m n : ℕ, (m : ℝ) / F.T - (n : ℝ) / F.T = ((m - n : ℕ) : ℝ) / F.T - ((n - m : ℕ) : ℝ) / F.T := fun m n => by
      rw [← sub_div, ← sub_div]; congr 1
      rcases le_total m n with q | q
      · rw [Nat.sub_eq_zero_of_le q, Nat.cast_sub q]; push_cast; ring
      · rw [Nat.sub_eq_zero_of_le q, Nat.cast_sub q]; push_cast; ring
    have c0 := c (x0 i) (y0 i)
    have c1 := c (x1 i) (y1 i)
    have n0 : (0 : ℝ) ≤ ((y0 i - x0 i : ℕ) : ℝ) / F.T := by positivity
    have n1 : (0 : ℝ) ≤ ((y1 i - x1 i : ℕ) : ℝ) / F.T := by positivity
    refine ⟨?_, ?_, ?_⟩
    · dsimp only; rw [a1, b1]; linear_combination (1 - p) * c0 + p * c1
    · refine (abs_sub _ _).trans ?_
      push_cast; rw [add_div]; linarith
    · push_cast [-Nat.cast_sub]; simp only [add_div]
      have hp0 := hp.1
      have hp1 := sub_nonneg.2 hp.2
      have u0 := mul_nonneg hp0 n0; have u1 := mul_nonneg hp1 n1
      have v0 := mul_nonneg hp1 n0; have v1 := mul_nonneg hp0 n1
      rw [abs_le] at *
      constructor <;> nlinarith
  exact key.spec hF (by norm_num) l0 l1 h4

theorem mkFmtS_ok {n : ℕ} (h : 64 ≤ n) (h' : n ≤ 1536) : (mkFmtS n 64).OKs := ⟨h, h', rfl⟩

theorem stOK_iff {F : Fmt} {s : S4} {L : ℕ} : ∀ {k i : ℕ}, stOK F s L k i = true → ∀ j, i ≤ j → j < i + k → stOK F s L 1 j = true
  | 0, i, _, j, h1, h2 => by omega
  | k + 1, i, h, j, h1, h2 => by
    rw [stOK, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge i j with hj | hj
    · exact stOK_iff h.2 j hj (by simp only [add']; omega)
    · obtain rfl : i = j := by omega
      rw [stOK, Bool.and_eq_true]; exact ⟨h.1, by rw [stOK]⟩

theorem adist_cast' (a b : ℕ) : ((adist a b : ℕ) : ℝ) = |(a : ℝ) - b| := by
  simp only [adist, add', sub']
  rcases le_total a b with q | q
  · rw [Nat.sub_eq_zero_of_le q, abs_of_nonpos (by have : (a : ℝ) ≤ b := by exact_mod_cast q
                                                   linarith)]; push_cast [Nat.cast_sub q]; ring
  · rw [Nat.sub_eq_zero_of_le q, abs_of_nonneg (by have : (b : ℝ) ≤ a := by exact_mod_cast q
                                                   linarith)]; push_cast [Nat.cast_sub q]; ring

/-- fields of the lanes of a stored number -/
theorem fld_pk {n L o k : ℕ} (hn : 0 < n) (hk : o + k ≤ 64) (hL : L < 2 ^ (64 * n)) :
    fldL (mkFmtS n 64) L o k = val 64 n fun i => L / 2 ^ (64 * i) % 2 ^ 64 / 2 ^ o % 2 ^ k := by
  have hJ : (mkFmtS n 64).J = val 64 n fun _ => 1 := by
    simp only [mkFmtS, sub', div', shl', one_mul, mul']
    have := val_one_mul 64 n
    exact Nat.div_eq_of_eq_mul_left (by norm_num) (by omega)
  simp only [fldL, mul', shl', sub', shr', land', one_mul]
  rw [hJ, mul_comm (val _ _ _), val_mul]
  simp only [mul_one]
  conv_lhs => rw [val_lanes 64 n L hL]
  exact val_fld hk fun i _ => Nat.mod_lt _ (by norm_num)
theorem fld_lan {n L o k : ℕ} (hn : 0 < n) (hk : o + k ≤ 64) (hL : L < 2 ^ (64 * n)) (i : ℤ) :
    lan (mkFmtS n 64) (fldL (mkFmtS n 64) L o k) i = ((L / 2 ^ (64 * (i % n).toNat) % 2 ^ 64 / 2 ^ o % 2 ^ k : ℕ) : ℝ) / 4096 := by
  have h1 := Int.emod_lt_of_pos i (show (0 : ℤ) < n by omega); have h2 := Int.emod_nonneg i (show (n : ℤ) ≠ 0 by omega)
  have p : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [fld_pk hn hk hL]
  unfold lan
  rw [show (mkFmtS n 64).w = 64 from rfl, show (mkFmtS n 64).n = n from rfl, show (mkFmtS n 64).T = 4096 from rfl,
    val_lane (fun j _ => (Nat.mod_lt _ (by positivity)).trans_le p) (by omega)]
  norm_num

/-- **Stored strings** -/
theorem stored_spec {F : Fmt} (hF : F.OK) {s : S4} {L : ℕ} {a : ℝ → ℤ → ℝ} (hs : s.Spec F a) (hL : L < 2 ^ (64 * F.n)) (h : stOK F s L F.n 0 = true) :
    (S4.load (mkFmtS F.n 64) L).Spec (mkFmtS F.n 64) a := by
  have hn : 0 < F.n := by have := hF.n64; omega
  have hTr : (0 : ℝ) < F.T := by exact_mod_cast hF.T_pos
  let l : ℕ → ℕ := fun i => L / 2 ^ (64 * i) % 2 ^ 64
  have hl : ∀ i, l i < 2 ^ 64 := fun i => Nat.mod_lt _ (by norm_num)
  have ck : ∀ j < F.n, l j % 8192 ≤ 4096 ∧ l j / 2 ^ 13 % 8192 ≤ 4096 ∧ 4096 * lnS F s.dl j ≤ F.T * (l j / 2 ^ 26 % 524288) ∧
      4096 * lnS F s.rs j + nmax (adist (4096 * lnS F s.m0 j) (F.T * (l j % 8192))) (adist (4096 * lnS F s.m1 j) (F.T * (l j / 2 ^ 13 % 8192))) ≤ F.T * (l j / 2 ^ 45) := fun j hj => by
    have := stOK_iff h j (by omega) (by omega)
    simp only [stOK, Bool.and_true, Bool.and_eq_true, Nat.ble_eq, add', mul', mod', shr', shl', one_mul] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have p19 : ∀ i, l i / 2 ^ 45 % 2 ^ 19 = l i / 2 ^ 45 := fun i => Nat.mod_eq_of_lt (by have := hl i; omega)
  refine ⟨⟨_, fld_pk hn (by norm_num) hL, fun i hi => ?_⟩, ⟨_, fld_pk hn (by norm_num) hL, fun i hi => ?_⟩, ⟨_, fld_pk hn (by norm_num) hL, fun i hi => ?_⟩,
    ⟨_, fld_pk hn (by norm_num) hL, fun i hi => ?_⟩, fun p hp => ?_⟩
  · have := (ck i hi).1; rw [show (mkFmtS F.n 64).T = 4096 from rfl]; simpa [l] using this
  · have := (ck i hi).2.1; rw [show (mkFmtS F.n 64).T = 4096 from rfl]; simpa [l] using this
  · exact (Nat.mod_lt _ (by norm_num)).le.trans (by norm_num)
  · exact (Nat.mod_lt _ (by norm_num)).le.trans (by norm_num)
  obtain ⟨E, ρ, pE, e⟩ := hs.dec p hp
  refine ⟨E, fun i => a p i - ((1 - p) * lan (mkFmtS F.n 64) (S4.load (mkFmtS F.n 64) L).m0 i + p * lan (mkFmtS F.n 64) (S4.load (mkFmtS F.n 64) L).m1 i) - (E i - E (i - 1)), pE,
    fun i => ⟨by ring, ?_, ?_⟩⟩
  all_goals
    have h1 := Int.emod_lt_of_pos i (show (0 : ℤ) < F.n by omega); have h2 := Int.emod_nonneg i (show (F.n : ℤ) ≠ 0 by omega)
    obtain ⟨c0, c1, c2, c3⟩ := ck (i % F.n).toNat (by omega)
    obtain ⟨e1, e2, e3⟩ := e i
    have q : ∀ x, ((lnS F x (i % F.n).toNat : ℕ) : ℝ) = lan F x i * F.T := fun x => by
      unfold lan lnS; simp only [mod', shr', mul', shl', one_mul]; rw [div_mul_cancel₀ _ hTr.ne']
  · refine e2.trans ?_
    simp only [S4.load]
    rw [fld_lan hn (by norm_num) hL, le_div_iff₀ (by norm_num)]
    have c2' : (4096 : ℝ) * lnS F s.dl (i % F.n).toNat ≤ F.T * ((l (i % F.n).toNat / 2 ^ 26 % 524288 : ℕ) : ℝ) := by exact_mod_cast c2
    rw [q] at c2'
    refine le_of_mul_le_mul_left ?_ hTr
    refine le_trans (le_of_eq (by ring)) c2'
  · simp only [S4.load]
    rw [fld_lan hn (by norm_num) hL, fld_lan hn (by norm_num) hL, fld_lan hn (by norm_num) hL]
    change |a p i - ((1 - p) * (((l (i % F.n).toNat / 2 ^ 0 % 2 ^ 13 : ℕ) : ℝ) / 4096) + p * (((l (i % F.n).toNat / 2 ^ 13 % 2 ^ 13 : ℕ) : ℝ) / 4096)) - (E i - E (i - 1))| ≤
      ((l (i % F.n).toNat / 2 ^ 45 % 2 ^ 19 : ℕ) : ℝ) / 4096
    rw [p19, pow_zero, Nat.div_one, show (2 ^ 13 : ℕ) = 8192 by norm_num]
    rw [show (2 ^ 13 : ℕ) = 8192 by norm_num] at c1 c3
    generalize l (i % F.n).toNat / 8192 % 8192 = b1 at *
    generalize l (i % F.n).toNat % 8192 = b0 at *
    generalize l (i % F.n).toNat / 2 ^ 45 = br at *
    have mx : ∀ x y : ℕ, x ≤ nmax x y ∧ y ≤ nmax x y := fun x y => by simp only [nmax, add', sub']; omega
    have c4 : (4096 : ℝ) * lnS F s.rs (i % F.n).toNat + |(4096 * lnS F s.m0 (i % F.n).toNat : ℕ) - ((F.T * b0 : ℕ) : ℝ)| ≤ F.T * br := by
      rw [← adist_cast']; exact_mod_cast (Nat.add_le_add_left (mx _ _).1 _).trans c3
    have c5 : (4096 : ℝ) * lnS F s.rs (i % F.n).toNat + |(4096 * lnS F s.m1 (i % F.n).toNat : ℕ) - ((F.T * b1 : ℕ) : ℝ)| ≤ F.T * br := by
      rw [← adist_cast']; exact_mod_cast (Nat.add_le_add_left (mx _ _).2 _).trans c3
    push_cast at c4 c5
    rw [q, q] at c4 c5
    rw [e1]
    dsimp only
    generalize lan F s.m0 i = m0 at *
    generalize lan F s.m1 i = m1 at *
    generalize lan F s.rs i = mr at *
    have f : ∀ m b : ℝ, 4096 * (mr * F.T) + |4096 * (m * F.T) - F.T * b| ≤ F.T * br → mr + |m - b / 4096| ≤ br / 4096 := fun m b h => by
      rw [show 4096 * (m * F.T) - F.T * b = (4096 * F.T) * (m - b / 4096) by ring, abs_mul, abs_of_pos (by positivity)] at h
      have : (4096 * F.T : ℝ) * (mr + |m - b / 4096|) ≤ (4096 * F.T) * (br / 4096) := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    have g0 := f _ _ c4
    have g1 := f _ _ c5
    have hp0 := hp.1
    have hp1 := sub_nonneg.2 hp.2
    have r0 := mul_le_mul_of_nonneg_left g0 hp1
    have r1 := mul_le_mul_of_nonneg_left g1 hp0
    rw [show (1 - p) * m0 + p * m1 + (E i - E (i - 1)) + ρ i - ((1 - p) * ((b0 : ℝ) / 4096) + p * ((b1 : ℝ) / 4096)) - (E i - E (i - 1)) =
      ρ i + ((1 - p) * (m0 - b0 / 4096) + p * (m1 - b1 / 4096)) by ring]
    refine (abs_add_le _ _).trans ((add_le_add e3 (abs_add_le _ _)).trans ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hp1]
    linarith
end SigmaFifteen.Num
