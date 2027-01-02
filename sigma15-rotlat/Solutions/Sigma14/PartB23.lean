import Solutions.Sigma14.PartB19
import Solutions.Sigma14.PartB22
/-! Part B23: soundness of the checks of the factor rows and of the words of the pairs of nodes. -/
namespace SigmaFourteen.PartB
open Finset

theorem allB_iff {f : ℕ → Bool} : ∀ {n : ℕ}, allB n f = true → ∀ p < n, f p = true
  | 0, _, p, hp => by omega
  | n + 1, h, p, hp => by
    obtain ⟨h1, h2⟩ := and'_iff.1 (show and' (f n) (allB n f) = true from h)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with q | rfl
    · exact allB_iff h2 p q
    · exact h1

theorem sumB_eq (f : ℕ → ℕ) : ∀ n, sumB n f = ∑ m ∈ range n, f m
  | 0 => by simp; rfl
  | n + 1 => by rw [sum_range_succ, ← sumB_eq f n]; rfl

abbrev Y40 : ℕ := 2 ^ 40
theorem lan_eq (w i : ℕ) : lan w i = w / XX ^ i % XX := dig_eq w i
theorem lan_lt (w i : ℕ) : lan w i < XX := by rw [lan_eq]; exact Nat.mod_lt _ (by norm_num)
theorem l40_eq (w r : ℕ) : l40 w r = w / Y40 ^ r % Y40 := by
  unfold l40
  rw [show ((nat_lit 1099511627775 : ℕ)) = 2 ^ 40 - 1 by norm_num]
  change Nat.land (w >>> (40 * r)) _ = _
  rw [land_mask, shr, pow_mul]
theorem l40_lt (w r : ℕ) : l40 w r < Y40 := by rw [l40_eq]; exact Nat.mod_lt _ (by norm_num)
theorem m5760_eq : m5760 = 2 ^ 5760 - 1 := by change 1 <<< 5760 - 1 = _; rw [shl, one_mul]
theorem rowm_eq (A m : ℕ) : rowm A m = A / (Y40 ^ 144) ^ m % Y40 ^ 144 := by
  unfold rowm
  rw [m5760_eq]
  change Nat.land (A >>> (5760 * m)) _ = _
  rw [land_mask, shr, pow_mul 2 5760 m, show (2:ℕ) ^ 5760 = Y40 ^ 144 from pow_mul 2 40 144]
theorem rowm_lt (A m : ℕ) : rowm A m < Y40 ^ 144 := by rw [rowm_eq]; exact Nat.mod_lt _ (by positivity)

theorem mod_dig (w n r : ℕ) (h : r < n) : w % Y40 ^ n / Y40 ^ r % Y40 = w / Y40 ^ r % Y40 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = r + (d + 1) := ⟨n - r - 1, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, pow_succ', Nat.mod_mul_right_mod]
theorem l40_mod {w n r : ℕ} (h : r < n) : l40 (w % Y40 ^ n) r = l40 w r := by rw [l40_eq, l40_eq, mod_dig w n r h]
theorem l40_div (w n r : ℕ) : l40 (w / Y40 ^ n) r = l40 w (n + r) := by rw [l40_eq, l40_eq, Nat.div_div_eq_div_mul, ← pow_add]
theorem l40_lo {u v n r : ℕ} (h : r < n) : l40 (u * Y40 ^ n + v) r = l40 v r := by
  rw [← l40_mod h, Nat.mul_add_mod_self_right, l40_mod h]
theorem l40_hi {u v n : ℕ} (hv : v < Y40 ^ n) (r : ℕ) : l40 (u * Y40 ^ n + v) (n + r) = l40 u r := by
  rw [← l40_div, add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hv, zero_add]
theorem l40_rowm (A m : ℕ) {r : ℕ} (h : r < 144) : l40 (rowm A m) r = l40 A (144 * m + r) := by
  rw [rowm_eq, l40_mod h, ← pow_mul, l40_div]

/-- the inner product of two rows -/
theorem dot_eq {a b : ℕ} (ha : a < Y40 ^ 144) (hb : b < Y40 ^ 144) (la : ∀ r < 144, l40 a r < 32768) (lb : ∀ r < 144, l40 b r < 32768) :
    dot a b = ∑ r ∈ range 144, l40 a r * l40 b (143 - r) := by
  change l40 (a * b) 143 = _
  conv_lhs => rw [sum_digits (by norm_num) a 144 ha, sum_digits (by norm_num) b 144 hb]
  simp only [← l40_eq]
  rw [l40_eq, digit_mul (by norm_num) (l40 a) (l40 b) 144 144 143 (144 * 32768) 32768 (by norm_num) (by norm_num) _ _ (by norm_num)]
  · exact sum_congr rfl fun r hr => by rw [if_pos (by have := mem_range.1 hr; omega)]
  · refine (sum_le_card_nsmul _ _ 32768 fun r hr => (la r (mem_range.1 hr)).le).trans (by simp)
  · exact fun j hj => (lb j (by omega)).le

theorem rv_succ (d w : ℕ) : rv (d + 1) w = rv d (w % Y40 ^ 2 ^ d) * Y40 ^ 2 ^ d + rv d (w / Y40 ^ 2 ^ d) := by
  have e : ∀ x : ℕ, Nat.shiftLeft x (Nat.shiftLeft 40 d) = x * Y40 ^ 2 ^ d := fun x => by
    change x <<< (40 <<< d) = _
    rw [shl, shl, pow_mul]
  change Nat.add (Nat.shiftLeft (rv d (Nat.land w (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 40 d)) 1))) (Nat.shiftLeft 40 d)) (rv d (w >>> (40 <<< d))) = _
  rw [e, e, one_mul, shr, shl, pow_mul]
  rw [show Nat.sub (Y40 ^ 2 ^ d) 1 = 2 ^ (40 * 2 ^ d) - 1 by rw [pow_mul]; rfl, land_mask, pow_mul]
  rfl

theorem rv_spec : ∀ (d w : ℕ), w < Y40 ^ 2 ^ d → rv d w < Y40 ^ 2 ^ d ∧ ∀ r < 2 ^ d, l40 (rv d w) r = l40 w (2 ^ d - 1 - r)
  | 0, w, h => ⟨h, fun r hr => by
      have : r = 0 := by simpa using hr
      subst this; rfl⟩
  | d + 1, w, h => by
    have hp : 0 < Y40 ^ 2 ^ d := by positivity
    have e2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have hw : w < Y40 ^ 2 ^ d * Y40 ^ 2 ^ d := by rw [← pow_add, ← e2]; exact h
    obtain ⟨b1, l1⟩ := rv_spec d (w % Y40 ^ 2 ^ d) (Nat.mod_lt _ hp)
    obtain ⟨b2, l2⟩ := rv_spec d (w / Y40 ^ 2 ^ d) (Nat.div_lt_of_lt_mul hw)
    rw [rv_succ]
    refine ⟨?_, fun r hr => ?_⟩
    · rw [e2, pow_add]
      calc _ < rv d (w % Y40 ^ 2 ^ d) * Y40 ^ 2 ^ d + Y40 ^ 2 ^ d := by omega
        _ = (rv d (w % Y40 ^ 2 ^ d) + 1) * Y40 ^ 2 ^ d := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ b1
    · rcases Nat.lt_or_ge r (2 ^ d) with g | g
      · rw [l40_lo g, l2 r g, l40_div]; congr 1; omega
      · obtain ⟨s, rfl⟩ : ∃ s, r = 2 ^ d + s := ⟨r - 2 ^ d, by omega⟩
        rw [l40_hi b2, l1 s (by omega), l40_mod (by omega)]; congr 1; omega

theorem rvok_sound {a b : ℕ} (h : rvok a b = true) (ha : a < Y40 ^ 144) : b < Y40 ^ 144 ∧ ∀ r < 144, l40 b r = l40 a (143 - r) := by
  have h : rv 8 a = b <<< 4480 := Nat.eq_of_beq_eq_true h
  rw [shl, show (2:ℕ) ^ 4480 = Y40 ^ 112 from pow_mul 2 40 112] at h
  obtain ⟨h1, h2⟩ := rv_spec 8 a (ha.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
  constructor
  · rw [h, show (2:ℕ) ^ 8 = 144 + 112 by norm_num, pow_add] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  · intro r hr
    have := h2 (112 + r) (by omega)
    have e := l40_hi (u := b) (v := 0) (n := 112) (by positivity) r
    rw [add_zero] at e
    rw [h, e] at this
    rw [this]; congr 1; omega

theorem on144 : on40 144 < Y40 ^ 144 ∧ ∀ r < 144, l40 (on40 144) r = 1 := by decide +kernel
theorem on4752 : ∀ m < 33, rowm (on40 4752) m = on40 144 := by decide +kernel
theorem on33_eq : on33 = ∑ m ∈ range 33, 1 * XX ^ m := by unfold on33 M128 XX; decide +kernel

theorem dots_eq (A B : ℕ) : dots A B = ∑ m ∈ range 33, dot (rowm A m) (rowm B m) * XX ^ m := by
  unfold dots
  rw [sumB_eq]
  refine sum_congr rfl fun m _ => ?_
  change _ <<< (128 * m) = _
  rw [shl, pow_mul]
theorem dot_lt (a b : ℕ) : dot a b < Y40 := l40_lt _ _

/-- entry `r` of the row of the mode `m` in the word `A` -/
def ent (A m r : ℕ) : ℕ := l40 (rowm A m) r

structure NodeOK (A B Q KR sk ln : ℕ) : Prop where
  lt : ∀ m < 33, ∀ r < 144, ent A m r < 8192
  rev : ∀ m < 33, ∀ r < 144, ent B m r = ent A m (143 - r)
  q : Q = ∑ m ∈ range 33, (∑ r ∈ range 144, ent A m r) * XX ^ m
  lin : dot (rowm A 0) KR + 10737418240 = ln + 16384 * lan Q 0 + 4096 * sk

theorem sum_ent {A : ℕ} (h : ∀ r < 144, l40 A r < 32768) (hA : A < Y40 ^ 144) : dot A (on40 144) = ∑ r ∈ range 144, l40 A r := by
  rw [dot_eq hA on144.1 h (fun r hr => by rw [on144.2 r hr]; norm_num)]
  exact sum_congr rfl fun r _ => by rw [on144.2 _ (by omega), mul_one]

theorem nodeok_sound {A B Q KR sk ln : ℕ} (h : nodeok A B Q KR sk ln = true) : NodeOK A B Q KR sk ln := by
  obtain ⟨h1, h⟩ := and'_iff.1 h
  obtain ⟨h2, h⟩ := and'_iff.1 h
  obtain ⟨h3, h4⟩ := and'_iff.1 h
  have lt : ∀ m < 33, ∀ r < 144, ent A m r < 8192 := fun m hm r hr => by
    unfold ent; rw [l40_rowm A m hr]
    exact Nat.le_of_ble_eq_true (allB_iff h1 (144 * m + r) (by change _ < 4752; omega))
  refine ⟨lt, fun m hm r hr => (rvok_sound (allB_iff h2 m hm) (rowm_lt _ _)).2 r hr, ?_, Nat.eq_of_beq_eq_true h4⟩
  rw [← Nat.eq_of_beq_eq_true h3, dots_eq]
  refine sum_congr rfl fun m hm => ?_
  have hm := mem_range.1 hm
  rw [show rowm (on40 (nat_lit 4752)) m = on40 144 from on4752 m hm, sum_ent (fun r hr => (lt m hm r hr).trans (by norm_num)) (rowm_lt _ _)]
  rfl

theorem dot_ent {A A' B' Q Q' KR sk ln ln' : ℕ} {B : ℕ} (h : NodeOK A B Q KR sk ln) (h' : NodeOK A' B' Q' KR sk ln') {m : ℕ} (hm : m < 33) :
    dot (rowm A m) (rowm B' m) = ∑ r ∈ range 144, ent A m r * ent A' m r := by
  rw [dot_eq (rowm_lt _ _) (rowm_lt _ _) (fun r hr => (h.lt m hm r hr).trans (by norm_num)) (fun r hr => by
    have := h'.rev m hm r hr; unfold ent at this; rw [this]; exact (h'.lt m hm _ (by omega)).trans (by norm_num))]
  refine sum_congr rfl fun r hr => ?_
  have hr := mem_range.1 hr
  have := h'.rev m hm (143 - r) (by omega)
  rw [show 143 - (143 - r) = r by omega] at this
  rw [← this]; rfl

/-- the integer rows -/
def Lz (AF : TabF) (m i r : ℕ) : ℤ := (ent (AF i) m r : ℤ) - 4096
def kz (K r : ℕ) : ℤ := (l40 K r : ℤ) - 16384

theorem sum_ent_lt {A B Q KR sk ln : ℕ} (h : NodeOK A B Q KR sk ln) {m : ℕ} (hm : m < 33) : ∑ r ∈ range 144, ent A m r < 2 ^ 21 :=
  lt_of_le_of_lt (sum_le_card_nsmul _ _ 8192 fun r hr => (h.lt m hm r (mem_range.1 hr)).le) (by simp)

theorem lan_q {A B Q KR sk ln : ℕ} (h : NodeOK A B Q KR sk ln) {m : ℕ} (hm : m < 33) : lan Q m = ∑ r ∈ range 144, ent A m r := by
  rw [lan_eq]
  conv_lhs => rw [h.q]
  exact digit_sum (by norm_num) (fun m => ∑ r ∈ range 144, ent A m r) 33 m hm (fun n hn => (sum_ent_lt h (by omega)).trans (by norm_num))

theorem dig_uniq {f g : ℕ → ℕ} {K : ℕ} (hf : ∀ m < K, f m < XX) (hg : ∀ m < K, g m < XX) (h : ∑ m ∈ range K, f m * XX ^ m = ∑ m ∈ range K, g m * XX ^ m) :
    ∀ m < K, f m = g m := by
  intro m hm
  rw [← digit_sum (X := XX) (by norm_num) f K m hm (fun n hn => hf n (by omega)), h, digit_sum (by norm_num) g K m hm (fun n hn => hg n (by omega))]

theorem wok_sound {W : ℕ} {AF BR QF LN : TabF} {KR sk i j : ℕ} (h : wok W (AF i) (BR j) (QF i) (QF j) = true) (hW : W < XX ^ 35)
    (hi : NodeOK (AF i) (BR i) (QF i) KR sk (LN i)) (hj : NodeOK (AF j) (BR j) (QF j) KR sk (LN j)) :
    WOK W (Gram 144 (Lz AF) i j) ∧ ∀ m < 33, (lan W m : ℤ) = Gram 144 (Lz AF) i j m + 2 ^ 24 := by
  obtain ⟨h1, h⟩ := and'_iff.1 h
  obtain ⟨h2, h3⟩ := and'_iff.1 h
  have h1 := Nat.eq_of_beq_eq_true h1
  rw [sumB_eq] at h2 h3
  have h2 : ∑ m ∈ range 33, lan W m ≤ 603979776 := Nat.le_of_ble_eq_true h2
  have h3 : W >>> 4224 + ∑ m ∈ range 33, lan W m = 603979776 + 16777216 <<< 128 := Nat.eq_of_beq_eq_true h3
  rw [shr, shl, show (2:ℕ) ^ 4224 = XX ^ 33 from pow_mul 2 128 33] at h3
  have hs : ∀ m < 33, lan W m ≤ 603979776 := fun m hm => (single_le_sum (fun j _ => Nat.zero_le (lan W j)) (mem_range.2 hm)).trans h2
  have e1 : dots (AF i) (BR j) + 2432696320 * on33 = W % XX ^ 33 + 4096 * (QF i + QF j) := by
    have e : Nat.land W (Nat.sub (Nat.shiftLeft 1 4224) 1) = W % XX ^ 33 := by
      change Nat.land W (1 <<< 4224 - 1) = _
      rw [shl, one_mul, land_mask, show (2:ℕ) ^ 4224 = XX ^ 33 from pow_mul 2 128 33]
    rw [← e]; exact h1
  have e2 : W % XX ^ 33 = ∑ m ∈ range 33, lan W m * XX ^ m := by
    conv_lhs => rw [sum_digits (X := XX) (by norm_num) (W % XX ^ 33) 33 (Nat.mod_lt _ (by positivity))]
    refine sum_congr rfl fun m hm => ?_
    have hm := mem_range.1 hm
    obtain ⟨d, hd⟩ : ∃ d, 33 = m + (d + 1) := ⟨33 - m - 1, by omega⟩
    rw [lan_eq, hd, pow_add, Nat.mod_mul_right_div_self, pow_succ' XX d, Nat.mod_mul_right_mod]
  rw [e2, dots_eq, on33_eq, hi.q, hj.q, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib] at e1
  have e3 := dig_uniq (K := 33) (f := fun m => dot (rowm (AF i) m) (rowm (BR j) m) + 2432696320)
    (g := fun m => lan W m + 4096 * ((∑ r ∈ range 144, ent (AF i) m r) + ∑ r ∈ range 144, ent (AF j) m r))
    (fun m _ => (Nat.add_lt_add_right (dot_lt _ _) _).trans (by norm_num)) (fun m hm => by
      have := hs m hm; have := sum_ent_lt hi hm; have := sum_ent_lt hj hm; refine lt_of_lt_of_le (b := 2 ^ 40) ?_ (by norm_num); beta_reduce; omega)
    (by
      refine Eq.trans ?_ (e1.trans ?_)
      · exact sum_congr rfl fun m _ => by ring
      · exact sum_congr rfl fun m _ => by ring)
  have key : ∀ m < 33, (lan W m : ℤ) = Gram 144 (Lz AF) i j m + 2 ^ 24 := by
    intro m hm
    have := e3 m hm
    simp only [dot_ent hi hj hm] at this
    have : ((∑ r ∈ range 144, ent (AF i) m r * ent (AF j) m r : ℕ) : ℤ) + 2432696320 =
      lan W m + 4096 * (((∑ r ∈ range 144, ent (AF i) m r : ℕ) : ℤ) + ((∑ r ∈ range 144, ent (AF j) m r : ℕ) : ℤ)) := by exact_mod_cast this
    unfold Gram Lz
    have e : ∑ r ∈ range 144, ((ent (AF i) m r : ℤ) - 4096) * ((ent (AF j) m r : ℤ) - 4096) =
      ((∑ r ∈ range 144, ent (AF i) m r * ent (AF j) m r : ℕ) : ℤ) - 4096 * (((∑ r ∈ range 144, ent (AF i) m r : ℕ) : ℤ) + ((∑ r ∈ range 144, ent (AF j) m r : ℕ) : ℤ)) + 144 * 4096 ^ 2 := by
      push_cast
      rw [mul_add, mul_sum, mul_sum]
      have : (2415919104 : ℤ) = ∑ r ∈ range 144, (4096 ^ 2 : ℤ) := by simp
      rw [this, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => by ring
    rw [e]; linarith
  refine ⟨⟨lan W, ?_, ?_⟩, key⟩
  · have hS : (∑ m ∈ range 33, (Gram 144 (Lz AF) i j m + bM) : ℤ) = (∑ m ∈ range 33, lan W m : ℕ) := by
      push_cast; exact sum_congr rfl fun m hm => (key m (mem_range.1 hm)).symm
    have g33 : W / XX ^ 33 = (603979776 - ∑ m ∈ range 33, lan W m) + 16777216 * XX := by
      rw [show (2:ℕ) ^ 128 = XX by norm_num] at h3; omega
    intro n hn
    unfold wl
    split_ifs with a b
    · exact key n a
    · subst b
      rw [hS, lan_eq, g33, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      push_cast [Nat.cast_sub h2]; norm_num
    · have : n = 34 := by omega
      subst this
      rw [lan_eq, pow_succ XX 33, ← Nat.div_div_eq_div_mul, g33, Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt (by omega)]
      norm_num
  · unfold pk pkg
    conv_lhs => rw [sum_digits (X := XX) (by norm_num) W 35 hW]
    exact sum_congr rfl fun m _ => by rw [lan_eq]
end SigmaFourteen.PartB
