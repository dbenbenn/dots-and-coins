import Solutions.Sigma14.PartG6
import Solutions.Sigma14.PartF0
/-!
# One cell of the table
-/
set_option autoImplicit false
namespace SigmaFourteen.PartG
open MeasureTheory Set PartC1 PartC2 Check PartD

noncomputable section
set_option maxRecDepth 20000

variable {x0 w1 w2 : PQ} {b : Bp}

/-- like `Res`, for a function `F` of the position -/
def ResF (F : ℝ → ℝ → ℝ) (err : ℝ) (R : ℕ) (k : K3) (a0 a1 a2 : ℕ) : Prop :=
  R = BIG ∨ ∃ (h' b0 b1 b2 : ℕ) (f0 f1 f2 : ℝ), R = k h' b0 b1 b2 ∧ (∀ s t : ℝ, |s| + |t| ≤ 1 → F s t ≤ af f0 f1 f2 s t) ∧
    |(b0 : ℝ) - a0 - f0| ≤ err ∧ |(b1 : ℝ) - a1 - f1| ≤ err ∧ |(b2 : ℝ) - a2 - f2| ≤ err

lemma ResF.bind {F G : ℝ → ℝ → ℝ} {e e' : ℝ} {R : ℕ} {k k' : K3} {a0 a1 a2 : ℕ} (H : ResF F e R k' a0 a1 a2)
    (H' : ∀ h b0 b1 b2, ResF G e' (k' h b0 b1 b2) k b0 b1 b2) : ResF (fun s t => F s t + G s t) (e + e') R k a0 a1 a2 := by
  rcases H with H | ⟨h', b0, b1, b2, f0, f1, f2, E, L, e0, e1, e2⟩
  · exact .inl H
  rcases H' h' b0 b1 b2 with H' | ⟨h'', d0, d1, d2, g0, g1, g2, E', L', e0', e1', e2'⟩
  · exact .inl (E.trans H')
  refine .inr ⟨h'', d0, d1, d2, f0 + g0, f1 + g1, f2 + g2, E.trans E', fun s t hst => ?_, ?_, ?_, ?_⟩
  · have a := L s t hst
    have b := L' s t hst
    unfold af at *; linarith
  all_goals
    rw [abs_le] at *
    constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e0'.1, e0'.2, e1'.1, e1'.2, e2'.1, e2'.2]

/-- the shortfall of the sector -/
def S0 (x : PQ) : ℝ := volume.real (KSet x ∩ Sec) * (3072 * 2 ^ 80)

lemma sec_F (hb : GB b x0 w1 w2) (h a0 a1 a2 : ℕ) (k : K3) : ResF (fun s t => S0 (pt x0 w1 w2 s t)) 512 (sec b h a0 a1 a2 k) k a0 a1 a2 := by
  have v0 : vr 0 = 0 := by unfold vr; norm_num
  have v5 : vr 512 = 1 / 3 := by unfold vr; norm_num
  have e5 : ((512 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 512 := by norm_num
  rcases sec_sound hb h a0 a1 a2 k with H | ⟨h', b0, b1, b2, f0, f1, f2, E, L, e0, e1, e2⟩
  · exact .inl H
  · rw [e5] at e0 e1 e2
    refine .inr ⟨h', b0, b1, b2, f0, f1, f2, E, fun s t hst => ?_, e0, e1, e2⟩
    have := L s t hst
    rw [v0, v5] at this
    exact this

lemma secs_succ (n : ℕ) (b : Bp) (h a0 a1 a2 : ℕ) (k : K3) : secs (n + 1) b h a0 a1 a2 k =
    sec b h a0 a1 a2 (fun h a0 a1 a2 => sec (refB b) h a0 a1 a2 (fun h a0 a1 a2 => secs n (rotB b) h a0 a1 a2 k)) := rfl

lemma secs_F : ∀ (n : ℕ) {b : Bp} {x0 w1 w2 : PQ} (_ : GB b x0 w1 w2) (h a0 a1 a2 : ℕ) (k : K3),
    ResF (fun s t => ∑ i ∈ Finset.range n, (S0 (rotL^[i] (pt x0 w1 w2 s t)) + S0 (refL (rotL^[i] (pt x0 w1 w2 s t))))) (n * 1024) (secs n b h a0 a1 a2 k) k a0 a1 a2
  | 0, b, x0, w1, w2, _, h, a0, a1, a2, k => .inr ⟨h, a0, a1, a2, 0, 0, 0, rfl, fun s t _ => by simp [af], by simp, by simp, by simp⟩
  | n + 1, b, x0, w1, w2, hb, h, a0, a1, a2, k => by
    rw [secs_succ]
    have := (sec_F hb h a0 a1 a2 (fun h a0 a1 a2 => sec (refB b) h a0 a1 a2 (fun h a0 a1 a2 => secs n (rotB b) h a0 a1 a2 k))).bind fun h a0 a1 a2 =>
      (sec_F hb.ref h a0 a1 a2 (fun h a0 a1 a2 => secs n (rotB b) h a0 a1 a2 k)).bind fun h a0 a1 a2 => secs_F n hb.rot h a0 a1 a2 k
    convert this using 1
    · funext s t
      simp only [Finset.sum_range_succ', ← refL_pt, ← rotL_pt, ← Function.iterate_succ_apply, Function.iterate_zero, id_eq]; ring
    · push_cast; ring

lemma E16_eq : ((E16 : ℕ) : ℝ) = 65536 := by unfold E16; norm_num

lemma ent_iff (T G G' F F' a0 a1 a2 : ℕ) : ent T G G' F F' a0 a1 a2 = true ↔ a1 + E16 + Nat.shiftLeft (F + F') 32 ≤ T + Nat.shiftLeft (G + G') 32 ∧
    a2 + E16 + Nat.shiftLeft (F + G') 32 ≤ T + Nat.shiftLeft (G + F') 32 ∧ 2 * a0 + E16 + Nat.shiftLeft (G + G') 32 ≤ T + a1 + Nat.shiftLeft (F + F') 32 ∧
    2 * a0 + E16 + Nat.shiftLeft (G + F') 32 ≤ T + a2 + Nat.shiftLeft (F + G') 32 := by
  have : ent T G G' F F' a0 a1 a2 = and4 (Nat.ble (a1 + E16 + Nat.shiftLeft (F + F') 32) (T + Nat.shiftLeft (G + G') 32))
    (Nat.ble (a2 + E16 + Nat.shiftLeft (F + G') 32) (T + Nat.shiftLeft (G + F') 32)) (Nat.ble (2 * a0 + E16 + Nat.shiftLeft (G + G') 32) (T + a1 + Nat.shiftLeft (F + F') 32))
    (Nat.ble (2 * a0 + E16 + Nat.shiftLeft (G + F') 32) (T + a2 + Nat.shiftLeft (F + G') 32)) := rfl
  rw [this, and4_iff]; simp only [Nat.ble_eq]

/-- the four corners give the whole box -/
lemma ent_real {T G G' F F' a0 a1 a2 : ℕ} (h : ent T G G' F F' a0 a1 a2 = true) {f0 f1 f2 s t : ℝ} (hst : |s| + |t| ≤ 1)
    (e0 : |(a0 : ℝ) - f0| ≤ 6144) (e1 : |(a1 : ℝ) - f1| ≤ 6144) (e2 : |(a2 : ℝ) - f2| ≤ 6144) :
    af f0 f1 f2 s t ≤ T + 2 ^ 32 * ((s + t) * ((G : ℝ) - F) + (s - t) * (G' - F')) := by
  obtain ⟨h1, h2, h3, h4⟩ := (ent_iff _ _ _ _ _ _ _ _).1 h
  rw [shlE, shlE] at h1 h2 h3 h4
  have h1' : (a1 : ℝ) + E16 + (F + F') * 2 ^ 32 ≤ T + (G + G') * 2 ^ 32 := by exact_mod_cast h1
  have h2' : (a2 : ℝ) + E16 + (F + G') * 2 ^ 32 ≤ T + (G + F') * 2 ^ 32 := by exact_mod_cast h2
  have h3' : 2 * (a0 : ℝ) + E16 + (G + G') * 2 ^ 32 ≤ T + a1 + (F + F') * 2 ^ 32 := by exact_mod_cast h3
  have h4' : 2 * (a0 : ℝ) + E16 + (G + F') * 2 ^ 32 ≤ T + a2 + (F + G') * 2 ^ 32 := by exact_mod_cast h4
  rw [E16_eq] at h1' h2' h3' h4'
  rw [abs_le] at e0 e1 e2
  have key := le_af (f0 := T - f0) (f1 := T + 2 ^ 32 * (((G : ℝ) - F) + (G' - F')) - f1) (f2 := T + 2 ^ 32 * (((G : ℝ) - F) - (G' - F')) - f2) (g := 0) hst
    (by linarith [e1.1]) (by linarith [e2.1]) (by linarith [e0.1, e1.2]) (by linarith [e0.1, e2.2])
  unfold af at *
  linarith

lemma cnd_one {c : Bool} (h : cnd c 1 0 = 1) : c = true := by cases c with
  | true => rfl
  | false => exact absurd h (by decide)

lemma cellOk_eq (p q Hp Hq e h : ℕ) : cellOk p q Hp Hq e h = Nat.beq (secs (nat_lit 6) (mkB p q Hp Hq) h (nat_lit 0) (nat_lit 0) (nat_lit 0) (fun _ a0 a1 a2 =>
    cnd (ent (Nat.shiftLeft (Nat.land e (nat_lit 16777215)) (nat_lit 64)) (Nat.mul (Nat.land (Nat.shiftRight e (nat_lit 24)) (nat_lit 1048575)) Hp) (Nat.mul (Nat.shiftRight e (nat_lit 44)) Hq)
      (Nat.shiftLeft Hp (nat_lit 19)) (Nat.shiftLeft Hq (nat_lit 19)) a0 a1 a2) (nat_lit 1) (nat_lit 0))) (nat_lit 1) := rfl

lemma mkB_eq (p q Hp Hq : ℕ) : mkB p q Hp Hq = ⟨B + p, B + q, B + p + Hp, B + q + Hq, B + p + Hp, B + q - Hq, B + p - Hp, B + q - Hq, B + p - Hp, B + q + Hq, Hp * Hp + 3 * (Hq * Hq)⟩ := rfl

lemma eB : ((B : ℕ) : ℝ) = 16 * 2 ^ 40 := by unfold B; norm_num

lemma mkB_ok {p q Hp Hq : ℕ} (hp : p ≤ 2 ^ 41) (hq : q ≤ 2 ^ 40) (hHp : Hp ≤ 2 ^ 35) (hHq : Hq ≤ 2 ^ 35) (par : (p + q) % 2 = 0) (par' : (Hp + Hq) % 2 = 0) :
    GB (mkB p q Hp Hq) ((p : ℝ) / 2 ^ 40, (q : ℝ) / 2 ^ 40) ((Hp : ℝ) / 2 ^ 40, (Hq : ℝ) / 2 ^ 40) ((Hp : ℝ) / 2 ^ 40, -((Hq : ℝ) / 2 ^ 40)) := by
  have B0 : B = 16 * 2 ^ 40 := rfl
  have hBp : Hp ≤ B + p := by omega
  have hBq : Hq ≤ B + q := by omega
  have rp : (p : ℝ) / 2 ^ 40 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; have : (p : ℝ) ≤ 2 ^ 41 := by exact_mod_cast hp
                                       linarith
  have rq : (q : ℝ) / 2 ^ 40 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; have : (q : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hq
                                       linarith
  have rHp : (Hp : ℝ) / 2 ^ 40 ≤ 1 / 32 := by rw [div_le_iff₀ (by positivity)]; have : (Hp : ℝ) ≤ 2 ^ 35 := by exact_mod_cast hHp
                                              linarith
  have rHq : (Hq : ℝ) / 2 ^ 40 ≤ 1 / 32 := by rw [div_le_iff₀ (by positivity)]; have : (Hq : ℝ) ≤ 2 ^ 35 := by exact_mod_cast hHq
                                              linarith
  have c0 : xr (B + p) (B + q) = ((p : ℝ) / 2 ^ 40, (q : ℝ) / 2 ^ 40) := by unfold xr; push_cast; rw [eB]; ext <;> simp only <;> ring
  have c1 : xr (B + p + Hp) (B + q + Hq) = ((p : ℝ) / 2 ^ 40 + Hp / 2 ^ 40, (q : ℝ) / 2 ^ 40 + Hq / 2 ^ 40) := by unfold xr; push_cast; rw [eB]; ext <;> simp only <;> ring
  have c2 : xr (B + p + Hp) (B + q - Hq) = ((p : ℝ) / 2 ^ 40 + Hp / 2 ^ 40, (q : ℝ) / 2 ^ 40 - Hq / 2 ^ 40) := by
    unfold xr; rw [Nat.cast_sub hBq]; push_cast; rw [eB]; ext <;> simp only <;> ring
  have c3 : xr (B + p - Hp) (B + q - Hq) = ((p : ℝ) / 2 ^ 40 - Hp / 2 ^ 40, (q : ℝ) / 2 ^ 40 - Hq / 2 ^ 40) := by
    unfold xr; rw [Nat.cast_sub hBq, Nat.cast_sub hBp]; push_cast; rw [eB]; ext <;> simp only <;> ring
  have c4 : xr (B + p - Hp) (B + q + Hq) = ((p : ℝ) / 2 ^ 40 - Hp / 2 ^ 40, (q : ℝ) / 2 ^ 40 + Hq / 2 ^ 40) := by
    unfold xr; rw [Nat.cast_sub hBp]; push_cast; rw [eB]; ext <;> simp only <;> ring
  have p0 : 0 ≤ (p : ℝ) / 2 ^ 40 := by positivity
  have q0 : 0 ≤ (q : ℝ) / 2 ^ 40 := by positivity
  have H0 : 0 ≤ (Hp : ℝ) / 2 ^ 40 := by positivity
  have H1 : 0 ≤ (Hq : ℝ) / 2 ^ 40 := by positivity
  have mm : ((Hp * Hp + 3 * (Hq * Hq) : ℕ) : ℝ) / 2 ^ 80 = ((Hp : ℝ) / 2 ^ 40) ^ 2 + 3 * ((Hq : ℝ) / 2 ^ 40) ^ 2 := by push_cast; ring
  have par2 : B % 2 = 0 := rfl
  have pr0 : (B + p + (B + q)) % 2 = 0 := by omega
  have pr1 : (B + p + Hp + (B + q + Hq)) % 2 = 0 := by omega
  have pr2 : (B + p + Hp + (B + q - Hq)) % 2 = 0 := by omega
  have pr3 : (B + p - Hp + (B + q - Hq)) % 2 = 0 := by omega
  have pr4 : (B + p - Hp + (B + q + Hq)) % 2 = 0 := by omega
  rw [mkB_eq]
  generalize B + p + Hp = P1 at *
  generalize B + p - Hp = P3 at *
  generalize B + q + Hq = Q1 at *
  generalize B + q - Hq = Q3 at *
  generalize B + p = P0 at *
  generalize B + q = Q0 at *
  generalize Hp * Hp + 3 * (Hq * Hq) = M at *
  generalize (p : ℝ) / 2 ^ 40 = x at *
  generalize (q : ℝ) / 2 ^ 40 = y at *
  generalize (Hp : ℝ) / 2 ^ 40 = u at *
  generalize (Hq : ℝ) / 2 ^ 40 = v at *
  refine GB.mk' c0 (c1.trans rfl) (c2.trans ?_) (c3.trans rfl) (c4.trans ?_) (Eq.trans ?_ mm.symm) (Eq.trans ?_ mm.symm) (mm.trans_le ?_) ⟨pr0, ?_⟩ ⟨pr1, ?_⟩ ⟨pr2, ?_⟩ ⟨pr3, ?_⟩ ⟨pr4, ?_⟩
  · ext <;> simp [sub_eq_add_neg]
  · ext <;> simp
  · rfl
  · simp only [nsq]; ring
  · nlinarith
  · rw [c0]; simp only [nsq]; nlinarith
  · rw [c1]; simp only [nsq]; nlinarith
  · rw [c2]; simp only [nsq]; nlinarith
  · rw [c3]; simp only [nsq]; nlinarith
  · rw [c4]; simp only [nsq]; nlinarith

/-- **the soundness of the check of one cell** -/
theorem cellOk_sound {p q Hp Hq e h : ℕ} (hp : p ≤ 2 ^ 41) (hq : q ≤ 2 ^ 40) (hHp : Hp ≤ 2 ^ 35) (hHq : Hq ≤ 2 ^ 35) (H0 : 0 < Hp) (H1 : 0 < Hq) (par : (p + q) % 2 = 0) (par' : (Hp + Hq) % 2 = 0)
    (hok : cellOk p q Hp Hq e h = true) (x : PQ) (h1 : |x.1 - (p : ℝ) / 2 ^ 40| ≤ (Hp : ℝ) / 2 ^ 40) (h2 : |x.2 - (q : ℝ) / 2 ^ 40| ≤ (Hq : ℝ) / 2 ^ 40) :
    K x ≤ ((PartF.ta e : ℝ) + 2 ^ 8 * ((PartF.tb1 e : ℝ) - 2 ^ 19) * (x.1 - (p : ℝ) / 2 ^ 40) + 2 ^ 8 * ((PartF.tb2 e : ℝ) - 2 ^ 19) * (x.2 - (q : ℝ) / 2 ^ 40)) / (3072 * 2 ^ 16) := by
  rw [cellOk_eq] at hok
  have hok := Nat.eq_of_beq_eq_true hok
  have hb := mkB_ok hp hq hHp hHq par par'
  have ea : Nat.land e 16777215 = PartF.ta e := Nat.and_two_pow_sub_one_eq_mod e 24
  have eb : Nat.land (Nat.shiftRight e 24) 1048575 = PartF.tb1 e := by
    rw [show Nat.shiftRight e 24 = e / 2 ^ 24 from Nat.shiftRight_eq_div_pow _ _]; exact Nat.and_two_pow_sub_one_eq_mod _ 20
  have ec : Nat.shiftRight e 44 = PartF.tb2 e := Nat.shiftRight_eq_div_pow _ _
  rw [ea, eb, ec] at hok
  generalize mkB p q Hp Hq = bb at hb hok
  rcases secs_F 6 hb h 0 0 0 (fun _ a0 a1 a2 =>
    cnd (ent (Nat.shiftLeft (PartF.ta e) 64) (Nat.mul (PartF.tb1 e) Hp) (Nat.mul (PartF.tb2 e) Hq) (Nat.shiftLeft Hp 19) (Nat.shiftLeft Hq 19) a0 a1 a2) 1 0) with
    H | ⟨h', b0, b1, b2, f0, f1, f2, E, L, e0, e1, e2⟩
  · exfalso
    have := hok.symm.trans H
    exact absurd this (by unfold BIG; norm_num)
  have hent := cnd_one (E.symm.trans hok)
  clear hok E hb
  have hh0 : (0 : ℝ) < Hp := by exact_mod_cast H0
  have hh1 : (0 : ℝ) < Hq := by exact_mod_cast H1
  -- the coordinates
  obtain ⟨u, hu⟩ : ∃ u, u = (x.1 - (p : ℝ) / 2 ^ 40) / ((Hp : ℝ) / 2 ^ 40) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (x.2 - (q : ℝ) / 2 ^ 40) / ((Hq : ℝ) / 2 ^ 40) := ⟨_, rfl⟩
  have u1 : |u| ≤ 1 := by rw [hu, abs_div, abs_of_pos (by positivity : 0 < (Hp : ℝ) / 2 ^ 40), div_le_one (by positivity)]; exact h1
  have v1 : |v| ≤ 1 := by rw [hv, abs_div, abs_of_pos (by positivity : 0 < (Hq : ℝ) / 2 ^ 40), div_le_one (by positivity)]; exact h2
  have hu' : x.1 - (p : ℝ) / 2 ^ 40 = u * (Hp / 2 ^ 40) := by rw [hu]; field_simp
  have hv' : x.2 - (q : ℝ) / 2 ^ 40 = v * (Hq / 2 ^ 40) := by rw [hv]; field_simp
  have hst : |(u + v) / 2| + |(u - v) / 2| ≤ 1 := by
    rw [abs_le] at u1 v1
    rcases abs_cases ((u + v) / 2) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases ((u - v) / 2) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> linarith [u1.1, u1.2, v1.1, v1.2]
  have ex : pt ((p : ℝ) / 2 ^ 40, (q : ℝ) / 2 ^ 40) ((Hp : ℝ) / 2 ^ 40, (Hq : ℝ) / 2 ^ 40) ((Hp : ℝ) / 2 ^ 40, -((Hq : ℝ) / 2 ^ 40)) ((u + v) / 2) ((u - v) / 2) = x := by
    ext
    · simp only [pt, Prod.fst_add]; linarith
    · simp only [pt, Prod.snd_add]; linarith
  have key := L _ _ hst
  beta_reduce at key
  rw [ex] at key
  have es : (∑ i ∈ Finset.range 6, (volume.real (KSet (rotL^[i] x) ∩ Sec) + volume.real (KSet (refL (rotL^[i] x)) ∩ Sec))) * (3072 * 2 ^ 80) =
      ∑ i ∈ Finset.range 6, (S0 (rotL^[i] x) + S0 (refL (rotL^[i] x))) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by unfold S0; ring
  have e6 : ((6 : ℕ) : ℝ) * 1024 = 6144 := by norm_num
  rw [e6, Nat.cast_zero, sub_zero] at e0 e1 e2
  have fin := (mul_le_mul_of_nonneg_right (K_le_sectors x) (by positivity : (0 : ℝ) ≤ 3072 * 2 ^ 80)).trans ((es.trans_le key).trans (ent_real hent hst e0 e1 e2))
  rw [shlE, shlE, shlE] at fin
  rw [hu', hv', le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 64)
  calc _ = K x * (3072 * 2 ^ 80) := by ring
    _ ≤ _ := fin
    _ = _ := by rw [show Nat.mul (PartF.tb1 e) Hp = PartF.tb1 e * Hp from rfl, show Nat.mul (PartF.tb2 e) Hq = PartF.tb2 e * Hq from rfl]; push_cast; ring

end
end SigmaFourteen.PartG
