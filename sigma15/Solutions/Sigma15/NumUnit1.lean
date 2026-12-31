import Solutions.Sigma15.NumSpec2
import Solutions.Sigma15.NumGood
/-!
# The integer checker: the four strings with runs in any order
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

variable {F : Fmt}
/-- **The four strings**, runs before starts and ends in any order. -/
theorem Good.finish2 (hF : F.OK) {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (h : Good F N A a) (hN : N ≤ 2 ^ 24) (hR : runOK F A = true) (h4 : s4OK F (finish2 F A) = true) :
    (finish2 F A).Spec F fun p i => 1 + a p i := by
  obtain ⟨u0, u1, v0, v1, dl, rs, r, E, d, h, hd⟩ := h
  have hw := hF.w_le
  have hN' : (N : ℤ) ≤ 2 ^ 24 := by exact_mod_cast hN
  obtain ⟨K, hK⟩ : ∃ K, K = 2 ^ F.w - 1 := ⟨_, rfl⟩
  have hK0 : 2 ^ 127 ≤ K := by have : 2 ^ 127 + 1 ≤ 2 ^ 128 := by norm_num
                               omega
  have hKz : (2 : ℤ) ^ F.w - 1 = K := by rw [hK]; push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := F.w))]; rfl
  have hB : 0 < F.BN := by
    rw [hF.BN]
    have : 2 ^ 1 ≤ 2 ^ (F.w * F.n) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_pos (by have := hF.w; omega) (by have := hF.n64; omega))
    omega
  have hrun := h.hrun
  rw [hKz] at hrun
  -- the residue of `- E`
  have key : ((runD F A : ℕ) : ℤ) ≡ -E [ZMOD F.BN] ∧ runD F A ≤ F.BN := by
    have hR := Nat.eq_of_beq_eq_true hR
    simp only [adist, add', sub', mod', shl', one_mul, ← hK] at hR
    have dz : ∀ {q : ℤ}, (A.Rm : ℤ) - A.Rp = K * q → E = -q := fun {q} hq => by
      have h3 : (K : ℤ) * (E + q) = -d := by linarith
      have h4 : -d = 0 := Int.eq_zero_of_abs_lt_dvd ⟨_, h3.symm⟩ (by
        rw [abs_neg]; exact lt_of_le_of_lt (h.hd.trans hN') (by have : (2 : ℤ) ^ 127 ≤ K := by exact_mod_cast hK0
                                                                linarith))
      rw [h4] at h3
      rcases mul_eq_zero.1 h3 with h5 | h5
      · have : (2 : ℤ) ^ 127 ≤ K := by exact_mod_cast hK0
        linarith
      · linarith
    unfold runD
    simp only [sub', div', mod', shl', one_mul, ← hK]
    cases hb : Nat.ble A.Rp A.Rm
    · have hb : A.Rm < A.Rp := by by_contra hc; rw [Nat.ble_eq_true_of_le (not_lt.1 hc)] at hb; cases hb
      have h1 : K * ((A.Rp - A.Rm) / K) = A.Rp - A.Rm := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by rwa [Nat.sub_eq_zero_of_le hb.le, zero_add] at hR))
      generalize (A.Rp - A.Rm) / K = q at *
      have e := dz (q := -q) (by zify [hb.le] at h1; linarith)
      have h2 := (Nat.mod_lt q hB).le
      simp only [cond_false]
      refine ⟨?_, Nat.sub_le _ _⟩
      rw [Nat.cast_sub h2, e, neg_neg]
      have h3 : ((q % F.BN : ℕ) : ℤ) ≡ q [ZMOD F.BN] := by push_cast; exact Int.mod_modEq _ _
      have h4 : (F.BN : ℤ) ≡ 0 [ZMOD F.BN] := Int.modEq_zero_iff_dvd.2 dvd_rfl
      simpa using h4.sub h3
    · have hb := Nat.le_of_ble_eq_true hb
      have h1 : K * ((A.Rm - A.Rp) / K) = A.Rm - A.Rp := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by rwa [Nat.sub_eq_zero_of_le hb, add_zero] at hR))
      generalize (A.Rm - A.Rp) / K = q at *
      have e := dz (q := q) (by zify [hb] at h1; linarith)
      simp only [cond_true]
      exact ⟨by rw [e, neg_neg]; push_cast; exact Int.mod_modEq _ _, (Nat.mod_lt q hB).le⟩
  -- the same strings come from an accumulator that `Good.finish` can treat
  obtain ⟨D, hD⟩ : ∃ D, D = runD F A := ⟨_, rfl⟩
  rw [← hD] at key
  have hq : (D * K - 0) / K = D := by rw [Nat.sub_zero, Nat.mul_div_cancel _ (by omega)]
  have hA : GoodDat F N ⟨A.U0, A.U1, A.V0, A.V1, A.DL, A.RS, 0, D * K, A.Cp, A.Cm⟩ u0 u1 v0 v1 dl rs r (-D) 0 :=
    ⟨h.hu0, h.hu1, h.hv0, h.hv1, h.hdl, h.hrs, h.hdl0, h.hrs0, ⟨h.hr.per, h.hr.bd, by have := key.1.neg; rw [neg_neg] at this; exact this.trans h.hr.eq⟩,
      by rw [hKz]; push_cast; ring, by simp, h.hcp, h.hcm⟩
  have hfin : Num.finish2 F A = Num.finish F ⟨A.U0, A.U1, A.V0, A.V1, A.DL, A.RS, 0, D * K, A.Cp, A.Cm⟩ := by
    have e : ∀ {U V : ℕ} {u v : ℤ → ℤ}, PStr F (N * 2 ^ 48) U u → PStr F (N * 2 ^ 48) V v → digits F D A.Cp A.Cm U V = digits F (D % F.BN) A.Cp A.Cm U V := fun hu hv => by
      have k : ((D % F.BN : ℕ) : ℤ) ≡ -E [ZMOD F.BN] := Int.ModEq.trans (by push_cast; exact Int.mod_modEq _ _) key.1
      rw [(digits_val hF hN hu hv h.hr h.hcp h.hcm key.1 key.2).2.2, (digits_val hF hN hu hv h.hr h.hcp h.hcm k (Nat.mod_lt _ hB).le).2.2]
    have e0 := e h.hu0 h.hv0
    have e1 := e h.hu1 h.hv1
    have e2 : ((D *K) -' 0) /' (1 <<' F.w -' 1) %' F.BN = D % F.BN := by simp only [sub', div', shl', one_mul, mod', ← hK, hq]
    simp only [Num.finish2, Num.finish]
    rw [← hD, e0, e1, e2]
  rw [hfin] at h4 ⊢
  refine Good.finish hF (a := a) ⟨u0, u1, v0, v1, dl, rs, r, -D, 0, hA, hd⟩ hN ?_ h4
  simp only [add', sub', mul', div', shl', one_mul, ← hK, hq, zero_add]
  exact Nat.beq_refl _
end SigmaFifteen.Num
