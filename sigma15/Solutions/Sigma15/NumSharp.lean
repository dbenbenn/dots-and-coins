import Solutions.Sigma15.NumSharpS
import Solutions.Sigma15.NumMix
/-!
# The integer checker: the error of a mixture, lane by lane
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

theorem Pk.cel16 {F : Fmt} (hF : F.OK) {a M : ℕ} {x : ℤ → ℕ} (h : Pk F a x M) (hM : M + 65535 < 2 ^ 127) : Pk F (Num.cel16 F a) (fun i => (x i + 65535) / 2 ^ 16) ((M + 65535) / 2 ^ 16) :=
  (h.add (Pk.const hF 65535)).shr16 hF hM

theorem mixC_spec {F : Fmt} (hF : F.OK) (L : List (ℕ × S4)) (d : ℕ → ℝ → ℤ → ℝ) (hL : ∀ j (hj : j < L.length), (L[j]).2.Spec F (d j)) (hw : (L.map Prod.fst).sum ≤ 2 ^ 16)
    (h4 : s4OK F (S4.mixC F (L.foldr (fun x t => S4.addw x.1 x.2 t) S4.zero)) = true) :
    (S4.mixC F (L.foldr (fun x t => S4.addw x.1 x.2 t) S4.zero)).Spec F fun p i => ∑ j : Fin L.length, ((L[j]).1 : ℝ) / 2 ^ 16 * d j p i := by
  obtain ⟨x0, x1, dl, r, h⟩ := ws_sum hF L d hL
  set t := L.foldr (fun x t => S4.addw x.1 x.2 t) S4.zero
  set W := (L.map Prod.fst).sum
  have hT := hF.T_le
  have hTp := hF.T_pos
  have hTr : (0 : ℝ) < F.T := by exact_mod_cast hTp
  have k1 : W * F.T ≤ 2 ^ 16 * F.T := Nat.mul_le_mul hw le_rfl
  have k1' : W * F.T + 65535 < 2 ^ 127 := (Nat.add_le_add_right (Nat.mul_le_mul hw hT) _).trans_lt (by norm_num)
  have k2 : W * 2 ^ 48 ≤ 2 ^ 16 * 2 ^ 48 := Nat.mul_le_mul hw le_rfl
  have k2' : W * 2 ^ 48 + 65535 < 2 ^ 127 := (Nat.add_le_add_right k2 _).trans_lt (by norm_num)
  have p0 := h.m0.shr16 hF (by omega)
  have p1 := h.m1.shr16 hF (by omega)
  have fc : ∀ x : ℕ, x / 2 ^ 16 ≤ (x + 65535) / 2 ^ 16 := fun x => by omega
  have pd := h.dl.cel16 hF k2'
  have c0 := (h.m0.cel16 hF k1').sub p0 fun i => fc _
  have c1 := (h.m1.cel16 hF k1').sub p1 fun i => fc _
  have pr := ((h.rs.cel16 hF k2').add c0).add c1
  have q0 : ∀ i, x0 i / 2 ^ 16 ≤ F.T := fun i => Nat.div_le_of_le_mul ((h.m0.le i).trans k1)
  have q1 : ∀ i, x1 i / 2 ^ 16 ≤ F.T := fun i => Nat.div_le_of_le_mul ((h.m1.le i).trans k1)
  have key : WS F 4 (S4.mixC F t) (fun p i => ∑ j : Fin L.length, ((L[j]).1 : ℝ) / 2 ^ 16 * d j p i) (fun i => x0 i / 2 ^ 16) (fun i => x1 i / 2 ^ 16) (fun i => (dl i + 65535) / 2 ^ 16)
      (fun i => (r i + 65535) / 2 ^ 16 + ((x0 i + 65535) / 2 ^ 16 - x0 i / 2 ^ 16) + ((x1 i + 65535) / 2 ^ 16 - x1 i / 2 ^ 16)) := by
    refine ⟨p0.imp fun i => (q0 i).trans (by omega), p1.imp fun i => (q1 i).trans (by omega), pd.imp fun i => ?_, pr.imp fun i => ?_, fun p hp => ?_⟩
    · have := h.dl.le i; omega
    · have := h.rs.le i; omega
    obtain ⟨E, ρ, pE, hE⟩ := h.dec p hp
    have fl : ∀ m : ℕ, ((m / 2 ^ 16 : ℕ) : ℝ) ≤ (m : ℝ) / 2 ^ 16 ∧ (m : ℝ) / 2 ^ 16 ≤ (((m + 65535) / 2 ^ 16 : ℕ) : ℝ) := fun m => by
      have p16 : ((2 ^ 16 : ℕ) : ℝ) = 2 ^ 16 := by norm_num
      constructor
      · rw [le_div_iff₀ (by positivity)]; rw [← p16, ← Nat.cast_mul, Nat.cast_le]; exact Nat.div_mul_le_self _ _
      · rw [div_le_iff₀ (by positivity)]; rw [← p16, ← Nat.cast_mul, Nat.cast_le]; omega
    have es : ∀ i, ∑ j : Fin L.length, ((L[j]).1 : ℝ) / 2 ^ 16 * d j p i = (∑ j : Fin L.length, ((L[j]).1 : ℝ) * d j p i) / 2 ^ 16 := fun i => by
      rw [sum_div]; exact sum_congr rfl fun j _ => by ring
    refine ⟨fun i => E i / 2 ^ 16, fun i => (∑ j : Fin L.length, ((L[j]).1 : ℝ) / 2 ^ 16 * d j p i) -
        ((1 - p) * (((x0 i / 2 ^ 16 : ℕ) : ℝ) / F.T) + p * (((x1 i / 2 ^ 16 : ℕ) : ℝ) / F.T)) - (E i / 2 ^ 16 - E (i - 1) / 2 ^ 16),
      fun i => by simp only [pE], fun i => ⟨by ring, ?_, ?_⟩⟩
    · rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 16 by norm_num)]
      refine (div_le_div_of_nonneg_right (hE i).2.1 (by norm_num)).trans ?_
      rw [div_right_comm]; exact div_le_div_of_nonneg_right (fl _).2 hTr.le
    · have a0 := (hE i).1
      dsimp only at a0 ⊢
      rw [es, a0]
      have a3 := (hE i).2.2
      dsimp only at a3
      have u0 := div_le_div_of_nonneg_right (fl (x0 i)).1 hTr.le
      have u0' := div_le_div_of_nonneg_right (fl (x0 i)).2 hTr.le
      have u1 := div_le_div_of_nonneg_right (fl (x1 i)).1 hTr.le
      have u1' := div_le_div_of_nonneg_right (fl (x1 i)).2 hTr.le
      have ur := div_le_div_of_nonneg_right (fl (r i)).2 hTr.le
      rw [div_right_comm] at u0 u0' u1 u1' ur
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (fc _), Nat.cast_sub (fc _)]
      refine le_trans ?_ (le_of_eq (show (((r i + 65535) / 2 ^ 16 : ℕ) : ℝ) / F.T + ((((x0 i + 65535) / 2 ^ 16 : ℕ) : ℝ) / F.T - ((x0 i / 2 ^ 16 : ℕ) : ℝ) / F.T) +
        ((((x1 i + 65535) / 2 ^ 16 : ℕ) : ℝ) / F.T - ((x1 i / 2 ^ 16 : ℕ) : ℝ) / F.T) = _ by ring))
      generalize ((x0 i / 2 ^ 16 : ℕ) : ℝ) / F.T = y0 at *
      generalize ((x1 i / 2 ^ 16 : ℕ) : ℝ) / F.T = y1 at *
      generalize (((x0 i + 65535) / 2 ^ 16 : ℕ) : ℝ) / F.T = z0 at *
      generalize (((x1 i + 65535) / 2 ^ 16 : ℕ) : ℝ) / F.T = z1 at *
      generalize (((r i + 65535) / 2 ^ 16 : ℕ) : ℝ) / F.T = yr at *
      generalize (x0 i : ℝ) / F.T = X0 at *
      generalize (x1 i : ℝ) / F.T = X1 at *
      generalize (r i : ℝ) / F.T = Xr at *
      have hp0 := hp.1
      have hp1 := sub_nonneg.2 hp.2
      have m0 := mul_nonneg hp1 (sub_nonneg.2 u0)
      have m1 := mul_nonneg hp0 (sub_nonneg.2 u1)
      have m0' := mul_nonneg hp1 (sub_nonneg.2 u0')
      have m1' := mul_nonneg hp0 (sub_nonneg.2 u1')
      have n0 := mul_nonneg hp0 (sub_nonneg.2 (u0.trans u0'))
      have n1 := mul_nonneg hp1 (sub_nonneg.2 (u1.trans u1'))
      clear fl es k1 k1' k2 k2' pr c0 c1 pd p0 p1 hT hw q0 q1 fc h4
      rw [abs_le] at a3 ⊢
      constructor <;> nlinarith
  exact key.spec hF (by norm_num) q0 q1 h4

theorem sharp_spec {F : Fmt} (hF : F.OK) {s : S4} {A a : ℝ → ℤ → ℝ} (h : s.Spec F A) {e et : ℕ} (he : e ≤ 2 ^ 46) (het : et ≤ 2 ^ 40)
    (h1 : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i, |a p i - A p i| ≤ e / F.T) (h2 : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i, |a p i - A p i| ≤ et / 2 ^ 30 * A p i)
    (h3 : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i, |a p i - A p i| ≤ et / 2 ^ 30 * (1 - A p i)) (h4 : s4OK F (s.sharp F e et) = true) : (s.sharp F e et).Spec F a := by
  obtain ⟨x0, x1, d, r, w⟩ := h.ws hF
  have hT := hF.T_le
  have hTp := hF.T_pos
  have hTr : (0 : ℝ) < F.T := by exact_mod_cast hTp
  have m0 := w.m0; have m1 := w.m1; have pd := w.dl; have pr := w.rs
  rw [one_mul] at m0 m1 pd pr
  have T127 : F.T < 2 ^ 127 := hT.trans_lt (by norm_num)
  have psp := (pd.add (pd.rotD hF (by norm_num))).add pr
  have pt := Pk.const hF F.T
  have phi := (m0.max hF m1 T127 T127).add psp
  have plo := ((pt.sub m0 m0.le).max hF (pt.sub m1 m1.le) T127 T127).add psp
  have b1 : max F.T F.T + (2 ^ 48 + 2 ^ 48 + 2 ^ 48) < 2 ^ 50 := by rw [max_self]; omega
  have px := (phi.min hF plo (b1.trans (by norm_num)) (b1.trans (by norm_num))).smul (4 * et)
  have b2 : 4 * et * min (max F.T F.T + (2 ^ 48 + 2 ^ 48 + 2 ^ 48)) (max F.T F.T + (2 ^ 48 + 2 ^ 48 + 2 ^ 48)) < 2 ^ 100 := by
    rw [min_self]; exact (Nat.mul_le_mul (Nat.mul_le_mul_left 4 het) b1.le).trans_lt (by norm_num)
  have b4 : (4 * et * min (max F.T F.T + (2 ^ 48 + 2 ^ 48 + 2 ^ 48)) (max F.T F.T + (2 ^ 48 + 2 ^ 48 + 2 ^ 48)) + 65535) / 2 ^ 16 + 65535 < 2 ^ 127 :=
    (Nat.add_le_add_right (Nat.div_le_self _ _) _).trans_lt ((Nat.add_lt_add_right (Nat.add_lt_add_right b2 _) _).trans (by norm_num))
  have py := (px.cel16 hF ((Nat.add_lt_add_right b2 _).trans (by norm_num))).cel16 hF b4
  have b3 := (Nat.div_le_self _ (2 ^ 16)).trans_lt b4
  have pz := pr.add ((Pk.const hF e).min hF py (lt_of_le_of_lt he (by norm_num)) b3)
  set y : ℤ → ℕ := fun i => ((4 * et * min (max (x0 i) (x1 i) + (d i + d (i - 1) + r i)) (max (F.T - x0 i) (F.T - x1 i) + (d i + d (i - 1) + r i)) + 65535) / 2 ^ 16 + 65535) / 2 ^ 16 with hy
  have key : WS F 2 (s.sharp F e et) a x0 x1 d (fun i => r i + min e (y i)) := by
    refine ⟨m0.imp fun i => (m0.le i).trans (by omega), m1.imp fun i => (m1.le i).trans (by omega), pd.imp fun i => (pd.le i).trans (by omega), ?_, fun p hp => ?_⟩
    · have q : (s.sharp F e et).rs = s.rs + fmin F (e * F.J) (Num.cel16 F (Num.cel16 F (4 * et * fmin F (fmax F s.m0 s.m1 + (s.dl + Num.rotD F s.dl + s.rs)) (fmax F (F.T * F.J - s.m0) (F.T * F.J - s.m1) + (s.dl + Num.rotD F s.dl + s.rs))))) := by
        simp only [S4.sharp, add', mul', sub', one_mul]
      rw [q]
      exact pz.imp fun i => by have := pr.le i; have := min_le_left e (y i); omega
    obtain ⟨E, ρ, pE, hE⟩ := w.dec p hp
    refine ⟨E, fun i => ρ i + (a p i - A p i), pE, fun i => ⟨by have := (hE i).1; dsimp only at this ⊢; rw [← sub_eq_iff_eq_add'] at *; linarith, (hE i).2.1, ?_⟩⟩
    refine (abs_add_le _ _).trans ?_
    have a3 := (hE i).2.2
    dsimp only at a3 ⊢
    push_cast
    rw [add_div]
    refine add_le_add a3 ?_
    rw [← min_div_div_right hTr.le]
    refine le_min (h1 p hp i) ?_
    have e0 := (hE i).1
    have eE := abs_le.1 (hE i).2.1
    have eE' := abs_le.1 (hE (i - 1)).2.1
    have er := abs_le.1 a3
    dsimp only at e0 eE eE'
    have ub : ∀ x : ℕ, (x : ℝ) / 2 ^ 32 ≤ ((((x + 65535) / 2 ^ 16 + 65535) / 2 ^ 16 : ℕ) : ℝ) := fun x => by
      rw [div_le_iff₀ (by positivity)]
      have h' : x ≤ ((x + 65535) / 2 ^ 16 + 65535) / 2 ^ 16 * 2 ^ 32 := by omega
      exact_mod_cast h'
    refine le_trans ?_ (div_le_div_of_nonneg_right (ub _) hTr.le)
    have hp0 := hp.1
    have hp1 := sub_nonneg.2 hp.2
    -- the digit, from above and from below
    have g : ∀ u v : ℝ, ∀ z : ℝ, u ≤ z → v ≤ z → (1 - p) * u + p * v ≤ z := fun u v z hu hv => by nlinarith
    have up : A p i ≤ ((max (x0 i) (x1 i) + (d i + d (i - 1) + r i) : ℕ) : ℝ) / F.T := by
      push_cast; rw [add_div, add_div, add_div]
      have := g ((x0 i : ℝ) / F.T) (x1 i / F.T) (max (x0 i : ℝ) (x1 i) / F.T) (div_le_div_of_nonneg_right (le_max_left _ _) hTr.le) (div_le_div_of_nonneg_right (le_max_right _ _) hTr.le)
      linarith [eE.2, eE'.1, er.2]
    have lo : 1 - A p i ≤ ((max (F.T - x0 i) (F.T - x1 i) + (d i + d (i - 1) + r i) : ℕ) : ℝ) / F.T := by
      push_cast [Nat.cast_sub (m0.le i), Nat.cast_sub (m1.le i)]; rw [add_div, add_div, add_div]
      have := g ((F.T - x0 i : ℝ) / F.T) ((F.T - x1 i) / F.T) (max (F.T - x0 i : ℝ) (F.T - x1 i) / F.T) (div_le_div_of_nonneg_right (le_max_left _ _) hTr.le) (div_le_div_of_nonneg_right (le_max_right _ _) hTr.le)
      rw [sub_div, sub_div, div_self hTr.ne'] at this
      linarith [eE.1, eE'.2, er.1]
    push_cast [-Nat.cast_add, -Nat.cast_max] at up lo ⊢
    have c0 : (0 : ℝ) ≤ et / 2 ^ 30 := by positivity
    have q1 := (h2 p hp i).trans (mul_le_mul_of_nonneg_left up c0)
    have q2 := (h3 p hp i).trans (mul_le_mul_of_nonneg_left lo c0)
    rcases le_total (max (x0 i) (x1 i) + (d i + d (i - 1) + r i)) (max (F.T - x0 i) (F.T - x1 i) + (d i + d (i - 1) + r i)) with hh | hh
    · rw [min_eq_left (by exact_mod_cast hh)]; refine q1.trans (le_of_eq ?_); ring
    · rw [min_eq_right (by exact_mod_cast hh)]; refine q2.trans (le_of_eq ?_); ring
  exact key.spec hF (by norm_num) m0.le m1.le h4
end SigmaFifteen.Num
