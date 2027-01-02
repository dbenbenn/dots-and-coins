import Solutions.Sigma14.PartG4
import Solutions.Sigma14.PartG0
/-!
# The machine over the directions
-/
set_option autoImplicit false
namespace SigmaFourteen.PartG
open MeasureTheory Set PartC1 PartC2 Check PartD

noncomputable section
set_option maxRecDepth 20000

variable {x0 w1 w2 : PQ} {V1 V2 : ℕ} {cs : List Cp} {c : Cp} {b : Bp} {s1 s2 r1 r2 z1 z2 h a0 a1 a2 : ℕ} {k : K3}

lemma cnd_ind {P : ℕ → Prop} {c : Bool} {a b : ℕ} (h1 : P a) (h2 : P b) : P (cnd c a b) := by rw [cnd_eq]; split_ifs <;> assumption
lemma cnd_ind' {P : ℕ → Prop} {c : Bool} {a b : ℕ} (h1 : c = true → P a) (h2 : P b) : P (cnd c a b) := by
  rw [cnd_eq]; split_ifs with h
  · exact h1 h
  · exact h2

lemma mem_snoc {l : List Cp} {c d : Cp} : d ∈ snoc l c ↔ d ∈ c :: l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have : snoc (e :: l) c = e :: snoc l c := rfl
    rw [this, List.mem_cons, ih]; simp only [List.mem_cons]; tauto

lemma mem_rotl {cs : List Cp} {d : Cp} : d ∈ rotl cs ↔ d ∈ cs := by
  cases cs with
  | nil => rfl
  | cons c l => exact mem_snoc

/-- all positions of the box have the same list -/
def LL (x0 w1 w2 : PQ) (V1 V2 : ℕ) (cs : List Cp) : Prop := ∀ s t : ℝ, |s| + |t| ≤ 1 → Lst (pt x0 w1 w2 s t) (vr V1) (vr V2) cs

lemma LL.cone {W1 W2 : ℕ} (h : LL x0 w1 w2 V1 V2 cs) (h1 : V1 ≤ W1) (h2 : W2 ≤ V2) : LL x0 w1 w2 W1 W2 cs := fun s t hst =>
  (h s t hst).cone (by unfold vr; gcongr) (by unfold vr; gcongr)

/-- the machine `ih` is sound on every cell of directions -/
def Snd (x0 w1 w2 : PQ) (ih : Tv) : Prop := ∀ (cs : List Cp) (V1 V2 h a0 a1 a2 : ℕ) (k : K3), V1 < V2 → V2 ≤ 512 → LL x0 w1 w2 V1 V2 cs →
  Res x0 w1 w2 V1 V2 (ih cs (cellVc V1 V2) h a0 a1 a2 k) k a0 a1 a2

lemma tV_eq (ih : Tv) (cs : List Cp) (h a0 a1 a2 : ℕ) (k : K3) (V1 V2 Vm : ℕ) : tV ih cs h a0 a1 a2 k V1 V2 (sv V1) (sv V2) (rv V1) (rv V2) Vm =
    cnd (and2 (Nat.blt V1 Vm) (Nat.blt Vm V2)) (ih cs (cellVc V1 Vm) h a0 a1 a2 (fun h' b0 b1 b2 => ih cs (cellVc Vm V2) h' b0 b1 b2 k)) BIG := rfl

lemma tV_sound {ih : Tv} (IH : Snd x0 w1 w2 ih) (h2 : V2 ≤ 512) (hl : LL x0 w1 w2 V1 V2 cs) (Vm : ℕ) :
    Res x0 w1 w2 V1 V2 (tV ih cs h a0 a1 a2 k V1 V2 (sv V1) (sv V2) (rv V1) (rv V2) Vm) k a0 a1 a2 := by
  rw [tV_eq]
  refine cnd_ind' (P := fun R => Res x0 w1 w2 V1 V2 R k a0 a1 a2) (fun hh => ?_) (.inl rfl)
  obtain ⟨m1, m2⟩ := and2_iff.1 hh
  have m1 : V1 < Vm := Nat.le_of_ble_eq_true m1
  have m2 : Vm < V2 := Nat.le_of_ble_eq_true m2
  rcases IH cs V1 Vm h a0 a1 a2 (fun h' b0 b1 b2 => ih cs (cellVc Vm V2) h' b0 b1 b2 k) m1 (m2.le.trans h2) (hl.cone le_rfl m2.le) with e | ⟨h', b0, b1, b2, f0, f1, f2, e, L, e0, e1, e2⟩
  · exact .inl e
  rw [e]
  rcases IH cs Vm V2 h' b0 b1 b2 k m2 h2 (hl.cone m1.le le_rfl) with e' | ⟨h'', d0, d1, d2, g0, g1, g2, e', L', e0', e1', e2'⟩
  · exact .inl e'
  refine .inr ⟨h'', d0, d1, d2, f0 + g0, f1 + g1, f2 + g2, e', fun s t hst => ?_, ?_, ?_, ?_⟩
  · have a := L s t hst
    have b := L' s t hst
    have c := mul_le_mul_of_nonneg_right (show SK (vr V1) (vr V2) (pt x0 w1 w2 s t) ≤ SK (vr V1) (vr Vm) (pt x0 w1 w2 s t) + SK (vr Vm) (vr V2) (pt x0 w1 w2 s t) from split_le _ (volume_KSet_ne _)) (by positivity : (0 : ℝ) ≤ 3072 * 2 ^ 80)
    unfold af at *; linarith
  all_goals
    rw [abs_le] at *
    constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e0'.1, e0'.2, e1'.1, e1'.2, e2'.1, e2'.2]

lemma ts_sound {ih : Tv} (IH : Snd x0 w1 w2 ih) (hB : BOK b x0 w1 w2) (h1 : V1 < V2) (h2 : V2 ≤ 512) (hl : LL x0 w1 w2 V1 V2 cs) (t : ℕ)
    (hv : VOK V1 V2 (sv V1) (sv V2) (rv V1) (rv V2) z1 z2) :
    Res x0 w1 w2 V1 V2 (ts b ih cs (cellVc V1 V2) h a0 a1 a2 k V1 V2 (sv V1) (sv V2) (rv V1) (rv V2) z1 z2 t) k a0 a1 a2 := by
  have big : Res x0 w1 w2 V1 V2 BIG k a0 a1 a2 := .inl rfl
  unfold ts
  refine cnd_ind (P := fun R => Res x0 w1 w2 V1 V2 R k a0 a1 a2) (cnd_ind (P := fun R => Res x0 w1 w2 V1 V2 R k a0 a1 a2) (cnd_ind (P := fun R => Res x0 w1 w2 V1 V2 R k a0 a1 a2) ?_ ?_)
    (cnd_ind (P := fun R => Res x0 w1 w2 V1 V2 R k a0 a1 a2) ?_ ?_))
    (cnd_ind (P := fun R => Res x0 w1 w2 V1 V2 R k a0 a1 a2) (cnd_ind (P := fun R => Res x0 w1 w2 V1 V2 R k a0 a1 a2) ?_ ?_) (cnd_ind (P := fun R => Res x0 w1 w2 V1 V2 R k a0 a1 a2) ?_ ?_))
  · cases cs with
    | nil => exact big
    | cons c l =>
      refine cnd_ind' (P := fun R => Res x0 w1 w2 V1 V2 R k a0 a1 a2) (fun hh => ?_) big
      obtain ⟨m1, m2⟩ := and2_iff.1 hh
      exact leaf0 hv hB hl (.head _) m1 m2
  · exact leaf1 hv hB hl
  · cases cs with
    | nil => exact big
    | cons c l => exact leaf2 hv hB hl (.head _)
  · cases cs with
    | nil => exact big
    | cons c l => cases l with
      | nil => exact leaf3 hv hB hl
      | cons d l => exact big
  · cases cs with
    | nil => exact big
    | cons c l =>
      refine cnd_ind' (P := fun R => Res x0 w1 w2 V1 V2 R k a0 a1 a2) (fun hh => ?_) big
      obtain ⟨m1, m2⟩ := and2_iff.1 hh
      exact IH l V1 V2 h a0 a1 a2 k h1 h2 fun s t hst => (hl s t hst).drop (vr_lt h1) hv.hz (fr_real hB m1 hst) (fr_real hB m2 hst)
  · exact tV_sound IH h2 hl _
  · exact leaf6 hv hl
  · exact IH (rotl cs) V1 V2 h a0 a1 a2 k h1 h2 fun s t hst => (hl s t hst).perm fun _ => mem_rotl

lemma tv_succ (b : Bp) (n : ℕ) (cs : List Cp) (V1 V2 s1 s2 r1 r2 z1 z2 h a0 a1 a2 : ℕ) (k : K3) : tv b (n + 1) cs ⟨V1, V2, s1, s2, r1, r2, z1, z2⟩ h a0 a1 a2 k =
    ts b (tv b n) cs ⟨V1, V2, s1, s2, r1, r2, z1, z2⟩ (Nat.shiftRight h 3) a0 a1 a2 k V1 V2 s1 s2 r1 r2 z1 z2 (Nat.land h 7) := rfl

theorem tv_sound (hB : BOK b x0 w1 w2) : ∀ n, Snd x0 w1 w2 (tv b n)
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ => .inl rfl
  | n + 1 => fun cs V1 V2 h a0 a1 a2 k h1 h2 hl => by
    obtain ⟨z1, z2, e, hv⟩ := cellVc_ok h1 h2
    have := ts_sound (h := Nat.shiftRight h 3) (a0 := a0) (a1 := a1) (a2 := a2) (k := k) (tv_sound hB n) hB h1 h2 hl (Nat.land h 7) hv
    rw [e] at this ⊢
    rw [tv_succ]; exact this

end
end SigmaFourteen.PartG
