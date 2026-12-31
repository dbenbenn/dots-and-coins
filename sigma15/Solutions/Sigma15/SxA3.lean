import Solutions.Sigma15.SxA2
/-!
# Part A: the units on arrays and accumulators
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num (cdiv adist law seg segB Tan Rts rts tw0 tw1 tch sgz nmin nmax nmax_eq nmin_eq fld h0 H0 add' sub' mul' div' mod')
open SigmaFifteen.NF (Fmt endP endOK)

variable {F : Fmt} {w : ℕ} {σ : Bool}
theorem hom_endIn (hn : 0 < F.n) (s : Bool) (x0 x1 P c h k : ℕ) : ∀ fuel i, Hom F w σ (endIn F.n F.T w (sx s σ) x0 x1 P c h k fuel i) (NF.endIn F s x0 x1 P c h k fuel i)
  | 0, _ => Hom.id
  | fuel + 1, i => (hom_endIn hn s x0 x1 P c h k fuel (i + 1)).comp (hom_inner hn s i _ _ h k)
theorem hom_crudeIn (hn : 0 < F.n) (s : Bool) (sl sh el eh t : ℕ) : ∀ fuel i, Hom F w σ (crudeIn F.n F.T w (sx s σ) sl sh el eh t fuel i) (NF.crudeIn F s sl sh el eh t fuel i)
  | 0, _ => Hom.id
  | fuel + 1, i => by
    have h := (hom_crudeIn hn s sl sh el eh t fuel (i + 1)).comp (hom_inner hn s i ((seg sl eh (F.T * (i + 1)) + seg sh el (F.T * (i + 1))) / 2) ((seg sl eh (F.T * (i + 1)) + seg sh el (F.T * (i + 1))) / 2) 0
      (max (seg sl eh (F.T * (i + 1)) - (seg sl eh (F.T * (i + 1)) + seg sh el (F.T * (i + 1))) / 2)
        (max (segB sl eh (F.T * (i + 1)) - (t - (seg sl eh (F.T * (i + 1)) + seg sh el (F.T * (i + 1))) / 2)) ((t - (seg sl eh (F.T * (i + 1)) + seg sh el (F.T * (i + 1))) / 2) - segB sh el (F.T * (i + 1))))))
    simp only [← nmax_eq] at h
    simp only [crudeIn, ← nmax_eq]
    exact h
theorem hom_gapIn (hn : 0 < F.n) (s : Bool) (s0 s1 k : ℕ) : ∀ fuel i, Hom F w σ (gapIn F.n w (sx s σ) s0 s1 k fuel i) (NF.gapIn F s s0 s1 k fuel i)
  | 0, _ => Hom.id
  | fuel + 1, i => (hom_gapIn hn s s0 s1 k fuel (i + 1)).comp (hom_inner hn s i s0 s1 0 k)
theorem hom_ite {f' g' : Array ℕ → Array ℕ} {f g : NF.Acc → NF.Acc} {p : Prop} [Decidable p] {b : Bool} (e : b = true ↔ p) (hf : Hom F w σ f' f) (hg : Hom F w σ g' g) :
    Hom F w σ (fun X => if p then f' X else g' X) (fun A => cond b (f A) (g A)) := by
  by_cases h : p
  · have hb := e.2 h; subst hb; simp only [h, if_true]; exact hf
  · have hb : b = false := by cases b <;> simp_all
    subst hb; simp only [h, if_false]; exact hg
theorem hom_tanIn (hn : 0 < F.n) (s : Bool) (t : Tan) (r : Rts) (L0 L1 kk : ℕ) : ∀ fuel i, Hom F w σ (tanIn F.n F.T w (sx s σ) t r L0 L1 kk fuel i) (NF.tanIn F s t r L0 L1 kk fuel i)
  | 0, _ => Hom.id
  | fuel + 1, i => (hom_tanIn hn s t r L0 L1 kk fuel (i + 1)).comp (hom_ite (p := t.fc ≤ F.T * (i + 1)) (b := Nat.ble t.fc (F.T * (i + 1))) (Iff.of_eq Nat.ble_eq) (hom_inner hn s i _ _ 0 _) (hom_inner hn s i _ _ 0 _))
theorem hom_ucrude (hn : 0 < F.n) (s : Bool) (sl sh el eh : ℕ) : Hom F w σ (ucrude F.n F.T w (sx s σ) sl sh el eh) (NF.ucrude F s sl sh el eh) :=
  (hom_crudeIn hn s sl sh el eh _ _ _).comp (hom_first hn s _ _ _ _)
theorem hom_utan (hn : 0 < F.n) (s : Bool) (t : Tan) : Hom F w σ (utanA F.n F.T w (sx s σ) t (rts t)) (NF.utan F s t (rts t)) :=
  hom_ite (p := (decide (1 <<< 44 ≤ t.P) && decide (t.v ≤ 4 * t.P) && decide (t.e ≤ 16 * t.P)) = true)
    (b := Nat.ble (1 <<< 44) t.P && Nat.ble t.v (4 * t.P) && Nat.ble t.e (16 * t.P)) (by simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq])
    ((hom_tanIn hn s t (rts t) _ _ _ _ _).comp (hom_first hn s _ _ _ _)) (hom_ucrude hn s _ _ _ _)
theorem hom_uend (hn : 0 < F.n) (s : Bool) {e : En} {h k : ℕ} (H : EnOK e h k) : Hom F w σ (uend F.n F.T w (sx s σ) e) (NF.uend F s h k) := by
  have E := (hom_endIn (F := F) (w := w) (σ := σ) hn s e.x0 e.x1 e.P (nmin (cdiv e.m 2) (cdiv (e.m * e.m) (12 * e.P)))
    ((nmin (cdiv e.v 2) (cdiv (e.v * e.v) (4 * e.P)) + nmin (cdiv e.m 2) (cdiv (e.m * e.m) (12 * e.P))) / 2)
    (k + (nmin (cdiv e.v 2) (cdiv (e.v * e.v) (4 * e.P)) + nmin (cdiv e.m 2) (cdiv (e.m * e.m) (12 * e.P))) -
      (nmin (cdiv e.v 2) (cdiv (e.v * e.v) (4 * e.P)) + nmin (cdiv e.m 2) (cdiv (e.m * e.m) (12 * e.P))) / 2 + 2) (e.hi / F.T - e.lo / F.T) (e.lo / F.T)).comp
    ((hom_run hn s (e.lo / F.T)).comp (hom_first hn s (e.lo / F.T) (e.x0 - e.lo / F.T * F.T) (e.x1 - e.lo / F.T * F.T) k))
  have e1 : NF.uend F s h k = fun A => NF.uendAux F s e.x0 e.x1 e.v e.P e.m k e.lo e.hi A := by
    funext A; unfold NF.uend; rw [← H.eq]
  rw [e1]
  intro X A B hX
  have := E X A B hX
  simp only [uend, ← nmin_eq, H.ek]
  exact this
theorem en_sub {a b : En} {ha ka hb kb : ℕ} (H : EnOK a ha ka) (K : EnOK b hb kb) :
    (I.sub b.t.x a.t.x).abs = adist (fld hb 41) (fld ha 41) ∧ (I.sub b.t.y a.t.y).abs = adist (fld hb 69) (fld ha 69) ∧ (I.sub b.t.z a.t.z).abs = adist (fld hb 97) (fld ha 97) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [I.abs_eq _ (by decide), I.v_sub]
  · rw [H.tx, K.tx]; simp only [adist, add', sub']; omega
  · rw [H.ty, K.ty]; simp only [adist, add', sub']; omega
  · rw [H.tz, K.tz]; simp only [adist, add', sub']; omega
/-- the allowance from the width -/
theorem en_k {a : En} {h k : ℕ} (H : EnOK a h k) (t : ℕ) : (a.hi + t - (a.lo + t)) / 2 - ((endP h 0).hi - (endP h 0).lo) / 2 = k := by
  have ok := H.ok
  have e1 : a.lo = (endP h k).lo := by rw [← H.eq]
  have e2 : a.hi = (endP h k).hi := by rw [← H.eq]
  rw [e1, e2]
  simp only [endOK, endP, Bool.and_eq_true, Nat.ble_eq, add', sub', mul', mod'] at ok ⊢
  generalize adist (fld h 41) h0 = p at *
  generalize adist (fld h 69) h0 = q at *
  generalize adist (fld h 97) h0 = v at *
  generalize h % 8192 * NF.STEP + 4096 * fld h 13 = z at *
  omega
theorem hom_ugap (hn : 0 < F.n) (s : Bool) {a b : En} {ha ka hb kb : ℕ} (H : EnOK a ha ka) (K : EnOK b hb kb) (ta tb : ℕ) :
    Hom F w σ (ugap F.n F.T w (sx s σ) a b ta tb) (NF.ugap F s ha hb (a.lo + ta) (a.hi + ta) (b.lo + tb) (b.hi + tb) ta tb) := by
  obtain ⟨d1, d2, d3⟩ := en_sub H K
  have a0 : (endP ha 0).x0 = a.x0 := by rw [show (endP ha 0).x0 = (endP ha ka).x0 from rfl, ← H.eq]
  have a1 : (endP ha 0).x1 = a.x1 := by rw [show (endP ha 0).x1 = (endP ha ka).x1 from rfl, ← H.eq]
  have b0 : (endP hb 0).x0 = b.x0 := by rw [show (endP hb 0).x0 = (endP hb kb).x0 from rfl, ← K.eq]
  have b1 : (endP hb 0).x1 = b.x1 := by rw [show (endP hb 0).x1 = (endP hb kb).x1 from rfl, ← K.eq]
  have k1 := en_k H ta
  have k2 := en_k K tb
  have E := fun s0 s1 k f i t0 t1 k' => hom_ite (F := F) (w := w) (σ := σ) (p := b.hi + tb ≤ a.lo + ta) (b := Nat.ble (b.hi + tb) (a.lo + ta)) (Iff.of_eq Nat.ble_eq) Hom.id
    ((hom_gapIn hn s s0 s1 k f i).comp (hom_first hn s i t0 t1 k'))
  intro X A B hX
  unfold NF.ugap
  simp only [ugap, d1, d2, d3, H.ek, K.ek, ← nmin_eq, ← nmax_eq]
  simp only [add', sub', mul', div', a0, a1, b0, b1, k1, k2]
  exact E _ _ _ _ _ _ _ _ X A B hX
/-- **Part A**: the units on arrays do what the units on accumulators do. -/
theorem specArr : SpecArr := fun _ hF _ _ s =>
  have hn := lt_of_lt_of_le (by norm_num) hF.n64
  ⟨hom_turn hn s, fun _ _ _ H => hom_uend hn s H, fun sl sh el eh => hom_ucrude hn s sl sh el eh, fun t => hom_utan hn s t,
    fun _ _ _ _ _ _ ta tb H K => hom_ugap hn s H K ta tb⟩
end SigmaFifteen.Sx
