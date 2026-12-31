import Solutions.Sigma15.NumSpec2
import Solutions.Sigma15.NumGood
import Solutions.Sigma15.NumTan
import Solutions.Sigma15.NumRh4
/-!
# Strings on up to 16384 tiles: definitions

The same units as in `NumS.lean`, `NumU.lean`, with two changes: the unit of positions is `STEP = 2248839616 = 2 ^ 6 · 35138119`, so that the number of tiles may be any
power of two up to `2 ^ 16`, and the accumulators are strings of integers (functions on `ℤ`), not packed residues. What does not depend on the unit is that of `NumS.lean`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF
open SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs

/-- the unit of positions: `2 π / NA` at scale `2 ^ 40`, to a relative error of `2 ^ (- 32)` -/
def STEP : ℕ := 2248839616
def TU : ℕ := NA *' STEP
def rad (x : ℝ) : ℝ := 2 * Real.pi * x / TU
/-- `n` tiles of `T` units -/
structure Fmt where
  (n T : ℕ)
structure Fmt.OK (F : Fmt) : Prop where
  n64 : 64 ≤ F.n
  n1536 : F.n ≤ 16384
  dvd : F.T * F.n = TU

/-! ### Accumulators -/
/-- First values of the tails at the two distances, tails at the grid angles inside, `dl`, `rs`, full tiles, whole turns. -/
structure Acc where
  (U0 U1 V0 V1 DL RS R : ℤ → ℤ)
  C : ℤ
def Acc.zero : Acc := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def put (F : Fmt) (c p : ℕ) : ℤ → ℤ := fun i => c * tat F.n p i
def sput (F : Fmt) (sg : Bool) (x y p : ℕ) : ℤ → ℤ := fun i => sgz sg * ((x : ℤ) - y) * tat F.n p i
/-- full tiles before the tile `p` -/
def runs (n p : ℕ) : ℤ → ℤ := fun i => ∑ j ∈ range p, tat n j i
def Acc.first (F : Fmt) (sg : Bool) (i t0 t1 k : ℕ) (A : Acc) : Acc :=
  ⟨A.U0 + sput F sg t0 0 i, A.U1 + sput F sg t1 0 i, A.V0, A.V1, A.DL, A.RS + put F k i, A.R, A.C⟩
def Acc.run (F : Fmt) (sg : Bool) (i : ℕ) (A : Acc) : Acc := ⟨A.U0, A.U1, A.V0, A.V1, A.DL, A.RS, A.R + sgz sg • runs F.n i, A.C⟩
def Acc.inner (F : Fmt) (sg : Bool) (i t0 t1 h k : ℕ) (A : Acc) : Acc :=
  ⟨A.U0, A.U1, A.V0 + sput F sg t0 h i, A.V1 + sput F sg t1 h i, A.DL + put F k i, A.RS, A.R, A.C⟩
def Acc.turn (sg : Bool) (A : Acc) : Acc := ⟨A.U0, A.U1, A.V0, A.V1, A.DL, A.RS, A.R, A.C + sgz sg⟩

/-! ### Units, as in `NumS.lean` -/
def endIn (F : Fmt) (sg : Bool) (x0 x1 P c h k : ℕ) : ℕ → ℕ → Acc → Acc
  | 0, _, A => A
  | fuel + 1, i, A => endIn F sg x0 x1 P c h k fuel (i +' 1) (A.inner F sg i (law x0 (F.T *' (i +' 1)) P +' c) (law x1 (F.T *' (i +' 1)) P +' c) h k)
def uendAux (F : Fmt) (sg : Bool) (x0 x1 v P m k lo hi : ℕ) (A : Acc) : Acc :=
  (fun c χ => (fun i0 => endIn F sg x0 x1 P c (χ /' 2) (k +' χ -' χ /' 2 +' 2) (hi /' F.T -' i0) i0
    ((A.first F sg i0 (x0 -' i0 *' F.T) (x1 -' i0 *' F.T) k).run F sg i0)) (lo /' F.T))
  (nmin (cdiv m 2) (cdiv (m *' m) (12 *' P))) (nmin (cdiv v 2) (cdiv (v *' v) (4 *' P)) +' nmin (cdiv m 2) (cdiv (m *' m) (12 *' P)))
def endP (h k : ℕ) : EndP :=
  (fun a c p q v => (fun r => ⟨a +' c -' 4096 *' fld h 97, a +' c +' 4096 *' fld h 97 -' 2 *' H0, v, nmax (nmax p q) 1, nmin p q, a +' c -' H0 -' r, a +' c -' H0 +' r⟩) (p +' q +' v +' k))
    ((h %' 8192) *' STEP) (4096 *' fld h 13) (4096 *' adist (fld h 41) h0) (4096 *' adist (fld h 69) h0) (4096 *' adist (fld h 97) h0)
def endOK (h k : ℕ) : Bool := Nat.ble (H0 +' 4096 *' (adist (fld h 41) h0 +' adist (fld h 69) h0 +' adist (fld h 97) h0) +' k) ((h %' 8192) *' STEP +' 4096 *' fld h 13) && Nat.ble 1 k
def uend (F : Fmt) (sg : Bool) (h k : ℕ) (A : Acc) : Acc := (fun e => uendAux F sg e.x0 e.x1 e.v e.P e.m k e.lo e.hi A) (endP h k)
/-- the position (in units) of the end described by the hint `h` -/
def posE (h : ℕ) (x y p : ℝ) : ℝ :=
  ((h % 8192 : ℕ) : ℝ) * STEP + 4096 * (((fld h 13 : ℝ) - h0) + ((fld h 41 : ℝ) - h0) * x + ((fld h 69 : ℝ) - h0) * y + ((fld h 97 : ℝ) - h0) * (2 * p - 1))
def crudeIn (F : Fmt) (sg : Bool) (sl sh el eh t : ℕ) : ℕ → ℕ → Acc → Acc
  | 0, _, A => A
  | fuel + 1, i, A => crudeIn F sg sl sh el eh t fuel (i +' 1)
      ((fun g => (fun U L => (fun s => A.inner F sg i s s 0 (nmax (U -' s) (nmax (segB sl eh g -' (t -' s)) ((t -' s) -' segB sh el g)))) ((U +' L) /' 2)) (seg sl eh g) (seg sh el g))
        (F.T *' (i +' 1)))
def ucrude (F : Fmt) (sg : Bool) (sl sh el eh : ℕ) (A : Acc) : Acc :=
  (fun U L => (fun t => (fun i0 => crudeIn F sg sl sh el eh t (eh /' F.T -' i0) i0 (A.first F sg i0 t t (U -' t))) (sl /' F.T)) ((U +' L) /' 2)) (eh -' sl) (el -' sh)

/-! ### Regular ends -/
def endKaux (b : Box) (C : Cell) (N sg t g V : ℕ) : ℕ := devK C.rl C.Rp (g +' errN b C N t g) (slope b C sg t V) (t >>' 18 +' 2)
def endK (tab : ℕ) (b : Box) (C : Cell) (X J N sg h : ℕ) : ℕ :=
  (fun e => endKaux b C N sg (thT h) (absG (bias (gP b C X J N (cosR e) (sinR e) (thP h)))) (bias (gV b X J (cosR e) (sinR e)))) (entry tab (h %' 8192))


/-! ### Units, as in `NumU.lean` -/
def tanT (z eg gm lc dl w : ℕ) (fc df : ℕ) (ok : Bool) : Tan :=
  (fun x y vz s6 cm W2 => (fun P0 v C2 => (fun P => (fun m => ⟨ok && Nat.ble cm (1 <<' 37), fc, df, cond (Nat.blt (lane z 10) c0) m (m +' 2 *' v), cond (Nat.blt (lane z 10) c0) (m +' 2 *' v) m,
          (13 *' c0 *' lc) /' (6 <<' 100) +' v, P, v,
          (((absSum z -' adist (lane z 0) c0 -' nmax x y -' vz) *' lc) >>' 100) +' (eg *' (lc +' dl)) <<' 12 +' (gm *' dl) <<' 12 +' W2 +' C2 +' (P -' P0) +' cm <<' 11 +' 8⟩)
        ((s6 *' lc) /' (6 <<' 100) +' W2 +' C2)) (nmax P0 (nmax (v /' 2) (1 <<' 44))))
      (((nmax x y) *' lc) >>' 100) ((vz *' lc) >>' 100) ((cm *' cm) /' 22 +' 1))
    (adist (lane z 7) c0) (adist (lane z 8) c0) (adist (lane z 10) c0) (26 *' c0 -' (6 *' lane z 0 +' 2 *' lane z 14 +' 2 *' lane z 16 +' 3 *' lane z 20))
    ((gm *' (lc +' dl)) >>' 28 +' (w *' w) >>' 39 +' 2) ((w *' w *' 65) >>' 7 +' 1)
def tanA (b : Box) (C : Cell) (a z zU zV : ℕ) : Tan :=
  (fun ek => (fun uc ur vc vr => (fun Rlo Rh eg => (fun w gm => (fun Rhi => (fun l1 l0 => (fun dl =>
        tanT z eg gm (l0 +' dl) dl w (cond (Nat.blt (rngC zV) (5 *' c0)) (a *' STEP +' (vc <<' 40) /' Rlo) (a *' STEP -' (vc <<' 40) /' Rlo))
          ((vr <<' 40) /' Rlo +' (vc <<' 40) /' Rlo -' (vc <<' 40) /' Rhi +' (w *' w *' w) /' (5 <<' 80) +' 160)
          (Nat.blt (rngC zU +' 2 *' ur <<' 28) (5 *' c0) && Nat.blt (1 <<' 27) Rlo && Nat.ble w (1 <<' 37) && Nat.ble gm (1 <<' 28) && Nat.ble ((vc <<' 40) /' Rlo) (a *' STEP)))
        ((l1 -' l0) /' 2 +' 1)) ((1 <<' 96) /' (C.rl *' Rlo) +' 1) ((1 <<' 96) /' (C.rp *' Rhi)))
      (Rh +' ((Rh *' w) >>' 40 *' w) >>' 40 +' 2)) (((vc +' vr) <<' 40) /' Rlo +' 1) (absG z +' eg))
    (uc -' ur) (uc +' ur) (errG b C 0 (absG z))) ((adist (rngC zU) (5 *' c0)) >>' 29 +' 1) (rngR zU >>' 29 +' ek) ((adist (rngC zV) (5 *' c0)) >>' 29) (rngR zV >>' 29 +' ek))
  (b.eY +' C.k0 +' 4)
def tan (tab : ℕ) (b : Box) (C : Cell) (idx a : ℕ) : Tan :=
  (fun e => (fun X J c s => tanA b C a (bias (gP0 b C X J (ptN idx) c s)) (bias (gU b X J c s)) (bias (gV b X J c s))) (ptX idx) (ptJ idx) (cosR e) (sinR e)) (entry tab a)
def tanIn (F : Fmt) (sg : Bool) (t : Tan) (r : Rts) (L0 L1 kk : ℕ) : ℕ → ℕ → Acc → Acc
  | 0, _, A => A
  | fuel + 1, i, A => tanIn F sg t r L0 L1 kk fuel (i +' 1)
      ((fun g => (fun d => (fun x0 x1 c => cond (Nat.ble t.fc g) (A.inner F sg i x0 x1 0 (t.df +' c)) (A.inner F sg i (L0 -' x0) (L1 -' x1) 0 (kk +' c)))
          (tw0 t.P r d) (tw1 t.P r d) (tch t.P t.v t.e r d)) (adist g t.fc)) (F.T *' (i +' 1)))
def utan (F : Fmt) (sg : Bool) (t : Tan) (r : Rts) (A : Acc) : Acc :=
  cond (Nat.ble (1 <<' 44) t.P && Nat.ble t.v (4 *' t.P) && Nat.ble t.e (16 *' t.P))
    ((fun L0 L1 c => (fun i0 => tanIn F sg t r L0 L1 (t.df +' c) ((t.fc +' t.df +' r.hm +' 1) /' F.T -' i0) i0 (A.first F sg i0 L0 L1 c)) ((t.fc -' t.df -' r.hm -' 1) /' F.T))
      (2 *' tw0 t.P r 0) (2 *' tw1 t.P r 0) (2 *' tch t.P t.v t.e r 0))
    (ucrude F sg (t.fc -' t.df -' r.hm -' 1) (t.fc +' t.df) (t.fc -' t.df) (t.fc +' t.df +' r.hm +' 1) A)
def gapIn (F : Fmt) (sg : Bool) (s0 s1 k : ℕ) : ℕ → ℕ → Acc → Acc
  | 0, _, A => A
  | fuel + 1, i, A => gapIn F sg s0 s1 k fuel (i +' 1) (A.inner F sg i s0 s1 0 k)
def ugap (F : Fmt) (sg : Bool) (ha hb al ah bl bh ta tb : ℕ) (A : Acc) : Acc :=
  cond (Nat.ble bh al) A
    ((fun p q v ka kb => (fun P m => (fun c => (fun χ => (fun l0 l1 => (fun t0 t1 k => (fun i0 => gapIn F sg (t0 /' 2) (t1 /' 2) (nmax t0 t1 /' 2 +' k +' 1) ((nmax ah bh) /' F.T -' i0) i0
            (A.first F sg i0 t0 t1 k)) (al /' F.T))
          (l0 -' χ /' 2) (l1 -' χ /' 2) (ka +' kb +' χ -' χ /' 2 +' (χ /' 2 -' nmin l0 l1) +' 2))
          (law ((endP hb 0).x0 +' tb) ((endP ha 0).x0 +' ta) P +' c) (law ((endP hb 0).x1 +' tb) ((endP ha 0).x1 +' ta) P +' c))
        (nmin (cdiv v 2) (cdiv (v *' v) (4 *' P)) +' c)) (nmin (cdiv m 2) (cdiv (m *' m) (12 *' P)))) (nmax (nmax p q) 1) (nmin p q))
      (4096 *' adist (fld hb 41) (fld ha 41)) (4096 *' adist (fld hb 69) (fld ha 69)) (4096 *' adist (fld hb 97) (fld ha 97))
      ((ah -' al) /' 2 -' ((endP ha 0).hi -' (endP ha 0).lo) /' 2) ((bh -' bl) /' 2 -' ((endP hb 0).hi -' (endP hb 0).lo) /' 2))

/-! ### Meaning -/
/-- the digits, in units, that the accumulators describe -/
def digZ (F : Fmt) (A : Acc) (u v : ℤ → ℤ) (i : ℤ) : ℤ := u i + v (i - 1) - v i + F.T * A.R i + F.T * A.C
structure Acc.Per (F : Fmt) (A : Acc) : Prop where
  u0 : ∀ i, A.U0 (i + F.n) = A.U0 i
  u1 : ∀ i, A.U1 (i + F.n) = A.U1 i
  v0 : ∀ i, A.V0 (i + F.n) = A.V0 i
  v1 : ∀ i, A.V1 (i + F.n) = A.V1 i
  dl : ∀ i, A.DL (i + F.n) = A.DL i
  rs : ∀ i, A.RS (i + F.n) = A.RS i
  r : ∀ i, A.R (i + F.n) = A.R i
  dl0 : ∀ i, 0 ≤ A.DL i
  rs0 : ∀ i, 0 ≤ A.RS i
/-- The accumulators describe the strings `a p`, `p ∈ [0, 1]`. (`N` counts deposits, as in `NumGood1.lean`; here it has no meaning.) -/
def Good (F : Fmt) (_N : ℕ) (A : Acc) (a : ℝ → ℤ → ℝ) : Prop :=
  A.Per F ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1,
    Dec F.n (a p) (fun i => ((1 - p) * digZ F A A.U0 A.V0 i + p * digZ F A A.U1 A.V1 i) / F.T) (fun i => A.DL i / F.T) (fun i => A.RS i / F.T)
def Acc.add (A A' : Acc) : Acc := ⟨A.U0 + A'.U0, A.U1 + A'.U1, A.V0 + A'.V0, A.V1 + A'.V1, A.DL + A'.DL, A.RS + A'.RS, A.R + A'.R, A.C + A'.C⟩
/-- `w` times, or minus `w` times the strings -/
def Acc.smul (w : ℕ) (sg : Bool) (A : Acc) : Acc :=
  ⟨(sgz sg * w) • A.U0, (sgz sg * w) • A.U1, (sgz sg * w) • A.V0, (sgz sg * w) • A.V1, (w : ℤ) • A.DL, (w : ℤ) • A.RS, (sgz sg * w) • A.R, (sgz sg * w) * A.C⟩

theorem tat_per (n p : ℕ) (i : ℤ) : tat n p (i + n) = tat n p i := by
  unfold tat
  have : (n : ℤ) ∣ i + n - p ↔ (n : ℤ) ∣ i - p := by rw [show i + (n : ℤ) - p = i - p + n by ring]; exact dvd_add_self_right
  simp only [this]
variable {F : Fmt}
theorem good_zero (_ : F.OK) : Good F 0 Acc.zero fun _ _ => 0 := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩, fun p _ => ?_⟩
  exact ⟨fun _ => 0, fun _ => 0, fun _ => rfl, fun i => by simp [digZ, Acc.zero]⟩
theorem Good.mono {N N' : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (h : Good F N A a) (_ : N ≤ N') : Good F N' A a := h
theorem Good.add {N N' : ℕ} {A A' : Acc} {a a' : ℝ → ℤ → ℝ} (h : Good F N A a) (h' : Good F N' A' a') :
    Good F (N + N') (A.add A') fun p i => a p i + a' p i := by
  obtain ⟨h, k⟩ := h
  obtain ⟨h', k'⟩ := h'
  have m : ∀ {f g : ℤ → ℤ}, (∀ i, f (i + F.n) = f i) → (∀ i, g (i + F.n) = g i) → ∀ i, (f + g) (i + F.n) = (f + g) i := fun h1 h2 i => by simp only [Pi.add_apply, h1, h2]
  refine ⟨⟨m h.u0 h'.u0, m h.u1 h'.u1, m h.v0 h'.v0, m h.v1 h'.v1, m h.dl h'.dl, m h.rs h'.rs, m h.r h'.r, fun i => add_nonneg (h.dl0 i) (h'.dl0 i), fun i => add_nonneg (h.rs0 i) (h'.rs0 i)⟩, fun p hp => ?_⟩
  convert Dec.add (k p hp) (k' p hp) using 1
  · ext i; simp only [digZ, Acc.add, Pi.add_apply]; push_cast; ring
  · ext i; simp only [Acc.add, Pi.add_apply]; push_cast; ring
  · ext i; simp only [Acc.add, Pi.add_apply]; push_cast; ring
theorem Good.smul {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (h : Good F N A a) (w : ℕ) (sg : Bool) : Good F N (A.smul w sg) fun p i => sgn sg * w * a p i := by
  obtain ⟨h, k⟩ := h
  have m : ∀ (c : ℤ) {f : ℤ → ℤ}, (∀ i, f (i + F.n) = f i) → ∀ i, (c • f) (i + F.n) = (c • f) i := fun c f h1 i => by simp only [Pi.smul_apply, h1]
  have hs : |sgn sg * (w : ℝ)| = w := by cases sg <;> simp [sgn]
  refine ⟨⟨m _ h.u0, m _ h.u1, m _ h.v0, m _ h.v1, m _ h.dl, m _ h.rs, m _ h.r, fun i => ?_, fun i => ?_⟩, fun p hp => ?_⟩
  · simp only [Acc.smul, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (by positivity) (h.dl0 i)
  · simp only [Acc.smul, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (by positivity) (h.rs0 i)
  convert (k p hp).smul (sgn sg * w) using 1
  · ext i; simp only [digZ, Acc.smul, Pi.smul_apply, smul_eq_mul]; push_cast; rw [sgz_cast]; ring
  · ext i; simp only [Acc.smul, Pi.smul_apply, smul_eq_mul, hs]; push_cast; ring
  · ext i; simp only [Acc.smul, Pi.smul_apply, smul_eq_mul, hs]; push_cast; ring
theorem Fmt.OK.tile_pos (hF : F.OK) : 0 < F.T := by
  rcases Nat.eq_zero_or_pos F.T with h | h
  · have := hF.dvd; rw [h, zero_mul] at this; norm_num [TU, NA, STEP] at this
  · exact h
theorem Good.turn (hF : F.OK) {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (h : Good F N A a) (sg : Bool) :
    Good F (N + 1) (A.turn sg) fun p i => a p i + sgn sg := by
  have hT : (F.T : ℝ) ≠ 0 := by have := hF.tile_pos; positivity
  have h1 : Good F 1 (Acc.zero.turn sg) fun _ _ => sgn sg := by
    refine ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩, fun p _ => ?_⟩
    refine ⟨fun _ => 0, fun _ => 0, fun _ => rfl, fun i => ?_⟩
    simp [digZ, Acc.zero, Acc.turn, sgz_cast]; field_simp; ring
  have h2 := h.add h1
  have e : A.add (Acc.zero.turn sg) = A.turn sg := by simp [Acc.add, Acc.zero, Acc.turn]
  rwa [e] at h2
end SigmaFifteen.NF
