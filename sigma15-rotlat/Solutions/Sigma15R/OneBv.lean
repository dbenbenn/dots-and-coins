import Solutions.Sigma15R.OneAsmC
import Solutions.Sigma15R.OneCoreB
/-! # The function of the products on an interval of directions: real inequalities

`dens_B`: the density at a place `u` of the interval from upper bounds `q` of `s²` at the eight vertices; `int_B`: its integral over the interval. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open MeasureTheory SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen I64

/-! ### The integers -/
theorem bpos_ok (s : I64 4398046511104) (b : I64 2199023255552) : 0 ≤ (bpos s b).z ∧ s.z - b.z ≤ 4096 * (bpos s b).z := by
  unfold bpos; split_ifs with h
  · have h' := (le_iff _ _).1 h
    have := up12_le (sub s b) 1610612737 (by decide) (by decide)
    rw [z_sub] at this
    exact ⟨by omega, this⟩
  · have h' : ¬ b.z ≤ s.z := fun k => h ((le_iff _ _).2 k)
    have e : (c 0 1610612737 (by decide)).z = 0 := rfl
    rw [e]; omega
theorem yB_z (s : I64 4398046511104) (b0 b1 b2 : I64 2199023255552) : (yB s b0 b1 b2).z = 172 * (bpos s b0).z + 1561 * (bpos s b1).z + 22087 * (bpos s b2).z := by
  unfold yB; rw [z_wk, z_add, z_add, z_mul, z_mul, z_mul]; rfl
theorem trB_z (n : Nd) (x y : I64 38364795395340) : (trB n x y).z = (x.z + y.z) * n.pw.z := by
  unfold trB; rw [z_wk, z_mul, z_add]
theorem sq_z (q : I64 2097152) : (sq q).z = q.z * q.z := by unfold sq; rw [z_wk, z_mul]

/-! ### The density at a place -/
theorem ev8_nonneg {q : Q8 ℝ} (h : (Q8.ends 0 0).le q) {s1 s2 u : ℝ} (hp : I3 s1 s2 u) : 0 ≤ ev8 q s1 s2 u := ge_ev8 h hp

/-- the values `f (q, end)` at the vertices -/
def Q8.map2 {β γ δ : Type} (f : β → γ → δ) (q : Q8 β) (e0 e1 : γ) : Q8 δ := ⟨f q.a0 e0, f q.b0 e0, f q.c0 e0, f q.d0 e0, f q.a1 e1, f q.b1 e1, f q.c1 e1, f q.d1 e1⟩

/-- the chord below `b / w` -/
theorem b1_chord {n : Nd} (hn : NdOK n) {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) {l : ℕ} {B0 B1 : ℝ} (h0 : B0 / 2 ^ 40 ≤ b1 (1 + 3 * ((n.j0.z : ℝ) / 3072) ^ 2) l) (h1 : B1 / 2 ^ 40 ≤ b1 (1 + 3 * ((n.j1.z : ℝ) / 3072) ^ 2) l) :
    lin B0 B1 u / 2 ^ 40 ≤ b1 (1 + 3 * tAt n u ^ 2) l := by
  have a : (0 : ℝ) ≤ n.j0.z := by exact_mod_cast hn.j0
  have b : (n.j0.z : ℝ) ≤ n.j1.z := by exact_mod_cast hn.j01.le
  have d : (n.j1.z : ℝ) ≤ 1024 := by exact_mod_cast hn.j1
  have ch := inv_chord (t0 := (n.j0.z : ℝ) / 3072) (t1 := (n.j1.z : ℝ) / 3072) (by positivity) (by linarith) (by linarith) u0 u1
  rw [show (n.j0.z : ℝ) / 3072 + u * ((n.j1.z : ℝ) / 3072 - (n.j0.z : ℝ) / 3072) = tAt n u by unfold tAt; ring] at ch
  have L : (0 : ℝ) ≤ 1 + (l : ℝ) / 36 := by positivity
  have k := mul_le_mul_of_nonneg_left ch L
  have x0 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 u1); have x1 := mul_le_mul_of_nonneg_left h1 u0
  unfold b1 lin at *
  rw [div_eq_mul_inv (1 + (l : ℝ) / 36)] at x0 x1 ⊢
  linarith

/-- the excess over one band -/
theorem exc {n : Nd} (hn : NdOK n) {s1 s2 u : ℝ} (hp : I3 s1 s2 u) {l : ℕ} {B0 B1 : I64 2199023255552}
    (hB : (B0.z : ℝ) / 2 ^ 40 ≤ b1 (1 + 3 * ((n.j0.z : ℝ) / 3072) ^ 2) l ∧ (B1.z : ℝ) / 2 ^ 40 ≤ b1 (1 + 3 * ((n.j1.z : ℝ) / 3072) ^ 2) l) (q : Q8 (I64 4398046511104)) :
    0 ≤ ev8 (Q8.R (q.map2 bpos B0 B1)) s1 s2 u / 2 ^ 28 ∧
    ev8 q.R s1 s2 u / 2 ^ 40 - b1 (1 + 3 * tAt n u ^ 2) l ≤ ev8 (Q8.R (q.map2 bpos B0 B1)) s1 s2 u / 2 ^ 28 := by
  have k0 : ∀ v B, (0 : ℝ) ≤ (bpos v B).z := fun v B => by exact_mod_cast (bpos_ok v B).1
  have k1 : ∀ v B, (v.z : ℝ) ≤ B.z + 4096 * (bpos v B).z := fun v B => by have := (bpos_ok v B).2; exact_mod_cast (by omega : v.z ≤ B.z + 4096 * (bpos v B).z)
  constructor
  · exact div_nonneg (ev8_nonneg (q := Q8.R (q.map2 bpos B0 B1)) ⟨k0 _ _, k0 _ _, k0 _ _, k0 _ _, k0 _ _, k0 _ _, k0 _ _, k0 _ _⟩ hp) (by norm_num)
  · have m := ev8_mono (q := q.R) (q' := (Q8.map2 (fun v (B : I64 2199023255552) => (B.z : ℝ) + 4096 * (bpos v B).z) q B0 B1)) ⟨k1 _ _, k1 _ _, k1 _ _, k1 _ _, k1 _ _, k1 _ _, k1 _ _, k1 _ _⟩ hp
    have e : ev8 (Q8.map2 (fun v (B : I64 2199023255552) => (B.z : ℝ) + 4096 * (bpos v B).z) q B0 B1) s1 s2 u = lin B0.z B1.z u + 4096 * ev8 (Q8.R (q.map2 bpos B0 B1)) s1 s2 u := by
      simp only [ev8, Q8.map2, Q8.R, Q8.map, bil, lin]; ring
    rw [e] at m
    have ch := b1_chord hn hp.2.2.2.2.1 hp.2.2.2.2.2 hB.1 hB.2
    linarith

/-- the values `yB` at the vertices -/
def yQ (n : Nd) (q : Q8 (I64 4398046511104)) : Q8 (I64 38364795395340) :=
  ⟨yB q.a0 n.b00 n.b10 n.b20, yB q.b0 n.b00 n.b10 n.b20, yB q.c0 n.b00 n.b10 n.b20, yB q.d0 n.b00 n.b10 n.b20, yB q.a1 n.b01 n.b11 n.b21, yB q.b1 n.b01 n.b11 n.b21, yB q.c1 n.b01 n.b11 n.b21, yB q.d1 n.b01 n.b11 n.b21⟩
/-- the trapezoids -/
def rB (n : Nd) (q : Q8 (I64 4398046511104)) : R4 := let y := yQ n q
  ⟨trB n y.a0 y.a1, trB n y.b0 y.b1, trB n y.c0 y.c1, trB n y.d0 y.d1⟩

theorem tAt_third {n : Nd} (hn : NdOK n) {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) : 0 ≤ tAt n u ∧ tAt n u ≤ 1 / 3 := by
  obtain ⟨a, b⟩ := Geo.tAt_mem hn u0 u1
  have d : (n.j1.z : ℝ) ≤ 1024 := by exact_mod_cast hn.j1
  exact ⟨a, b.trans (by linarith)⟩

/-- **the density at the place `u`** -/
theorem dens_B {n : Nd} (hn : NdOK n) {s1 s2 u : ℝ} (hp : I3 s1 s2 u) {z : PQ} (q : Q8 (I64 4398046511104))
    (H : ∀ s, 0 < s → s < 1 → s ^ 2 ≤ b1 (1 + 3 * tAt n u ^ 2) 3 → fN z (s, s * tAt n u) = 1 → s ^ 2 ≤ ev8 q.R s1 s2 u / 2 ^ 40) :
    Gd 0 kB z (tAt n u) ≤ ev8 (yQ n q).R s1 s2 u / 2 ^ 29 := by
  obtain ⟨t0, t1⟩ := tAt_third hn hp.2.2.2.2.1 hp.2.2.2.2.2
  obtain ⟨a0, c0⟩ := exc hn hp hn.bb0 q; obtain ⟨a1, c1⟩ := exc hn hp hn.bb1 q; obtain ⟨a2, c2⟩ := exc hn hp hn.bb2 q
  have := Gd_B (x := z) t0 t1 a0 a1 a2 fun s s0 s1' hs hN => by have := H s s0 s1' hs hN; exact ⟨by linarith, by linarith, by linarith⟩
  refine this.trans (le_of_eq ?_)
  simp only [ev8, Q8.map2, Q8.R, Q8.map, bil, lin, yQ, yB_z]; push_cast; ring

/-! ### The integral -/
theorem int_affine {n : Nd} (hn : NdOK n) {G : ℝ → ℝ} (hG : IntervalIntegrable G volume 0 (1 / 3)) {A B : ℝ} (h : ∀ u, 0 ≤ u → u ≤ 1 → G (tAt n u) ≤ lin A B u) :
    ∫ t in ((n.j0.z : ℝ) / 3072)..((n.j1.z : ℝ) / 3072), G t ≤ n.pw.z / 3072 * ((A + B) / 2) := by
  have a : (0 : ℝ) ≤ n.j0.z := by exact_mod_cast hn.j0
  have b : (n.j0.z : ℝ) < n.j1.z := by exact_mod_cast hn.j01
  have d : (n.j1.z : ℝ) ≤ 1024 := by exact_mod_cast hn.j1
  have pw : (n.pw.z : ℝ) = n.j1.z - n.j0.z := by rw [hn.pw]; push_cast; ring
  set p : ℝ := (n.j0.z : ℝ) / 3072 with hp
  set q : ℝ := (n.j1.z : ℝ) / 3072 with hq
  have pq : p < q := by rw [hp, hq]; linarith
  have qp : q - p ≠ 0 := by linarith
  set m := (B - A) / (q - p) with hm
  have i1 : IntervalIntegrable G volume p q := hG.mono_set (by
    rw [Set.uIcc_of_le pq.le, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc (by positivity) (by linarith))
  have i2 : IntervalIntegrable (fun t : ℝ => A - m * p + m * t) volume p q := (by fun_prop : Continuous fun t : ℝ => A - m * p + m * t).intervalIntegrable _ _
  have mono := intervalIntegral.integral_mono_on pq.le i1 i2 fun t ht => by
    obtain ⟨u, u0, u1, rfl⟩ := tAt_surj hn ht.1 ht.2
    refine (h u u0 u1).trans (le_of_eq ?_)
    have e : tAt n u = p + u * (q - p) := by rw [hp, hq]; unfold tAt; ring
    rw [e, hm]; unfold lin; field_simp; ring
  refine mono.trans (le_of_eq ?_)
  have i3 : IntervalIntegrable (fun t : ℝ => m * t) volume p q := (by fun_prop : Continuous fun t : ℝ => m * t).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const i3, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul, pw]
  have e : (n.j1.z : ℝ) - n.j0.z = 3072 * (q - p) := by rw [hp, hq]; ring
  rw [e, hm]; field_simp; ring

/-- the corner coordinates of a point of the box -/
theorem box_st {b : Bx} (hx : b.x0.z < b.x1.z) (hy : b.y0.z < b.y1.z) {x : PQ} (h : inBx b x) :
    ∃ s1 s2, 0 ≤ s1 ∧ s1 ≤ 1 ∧ 0 ≤ s2 ∧ s2 ≤ 1 ∧ (∀ r, bilR b r x = bil s1 s2 r.va.z r.vb.z r.vc.z r.vd.z) ∧
      65536 * x.1 = b.x0.z + s1 * (b.x1.z - b.x0.z) ∧ 65536 * x.2 = b.y0.z + s2 * (b.y1.z - b.y0.z) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have px : (0 : ℝ) < (b.x1.z : ℝ) - b.x0.z := by have : (b.x0.z : ℝ) < b.x1.z := by exact_mod_cast hx
                                                  linarith
  have py : (0 : ℝ) < (b.y1.z : ℝ) - b.y0.z := by have : (b.y0.z : ℝ) < b.y1.z := by exact_mod_cast hy
                                                  linarith
  exact ⟨_, _, div_nonneg (by linarith) px.le, (div_le_one px).2 (by linarith), div_nonneg (by linarith) py.le, (div_le_one py).2 (by linarith), fun r => rfl,
    by field_simp; ring, by field_simp; ring⟩

/-- **the integral over the interval** -/
theorem int_B {n : Nd} (hn : NdOK n) {s1 s2 : ℝ} (h1 : 0 ≤ s1 ∧ s1 ≤ 1 ∧ 0 ≤ s2 ∧ s2 ≤ 1) {z : PQ} (q : Q8 (I64 4398046511104))
    (H : ∀ u, 0 ≤ u → u ≤ 1 → ∀ s, 0 < s → s < 1 → s ^ 2 ≤ b1 (1 + 3 * tAt n u ^ 2) 3 → fN z (s, s * tAt n u) = 1 → s ^ 2 ≤ ev8 q.R s1 s2 u / 2 ^ 40) :
    ∫ t in ((n.j0.z : ℝ) / 3072)..((n.j1.z : ℝ) / 3072), Gd 0 kB z t ≤ bil s1 s2 (rB n q).va.z (rB n q).vb.z (rB n q).vc.z (rB n q).vd.z / (12 * 2 ^ 38) := by
  obtain ⟨p1, p2, p3, p4⟩ := h1
  have := int_affine hn (Gd_int 0 kB z) (A := bil s1 s2 (yQ n q).a0.z (yQ n q).b0.z (yQ n q).c0.z (yQ n q).d0.z / 2 ^ 29) (B := bil s1 s2 (yQ n q).a1.z (yQ n q).b1.z (yQ n q).c1.z (yQ n q).d1.z / 2 ^ 29)
    fun u u0 u1 => (dens_B hn ⟨p1, p2, p3, p4, u0, u1⟩ q (H u u0 u1)).trans (le_of_eq (by simp only [ev8, Q8.R, Q8.map, lin]; ring))
  refine this.trans (le_of_eq ?_)
  simp only [rB, trB_z, bil]; push_cast; ring

/-! ### The two kinds of values -/
/-- without partners -/
theorem fu_ok {n : Nd} (hn : NdOK n) {s1 s2 : ℝ} (h1 : 0 ≤ s1 ∧ s1 ≤ 1 ∧ 0 ≤ s2 ∧ s2 ≤ 1) (z : PQ) {f0 f1 : I64 4398046511104} (e0 : f0.z = n.f0.z) (e1 : f1.z = n.f1.z) :
    ∫ t in ((n.j0.z : ℝ) / 3072)..((n.j1.z : ℝ) / 3072), Gd 0 kB z t ≤
      bil s1 s2 (rB n ⟨f0, f0, f0, f0, f1, f1, f1, f1⟩).va.z (rB n ⟨f0, f0, f0, f0, f1, f1, f1, f1⟩).vb.z (rB n ⟨f0, f0, f0, f0, f1, f1, f1, f1⟩).vc.z (rB n ⟨f0, f0, f0, f0, f1, f1, f1, f1⟩).vd.z / (12 * 2 ^ 38) := by
  refine int_B hn h1 _ fun u u0 u1 s s0 s1' hs _ => ?_
  have f := hn.f u u0 u1
  have e : ev8 (Q8.R ⟨f0, f0, f0, f0, f1, f1, f1, f1⟩) s1 s2 u = lin n.f0.z n.f1.z u := by
    rw [← ev8_ends _ _ s1 s2 u]; simp only [Q8.R, Q8.map, Q8.ends, e0, e1]
  rw [e]
  refine le_trans (le_min ?_ (by nlinarith)) f
  unfold b1 at hs; exact_mod_cast hs

/-- `N / a` on segments, with the signs -/
def Quo (c : PQ) (a q : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ q ∧ nsq c ≤ q * a
theorem Quo.seg {c d : PQ} {a b q r u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) (h : Quo c a q) (k : Quo d b r) :
    Quo ((1 - u) * c.1 + u * d.1, (1 - u) * c.2 + u * d.2) ((1 - u) * a + u * b) ((1 - u) * q + u * r) := by
  have := sub_nonneg.2 u1
  obtain ⟨h1, h2, h3⟩ := h; obtain ⟨k1, k2, k3⟩ := k
  exact ⟨by positivity, by positivity, quot_seg u0 u1 h1 k1 h2 k2 h3 k3⟩
theorem sq_seg {a b u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) : ((1 - u) * a + u * b) ^ 2 ≤ (1 - u) * a ^ 2 + u * b ^ 2 := by
  nlinarith [mul_nonneg (mul_nonneg u0 (sub_nonneg.2 u1)) (sq_nonneg (a - b))]
theorem ev8_sq (q : Q8 ℝ) {s1 s2 u : ℝ} (hp : I3 s1 s2 u) : ev8 q s1 s2 u ^ 2 ≤ ev8 (q.map fun v => v ^ 2) s1 s2 u := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  have b : ∀ a b c d : ℝ, bil s1 s2 a b c d ^ 2 ≤ bil s1 s2 (a ^ 2) (b ^ 2) (c ^ 2) (d ^ 2) := fun a b c d => by
    unfold bil
    refine (sq_seg p3 p4).trans ?_
    have := sub_nonneg.2 p4
    gcongr
    · exact sq_seg p1 p2
    · exact sq_seg p1 p2
  unfold ev8 lin Q8.map
  refine (sq_seg p5 p6).trans ?_
  have := sub_nonneg.2 p6
  gcongr
  · exact b _ _ _ _
  · exact b _ _ _ _

/-- **the partner `c`**, from the values `q` at the vertices -/
theorem quo8 {x0 x1 y0 y1 V1 V2 U1 U2 : ℤ} {q : Q8 ℤ}
    (v : ∀ x y A B r, (x, y, A, B, r) ∈ [(x0, y0, V1, V2, q.a0), (x1, y0, V1, V2, q.b0), (x0, y1, V1, V2, q.c0), (x1, y1, V1, V2, q.d0), (x0, y0, U1, U2, q.a1), (x1, y0, U1, U2, q.b1), (x0, y1, U1, U2, q.c1), (x1, y1, U1, U2, q.d1)] →
      1 ≤ A * x + B * y ∧ 0 ≤ r ∧ 16384 * (x * x + 3 * (y * y)) ≤ r * (A * x + B * y))
    {s1 s2 u : ℝ} (hp : I3 s1 s2 u) : 0 < aR V1 V2 U1 U2 u (cP x0 x1 y0 y1 s1 s2) ∧
      nsq (cP x0 x1 y0 y1 s1 s2) ≤ ev8 (q.map fun v : ℤ => (v : ℝ)) s1 s2 u / 2 ^ 20 * aR V1 V2 U1 U2 u (cP x0 x1 y0 y1 s1 s2) := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := id hp
  have w : ∀ x y A B r, (x, y, A, B, r) ∈ [(x0, y0, V1, V2, q.a0), (x1, y0, V1, V2, q.b0), (x0, y1, V1, V2, q.c0), (x1, y1, V1, V2, q.d0), (x0, y0, U1, U2, q.a1), (x1, y0, U1, U2, q.b1), (x0, y1, U1, U2, q.c1), (x1, y1, U1, U2, q.d1)] →
      Quo ((x : ℝ) / 65536, (y : ℝ) / 65536) (((A : ℝ) * x + B * y) / 2 ^ 26) ((r : ℝ) / 2 ^ 20) := fun x y A B r h => by
    obtain ⟨h1, h2, h3⟩ := v x y A B r h
    have h1' : (1 : ℝ) ≤ A * x + B * y := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ r := by exact_mod_cast h2
    have h3' : (16384 : ℝ) * (x * x + 3 * (y * y)) ≤ r * (A * x + B * y) := by exact_mod_cast h3
    refine ⟨by positivity, by positivity, ?_⟩
    unfold nsq; simp only
    rw [show ((x : ℝ) / 65536) ^ 2 + 3 * ((y : ℝ) / 65536) ^ 2 = 16384 * (x * x + 3 * (y * y)) / 2 ^ 46 by ring, show (r : ℝ) / 2 ^ 20 * (((A : ℝ) * x + B * y) / 2 ^ 26) = r * (A * x + B * y) / 2 ^ 46 by ring]
    exact div_le_div_of_nonneg_right h3' (by norm_num)
  have e0 := Quo.seg p3 p4 (Quo.seg p1 p2 (w x0 y0 V1 V2 q.a0 (by simp)) (w x1 y0 V1 V2 q.b0 (by simp))) (Quo.seg p1 p2 (w x0 y1 V1 V2 q.c0 (by simp)) (w x1 y1 V1 V2 q.d0 (by simp)))
  have e1 := Quo.seg p3 p4 (Quo.seg p1 p2 (w x0 y0 U1 U2 q.a1 (by simp)) (w x1 y0 U1 U2 q.b1 (by simp))) (Quo.seg p1 p2 (w x0 y1 U1 U2 q.c1 (by simp)) (w x1 y1 U1 U2 q.d1 (by simp)))
  have e := (Quo.seg p5 p6 e0 e1).2.2
  constructor
  · have g : ∀ x y A B r, (x, y, A, B, r) ∈ [(x0, y0, V1, V2, q.a0), (x1, y0, V1, V2, q.b0), (x0, y1, V1, V2, q.c0), (x1, y1, V1, V2, q.d0), (x0, y0, U1, U2, q.a1), (x1, y0, U1, U2, q.b1), (x0, y1, U1, U2, q.c1), (x1, y1, U1, U2, q.d1)] →
        (1 : ℝ) ≤ A * x + B * y := fun x y A B r h => by exact_mod_cast (v x y A B r h).1
    have k := ge_ev8 (M := 1) (q := ⟨(V1 : ℝ) * x0 + V2 * y0, V1 * x1 + V2 * y0, V1 * x0 + V2 * y1, V1 * x1 + V2 * y1, U1 * x0 + U2 * y0, U1 * x1 + U2 * y0, U1 * x0 + U2 * y1, U1 * x1 + U2 * y1⟩)
      ⟨g _ _ _ _ q.a0 (by simp), g _ _ _ _ q.b0 (by simp), g _ _ _ _ q.c0 (by simp), g _ _ _ _ q.d0 (by simp), g _ _ _ _ q.a1 (by simp), g _ _ _ _ q.b1 (by simp), g _ _ _ _ q.c1 (by simp), g _ _ _ _ q.d1 (by simp)⟩ hp
    have a : aR V1 V2 U1 U2 u (cP x0 x1 y0 y1 s1 s2) = ev8 ⟨(V1 : ℝ) * x0 + V2 * y0, V1 * x1 + V2 * y0, V1 * x0 + V2 * y1, V1 * x1 + V2 * y1, U1 * x0 + U2 * y0, U1 * x1 + U2 * y0, U1 * x0 + U2 * y1, U1 * x1 + U2 * y1⟩ s1 s2 u / 2 ^ 26 := by
      unfold aR cP ev8 lin bil; ring
    rw [a]
    exact div_pos (by linarith) (by norm_num)
  · convert e using 1
    · congr 1; unfold cP; exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
    · unfold ev8 Q8.map aR cP lin bil; ring
end SigmaFifteen.FarR.OneB
#print axioms SigmaFifteen.FarR.OneB.int_B
#print axioms SigmaFifteen.FarR.OneB.fu_ok
#print axioms SigmaFifteen.FarR.OneB.quo8
