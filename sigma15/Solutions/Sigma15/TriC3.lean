import Solutions.Sigma15.TriC2
/-! # Thin triangles: the bound of a box -/
set_option autoImplicit false
namespace SigmaFifteen.Tri
open Real SigmaFourteen

/-- the interpolated row -/
def Dat.rv (D : Dat) (I J : Iv) (e e' t : ℕ) : ℕ :=
  (4096 - I.a e) * (4096 - J.a e') * (D.F[pid I.i J.i]!)[t]! + (4096 - I.a e) * J.a e' * (D.F[pid I.i (J.i + 1)]!)[t]! +
      I.a e * (4096 - J.a e') * (D.F[pid (I.i + 1) J.i]!)[t]! + I.a e * J.a e' * (D.F[pid (I.i + 1) (J.i + 1)]!)[t]!
theorem irow_get (D : Dat) (I J : Iv) (e e' t n : ℕ) {s : ℕ} (h : s < n) : (D.irow I J e e' t n)[s]! = D.rv I J e e' (t + s) := by
  unfold Dat.irow; dsimp only; rw [get_map _ h]; rfl
theorem conv_le (A B : Array ℕ) (n w : ℕ) : ∀ k z : ℕ, z ≤ conv A B n w k z ∧ ∀ i < k, ∀ s ≤ w, A[i]! + B[n - 1 - i + s]! ≤ conv A B n w k z
  | 0, z => ⟨le_rfl, fun i h => by omega⟩
  | k + 1, z => by
    rw [conv]
    obtain ⟨h1, h2⟩ := conv_le A B n w k (max z (A[k]! + mx B (w + 1) (n - 1 - k) 0))
    refine ⟨(le_max_left _ _).trans h1, fun i hi s hs => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact h2 i h s hs
    · subst h
      exact (Nat.add_le_add_left ((mx_le B (w + 1) (n - 1 - i) 0).2 _ (by omega) (by omega)) _).trans ((le_max_right _ _).trans h1)

/-- two interpolations at angles with a fixed sum -/
theorem mix {g h q0 q1 r0 r1 r2 M : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1) (h00 : q0 + r2 ≤ M) (h01 : q0 + r1 ≤ M) (h10 : q1 + r1 ≤ M) (h11 : q1 + r0 ≤ M) :
    (g + h ≤ 1 → (1 - h) * q0 + h * q1 + ((1 - (1 - g - h)) * r1 + (1 - g - h) * r2) ≤ M) ∧
    (1 ≤ g + h → (1 - h) * q0 + h * q1 + ((1 - (2 - g - h)) * r0 + (2 - g - h) * r1) ≤ M) := by
  constructor <;> intro k
  · have a := mul_le_mul_of_nonneg_left h00 (by linarith : 0 ≤ 1 - g - h)
    have b := mul_le_mul_of_nonneg_left h01 hg.1
    have c := mul_le_mul_of_nonneg_left h10 hh.1
    linarith
  · have a := mul_le_mul_of_nonneg_left h11 (by linarith : 0 ≤ g + h - 1)
    have b := mul_le_mul_of_nonneg_left h01 (by linarith [hh.2] : 0 ≤ 1 - h)
    have c := mul_le_mul_of_nonneg_left h10 (by linarith [hg.2] : 0 ≤ 1 - g)
    linarith

section
variable {D : Dat} {n : ℕ} {c : PartB.Cert} {C0 : ℝ} {S : ℝ → ℝ} {T : ℝ → ℝ → ℝ → ℝ} (H : D.OK n c C0 S T)
include H
theorem cor2 {I J : Iv} (hI : I.good D.m) (hJ : J.good D.m) (hji : J.i ≤ I.i) {s s' θ g : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1)
    {t0 t t1 : ℕ} (h0 : t0 ≤ t) (h1 : t < t1) (ht : t1 ≤ 1024) (hg : g ∈ Set.Icc (0 : ℝ) 1) (hθ : θ = (t + g) * st) {p q : ℝ} (ep : p = D.at I.i (I.pl s)) (eq : q = D.at J.i (J.pl s')) (hq : 0 < q) (hqp : q ≤ p) :
    2 ^ 40 * cornerF c T p q θ + 2 ^ 50 ≤ a2 (fun e e' => (1 - g) * (D.rv I J e e' t : ℝ) + g * (D.rv I J e e' (t + 1) : ℝ)) s s' + 2 ^ 24 * (D.Z I.i I.l I.j J.i J.l J.j t0 t1 : ℝ) := by
  have h := H.corner I J hI hJ hji s hs s' hs' t0 t t1 h0 h1 ht g hg (by rwa [← eq]) (by rwa [← eq, ← ep])
  rw [← ep, ← eq, show ((t : ℝ) + g) * π / 1024 = θ by rw [hθ]; unfold st; ring, D.bil_eq I J t s s', D.bil_eq I J (t + 1) s s'] at h
  have k : a2 (fun e e' => (1 - g) * (2 ^ 24 * D.bil I.i J.i t (I.pl e) (J.pl e')) + g * (2 ^ 24 * D.bil I.i J.i (t + 1) (I.pl e) (J.pl e'))) s s' ≤
      a2 (fun e e' => (1 - g) * (D.rv I J e e' t : ℝ) + g * (D.rv I J e e' (t + 1) : ℝ)) s s' := a2_mono hs hs' fun e he e' he' => by
    unfold Dat.rv
    rw [row_cast D hI hJ he he' t, row_cast D hI hJ he he' (t + 1)]
  refine le_trans ?_ (add_le_add k le_rfl)
  simp only [a2, a1] at h ⊢; linarith

theorem tbd_ok {b : Tb} (hI : b.I.good D.m) (hJ : b.J.good D.m) (hK : b.K.good D.m) (hji : b.J.i ≤ b.I.i) (hkj : b.K.i ≤ b.J.i) (hpos : 0 < D.pt b.I 0) (ht : b.t1 ≤ 512) (ht' : b.t0 < b.t1) {s t u x y z : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hx : x = D.at b.I.i (b.I.pl s)) (hy : y = D.at b.J.i (b.J.pl t)) (hz : z = D.at b.K.i (b.K.pl u)) (h0 : 0 < z) (h1 : z ≤ y) (h2 : y ≤ x) (h3 : x ≤ y + z)
    (b0 : b.t0 * st ≤ arccos (PartB.cosl x z y)) (b1 : arccos (PartB.cosl x z y) < b.t1 * st) (h : D.tbd b ≤ D.T) : Phi n c C0 S T x y z < 0 := by
  have hy0 := h0.trans_le h1
  have hx0 := hy0.trans_le h2
  obtain ⟨w, ew, w5, w01, wa0, wa1, wd0, wd1⟩ := win_ok H hI hJ hK hpos ht ht'.le hs hs' hu hx hy hz h0 h1 h2 h3 rfl rfl b0 b1
  obtain ⟨-, -, -, -, gγ, -⟩ := geom h0 h1 h2 h3 (α := arccos (PartB.cosl x y z)) rfl rfl rfl
  obtain ⟨A1, A2, A3⟩ := angle hx0 hy0 h0.le h3 (by linarith) (by linarith)
  obtain ⟨B1, B2, B3⟩ := angle hx0 h0 hy0.le (by linarith) (by linarith) (by linarith)
  obtain ⟨C1, C2, C3⟩ := angle hy0 h0 hx0.le (by linarith) (by linarith) (by linarith)
  obtain ⟨a, ha0, ha1, g, hg, eα⟩ := step_of w01 wa0 wa1
  obtain ⟨β, hb0, hb1, j, hj, eβ⟩ := step_of ht' b0 b1.le
  have P := cor2 H hI hJ hji hs hs' ha0 ha1 (by omega) hg eα hx hy hy0 h2
  have Q := cor2 H hI hK (hkj.trans hji) hs hu hb0 hb1 (by omega) hj eβ hx hz h0 (h1.trans h2)
  have sid := sid_ok H hI hJ hK hs hs' hu (by rwa [← hx]) (by rwa [← hy]) (by rwa [← hz])
  rw [← hx, ← hy, ← hz] at sid
  set G1 := cornerF c T x y (arccos (PartB.cosl x y z))
  set G2 := cornerF c T x z (arccos (PartB.cosl x z y))
  -- the third corner
  have R : ∃ (r : ℕ) (ρ : ℝ), (2 ^ 40 * cornerF c T y z (arccos (PartB.cosl y z x)) + 2 ^ 50 ≤ a2 (fun e e' => (1 - ρ) * (D.rv b.J b.K e e' r : ℝ) + ρ * (D.rv b.J b.K e e' (r + 1) : ℝ)) t u +
      2 ^ 24 * (D.Z b.J.i b.J.l b.J.j b.K.i b.K.l b.K.j (1024 - b.t1 - w.w1) (1024 - b.t0 - w.w0) : ℝ)) ∧
      ∀ (q : ℕ → ℝ) (R : ℕ → ℝ) (M : ℝ), (∀ a' : ℕ, w.w0 ≤ a' → a' ≤ w.w1 → ∀ b' : ℕ, b.t0 ≤ b' → b' ≤ b.t1 → q b' + R (1024 - a' - b') ≤ M) →
        (1 - j) * q β + j * q (β + 1) + ((1 - ρ) * R r + ρ * R (r + 1)) ≤ M := by
    have m : ∀ (q : ℕ → ℝ) (R : ℕ → ℝ) (M : ℝ), (∀ a' : ℕ, w.w0 ≤ a' → a' ≤ w.w1 → ∀ b' : ℕ, b.t0 ≤ b' → b' ≤ b.t1 → q b' + R (1024 - a' - b') ≤ M) → _ := fun q R M hM =>
      mix hg hj (hM a ha0 ha1.le β hb0 hb1.le) (r1 := R (1023 - a - β)) (by have := hM (a + 1) (by omega) (by omega) β hb0 hb1.le; rwa [show 1024 - (a + 1) - β = 1023 - a - β by omega] at this)
        (by have := hM a ha0 ha1.le (β + 1) (by omega) (by omega); rwa [show 1024 - a - (β + 1) = 1023 - a - β by omega] at this) (r0 := R (1022 - a - β)) (by have := hM (a + 1) (by omega) (by omega) (β + 1) (by omega) (by omega); rwa [show 1024 - (a + 1) - (β + 1) = 1022 - a - β by omega] at this)
    have pst : π = 1024 * st := by unfold st; ring
    rcases le_total (g + j) 1 with k | k
    · refine ⟨1023 - a - β, 1 - g - j, cor2 H hJ hK hkj hs' hu (by omega) (by omega) (by omega) ⟨by linarith, by linarith [hg.1, hj.1]⟩ ?_ hy hz h0 h1, fun q R M hM => ?_⟩
      · rw [gγ, eα, eβ, pst, Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      · have := (m q R M hM).1 k
        rwa [show 1023 - a - β + 1 = 1024 - a - β by omega]
    · refine ⟨1022 - a - β, 2 - g - j, cor2 H hJ hK hkj hs' hu (by omega) (by omega) (by omega) ⟨by linarith [hg.2, hj.2], by linarith⟩ ?_ hy hz h0 h1, fun q R M hM => ?_⟩
      · rw [gγ, eα, eβ, pst, Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      · have := (m q R M hM).2 k
        rwa [show 1022 - a - β + 1 = 1023 - a - β by omega]
  obtain ⟨r, ρ, R, mixR⟩ := R
  set G3 := cornerF c T y z (arccos (PartB.cosl y z x))
  unfold Dat.tbd at h
  rw [ew] at h
  dsimp -zeta only at h
  extract_lets N k Z A B V Sd U v rr l1 l2 at h
  have hZ : (Z : ℝ) = D.Z b.I.i b.I.l b.I.j b.J.i b.J.l b.J.j w.w0 w.w1 + D.Z b.I.i b.I.l b.I.j b.K.i b.K.l b.K.j b.t0 b.t1 +
      D.Z b.J.i b.J.l b.J.j b.K.i b.K.l b.K.j (1024 - b.t1 - w.w1) (1024 - b.t0 - w.w0) := by simp only [Z]; push_cast; ring
  have key : 2 ^ 40 * (sideF n c S x + sideF n c S y + sideF n c S z + G1 + G2 + G3) + 6 * 2 ^ 50 + 3 * 2 ^ 56 ≤ av (fun d => ((v d : ℕ) : ℝ)) s t u := by
    have vert : ∀ d : ℕ, d < 8 → ((Sd[d]! : ℕ) : ℝ) + (((1 - g) * (D.rv b.I b.J (bit d 2) (bit d 1) a : ℝ) + g * (D.rv b.I b.J (bit d 2) (bit d 1) (a + 1) : ℝ)) +
        ((1 - j) * (D.rv b.I b.K (bit d 2) (bit d 0) β : ℝ) + j * (D.rv b.I b.K (bit d 2) (bit d 0) (β + 1) : ℝ)) +
        ((1 - ρ) * (D.rv b.J b.K (bit d 1) (bit d 0) r : ℝ) + ρ * (D.rv b.J b.K (bit d 1) (bit d 0) (r + 1) : ℝ)) + 2 ^ 24 * (Z : ℝ) + 3 * 2 ^ 56) ≤ ((v d : ℕ) : ℝ) := fun d hd => by
      have e1 : v d = Sd[d]! + (Z <<< 24) + V[d >>> 1]! + conv A[2 * bit d 2 + bit d 0]! B[2 * bit d 1 + bit d 0]! N k N 0 + 216172782113783808 := by
        simp only [v, U]; rw [get_map _ hd]
      obtain ⟨i1, i2, i3⟩ := bit_idx (bit_lt d 2) (bit_lt d 0)
      obtain ⟨j1, j2, j3⟩ := bit_idx (bit_lt d 1) (bit_lt d 0)
      obtain ⟨k1, k2, k3⟩ := bit_idx (bit_lt d 2) (bit_lt d 1)
      have ds : d >>> 1 = 2 * bit d 2 + bit d 1 := by interval_cases d <;> rfl
      have eA : A[2 * bit d 2 + bit d 0]! = D.irow b.I b.K (bit d 2) (bit d 0) b.t0 N := by simp only [A]; rw [get_map _ i1, i2, i3]
      have eB : B[2 * bit d 1 + bit d 0]! = D.irow b.J b.K (bit d 1) (bit d 0) (1024 - b.t1 - w.w1) (N + k) := by simp only [B]; rw [get_map _ j1, j2, j3]
      have eV : V[d >>> 1]! = mx (D.irow b.I b.J (bit d 2) (bit d 1) w.w0 (k + 1)) (k + 1) 0 0 := by rw [ds]; simp only [V]; rw [get_map _ k1, k2, k3]
      rw [eA, eB, eV] at e1
      have p : ∀ a' : ℕ, w.w0 ≤ a' → a' ≤ w.w1 → (D.rv b.I b.J (bit d 2) (bit d 1) a' : ℝ) ≤ (mx (D.irow b.I b.J (bit d 2) (bit d 1) w.w0 (k + 1)) (k + 1) 0 0 : ℕ) := fun a' q0 q1 => by
        have h := (mx_le (D.irow b.I b.J (bit d 2) (bit d 1) w.w0 (k + 1)) (k + 1) 0 0).2 (a' - w.w0) (by omega) (by omega)
        rw [irow_get _ _ _ _ _ _ _ (by omega), show w.w0 + (a' - w.w0) = a' by omega] at h
        exact_mod_cast h
      have q := mixR (fun b' => (D.rv b.I b.K (bit d 2) (bit d 0) b' : ℝ)) (fun r => (D.rv b.J b.K (bit d 1) (bit d 0) r : ℝ))
        (conv (D.irow b.I b.K (bit d 2) (bit d 0) b.t0 N) (D.irow b.J b.K (bit d 1) (bit d 0) (1024 - b.t1 - w.w1) (N + k)) N k N 0 : ℕ) fun a' q0 q1 b' r0 r1 => by
          have h := (conv_le (D.irow b.I b.K (bit d 2) (bit d 0) b.t0 N) (D.irow b.J b.K (bit d 1) (bit d 0) (1024 - b.t1 - w.w1) (N + k)) N k N 0).2 (b' - b.t0) (by omega) (w.w1 - a') (by omega)
          rw [irow_get _ _ _ _ _ _ _ (by omega), irow_get _ _ _ _ _ _ _ (by omega), show b.t0 + (b' - b.t0) = b' by omega,
            show 1024 - b.t1 - w.w1 + (N - 1 - (b' - b.t0) + (w.w1 - a')) = 1024 - a' - b' by omega] at h
          exact_mod_cast h
      have p0 := mul_le_mul_of_nonneg_left (p a ha0 ha1.le) (by linarith [hg.2] : 0 ≤ 1 - g)
      have p1 := mul_le_mul_of_nonneg_left (p (a + 1) (by omega) (by omega)) hg.1
      rw [e1, Nat.shiftLeft_eq]
      push_cast
      linarith
    refine le_trans ?_ (av_mono hs hs' hu vert)
    rw [av_add, av_eq hs hs' hu (U := fun e e' e'' => ((1 - g) * (D.rv b.I b.J e e' a : ℝ) + g * (D.rv b.I b.J e e' (a + 1) : ℝ)) +
        ((1 - j) * (D.rv b.I b.K e e'' β : ℝ) + j * (D.rv b.I b.K e e'' (β + 1) : ℝ)) +
        ((1 - ρ) * (D.rv b.J b.K e' e'' r : ℝ) + ρ * (D.rv b.J b.K e' e'' (r + 1) : ℝ)) + 2 ^ 24 * (Z : ℝ) + 3 * 2 ^ 56) fun d hd => rfl]
    have split : ∀ (f1 f2 f3 : ℕ → ℕ → ℝ) (C : ℝ), a3 (fun e e' e'' => f1 e e' + f2 e e'' + f3 e' e'' + C + 3 * 2 ^ 56) s t u = a2 f1 s t + a2 f2 s u + a2 f3 t u + C + 3 * 2 ^ 56 := fun f1 f2 f3 C => by
      simp only [a3, a2, a1]; ring
    rw [split (fun e e' => (1 - g) * (D.rv b.I b.J e e' a : ℝ) + g * (D.rv b.I b.J e e' (a + 1) : ℝ)) (fun e e'' => (1 - j) * (D.rv b.I b.K e e'' β : ℝ) + j * (D.rv b.I b.K e e'' (β + 1) : ℝ))
      (fun e' e'' => (1 - ρ) * (D.rv b.J b.K e' e'' r : ℝ) + ρ * (D.rv b.J b.K e' e'' (r + 1) : ℝ)), hZ]
    simp only [Sd]
    linarith
  refine sum_neg H A2 B2 C2 ?_
  refine key.trans ?_
  have px := D.pt_s hI s; have py := D.pt_s hJ t
  rw [← hx] at px; rw [← hy] at py
  have m0 := av_mx8 hs hs' hu v
  have m1 := av_mulv hs hs' hu D.T l1 v (by
    rw [av_eq hs hs' hu (U := fun e _ _ => (D.pt b.I e : ℝ)) fun d hd => by simp only [l1]; rw [get_map _ hd],
      av_eq hs hs' hu (U := fun _ e' _ => (D.pt b.J e' + w.d1 : ℝ)) fun d hd => by simp only [l1]; rw [get_map _ hd]; push_cast; rfl]
    simp only [a3, a2, a1]; linarith)
  have m2 := av_mulv hs hs' hu D.T l2 v (by
    rw [av_eq hs hs' hu (U := fun _ e' _ => (D.pt b.J e' + w.d0 : ℝ)) fun d hd => by simp only [l2]; rw [get_map _ hd]; push_cast; rfl,
      av_eq hs hs' hu (U := fun e _ _ => (D.pt b.I e : ℝ)) fun d hd => by simp only [l2]; rw [get_map _ hd]]
    simp only [a3, a2, a1]; linarith)
  split_ifs at h with c0
  · exact m0.trans (by exact_mod_cast c0)
  · rcases min_le_iff.1 h with h | h
    · exact m0.trans (by exact_mod_cast h)
    · rcases min_le_iff.1 h with h | h
      · exact m1.trans (by exact_mod_cast h)
      · exact m2.trans (by exact_mod_cast h)
end
end SigmaFifteen.Tri
