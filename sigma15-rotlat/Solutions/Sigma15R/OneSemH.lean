import Solutions.Sigma15R.OneSemG
import Solutions.Sigma15R.OneBvP
/-! # One far partner: semantics of the program, part H (Geo of a partner and points of the plane) -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen I64

/-- the point of the box `b` -/
def cBx (b : Bx) (s1 s2 : ℝ) : PQ := cP b.x0.z b.x1.z b.y0.z b.y1.z s1 s2
/-- the parameters of the points of `Ω` -/
def Okb (Ω : Set PQ) (b : Bx) : ℝ → ℝ → Prop := fun s1 s2 => cBx b s1 s2 ∈ Ω

/-- the ends of a frame -/
abbrev VF (k : ℕ) (n : Nd) : I64 5120 × I64 5120 × I64 5120 × I64 5120 :=
  (vat (frm k).A1 (frm k).B1 n.j0, vat (frm k).A2 (frm k).B2 n.j0, vat (frm k).A1 (frm k).B1 n.j1, vat (frm k).A2 (frm k).B2 n.j1)

/-- the Geo of the partner `j` in the frame `k` -/
abbrev Gk (k : ℕ) (n : Nd) (b : Bx) (j : ℕ) : Geo := Gp n (VF k n).1 (VF k n).2.1 (VF k n).2.2.1 (VF k n).2.2.2 b j

theorem gp_c {n : Nd} {V1 V2 U1 U2 : I64 5120} (b : Bx) {j : ℕ} (hj : j < 7) (s1 s2 : ℝ) :
    (Gp n V1 V2 U1 U2 b j).c s1 s2 = cBx b s1 s2 + off j := by
  obtain ⟨ex, ey⟩ := off_z j hj
  unfold Gp geoOf Geo.c cBx cP; simp only [z_add]; push_cast; rw [ex, ey]; ext <;> simp <;> ring

theorem gk_a {k : ℕ} (hk : k < 12) (n : Nd) (b : Bx) {j : ℕ} (hj : j < 7) (s1 s2 u : ℝ) :
    (Gk k n b j).a s1 s2 u = aa (gF k) (tAt n u) (cBx b s1 s2 + off j) := by
  rw [aa_ends hk, ← gp_c b hj]; rfl

theorem wU_eq (n : Nd) (u : ℝ) : wU n u = wt (tAt n u) := rfl

theorem tAt_in {n : Nd} (hn : NdOK n) {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) : (n.j0.z : ℝ) / 3072 ≤ tAt n u ∧ tAt n u ≤ (n.j1.z : ℝ) / 3072 := by
  have b : (n.j0.z : ℝ) < n.j1.z := by exact_mod_cast hn.j01
  unfold tAt; constructor <;> (rw [div_le_div_iff_of_pos_right (by norm_num)]; nlinarith)

/-- a point of the box and a direction of the interval as parameters -/
theorem pt_par {b : Bx} (hx : b.x0.z < b.x1.z) (hy : b.y0.z < b.y1.z) {x : PQ} (h : inBx b x) :
    ∃ s1 s2, 0 ≤ s1 ∧ s1 ≤ 1 ∧ 0 ≤ s2 ∧ s2 ≤ 1 ∧ (∀ r, bilR b r x = bil s1 s2 r.va.z r.vb.z r.vc.z r.vd.z) ∧ x = cBx b s1 s2 := by
  obtain ⟨s1, s2, a, b', c, d, e, f, g⟩ := box_st hx hy h
  refine ⟨s1, s2, a, b', c, d, e, ?_⟩
  unfold cBx cP; ext
  · simp only; rw [← f]; ring
  · simp only; rw [← g]; ring

/-- `c ≠ 0` for the points of the triangle without `0` -/
theorem nsq_off_pos {x : PQ} (h : tri x) (h0 : x ≠ 0) {j : ℕ} (hj : j < 7) : 0 < nsq (x + off j) := by
  have p := tri_pos h h0
  obtain ⟨a, b, c⟩ := h
  interval_cases j <;> simp only [off, nsq, Prod.fst_add, Prod.snd_add, add_zero] <;> nlinarith [sq_nonneg (x.2 + 1), sq_nonneg (x.2 - 1)]

theorem tri_nsq {x : PQ} (h : tri x) : nsq x ≤ 4 / 3 := by
  obtain ⟨a, b, c⟩ := h; unfold nsq; nlinarith

section
variable {Ω : Set PQ} (hΩ : ∀ x ∈ Ω, tri x ∧ x ≠ 0) {k : ℕ} (hk : k < 12) {n : Nd} (hn : NdOK n) {b : Bx}
  (hx : b.x0.z < b.x1.z) (hy : b.y0.z < b.y1.z) {j : ℕ} (hj : j < 7)
include hΩ hk hn hx hy hj

/-- the mask predicate gives irrelevance on the box -/
theorem irrOn_of_PmS {mask : UInt8} (hP : PmS Ω k n.j0.z n.j1.z mask) (hm : mask &&& bitJ j = 0) : (Gk k n b j).IrrOn (Okb Ω b) := by
  intro s1 s2 u hp hok σ hσ _ hle
  obtain ⟨t0, t1⟩ := tAt_in hn hp.2.2.2.2.1 hp.2.2.2.2.2
  have := hP _ hok _ t0 t1 j hj hm σ hσ
  rw [gp_c b hj] at hle; rw [gk_a hk n b hj] at hle
  rw [wU_eq]; exact this hle

/-- irrelevance on the box gives irrelevance at the points of `Ω` -/
theorem irrP_of_on (H : (Gk k n b j).IrrOn (Okb Ω b)) {x : PQ} (hxΩ : x ∈ Ω) (hxb : inBx b x) {t : ℝ}
    (t0 : (n.j0.z : ℝ) / 3072 ≤ t) (t1 : t ≤ (n.j1.z : ℝ) / 3072) : IrrP k x t j := by
  obtain ⟨s1, s2, a, b', c, d, _, rfl⟩ := pt_par hx hy hxb
  obtain ⟨u, u0, u1, rfl⟩ := tAt_surj hn t0 t1
  intro σ hσ hle
  have hN := nsq_off_pos (hΩ _ hxΩ).1 (hΩ _ hxΩ).2 hj
  have := H s1 s2 u ⟨a, b', c, d, u0, u1⟩ hxΩ σ hσ (by rw [gp_c b hj]; exact hN) (by rw [gp_c b hj, gk_a hk n b hj]; exact hle)
  rwa [wU_eq] at this

theorem killP_of {x : PQ} (H : (Gk k n b j).Kill) (hxb : inBx b x) {t : ℝ}
    (t0 : (n.j0.z : ℝ) / 3072 ≤ t) (t1 : t ≤ (n.j1.z : ℝ) / 3072) : KillP k x t j := by
  obtain ⟨s1, s2, a, b', c, d, _, rfl⟩ := pt_par hx hy hxb
  obtain ⟨u, u0, u1, rfl⟩ := tAt_surj hn t0 t1
  have := H s1 s2 u ⟨a, b', c, d, u0, u1⟩
  rw [gp_c b hj, gk_a hk n b hj, wU_eq] at this; exact this

theorem noKillP_of {x : PQ} (H : (Gk k n b j).NoKill) (hxb : inBx b x) {t : ℝ}
    (t0 : (n.j0.z : ℝ) / 3072 ≤ t) (t1 : t ≤ (n.j1.z : ℝ) / 3072) : NoKillP k x t j := by
  obtain ⟨s1, s2, a, b', c, d, _, rfl⟩ := pt_par hx hy hxb
  obtain ⟨u, u0, u1, rfl⟩ := tAt_surj hn t0 t1
  have := H s1 s2 u ⟨a, b', c, d, u0, u1⟩
  rw [gp_c b hj, gk_a hk n b hj, wU_eq] at this; exact this
end
end SigmaFifteen.FarR.OneB
