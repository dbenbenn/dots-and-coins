import Definitions.Def_BundoNakai
import Solutions.Sigma14.PartA3
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! From the small-diameter statement to `14 ≤ σ`: clusters, lattice centres, and the supremum. -/

namespace SigmaFourteen.PartA4

open BundoNakai Metric
open PartA3 (small_diameter Neg)

/-- The coordinates `(p, q)` of a point of the plane. -/
noncomputable def toPQ (x : Plane) : PQ := (x 0, x 1 / √3)

/-- The point of the plane with coordinates `(p, q)`. -/
noncomputable def ofPQ (y : PQ) : Plane := !₂[y.1, √3 * y.2]

lemma sq3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)

lemma sqrt3_ne : √3 ≠ (0 : ℝ) := (Real.sqrt_pos.2 (by norm_num)).ne'

lemma toPQ_ofPQ (y : PQ) : toPQ (ofPQ y) = y := by
  have := sqrt3_ne
  ext <;> simp [toPQ, ofPQ]

lemma nsq_toPQ (x y : Plane) : nsq (toPQ x - toPQ y) = dist x y ^ 2 := by
  have h : 3 * (x 1 / √3 - y 1 / √3) ^ 2 = (x 1 - y 1) ^ 2 := by
    rw [← sub_div, div_pow, sq3]; ring
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [nsq, toPQ, Prod.fst_sub, Prod.snd_sub, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  rw [h]

lemma toPQ_injective : Function.Injective toPQ := by
  intro x y h
  have h1 := nsq_toPQ x y
  rw [h, sub_self] at h1
  have h2 : dist x y ^ 2 = 0 := by rw [← h1]; simp [nsq]
  exact dist_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h2)

lemma nsq_rot (α : ℝ) (x y : PQ) : nsq (rot α x - rot α y) = nsq (x - y) := by
  have h := Real.sin_sq_add_cos_sq α
  have h3 := sq3
  have e : ∀ s : ℝ, s / √3 = s * √3 / 3 := by
    intro s; have := sqrt3_ne; field_simp; rw [sq3]
  simp only [nsq, rot, Prod.fst_sub, Prod.snd_sub, e]
  generalize √3 = t at *
  generalize Real.sin α = s at *
  generalize Real.cos α = c at *
  linear_combination ((x.1 - y.1) ^ 2 + 3 * (x.2 - y.2) ^ 2) * h +
    (s ^ 2 * (x.2 - y.2) ^ 2 + s ^ 2 * (x.1 - y.1) ^ 2 / 3) * h3

lemma rot_rot_neg (α : ℝ) (x : PQ) : rot α (rot (-α) x) = x := by
  have h := Real.sin_sq_add_cos_sq α
  have := sqrt3_ne
  ext
  · simp only [rot, Real.cos_neg, Real.sin_neg]
    field_simp
    linear_combination x.1 * h
  · simp only [rot, Real.cos_neg, Real.sin_neg]
    field_simp
    linear_combination (√3 * x.2) * h

lemma four_le_nsq_latPt (i j k l : ℤ) (h : latPt i j ≠ latPt k l) :
    4 ≤ nsq (latPt i j - latPt k l) := by
  have e : nsq (latPt i j - latPt k l) =
      ((4 * ((i - k) ^ 2 + (i - k) * (j - l) + (j - l) ^ 2) : ℤ) : ℝ) := by
    simp only [nsq, latPt, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
  rw [e]
  have h1 : 1 ≤ (i - k) ^ 2 + (i - k) * (j - l) + (j - l) ^ 2 := by
    by_contra hc
    have h0 : (i - k) ^ 2 + (i - k) * (j - l) + (j - l) ^ 2 ≤ 0 := by omega
    have hj : j - l = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.1
      nlinarith [sq_nonneg (2 * (i - k) + (j - l)), sq_nonneg (j - l)]
    have hi : i - k = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.1
      rw [hj] at h0
      nlinarith [sq_nonneg (i - k)]
    apply h
    rw [show i = k by omega, show j = l by omega]
  exact_mod_cast (by omega : 4 ≤ 4 * ((i - k) ^ 2 + (i - k) * (j - l) + (j - l) ^ 2))

/-- A family of centres at mutual distances at least `2` whose unit disks cover `X` and all meet `X`. -/
def Good (X : Finset Plane) : Prop :=
  ∃ C : Finset Plane, (∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2 ≤ dist c d) ∧
    (∀ x ∈ X, ∃ c ∈ C, dist x c < 1) ∧ ∀ c ∈ C, ∃ x ∈ X, dist x c < 1

lemma good_of_fourteen (hF : Neg) (X : Finset Plane) (hc14 : X.card = 14)
    (hd : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 52) : Good X := by
  classical
  let e : X ≃ Fin 14 := X.equivFinOfCardEq hc14
  obtain ⟨α, u, h⟩ := small_diameter hF (fun k => toPQ (e.symm k))
    (fun a b hab => e.symm.injective (Subtype.ext (toPQ_injective hab)))
    (fun j k => by
      rw [nsq_toPQ]
      exact pow_le_pow_left₀ dist_nonneg (hd _ (e.symm j).2 _ (e.symm k).2) 2)
  choose i j hij using h
  let c : Fin 14 → Plane := fun k => ofPQ (rot (-α) (u + latPt (i k) (j k)))
  have hc : ∀ k, rot α (toPQ (c k)) = u + latPt (i k) (j k) := fun k => by
    simp only [c, toPQ_ofPQ, rot_rot_neg]
  have hcov : ∀ k, dist (e.symm k : Plane) (c k) < 1 := fun k => by
    have h1 := hij k
    rw [sub_sub, ← hc, nsq_rot, nsq_toPQ] at h1
    exact (sq_lt_one_iff₀ dist_nonneg).1 h1
  refine ⟨Finset.univ.image c, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hb
    have hne : latPt (i k) (j k) ≠ latPt (i l) (j l) := fun he => hab (by simp only [c, he])
    have h4 := four_le_nsq_latPt _ _ _ _ hne
    rw [← add_sub_add_left_eq_sub _ _ u, ← hc, ← hc, nsq_rot, nsq_toPQ] at h4
    exact le_of_sq_le_sq (by linarith) dist_nonneg
  · intro x hx
    refine ⟨c (e ⟨x, hx⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    simpa using hcov (e ⟨x, hx⟩)
  · intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨_, (e.symm k).2, hcov k⟩

lemma Good.mono {X Y : Finset Plane} (h : X ⊆ Y) (hY : Good Y) : Good X := by
  classical
  obtain ⟨C, h1, h2, -⟩ := hY
  refine ⟨C.filter fun c => ∃ x ∈ X, dist x c < 1, ?_, ?_, ?_⟩
  · exact fun c hc d hd => h1 c (Finset.mem_filter.1 hc).1 d (Finset.mem_filter.1 hd).1
  · intro x hx
    obtain ⟨c, hc, hxc⟩ := h2 x (h hx)
    exact ⟨c, Finset.mem_filter.2 ⟨hc, x, hx, hxc⟩, hxc⟩
  · exact fun c hc => (Finset.mem_filter.1 hc).2

/-- Fewer points are filled up to fourteen with points near one of them. -/
lemma good_of_small (hF : Neg) (X : Finset Plane) (h0 : X.Nonempty) (hc14 : X.card ≤ 14)
    (hd : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 4 * (X.card - 1 : ℝ)) : Good X := by
  classical
  rcases hc14.eq_or_lt with h | h
  · refine good_of_fourteen hF X h fun x hx y hy => (hd x hx y hy).trans ?_
    rw [h]; norm_num
  · have hc : (X.card : ℝ) ≤ 13 := by exact_mod_cast (by omega : X.card ≤ 13)
    obtain ⟨a, ha⟩ := h0
    have hinf : (ball a 2 \ (X : Set Plane)).Infinite :=
      (infinite_of_mem_nhds a (ball_mem_nhds a two_pos)).sdiff X.finite_toSet
    obtain ⟨Z, hZ, hZc⟩ := hinf.exists_subset_card_eq (14 - X.card)
    let Y := X ∪ Z
    have hXY : X ⊆ Y := Finset.subset_union_left
    have hY : ∀ y ∈ Y, y ∈ ball a 2 ∨ y ∈ X := fun y hy =>
      (Finset.mem_union.1 hy).elim Or.inr fun h => Or.inl (hZ h).1
    have hYc : Y.card = 14 := by
      rw [Finset.card_union_of_disjoint, hZc]
      · omega
      · exact Finset.disjoint_left.2 fun y hy hz => (hZ hz).2 hy
    refine Good.mono hXY (good_of_fourteen hF Y hYc ?_)
    have key : ∀ y ∈ Y, ∀ x ∈ X, dist y x ≤ 50 := by
      intro y hy x hx
      rcases hY y hy with h1 | h1
      · have h2 := dist_triangle y a x
        have h3 := hd a ha x hx
        have h4 : dist y a < 2 := h1
        linarith
      · have := hd y h1 x hx
        linarith
    intro y hy z hz
    rcases hY z hz with h1 | h1
    · have h2 := dist_triangle y a z
      have h3 := key y hy a ha
      have h4 : dist z a < 2 := h1
      rw [dist_comm a z] at h2
      linarith
    · linarith [key y hy z h1]

/-- Two far-apart good sets have a good union. -/
lemma Good.union [DecidableEq Plane] {X Y : Finset Plane} (hX : Good X) (hY : Good Y)
    (h : ∀ x ∈ X, ∀ y ∈ Y, 4 < dist x y) : Good (X ∪ Y) := by
  obtain ⟨C, hC1, hC2, hC3⟩ := hX
  obtain ⟨D, hD1, hD2, hD3⟩ := hY
  have key : ∀ c ∈ C, ∀ d ∈ D, 2 ≤ dist c d := by
    intro c hc d hd
    obtain ⟨x, hx, hxc⟩ := hC3 c hc
    obtain ⟨y, hy, hyd⟩ := hD3 d hd
    have h1 := h x hx y hy
    have h2 := dist_triangle4 x c d y
    rw [dist_comm d y] at h2
    linarith
  refine ⟨C ∪ D, ?_, ?_, ?_⟩
  · intro c hc d hd hcd
    rcases Finset.mem_union.1 hc with hc | hc <;> rcases Finset.mem_union.1 hd with hd | hd
    · exact hC1 c hc d hd hcd
    · exact key c hc d hd
    · rw [dist_comm]; exact key d hd c hc
    · exact hD1 c hc d hd hcd
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨c, hc, h⟩ := hC2 x hx
      exact ⟨c, Finset.mem_union_left _ hc, h⟩
    · obtain ⟨c, hc, h⟩ := hD2 x hx
      exact ⟨c, Finset.mem_union_right _ hc, h⟩
  · intro c hc
    rcases Finset.mem_union.1 hc with hc | hc
    · obtain ⟨x, hx, h⟩ := hC3 c hc
      exact ⟨x, Finset.mem_union_left _ hx, h⟩
    · obtain ⟨x, hx, h⟩ := hD3 c hc
      exact ⟨x, Finset.mem_union_right _ hx, h⟩

/-- The points of `X`, joined when their distance is at most `4`. -/
def near (X : Finset Plane) : SimpleGraph X where
  Adj x y := x ≠ y ∧ dist (x : Plane) y ≤ 4
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma dist_le_walk {X : Finset Plane} {x y : X} (w : (near X).Walk x y) :
    dist (x : Plane) y ≤ 4 * w.length := by
  induction w with
  | nil => simp
  | @cons a b c h w ih =>
    have h1 : dist (a : Plane) b ≤ 4 := h.2
    have h2 := dist_triangle (a : Plane) b c
    rw [SimpleGraph.Walk.length_cons]; push_cast
    linarith

lemma dist_le_of_reachable {X : Finset Plane} {x y : X}
    (h : (near X).Reachable x y) : dist (x : Plane) y ≤ 4 * (X.card - 1 : ℝ) := by
  classical
  obtain ⟨w, hw⟩ := h.exists_isPath
  have h1 := hw.length_lt
  rw [Fintype.card_coe] at h1
  have h2 : (w.length : ℝ) + 1 ≤ X.card := by exact_mod_cast h1
  linarith [dist_le_walk w]

lemma good_of_card_le (hF : Neg) : ∀ (n : ℕ) (X : Finset Plane), X.card = n → n ≤ 14 → Good X := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hX hn
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp, by simp⟩
  have hn' : X.card ≤ 14 := by omega
  by_cases hcon : ∀ x y : X, (near X).Reachable x y
  · exact good_of_small hF X hne hn' fun x hx y hy =>
      dist_le_of_reachable (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (hcon ⟨x, hx⟩ ⟨y, hy⟩)
  · push Not at hcon
    obtain ⟨a, b, hab⟩ := hcon
    let P : Plane → Prop := fun x => ∃ hx : x ∈ X, (near X).Reachable a ⟨x, hx⟩
    have hlt1 : (X.filter P).card < n := by
      rw [← hX]
      exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨b, b.2, fun ⟨_, h⟩ => hab h⟩)
    have hlt2 : (X.filter fun x => ¬ P x).card < n := by
      rw [← hX]
      exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨a, a.2, fun h => h ⟨a.2, SimpleGraph.Reachable.refl _⟩⟩)
    rw [← Finset.filter_union_filter_not_eq P X]
    refine (ih _ hlt1 _ rfl (by omega)).union (ih _ hlt2 _ rfl (by omega)) ?_
    intro x hx y hy
    obtain ⟨hxX, hxP⟩ := Finset.mem_filter.1 hx
    obtain ⟨hyX, hyP⟩ := Finset.mem_filter.1 hy
    obtain ⟨_, hr⟩ := hxP
    by_contra hd
    apply hyP
    refine ⟨hyX, hr.trans (SimpleGraph.Adj.reachable ⟨?_, not_lt.1 hd⟩)⟩
    intro he
    have : x = y := congrArg Subtype.val he
    subst this
    exact hyP ⟨hxX, hr⟩

lemma Good.coverable {X : Finset Plane} (h : Good X) : CoverableByDisjointUnitDisks X := by
  obtain ⟨C, h1, h2, -⟩ := h
  refine ⟨C, fun c hc d hd hcd => ball_disjoint_ball ?_, h2⟩
  have := h1 c hc d hd hcd
  linarith

theorem fourteen_points_of_neg (hF : Neg) :
    (∀ X : Finset BundoNakai.Plane, X.card = 14 → BundoNakai.CoverableByDisjointUnitDisks X) ∧
      14 ≤ BundoNakai.sigma := by
  have h : ∀ X : Finset BundoNakai.Plane, X.card = 14 →
      BundoNakai.CoverableByDisjointUnitDisks X := fun X hX =>
    (good_of_card_le hF 14 X hX le_rfl).coverable
  exact ⟨h, le_sSup ⟨14, by norm_num, h⟩⟩

end SigmaFourteen.PartA4
