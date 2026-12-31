import Solutions.Sigma15.Defs
import Solutions.Sigma14.PartA4
/-! Part A: sets of bounded diameter are enough, for any number of points. -/
set_option autoImplicit false
namespace SigmaFifteen
open SigmaFourteen SigmaFourteen.PartA4 BundoNakai Metric

/-- The hypothesis: sets of `n` points with distances at most `4 (n - 1)` are covered by a turned and shifted copy of the packing. -/
def SmallCov (n : ℕ) : Prop :=
  ∀ p : Fin n → PQ, Function.Injective p → (∀ j k, nsq (p j - p k) ≤ (4 * ((n : ℝ) - 1)) ^ 2) →
      ∃ (α : ℝ) (u : PQ), ∀ k, ∃ i j : ℤ, nsq (rot α (p k) - u - latPt i j) < 1

theorem good_of_full {n : ℕ} (H : SmallCov n) (X : Finset Plane) (hc : X.card = n)
    (hd : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 4 * ((n : ℝ) - 1)) : Good X := by
  classical
  let e : X ≃ Fin n := X.equivFinOfCardEq hc
  obtain ⟨α, u, h⟩ := H (fun k => toPQ (e.symm k))
    (fun a b hab => e.symm.injective (Subtype.ext (toPQ_injective hab)))
    (fun j k => by
      rw [nsq_toPQ]
      exact pow_le_pow_left₀ dist_nonneg (hd _ (e.symm j).2 _ (e.symm k).2) 2)
  choose i j hij using h
  let c : Fin n → Plane := fun k => ofPQ (rot (-α) (u + latPt (i k) (j k)))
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

theorem good_of_fewer {n : ℕ} (hn : 2 ≤ n) (H : SmallCov n) (X : Finset Plane) (h0 : X.Nonempty) (hc : X.card ≤ n)
    (hd : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 4 * (X.card - 1 : ℝ)) : Good X := by
  classical
  rcases hc.eq_or_lt with h | h
  · refine good_of_full H X h fun x hx y hy => (hd x hx y hy).trans ?_
    rw [h]
  · have hc : (X.card : ℝ) + 1 ≤ n := by exact_mod_cast h
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨a, ha⟩ := h0
    have hinf : (ball a 2 \ (X : Set Plane)).Infinite :=
      (infinite_of_mem_nhds a (ball_mem_nhds a two_pos)).sdiff X.finite_toSet
    obtain ⟨Z, hZ, hZc⟩ := hinf.exists_subset_card_eq (n - X.card)
    have hY : ∀ y ∈ X ∪ Z, y ∈ ball a 2 ∨ y ∈ X := fun y hy =>
      (Finset.mem_union.1 hy).elim Or.inr fun h => Or.inl (hZ h).1
    have hYc : (X ∪ Z).card = n := by
      rw [Finset.card_union_of_disjoint, hZc]
      · omega
      · exact Finset.disjoint_left.2 fun y hy hz => (hZ hz).2 hy
    refine Good.mono Finset.subset_union_left (good_of_full H (X ∪ Z) hYc ?_)
    have key : ∀ y ∈ ball a 2, ∀ x ∈ X, dist y x ≤ 4 * ((n : ℝ) - 1) := by
      intro y hy x hx
      have h2 := dist_triangle y a x
      have h3 := hd a ha x hx
      have h4 : dist y a < 2 := hy
      linarith
    intro y hy z hz
    rcases hY y hy with h1 | h1 <;> rcases hY z hz with h2 | h2
    · have h3 := dist_triangle_right y z a
      have h4 : dist y a < 2 := h1
      have h5 : dist z a < 2 := h2
      linarith
    · exact key y h1 z h2
    · rw [dist_comm]; exact key z h2 y h1
    · linarith [hd y h1 z h2]

theorem good_of_le {n : ℕ} (hn : 2 ≤ n) (H : SmallCov n) :
    ∀ (m : ℕ) (X : Finset Plane), X.card = m → m ≤ n → Good X := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro X hX hm
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp, by simp⟩
  have hn' : X.card ≤ n := by omega
  by_cases hcon : ∀ x y : X, (near X).Reachable x y
  · exact good_of_fewer hn H X hne hn' fun x hx y hy =>
      dist_le_of_reachable (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (hcon ⟨x, hx⟩ ⟨y, hy⟩)
  · push Not at hcon
    obtain ⟨a, b, hab⟩ := hcon
    let P : Plane → Prop := fun x => ∃ hx : x ∈ X, (near X).Reachable a ⟨x, hx⟩
    have hlt1 : (X.filter P).card < m := by
      rw [← hX]
      exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨b, b.2, fun ⟨_, h⟩ => hab h⟩)
    have hlt2 : (X.filter fun x => ¬ P x).card < m := by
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

/-- If some turned and shifted copy of the packing covers every set of `n` points with distances at most `4 (n - 1)`, then
every set of `n` points is covered by disjoint unit disks. -/
theorem points_of_small_diameter {n : ℕ} (hn : 2 ≤ n)
    (H : ∀ p : Fin n → PQ, Function.Injective p → (∀ j k, nsq (p j - p k) ≤ (4 * ((n : ℝ) - 1)) ^ 2) →
      ∃ (α : ℝ) (u : PQ), ∀ k, ∃ i j : ℤ, nsq (rot α (p k) - u - latPt i j) < 1) :
    (∀ X : Finset BundoNakai.Plane, X.card = n → BundoNakai.CoverableByDisjointUnitDisks X) ∧
      (n : ℕ∞) ≤ BundoNakai.sigma := by
  have h : ∀ X : Finset BundoNakai.Plane, X.card = n →
      BundoNakai.CoverableByDisjointUnitDisks X := fun X hX =>
    (good_of_le hn H n X hX le_rfl).coverable
  exact ⟨h, le_sSup ⟨n, rfl, h⟩⟩

end SigmaFifteen
