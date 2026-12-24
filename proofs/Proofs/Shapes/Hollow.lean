import Mathlib.Analysis.Normed.Module.Connected
import Proofs.Shapes.Convex

/-!
# A convex solid with a convex void

A convex set `B` is taken out of a convex set `A` that holds it in its interior: a hollow ball, a
box with a closed cavity. In this file we prove that the boundary of what is left is in two pieces
that do not touch, the boundary of `A` and that of `B`, and that each of them is a sphere, up to
homeomorphism.

A recipe gives the closure of the interior of `A \ B`. That is `A` without the interior of `B`.

This file needs nothing of the kernel.

## Main statements

* `Shapes.closure_interior_sdiff`: what is left, as a closed set.
* `Shapes.frontier_sdiff_interior`: its boundary is that of `A` and that of `B`.
* `Shapes.frontier_hollow_homeomorph`: this boundary is homeomorphic to two separate spheres.
* `Shapes.not_isPreconnected_frontier_hollow`: it is not connected.

## Tags

void, cavity, hollow ball, connected component, boundary
-/

open Metric Set Topology

namespace Shapes

local notation "E³" => EuclideanSpace ℝ (Fin 3)

/-! ### Two pieces -/

/-- The union of two disjoint compact sets is their sum. -/
noncomputable def unionHomeomorph {X : Type*} [TopologicalSpace X] [T2Space X] {S T : Set X}
    (hS : IsCompact S) (hT : IsCompact T) (h : Disjoint S T) : (S ∪ T : Set X) ≃ₜ S ⊕ T :=
  have := isCompact_iff_compactSpace.1 hS
  have := isCompact_iff_compactSpace.1 hT
  have := Classical.decPred fun x => x ∈ S
  (Continuous.homeoOfEquivCompactToT2 (f := (Equiv.Set.union h).symm) <|
    continuous_sum_dom.2 ⟨Continuous.subtype_mk continuous_subtype_val _,
      Continuous.subtype_mk continuous_subtype_val _⟩).symm

section Sets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : Set E}

theorem interior_sdiff_interior (hB : Convex ℝ B) (cB : IsClosed B) (iB : (interior B).Nonempty) :
    interior (A \ interior B) = interior A \ B := by
  rw [sdiff_eq, interior_inter, interior_compl,
    hB.closure_interior_eq_closure_of_nonempty_interior iB, cB.closure_eq, sdiff_eq]

/-- Where a convex body `B` lies inside a convex body `A`, the closure of the interior of what `B`
leaves of `A` is `A` without the interior of `B`. -/
theorem closure_interior_sdiff (hA : Convex ℝ A) (cA : IsClosed A) (iA : (interior A).Nonempty)
    (cB : IsClosed B) (h : B ⊆ interior A) : closure (interior (A \ B)) = A \ interior B := by
  have e : interior (A \ B) = interior A \ B := by
    rw [sdiff_eq, interior_inter, cB.isOpen_compl.interior_eq, sdiff_eq]
  rw [e]
  refine subset_antisymm (closure_minimal (sdiff_subset_sdiff interior_subset interior_subset)
    (cA.sdiff isOpen_interior)) fun x hx => ?_
  by_cases xB : x ∈ B
  · -- A point on the boundary of `B` is in the interior of `A`, and points off `B` are near.
    have m : x ∈ closure Bᶜ := by rw [closure_compl]; exact hx.2
    exact isOpen_interior.inter_closure ⟨h xB, m⟩
  · have m : x ∈ closure (interior A) := by
      rw [hA.closure_interior_eq_closure_of_nonempty_interior iA, cA.closure_eq]; exact hx.1
    have := cB.isOpen_compl.inter_closure ⟨xB, m⟩
    rwa [inter_comm] at this

/-- The boundary of what is left is the boundary of `A` with that of `B`. -/
theorem frontier_sdiff_interior (cA : IsClosed A) (hB : Convex ℝ B) (cB : IsClosed B)
    (iB : (interior B).Nonempty) (h : B ⊆ interior A) :
    frontier (A \ interior B) = frontier A ∪ frontier B := by
  rw [(cA.sdiff isOpen_interior).frontier_eq, interior_sdiff_interior hB cB iB, cA.frontier_eq,
    cB.frontier_eq]
  ext x
  have := @h x
  have := @interior_subset _ _ A x
  have := @interior_subset _ _ B x
  simp only [mem_sdiff, mem_union]
  tauto

omit [NormedSpace ℝ E] in
theorem disjoint_frontier (cB : IsClosed B) (h : B ⊆ interior A) :
    Disjoint (frontier A) (frontier B) :=
  disjoint_left.2 fun _ hx hy => hx.2 (h (cB.frontier_subset hy))

end Sets

variable {A B : Set E³}

/-- **The boundary of a hollow convex solid is two spheres** that do not touch. -/
theorem frontier_hollow_homeomorph (hA : Convex ℝ A) (cA : IsCompact A) (hB : Convex ℝ B)
    (cB : IsCompact B) (iB : (interior B).Nonempty) (h : B ⊆ interior A) :
    Nonempty (frontier (A \ interior B) ≃ₜ sphere (0 : E³) 1 ⊕ sphere (0 : E³) 1) := by
  have iA : (interior A).Nonempty := (iB.mono interior_subset).mono h
  obtain ⟨e⟩ := frontier_convex_homeomorph_sphere hA cA iA
  obtain ⟨f⟩ := frontier_convex_homeomorph_sphere hB cB iB
  rw [frontier_sdiff_interior cA.isClosed hB cB.isClosed iB h]
  exact ⟨(unionHomeomorph (cA.of_isClosed_subset isClosed_frontier cA.isClosed.frontier_subset)
    (cB.of_isClosed_subset isClosed_frontier cB.isClosed.frontier_subset)
    (disjoint_frontier cB.isClosed h)).trans (e.sumCongr f)⟩

/-- The sphere is connected and has a point. -/
theorem isConnected_unitSphere : IsConnected (sphere (0 : E³) 1) :=
  isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one

/-- What is homeomorphic to two separate spheres is not connected. -/
theorem not_isPreconnected_of_homeomorph {S : Set E³}
    (e : S ≃ₜ sphere (0 : E³) 1 ⊕ sphere (0 : E³) 1) : ¬ IsPreconnected S := by
  intro h
  have := isPreconnected_iff_preconnectedSpace.1 h
  have : PreconnectedSpace (sphere (0 : E³) 1 ⊕ sphere (0 : E³) 1) :=
    e.surjective.denseRange.preconnectedSpace e.continuous
  obtain ⟨x, hx⟩ := isConnected_unitSphere.nonempty
  have k := isClopen_iff.1 (isClopen_range_inl (X := sphere (0 : E³) 1) (Y := sphere (0 : E³) 1))
  rcases k with k | k
  · exact (range_nonempty_iff_nonempty.2 ⟨⟨x, hx⟩⟩).ne_empty k
  · obtain ⟨y, hy⟩ := k.symm ▸ mem_univ (Sum.inr ⟨x, hx⟩ : sphere (0 : E³) 1 ⊕ sphere (0 : E³) 1)
    cases hy

/-- The boundary of a hollow convex solid is not connected. -/
theorem not_isPreconnected_frontier_hollow (hA : Convex ℝ A) (cA : IsCompact A) (hB : Convex ℝ B)
    (cB : IsCompact B) (iB : (interior B).Nonempty) (h : B ⊆ interior A) :
    ¬ IsPreconnected (frontier (A \ interior B)) := by
  obtain ⟨e⟩ := frontier_hollow_homeomorph hA cA hB cB iB h
  exact not_isPreconnected_of_homeomorph e

end Shapes
