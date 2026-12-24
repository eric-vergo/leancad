import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.GaugeRescale
import Proofs.Shapes.Disc
import Proofs.Shapes.Revolved
import Proofs.Shapes.Surfaces

/-!
# Convex solids, and convex profiles revolved

All bounded convex sets with a point inside have one shape: that of a ball, with a sphere as the
boundary. In this file we state this for space, and use it in the plane: a solid of revolution whose
profile is convex and misses the axis has the shape of a disc times a circle.

A convex set can be shrunk to a point, and a circle cannot. So nothing that is homeomorphic to
something times a circle, as a ring is, is homeomorphic to a convex set.

This file needs nothing of the kernel.

## Main statements

* `Shapes.convex_homeomorph_ball`, `Shapes.frontier_convex_homeomorph_sphere`: a compact convex set
  with a point inside is homeomorphic to a ball, and its boundary to a sphere.
* `Shapes.isEmpty_homeomorph_convex`: a set homeomorphic to a product with a circle is homeomorphic
  to no convex set.
* `Shapes.revolved_convex_homeomorph`, `Shapes.frontier_revolved_convex_homeomorph`: a compact
  convex profile that misses the axis gives a solid torus, whose boundary is a closed torus.

## Tags

convex body, ball, sphere, solid torus, solid of revolution, contractible
-/

open Metric Set

namespace Shapes

local notation "E³" => EuclideanSpace ℝ (Fin 3)

variable {A : Set E³} {P : Set (ℝ × ℝ)}

/-- A compact convex set with a point inside is homeomorphic to a ball. -/
theorem convex_homeomorph_ball (hc : Convex ℝ A) (hA : IsCompact A) (hi : (interior A).Nonempty) :
    Nonempty (A ≃ₜ closedBall (0 : E³) 1) := by
  obtain ⟨e, -, h, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hA.isBounded
  rw [hA.isClosed.closure_eq] at h
  exact ⟨(e.image _).trans (Homeomorph.setCongr h)⟩

/-- The boundary of a compact convex set with a point inside is homeomorphic to a sphere. -/
theorem frontier_convex_homeomorph_sphere (hc : Convex ℝ A) (hA : IsCompact A)
    (hi : (interior A).Nonempty) : Nonempty (frontier A ≃ₜ sphere (0 : E³) 1) := by
  obtain ⟨e, -, -, h⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hA.isBounded
  exact ⟨(e.image _).trans (Homeomorph.setCongr h)⟩

/-- A product with a circle is homeomorphic to no convex set. -/
theorem isEmpty_homeomorph_convex {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty Y] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] (e : X ≃ₜ Y × Circle) {B : Set E} (hB : Convex ℝ B) :
    IsEmpty (X ≃ₜ B) := by
  refine ⟨fun f => ?_⟩
  have g := e.symm.trans f
  have := hB.contractibleSpace ⟨_, (g (Classical.arbitrary _)).2⟩
  have : ContractibleSpace (Y × Circle) := g.contractibleSpace
  exact not_contractibleSpace_circle (contractibleSpace_snd (X := Y))

/-- A homeomorphism of the plane that takes a compact convex set with a point inside to the unit
disc. -/
theorem exists_homeomorph_disc (hc : Convex ℝ P) (hP : IsCompact P) (hi : (interior P).Nonempty) :
    ∃ e : ℝ × ℝ ≃ₜ ℝ × ℝ, e '' P = disc (0, 0) 1 ∧ e '' frontier P = rim (0, 0) 1 := by
  obtain ⟨e, -, h, k⟩ := exists_homeomorph_image_eq hc hi
    (NormedSpace.isVonNBounded_of_isBounded ℝ hP.isBounded) (convex_disc (0, 0) 1)
    ⟨_, center_mem_interior_disc (0, 0) one_pos⟩
    (NormedSpace.isVonNBounded_of_isBounded ℝ (isCompact_disc (0, 0) one_pos).isBounded)
  rw [hP.isClosed.closure_eq, (isClosed_disc _ _).closure_eq] at h
  rw [frontier_disc _ one_pos] at k
  exact ⟨e, h, k⟩

/-- **A convex profile that misses the axis gives a solid torus**: a washer, a tyre, a ring of any
convex section. -/
theorem revolved_convex_homeomorph (hc : Convex ℝ P) (hP : IsCompact P)
    (hi : (interior P).Nonempty) (h : ∀ p ∈ P, 0 < p.1) :
    Nonempty (revolved P ≃ₜ closedBall (0 : ℂ) 1 × Circle) := by
  obtain ⟨e, k, -⟩ := exists_homeomorph_disc hc hP hi
  exact ⟨(revolvedHomeomorph P h).trans ((((e.image P).trans (Homeomorph.setCongr k)).trans
    (discHomeomorph _ one_pos)).prodCongr (Homeomorph.refl _))⟩

/-- The boundary of such a solid is a closed torus. -/
theorem frontier_revolved_convex_homeomorph (hc : Convex ℝ P) (hP : IsCompact P)
    (hi : (interior P).Nonempty) (h : ∀ p ∈ P, 0 < p.1) :
    Nonempty (frontier (revolved P) ≃ₜ Circle × Circle) := by
  obtain ⟨e, -, k⟩ := exists_homeomorph_disc hc hP hi
  rw [frontier_revolved hP.isClosed h]
  exact ⟨(revolvedHomeomorph _ fun p hp => h p (hP.isClosed.frontier_subset hp)).trans
    ((((e.image _).trans (Homeomorph.setCongr k)).trans
      (rimHomeomorph _ one_pos)).prodCongr (Homeomorph.refl _))⟩

end Shapes
