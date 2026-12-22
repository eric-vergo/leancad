import Proofs.RegularClosed
import Proofs.Points
import Proofs.Proper

/-!
# The regularized layer: its own facts, and the kernel's point test

In this file we prove the statements of `Proofs/Meaning.lean` about the regularized point set of any
recipe, and that the kernel's test of a point is a test of the regularized point set away from the
surfaces of the recipe.

The general facts are in `Proofs/RegularClosed.lean`. The kernel's test of a point is proved for the
point set (`Spec.pointTest_holds`) with a condition on the surfaces of which the recipe takes the
outside; those are among the surfaces of the recipe (`Solid.mem_surfsOf_of_mem_flipped`).

## Main statements

* `LeanKernel.Spec.regularClosed_holds`, `LeanKernel.Spec.regularFrontier_holds`,
  `LeanKernel.Spec.regularCompact_holds`, `LeanKernel.Spec.regularAgrees_holds`,
  `LeanKernel.Spec.regularPointTest_holds`: the statements of these names.
* `LeanKernel.Solid.notMem_seams_iff`: a fit point of the kernel is on none of the surfaces of a fit
  recipe just when the kernel's exact side is zero for none of them.

## Tags

regularized set, membership test, exact side, specification
-/

namespace LeanKernel

/-- A surface of which a recipe takes the outside is one of the surfaces of the recipe. -/
theorem Solid.mem_surfsOf_of_mem_flipped {f : Surf} : ∀ {s : Solid}, f ∈ s.flipped → f ∈ s.surfsOf
  | .prim _ _, h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact List.mem_map.2 ⟨x, (List.mem_filter.1 hx).1, rfl⟩
  | .union a b, h | .inter a b, h | .diff a b, h =>
    List.mem_append.2 ((List.mem_append.1 h).imp (mem_surfsOf_of_mem_flipped (s := a))
      (mem_surfsOf_of_mem_flipped (s := b)))
  | .refused _, h => nomatch h
  | .note _ s, h => mem_surfsOf_of_mem_flipped (s := s) h

/-- The kernel's exact side of a fit point from a fit surface is zero just when the point of space
that it denotes is on the surface. -/
theorem Surf.side_eq_zero_iff {f : Surf} {p : P3} (hf : f.Fit) (hp : p.Fit) :
    f.side p = 0 ↔ f.sideAt (coords p.toSpace) = 0 := by
  have z : ∀ σ : SignType, (σ : ℤ) = 0 ↔ σ = 0 := by decide
  rw [side_spec hf hp, coords_toSpace, z]

/-- A fit point of the kernel denotes a point on none of the surfaces of a fit recipe just when the
kernel's exact side of it is zero for none of them. -/
theorem Solid.notMem_seams_iff {s : Solid} {p : P3} (hs : s.Fit) (hp : p.Fit) :
    p.toSpace ∉ s.seams ↔ ∀ f ∈ s.surfsOf, f.side p ≠ 0 := by
  simp only [Solid.seams, Set.mem_iUnion₂, not_exists, Set.mem_ofPred_eq]
  exact forall₂_congr fun f hf => not_congr (Surf.side_eq_zero_iff (Solid.fit_of_mem hs hf) hp).symm

namespace Spec

theorem regularClosed_holds : regularClosed := Solid.closure_interior_regular

theorem regularFrontier_holds : regularFrontier := Solid.frontier_regular_subset

theorem regularCompact_holds : regularCompact := fun _ => Solid.isCompact_regular

theorem regularAgrees_holds : regularAgrees := fun _ _ hs hx =>
  Solid.mem_regular_iff_of_notMem_seams hs fun m => by
    obtain ⟨f, hf, h⟩ := Set.mem_iUnion₂.1 m
    exact hx f hf h

theorem regularPointTest_holds : regularPointTest := fun s p hs ht hp h =>
  (pointTest_holds s p hs hp fun f hf => h f (Solid.mem_surfsOf_of_mem_flipped hf)).trans
    (Solid.mem_regular_iff_of_notMem_seams ht ((Solid.notMem_seams_iff hs hp).2 h)).symm

end Spec

end LeanKernel
