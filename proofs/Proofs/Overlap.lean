import LeanKernel.Overlap
import Proofs.Bare
import Proofs.Split.Sets

/-!
# Bodies that their recipes show to be apart

The volumes of the bodies of a part are added up only where no two of them overlap. In this file we prove what the recipes alone
tell of that: two solids of which one is a part of a solid that the other was cut by have no point in common, and no point is interior
to both of their regularized point sets. It holds for all recipes, and nothing is asked of their numbers.

## Main statements

* `LeanKernel.Spec.partsApart`: what `Solid.partsFrom` shows.

## Tags

bodies, overlap, regularized set
-/

open Set

namespace LeanKernel

namespace Spec

/-- Two solids that their recipes show to be apart have no point in common, and none that is interior to both bodies. -/
def partsApart : Prop := ∀ s t : Solid, s.partsFrom t = true →
  Disjoint s.points t.points ∧ Disjoint (interior s.regular) (interior t.regular)

end Spec

namespace Solid

theorem points_subset_of_mem_around {s u : Solid} (h : u ∈ s.around) : s.points ⊆ u.points := by
  induction s with
  | prim | union | refused =>
    obtain rfl := List.mem_singleton.1 h
    exact (points_bare _).ge
  | note n s ih => exact ih h
  | inter a b iha ihb =>
    rcases List.mem_cons.1 h with rfl | h
    · exact (points_bare _).ge
    · rcases List.mem_append.1 h with h | h
      · exact inter_subset_left.trans (iha h)
      · exact inter_subset_right.trans (ihb h)
  | diff a b iha _ =>
    rcases List.mem_cons.1 h with rfl | h
    · exact (points_bare _).ge
    · exact sdiff_subset.trans (iha h)

theorem points_subset_of_mem_members {s u : Solid} (h : u ∈ s.members) : u.points ⊆ s.points := by
  induction s with
  | prim | inter | diff | refused =>
    obtain rfl := List.mem_singleton.1 h
    exact (points_bare _).le
  | note n s ih => exact ih h
  | union a b iha ihb =>
    rcases List.mem_cons.1 h with rfl | h
    · exact (points_bare _).le
    · rcases List.mem_append.1 h with h | h
      · exact (iha h).trans subset_union_left
      · exact (ihb h).trans subset_union_right

theorem disjoint_points_of_mem_shut {s u : Solid} (h : u ∈ s.shut) : Disjoint s.points u.points := by
  induction s with
  | prim | union | refused => cases h
  | note n s ih => exact ih h
  | inter a b iha ihb =>
    rcases List.mem_append.1 h with h | h
    · exact (iha h).mono_left inter_subset_left
    · exact (ihb h).mono_left inter_subset_right
  | diff a b iha _ =>
    rcases List.mem_append.1 h with h | h
    · exact disjoint_sdiff_left.mono_right (points_subset_of_mem_members h)
    · exact (iha h).mono_left sdiff_subset

private theorem disjoint_points {s t : Solid} (h : s.around.any (t.shut.contains ·) = true) : Disjoint s.points t.points := by
  obtain ⟨u, hs, ht⟩ := List.any_eq_true.1 h
  exact (disjoint_points_of_mem_shut (by simpa using ht)).symm.mono_left (points_subset_of_mem_around hs)

end Solid

theorem Spec.partsApart_holds : Spec.partsApart := fun s t h => by
  have d : Disjoint s.points t.points := by
    rcases Bool.or_eq_true_iff.1 h with h | h
    exacts [Solid.disjoint_points h, (Solid.disjoint_points h).symm]
  exact ⟨d, disjoint_interior_closure_interior d⟩

end LeanKernel
