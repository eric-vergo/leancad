import Proofs.RegularClosed

/-!
# A set cut in two, and what regularizing leaves of it

A set `B` cuts a set `A` into `A ∩ B` and `A \ B`. In this file we prove what holds of the closures of the interiors of
the two pieces, in any topological space: they make up the closure of the interior of `A`, they have no interior point in
common, and the points that they share lie on the boundary of `B`. Only the union asks something, and only of `B`: that
its boundary is nowhere dense.

## Main statements

* `LeanKernel.closure_interior_inter_union_diff`: the two pieces together are the whole.
* `LeanKernel.disjoint_interior_pieces`: no point is interior to both pieces.
* `LeanKernel.pieces_inter_subset_frontier`: what the two pieces share lies on the boundary of `B`.
* `LeanKernel.closure_interior_inter_eq_empty_iff`: the piece in `B` is empty just when the regularized sets have no
  interior point in common.

## Tags

regularized set, nowhere dense, boundary, partition
-/

open Set

namespace LeanKernel

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

/-- The closures of the interiors of `A ∩ B` and `A \ B` make up that of `A`, where the boundary of `B` is nowhere
dense. -/
theorem closure_interior_inter_union_diff (A : Set X) (hB : IsNowhereDense (frontier B)) :
    closure (interior (A ∩ B)) ∪ closure (interior (A \ B)) = closure (interior A) := by
  refine (union_subset (closure_mono (interior_mono inter_subset_left))
    (closure_mono (interior_mono sdiff_subset))).antisymm ?_
  rw [← closure_union]
  refine closure_minimal (fun y hy => mem_closure_iff.2 fun o ho yo => ?_) isClosed_closure
  have n : ¬ o ∩ interior A ⊆ frontier B := fun s => by
    have m := interior_maximal s (ho.inter isOpen_interior) ⟨yo, hy⟩
    rw [isClosed_frontier.isNowhereDense_iff.1 hB] at m
    exact m
  obtain ⟨z, ⟨zo, za⟩, zn⟩ := not_subset.1 n
  refine ⟨z, zo, ?_⟩
  by_cases zb : z ∈ closure B
  · have zi : z ∈ interior B := by
      by_contra k
      exact zn ⟨zb, k⟩
    exact .inl (by rw [interior_inter]; exact ⟨za, zi⟩)
  · exact .inr (interior_maximal (t := interior A ∩ (closure B)ᶜ)
      (fun w hw => show w ∈ A \ B from ⟨interior_subset hw.1, fun wb => hw.2 (subset_closure wb)⟩)
      (isOpen_interior.inter isClosed_closure.isOpen_compl) ⟨za, zb⟩)

/-- No point is interior to the closures of the interiors of both of two sets without a common point. -/
theorem disjoint_interior_closure_interior {P Q : Set X} (h : Disjoint P Q) :
    Disjoint (interior (closure (interior P))) (interior (closure (interior Q))) := by
  refine disjoint_left.2 fun x hp hq => ?_
  obtain ⟨y, yq, yp⟩ := mem_closure_iff.1 (interior_subset hp) _ isOpen_interior hq
  obtain ⟨z, zp, zq⟩ := mem_closure_iff.1 (interior_subset yq) _ isOpen_interior yp
  exact disjoint_left.1 h (interior_subset zp) (interior_subset zq)

/-- No point is interior to the closures of the interiors of both `A ∩ B` and `A \ B`. -/
theorem disjoint_interior_pieces (A B : Set X) : Disjoint (interior (closure (interior (A ∩ B))))
    (interior (closure (interior (A \ B)))) :=
  disjoint_interior_closure_interior (disjoint_sdiff_right.mono_left inter_subset_right)

/-- The points that the closures of the interiors of `A ∩ B` and `A \ B` share lie on the boundary of `B`. -/
theorem pieces_inter_subset_frontier (A B : Set X) :
    closure (interior (A ∩ B)) ∩ closure (interior (A \ B)) ⊆ frontier B := by
  rw [frontier_eq_closure_inter_closure]
  exact inter_subset_inter (closure_mono (interior_subset.trans inter_subset_right))
    (closure_mono (interior_subset.trans fun _ h => h.2))

/-- The closure of the interior of `A ∩ B` is empty just when no point is interior to those of both `A` and `B`. -/
theorem closure_interior_inter_eq_empty_iff (A B : Set X) : closure (interior (A ∩ B)) = ∅ ↔
    Disjoint (interior (closure (interior A))) (interior (closure (interior B))) := by
  rw [closure_empty_iff, interior_inter]
  constructor
  · intro h
    refine disjoint_left.2 fun x ha hb => ?_
    obtain ⟨y, yb, ya⟩ := mem_closure_iff.1 (interior_subset ha) _ isOpen_interior hb
    obtain ⟨z, za, zb⟩ := mem_closure_iff.1 (interior_subset yb) _ isOpen_interior ya
    exact notMem_empty z (h ▸ ⟨za, zb⟩)
  · intro h
    exact eq_empty_of_forall_notMem fun x hx => disjoint_left.1 h
      (interior_maximal subset_closure isOpen_interior hx.1)
      (interior_maximal subset_closure isOpen_interior hx.2)

end LeanKernel
