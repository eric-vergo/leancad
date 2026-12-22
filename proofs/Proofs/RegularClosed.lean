import Proofs.Regular

/-!
# Regular closed sets, and the regularized point set in general

In this file we collect what holds of every regularized point set (`Solid.regular`), whatever the
recipe is made of. The regularized point set is the closure of an interior, so it is *regular
closed*: it is the closure of its own interior. Its boundary lies on the boundary of the point set,
and away from that boundary the two sets have the same points.

Two uses come up again and again, and each has a theorem of its own.

* To identify the regularized point set, it is enough to know the point set up to a set of volume
  zero (`Solid.regular_eq_of_ae`). So a recipe that cuts a region into pieces, and holds or leaves
  out some of the points on the cuts, has the regularized point set of the region.
* A closed point set each of whose points is a limit of interior points is its own regularized
  point set (`Solid.regular_eq_points`).

Mathlib has no name for a regular closed set; we write the equation `closure (interior A) = A`.

## Main statements

* `LeanKernel.frontier_closure_interior_subset`: regularizing a set adds nothing to its boundary.
* `LeanKernel.mem_closure_interior_iff`: off the boundary of a set, regularizing changes nothing.
* `LeanKernel.closure_interior_eq_of_ae`: two sets that differ by a set of volume zero, and whose
  boundaries have volume zero, have the same regularization.
* `LeanKernel.Solid.closure_interior_regular`, `LeanKernel.Solid.frontier_regular_subset`,
  `LeanKernel.Solid.isCompact_regular`: the regularized point set is regular closed, its boundary
  lies on that of the point set, and it is compact when the point set is bounded.
* `LeanKernel.Solid.mem_regular_iff_of_notMem_seams`: for a tame recipe, a point on none of the
  surfaces is in the point set just when it is in the regularized point set.
* `LeanKernel.Solid.regular_eq_of_ae`, `LeanKernel.Solid.regular_eq_points`: the two uses above.
* `LeanKernel.Solid.regular_eq_preimage_body`: the regularized point set in coordinates.

## Tags

regular closed set, regularized set, frontier, null set, compact
-/

open MeasureTheory Set

namespace LeanKernel

/-! ### Regular closed sets -/

section Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A B : Set X}

/-- A closed set each of whose points is a limit of interior points is regular closed. -/
theorem closure_interior_eq_of_subset (hA : IsClosed A) (h : A ⊆ closure (interior A)) :
    closure (interior A) = A :=
  (closure_minimal interior_subset hA).antisymm h

/-- The closure of an open set is regular closed. -/
theorem closure_interior_closure_of_isOpen (hA : IsOpen A) :
    closure (interior (closure A)) = closure A :=
  closure_interior_eq_of_subset isClosed_closure
    (closure_mono (interior_maximal subset_closure hA))

/-- The boundary of the closure of the interior of a set lies on the boundary of the set. -/
theorem frontier_closure_interior_subset : frontier (closure (interior A)) ⊆ frontier A := by
  intro x hx
  rw [frontier, closure_closure] at hx
  exact ⟨closure_mono interior_subset hx.1,
    fun i => hx.2 (interior_maximal subset_closure isOpen_interior i)⟩

/-- A point that is not on the boundary of a set is in the set just when it is in the closure of
the interior. -/
theorem mem_closure_interior_iff {x : X} (hx : x ∉ frontier A) :
    x ∈ closure (interior A) ↔ x ∈ A := by
  constructor
  · intro h
    by_contra n
    exact hx ⟨closure_mono interior_subset h, fun i => n (interior_subset i)⟩
  · intro h
    by_contra n
    exact hx ⟨subset_closure h, fun i => n (subset_closure i)⟩

/-- A homeomorphism carries the closure of the interior of a set to that of its image. -/
theorem _root_.Homeomorph.image_closure_interior (e : X ≃ₜ Y) (A : Set X) :
    e '' closure (interior A) = closure (interior (e '' A)) := by
  rw [e.image_closure, e.image_interior]

/-- The preimage by a homeomorphism of the closure of the interior of a set is that of the
preimage. -/
theorem _root_.Homeomorph.preimage_closure_interior (e : X ≃ₜ Y) (A : Set Y) :
    e ⁻¹' closure (interior A) = closure (interior (e ⁻¹' A)) := by
  rw [e.preimage_closure, e.preimage_interior]

/-- Let the boundary of `B` have measure zero, for a measure that gives every nonempty open set a
positive value. If a set lies in `B` but for a set of measure zero, the closure of its interior
lies in the closure of the interior of `B`. -/
theorem closure_interior_subset_of_ae [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    (hB : μ (frontier B) = 0) (h : A ≤ᵐ[μ] B) : closure (interior A) ⊆ closure (interior B) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra n
  have o : IsOpen (interior A \ closure (interior B)) := isOpen_interior.sdiff isClosed_closure
  refine (o.measure_pos μ ⟨x, hx, n⟩).ne' (measure_mono_null (t := A \ B ∪ frontier B) ?_
    (measure_union_null (ae_subset.1 h) hB))
  rintro y ⟨ya, yb⟩
  by_cases m : y ∈ B
  · exact .inr ⟨subset_closure m, fun i => yb (subset_closure i)⟩
  · exact .inl ⟨interior_subset ya, m⟩

/-- Two sets that differ by a set of measure zero, and whose boundaries have measure zero, have
the same closure of the interior, for a measure that gives every nonempty open set a positive
value. -/
theorem closure_interior_eq_of_ae [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    (hA : μ (frontier A) = 0) (hB : μ (frontier B) = 0) (h : A =ᵐ[μ] B) :
    closure (interior A) = closure (interior B) :=
  (closure_interior_subset_of_ae hB h.subset).antisymm (closure_interior_subset_of_ae hA h.symm.subset)

end Topology

/-! ### The regularized point set of a recipe -/

namespace Solid

variable {s t : Solid}

/-- The regularized point set is regular closed: it is the closure of its interior. -/
theorem closure_interior_regular (s : Solid) : closure (interior s.regular) = s.regular :=
  closure_interior_idem

/-- The interior of the point set lies in the interior of the regularized point set. -/
theorem interior_points_subset (s : Solid) : interior s.points ⊆ interior s.regular :=
  interior_maximal subset_closure isOpen_interior

/-- The regularized point set lies in the closure of the point set. -/
theorem regular_subset_closure (s : Solid) : s.regular ⊆ closure s.points :=
  closure_mono interior_subset

/-- A recipe whose point set is closed holds its regularized point set. -/
theorem regular_subset_points (h : IsClosed s.points) : s.regular ⊆ s.points :=
  closure_minimal interior_subset h

/-- A closed point set each of whose points is a limit of interior points is its own regularized
point set. -/
theorem regular_eq_points (h : IsClosed s.points) (k : s.points ⊆ closure (interior s.points)) :
    s.regular = s.points :=
  closure_interior_eq_of_subset h k

/-- The boundary of the regularized point set lies on the boundary of the point set. -/
theorem frontier_regular_subset (s : Solid) : frontier s.regular ⊆ frontier s.points :=
  frontier_closure_interior_subset

/-- The boundary of the regularized point set of a tame recipe lies on its surfaces. -/
theorem frontier_regular_subset_seams (h : s.Tame) : frontier s.regular ⊆ s.seams :=
  s.frontier_regular_subset.trans (frontier_points_subset h)

/-- The boundary of the regularized point set of a tame recipe has volume zero. -/
theorem volume_frontier_regular (h : s.Tame) : volume (frontier s.regular) = 0 :=
  measure_mono_null (frontier_regular_subset_seams h) h.volume_seams

/-- The regularized point set of a bounded recipe is bounded. -/
theorem isBounded_regular (h : Bornology.IsBounded s.points) : Bornology.IsBounded s.regular :=
  h.closure.subset s.regular_subset_closure

/-- The regularized point set of a bounded recipe is compact. -/
theorem isCompact_regular (h : Bornology.IsBounded s.points) : IsCompact s.regular :=
  Metric.isCompact_of_isClosed_isBounded s.isClosed_regular (isBounded_regular h)

/-- A point on none of the surfaces of a tame recipe is in the point set just when it is in the
regularized point set. -/
theorem mem_regular_iff_of_notMem_seams (h : s.Tame) {x : Space} (hx : x ∉ s.seams) :
    x ∈ s.regular ↔ x ∈ s.points :=
  mem_closure_interior_iff fun k => hx (frontier_points_subset h k)

/-- The point set and the regularized point set of a tame recipe differ by a set of volume
zero. -/
theorem regular_ae_eq_points (h : s.Tame) : s.regular =ᵐ[volume] s.points := by
  refine (measure_eq_zero_iff_ae_notMem.1 h.volume_seams).mono fun x hx => ?_
  exact mem_regular_iff_of_notMem_seams h hx

/-- Let the point set of a tame recipe differ from a set `A` by a set of volume zero, and let the
boundary of `A` have volume zero. Then the regularized point set is the closure of the interior of
`A`. -/
theorem regular_eq_of_ae (h : s.Tame) {A : Set Space} (hA : volume (frontier A) = 0)
    (e : s.points =ᵐ[volume] A) : s.regular = closure (interior A) :=
  closure_interior_eq_of_ae (measure_mono_null (frontier_points_subset h) h.volume_seams) hA e

/-- Two tame recipes whose point sets differ by a set of volume zero have the same regularized
point set. -/
theorem regular_eq_regular_of_ae (hs : s.Tame) (ht : t.Tame)
    (e : s.points =ᵐ[volume] t.points) : s.regular = t.regular :=
  regular_eq_of_ae hs (measure_mono_null (frontier_points_subset ht) ht.volume_seams) e

/-- The regularized point set of a recipe is the closure of the interior of its point set in
coordinates, read through the coordinates of Euclidean space. -/
theorem regular_eq_preimage_body (s : Solid) :
    s.regular = (WithLp.ofLp : Space → R3) ⁻¹' closure (interior s.body) := by
  rw [regular, points_eq_preimage_body]
  exact ((PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).preimage_closure_interior s.body).symm

/-- The regularized point set of an intersection does not depend on the order of the two. -/
theorem regular_inter_comm (a b : Solid) : (a ∩ b).regular = (b ∩ a).regular :=
  congrArg (fun A => closure (interior A)) (inter_comm a.points b.points)

/-- The regularized point set of a union does not depend on the order of the two. -/
theorem regular_union_comm (a b : Solid) : (a ∪ b).regular = (b ∪ a).regular :=
  congrArg (fun A => closure (interior A)) (union_comm a.points b.points)

/-- The regularized point set of a part of a recipe lies in that of the whole, where the point set
does. -/
theorem regular_mono (h : s.points ⊆ t.points) : s.regular ⊆ t.regular :=
  closure_mono (interior_mono h)

/-- A refused part has an empty regularized point set. -/
theorem regular_refused (why : Refusal) : (Solid.refused why).regular = ∅ := by
  simp [regular, points]

end Solid

end LeanKernel
