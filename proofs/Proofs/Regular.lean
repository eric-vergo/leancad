import Proofs.Meaning

/-!
# Regularized point sets of tame recipes

In this file we prove the statements about the regularized point set of a recipe whose surfaces
are tame (`Solid.Tame`): its boundary has no volume, so regularizing keeps the volume, and
regularizing once at the end is regularizing after every Boolean operation.

The boundary of the point set of a tame recipe lies on its surfaces, a closed set of volume zero
(`Solid.seams`). The rest is the topology of sets whose boundary is nowhere dense.

## Main definitions

* `LeanKernel.Solid.seams`: the points of space on a surface of a recipe.

## Main statements

* `LeanKernel.closure_interior_union`, `LeanKernel.closure_interior_inter`,
  `LeanKernel.closure_interior_diff`: the closure of the interior of a union, an intersection and
  a difference of sets, from the closures of the interiors of the sets.
* `LeanKernel.Solid.frontier_points_subset`: the boundary of the point set of a tame recipe lies
  on its surfaces.
* `LeanKernel.Spec.nullFrontier_holds`, `LeanKernel.Spec.regularVolume_holds`,
  `LeanKernel.Spec.regularBooleans_holds`: the three statements of `Proofs/Meaning.lean`.

## Tags

regularized set, regular closed set, nowhere dense, boundary, CSG
-/

open MeasureTheory Set

namespace LeanKernel

/-! ### Sets whose boundary is nowhere dense -/

section Regular

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

/-- The closure of the interior of a union of two sets whose boundaries are nowhere dense is the
union of the closures of their interiors. -/
theorem closure_interior_union (hA : IsNowhereDense (frontier A))
    (hB : IsNowhereDense (frontier B)) :
    closure (interior (A ∪ B)) = closure (interior A) ∪ closure (interior B) := by
  refine subset_antisymm ?_ (union_subset (closure_mono (interior_mono subset_union_left))
    (closure_mono (interior_mono subset_union_right)))
  rw [← closure_union]
  refine closure_minimal (fun y hy => ?_) isClosed_closure
  refine mem_closure_iff.2 fun o ho yo => ?_
  have e : interior (frontier A ∪ frontier B) = ∅ := by
    rw [interior_union_isClosed_of_interior_empty isClosed_frontier
      (isClosed_frontier.isNowhereDense_iff.1 hB)]
    exact isClosed_frontier.isNowhereDense_iff.1 hA
  have n : ¬ o ∩ interior (A ∪ B) ⊆ frontier A ∪ frontier B := fun s => by
    have m := interior_maximal s (ho.inter isOpen_interior) ⟨yo, hy⟩
    rw [e] at m
    exact m
  obtain ⟨z, ⟨zo, zi⟩, zn⟩ := not_subset.1 n
  rw [mem_union, not_or] at zn
  rcases interior_subset zi with za | zb
  · exact ⟨z, zo, .inl ((self_sdiff_frontier A).subset ⟨za, zn.1⟩)⟩
  · exact ⟨z, zo, .inr ((self_sdiff_frontier B).subset ⟨zb, zn.2⟩)⟩

/-- The closure of the interior of an intersection is that of the intersection of the closures of
the interiors. -/
theorem closure_interior_inter (A B : Set X) : closure (interior (A ∩ B)) =
    closure (interior (closure (interior A) ∩ closure (interior B))) := by
  refine subset_antisymm (closure_mono ?_) (closure_minimal (fun x hx => ?_) isClosed_closure)
  · rw [interior_inter]
    exact interior_maximal (inter_subset_inter subset_closure subset_closure)
      (isOpen_interior.inter isOpen_interior)
  · rw [interior_inter] at hx
    refine mem_closure_iff.2 fun o ho xo => ?_
    obtain ⟨y, ⟨⟨yo, -⟩, yb⟩, ya⟩ := mem_closure_iff.1 (interior_subset hx.1) _
      ((ho.inter isOpen_interior).inter isOpen_interior) ⟨⟨xo, hx.1⟩, hx.2⟩
    obtain ⟨z, ⟨zo, za⟩, zb⟩ :=
      mem_closure_iff.1 (interior_subset yb) _ (ho.inter isOpen_interior) ⟨yo, ya⟩
    exact ⟨z, zo, by rw [interior_inter]; exact ⟨za, zb⟩⟩

/-- The closure of the interior of a difference, where the boundary of the set taken away is
nowhere dense, is that of the difference of the closures of the interiors. -/
theorem closure_interior_diff (A : Set X) (hB : IsNowhereDense (frontier B)) :
    closure (interior (A \ B)) =
    closure (interior (closure (interior A) \ closure (interior B))) := by
  refine subset_antisymm (closure_mono ?_) (closure_minimal (fun x hx => ?_) isClosed_closure)
  · refine interior_maximal
      (fun y hy => ⟨subset_closure (interior_mono sdiff_subset hy), fun yb => ?_⟩) isOpen_interior
    obtain ⟨z, zi, zb⟩ := mem_closure_iff.1 yb _ isOpen_interior hy
    exact (interior_subset zi).2 (interior_subset zb)
  · refine mem_closure_iff.2 fun o ho xo => ?_
    set U := interior (closure (interior A) \ closure (interior B))
    obtain ⟨y, ⟨yo, yu⟩, ya⟩ :=
      mem_closure_iff.1 (interior_subset hx).1 _ (ho.inter isOpen_interior) ⟨xo, hx⟩
    have n : ¬ o ∩ U ∩ interior A ⊆ closure B := fun s => by
      have f : o ∩ U ∩ interior A ⊆ frontier B :=
        fun z hz => ⟨s hz, fun zb => (interior_subset hz.1.2).2 (subset_closure zb)⟩
      have m := interior_maximal f ((ho.inter isOpen_interior).inter isOpen_interior) ⟨⟨yo, yu⟩, ya⟩
      rw [isClosed_frontier.isNowhereDense_iff.1 hB] at m
      exact m
    obtain ⟨z, ⟨⟨zo, -⟩, za⟩, zb⟩ := not_subset.1 n
    refine ⟨z, zo, interior_maximal (t := interior A ∩ (closure B)ᶜ) (fun w hw => ?_)
      (isOpen_interior.inter isClosed_closure.isOpen_compl) ⟨za, zb⟩⟩
    exact ⟨interior_subset hw.1, fun wb => hw.2 (subset_closure wb)⟩

end Regular

/-! ### The boundary of a tame recipe -/

/-- The points on a tame surface are a closed set. -/
theorem Surf.Tame.isClosed_on {f : Surf} (h : f.Tame) :
    IsClosed {x : Space | f.sideAt (coords x) = 0} := by
  have e : {x : Space | f.sideAt (coords x) = 0} =
      ({x : Space | f.sideAt (coords x) < 0} ∪ {x : Space | 0 < f.sideAt (coords x)})ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_union, not_or, not_lt]
    exact ⟨fun h => by simp [h], fun h => le_antisymm h.2 h.1⟩
  rw [e]
  exact (h.isOpen_inside.union h.isOpen_outside).isClosed_compl

/-- The points inside a tame surface or on it are a closed set. -/
theorem Surf.Tame.isClosed_points {f : Surf} (h : f.Tame) : IsClosed f.points := by
  have e : f.points = {x : Space | 0 < f.sideAt (coords x)}ᶜ := by
    ext x
    simp only [Surf.points, mem_ofPred_eq, mem_compl_iff, not_lt]
  rw [e]
  exact h.isOpen_outside.isClosed_compl

/-- The boundary of the points inside a tame surface or on it lies on the surface. -/
theorem Surf.Tame.frontier_points_subset {f : Surf} (h : f.Tame) :
    frontier f.points ⊆ {x : Space | f.sideAt (coords x) = 0} := by
  have i : {y : Space | f.sideAt (coords y) < 0} ⊆ interior f.points :=
    interior_maximal (fun y (hy : f.sideAt (coords y) < 0) => le_of_lt hy) h.isOpen_inside
  intro x hx
  rw [frontier, h.isClosed_points.closure_eq] at hx
  by_contra n
  exact hx.2 (i (lt_of_le_of_ne hx.1 n))

/-- The points of space on a surface of a recipe. -/
def Solid.seams (s : Solid) : Set Space := ⋃ f ∈ s.surfsOf, {x : Space | f.sideAt (coords x) = 0}

/-- The points on a surface of a recipe whose surfaces are those of two recipes are the points on
a surface of either. -/
theorem Solid.seams_of_append {s a b : Solid} (h : s.surfsOf = a.surfsOf ++ b.surfsOf) :
    s.seams = a.seams ∪ b.seams := by
  ext x
  simp only [Solid.seams, h, mem_iUnion₂, List.mem_append, mem_union]
  constructor
  · rintro ⟨f, hf | hf, m⟩
    exacts [.inl ⟨f, hf, m⟩, .inr ⟨f, hf, m⟩]
  · rintro (⟨f, hf, m⟩ | ⟨f, hf, m⟩)
    exacts [⟨f, .inl hf, m⟩, ⟨f, .inr hf, m⟩]

/-- The boundary of the point set of a tame recipe lies on the surfaces of the recipe. -/
theorem Solid.frontier_points_subset : ∀ {s : Solid}, s.Tame → frontier s.points ⊆ s.seams
  | .prim sides box, h => by
    induction sides with
    | nil => simp [Solid.points]
    | cons a l ih =>
      have e : (Solid.prim (a :: l) box).points =
          (if a.2 then a.1.pointsᶜ else a.1.points) ∩ (Solid.prim l box).points := by
        ext x
        simp only [Solid.points, List.forall_mem_cons, mem_ofPred_eq, mem_inter_iff]
        cases a.2 <;> rfl
      have ha : a.1.Tame := h _ List.mem_cons_self
      have hl : (Solid.prim l box).Tame := fun f hf => h f (List.mem_cons_of_mem _ hf)
      have fa : frontier (if a.2 then a.1.pointsᶜ else a.1.points) ⊆
          {x : Space | a.1.sideAt (coords x) = 0} := by
        cases a.2
        · exact ha.frontier_points_subset
        · rw [ite_eq_left rfl, frontier_compl]; exact ha.frontier_points_subset
      rw [e]
      intro x hx
      rcases frontier_inter_subset _ _ hx with k | k
      · exact mem_iUnion₂.2 ⟨a.1, List.mem_cons_self, fa k.1⟩
      · obtain ⟨f, hf, m⟩ := mem_iUnion₂.1 (ih hl k.2)
        exact mem_iUnion₂.2 ⟨f, List.mem_cons_of_mem _ hf, m⟩
  | .union a b, h => by
    have ha := Solid.frontier_points_subset (s := a) fun f hf => h f (List.mem_append_left _ hf)
    have hb := Solid.frontier_points_subset (s := b) fun f hf => h f (List.mem_append_right _ hf)
    rw [Solid.seams_of_append (a := a) (b := b) rfl]
    exact (frontier_union_subset _ _).trans
      (union_subset_union (inter_subset_left.trans ha) (inter_subset_right.trans hb))
  | .inter a b, h => by
    have ha := Solid.frontier_points_subset (s := a) fun f hf => h f (List.mem_append_left _ hf)
    have hb := Solid.frontier_points_subset (s := b) fun f hf => h f (List.mem_append_right _ hf)
    rw [Solid.seams_of_append (a := a) (b := b) rfl]
    exact (frontier_inter_subset _ _).trans
      (union_subset_union (inter_subset_left.trans ha) (inter_subset_right.trans hb))
  | .diff a b, h => by
    have ha := Solid.frontier_points_subset (s := a) fun f hf => h f (List.mem_append_left _ hf)
    have hb := Solid.frontier_points_subset (s := b) fun f hf => h f (List.mem_append_right _ hf)
    have e : (Solid.diff a b).points = a.points ∩ b.pointsᶜ := rfl
    rw [Solid.seams_of_append (a := a) (b := b) rfl, e]
    refine (frontier_inter_subset _ _).trans
      (union_subset_union (inter_subset_left.trans ha) (inter_subset_right.trans ?_))
    rw [frontier_compl]
    exact hb
  | .refused _, _ => by simp [Solid.points]
  | .note _ s, h => Solid.frontier_points_subset (s := s) h

/-- The points on the surfaces of a tame recipe are a closed set. -/
theorem Solid.Tame.isClosed_seams {s : Solid} (h : s.Tame) : IsClosed s.seams :=
  (List.finite_toSet s.surfsOf).isClosed_biUnion fun f hf => (h f hf).isClosed_on

/-- The points on the surfaces of a tame recipe have volume zero. -/
theorem Solid.Tame.volume_seams {s : Solid} (h : s.Tame) : volume s.seams = 0 :=
  (measure_biUnion_null_iff (List.finite_toSet s.surfsOf).countable).2 fun f hf =>
    (h f hf).volume_on

theorem Spec.nullFrontier_holds : Spec.nullFrontier := fun _ h =>
  ⟨(IsNowhereDense.of_isClosed_null h.isClosed_seams h.volume_seams).mono
      (Solid.frontier_points_subset h),
    measure_mono_null (Solid.frontier_points_subset h) h.volume_seams⟩

theorem Spec.regularVolume_holds : Spec.regularVolume := by
  intro s h
  have z := (Spec.nullFrontier_holds s h).2
  refine le_antisymm ?_ ?_
  · refine (measure_mono (t := s.points ∪ frontier s.points) ?_).trans
      ((measure_union_le _ _).trans (by rw [z, add_zero]))
    intro x hx
    have hx' : x ∈ closure s.points := closure_mono interior_subset hx
    by_cases m : x ∈ s.points
    · exact .inl m
    · exact .inr ⟨hx', fun i => m (interior_subset i)⟩
  · refine (measure_mono (t := s.regular ∪ frontier s.points) ?_).trans
      ((measure_union_le _ _).trans (by rw [z, add_zero]))
    intro x hx
    by_cases m : x ∈ interior s.points
    · exact .inl (subset_closure m)
    · exact .inr ⟨subset_closure hx, m⟩

theorem Spec.regularBooleans_holds : Spec.regularBooleans := fun a b ha hb =>
  have na := (Spec.nullFrontier_holds a ha).1
  have nb := (Spec.nullFrontier_holds b hb).1
  ⟨closure_interior_union na nb, closure_interior_inter _ _, closure_interior_diff _ nb⟩

end LeanKernel
