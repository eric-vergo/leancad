import LeanKernel.Outlined
import Proofs.RegularLayer
import Proofs.Split.Bodies

/-!
# Which recipes can split a solid, and which bodies have an inside

The theorems about splits ask one thing of the tool, that its surfaces are tame (`Solid.Tame`). In this file we show that
the recipes a user writes meet it wherever the kernel accepts them (`Solid.no`): the half-space, the block, the ball, the
cylinder, the cone, the ring and the revolved polygon, and what unions, intersections, differences and names
make of them. For any recipe that is written out, the test `Solid.isTool` decides it.

The kinds of surface that are left out are those that `Surf.Tested` leaves out, for which no condition is stated: a turned
conic arc or cubic, and the offsets and rounds of an ellipse.

A body with no point is still a body in a list. `Solid.hasInside` tests that a given point is strictly inside a
solid, so that a count of bodies does not count an empty one.

## Main statements

* `LeanKernel.Solid.tame_of_isTool`: what the test `Solid.isTool` finds.
* `LeanKernel.Solid.tame_halfSpace`, `LeanKernel.Solid.tame_cylinder`, `LeanKernel.Solid.tame_frustum`,
  `LeanKernel.Solid.tame_ring`, `LeanKernel.Solid.tame_revolve`, `LeanKernel.Solid.tame_revolved`: the constructors, beside
  `LeanKernel.Solid.block_tame` and `LeanKernel.Solid.ball_tame`.
* `LeanKernel.Solid.mem_interior_of_hasInside`: what the test `Solid.hasInside` finds.

## Tags

tame, half-space, revolve, interior, decision procedure
-/

open MeasureTheory Set

namespace LeanKernel

namespace Solid

/-! ### The kinds of surface of a recipe -/

/-- Whether the kernel accepts the recipe `s` and every surface of it is of a kind in `Surf.Tested`. -/
def isTool (s : Solid) : Bool := s.no.isNone && s.surfsOf.all fun f => decide f.Tested

/-- A recipe that passes the test `Solid.isTool` is tame. -/
theorem tame_of_isTool {s : Solid} (h : s.isTool = true) : s.Tame := by
  simp only [isTool, Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, decide_eq_true_eq] at h
  exact tame_of_accepted h.1 h.2

/-- Every surface of the recipe is of a kind in `Surf.Tested`. -/
def Tested (s : Solid) : Prop := ∀ f ∈ s.surfsOf, f.Tested

theorem tested_of_bare {s t : Solid} (h : s.bare = t.bare) : s.Tested ↔ t.Tested := by
  unfold Tested
  rw [← s.surfsOf_bare, h, t.surfsOf_bare]

private theorem tested_unions : ∀ {l : List Solid}, (∀ s ∈ l, s.Tested) → (unions l).Tested
  | [], _ => by simp [unions, Tested, surfsOf, Surf.Tested]
  | [a], h => h a (by simp)
  | a :: b :: l, h => fun f hf => by
    rcases List.mem_append.1 (show f ∈ a.surfsOf ++ (unions (b :: l)).surfsOf from hf) with m | m
    · exact h a (by simp) f m
    · exact tested_unions (fun s hs => h s (List.mem_cons_of_mem _ hs)) f m

/-! ### The constructors -/

/-- A half-space with a normal that is not zero is tame. -/
theorem tame_halfSpace {n : P3} (d : Surd) (h : n.toSpace ≠ 0) : (halfSpace n d).Tame := by
  intro f hf
  obtain rfl : f = .plane n d := by simpa [halfSpace, surfsOf] using hf
  exact Surf.tame_plane d h

theorem tested_cylinder (p q : P3) (r : Surd) : (cylinder p q r).Tested := by
  unfold cylinder
  dsimp only
  split <;> simp [Tested, surfsOf, Surf.Tested]

/-- A cylinder that the kernel accepts is tame. -/
theorem tame_cylinder {p q : P3} {r : Surd} (h : (cylinder p q r).no = none) : (cylinder p q r).Tame :=
  tame_of_accepted h (tested_cylinder p q r)

/-- A cone, truncated or not, that the kernel accepts is tame. -/
theorem tame_frustum {p q : P3} {r s : Surd} (h : (frustum p q r s).no = none) : (frustum p q r s).Tame := by
  refine tame_of_accepted h ?_
  unfold frustum
  split
  · exact tested_cylinder p q r
  dsimp only
  split <;> split <;> simp [surfsOf, Surf.Tested]

/-- A ring that the kernel accepts is tame. -/
theorem tame_ring {c a : P3} {R r : Surd} (h : (ring c a R r).no = none) : (ring c a R r).Tame := by
  refine tame_of_accepted h ?_
  unfold ring
  dsimp only
  split <;> simp [surfsOf, Surf.Tested]

theorem tested_turnedSide {a b : P2} {f : Surf × Bool} (h : turnedSide a b = some f) : f.1.Tested := by
  unfold turnedSide at h
  dsimp only at h
  split_ifs at h <;> cases h <;> trivial

theorem tested_revolve (outline : List P2) : (revolve outline).Tested := by
  have no : ∀ why, (refused why).Tested := fun _ f hf => by simp [surfsOf] at hf
  unfold revolve
  split
  · exact no _
  split
  · exact no _
  unfold revolveCut
  split
  · exact no _
  dsimp only
  split
  · exact no _
  split
  · exact no _
  split
  · exact no _
  refine tested_unions fun s hs f hf => ?_
  obtain ⟨part, -, rfl⟩ := List.mem_map.1 hs
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (show f ∈ List.map _ _ from hf)
  obtain ⟨⟨a, b⟩, -, e⟩ := List.mem_filterMap.1 hx
  exact tested_turnedSide e

/-- A revolved polygon that the kernel accepts is tame. -/
theorem tame_revolve {outline : List P2} (h : (revolve outline).no = none) : (revolve outline).Tame :=
  tame_of_accepted h (tested_revolve outline)

/-- A revolved polygon with names that the kernel accepts is tame. -/
theorem tame_revolved {outline : List P2} {names : List String} (h : (revolved outline names).no = none) :
    (revolved outline names).Tame :=
  tame_of_accepted h ((tested_of_bare (bare_revolved outline names)).2 (tested_revolve outline))

/-! ### What is made of tame recipes -/

theorem Tame.union {s t : Solid} (hs : s.Tame) (ht : t.Tame) : (s ∪ t).Tame := fun f hf =>
  (List.mem_append.1 (show f ∈ s.surfsOf ++ t.surfsOf from hf)).elim (hs f) (ht f)

theorem Tame.inter {s t : Solid} (hs : s.Tame) (ht : t.Tame) : (s ∩ t).Tame := hs.union ht

theorem Tame.diff {s t : Solid} (hs : s.Tame) (ht : t.Tame) : (s \ t).Tame := hs.union ht

/-! ### Points inside -/

/-- Whether the kernel accepts the recipe `s`, whose surfaces are of the kinds in `Surf.Tested`, and the point `p` is in it
and on none of its surfaces. -/
def hasInside (s : Solid) (p : P3) : Bool :=
  s.isTool && V3.fits p && s.holds p && s.surfsOf.all fun f => f.side p != 0

/-- A point that passes the test `Solid.hasInside` is in the interior of the closed solid. -/
theorem mem_interior_of_hasInside {s : Solid} {p : P3} (h : s.hasInside p = true) :
    p.toSpace ∈ interior s.regular := by
  simp only [hasInside, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨ht, hp⟩, hh⟩, hf⟩ := h
  have t := tame_of_isTool ht
  have fs : s.Fit := fit_of_no (by simpa [isTool] using (Bool.and_eq_true_iff.1 ht).1)
  have m := (Spec.regularPointTest_holds s p fs t (V3.fits_iff.1 hp) hf).1 hh
  by_contra n
  exact (notMem_seams_iff fs (V3.fits_iff.1 hp)).2 hf (frontier_regular_subset_seams t ⟨subset_closure m, n⟩)

/-- A solid with a point that passes the test `Solid.hasInside` has a volume above zero. -/
theorem volume_pos_of_hasInside {s : Solid} {p : P3} (h : s.hasInside p = true) : 0 < volume s.regular :=
  (isOpen_interior.measure_pos volume ⟨_, mem_interior_of_hasInside h⟩).trans_le (measure_mono interior_subset)

end Solid

/-- Whether the points `l` are inside the bodies of `b`, one in each, in order. -/
def Bodies.haveInside (b : Bodies) (l : List P3) : Bool :=
  b.list.length == l.length && (b.list.zip l).all fun (x, p) => x.solid.hasInside p

/-- Where the test `Bodies.haveInside` passes, every body has an interior point and a volume above zero. -/
theorem Bodies.nonempty_of_haveInside {b : Bodies} {l : List P3} (h : b.haveInside l = true) :
    ∀ x ∈ b.list, (interior x.solid.regular).Nonempty ∧ 0 < volume x.solid.regular := by
  simp only [Bodies.haveInside, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have k := h.2 (b.list[i], l[i]'(h.1 ▸ hi)) (List.mem_iff_getElem.2 ⟨i, by simp [← h.1, hi], by simp⟩)
  exact ⟨⟨_, Solid.mem_interior_of_hasInside k⟩, Solid.volume_pos_of_hasInside k⟩

/-- Where the test `Bodies.haveInside` passes, the kernel accepts the recipe of every body. -/
theorem Bodies.no_of_haveInside {b : Bodies} {l : List P3} (h : b.haveInside l = true) :
    ∀ x ∈ b.list, x.solid.no = none := by
  simp only [Bodies.haveInside, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have k := h.2 (b.list[i], l[i]'(h.1 ▸ hi)) (List.mem_iff_getElem.2 ⟨i, by simp [← h.1, hi], by simp⟩)
  simp only [Solid.hasInside, Solid.isTool, Bool.and_eq_true, Option.isNone_iff_eq_none] at k
  exact k.1.1.1.1

/-! ### From a test to the bodies of a part -/

/-- A feature that holds no refusal gives its solid, with names. -/
theorem feature_eq {s : Solid} (h : s.refusal? = none) (name : String) :
    feature (.ok s) name = .ok (s.called name) := by
  simp [feature, Except.bind, Except.mapError, Named.called, h]

/-- A tool that passes the test `Solid.isTool`, where it is not refused. -/
theorem tame_of_ok {x : Res Solid} (h : x.toOption.all (·.isTool) = true) : ∀ t, x = .ok t → t.Tame := by
  rintro t rfl
  exact Solid.tame_of_isTool h

/-- **The bodies of a part.** Let the part `x` come from the solid `s` by splits, let the volume of `s` be finite, and let the
test `Bodies.haveInside` pass for `x` with the points `l`. Then the kernel accepts `x`, and it has as many bodies as `l` has
points. The kernel accepts the recipe of each of them, and each has an interior point and a volume that is neither zero nor
infinite. Together they are `s`, no two have an interior point in common, and their volumes add up to that of `s`. -/
theorem Bodies.of_points {x : Res Bodies} {s : Solid} (h : x.Come s) (hs : volume s.regular < ⊤) {l : List P3}
    (hl : x.toOption.any (·.haveInside l) = true) :
    ∃ b, x = .ok b ∧ b.list.length = l.length ∧
      (∀ y ∈ b.list, y.solid.no = none ∧ (interior y.solid.regular).Nonempty ∧
        0 < volume y.solid.regular ∧ volume y.solid.regular < ⊤) ∧
      ⋃ y ∈ b.list, y.solid.regular = s.regular ∧
      b.list.Pairwise (fun y z => Disjoint (interior y.solid.regular) (interior z.solid.regular)) ∧
      (b.list.map fun y => volume y.solid.regular).sum = volume s.regular := by
  cases x with
  | error e => cases hl
  | ok b =>
    replace hl : b.haveInside l = true := hl
    have d := (Spec.splitChain_holds s b (h b rfl)).1
    have n := Bodies.nonempty_of_haveInside hl
    have a := Bodies.no_of_haveInside hl
    simp only [Bodies.haveInside, Bool.and_eq_true, beq_iff_eq] at hl
    exact ⟨b, rfl, hl.1, fun y hy => ⟨a y hy, (n y hy).1, (n y hy).2, d.volume_le hy |>.trans_lt hs⟩, d.whole, d.apart,
      d.volume⟩

end LeanKernel
