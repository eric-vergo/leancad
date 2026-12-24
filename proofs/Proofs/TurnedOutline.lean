import Proofs.Profiles
import Proofs.Shapes.Convex
import Proofs.TorusTest

/-!
# A convex outline revolved off its axis

The solid that `Solid.revolve` gives for a convex polygon that misses the axis is a solid torus, and
its boundary is a closed torus: a washer, a bush, a flange, a ring with a trapezoid for its section.
In this file we prove it, as a theorem whose hypothesis Lean's kernel decides by computing with the
points of the outline.

The kernel cuts an outline into convex parts (`Solid.convexParts`), which are proved to make up the
region that the outline encloses (`Planar.outline_parts`). The test asks for one part, each corner
of which has a positive distance from the axis. An outline that is convex and that the kernel cuts
into more parts does not pass, and nothing is said of it.

## Main definitions

* `LeanKernel.Solid.convexMissesAxis`: whether an outline passes the test.

## Main statements

* `LeanKernel.Solid.torus_of_convex_outline`: such an outline, revolved, is a solid torus with a
  closed torus as the boundary.

## Tags

solid of revolution, washer, convex polygon, solid torus
-/

open Metric Set Shapes

namespace LeanKernel.Solid

open Planar Spec

/-- Whether the kernel accepts an outline to revolve, and finds it to be one convex part whose
corners are all off the axis. -/
def convexMissesAxis (outline : List P2) : Bool :=
  outline.all (fun p => p.1.fits && p.2.fits) && (revolve outline).no.isNone &&
    match convexParts (tidied outline).length (ccw (tidied outline)) with
    | [part] => part.all fun p => Surd.lt 0 p.1
    | _ => false

/-- The solid of an outline that passes the test is a compact convex set, revolved, that has a point
inside and misses the axis. -/
theorem exists_revolved_of_convexMissesAxis {outline : List P2}
    (h : convexMissesAxis outline = true) :
    ∃ P : Set (ℝ × ℝ), (revolve outline).regular = Shapes.revolved P ∧ Convex ℝ P ∧ IsCompact P ∧
      (interior P).Nonempty ∧ ∀ p ∈ P, 0 < p.1 := by
  simp only [convexMissesAxis, Bool.and_eq_true, List.all_eq_true, Surd.fits_iff,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨fit, no⟩, h⟩ := h
  cases outline with
  | nil => exact absurd no (by decide +kernel)
  | cons p rest =>
    obtain ⟨-, area, simple, cut, -, -⟩ := revolve_eq no
    have turns := parts_turn (fun q m => fit q (mem_of_mem_tidied (mem_of_mem_ccw m))) cut
    have tile := outline_parts fit area simple cut
    generalize convexParts _ _ = parts at h turns tile
    split at h
    · next part =>
      obtain ⟨f, conv, turn, three, three'⟩ := turns part (List.mem_singleton_self _)
      simp only [List.mem_singleton, iUnion_iUnion_eq_left] at tile
      simp only [List.all_eq_true] at h
      -- Bounds of the corners bound the part.
      have below : ∀ {y : ℝ × ℝ}, y ∈ leftOf pt2 part → ∀ {α β M : ℝ},
          (∀ c ∈ part, α * c.1.val + β * c.2.val ≤ M) → α * y.1 + β * y.2 ≤ M :=
        fun hy _ _ _ b => part_below f conv three hy b
      have pos : ∀ q ∈ part, 0 < q.1.val := fun q m => by
        have := (Surd.lt_spec (Surd.fit_ofRat 0) (f q m).1).1 (h q m)
        rwa [Surd.val_ofRat, Rat.cast_zero] at this
      have bound : ∀ α β : ℝ, ∃ M, ∀ c ∈ part, α * c.1.val + β * c.2.val ≤ M := fun α β => by
        obtain ⟨M, hM⟩ := ((List.finite_toSet part).image
          fun c : P2 => α * c.1.val + β * c.2.val).bddAbove
        exact ⟨M, fun c m => hM (mem_image_of_mem _ m)⟩
      refine ⟨leftOf pt2 part, ?_, convex_leftOf, ?_, ?_, fun y hy => ?_⟩
      · rw [revolve_holds p rest fit no, tile]
        rfl
      · refine isCompact_of_isClosed_isBounded isClosed_leftOf ?_
        obtain ⟨a, ha⟩ := bound 1 0
        obtain ⟨b, hb⟩ := bound (-1) 0
        obtain ⟨c, hc⟩ := bound 0 1
        obtain ⟨d, hd⟩ := bound 0 (-1)
        refine (isBounded_Icc ((-b, -d) : ℝ × ℝ) (a, c)).subset fun y hy => ?_
        have h1 := below hy ha
        have h2 := below hy hb
        have h3 := below hy hc
        have h4 := below hy hd
        exact ⟨⟨by simp only; linarith, by simp only; linarith⟩,
          ⟨by simp only; linarith, by simp only; linarith⟩⟩
      · exact interior_leftOf_nonempty turn three'
      · -- The least distance of a corner from the axis.
        obtain ⟨q, mq, least⟩ := (List.finite_toSet part).exists_minimalFor (fun c : P2 => c.1.val)
          _ (by obtain ⟨a, ma, -⟩ := three; exact ⟨a, ma⟩)
        have := below hy (α := -1) (β := 0) (M := -q.1.val) fun c mc => by
          have : q.1.val ≤ c.1.val := by
            by_contra n
            exact n (least mc (not_le.1 n).le)
          linarith
        linarith [pos q mq]
    · cases h

/-- **A convex polygon revolved off its axis is a solid torus**, by computing with its corners. The
kernel accepts the part; its solid is homeomorphic to a closed disc times a circle, and its boundary
to a circle times a circle. -/
theorem torus_of_convex_outline {outline : List P2} (h : convexMissesAxis outline = true) :
    ∃ s, (.ok (revolve outline) : Res Solid) = .ok s ∧ s.no = none ∧
      Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
      Nonempty (frontier s.regular ≃ₜ Circle × Circle) := by
  have no : (revolve outline).no = none := by
    simp only [convexMissesAxis, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact h.1.2
  obtain ⟨P, e, c, k, i, off⟩ := exists_revolved_of_convexMissesAxis h
  refine ⟨_, rfl, no, ?_⟩
  rw [e]
  exact ⟨revolved_convex_homeomorph c k i off, frontier_revolved_convex_homeomorph c k i off⟩

end LeanKernel.Solid
