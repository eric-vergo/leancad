import Proofs.Boxes
import Proofs.Extent

/-!
# Tactics for recipes

This file is for stating facts about your own solids with Mathlib. We provide tactics that discharge the side
conditions on a recipe, and the volume bounds as a single lemma.

## Main definitions

* `fit`: a tactic that proves numbers, points and shapes `Fit`.
* `boxed`: a tactic that proves that shapes lie inside the boxes assigned to them.

## Main statements

* `LeanKernel.Solid.volume_mem`: a solid's volume lies between two numbers whenever the kernel's bounds do.

## Tags

recipe, tactic, volume, bounds
-/

open MeasureTheory

namespace LeanKernel

/-- `fit` proves that integers and rationals, and anything built from them with `+`, `-`, `*` and `/`, are `Fit`.
It proves the same for each coordinate of a point, for each point of a list that is written out, and for each shape
defined by such numbers. -/
syntax "fit" : tactic
macro_rules | `(tactic| fit) => `(tactic| repeat' first
  | exact Surd.fit_ofRat _ | apply Solid.block_fit | apply Solid.ball_fit | apply Solid.cylinder_fit | apply Solid.ring_fit
  | apply Solid.frustum_fit | apply Solid.ellipticCylinder_fit
  | refine (Surd.neg_fit ?_).1 | refine (Surd.add_fit ?_ ?_).1 | refine (Surd.sub_fit ?_ ?_).1
  | refine (Surd.mul_fit ?_ ?_).1 | refine (Surd.div_spec ?_ ?_).1 | refine ⟨?_, ?_⟩
  | simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true])

/-- `boxed` proves that blocks, balls, cylinders, truncated cones (`frustum`), tori (`ring`) and elliptic cylinders
lie inside the boxes assigned to them, and so do half-spaces and the regions inside parabolas, which are assigned
none. It proves the same for their sectors, unions, intersections and differences. For a placement, such as `moved`
or `turned`, use `Solid.placed_boxed` and the theorems beside it in `Proofs/Boxes.lean`.

It also proves it for the hull of points that are written out and are not all in one plane (`hull`, `slidHull`),
and for an outline that is written out and is extruded or revolved (`extrude`, `revolve`). For a hull the proof
checker runs the kernel on its points. -/
macro "boxed" : tactic => `(tactic| repeat' first
  -- An outline is recognized by its name. Otherwise the cases before its own would unfold it, which computes the whole solid.
  | (with_reducible refine Solid.extrude_boxed ?_ ?_ ?_) <;> fit | (with_reducible refine Solid.revolve_boxed ?_) <;> fit
  | exact Solid.block_boxed (by fit) (by fit) | exact Solid.ball_boxed (by fit) (by fit)
  | exact Solid.cylinder_boxed (by fit) (by fit) (by fit) | exact Solid.ring_boxed (by fit) (by fit) (by fit) (by fit)
  | exact Solid.frustum_boxed (by fit) (by fit) (by fit) (by fit)
  | exact Solid.ellipticCylinder_boxed (by fit) (by fit) (by fit) (by fit)
  | exact Solid.halfSpace_boxed _ _ | exact Solid.parabolic_boxed _ _ _ | apply Solid.sector_boxed
  | exact Spec.slidHullBoxed_holds _ _ (by fit) (by fit) (by decide +kernel)
  | exact Solid.hull_boxed (by fit) (by decide +kernel)
  | exact Solid.extrude_boxed (by fit) (by fit) (by fit) | exact Solid.revolve_boxed (by fit)
  | refine ⟨?_, ?_⟩)

/-- A solid's volume lies between two numbers whenever the kernel's own bounds, evaluated by the proof checker with `n`
bisections, lie between them. -/
theorem Solid.volume_mem {s : Solid} (hs : s.Fit) (hb : s.Boxed) (n : ℕ) {lo hi : ℚ}
    (h : (s.volumeBetween n).any (fun b => lo ≤ b.1 && b.2 ≤ hi) = true) : volume.real s.body ∈ Set.Icc (lo : ℝ) hi := by
  obtain ⟨⟨a, b⟩, e, h⟩ := (Option.any_eq_true _ _).1 h
  simp only [Bool.and_eq_true, decide_eq_true_iff] at h
  have k := Solid.volumeBetween_spec hs hb e
  exact ⟨le_trans (by exact_mod_cast h.1) k.1, k.2.trans (by exact_mod_cast h.2)⟩

/-! ### Checks of the tactics

Each example needs one case of a tactic. So this file does not build when a case of `fit` or of `boxed` fails. -/

example : (Surd.ofRat (1 / 2)).Fit := by fit
example : (-(2 : Surd)).Fit := by fit
example : ((1 : Surd) + 2).Fit := by fit
example : ((1 : Surd) - 2).Fit := by fit
example : ((2 : Surd) * 3).Fit := by fit
example : ((1 : Surd) / 3).Fit := by fit
example : (vec 1 2 3).Fit := by fit
example : ∀ p ∈ [vec 0 0 0, vec 1 0 0], p.Fit := by fit
example : (Solid.block (vec 0 0 0) (vec 1 1 1)).Fit := by fit
example : (Solid.ball (vec 0 0 0) 1).Fit := by fit
example : (Solid.cylinder (vec 0 0 0) (vec 0 0 1) 1).Fit := by fit
example : (Solid.ring (vec 0 0 0) (vec 0 0 1) 2 1).Fit := by fit
example : (Solid.frustum (vec 0 0 0) (vec 0 0 1) 2 1).Fit := by fit
example : (Solid.ellipticCylinder 2 1 0 3).Fit := by fit

example : (Solid.block (vec 0 0 0) (vec 1 1 1)).Boxed := by boxed
example : (Solid.ball (vec 0 0 0) 1).Boxed := by boxed
example : (Solid.cylinder (vec 0 0 0) (vec 0 0 1) 1).Boxed := by boxed
example : (Solid.ring (vec 0 0 0) (vec 0 0 1) 2 1).Boxed := by boxed
example : (Solid.frustum (vec 0 0 0) (vec 0 0 1) 2 1).Boxed := by boxed
example : (Solid.ellipticCylinder 2 1 0 3).Boxed := by boxed
example : (Solid.halfSpace (vec 0 0 1) 0).Boxed := by boxed
example : (Solid.parabolic (0, 0) (1, 0) (0, 1)).Boxed := by boxed
example : ((Solid.ball (vec 0 0 0) 1).sector 0 1).Boxed := by boxed
example : (Solid.ball (vec 0 0 0) 1 ∪ Solid.block (vec 0 0 0) (vec 1 1 1)).Boxed := by boxed
example : (Solid.ball (vec 0 0 0) 1 ∩ Solid.block (vec 0 0 0) (vec 1 1 1)).Boxed := by boxed
example : (Solid.ball (vec 0 0 0) 1 \ Solid.block (vec 0 0 0) (vec 1 1 1)).Boxed := by boxed
example : (Solid.hull [vec 0 0 0, vec 1 0 0, vec 0 1 0, vec 0 0 1]).Boxed := by boxed
example : (Solid.slidHull [vec 0 0 0, vec 1 0 0, vec 0 1 0] (vec 0 0 1)).Boxed := by boxed
example : (Solid.extrude [(0, 0), (2, 0), (2, 1), (1, 1), (1, 2), (0, 2)] 0 1).Boxed := by boxed
example : (Solid.revolve [(1, 0), (3, 0), (3, 1), (2, 1), (2, 2), (1, 2)]).Boxed := by boxed

end LeanKernel
