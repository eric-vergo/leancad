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
It proves the same for each coordinate of a point, and for each shape defined by such numbers. -/
syntax "fit" : tactic
macro_rules | `(tactic| fit) => `(tactic| repeat' first
  | exact Surd.fit_ofRat _ | apply Solid.block_fit | apply Solid.ball_fit | apply Solid.cylinder_fit | apply Solid.ring_fit
  | refine (Surd.neg_fit ?_).1 | refine (Surd.add_fit ?_ ?_).1 | refine (Surd.sub_fit ?_ ?_).1
  | refine (Surd.mul_fit ?_ ?_).1 | refine (Surd.div_spec ?_ ?_).1 | refine ⟨?_, ?_⟩)

/-- `boxed` proves that blocks, balls, cylinders and tori (`ring`), and their unions, intersections and differences,
lie inside the boxes assigned to them. -/
macro "boxed" : tactic => `(tactic| repeat' first
  | exact Solid.block_boxed (by fit) (by fit) | exact Solid.ball_boxed (by fit) (by fit)
  | exact Solid.cylinder_boxed (by fit) (by fit) (by fit) | exact Solid.ring_boxed (by fit) (by fit) (by fit) (by fit) | refine ⟨?_, ?_⟩)

/-- A solid's volume lies between two numbers whenever the kernel's own bounds, evaluated by the proof checker with `n`
bisections, lie between them. -/
theorem Solid.volume_mem {s : Solid} (hs : s.Fit) (hb : s.Boxed) (n : ℕ) {lo hi : ℚ}
    (h : (s.volumeBetween n).any (fun b => lo ≤ b.1 && b.2 ≤ hi) = true) : volume.real s.body ∈ Set.Icc (lo : ℝ) hi := by
  obtain ⟨⟨a, b⟩, e, h⟩ := (Option.any_eq_true _ _).1 h
  simp only [Bool.and_eq_true, decide_eq_true_iff] at h
  have k := Solid.volumeBetween_spec hs hb e
  exact ⟨le_trans (by exact_mod_cast h.1) k.1, k.2.trans (by exact_mod_cast h.2)⟩

end LeanKernel
