import Proofs.Loft
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Lofts with a smooth skin

This file states that the volume of a loft with a smooth skin that is free at both ends lies between the two numbers that the
kernel gives.

As for a straight skin (`Proofs.Loft`), the pieces of the outlines stand for closed curves of lines and arcs whose numbers are in the
kernel's enclosures (`Loft.Fits`). Here the points at one place of all outlines, one at the height of each, are joined by one path
over the height. It is a cubic between each two outlines next to each other, it has a first and a second derivative that do not jump
at an outline, and its second derivative is zero at both ends (`NaturalSpline`). There is exactly one such path
(`Spec.oneSpline`). The cross-section at a height is what the points of these paths at that height enclose (`Loft.smoothBody`).

## Main definitions

* `LeanKernel.NaturalSpline`: a path through given points at given heights that is smooth in this sense.
* `LeanKernel.Loft.smoothBody`: the solid.

## Main statements

* `LeanKernel.Spec.oneSpline`, `LeanKernel.Spec.smoothTwo`, `LeanKernel.Spec.smoothVolume`, `LeanKernel.Spec.smoothFits`,
  `LeanKernel.Spec.smoothBetween`: what is to be proved. `Proofs.Spline` and `Proofs.LoftNatural` prove it.

## Tags

loft, natural cubic spline, volume, enclosure
-/

open Set

namespace LeanKernel

/-- `NaturalSpline n z p g`: the path `g` goes through the point `p i` at the height `z i`, for each `i < n`. It is a cubic
between each two of these heights, twice continuously differentiable from the first height to the last, and its second derivative is
zero at both of them. -/
structure NaturalSpline {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (z : ℕ → ℝ) (p : ℕ → E) (g : ℝ → E) :
    Prop where
  through : ∀ i < n, g (z i) = p i
  cubic : ∀ k, k + 1 < n → ∃ a b c d : E, ∀ x ∈ Icc (z k) (z (k + 1)), g x = a + x • b + x ^ 2 • c + x ^ 3 • d
  smooth : ContDiffOn ℝ 2 g (Icc (z 0) (z (n - 1)))
  low : iteratedDerivWithin 2 g (Icc (z 0) (z (n - 1))) (z 0) = 0
  high : iteratedDerivWithin 2 g (Icc (z 0) (z (n - 1))) (z (n - 1)) = 0

namespace Loft

/-- The curve at the height `h` between the outlines `c 0`, …, `c (N - 1)` of `n` pieces, which are at the heights `z`: the points
there of the paths through equal places of all outlines, the same share of the pieces with the same number. -/
def smoothCurveAt (n N : ℕ) (z : ℕ → ℝ) (c : ℕ → ℕ → Piece) (h : ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ j < n, ∃ s ∈ Icc (0 : ℝ) 1, ∃ g, NaturalSpline N z (fun i => (c i j).at_ s) g ∧ x = g h}

/-- The solid between the outlines `c` with a smooth skin that is free at both ends. -/
def smoothBody (t : Loft) (c : ℕ → ℕ → Piece) : Set R3 :=
  {x | x 2 ∈ Icc (t.heights[0]! : ℝ) (t.heights[t.heights.size - 1]! : ℝ) ∧
    (x 0, x 1) ∈ filled (smoothCurveAt t.around t.heights.size (fun i => (t.heights[i]! : ℝ)) c (x 2))}

end Loft

namespace Spec

/-- Through any points at two or more heights, each above the one before, there is a path that is smooth in this sense, and from the
first height to the last there is only one. -/
def oneSpline : Prop := ∀ (n : ℕ) (z : ℕ → ℝ) (p : ℕ → ℝ × ℝ), 2 ≤ n → (∀ k, k + 1 < n → z k < z (k + 1)) →
  ∃ g, NaturalSpline n z p g ∧ ∀ g', NaturalSpline n z p g' → EqOn g' g (Icc (z 0) (z (n - 1)))

/-- Through two outlines, one above the other, the solid is the one with a straight skin. -/
def smoothTwo : Prop := ∀ (t : Loft) (c : ℕ → ℕ → Loft.Piece), t.heights.size = 2 → t.heights[0]! < t.heights[1]! →
  t.smoothBody c = t.straightBody c

/-- What is given to the statements below: outlines `l` that are not tilted and have fit numbers, and the loft `t` with a smooth
skin, free at both ends, that the kernel makes of them. -/
structure Smooth (l : List Loft.Outline) (matching : Loft.Matching) (t : Loft) : Prop where
  flat : ∀ s ∈ l, s.tilt = none
  fit : ∀ s ∈ l, s.start.1.Fit ∧ s.start.2.Fit ∧ ∀ g ∈ s.legs, legFit g
  made : Loft.through l (skin := .smooth) (matching := matching) (below := .free) (above := .free) = .ok t

/-- The volume of a loft with a smooth skin is finite and lies between the kernel's two numbers, for all closed outlines that its
enclosures hold. -/
def smoothVolume : Prop := ∀ l matching t, Smooth l matching t → ∀ c, t.Fits c → t.Within (t.smoothBody c)

/-- The enclosures of such a loft hold the outlines that were given: there are closed curves in them, at the outlines' heights,
whose points are those of the outlines. -/
def smoothFits : Prop := ∀ l matching t, Smooth l matching t →
  t.heights.toList = l.map (·.height) ∧ ∃ c, t.Fits c ∧ Loft.Traces t.around c l

/-- Both together, as `Spec.loftBetween` says it for a straight skin. Which points of the outlines belong together is again the
kernel's choice, and no part of the statement. -/
def smoothBetween : Prop := ∀ l matching t, Smooth l matching t →
  t.heights.toList = l.map (·.height) ∧ ∃ c, t.Fits c ∧ Loft.Traces t.around c l ∧ t.Within (t.smoothBody c)

end Spec

end LeanKernel
