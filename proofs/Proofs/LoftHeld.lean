import Proofs.LoftSmooth

/-!
# Lofts with a smooth skin that is upright at an end

This file states that the volume of a loft lies between the two numbers that the kernel gives where the smooth skin leaves an
outline at a right angle to its plane, and keeps to that for some height.

As in `Proofs.LoftSmooth`, the points at one place of all outlines are joined by one path over the height. Where the skin is held
at an end, the path does not move from the point there for the given height, which may be zero, and then goes on as a cubic
spline whose first derivative is zero there. Where the skin is free, the second derivative is zero, as for a natural spline
(`HeldSpline`). There is exactly one such path (`Spec.oneHeld`), and with both ends free it is the natural spline
(`Spec.heldFree`).

## Main definitions

* `LeanKernel.EndSpline`: a cubic spline with a zero derivative, the first or the second, at each end.
* `LeanKernel.HeldSpline`: the path.
* `LeanKernel.Loft.heldBody`: the solid.

## Main statements

* `LeanKernel.Spec.oneHeld`, `LeanKernel.Spec.heldFree`, `LeanKernel.Spec.heldVolume`, `LeanKernel.Spec.heldFits`,
  `LeanKernel.Spec.heldBetween`: what is to be proved. `Proofs.Spline` and `Proofs.LoftNatural` prove it.

## Tags

loft, cubic spline, volume, enclosure
-/

open Set

namespace LeanKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `EndSpline n z p low high g`: the path `g` goes through the point `p i` at the height `z i`, for each `i < n`. It is a cubic
between each two of these heights, and twice continuously differentiable from the first height to the last. At the first height
its first derivative is zero if `low` holds, and otherwise its second; and so at the last height by `high`. -/
structure EndSpline (n : ℕ) (z : ℕ → ℝ) (p : ℕ → E) (low high : Bool) (g : ℝ → E) : Prop where
  through : ∀ i < n, g (z i) = p i
  cubic : ∀ k, k + 1 < n → ∃ a b c d : E, ∀ x ∈ Icc (z k) (z (k + 1)), g x = a + x • b + x ^ 2 • c + x ^ 3 • d
  smooth : ContDiffOn ℝ 2 g (Icc (z 0) (z (n - 1)))
  low : iteratedDerivWithin (if low then 1 else 2) g (Icc (z 0) (z (n - 1))) (z 0) = 0
  high : iteratedDerivWithin (if high then 1 else 2) g (Icc (z 0) (z (n - 1))) (z (n - 1)) = 0

/-- The heights at which the cubics meet: those of the outlines, but at an end where the skin is held the height up to which it
is. -/
def knot (n : ℕ) (z : ℕ → ℝ) (below above : Option ℝ) (i : ℕ) : ℝ :=
  z i + (if i = 0 then below.getD 0 else 0) - (if i + 1 = n then above.getD 0 else 0)

/-- `HeldSpline n z p below above g`: the path `g` through the points `p i` at the heights `z i` is held at the first point for
the height that `below` gives, and at the last one for the height that `above` gives. Between, it is a cubic spline, whose first
derivative is zero at an end where the path is held, and the second at one where it is free. -/
structure HeldSpline (n : ℕ) (z : ℕ → ℝ) (p : ℕ → E) (below above : Option ℝ) (g : ℝ → E) : Prop where
  first : ∀ h ∈ below, ∀ x ∈ Icc (z 0) (z 0 + h), g x = p 0
  last : ∀ h ∈ above, ∀ x ∈ Icc (z (n - 1) - h) (z (n - 1)), g x = p (n - 1)
  between : EndSpline n (knot n z below above) p below.isSome above.isSome g

namespace Loft

/-- The curve at the height `h` of `N` outlines at the heights `z`, of `n` pieces each: the points of the paths through equal
places of the outlines. -/
def heldCurveAt (n N : ℕ) (z : ℕ → ℝ) (below above : Option ℝ) (c : ℕ → ℕ → Piece) (h : ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ j < n, ∃ s ∈ Icc (0 : ℝ) 1, ∃ g, HeldSpline N z (fun i => (c i j).at_ s) below above g ∧ x = g h}

/-- The solid between `N` outlines at the heights `z`: at each height from the first to the last, what the curve there
encloses. -/
def heldBody (n N : ℕ) (z : ℕ → ℝ) (below above : Option ℝ) (c : ℕ → ℕ → Piece) : Set R3 :=
  {x | x 2 ∈ Icc (z 0) (z (N - 1)) ∧ (x 0, x 1) ∈ filled (heldCurveAt n N z below above c (x 2))}

/-- `t.Keeps c`: `c i j` is the piece `j` of a closed curve at the outline `i` of the loft `t`, with its numbers in the loft's
enclosures, and all pieces are one point where the loft ends in a point. This is `t.Fits c`, but counts the outlines and not the
heights at which cubics meet. -/
structure Keeps (t : Loft) (c : ℕ → ℕ → Piece) : Prop where
  holds : ∀ i < t.spans.size, ∀ j < t.around, (c i j).In t.scale (t.spans[i]!)[j]!
  closes : ∀ i < t.spans.size, ∀ j < t.around, (c i j).at_ 1 = (c i ((j + 1) % t.around)).at_ 0
  low : t.tips.1 → ∃ p, ∀ j < t.around, c 0 j = .line p p
  high : t.tips.2 → ∃ p, ∀ j < t.around, c (t.spans.size - 1) j = .line p p

end Loft

namespace Spec

/-- Through any points at two or more heights there is a path of this kind, and from the first height to the last there is only
one, if no height for which it is held is negative, and these leave room between. -/
def oneHeld : Prop := ∀ (n : ℕ) (z : ℕ → ℝ) (p : ℕ → ℝ × ℝ) (below above : Option ℝ), 2 ≤ n → (∀ h ∈ below, 0 ≤ h) →
    (∀ h ∈ above, 0 ≤ h) →
  (∀ k, k + 1 < n → knot n z below above k < knot n z below above (k + 1)) →
    ∃ g, HeldSpline n z p below above g ∧ ∀ g', HeldSpline n z p below above g' → EqOn g' g (Icc (z 0) (z (n - 1)))

/-- With both ends free it is the natural spline. -/
def heldFree : Prop := ∀ (n : ℕ) (z : ℕ → ℝ) (p : ℕ → ℝ × ℝ) (g : ℝ → ℝ × ℝ), HeldSpline n z p none none g ↔ NaturalSpline n z p g

/-- What is given to the statements below: outlines `l` that are not tilted and have fit numbers, ends that are free or upright,
held for the heights `low` and `high`, and the loft `t` with a smooth skin that the kernel makes of them. -/
structure Held (l : List Loft.Outline) (matching : Loft.Matching) (below above : Loft.End) (low high : Option ℚ) (t : Loft) :
    Prop where
  flat : ∀ s ∈ l, s.tilt = none
  fit : ∀ s ∈ l, s.start.1.Fit ∧ s.start.2.Fit ∧ ∀ g ∈ s.legs, legFit g
  low : below.rest? = some low
  high : above.rest? = some high
  made : Loft.through l (skin := .smooth) (matching := matching) (below := below) (above := above) = .ok t

/-- The solid between the outlines `c` at the heights of `l`. -/
noncomputable def heldSolid (l : List Loft.Outline) (low high : Option ℚ) (t : Loft) (c : ℕ → ℕ → Loft.Piece) : Set R3 :=
  Loft.heldBody t.around l.length (fun i => (l[i]!.height : ℝ)) (low.map (↑)) (high.map (↑)) c

/-- The volume of such a loft is finite and lies between the kernel's two numbers, for all closed outlines that its enclosures
hold. -/
def heldVolume : Prop := ∀ l matching below above low high t, Held l matching below above low high t →
  ∀ c, t.Keeps c → t.Within (heldSolid l low high t c)

/-- The enclosures hold the outlines that were given: there are closed curves in them whose points are those of the outlines. -/
def heldFits : Prop := ∀ l matching below above low high t, Held l matching below above low high t →
  t.spans.size = l.length ∧ ∃ c, t.Keeps c ∧ Loft.Traces t.around c l

/-- Both together. Which points of the outlines belong together is the kernel's choice, and no part of the statement. -/
def heldBetween : Prop := ∀ l matching below above low high t, Held l matching below above low high t →
  t.spans.size = l.length ∧ ∃ c, t.Keeps c ∧ Loft.Traces t.around c l ∧ t.Within (heldSolid l low high t c)

end Spec

end LeanKernel
