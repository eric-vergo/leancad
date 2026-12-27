import Proofs.Lettering

/-!
# Distances at half depth in the placed part

An accepted frame carries the face plane to space without changing lengths.
For each character, the feature test controls distances from its vertices
to its nonincident edges. Between characters the cell margins keep the
whole filled regions apart, even when there are spaces in the string.

## Main statements

* `physical_spacing` bounds both kinds of distance in three dimensions.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Lettering

/-- The physical position a fraction `t` along a contour side at half depth. -/
noncomputable def alongSide (patch : Patch) (style : Style) (a b : ℚ × ℚ) (t : ℝ) : Space :=
  sample patch style ((a.1 : ℝ) + t * ((b.1 : ℝ) - a.1), (a.2 : ℝ) + t * ((b.2 : ℝ) - a.2))

/-- The requested minimum holds within every stamp at every tested feature.
Every point of the ink of an earlier character lies to the left of, and at
least the requested distance from, every point of the ink of a later one. -/
def PhysicalSpacing : Prop :=
  ∀ (host : Solid) (patch : Patch) (style : Style) (table : Table)
    (word : String) (result : Solid), mark host patch style table word = .ok result →
    ∃ ss, Printed patch style table word ss ∧
      (∀ s ∈ ss, ∀ l ∈ s.loops, ∀ e ∈ Solid.sides l,
        (style.least : ℝ) ≤ dist (sample patch style (e.2.1, e.2.2))
          (alongSide patch style e.1 e.2 0) ∧
        ∀ p ∈ s.loops.flatten, p ≠ e.1 → p ≠ e.2 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (style.least : ℝ) ≤ dist (sample patch style (p.1, p.2))
            (alongSide patch style e.1 e.2 t)) ∧
      ss.Pairwise fun s r => ∀ p ∈ ink s, ∀ q ∈ ink r, p.1 + style.least ≤ q.1 ∧
        (style.least : ℝ) ≤ dist (sample patch style p) (sample patch style q)

end LeanKernel.Lettering
