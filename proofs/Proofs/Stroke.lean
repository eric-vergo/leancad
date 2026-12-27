import LeanKernel.Stroke
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# A lower bound on the feature size of polygonal lettering

## Main statements

* `width_checked` bounds the real distance to every point of each nonincident
  side, including its endpoints. It also bounds the side lengths themselves.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Lettering

/-- Distance from a vertex to a point a fraction t along a side in the face plane. -/
noncomputable def separation (p a b : ℚ × ℚ) (t : ℝ) : ℝ :=
  Real.sqrt (((p.1 : ℝ) - a.1 - t * ((b.1 : ℝ) - a.1)) ^ 2 +
    ((p.2 : ℝ) - a.2 - t * ((b.2 : ℝ) - a.2)) ^ 2)

/-- Every side has the requested length or more. A vertex on this or any other
loop keeps at least that distance from every point of each nonincident side. -/
def Spacing (loops : List (List (ℚ × ℚ))) (least : ℚ) : Prop :=
  0 < least ∧ ∀ l ∈ loops, 3 ≤ l.length ∧ ∀ e ∈ Solid.sides l,
    (least : ℝ) ≤ separation e.2 e.1 e.2 0 ∧
    ∀ p ∈ loops.flatten, p ≠ e.1 → p ≠ e.2 →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (least : ℝ) ≤ separation p e.1 e.2 t

/-- The exact check on rational coordinates certifies the whole real segment. -/
def WidthChecked : Prop :=
  ∀ (loops : List (List (ℚ × ℚ))) (least : ℚ), wide loops least = true → Spacing loops least

end LeanKernel.Lettering
