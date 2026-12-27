import Examples.DialFont
import Proofs.DialCell
import Proofs.Points

/-!
# Reading the decimal formula face

The tests are of the actual reliefs, in the coordinates of the reading window. Distinctness
means different sets of points in the plane, even if one ignores how a relief was built.

Authors: Eric Vergo and GPT-6.3 Astra
-/

namespace LeanKernel.Dial

/-- The kernel accepts every decimal relief. -/
def FormulaAccepted : Prop :=
  ∀ k : Fin 10, (glyph formula k.val.digitChar).no = none

/-- All decimal reliefs are within the reading window. -/
def FormulaInside : Prop :=
  ∀ k : Fin 10, InCell (glyph formula k.val.digitChar)

/-- Every decimal digit leaves a mark, and different digits leave different marks. -/
def FormulaReadable : Prop :=
  (∀ k : Fin 10, (ink formula k.val.digitChar).Nonempty) ∧
    Function.Injective (fun k : Fin 10 => ink formula k.val.digitChar)

/-- Each cross section through the unit height shows the very same outline. -/
def FormulaExtruded : Prop :=
  ∀ (k : Fin 10) (z : ℝ), 0 ≤ z → z ≤ 1 →
    sectionAt (formula k.val.digitChar) z = ink formula k.val.digitChar

end LeanKernel.Dial
