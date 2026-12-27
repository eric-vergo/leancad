import Examples.DialFont
import Proofs.DialCell

/-!
# The aperture preserves the formula outlines

The unbounded vertical extrusion already lies over the aperture before the reading
prism supplies the floor and ceiling. In particular clipping changes no horizontal
section through the relief.

Authors: Eric Vergo and GPT-6.3 Astra
-/

namespace LeanKernel.Dial

/-- Every point of the extrusion lies over the aperture, before clipping. -/
def ColumnsInside : Prop :=
  ∀ k : Fin 10, InCell (Numerals.columns k.val.digitChar)

/-- Reading the relief and reading the untrimmed extrusion give identical sections. -/
def FormulaUntrimmed : Prop :=
  ∀ (k : Fin 10) (z : ℝ), 0 ≤ z → z ≤ 1 →
    sectionAt (formula k.val.digitChar) z = sectionAt (Numerals.columns k.val.digitChar) z

end LeanKernel.Dial
