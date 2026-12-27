import Examples.DialDigits
import Proofs.DialCell
import Proofs.DialValidity

/-!
# Recognizing raised seven-segment numerals

Each of the seven bars has a point inside it and outside every other bar. Sampling
material at those points recovers the segments of each character. The ten decimal
characters differ by at least one sample. Every horizontal slice gives the same image.

Authors: Eric Vergo and GPT-6.3 Astra
-/

namespace LeanKernel.Dial.DialDigits

/-- All ten reliefs pass the kernel checks, have only planes or walls and stay inside
the window at every height. -/
def ValidDigits : Prop :=
  ∀ k : Fin 10, let s := glyph k.val.digitChar
    s.no = none ∧ s.Fit ∧ PlanesWalls s ∧ InCell s ∧
    (∀ p ∈ s.points, p 2 ≤ 1) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → sectionAt s z = ink glyph k.val.digitChar)

/-- The visible material itself determines the digit of Lean's notation. -/
def DistinctDigits : Prop :=
  Function.Injective (fun k : Fin 10 => ink glyph k.val.digitChar)

end LeanKernel.Dial.DialDigits
