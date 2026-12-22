import LeanKernel.Measure
import LeanKernel.Ops

/-!
# The kernel's report of a combination of blocks

In this file we run the kernel, in Lean's proof checker, on one recipe made from three blocks. The proof checker needs
much memory for it, and Mathlib needs much too, so this file imports the kernel alone. `Proofs/BlockCases.lean` proves
that the volume reported is the volume of the solid.

## Tags

volume, block, report
-/

namespace LeanKernel.BlockCases

/-- Two unit cubes side by side, and the block of twice their height that holds them, in common. -/
def nested : Solid :=
  (.block (vec 0 0 0) (vec 1 1 1) ∪ .block (vec 1 0 0) (vec 2 1 1)) ∩ .block (vec 0 0 0) (vec 2 1 2)

/-- The kernel reports the volume 2. This says nothing of the volume that the solid has. -/
theorem nested_reported :
    nested.report.toOption.map (·.volume) = some (Val.ofSurd (Surd.ofRat 2)) := by decide +kernel

end LeanKernel.BlockCases
