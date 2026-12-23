import LeanKernel.Edit

/-!
# What Lean's kernel computes itself

A statement that a solid is equal to its recipe can be checked by Lean's kernel only if every function on the way has a definition that
the kernel can unfold: a recursion that is shown to end by a proof, and an operation on floats without a definition, stop it.
In this file the kernel computes one value of each function where that was in question. Nothing here is run.
-/

open LeanKernel

/-- `√2 + √3`, whose sum has one root over the other. -/
private def twoRoots : Surd := .ext (.flat ⟨[(2, 1)]⟩) (.ofRat 1) (.ofRat 3)

example : (Surd.addIn twoRoots twoRoots == Surd.mulOut twoRoots (.ofRat 2)) = true := by decide +kernel
example : (Rat.float (1 / 3) == 1 / 3) = true := by decide +kernel
example : floatRat 0.75 = 3 / 4 := by decide +kernel
example : floatRat (-1e-310 * 0) = 0 := by decide +kernel
example : LeanKernel.Solid.sorted (fun a b : Nat => decide (a ≤ b)) [3, 1, 2, 1] = [1, 1, 2, 3] := by decide +kernel
