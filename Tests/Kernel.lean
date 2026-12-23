import LeanKernel.Edit

/-!
# What Lean's kernel computes itself

A statement that a solid is equal to its recipe can be checked by Lean's kernel only if every function on the way has a definition that
the kernel can unfold: a recursion that is shown to end by a proof, and an operation on floats without a definition, stop it.
In this file the kernel computes one value of each function where that was in question, and then a chamfer on an edge of a block, whole.
Nothing here is run.
-/

open LeanKernel

/-- `√2 + √3`, whose sum has one root over the other. -/
private def twoRoots : Surd := .ext (.flat ⟨[(2, 1)]⟩) (.ofRat 1) (.ofRat 3)

example : (Surd.addIn twoRoots twoRoots == Surd.mulOut twoRoots (.ofRat 2)) = true := by decide +kernel
example : (Rat.float (1 / 3) == 1 / 3) = true := by decide +kernel
example : floatRat 0.75 = 3 / 4 := by decide +kernel
example : floatRat (-1e-310 * 0) = 0 := by decide +kernel
example : LeanKernel.Solid.sorted (fun a b : Nat => decide (a ≤ b)) [3, 1, 2, 1] = [1, 1, 2, 3] := by decide +kernel

/-- A chamfer on one edge of a block, with every check that it is a solid. -/
private def bevelled : Bool :=
  let s := Solid.block (vec 0 0 0) (vec 40 30 20)
  (s.bevelled (fun p => p.x = 40 && p.z = 20) (Solid.facing (vec 0 0 1) 20) (.two 2 2)).toOption.isSome

example : bevelled = true := by decide +kernel

/-- A chamfer on two edges of a block at once. The solid that is checked is then itself computed on the way, which the kernel finishes
only if no equality test makes it compare unevaluated terms (`Quick.ratEq`). -/
private def bevelledTwice : Bool :=
  let s := Solid.block (vec 0 0 0) (vec 40 30 20)
  (s.bevelled (fun p => p.x = 40 && (p.z = 20 || p.z = 0))
    (fun f => Solid.facing (vec 0 0 1) 20 f || Solid.facing (vec 0 0 (-1)) 0 f) (.two 2 2)).toOption.isSome

example : bevelledTwice = true := by decide +kernel
