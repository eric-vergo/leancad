import Proofs.Blocks

/-!
# The volume of a combination of blocks

In this file we prove, for one recipe made from three blocks, that the kernel reports the volume of the
regularized point set (`Solid.VolumeIs`). It is a Boolean of a Boolean, where two blocks share a face
inside the solid. It shows the tactic `block_volume` at work.

The proof runs the kernel on the recipe inside Lean's proof checker. So the theorem is about that recipe,
and says nothing of another one. The proof checker needs much time and memory for each recipe, so we keep
one. Many more are compared with their volumes by the test program, which is compiled.

## Tags

volume, block, CSG
-/

namespace LeanKernel.BlockCases

/-- Two unit cubes side by side, and the block of twice their height that holds them, in common. -/
def nested : Solid :=
  (.block (vec 0 0 0) (vec 1 1 1) ∪ .block (vec 1 0 0) (vec 2 1 1)) ∩ .block (vec 0 0 0) (vec 2 1 2)

theorem nested_volume : nested.VolumeIs 2 := by block_volume

/-- The recipe is in the family of which `Spec.blocksReport` speaks. -/
example : nested.OfBlocks := by
  have b : ∀ x y z u v w : ℚ, (Solid.block (vec (.ofRat x) (.ofRat y) (.ofRat z))
      (vec (.ofRat u) (.ofRat v) (.ofRat w))).OfBlocks :=
    fun x y z u v w => .block ![x, y, z] ![u, v, w]
  exact .inter (.union (b 0 0 0 1 1 1) (b 1 0 0 2 1 1)) (b 0 0 0 2 1 2)

end LeanKernel.BlockCases
