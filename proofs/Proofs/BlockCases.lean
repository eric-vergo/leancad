import BrepBench.tangent.small_cube_raised_a_hundredth_cut
import BrepBench.tangent.small_cube_raised_a_hundredth_united
import Proofs.Blocks

/-!
# Volumes of three combinations of blocks

In this file we prove, for three recipes made from blocks, that the kernel reports the volume of the
regularized point set. Each theorem names a recipe, the number that the kernel reports for it, and the
volume of the set of points (`Solid.VolumeIs`). There is one recipe for each kind:

* `small_cube_raised_a_hundredth_united`: a union of blocks that overlap, with faces close together.
* `small_cube_raised_a_hundredth_cut`: a difference, which leaves a thin plate.
* `nested_volume`: a Boolean of a Boolean, where two blocks share a face inside the solid.

Each proof runs the kernel on one recipe inside Lean's proof checker (`block_volume`). So a theorem
here is about that recipe, and says nothing of another one. The proof checker needs much time and
memory for each, so we keep few of them.

## Tags

brep-bench, volume, block, CSG
-/

namespace LeanKernel.BlockCases

open BrepBench

theorem small_cube_raised_a_hundredth_united :
    ∃ s, tangent.small_cube_raised_a_hundredth_united.solid () = .ok s ∧
      s.VolumeIs ((3 / 2000) ^ 2 * (3 / 2000 + 3 / 200000)) :=
  ⟨_, rfl, by block_volume⟩

theorem small_cube_raised_a_hundredth_cut :
    ∃ s, tangent.small_cube_raised_a_hundredth_cut.solid () = .ok s ∧
      s.VolumeIs ((3 / 2000) ^ 2 * (3 / 200000)) :=
  ⟨_, rfl, by block_volume⟩

/-- Two unit cubes side by side, and the block of twice their height that holds them, in common. -/
def nested : Solid :=
  (.block (vec 0 0 0) (vec 1 1 1) ∪ .block (vec 1 0 0) (vec 2 1 1)) ∩ .block (vec 0 0 0) (vec 2 1 2)

theorem nested_volume : nested.VolumeIs 2 := by block_volume

end LeanKernel.BlockCases
