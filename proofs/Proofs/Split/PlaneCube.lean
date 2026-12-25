import Proofs.Split.CubeProfiles

/-!
# The cube split by planes has 27 bodies

In this file we prove that the cube of `Proofs/Split/Cube.lean`, split six times by planes with `split`, has 27 bodies, none of
them empty. Together they are the cube, and no two have an interior point in common.

## Main statements

* `LeanKernel.Examples.planeCube_bodies`: the 27 bodies.
* `LeanKernel.Examples.planeCubeEach_bodies`: the 27 bodies where all six cuts are made in one step.

## Tags

split, cube, plane, body, volume
-/

namespace LeanKernel.Examples

open Cube27 Cubes

set_option maxHeartbeats 0 in
-- Lean's kernel works out cells for 39 bodies here.
/-- The bodies are looked at three at a time, one test after the other, which bounds the memory it takes. -/
private theorem goes : Goes plane where
  right := Res.cutsAt_of_lists [[0]] (by decide) (List.forall_mem_singleton.2 (by decide +kernel))
  left := Res.cutsAt_of_lists [[0, 1]] (by decide) (List.forall_mem_singleton.2 (by decide +kernel))
  back := Res.cutsAt_of_lists [[0, 1, 2]] (by decide) (List.forall_mem_singleton.2 (by decide +kernel))
  front := Res.cutsAt_of_lists [[0, 1, 2], [3, 4, 5]] (by decide)
    (List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_nil _⟩⟩)
  top := Res.cutsAt_of_lists [[0, 1, 2], [3, 4, 5], [6, 7, 8]] (by decide)
    (List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_cons.2 ⟨by decide +kernel,
      List.forall_mem_nil _⟩⟩⟩)
  bottom := Res.cutsAt_of_lists [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17]] (by decide)
    (List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_cons.2 ⟨by decide +kernel,
      List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_cons.2 ⟨by decide +kernel,
      List.forall_mem_nil _⟩⟩⟩⟩⟩⟩)

private theorem tools : hasTools plane = true := by decide +kernel

private theorem sizes : hasSizes plane = true := by decide +kernel

private theorem inside : (told plane).toOption.any (·.haveInside points) = true := by decide +kernel

/-- The kernel accepts the cube of side 54 split six times by planes, and it has 27 bodies. It accepts the recipe of each,
and each has an interior point and a volume that is neither zero nor infinite. Together they are the cube, no two have an
interior point in common, and their volumes add up to `54 ^ 3`. -/
theorem planeCube_bodies : InTwentySeven (bottom plane) :=
  bottom_bodies tame_plane tools sizes inside goes

/-- The same of the cube that is split by the six planes in one step, in the order right, left, back, front, top, bottom. -/
theorem planeCubeEach_bodies : InTwentySeven (each plane) := each_bodies tame_plane tools sizes inside goes

end LeanKernel.Examples
