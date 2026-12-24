import Proofs.Split.CubeProfiles

/-!
# The cube split by planes has 27 bodies

In this file we prove that the cube of `Proofs/Split/Cube.lean`, split six times by planes with `split`, has 27 bodies, none of
them empty. Together they are the cube, and no two have an interior point in common.

## Main statements

* `LeanKernel.Examples.planeCube_bodies`: the 27 bodies.

## Tags

split, cube, plane, body, volume
-/

namespace LeanKernel.Examples

open Cube27 Cubes

private theorem goes : Goes plane where
  right := Res.cutsAt_of_lists [List.range 1] (by decide) (List.forall_mem_singleton.2 (by decide +kernel))
  left := Res.cutsAt_of_lists [List.range 2] (by decide) (List.forall_mem_singleton.2 (by decide +kernel))
  back := Res.cutsAt_of_lists [List.range 3] (by decide) (List.forall_mem_singleton.2 (by decide +kernel))
  front := Res.cutsAt_of_lists [List.range 6] (by decide) (List.forall_mem_singleton.2 (by decide +kernel))
  top := Res.cutsAt_of_lists [List.range 9] (by decide) (List.forall_mem_singleton.2 (by decide +kernel))
  bottom := Res.cutsAt_of_lists [List.range 18] (by decide) (List.forall_mem_singleton.2 (by decide +kernel))

/-- The kernel accepts the cube of side 54 split six times by planes, and it has 27 bodies. It accepts the recipe of each,
and each has an interior point and a volume that is neither zero nor infinite. Together they are the cube, no two have an
interior point in common, and their volumes add up to `54 ^ 3`. -/
theorem planeCube_bodies : InTwentySeven (bottom plane) :=
  bottom_bodies tame_plane (by decide +kernel) (by decide +kernel) (by decide +kernel) goes

end LeanKernel.Examples
