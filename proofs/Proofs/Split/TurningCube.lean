import Examples.Features.TurningCube
import Proofs.Split.CubeProfiles

/-!
# The example TurningCube has 27 bodies

In this file we prove that the part of `Examples/Features/TurningCube.lean`, as it stands there, has 27 bodies, none of them empty,
that make up the cube without a common interior point. Lean's kernel works out for each of the six splits which bodies the
cutter goes through. Boxes tell it, so that no boundary is built.

## Main statements

* `LeanKernel.Examples.turningCube_bodies`: the 27 bodies.

## Tags

split, cube, cone, body, volume
-/

namespace LeanKernel.Examples

open Cube27 Cubes

/-- The bodies are looked at one or a few at a time, one test after the other, which bounds the memory it takes. -/
private theorem goes : Goes slope where
  right := Res.cutsAt_of_lists [[0]] (by decide)
    (List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_nil _⟩)
  left := Res.cutsAt_of_lists [[0, 1]] (by decide)
    (List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_nil _⟩)
  back := Res.cutsAt_of_lists [[0, 1, 2]] (by decide)
    (List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_nil _⟩)
  front := Res.cutsAt_of_lists [[0, 1, 2], [3, 4, 5]] (by decide)
    (List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_nil
      _⟩⟩)
  top := Res.cutsAt_of_lists [[0, 1, 2], [3, 4, 5], [6, 7, 8]] (by decide)
    (List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_cons.2 ⟨by decide +kernel,
      List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_nil _⟩⟩⟩)
  bottom := Res.cutsAt_of_lists [[0, 1], [2, 3], [4, 5], [6, 7], [8, 9], [10, 11], [12, 13], [14, 15], [16, 17]] (by decide)
    (List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_cons.2 ⟨by decide +kernel,
      List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_cons.2 ⟨by decide +kernel,
      List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_cons.2 ⟨by decide +kernel,
      List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_cons.2 ⟨by decide +kernel,
      List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩)

/-- **The Rubik's cube.** The kernel accepts the part `bottom` of the example, and it has 27 bodies. Each has an interior point
and a volume that is neither zero nor infinite. Together they are the cube of side 54, no point is interior to two of them,
and their volumes add up to `54 ^ 3`. -/
theorem turningCube_bodies : InTwentySeven Examples.Features.TurningCube.bottom :=
  bottom_bodies tame_slope (by decide +kernel) (by decide +kernel) (by decide +kernel) goes

end LeanKernel.Examples
