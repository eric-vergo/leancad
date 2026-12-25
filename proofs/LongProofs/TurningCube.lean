import Examples.Features.TurningCube
import Proofs.Split.CubeProfiles

/-!
# The example TurningCube has 27 bodies

In this file we prove that the part of `Examples/Features/TurningCube.lean`, as it stands there, has 27 bodies, none of
them empty. Together they are the cube, and no two have an interior point in common. Lean's kernel works out for each of the
six splits which bodies the cutter goes through. Cells of a box tell it, so that no boundary is built.

## Main statements

* `LeanKernel.Examples.turningCube_bodies`: the 27 bodies.
* `LeanKernel.Examples.slopeCubeEach_bodies`: the 27 bodies where all six cuts are made in one step.

## Tags

split, cube, cone, body, volume
-/

namespace LeanKernel.Examples

open Cube27 Cubes _root_.Examples.Features

set_option maxHeartbeats 0 in
-- Lean's kernel works out cells for 39 bodies here.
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

private theorem tools : hasTools slope = true := by decide +kernel

private theorem sizes : hasSizes slope = true := by decide +kernel

private theorem inside : (told slope).toOption.any (·.haveInside points) = true := by decide +kernel

private theorem cube_eq_cube : TurningCube.cube = Cube27.cube := by
  unfold TurningCube.cube Cube27.cube
  rw [show -TurningCube.side / 2 = (-27 : Surd) by decide +kernel,
    show TurningCube.side / 2 = (27 : Surd) by decide +kernel]
  rfl

private theorem cutter_eq (a : P3) :
    Cutter.revolved (0, TurningCube.inner + 2) TurningCube.profile (a := a) = slope a := by
  unfold TurningCube.profile
  rw [show TurningCube.inner + 2 = (10 : Surd) by decide +kernel]
  rfl

/-- The part of the example is the cube split by the cutter `slope`. -/
theorem turningCube_eq : TurningCube.bottom = Cube27.bottom slope := by
  have e1 : TurningCube.right = Cube27.right slope := by
    unfold TurningCube.right; rw [cube_eq_cube, cutter_eq]; rfl
  have e2 : TurningCube.left = Cube27.left slope := by
    unfold TurningCube.left; rw [e1, cutter_eq]; rfl
  have e3 : TurningCube.back = Cube27.back slope := by
    unfold TurningCube.back; rw [e2, cutter_eq]; rfl
  have e4 : TurningCube.front = Cube27.front slope := by
    unfold TurningCube.front; rw [e3, cutter_eq]; rfl
  have e5 : TurningCube.top = Cube27.top slope := by
    unfold TurningCube.top; rw [e4, cutter_eq]; rfl
  unfold TurningCube.bottom
  rw [e5, cutter_eq]
  rfl

/-- **A cube in 27 bodies.** The kernel accepts the part `bottom` of the example, and it has 27 bodies. It accepts the
recipe of each, and each has an interior point and a volume that is neither zero nor infinite. Together they are the cube of
side 54, no two have an interior point in common, and their volumes add up to `54 ^ 3`. The bodies are at rest: nothing is
said about turning a layer of them. -/
theorem turningCube_bodies : InTwentySeven TurningCube.bottom :=
  turningCube_eq ▸ bottom_bodies tame_slope tools sizes inside goes

/-- **A cube in 27 bodies, by one step.** The same of the cube that is split by the cutter of the example from all six sides in one step,
with `splitEach`, in the order right, left, back, front, top, bottom: the kernel accepts the part, it has 27 bodies, none of them empty, together they are the cube, no two have an interior
point in common, and their volumes add up to `54 ^ 3`. -/
theorem slopeCubeEach_bodies : InTwentySeven (each slope) := each_bodies tame_slope tools sizes inside goes

end LeanKernel.Examples
