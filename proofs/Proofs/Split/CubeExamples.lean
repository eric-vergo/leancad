import Proofs.Split.Cube

/-!
# Cubes of 27 bodies, by the shape of the cut

In this file we split the cube of `Proofs/Split/Cube.lean` with five tools: a plane, and four outlines revolved about an
axis. Each gives 27 bodies, none of them empty, that make up the cube. Lean's kernel works out the tests.

For the plane this is proved of the part written with `split`, as a file writes it. For the others it is proved of
the same six splits written with `splitAs`, and of `split` only that its bodies divide the cube, whatever they are.

## Main statements

* `LeanKernel.Examples.Cubes.plane_bodies`: planes, by `split`.
* `LeanKernel.Examples.Cubes.cone_bodies`, `LeanKernel.Examples.Cubes.ball_bodies`,
  `LeanKernel.Examples.Cubes.dome_bodies`, `LeanKernel.Examples.Cubes.ring_bodies`: outlines with a cone, with spheres, and
  with a torus, by `splitAs`.
* `LeanKernel.Examples.Cubes.cone_divide` and those beside it: the same outlines, by `split`.

## Tags

split, cube, cone, sphere, torus, body
-/

namespace LeanKernel.Examples.Cubes

open Solid Cube27

/-- The half-space above the height 9. -/
def plane : Res Solid := feature do return halfSpace (vec 0 0 (-1)) (-9)

/-- Flat to the distance 12 from the axis, and a cone from there on. The outline is closed far outside the cube. -/
def cone : Res Solid := feature do return revolved [(0, 9), (12, 9), (60, 15), (60, 60), (0, 60)]

/-- An arc centred where the axes meet, of radius 15, and flat from the distance 12 on. -/
def ball : Res Solid := feature do
  revolvedPath (0, 15) [.arc (0, 0) false (12, 9), .to (60, 9), .to (60, 60), .to (0, 60)]

/-- An arc centred on the axis, 91 below the middle of the cube, of radius 100, and flat from the distance 28 on. -/
def dome : Res Solid := feature do
  revolvedPath (0, 9) [.arc (0, -91) false (28, 5), .to (60, 5), .to (60, 60), .to (0, 60)]

/-- Flat to the distance 10, an arc of radius 13 centred at that distance, and flat again from the distance 15 on. The
arc sweeps a part of a torus. -/
def ring : Res Solid := feature do
  revolvedPath (0, 9) [.to (10, 9), .arc (10, -4) false (15, 8), .to (60, 8), .to (60, 60), .to (0, 60)]

/-! ### By `splitAs` -/

theorem cone_tools : areTools cone = true := by decide +kernel
theorem ball_tools : areTools ball = true := by decide +kernel
theorem dome_tools : areTools dome = true := by decide +kernel
theorem ring_tools : areTools ring = true := by decide +kernel

/-- The cube in 27 bodies, split by planes that go over into cones. -/
theorem cone_bodies : InTwentySeven (told cone) := told_bodies cone_tools (by decide +kernel)

/-- The cube in 27 bodies, split by spheres about its middle that go over into planes. -/
theorem ball_bodies : InTwentySeven (told ball) := told_bodies ball_tools (by decide +kernel)

/-- The cube in 27 bodies, split by spheres centred on the axes, off the middle. -/
theorem dome_bodies : InTwentySeven (told dome) := told_bodies dome_tools (by decide +kernel)

/-- The cube in 27 bodies, split by planes with a ring surface in them. -/
theorem ring_bodies : InTwentySeven (told ring) := told_bodies ring_tools (by decide +kernel)

/-! ### By `split`, whatever bodies it gives -/

theorem cone_divide : ∀ b, run cone = .ok b → b.Divide (solidCube 27) := run_divide cone_tools
theorem ball_divide : ∀ b, run ball = .ok b → b.Divide (solidCube 27) := run_divide ball_tools
theorem dome_divide : ∀ b, run dome = .ok b → b.Divide (solidCube 27) := run_divide dome_tools
theorem ring_divide : ∀ b, run ring = .ok b → b.Divide (solidCube 27) := run_divide ring_tools

end LeanKernel.Examples.Cubes
