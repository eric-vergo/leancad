import Proofs.Split.Cube

/-!
# Cubes of 27 bodies, by the profile of the cut

In this file we split the cube of `Proofs/Split/Cube.lean` with five cutters: a plane, and four open profiles revolved about
each axis. Lean's kernel works out that the kernel accepts them and that each of the 27 bodies has a point inside.

What is proved here of the 27 bodies is about the splits that are told which bodies to split. For `split`, which finds
out itself, `Proofs/Split/TurningCube.lean` has the profile of straight lines, and the theorems `…_divide` say of all five that the bodies
divide the cube, whatever they are.

## Main statements

* `LeanKernel.Examples.Cubes.plane_bodies`, `LeanKernel.Examples.Cubes.slope_bodies`, `LeanKernel.Examples.Cubes.ball_bodies`,
  `LeanKernel.Examples.Cubes.dome_bodies`, `LeanKernel.Examples.Cubes.ring_bodies`: the 27 bodies.

## Tags

split, cube, cone, sphere, torus, body
-/

namespace LeanKernel.Examples.Cubes

open Solid Cube27

/-- A plane at the distance 8 from the middle. -/
def plane (a : P3) : Cutter := .plane (a.smul 8) a

/-- Flat, down a slope, and flat again. The slope sweeps a cone. -/
def slope (a : P3) : Cutter := .revolved (0, 10) [.to (8, 10), .to (12, 8), .to (30, 8)] (a := a)

/-- An arc centred where the axes meet, of radius 15, and flat from the distance 12 on. The arc sweeps a part of a sphere. -/
def ball (a : P3) : Cutter := .revolved (0, 15) [.arc (0, 0) false (12, 9), .to (30, 9)] (a := a)

/-- An arc of radius 100 centred on the axis, 91 behind the middle of the cube, and flat from the distance 28 on. -/
def dome (a : P3) : Cutter := .revolved (0, 9) [.arc (0, -91) false (28, 5), .to (30, 5)] (a := a)

/-- Flat to the distance 10, an arc of radius 13 centred at that distance, and flat again from the distance 15 on. The
arc sweeps a part of a torus. -/
def ring (a : P3) : Cutter := .revolved (0, 9) [.to (10, 9), .arc (10, -4) false (15, 8), .to (30, 8)] (a := a)

theorem tame_plane (a : P3) : (plane a).Tame := Cutter.tame_plane _ _
theorem tame_slope (a : P3) : (slope a).Tame := Cutter.tame_revolved (by simp [Spec.IsArc]) _ _ _
theorem tame_ball (a : P3) : (ball a).Tame := Cutter.tame_revolved (by simp [Spec.IsArc]) _ _ _
theorem tame_dome (a : P3) : (dome a).Tame := Cutter.tame_revolved (by simp [Spec.IsArc]) _ _ _
theorem tame_ring (a : P3) : (ring a).Tame := Cutter.tame_revolved (by simp [Spec.IsArc]) _ _ _

/-! ### The bodies of the splits that are told -/

/-- Split by planes. -/
theorem plane_bodies : InTwentySeven (told plane) := told_bodies tame_plane (by decide +kernel) (by decide +kernel)

/-- Split by planes with a cone between them. -/
theorem slope_bodies : InTwentySeven (told slope) := told_bodies tame_slope (by decide +kernel) (by decide +kernel)

/-- Split by spheres about the middle of the cube that go over into planes. -/
theorem ball_bodies : InTwentySeven (told ball) := told_bodies tame_ball (by decide +kernel) (by decide +kernel)

/-- Split by spheres centred on the axes, off the middle of the cube. -/
theorem dome_bodies : InTwentySeven (told dome) := told_bodies tame_dome (by decide +kernel) (by decide +kernel)

/-- Split by planes with a part of a torus between them. -/
theorem ring_bodies : InTwentySeven (told ring) := told_bodies tame_ring (by decide +kernel) (by decide +kernel)

/-! ### Whatever bodies `split` gives -/

theorem plane_divide : ∀ b, bottom plane = .ok b → b.Divide (solidCube 27) := bottom_divide tame_plane
theorem slope_divide : ∀ b, bottom slope = .ok b → b.Divide (solidCube 27) := bottom_divide tame_slope
theorem ball_divide : ∀ b, bottom ball = .ok b → b.Divide (solidCube 27) := bottom_divide tame_ball
theorem dome_divide : ∀ b, bottom dome = .ok b → b.Divide (solidCube 27) := bottom_divide tame_dome
theorem ring_divide : ∀ b, bottom ring = .ok b → b.Divide (solidCube 27) := bottom_divide tame_ring

end LeanKernel.Examples.Cubes
