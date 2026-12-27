import LeanKernel.Surf

/-!
# The rotations of the regular solids

In this file we list the rotations that carry a tetrahedron, a cube and a dodecahedron to themselves, as exact numbers: 12, 24 and 60 of them.
The two-fold axes of the first and the last are the axes of the coordinates, and so are the four-fold axes of the cube. So the twelve rotations
of the tetrahedron are in both other groups. An octahedron has the rotations of the cube, and an icosahedron those of the dodecahedron.

That a list is closed and has the inverses is proved (`Spec.rotationsClosed`). That its rotations are all different, and how many places `toEach`
gives, is tested and not proved.

## Main definitions

* `LeanKernel.Rotation`: a linear map, given by where it takes the three axes.
* `LeanKernel.RotationGroup`: the three groups.
* `LeanKernel.RotationGroup.all`: the rotations of a group.
* `LeanKernel.RotationGroup.toEach`: one rotation for each place that a group takes a direction to.

## Tags

rotation, symmetry, group, tetrahedron, cube, dodecahedron, golden ratio
-/

namespace LeanKernel

/-- The linear map that takes the axes `x`, `y` and `z` to `i`, `j` and `k`. -/
structure Rotation where
  i : P3
  j : P3
  k : P3
deriving DecidableEq, Repr, Inhabited

namespace Rotation

/-- `g.on p` is where `g` takes the point `p`. -/
def on (g : Rotation) (p : P3) : P3 := g.i.smul p.x + g.j.smul p.y + g.k.smul p.z

/-- `g.after h` is first `h` and then `g`. -/
def after (g h : Rotation) : Rotation := ⟨g.on h.i, g.on h.j, g.on h.k⟩

/-- The rotation by nothing. -/
def one : Rotation := ⟨vec 1 0 0, vec 0 1 0, vec 0 0 1⟩

/-- `a.times n` is the turns by 0, 1, …, `n - 1` times `a`. -/
def times (a : Rotation) : Nat → List Rotation
  | 0 => []
  | n + 1 => one :: (a.times n).map a.after

end Rotation

/-- The golden ratio, `(1 + √5) / 2`. -/
def golden : Surd := .flat ⟨[(1, 1 / 2), (5, 1 / 2)]⟩

/-- The groups of the rotations that carry a regular solid to itself. -/
inductive RotationGroup where
  /-- The 12 rotations of the tetrahedron with a corner in the direction `(1, 1, 1)`. Its three-fold axes are the diagonals `(±1, ±1, ±1)`, its
  two-fold axes those of the coordinates. -/
  | tetrahedron
  /-- The 24 rotations of the cube with its faces square to the axes. Its two-fold axes are the directions `(0, 1, 1)` and those like it. -/
  | cube
  /-- The 60 rotations of the dodecahedron with a face in the direction `(0, 1, φ)`, `φ` the golden ratio, and a corner in the direction `(1, 1,
  1)`. The axes of the coordinates are two-fold, through the middles of edges. -/
  | dodecahedron
deriving DecidableEq, Repr, Inhabited

namespace RotationGroup

/-- The third of a turn about `(1, 1, 1)`. -/
def third : Rotation := ⟨vec 0 1 0, vec 0 0 1, vec 1 0 0⟩

/-- The quarter turn about `z`. -/
def quarter : Rotation := ⟨vec 0 1 0, vec (-1) 0 0, vec 0 0 1⟩

/-- The fifth of a turn about `(0, 1, φ)`. -/
def fifth : Rotation :=
  let half : Surd := .ofRat (1 / 2); let long := golden * half; let short := long - half
  ⟨vec short long (-half), vec (-long) half short, vec half short long⟩

/-- The half turns about the axes, and the rotation by nothing. -/
def halves : List Rotation :=
  [.one, ⟨vec 1 0 0, vec 0 (-1) 0, vec 0 0 (-1)⟩, ⟨vec (-1) 0 0, vec 0 1 0, vec 0 0 (-1)⟩, ⟨vec (-1) 0 0, vec 0 (-1) 0, vec 0 0 1⟩]

/-- The rotations of the tetrahedron. -/
def twelve : List Rotation := (third.times 3).flatMap fun g => halves.map (·.after g)

/-- The rotations of the group, each once, the one by nothing first. The faces of polyhedra and the copies of a pattern are numbered in this
order. The first 12 are those of the tetrahedron. -/
def all : RotationGroup → List Rotation
  | tetrahedron => twelve
  | cube => (quarter.times 2).flatMap fun g => twelve.map (·.after g)
  | dodecahedron => (fifth.times 5).flatMap fun g => twelve.map (·.after g)

/-- `G.toEach v` is, of the rotations of the group `G`, the first that takes the vector `v` to each of the places it can go to, each with
that place. For a vector along an axis there are fewer places than rotations: 12 for the axis through a face of the dodecahedron. -/
def toEach (G : RotationGroup) (v : P3) : List (Rotation × P3) :=
  (G.all.foldl (fun l g => let p := g.on v; if l.any (·.2 == p) then l else (g, p) :: l) []).reverse

/-- The rotations of the group `G`, other than that by nothing, that keep the vector `v`: the turns about its line. -/
def about (G : RotationGroup) (v : P3) : List Rotation :=
  G.all.filter fun g => g.on v == v && !(g.i == vec 1 0 0 && g.j == vec 0 1 0)

end RotationGroup
end LeanKernel
