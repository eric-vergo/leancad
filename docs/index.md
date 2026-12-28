# leancad

leancad is a boundary representation (B-rep) CAD kernel written in Lean 4. This page covers how to build and use it,
what is proved about it, and where it is not exact. The [README](https://github.com/netrondev/leancad#readme) has an
introduction, an example and an overview of the files.

## Building

* To build the kernel, which needs only Lean, run `lake build`.
* To run every example case, run `.lake/build/bin/kernel`. Pass a word, as in `kernel sphere`, to run only the cases
  whose names contain it, `kernel bounds` for close bounds on the volumes that are approximate or missing, and
  `kernel step DIR` to also write each case to `DIR` as STEP.
* To run the tests, run `lake exe tests DIR [N]`. This runs `N` of the 1000 random pairs (CI uses 100) and writes the
  STEP files to `DIR`. `lake exe lofttests` runs the tests of smooth lofts, with their triangles and files.
* To run ordinary mechanical parts, `Examples/Parts`, and compare their volumes, marks and times with a table, run
  `lake build LeanKernel:shared Examples`, then
  `lake env lean --load-dynlib=.lake/build/lib/libleancad_LeanKernel.dylib --run Examples/PartsBench.lean [NAME …]`
  (`.so` in place of `.dylib` on Linux).
* To check the proofs, which need Mathlib and [LeanCert](https://github.com/alerad/leancert), run `lake build` in `proofs/`. The proofs in
  `proofs/LongProofs` take minutes and more than 10 GB of memory each, and are built by `lake build LongProofs`.

## Using leancad as a dependency

Add one of the following to your `lakefile.toml`, on the Lean version given in `lean-toolchain`:

```toml
# The kernel alone, which needs nothing but Lean.
[[require]]
name = "leancad"
git = "https://github.com/netrondev/leancad"
rev = "main"

# The kernel with its proofs, which brings in Mathlib and LeanCert.
[[require]]
name = "leancad_proofs"
git = "https://github.com/netrondev/leancad"
rev = "main"
subDir = "proofs"
```

Then `import LeanKernel`, or `import Proofs.Recipe` for `volume_mem`, `fit` and `boxed`.

## Proofs

Every solid also defines a set of points, `s.body : Set (Fin 3 → ℝ)`, so Mathlib's sets and measures apply to it. The
package in `proofs/` connects the two. For the Menger sponge from the README's example, in [`proofs/Proofs/Sponge.lean`](https://github.com/netrondev/leancad/blob/main/proofs/Proofs/Sponge.lean):

```lean
import Proofs.Recipe
import Examples.Sponge
open LeanKernel Solid MeasureTheory Examples

theorem bounds_run : ((spongeInBall 1).volumeBetween 8).any (fun b => 14 ≤ b.1 && b.2 ≤ 21) = true := by decide +kernel

theorem volume_in_ball : volume.real (spongeInBall 1).body ∈ Set.Icc (14 : ℝ) 21 := by
  have h := volume_mem (by unfold spongeInBall; fit) (by unfold spongeInBall; boxed) 8 bounds_run
  exact_mod_cast h
```

Here `volume` is Mathlib's Lebesgue measure. `volumeBetween` bisects space to find a lower and an upper bound for the
volume, `decide +kernel` has Lean's kernel evaluate it, and `volume_mem` proves that the bounds are correct. The tactics
`fit` and `boxed` discharge the side conditions for recipes built from blocks, balls, cylinders and tori (`ring`). The
proof uses only Lean's three standard axioms. The closed forms in the README's table are computed by the kernel; their
correctness is so far proved only for [a few solids](#what-is-proved), and this is not one of them.

## Trimming

Trimming follows `lean/BRep` in [cadrs](https://github.com/netrondev/cadrs): we split along every intersection curve and
then decide once for each piece whether to keep it. `proofs/Proofs/BRep` contains the files copied from there
(`Family`, `Boolean`, `Search`). They state the theory that the kernel follows, but nothing connects them to the
kernel's code yet.

## Options

Where an operation has more than one correct result, an option selects which one is returned. All options are listed
here.

### Union: merging parts that touch

`Solid.unite parts merge` combines solids. The flag `merge`, which defaults to `true`, determines what happens to parts
that touch without overlapping.

| The parts share | `merge := true` | `merge := false` |
|---|---|---|
| volume | one body | one body |
| only area (a face, or part of one) | one body | separate bodies |
| only an edge, a line or a point | separate bodies | separate bodies |
| nothing | separate bodies | separate bodies |

```lean
import LeanKernel
open LeanKernel Solid

def plate := block (vec 0 0 0) (vec 4 4 1)
def post  := block (vec 1 1 1) (vec 2 2 3)     -- stands on the plate

def volumes (merge : Bool) : Res (List String) := do
  return (← (← unite [plate, post] merge).mapM report).map fun r => toString r.volume

#eval volumes true     -- ["18"]: one body
#eval volumes false    -- ["16", "2"]: two bodies
#eval do steps (← unite [plate, post] false) "post"    -- both in one STEP file
```

* Merge parts that are one piece of material, such as a boss on a plate. Keep apart parts that are not, such as a plug
  in its hole or the parts of an assembly.
* Overlap is transitive: if `A` and `B` both overlap `C`, all three form one body, even if `A` and `B` only touch.
* Separate bodies share no face, edge or vertex in the STEP file. Each is closed on its own, with its own face where they
  touch.
* With `true` the result is a single recipe `A ∪ B ∪ …`, even when it has several bodies. Its report covers all of
  them, and its STEP file contains one solid per body. With `false` the result is one recipe per body.
* `A ∪ B` is the same as `merge := true`.
* A single body may still touch itself along an edge or at a point. It remains one body, with an edge and a vertex there
  for each side.

## Notes

A part of a recipe can carry a note: `Solid.note n s` is the solid `s` with the note `n` on it, as Lean's
`Expr.mdata` carries data on a term that the term's meaning ignores. A note (`Note`) has a mark, `mark : Exactness`,
`exact` unless given, tags, `tags : List String`, empty unless given, and tags of single surfaces,
`sides : List (Surf × List String)`, which operations give (section "Tags"). An operation that reads a boundary or
takes an `Angle` marks what it makes with `Solid.withMark` (section "Where it is not exact"), and one that builds a
part from numbers it reads through notes passes their marks on with `Solid.markedAs` (below); tags name parts
(section "Tags").

```lean
import LeanKernel
open LeanKernel Solid

def plate := block (vec 0 0 0) (vec 4 4 1)
def named := Solid.note { tags := ["plate"] } plate
def rounded := Solid.note { mark := .rounded } plate
def nothing := Solid.note { mark := .rounded } (block (vec 5 5 5) (vec 6 6 6))

#eval do return toString (← named.report).volume                  -- "16", as for the plate
#eval do return toString (← rounded.report).exactness             -- "rounded"
#eval do return toString (← (plate \ nothing).report).exactness   -- "rounded", though it takes nothing away
```

* A note changes no point: `.note n s` holds the points of `s` (`Solid.holds`), with its surfaces, its boxes and its
  reason for a refusal. Its volume, area and counts are those of `s`.
* The mark of the boundary (`Brep.exactness`, and so `Report.exactness`) is the least of how the boundary was found and
  of the mark of every note in the recipe (`Solid.exactness`), also of a note on a part that turns out not to matter.
  The order is `approximate < rounded < exact`, and `Exactness.min` takes the lesser. A recipe with no note below
  `exact` gets the report it would get without its notes.
* An operation that reads a recipe's shape, such as `spin`, `turn`, `slid`, `grown` and `shrunk`, keeps the notes on
  the parts it returns: a noted block turns, slides and grows as the bare block does, and the result has the note around
  it. Where an operation builds a new part from numbers it reads through a note inside a part, as `spin` reads the
  half-spaces of an intersection, the new part has a note with the least mark it read and the tags that every surface
  it read carries (`Solid.markedAs`), and with the other tags of a flat face where it is told in which plane the face
  ends up. Any other tag of only some of the surfaces is given up.
* An operation whose result holds its input, such as a chamfer, a round, a shell, an offset, a draft or a placement,
  keeps the input's notes in it. `edited` keeps them where it moves faces in the recipe. Where it deletes faces, or a moved face
  passes another and the recipe does not say so itself (`fromFaces`, `swept`), it builds a new recipe, as `wrapped` does. These keep
  none of the notes; they carry the tags as section "Tags" says, and are marked no more exact than the input's recipe and
  the boundary they are read from.
* `s.withMark m` is `s` with a note of the mark `m` around it, where that lowers the least mark of `s`, and `s`
  itself otherwise. It is how a recipe says that it takes a number rounded before it entered, and how an operation
  marks what it makes from a boundary or an angle; it never removes or replaces a note.

## Tags

A note's tags name a part of a recipe. `s.tagged t` is `s` with a note of the one tag `t`. The faces of the boundary
carry the tags of the parts they lie on (`Brep.faceTags`, in `LeanKernel/Tags.lean`), and edges are named by their faces
(`Brep.edgeTags`).

```lean
import LeanKernel
open LeanKernel Solid

def plate := block (vec 0 0 0) (vec 10 6 1)
def bore := cylinder (vec 3 3 (-1)) (vec 3 3 2) 1
def part := plate.tagged "plate" \ bore.tagged "bore"

#eval do return ((← Brep.make part).faceTags part).map FaceTags.tags
  -- [["plate"], ["plate"], ["plate"], ["plate"], ["plate"], ["plate"], ["bore"]]
```

* `b.faceTags s` gives each face of `b = Brep.make s` in the order of `Brep.faces`, as its surface's index in
  `Brep.surfs`, its side and its tags. Its length and order are those of `Brep.faces`, which is proved
  (`Brep.faceTags_faces`). A face carries the tags of every part of `s` that has its surface, matched by
  `Surf.same`: where two parts share a surface, as two halves of a block share their top, the face there carries both
  names. Faces are matched to the recipe after the boundary is built, and nothing that builds it reads a tag, so a tag
  changes no point, measure, count or refusal.
* A tag survives every change of the recipe that does not touch its part: a face is found by its surface, not by the
  position of its surface in the recipe.
* `b.edgeTags s` names each edge by its faces, as `faceTags` gives them, and by how many edges before it in
  `Brep.edges` bound the same faces. Along a line or a conic the edges come in the curve's order, decided exactly;
  along a traced curve they come in the order of its parameters, which are found in floating point.
* `s.taggedOn pick t` names single surfaces: `(block o p).taggedOn (facing (vec 0 0 1) 2) "top"`.
  It is refused where `pick` accepts none. `facing n d` is asked about a face as it faces out of the solid, so the wall of
  a hole is named by the direction into the hole.
* A tag stays with its own face through an operation. A chamfer, a round, a shell or a wrap leaves the faces of its input
  their tags. `edited`, `drafted`, `grown`, `shrunk`, `sharply` and a placement move faces, and each takes its tags along. `slid` moves the flat faces that look ahead, and `spin` and `turn`
  leave those square to the axis in place; the other faces of what is swept have no tag but those of the whole part.
* `s.naming t f` is `f s` with the tag `t` on the faces that the operation `f` makes, and on no other. Without it, a new
  face carries only the tags that all the faces it was made between have: a chamfer's or a round's those of both faces of
  its edge, what a ball leaves at a vertex those of every face there, and the inside of a wall those that its face shares
  with every face beside it. A tag of one face alone never spreads to a new one.
* A tag that cannot be told for certain is given up. Tags are kept by surface, so where a new face lies in the surface of
  an old one, or an operation moves two faces into one plane, that surface keeps only the tags that both have, and
  `naming` gives it none.
* Without its notes, what an operation gives for a tagged recipe is what it gives for the recipe without tags, so a later
  operation takes it alike; a recipe without tags gets no note. Two recipes that differ in their tags alone have one
  boundary and one report, which is proved (`Spec.sameBare_holds`, in `proofs/Proofs/Names.lean`).

```lean
import LeanKernel
open LeanKernel Solid

def drilled := block (vec 0 0 0) (vec 10 6 2) \ (cylinder (vec 3 3 (-1)) (vec 3 3 3) 1).tagged "bore"
def eased := drilled.naming "round" (·.filleted (fun p => p.x == 10 && p.z == 2) 1)

#eval do return ((← Brep.make (← eased)).faceTags (← eased)).map FaceTags.tags
  -- [[], [], [], [], [], [], ["bore"], ["round"]]: nothing on the six faces of the block
```

* `r.tagsIn s` gives the tags of each surface a refusal `r` of `Brep.make s` is about.
* A tag is the user's text. The kernel neither checks nor escapes it: a line break or a right-to-left override passes
  through as written, and a reader that shows a tag must treat it as untrusted.

## Features, names and picks

A part can be written as a chain of features, each a definition of its own that starts with the word `feature`. Its faces then
have names, and a later feature picks edges and faces by them (`LeanKernel/Feature.lean`, `Select.lean`).

```lean
import LeanKernel
open LeanKernel Solid

def base : Res Solid := feature do return block (vec 0 0 0) (vec 4 2 1)
def drilled : Res Solid := feature do return (← base) \ cylinder (vec 1 1 (-1)) (vec 1 1 2) (1 / 4)
def rounded : Res Solid := feature do (← drilled).filletedOn [.edge "base.top" "base.right"] (1 / 4)

#eval do return (← Brep.make (← rounded)).faceNames (← rounded)
```

* A name is that of the feature, taken from its definition, and that of the side: `base.top`, `drilled.wall`. A
  flat side square to an axis is `top`, `bottom`, `right`, `left`, `back` or `front` of the part it was made as, so a pocket's floor
  is the `bottom` of what was cut out. A curved side is a `wall`, the ends of an aslant cylinder or cone are `start` and `end` or
  `narrow` and `wide`, and any other side is a `face`. A face keeps the name it got first.
* What a round or a chamfer makes has the names of the two faces beside its edge: `rounded.base:right&base:top` lies between `base.right` and
  `base.top`, and the ball where three rounds meet is `rounded.base:front&base:right&base:top`. Between `base.top` and
  `wall.right` it is `rounded.base:top&wall:right`. They stand in the order of the alphabet, and the name does not depend on which
  edges are picked with it or in what order. Rounds of several edges between the same two faces share a name.
* A feature that makes several shapes numbers them from the second on, by their places in the recipe: the tops of two blocks in
  the feature `lugs` are `lugs.top` and `lugs.piece2.top`. It does so where each is a block, a cylinder, a cone, a ball, a
  half-space, or an outline by `extruded`, `extrudedPath`, `revolved` or `revolvedPath`. An outline is one piece, and what is
  cut out of it belongs to it: the top of a plate with holes is `plate.top`.
* Where several pieces of a feature have a face of one name and no number tells them apart, as with `extrude` used twice, the
  name ends in a star, `raw.top*`, and a pick by it is refused, also where only one of the faces shows.
* `numbered l` tells copies apart: `cuts plate (numbered l)` in the feature `holes` gives `holes.1.wall`, `holes.2.wall`. In a
  pattern of rows and columns, number the copies in a row, and then the rows, so that a longer row changes no other number.
* A face has the names of the parts that bound the solid there, and no name of a part that was cut away or covered at that place.
  The pieces that a round or a chamfer makes have names of that feature only.
* `extruded`, `extrudedPath`, `revolved` and `revolvedPath` make what `extrude` and the others make, with a name for the wall over
  each side of the outline: the one it is given, or `side1`, `side2` and so on (`LeanKernel/Outlined.lean`).
* A pick says how many edges or faces it is for, and is refused where it finds another number, with what it found. So when a size
  changes, a round stays on its edge or is refused. `ends` picks by the faces that an edge ends at. `nth` counts along the straight
  line that the edges lie on, and is refused where they lie on none.
* A name that several faces of the recipe have picks nothing, also where only one of them shows. `Brep.edgePicks` and
  `Brep.facePicks` give the pick to write for an edge or a face that a person points at, each tried, or say why there is none.
* A changed recipe can leave a pick without its face, or give the old name to another one. `(← Brep.make old).facesAgain new l` finds
  the faces at the places `l` again in the boundary `new`: the same side of the same surface, with the same outline edge for edge.
  `facesKept` asks for a common stretch of outline only, for what uses no more than the plane of a face, and `edgesAgain` is for edges.
  `facePickAgain` and `edgePickAgain` write the pick that means them now, and `facesLeft` and `edgesLeft` tell where a pick has moved from a
  face or an edge that is still there. A face that is found twice is not chosen, and nothing is found in an approximate
  boundary (`LeanKernel/FoundAgain.lean`, `Proofs/FoundAgain.lean`).
* Where two parts are flush, their faces are one face, which has the names of both. A pick of it has to give them all (`also`). An
  edge that runs along both has both names too, and either picks the whole of it. Where an edge was followed in floating point and
  several parts have its surface, their names are not shown there, and a pick by them is refused.
* `setbackOn faces t` moves faces into the part by `t`, or out of it where `t` is below 0; all others stay, and end sooner or run on
  to them. `(← split1).setback ["split1"] (1 / 10)` does so on every body with all faces that the split made, which leaves a gap of
  twice as much between two bodies that touched. Copies of what the split made move too, and `Bodies.facesMadeBy` tells beforehand
  how many faces on which bodies. The faces keep their names, and where they cannot it is refused. With `t` below 0 bodies that
  touched overlap afterwards. A feature is named as at the front of its faces' names, or after the name and number of a copy: `up` in
  `up.wall` and `mir.2.up.wall`, not in `cuts.up.plane`. Do it before the edges there are rounded, or pick the rounds too. Where a
  face would vanish, it is refused, with an amount that fits if one is found.
* `filletedAcross one other r` rounds from one face to another that it need not meet, over a chamfer, a smaller round, a step, a
  groove or a web between them (`LeanKernel/Across.lean`). `filletedOver one middle other` rounds the face `middle` away into the two
  beside it, as the top of a rib, with the one ball that touches all three, and `radiiOver` gives its radius, which is exact. The
  faces and those between them run along one line or round one axis; others are refused. Where the two faces meet in several places,
  each is rounded. The ball has to rest on both faces all along them: where what lies between changes, as at a notch or a boss, and it
  does not, or where two balls would do, the round is refused, and it is best made before the notch or the boss. Where another part
  of the solid buries one of the faces, or what lies between them, along a part of the length, the round stops there, as the round of
  an edge does; to round all along, make the round before the parts are joined. A radius that does
  not fit is refused with one at the end of what does, where it is found and can be made.
* `filletedOnEach` makes rounds of several radii at once. `shelledOn faces t` hollows a part out to a wall of thickness `t`, open at
  `faces`, and with `(outward := true)` puts the wall round it. The far side of the wall behind `base.right` is `hollow.base:right` for
  the feature `hollow` that makes the shell. `draftedOn faces pull level a` tilts faces, which keep their names.
* A round or a chamfer that is too large for the faces beside its edges is refused, and where a smaller size is found and can be made
  the refusal gives it. A shell that is too thick for the part says what it has to be thinner than. Of these, each result
  is looked at again: a shell or a draft with a face that no face of the part has moved to is refused. `shelledOn` and `sharply` move
  the sides of a recipe's parts one by one only where the boundary shows that this moves the faces of the part, all of
  them still meeting as before (`Brep.moves`). Else they go by the faces themselves, since two cuts side by side would come apart.
* A feature that is refused refuses every one after it, with the same reason and its own name in `Refusal.feature`. So is a feature
  of several bodies where one of them has a refused part (`Spec.soundBodies_holds`). `suppressed before after` leaves the feature
  `after` out. Where `after` splits a part of one solid, what is left is one body without a name.
* `(← part).split tool` gives two bodies, `f.inside` and `f.outside` for the feature `f`, and `Bodies.split` splits some or all of
  several. A body that no feature changes keeps its boundary and its report. `Spec.splitBodies_holds` says which bodies a split gives.
  What a split gives of a body is no more exact than what tells on which side of the tool the body is: a body that a rounded tool touches
  is `rounded`, unless their boxes have a clear gap. A cutter takes the numbers of its profile, axis or plane as exact, and one that
  was rounded before has to be told: `(Cutter.revolved start legs).withMark (degreesExactness a)`. All halves then have that mark, and
  so do the bodies that `splitEach`, `keep` and `without` give of them (`Proofs/Split/Marks.lean`).
  Where one tool splits a part a second time, in another place, its names get the split before them: `right.knife.wall`.
  `Examples/Features/PuzzleCube.lean` splits a cube into 27.
* The recipe of a revolved or extruded cutter is written over the surfaces that its sides sweep, and few others, with the same names
  (`Solid.fewer`, `LeanKernel/Fewer.lean`), so that the steps after a split have less to go through. All regions between the surfaces
  are looked at, exactly, and where the two recipes differ on one, or two sides with names of their own lie on one surface, or a side is
  a conic arc, the cutter keeps the recipe that is put together from convex parts.
  The boundary can have an edge in more or fewer pieces with the one recipe than with the other, and a pick counts pieces: where a cutter
  gets another recipe, a pick with an `nth` or a `count` may need another number.
* `(← part).cutBy tool` cuts a solid from the bodies of a part, `keptIn` keeps what lies in it, `joinTo` joins it to one body, and
  `withBody` makes it a body of its own (`LeanKernel/Joining.lean`). A body that `cutBy` or `keptIn` leaves as it is, is no more exact than
  what tells so: `approximate` beside a solid that is approximate, and `rounded` beside one that is rounded, unless their boxes have a
  clear gap.
  The same holds for `split` and `joinTo`. A piece that `joinTo` joins may not overlap another body.
* What `withBody` adds can also be a gear, a thread, a pipe or a loft, and so can the part that it is added to:
  `def pair : Res Bodies := feature do (← wheel).withBody (← pinion)` has the bodies `pair.base` and `pair`, whether each of the two is a solid or
  a recipe in floating point. A body made of such a recipe has no exact solid, and the other one keeps its own mark.
* A body that `withBody` adds may overlap another one, as where a later feature makes room for it. Nothing about it is decided
  by the others, so each body is as exact as its own recipe. `Bodies.overlaps` tells which pairs of
  the bodies of a part are not shown to be apart, from their finished recipes, whatever features made them (`LeanKernel/Overlap.lean`).
  With numbers that are not exact, this has the mark of the bodies that were compared (`Bodies.meetings`).
  Only where there is none do the volumes of the bodies add up to that of the part. `Spec.partsApart_holds` says what the recipes alone show.
* `(← part).splitEach [("up", ← lid), ("right", ← side)]` splits by several tools in one feature. A body is named after the tools it
  lies in, `f.up.right`, or `f.core` where it lies in none. `(← part).keep l` takes the bodies that `l` names, `without l` the
  others (`LeanKernel/Parting.lean`). The name of a tool has no full stop.
  When a tool splits a selected body, both halves stay selected for the remaining tools, whatever their names.
* For a part with distinct body names, successful splits, copies and mirrors keep the names distinct.
  Look at `part.names` for the names in order.
  If a new half and a body that keeps its name both ask for `stock.cut.inside`, the new half gets
  `stock.cut.inside_`. If this too is taken, it gets `stock.cut.inside__`, and so on. Among new bodies
  the first in order has priority. Each suffix avoids all the original names, all names proposed for
  the result and every name already assigned. Distinct proposals pass unchanged. Explicit names
  given to `beside` or `withBody` must be free. A change supplied to `Bodies.met` that gives two
  bodies the same name is refused, with the names of the bodies it would affect.
* `(← part).drilledOn (.face "base.top") [(1, 1), (3, 1)] (.through 1)` drills holes into a flat face at places of its plane. A hole
  is `.through d` or `.blind d depth`, and its mouth `.counterbore d depth` or `.countersink d` (`LeanKernel/Holes.lean`).
  Holes that leave nothing of the part are refused. `(← drilled).repeatedAround ["drilled"] .z 4` takes away again, round an axis, what the
  feature `drilled` took away, and `repeatedSixWays ["drilled"]` does so in all six directions of the axes (`LeanKernel/Repeats.lean`).
  In a part of several bodies each body gets the holes that meet it, or only the bodies
  that `only` names.
* `(← part).translated (.along (vec 0 0 1) 10)` moves a part along a direction, `.vector (vec 1 2 3)` by a vector, and `rotated .z 90`
  turns it about an axis by an angle in degrees (`LeanKernel/Moving.lean`). Its faces keep their names. With `(keep := true)` the part is
  joined to that copy of it, whose faces are named as those of a pattern, `f.2.top` by the feature `f`. `duplicated` and `duplicatedAround`
  give the part and the copy as the bodies `f.1` and `f.2`. In a part of several bodies each of these is for the bodies that `only` names,
  or for all, and the copy of the body `b` is `b.f.2`. A copy that is where the original is, is refused, and so is a body that would
  overlap another one. A turn is exact by a multiple of 3 degrees, and else `rounded`.
* `(← part).scaledAbout k centre` makes a part `k` times as large about a point, and `offsetBy t` makes it thicker by `t` on every face, or
  thinner where `t` is below 0 (`LeanKernel/Resized.lean`). The faces keep their names. An offset keeps the corners sharp, and is refused, with
  an amount that fits if one is found, where a face would vanish. With `(rounded := true)` the outer edges get rounds.
* A plane can be a step of a part too, of the type `Res FaceFrame`: `(← lid).beside 5` at a distance from a plane or a face,
  `FaceFrame.leaning .xy axis 30` through a line at an angle to it, `midway` between two that are parallel, and `FaceFrame.through a b c`
  through three points (`LeanKernel/Datum.lean`). It is found again when the part changes, and refused where there is none.
* `gear1 : Res Solid := Gear.spur 2 20 10 (bore := 8)` is a spur gear of the module 2 with 20 teeth, 10 wide, with a hole of the diameter 8
  (`LeanKernel/Gear.lean`). `Gear.spur 2 40 10 (beside := 20)` stands beside it and meshes with it. `backlash` is the play of the two along the
  pitch circle, and `pressure` the pressure angle, 20 degrees unless it is given. The flanks are arcs within 0.005 of the involute, or within
  `within`, so a gear has the mark `rounded`, and its remarks tell the distance. Too few teeth to run evenly are refused, with the
  smallest number that fits. Its faces are `gear1.top`, `.bottom`, `.bore`, `.tip`, `.root.1` and `.flank.1.left.1`.
* `Gear.Spec` is one record for the numbers of a gear of any type: spur, helical, herringbone, toothed ring, rack, bevel, worm and worm wheel
  (`LeanKernel/GearSpec.lean`). `g.checked` refuses numbers that make no gear, with the number that would fit. `g.round`, `g.flat`, `g.cone` and
  `g.screw` are its sizes, as enclosures, and `g.cutForMate` is how much shorter its teeth are for its mate. `g.meets h` is the place of a second gear
  in mesh with the first and how many teeth are in contact, or the reason why the two do not fit. `Gear.toothedSpec 2 8 10` has the profile shift that
  8 teeth need. The functions `Gear.ring`, `.bevel`, `.worm` and `.wormWheel` (`LeanKernel/Gears.lean`) check their numbers and
  then refuse, since their surfaces are not made yet.
* `gear2 := Gear.toothed 2 20 10 (bore := 8) (helix := 20) (hand := .left)` is a gear with involute teeth from 6 teeth up: a spur gear without `helix`, and with
  `double := true` a herringbone gear. It is a recipe in floating point, so a part with it is marked `approximate`. A bore, a keyway, a hub and holes are
  joined and cut as for any part, and `volumeWithin` gives computed bounds. `Gear.beside g h x` puts `x`, the gear with the numbers `h`, where it meshes with
  the one with the numbers `g`, and `(← (← gear1).bodies "one").beside "two" x` makes the two one part of two bodies.
  The edges of a gear cannot be rounded: round the blank before, and keep `gear ∩ blank`.
* `bar : Res Solid := Gear.rack 2 9 10 5` has nine straight teeth along x, pointing towards +y.
  The pitch line is on y = 0. The bar is 10 wide along z and 5 deep below the roots.
  With `helix := 25` it leans towards −x for the right hand, towards +x for the left.
  With `double := true` it turns back halfway up. Its ends are below the outer flanks.
  The pitch involves π, so its mark is `rounded`. For the chosen dimensions its faces
  are exact planes and its volume is exact. The first tooth has the least x.
  `bar.flank.1.left` faces the second tooth across `bar.root.1`. For a double the
  flanks and roots have `.lower` and `.upper` after their names. The two planes at
  either end share a name, so it cannot pick just one of them.
* `ball1 : Res Solid := feature do polyhedron .truncatedIcosahedron (.edge 10)` is a Platonic, Archimedean or Catalan solid about the origin
  (`LeanKernel/Polyhedron.lean`): 31 kinds, each given by one length, `.edge`, `.across` two opposite faces, `.circumradius`, `.midradius` or
  `.inradius`, and those with edges of several lengths by `.shortEdge` or `.longEdge`. A size that a kind does not have is refused. The faces are
  `ball1.pentagon.1` to `.12` and `ball1.hexagon.1` to `.20`. The snub cube, the snub dodecahedron and their duals have the mark `rounded`.
* `s.cutCopies tool (.turns .dodecahedron (some dir))` repeats a cut by the rotations of a dodecahedron, a cube or a tetrahedron
  (`LeanKernel/Rotations.lean`), one copy for each direction that they take `dir` to. Without `dir` there is one for each of the 60, 24 or 12
  rotations. `joinCopies`, `copied`, `copiedApart` and `repeated` take the same pattern.
  A tool whose recipe does not show that it is the same after the group's turns about `dir`, such as a slot about a four-fold axis, gets a copy
  for each of those turns that gives another one, numbered `3`, `3-2` and so on in the place `3`, with a remark. In `without`, `3-2` is that copy and `3` the whole place. `cutCopies` after
  `joinCopies` cuts into the joined pieces of all copies.
* A name is a tag, and changes no point, measure or mark. A tag of the user's that has a full stop in it is no different from the
  name of a feature.

## Contours with holes

`Solid.outlines` takes simple closed polygons in any order. It fills where the sum of their
winding numbers is nonzero. For example, the inner rectangle below runs clockwise and makes
a hole. Reverse it and the entire outer rectangle stays filled.

```lean
import LeanKernel
open LeanKernel Solid

def frame : Res Solid := do
  let os ← outlines [[(1, 1), (1, 3), (5, 3), (5, 1)], [(0, 0), (6, 0), (6, 4), (0, 4)]]
  return unions (os.map fun o => o.extrude 0 2)
```

Each `Perforated` has a counterclockwise `rim` and clockwise `holes` in input order. An island in
a hole starts its own piece. `Perforated.extrude` takes away just that piece's holes, so an
island survives when the pieces are joined. Contours that cross or touch are refused. The
input consists of straight sides. Any approximation of a curve must be accounted for separately.

`Solid.outlines_correct` in `LeanKernel/Contours.lean` checks the signs and nesting of
polygonal contours. `Solid.fill_transitions` accounts for every boundary where the computed
winding changes between zero and nonzero. Each hole goes to the first enclosing rim in
reverse computed order. These are statements about the kernel's segment tests, signed areas
and ray counts. The connection to the interior of a real polygon is outside these theorems.

## Raised and cut letters

`Lettering.mark` places a string on a rectangular patch of a flat face. Supply a table
from characters to optional glyphs. A glyph gives the advance to the next cell and
the contours in units of the text height. Each contour closes back to its first point.
The example cuts three bars one unit wide, then shows how to raise them instead.

```lean
import LeanKernel.Lettering
open LeanKernel

def bars : Lettering.Table
  | 'I' => some ⟨1 / 4, [[(0, 0), (1 / 4, 0), (1 / 4, 1), (0, 1)]]⟩
  | _ => none

def plate := Solid.block (vec 0 0 (-2)) (vec 16 8 0)
def face : Lettering.Patch := ⟨FaceFrame.xy, 16, 8, 2⟩
def lettering : Lettering.Style :=
  { size := 4, depth := 1, least := 1, x := 1, y := 2, gap := 1, role := .cut }

def cut : Res Solid := Lettering.mark plate face lettering bars "III"
def raised : Res Solid := Lettering.mark plate face { lettering with role := .raised } bars "III"
```

The patch starts at the frame origin and extends along its two in-plane axes. The
third axis points out of the part. The patch here is 16 by 8 with two units of backing.
The first cell starts at `(x, y)`. Each step is the scaled advance plus `gap`.
Supply a table entry for each character, even a space. In `Examples/FaceText.lean`,
the table `Lettering.Sample.glyphs` gives the O a square opening and the space
an empty outline. With `Lettering.Sample.relief`, the I starts at x = 6
in `OI` and x = 9 in `O I`.

Missing characters, cells outside the patch and undersized features are refused.
A cut must be shallower than the backing.
The host must fill the whole backing and leave room in front for the specified
depth. The check can refuse a patch spanning two joined blocks if neither
covers it alone. A smaller patch on just one block can then work.

In each scaled glyph, `least` sets a minimum edge length and minimum distance from
a vertex to a side that does not end there, including sides of holes. Equality
is allowed. Leave off the repeated closing point to avoid a zero-length edge.
A short chord can fail even on a broad stroke. At both sides of each cell,
twice the margin plus `gap` must reach `least`.

Two theorems in `LeanKernel.Lettering` apply whenever `mark` succeeds.

* `mark_observation` in `Proofs.LetterObservation` reads the finished part
  halfway through the specified depth. Within the patch, gaps below the face
  for a cut or material above it for relief give exactly the filled glyphs
  laid out in string order. This uses the raw point set. Different characters
  may share an outline, so the shape alone need not identify the string.
* `physical_spacing` in `Proofs.LetterPhysical` gives the edge and vertex
  bounds in three dimensions at that same level. Points in different glyphs
  are separated by at least the requested minimum. The sides
  meeting at a corner may taper to a sharp tip. The bounds do not certify
  clearance for a cutter of any particular radius.

## A memo of curves

An editor builds the boundary of a recipe again after each change, and most pairs of surfaces in it are the same as
the last time. `Brep.makeWith m s` gives what `Brep.make s` gives, but finds the curves where two surfaces meet in the
memo `m` where it holds them, and returns the memo with the curves this boundary needed, to pass to the next call.

```lean
import LeanKernel
open LeanKernel Solid

def plate := block (vec 0 0 0) (vec 10 6 1)
def hole (x : Surd) := cylinder (vec x 3 (-1)) (vec x 3 2) 1

#eval do
  let (_, m) ← Brep.makeWith { limit := 4096 } ((plate \ hole 3) \ hole 7)
  -- 21 of its 45 pairs of surfaces, those of the plate and the first hole, are found in the memo.
  let (b, _) ← Brep.makeWith m ((plate \ hole 3) \ hole 8)
  return b.edges.length
```

* From a memo whose every answer is what the kernel finds for its key, `makeWith` gives the boundary, or the refusal,
  that `make` gives, and the memo it returns is such a memo again (`Brep.makeWith_fst`, `Brep.makeWith_sound`). It
  checks, scales and marks a recipe as `make` does.
* A key is the two surfaces with their regions, as the table of the recipe holds them at the size the boundary is
  built at, after `make` scales the recipe by a power of two. Keys are equal only where they are written alike, number
  for number: the curves are written from the surfaces as they are written, so two surfaces that are equal but written
  otherwise do not share an answer. The scale moves only where the size of the recipe crosses a power of two, and then
  nothing is found.
* A part that changes changes the regions of the surfaces around it, so its pairs are found afresh, and so are those
  of every surface whose region includes it: a change to an outer part, such as the plate above, finds nothing.
* The memo keeps at most `limit` answers, which the caller sets, and when it is full drops those read or written
  longest ago first.

## What is proved

The following are proved in `proofs/`, using only Lean's three standard axioms.

* `Surd.val_add`, `val_sub`, `val_mul`: exact numbers add and multiply as the real numbers they represent, nested roots
  included, provided no root is taken of a negative number.
* `Surd.sign_spec`, `lt_spec`, `le_spec`, `beq_spec`: the kernel's signs and comparisons are correct, both from the fast
  check at fixed precision and from the full recursion.
* `Surd.inv_spec`, `div_spec`, `sqrt_spec`, `root_spec`: division is correct, and a root that is found is a root. These
  and the results on signs assume the number is `Fit`; integers and rationals are, and every one of these operations
  preserves it.
* `Spec.rooted_holds`: where `rooted` gives a pair for an angle in degrees, the two exact numbers take no root of a
  negative number and denote the cosine and the sine of that angle. `degrees` turns them by whole quarter turns, which
  is not proved.
* `Iv.ofSurd_spec`, `piTo_spec`, `atan_spec`, `acos_spec`, `acosh_spec` and related lemmas: each enclosure contains its
  number, at any requested precision.
* `Val.add_spec`, `sub_spec`, `mul_spec`, `encloseTo_spec`: closed-form measures in $\pi$, arc cosines and logarithms
  add and multiply as the real numbers they represent, and lie in their enclosures, at any requested precision.
* `Swing.enclose_spec`: the same holds for the elliptic integrals $\int \sqrt{p \cos^2 θ + q \cos θ + r}\,dθ$ in them,
  and for their weighted forms. On each span the integral is that of its power series up to the next even term
  (`span_integral`, by **Taylor's theorem**), and the kernel's series are those of the function (`Series.mul_spec`,
  `div_spec`, `sqrt_spec`). It holds at any precision and however near 1 a weight's `k` is. Where the integrand's peak
  is too narrow for as many halvings as there are bits, or the two zeros of the quadratic nearly meet, which would take
  work without a practical end (`Swing.within`), the enclosure is wide. What it does not decide is refused.
* `Surd.fits_iff`, `Surf.fits_iff`, `Swing.fits_iff`, `Val.fits_iff`: the kernel's tests of whether a number, a surface,
  an integral or a measure is well formed, as a number with the root of a number below zero is not, are right. The
  theorems about them ask for this. `Solid.fit_of_report`: a recipe that the kernel reports on is well formed, and so
  are the volume and the area reported, as it tests all three.
* `Face.overWhole_spec`: where the kernel reduces an area by a multiple of a whole ball's or torus's area, the result is
  the area less that multiple, and lies from zero to below the whole. That the area it starts from is that of the face
  up to a multiple of the whole is argued, not proved.
* `rootSum_spec`: the closed form for the area of a spheroid, paraboloid or hyperboloid equals the integral
  $\int \sqrt{a h^2 + b h + c}\,dh$. `ringTo_spec` proves the same for the area of a torus and part of its volume.
  That these areas are given by those integrals is not proved.
* `hull_holds`, `slidHull_holds`: the solid that `hull` builds from points that span a solid (`solidly`) contains
  the convex hull of its points, and the solid that `slidHull` builds, where the points and the points moved span a
  solid, contains every position a vertex passes through as it slides. `hull` refuses points that span no solid, and a
  refused part has no points, so the condition is the one the kernel tests. `Spec.points_hull`: the solid of `hull` is
  the convex hull of its points and no more, and so is that of `slidHull`, which is `hull` of the points and the points
  moved. That the sliding solid reaches every point of that hull is not yet
  proved.
* `Spec.ballRepresents_holds` and the theorems beside it in `Proofs/RepresentsHolds.lean`: a closed ball, a box, a
  cylinder, a truncated cone, a cone, a torus and the convex hull of points that span a solid, as sets of Mathlib, are
  the regularized point sets of the kernel's recipes for them, and so are unions, and the closures of the interiors of
  intersections and differences, of sets that have a recipe (`Solid.Represents`). With `Proofs/Representable.lean`, Lean
  finds the recipe of `Metric.closedBall (0 : Space) √2` by instance search (`Representable`), or by the tactic
  `represent`.
* `Spec.sandwichVolume_holds`, `Spec.coverCount_holds`, `Spec.approximableIff_holds`: for a set that no recipe is, an
  inner and an outer recipe whose solids have the set between them (`Solid.Sandwiches`), so its volume lies between
  theirs. Balls, cylinders and truncated cones of any real radius, convex sets, and the points of a box where a function
  with an interval enclosure is not positive have such recipes, with a gap as small as asked for the last two. The sets
  that have them for every gap (`Approximable`) are the bounded sets whose boundary has volume zero. None of this says
  that the kernel reports a volume for the two recipes.
* `same_plane`, `same_sphere`, `same_cyl`, `same_cone`, `same_torus`: when `Surf.same` finds that two such surfaces
  coincide, every point lies on the same side of both, or, for two planes it reports as facing opposite ways, on
  opposite sides.
* `flatSides_spec`, `cornersOf_spec`, `span_spec`: every point of a solid lies in the half-spaces of the planar faces
  read from it; every vertex found lies in all of these half-spaces and on three of their planes that meet only there
  (Cramer's rule); and the heights found for part of a rotation satisfy each face's inequality.
* `relation_spec`, `circled_spec`: the relation that Gaussian elimination finds among the rows of a spline surface holds
  for every row and is not zero; and the circle found through three points has its centre equidistant from all three,
  in their plane.
* `surf_plane`: every point of a spline surface that `Spline.surf` finds planar, where its weight is not zero, lies on
  the plane it returns. De Boor's algorithm, applied to control points that all satisfy a linear condition, gives a
  point that satisfies it too (`flat0_mixed`).
* `touching_flat_spec`: between two planar faces, the circle that a fillet's cross-section follows is tangent to each
  face's line through the edge, and its centre lies at the radius from the point of tangency, along the face's normal.
* `ends_flat`, `on_line`: between two planar faces, a chamfer given by two lengths ends that far along each face, and
  one given by a length and an angle ends on the second face's line through the edge.
* `solidly_spec`: when `solidly` holds, four of the points are not coplanar.
* `quad_poly`, `cyl_poly`, `cone_poly`: the surfaces that bound a full rotation of a solid with planar faces are exactly
  $\rho^2 = p + q h + s h^2$ about the axis: a quadric of revolution in general, a cylinder where this is constant, and a
  cone where it is a perfect square.
* `quadricOf_spec`: the sphere, cylinder, cone or quadric of revolution that `quadricOf` builds from ten coefficients
  has their quadric as its polynomial, up to a nonzero factor.
* `way_line`, `way_parabola`, `way_hyperbola`, `way_cube`, `way_ellipse`: the tangent that `Curve.way` gives at a
  parameter is the derivative of the curve's point with respect to that parameter.
* `bend_parabola`, `bend_hyperbola`, `bend_cube`, `bend_ellipse`: the vector that `Curve.bend` gives is the derivative
  of the tangent divided by the tangent's squared length.
* `turnAt_spec`, `lineAt_spec`: the parameter that `at?` returns for a point on a circle, an ellipse or a line puts the
  curve at that point, and every point of the curve is found, whether or not the half axes are perpendicular.
* `squared_spec`: the semi-axes that `squared` gives for an ellipse belong to the same ellipse: the two given conjugate
  semi-axes rotated together, perpendicular to each other, the longer first.
* `turns_spec`: the points that `Curve.turns` gives on the unit circle where $a \cos θ + b \sin θ + c = 0$ lie on both,
  and every such point is among them unless `a` and `b` are both zero.
* `meet_spec`: where two conics intersect off the axis, `Conic.meet` gives the height and $\rho^2$, and it gives every
  such point unless, at that height, neither conic is a nonconstant polynomial in $\rho$.
* `swept_spec`: `swept` gives the integral of $w(\cos θ) \sqrt{p \cos^2 θ + q \cos θ + r}$, or of the same with the
  sine, over the angles counter-clockwise from one unit vector to another, a full revolution when they coincide.
* `heightAlong_arc`, `heightAlong_whole`: on an edge on an elliptic cylinder, `Face.heightAlong` is the integral of the
  height of the edge's plane above the cylinder's cross-section with respect to the cross-section's arc length, between
  the edge's ends or around the full loop. Moved up the axis by that height, the cross-section lies on the plane
  (`lift_on`).
* `heightOver_bow`, `heightCubed_cube`: on an edge on a parabolic or a cubic cylinder, `Face.heightOver` and
  `Face.heightCubed` give the integral of the height of the edge's plane, or of the height along the axis, with respect
  to the cross-section's arc length and to $t^2\,dt$, or to $t$ and to the area the cross-section sweeps; and, where the
  kernel finds the squared speed of the cubic to be a perfect square, the integral with respect to its arc length,
  exactly.
* `footFrame_spec`, `sliceFrom_ellipse`: on an oblique cone with a circular base, the base's semi-axes are rotated
  together so that the second is perpendicular to the offset of the apex, and `Face.sliceFrom` along an elliptical edge
  is $t^2 / 2$ times $\int |g \times g'|\,dθ$ along the base `g`, over a full revolution or between the edge's ends.
* `ellipsoid_spec`: `Val.ellipsoid` is exactly Legendre's area of the ellipsoid with the given semi-axes, its elliptic
  integrals of both kinds being covered by `firstKind_spec` and `secondKind_spec`.
* `sideArea_spec`, `edgeArea_deriv`: the value the kernel gives for each side of a saddle face (`sideArea`, which
  `ruled` adds up) is a closed form whose derivative along the side is the integrand there,
  $\mathit{off}\,(\mathit{far}^3 - \mathit{high}^3) / (\mathit{off}^2 + t^2)$: the rate at which the angle about the
  centre changes along the side, times the area of the saddle within the corresponding distance of the centre. So the
  difference of its values at the two ends is the integral along the side.
* `crossed_cyl`: the intersection curve that `Surf.crossed` gives for a circular cylinder and another surface lies on
  both: at every angle, on either branch, its point is on the cylinder and on the other surface. Along the way:
  `second_quad` (each surface that `Surf.second` accepts is of degree at most two in any frame), `ten_places` and
  `tenAt_spec` (ten values determine such a polynomial), `cylFrame_spec` (the frame about the axis), and
  `alikeWay_spec` and `crossedIn_spec` (the height solved for). Writing this proof revealed that a cubic surface
  (`wall`) was read as a quadric from its ten values, giving a curve that is not on it; such surfaces now go to the
  tracer.
* `crossed_cone`: the same for a cone and a sphere (`crossedCone`): at every angle and on either branch, its point is on
  the cone and on the sphere, provided the cone's axis and slope are not zero.
* `tubed_on`: the intersection curve that `Surf.tubed` gives for a ring torus and a plane, or a cylinder, a cone or a
  sphere about an axis parallel to the torus's, lies on both: at every angle round the tube, at either square root $w$
  of the radicand there, its point is on the torus (`torus_on`) and on the other surface (`tubeOf_spec`, with
  `towardAxis_spec` for the frame toward the other axis).
* `tubed_at_on`: each point that `Tubed.at` computes of such a curve lies on both surfaces. `Tubed.at_spec` says that
  the point it computes on the higher or the lower root is the point of `tubed_on` at the nonnegative or the
  nonpositive square root of the radicand, and `tubed_fit` that the curve's coefficients are fit.
* `mirrored_on`: where `Surf.mirrored` finds two tori of the same size to be mirror images that share a circle round their
  tubes, a point of one is on the other if and only if it is on the plane that mirrors them or on that circle.
* `mayBeSquare_of_sq`, `ratio_complete`: the residue test `mayBeSquare` never rejects a perfect square, so above `told`
  `ratio?` finds the ratio of two square roots whenever there is one; the test only saves time.
* `turnOf_spec`: the rational angle that `turnOf` picks between vertices lies on the unit circle, at the point given by
  its half-angle tangent.
* `wayOn_spec`: where the two branches of an intersection curve meet, `Along.wayOn` is $\sigma$ times each coordinate's
  one-sided derivative on the side the curve leaves on (`sqrt_under_sides`: at a double root, $\sqrt{D}$ has derivative
  $g$ to one side and $-g$ to the other, with $g^2 = D''/2$).
* `planeSaddle_spec`: every point of the lines, hyperbola branches and parabola that `planeSaddle` gives for a plane and
  a saddle lies on both (`saddle_both`: a point $c + X u + Y v + X Y w$ of the saddle that is on the plane lies on both).
* `way_coord`, `way_spec`: on a cylinder, the tangent that `Along.way` gives at an angle is the derivative of the
  intersection curve's point there: each coordinate of the point on the branch $m + \sigma \sqrt{D}$ has derivative
  $\sigma$ times the tangent over $2 \sqrt{D}$, so the tangent points counter-clockwise along the upper branch and back
  along the lower one.
* `way_cone`, `way_spec_cone`: the same on a cone, whose points are $c + z\,(e \cos θ + f \sin θ + h k)$: the derivative
  is $(L\,(2 \sqrt{D}\,m' + \sigma D') + L'\,2 \sqrt{D}\,z) / (2 \sqrt{D})$, where $L$ is the ruling and $L'$ its
  derivative, and `Along.way` gives $\sigma$ times its numerator.
* `backs_sound`, `backs_complete`: each angle that `Along.backs` gives, where an intersection curve turns back from one
  branch to the other or the two branches cross, lies on the unit circle at a cosine where the radicand is zero. Within
  a half revolution none where the curve continues is left out: at a simple root of the radicand, or at a double root
  around which it increases on both sides, both angles with that cosine are given.
* `firstBy_spec`, `next_spec`: of the vertices on an intersection curve, `Along.next` gives one on the branch being
  followed with no other on it before it in `Turn.ahead`'s order, a vertex at the starting angle coming last of all.
  `Turn.first` is the same fold (`firstBy`).
* `walk_chain`, `walk_next`, `first_spec`, `ahead_before`: the legs by which `Along.walk` measures a run of an
  intersection curve form one chain from its start to its end, with the branch and the direction of travel at each.
  Each leg goes to whatever comes first after its start, so no angle where the branches meet is skipped, and none where
  they cross comes before it. What comes first is decided by the angle to it in the direction of travel: `Turn.ahead`'s
  order, computed from cosines alone, is the order of the angles.
* `onTurn_spec`, `meets_spec`, `at_spec`: along an intersection curve (`Curve.crossed`), a surface evaluated at the
  half-angle tangent `t` is $A + B w$, with `w` the height above the curve's mean, $w^2 = D$, and `A` and `B` the
  polynomials that `Along.onTurn` and `Wed.split` return. So the curve has a point on the surface exactly where
  $A^2 - B^2 D$, whose roots `Along.meets` isolates, is zero and `D` is nonnegative; and the point that `Along.at` gives
  is the one at $w = \pm\sqrt{D}$ from the mean, on the upper or the lower branch.
* `moment_round`, `moment_whole`, `moment_line`, `moment_bow`, `moment_cube`: `Coedge.moment` on an arc or the whole of
  a circle or an ellipse, and on a piece of a line, a parabola, a hyperbola or a cubic, is half the integral of
  $x \times dx$ along it, forwards or backwards. `heightTurn_round`, `heightTurn_whole`, `turnAbout_round`,
  `turnAbout_whole`: `Face.heightTurn` is the integral of the height along an axis with respect to the angle about it,
  and `Face.turnAbout` is that angle. `log_eq`: `Val.log` is the natural logarithm. `over_spec`: `Poly.over` is the
  integral of the polynomial. `angle_spec`: `Coedge.angle` from one unit vector to another is positive and at most a
  full revolution, with the cosine and sine of the rotation between them.
* `swing_spec`: `Val.swing` computes $\int w(\cos θ) \sqrt{p \cos^2 θ + q \cos θ + r}\,dθ$ between the angles of two
  cosines, for each weight, wherever the radicand is nonnegative between them: as an elliptic integral with the scale
  factored out, taken from either side (`swingAtom_eq`), or in closed form where the radicand is zero at a cosine of ±1
  (`swingHalf_eq`, by the cosine of the half angle) or is constant.
* `firstKind_spec`, `secondKind_spec`: `Val.firstKind` and `Val.secondKind` are Legendre's $F(φ, m)$ and $E(φ, m)$,
  $\int_0^φ dt / \sqrt{1 - m \sin^2 t}$ and $\int_0^φ \sqrt{1 - m \sin^2 t}\,dt$, for $0 \le m \le 1$.
* `rootFirst_spec`: what `Face.rootFirst` adds up between two heights is $\int h \sqrt{a h^2 + b h + c}\,dh$.
  `rootSum_ends`: `Face.rootSum` gives $\int \sqrt{a h^2 + b h + c}\,dh$ also up to a height where the radicand is zero,
  `slant` having no discontinuity there.
* `section_meet_sound`: each point that `Section.meet` gives, as a height and $\rho^2$, lies on both profiles of a
  revolved face, whichever two they are of a horizontal line, a profile $\rho^2 = p + q h + s h^2$, a circle, a conic or
  a cubic. `height_spec`, `slant_spec`, `rounds_spec` and `across_spec`: for a circle with a horizontal line, a line or
  a different circle, and for a line with a conic (unless the conic's polynomial is constant along the line), every
  such point off the axis is found.
* `solved_spec`: the roots that `solved` gives for a nonzero polynomial, with fuel at least its degree, are roots of it,
  and every real root is among them.
* `curve_roots_spec`: the roots that `Curve.roots` gives for $a x^2 + b x + c$ are roots, and every real root is among
  them unless `a` and `b` are both zero.
* `balls_sound`, `balls_complete`: each ball that `Solid.balls` finds for a round between faces satisfies the three conditions it is
  found from, and each ball that satisfies them is found, where no small move of it keeps to all three to first order.
  `tangent_line` and `tangent_circle` say that such a condition is that of touching a side, and from which side of it.
* `roundedRuns_points`, `region_ball`: a round between faces agrees with the old solid at every point outside the regions between a
  ball and the outline that it goes over, and, where it goes over a face, these have nothing of the ball in them. That the outline is
  read rightly from the boundary, that the balls of a round touch the two faces picked, where a region lies and that it has all that
  it should, and for which solids a round is given and not refused, is
  not proved. The kernel looks at each result again, and tests compare it with a ball rolled in the plane by another program.
* `Val.isZero_spec`: a measure that the kernel reports as zero is zero, so a test that checks a volume or an area against
  its formula checks it exactly. `noTurn_spec`: a sum of integer multiples of arc cosines and inverse hyperbolic cosines
  is zero where the rotations they describe compose to the identity and the sum lies within less than one revolution of
  zero.
  `related_spec`, `inSpan_spec`: so is a sum of rational multiples, where it is made of such integer relations, which
  lattice reduction finds and `noTurn` proves (how they are found is not part of the proof).
* `Val.sign?_spec`: the sign of a measure that the kernel goes by, such as which way a loop runs or which of two loops
  is the larger, is its sign, whatever the measure: one that is not well formed gets none. It is decided by an enclosure
  that excludes zero, exactly by `Surd.sign` for a number times a power of π, or as zero by `Val.isZero`. Where none of
  these decides it, as for a sum with arc cosines too near zero for the precision of the enclosure, the kernel refuses.
  Whether a loop winds about an axis is also decided where its turn, a whole number of revolutions, lies within one
  revolution of zero (`windsOf`); that the turn is whole is argued, not proved.
* `side_spec`, `sideIv_spec`: the side of a surface on which the kernel places a point is correct, for every kind of
  surface, and a result for a whole box holds at every point of it.
* `placed_spec`: after a surface is translated, rotated or scaled, each transformed point lies on the same side as
  before.
* `Brep.tell_spec`, `settle_spec`, `idle_spec`, `faceAt_none`, `faceAt_some`: what the kernel decides about a recipe
  from the known sides holds whatever the unknown sides are, and agrees with the boundary of the solid's point set. The
  last two assume that the given sides hold in a neighbourhood of the point; that the kernel's own steps off an edge
  (`sideJet`) provide this is not proved.
* `Poly.roots_spec`: the roots returned for a polynomial of any degree are exactly its real roots, each once and in
  increasing order. `Alg.sign_spec`, `cmpAt_spec`, `cmp_spec`: the sign of another polynomial at such a root, and
  comparisons with a number or between two roots, are correct. This uses Tarski's generalization of
  **Sturm's theorem**, proved in `Proofs/Sturm.lean`. `lostIn_spec`, `signs_spec`: signs read from rational enclosures
  where they are decided, and exactly only where they are not, are the same signs.
* `Alg.add_spec`, `mul_spec`, `neg_spec`, `inv_spec`, `addSurd_spec`, `mulSurd_spec`: the sum, product, negative and
  reciprocal of such roots, and their sum and product with an exact number, are those of the real numbers; a
  reciprocal is given only for a root that is not zero. The polynomial of a sum or product vanishes there because the
  kernel checks it in the ring of polynomials modulo the two polynomials (`annihilator_spec`); how it is found is not
  part of the proof, nor that it is always found. `sqrtOf_two_three`: for √2 and √3 the kernel gives a sum, a product
  and a reciprocal.
* `meetsLine_spec`, `meetsRound_spec`, `meetsBow_spec`: every intersection point of a line, circle, ellipse, parabola or
  branch of a hyperbola with a surface of any kind is found exactly once, and no other point is returned.
* `wall_spec`, `onCube_spec`: a point lies on a wall along a cubic exactly where the cubic passes, and not wherever the
  cubic's polynomial vanishes. The polynomial whose roots give the intersections of a cubic with a surface is the
  surface's polynomial restricted to the cubic.
* `planeTrough_spec`, `planeTube_spec`: a plane meets a parabolic or elliptic cylinder in exactly the parabola or ellipse
  that the kernel returns. `planePlane_spec`, `planeSphere_spec`: likewise for two planes and their line, and for a plane
  and a sphere and their circle. For other pairs of surfaces it is not yet proved that the curve returned is exactly
  the intersection; `planeSaddle_spec`, `crossed_cyl` and `crossed_cone` above prove only that it lies on both.
* `conic_spec`: a piece of a rational spline that the kernel reads as a circular arc lies on that circle, on the side it
  states, and a piece read as a line segment is straight. Any other piece lies on the conic defined by its control
  points (`blend_spec`).
* `spun_spec`: a point is inside a conic revolved about an axis, according to the kernel, exactly when its distance
  from the axis lies inside the conic.
* `lathe_spec`: likewise, a point is inside a plane cubic revolved about an axis exactly when its distance from the axis
  lies inside the cubic, and points behind the point where the cubic crosses itself are not inside.
* `Num.cmp_spec`: for two points on a line, circle or ellipse, however each was computed, their order is correct, and
  they are identified as one vertex exactly when they are equal. No distance threshold is involved.
* `bounds_spec`: for every recipe whose numbers are well formed, the volume of its part inside a box lies between the
  two numbers returned by `Solid.bounds`. These are computed from the recipe alone, without the boundary. A box that
  surfaces pass through is cut by half-spaces, whose shares of it are exact (`volume_half`) and are combined as the
  recipe combines them (`shares_spec`); boxes that leave too much undecided are halved.
* `alone_spec`: if two vertices come from different roots, and the kernel finds that the surfaces meeting at both have
  only one common point near them, the two vertices are equal. When surfaces are tangent at a vertex this is never
  established, and the two vertices are still identified by proximity, which is not proved.
* `volumeBetween_spec`: the same bounds hold for the whole solid when its recipe provides a bounding box. That box
  contains the solid if the boxes of its parts contain them (`extent_spec`), which is proved for blocks, balls,
  cylinders and tori. The kernel does not test whether a recipe's boxes contain its parts, so for one whose boxes were
  given by hand the bounds are only as good as the boxes. When `kernel` has no volume of a solid, it prints these
  bounds as `volume_between` along with the reason. `kernel bounds` prints those of `volumeWithin` as `volume_within` where
  the volume is approximate or missing. `volumeBetween` gives no bounds for a recipe with a part that is
  refused, or whose surface is not proper or has a number that is not well formed (`Solid.no`), as its report is refused
  for that reason.
* `heldBy_spec`: a solid that `Solid.heldBy` shows to lie in a box has no point outside that box made a sixteenth larger on each
  side. Nothing is asked of the recipe, of the boxes in it or of the box.
* `volumeWithin_spec`: where `volumeWithin` gives two numbers, the volume of the solid is finite and lies between them. Nothing
  else is asked. `volumeWithinUntil_spec` says the same of each result of a search that an action stops, and
  `volumeWithin_shown` that the volume is no further from the number that `told` writes than it says after the ±.
* `Solid.checkedReport_between`, `Solid.checkedReport_error`: where `checkedReport` finds the reported volume between
  the bounds, both that volume and, where the boxes of the recipe contain its parts, the volume of the solid lie between
  them, so the two differ by no more than the gap. Where it refuses a report and the boxes contain the parts, the report
  is wrong: its volume is not that of the solid, or its area is below zero (section "Reports checked against bounds").
* `Brep.makeWith_fst`, `Brep.makeWith_sound`: from a memo whose every answer is what `curvesOf` gives for its key,
  `makeWith` gives the boundary, or the refusal, that `make` gives, and the memo it returns is such a memo again.
* `Solid.bounded_of_report`, `Spec.boundedPoints_holds`: every recipe the kernel reports on passes its test of an end
  (`Solid.bounded`), and the test is right: a recipe of proper surfaces that passes it, with its parts inside their
  boxes, is bounded. A set that is not bounded has points whose directions have a limit, and the test shows that the
  sides of a part leave none.
* `Solid.cut_owned`, `Brep.makeScaled_cut`: a boundary that the kernel marks better than `approximate` is built from a
  recipe whose parts have boxes that change nothing: cutting each part to its box changes no point of the solid.
* `box_right`, `boxesCommon_right`, `sphere_right`, `cylinder_right`: for these four cases, the volume computed by the
  kernel, evaluated inside the proof checker, equals the Lebesgue measure of the recipe's point set.
* `points_note`, `holds_note`, `picture_note`, `volumeBetween_note`, `Brep.make_note`, `report_note`: a note changes no
  point of a recipe, nothing the kernel reads from its points, and neither its picture nor the bounds on its volume; it
  changes the boundary and the report only in their mark, which becomes the lesser of theirs and the note's.
  `exactness_le_of_report`, `report_le_of_mem`: a report is no more exact than the least mark of its recipe, and so than
  any note on any part of it (`Solid.notes`).
* `Brep.faceTags_faces`: the names of the faces that `Brep.faceTags` gives line up with the faces of `Brep.faces`:
  there are as many, and each gives the surface and the side of the face in its place.
* `Spec.regularPointTest_holds`: off a recipe's surfaces, the kernel's test of a point is a test of the regularized point
  set, the closure of the interior of the recipe's points.
* `Spec.regularBlock_holds`, `regularBall_holds`, `regularCylinder_holds`, `regularFrustum_holds`, `regularRing_holds`,
  `regularLemon_holds`: where the kernel does not refuse one of these primitives, its regularized point set is the box, the
  closed ball, the cylinder, the truncated cone, the ring or the lemon of Euclidean space.
* `Spec.placedSimilar_holds`, `placedRegular_holds`: a placement is a similarity. It carries the regularized point set
  along, and multiplies its volume by the cube of the frame's length and the area of its boundary by the square.
* `Spec.blockArea_holds`: the boundary of a block has the area of its six sides, in Mathlib's two-dimensional Hausdorff
  measure. For the unit block this is the area that the kernel reports.
* `Spec.extrude_holds`, `Spec.revolve_holds`: for every closed outline of points that `extrude` or `revolve` accepts, the
  regularized point set is the points over the region that the outline encloses, between the two heights, or the points
  whose distance from the axis, with their height, is in that region. This uses the **Jordan curve theorem**, proved in
  `Proofs/Jordan/`. `Spec.extrudeSimple_holds`, `Spec.revolveSimple_holds`: each such outline is a simple closed curve.
  `Spec.extrudeArcs_holds`, `Spec.revolveArcs_holds`, `Spec.extrudeArcsSimple_holds`, `Spec.revolveArcsSimple_holds`: the same for every outline of
  segments and circular arcs that `extrudePath` or `revolvePath` accepts. For outlines with conic arcs neither is proved.
  They say nothing of the volume or the boundary that the kernel reports.
* `Spec.chamfer_of_readsRight`, `Spec.round_of_readsRight`: on a solid of flat faces, the chamfer or the round of one straight
  convex edge takes away what it should and nothing else, which for a round is what no ball of its radius in the corner reaches.
  Past the edge's ends the solid must have nothing in the part that is changed, a round must not roll on over another edge, and the
  kernel must have read the edge right from its boundary. `Corner.readsRight` and, for a round, `Corner.outsRight` test the last
  exactly, but the kernel does not run them when it makes a chamfer or a round. Concave edges, curved faces and rounds of several
  edges are not covered. `Spec.chamfer_plainBlock` is every chamfer of one edge of one block, with no such condition.
* `Solid.edited_unchanged`, `Solid.edited_moved`: an edit of faces that changes none gives a solid with the same points,
  whatever its surfaces. One that moves faces of a flat solid and deletes none keeps every face, edge and corner, on the surfaces
  that they move to, in each shell of the boundary. Or else faces pass others, and the result is the solid less all that its faces
  pass over going in, and with all that they pass over going out, each part confined by the surfaces next to the face (`Solid.swept`). Anything else is
  refused. So it does not matter how the recipe is written. `Solid.fromFaces_spec`: where faces of a flat solid are deleted, the solid
  described by the faces left has the points of the solid outside the regions that `fromFaces` names, and `Solid.fromFaces_walls`: it
  bares no face that was covered. `Solid.edited_moved_straight`: the same holds of planes and circular cylinders where the faces next to a
  moved one cross it, as at a plate with holes and bosses, unless the result was compared by boundaries alone. That a deleted face passes through each of these regions (`Spec.fromFacesOpen`), the same for curved
  faces (`Spec.fromFacesCurved`, `Spec.editedCurved`), and that a boundary moved so bounds one solid (`Spec.movesAlone`), are
  stated and not proved. Faces are told by their surfaces: that a hole stays in its place on one shell, where its
  walls lie on the same surfaces at several places, is not said.
* `Spec.blocksDecided_holds`: for a Boolean combination of blocks with rational corners, the tactic `block_volume` proves that
  the kernel reports the volume of the regularized solid. It runs the kernel on that one recipe in Lean's proof checker,
  so it says nothing of other recipes.

It is stated, but proved for the unit block only, that the faces of a boundary not marked approximate are the boundary of
the regularized point set (`Spec.boundaryFaces`, and `Spec.flatFaces` for the edges of flat faces).

The following are not proved: that the kernel never uses a rounded root (some roots are stored as nearby rationals);
where surfaces intersect and what meets them, in general; trimming and measurement in general, so that the closed form of a
volume is proved for single solids only; any area but that of the unit block; and the STEP writer, which
writes non-conic intersection curves and offsets of ellipses as splines within about 10⁻¹¹ of the model size. Its files are
read back and compared with the solid (section "What it refuses"), and some steps of that are proved. All of
this is tested instead, by brep-bench and by `Tests.lean`. The latter checks touching parts against their exact volumes and
random pairs of solids against the laws of volume, and writes STEP files that Open CASCADE reads. These include a solid
for every kind of surface, whole and cut in twelve ways, and one for every kind of curve. Each must be valid, and have
the volume, the area and the number of faces that the kernel reports; and each spline must keep within 10⁻⁹ of the
surfaces that it lies on. CI runs `Tests.lean` on every pull request and brep-bench on every merge to main. The current results for main are on the
[results page](https://netrondev.github.io/leancad/kernel.html?k=leancad), alongside
[those of other kernels](https://netrondev.github.io/leancad/).

### brep-bench cases

`BrepBench/boolean/boxes_cut.lean` is the brep-bench case `boolean/boxes-cut`. It gives the solid, and the volume and
area it must have according to the formulas in the bench. `lake exe tests` checks the kernel against them exactly,
without tolerance: the difference between the kernel's result and the formula must be zero (`Val.isZero`).

```lean
namespace BrepBench.boolean.boxes_cut

/-- One block cut by another. -/
def solid (_ : Unit) : Res Solid := .ok (blockA \ blockB)

def volume (_ : Unit) : Val := 1000 - 250

def area (_ : Unit) : Val := 2 * 75 + 40 * 10
```

To add a case, add a file, then import it and list it in `BrepBench.lean`. Only cases whose measures the bench gives
as formulas, and which the kernel computes exactly, belong here; the full bench covers the rest.

## Where it is not exact

* Two quadrics that intersect in plane curves are handled exactly, using the two planes found in the pencil $s - λ t$.
* The intersection curve of a circular cylinder with a quadric, where the radicand is symmetric about a plane through
  the axis, or of a cone with a sphere, is a curve type of its own (`Along.lean`), with no floating point. A point on it
  is given by an angle about the axis and a branch, and its coordinates are exact. The points where a further surface
  meets it are the roots of one polynomial in the tangent of the half angle, found by `Alg`, each exactly once and in
  order. The vertices where its two branches meet are found from a quadratic in the cosine. Its pieces run from vertex
  to vertex along one branch, in the order of the angles (`ahead_before`), and which pieces become edges is decided
  exactly, by the sides of the surfaces at a point inside each. When a further surface meets it at a point that cannot
  be expressed with square roots, the number of vertices is still exact, and each is at a nearby rational angle, on the
  curve itself.
* The intersection curve of a ring torus with a plane not perpendicular to its axis, or with a circular cylinder, a cone
  or a sphere whose axis is parallel to the torus's and not on it, is a curve type of its own too (`Tubed.lean`), with
  no floating point. A point on it is given by the angle round the tube and a root: across the axis it is at a
  quadratic `A` in the angle's cosine and sine, and along the third direction at `±√(ρ² - A²)`, where `ρ` is its
  distance from the axis. That radicand is a product of factors linear in the cosine and the sine, so the angles where
  the two roots meet are given by square roots, and the curve is cut into edges as the curves of `Along.lean` are. The
  points where a further surface meets it are found by `Alg` in the same way, after the common powers of `1 + t²` are
  divided out of the polynomial, which keeps its degree to that of the curve. Such a vertex is placed at a rational
  angle near its root, on the curve, so that a solid with one is approximate. To draw a piece of it and to write it to
  STEP, the angle runs smoothly from one end to the other, as the square of the parameter where the two roots meet, and
  each point is the middle of an enclosure to 100 bits; the spline written follows those points.
* Two ring tori of the same size whose axes lie in one plane, and that share a circle round their tubes there, touch along that
  circle. All else that they share lies in the plane that mirrors them (`Surf.mirrored`), so it is one such curve. A groove
  turned about two axes leaves such tori where its section is its own mirror image.
* The curves of two surfaces are looked for only where both may bound the solid: the box of the solid is halved again and again,
  and the recipe is evaluated over each part in intervals (`Brep.bearing`). A pair of surfaces that is shown never to bound it
  together is left out. The halving ends at a limit that grows with the number of pairs, and then no more pairs are left out.
* Any other intersection curve that is not a line, circle, ellipse, parabola or hyperbola, or a hyperbola whose
  asymptotes require a nested root, is traced in floating point to about 10⁻⁹, as are the vertices where something
  crosses such a curve. These are a torus's intersections with a cylinder or a cone aslant its axis, with another torus
  but for a mirror image as above, and with any surface other than a plane, a cylinder, a cone or a sphere, and those of a torus that is
  no ring. When a line, circle or ellipse is crossed at a point that cannot be expressed with square roots, the number of vertices is
  still exact, and each is represented by a nearby rational. Vertices on the same curve of this kind are distinguished
  exactly. Vertices on two different curves, or on a traced curve, are identified within `Tol.corner` of the model size
  if either is approximate. Which pieces become edges is still decided by the sides of the surfaces, but with a
  tolerance. No brep-bench case keeps such an edge: the cases that trace one (intersections with a torus) find no part
  of it within their faces.
* A traced curve, or a vertex placed at a nearby rational, makes the report approximate only where it can bear on the
  solid. It does not where the two surfaces are shown, by enclosures, never to bound the solid at one place, nor where no
  edge ends at the vertex and no other lies within 2⁻⁴⁸ of it.
* The points where a surface meets a curve of `Along.lean` or `Tubed.lean` are not looked for where the numbers hold so many
  nested square roots that the search would take more than a fixed amount of work (`Poly.enough`). The boundary is then
  refused with that reason.
* A solid with an intersection curve as an edge is measured exactly, whether the edge is a full loop or runs between two
  vertices expressible with square roots. If a vertex is only approximate, if the two surfaces are neither a circular
  cylinder with another surface nor a cone with a sphere, or on a torus face, there is no exact volume. A face with an
  edge round a torus's tube is not measured at all. Such a solid has no report, but an account with bounds on its volume
  (section "Solids without an exact measure").
* Where two edges of one face touch, the face is pinched to a point there and may be two. Which it is follows from how
  the two edges bend. If they bend alike, the number of faces is not told, and the report is approximate.
* A STEP file has the flat sides of the parallel of an elliptic plate as faces of their own, two more than the report.
  Where two rims of one face touch at a point, the file has vertices on them that the report does not count.
  On an ellipsoid such a file is refused.
* Everything bounded by freeform surfaces: sweeps, helical sweeps, lofts, splines, threads and fillets along chains of
  edges. A smooth loft has no closed form either, but its volume has bounds (section "Smooth lofts").
* The numbers of edges and vertices are those of the kernel's own boundary. A whole circle counts as one edge without a
  vertex, as each rim of a cylinder does. The curves of `Along.lean` and `Tubed.lean` have vertices also where nothing else
  meets them: the oval in which a plane cuts a ring's tube counts as two edges and two vertices, and each of the two rims of
  a ball cut by a thin cylinder beside its centre as one edge and one vertex.
* **A wrong solid that can be marked `exact`: `Solid.edited` with a hole moved from one part of a solid to another.** It can happen where
  the two parts hang together and have walls on the same surfaces. An example is a pipe cut to one half below and to the opposite half
  above, with a whole ring between them, and a bore through the wall of the lower half. When the surface of the bore is moved up to the
  height of the upper half, the edit should be refused, or cut nothing there, since on its side of the axis the bore has no wall to go
  through. Instead the bore is closed below and appears in the wall of the upper half, on the other side of the axis, and the report
  still says `exact`. The check compares faces by the surfaces that they lie on, and not by their places. In the tests a bore moved within
  its own half comes out right, and with nothing between the halves the move to the other one is refused. `Tests/Edited.lean` lists the
  wrong case as "known to be wrong". After such a move, ask `Solid.holds` about the places where the hole was, where it should be, and in the
  walls on the same surfaces.
* **A wrong solid that can be marked `exact`: a chamfer or round that takes from another part.** It can happen at a round rim with two
  ends, as of a shaft with a flat; at the ball at a vertex, where three rounded edges meet, where two rounds meet, or where the ball
  swings round an inner corner; and where a part that is joined to the solid stands close in front of one of the edge's two faces. Make
  the change before that part is joined, and compare the volumes.
* What is proved of all this is said under "What is proved": that the curves of `Along.lean` and `Tubed.lean` lie on both surfaces,
  that the integrals for those of `Along.lean` lie in their enclosures, and the bounds on volumes.

Whether an outline is simple is decided exactly. Two sides meet where rationals and square roots say; a side, an arc or a
conic arc against an arc or a conic arc meet at the real roots of one polynomial of degree at most four, found by `Alg`.
The point where two sides meet is given exactly; where an arc or a conic arc meets something, the point is given where it
lies at a rational place along the curve it is found on, and otherwise the refusal is about the ends of both instead.

One input is rounded: an angle in degrees whose cosine and sine `degrees` does not write with square roots. Whole
multiples of 3°, and such angles halved any number of times, are exact (`rooted`). Some other angles, such as 360°/17,
have a cosine and sine written with square roots too, but `degrees` does not find them. Any other angle, such as 20° or
50°, is replaced by the simplest rotation within 10⁻¹⁶ whose cosine and sine are both rational (`degrees`). Everything
after that is exact for the rounded angle, and the formulas in `BrepBench/` use the same rounding.

Each report says how its measures were obtained from the recipe (`Report.exactness`, which is `Brep.exactness`). The
mark is about the closed forms of the volume and the area, and the counts of faces, edges and vertices; decimals
written from the closed forms are rounded. It is `exact` where exact arithmetic alone decided the boundary and no note
in the recipe has a lower mark (see Notes above). It is
`approximate` where floating point decided any of it: where the tracer was called for a pair of surfaces, whether or not
anything it traced became an edge; where a vertex that no root gives was placed at a nearby rational that lies off one
of its surfaces; or where vertices were moved to others by their distance (`Edge.tips`). It is also `approximate` where the kernel does not show
that the boxes in the recipe hold its parts, and finds no boundary with boxes that do (`Solid.owned`). A vertex placed at a rational
that lies exactly on all its surfaces is the root itself, since that rational lies in the interval that isolates the
root. STEP files and pictures give coordinates as decimals, and are approximate however their boundary was found.

Parts of a surface that have only points in common, or a line along which two bodies touch, count as faces of their
own. A hole in a face does not count.

Where a chamfer or a round along an edge ends at several faces aslant to the edge, the edges at its end tell what those
faces keep of it (`keptBy`). They divide the angle between the edge's own two faces into sectors, and in each the face
there stops the change. To first order, how far a face reaches along the edge is linear across the angle, so what the
faces keep is a union of parts, one for each sector, each the intersection of the faces that reach at least as far as the
sector's own. Two faces that meet in a ridge both limit the change, and of two that meet in a valley either lets it
pass. Where two faces run on smoothly into each other, the plane along the edge through their seam parts them. A round
that rolls on past the edge's own faces leaves that angle, and then one further face at the end is taken with the first.
With more than one, or a valley there, it is refused, as is any end where the edges do not tell which face stops the change.

The faces that go through the edge's end are not all that can bound the solid beside it, and the surface of one of them,
such as a ball's, can come round to the edge again. So what they keep limits a change only where that is shown to be
right (`Corner.between`):

- **A convex edge whose end is where the solid ends.** Between the planes square to the edge at its ends, the whole
  cross-section is taken. Past an end, exact arithmetic first looks for a place where these faces keep nothing more,
  and tests that up to there the recipe is what they keep, on whichever side of the other surfaces one is
  (`Solid.agrees`). Where that is not shown, all that the solid has in the region taken has to hang together with the edge
  there (`Corner.ownOnly`): a piece of another body, as across a thin slot or loose in a hollow, is not cut, and the
  change is refused with the place, but for the cases that the known limits name. A hollow that lies all within the region is no such piece: its faces enclose less than
  nothing. Where that is not told, the change is refused. And the kernel builds the boundary of what the solid has in the cross-section
  past the end (`standsPast`). If all of that joins on at the end, it is taken; if none does, nothing is; and if only
  a part does, or it does not end within a few widths of the cross-section, the chamfer or round is refused. An end
  square to the edge is treated alike, so a boss that stands on the face there goes with the corner under it, unless
  it reaches beyond the change's surface; then it stays, by the rest of its foot. A V-shaped notch or a slanting slot
  across the edge is refused where the solid begins again before the first part of the edge has ended.
- **A concave edge, or one whose end stands on a slope.** The change ends at the faces that go through the edge's end. A
  curved one limits it only up to a place where it is shown to keep all of the cross-section. The change is refused
  where the faces it lies on end sooner than it does (`Corner.beds`). A further face that begins within the change's width
  but does not go through the edge's end does not limit it, so a fill can stop short of the walls beside it there and leave
  a ledge.

The place past an end is found in floating point and checked exactly (`Stop.reach`). Where each face there keeps a
half-space or the inside of a sphere, a cylinder or a cone, what each part keeps is convex, and the check is that in each
part one face has the whole cross-section beyond it: by the corners of a polygon that holds the cross-section for a plane
and for the plane tangent to a curved face at the edge's end, and over a box about that polygon (`Surf.sideIv`)
otherwise. A face can also keep the outside of one of these, as a hollow like a ball does that an edge runs into. Then the
polygon has to lie inside it there, and what is carried along the edge has entered it before that place for good. Where a side of the cross-section is an arc, the point where the tangents at its ends meet is a corner of that
polygon, so that the polygon holds the arc's bulge. Along an arc the places are angles beside the end, found by trying
nearer and nearer ones. A round whose radius varies along its edge is made only where the edge ends square.

Between two round cones with one tip, or such a cone and a plane through its tip, a straight edge runs out from the tip. No ball
of one size rolls along it, but one that grows evenly from the tip does, and all its sizes lie in one cone with the same tip. So
`eased` makes that round exactly, where the radius it is given is 0 at the tip and grows evenly from there (`Spur`), and `easedOn`
for edges picked by name and the radius at their farthest end. A set-back takes the tips apart, so it comes after. The boundary of the
result has to have the new face with a line along each of the two cones and one edge at each end, and the edges that the round does not
reach have to be there as they were. Otherwise the round is refused.

A round between two faces that do not meet is found in the cross-section that they share with all faces between them (`Run`). There
each face is a line or a circle, so that a disc with the centre $(x, y)$ and the radius $r$ touches it where a polynomial in $(x, y, r)$
is zero that is linear for a line and $x^2 + y^2 - r^2$ and a linear part for a circle. Two sides and a given radius, or three sides, leave
one equation of degree two at most (`balls`), so the radius of a round over a face is found by square roots. What lies between the
disc and the outline is taken at a ridge and filled in a hollow (`Rest.region`).

Of the discs that touch both faces, the one that is meant follows from the outline (`Run.rests`): its arc takes the place of the
outline from the one face to the other, so it has to turn the way the outline does, by less than half a turn, or, over a middle face,
by way of where it touches that. The disc has to clear all that it goes over and touch each face before its end. This leaves out the way
round the back of the solid, and it reads the same from either face. Two discs over the same edge are two answers, and refused.

The solid that is made is then looked at again, exactly. The two lines along which the ball touches the faces are divided where any
face of the solid crosses them, and where an edge between the two faces ends. Where the faces reach the ball, or such an edge or a
middle face is there, the solid has to follow the ball (`Rest.covers`), so no part of the length is left out in silence. The ball's face may end only at these two lines and at the ends of the round (`Rest.alone`), so nothing is left
hanging on it, and it runs into nothing else. Each part of what is taken or filled has to have a piece of an edge that the round goes
over (`Rest.only`), so nothing across a gap changes.

A round's disc is tangent to its edge's own two faces, wherever other faces are, as in a groove narrower than the disc is
wide. A round is refused where one of those faces is narrower than the round at any place along the edge and the solid goes
on there, or, at a concave edge, has ended: in `filleted`, `rounded` and `eased` alike (`Corner.beds`). So is a chamfer, as
at a ledge or a boss nearer to the edge than the chamfer reaches, which would be left hanging over it. Where a face
beside a convex edge ends with only air beyond it, or at a hole, the whole cross-section is taken, and the change is
refused where it lies on one of its faces nowhere (`Corner.fits`), or where it cuts off a part of the solid (`inOne`).
Along a straight or circular concave edge, a change that would fill part of the mouth of a hole is refused.
So a chamfer deeper than the wall it stands on, which would part the two legs of an angle iron, is refused, and so is one
that parts a wall from the roof of a slot below it. The boundary of the result tells this, so it is made once
in a call that changes a convex edge, but for rounds that are seen to come off like parings (`Corner.paring`): along straight edges
between planar faces, each cut off by one face at either end, where nothing else bounds the solid beside the edge. That look
is at the neighbourhood of the edge alone, however many faces the solid has elsewhere. A solid of several parts may keep them. Not always told, and then
refused too, is whether a part comes off where the change opens a cavity that has no vertex or whole closed edge left, and
where a curved change just reaches an inner edge.

Chamfers made by one call of `bevelled` each end level with their own edge's end. Along edges that meet in a hollow corner,
as round the rim of a pocket, they leave a small post in each corner. Chamfered by one call for each edge, one after the
other, the edges are mitred.
Where a face runs on smoothly into one that bends away, as a post's wall does into a ball under it, `filleted` keeps to
the surface of the first and leaves a crease, and `rounded` refuses. A disc that has rolled on past one of the edge's
faces rests on what it meets, and has to be clear of the rest of the solid all along the edge, or the round is refused
(`Corner.freeOf`). Surfaces that run along the edge are tested on the cross-section, at the middle of each stretch along
the edge, and for others that are not shown to be clear, the boundary of what the disc sweeps, less or with the solid,
decides.

A recipe holds exact numbers, and does not record how they were found. An angle given as an `Angle` carries how
exact it is: `Angle.ofDegrees` marks it `rounded` where `degreesExactness` says that `degrees` rounds it, and the
operations that take one (`turnedBy`, `sectorBy`, `turnBy`, `draftedBy`, and a chamfer by `Bevel.angled`) mark what
they make no more exact than the angle. A number rounded before it enters a recipe as a plain coordinate, such as one
from `degrees`, `tanDeg` or `acosDeg`, is one the kernel cannot follow, and the recipe says so itself with
`Solid.withMark`, and a cutter with `Cutter.withMark`. Since a report is no more exact than any mark in its recipe, such a mark can only lower a report's
mark, never raise it; a mark on a part that turns out not to matter, such as a subtracted part that removes nothing,
still lowers it.

```lean
import LeanKernel
open LeanKernel Solid

-- A block whose corner is at the cosine and sine of 20°, which `degrees` rounds.
def leaning : Solid :=
  let (c, s) := degrees 20
  (block (vec 0 0 0) (vec c s 1)).withMark (degreesExactness 20)

#eval do return toString (← leaning.report).exactness                                -- "rounded"
#eval do return toString (← (← (block (vec 0 0 0) (vec 1 1 1)).turnedBy (Angle.ofDegrees 30)).report).exactness
  -- "exact"
```

Every case of the bench whose recipe takes such an angle reports `rounded` from the kernel alone: the test program finds
those cases in the recipes (`BrepBench/angles.lean`) and checks each, and the `kernel` program prints the kernel's own
mark as `exactness`.

An operation that builds its recipe from the boundary of another solid, such as a chamfer, a round, a draft, a shell, an
offset, an edit of faces, or `Solid.unite` where it keeps solids apart, goes by that boundary as found, and marks what it
makes no more exact than each boundary it read (`Solid.withMark`). Where each is exact, what it makes carries no mark
of its own. A part that `boxed` bounds with a box from an approximate boundary can reach past that box, and it is
marked so.

### Reports checked against bounds

`s.checkedReport n` is the report of `s` with its volume compared with the two bounds that `s.volumeBetween n` computes
from the recipe alone. It finds a wrong volume without knowing its cause, whatever the report's mark, and refuses it as
`contradicted`. The result says what was shown, and each outcome is a constructor of its own (`Checked`):

* `between r lo hi`: the volume of the report `r` lies between `lo` and `hi`. This does not show that it is right: it
  can be wrong by as much as `hi - lo`, or by more where a box misses its part. A small wrong part of a large solid
  passes: for a cube of side 40 with a ball of radius 1 taken out of its middle, the volume 63999 instead of 63995.81
  lies between the bounds that `n = 12` gives.
  Show the two bounds beside the volume, as below.
* `undecided r lo hi`: the volume is so near a bound that its enclosure does not tell on which side it lies.
* `unbounded r`: the recipe gives no box that the solid lies in, or one that is inside out, so there are no bounds, and
  the volume was compared with nothing.

```lean
import LeanKernel
open LeanKernel Solid

def shown (s : Solid) : String :=
  match s.checkedReport 8 with
  | .ok (.between r lo hi) => s!"{r.volume}, between {places lo false} and {places hi true}"
  | .ok (.undecided r _ _) => s!"{r.volume}, not decided"
  | .ok (.unbounded r) => s!"{r.volume}, not checked"
  | .error why => why.why

#eval shown (ball (vec 0 0 0) 1)   -- "4/3·π, between 3.629668 and 5.258009"
```

A volume that passes is not proved to be right. Of the area the check sees only the sign, and of the faces and the shape
nothing. It sees an error in the volume only where that is larger than the gap between the bounds, which gets smaller
with `n`, at a cost. The bounds are proved for a recipe whose boxes contain its parts (`volumeBetween_spec`). A box given by
hand can miss its part, and so can one that `boxed` computes from an approximate boundary. The boundary is built with boxes
that are shown to hold the parts (`Solid.owned`), but `volumeBetween` takes the boxes as they are given. So where a box misses its part,
the volume can be right and lie outside the bounds, and the report is then refused: the unit block given a box far from
it has the volume 1, and the bounds 0 and 0. Where no such boxes are found, the boundary is built with the given ones, and marked
`approximate`; the volume and the bounds can then be wrong alike. The bounds of the next section do not rest on a box
given by hand. The report's mark stays as it is.

### Tight bounds on a volume

`s.volumeWithin ask` gives two numbers for the volume of `s`, from the recipe alone and as close together as `ask` says, or the
reason why there are none.

```lean
import LeanKernel
open LeanKernel Solid

#eval (ball (vec 0 0 0) 1).volumeWithin.toOption.map (·.told)   -- "4.188790204786 ± 0.000000000001"
#eval (ball (vec 0 0 0) 1 ∩ block (vec 0 0 0) (vec 1 1 1)).volumeWithin { share := 0, width := 1 / 100 }
  |>.toOption.map (·.told)   -- "0.523 ± 0.006"
```

* `ask.share` is how far apart the bounds may be as a share of the lower one, `ask.width` how far apart in all; either is enough.
  `ask.cells` limits the work and `ask.numbers` the memory. The bounds found when these are used up are given all the same, and
  `reached` says whether they are as close together as was asked.
* `volumeWithinUntil` asks an action before each step whether to stop, for a limit in time. `Tight.Search` is the search
  itself, one step at a time.
* `told` writes the bounds as `12.5664 ± 0.0005`. What it writes covers both bounds, rounding included.

The search first shows that the solid has no point outside its box made an eighth larger on each side, and then a sixteenth more
(`Solid.heldBy`): with room to spare that takes a fraction of the time. Where the
recipe gives no box, or one that this is not shown for, as for a ball given a box of half its size, it looks for a box itself
(`Tight.Seek`) and shows it for that one. So bounds never rest on a box given by hand. Where no such box is found there are no
bounds, and none for a recipe with a part that is not a solid (`Solid.no`). A recipe is taken as it stands,
also where an operation was approximate. Where all surfaces are of revolution about one line, plane regions are measured in place of
parts of space (`Tight.Axle`), so the bounds for a ring or a turned part come close after a few cells. The side of a surface such as the rim of an
elliptic hole follows from the signs of several polynomials, and it is written as a recipe over these (`Tight.opened`).

That the solid lies in the box made larger where `heldBy` says so is proved (`heldBy_spec`). That the volume lies between the two
numbers is proved as well, without a condition on the recipe or the box (`volumeWithin_spec`), and also for a search that is
stopped early (`volumeWithinUntil_spec`). The guesses in floating point enter these proofs as any numbers at all. The two
numbers that `told` writes, the one before the ± and the one after it, cover the bounds, which is proved too
(`Tight.Answer.shown_spec`). That its digits spell these numbers rests on tests (`Tests/Tight.lean`), as does how close together
the bounds come.

### Solids without an exact measure

`s.report` is refused where a face has no exact measure, as one along a curve round a torus's tube. `s.account ask` gives what is
known of such a solid too: an `Account` of its boundary and the bounds of `s.volumeWithin ask`, or the reason why there are none.
A program that needs several of these builds the boundary once, `let b ← Brep.make s`, and asks `b.accountOf s ask` for the account
and `b.step name` for the STEP file.

```lean
import LeanKernel
open LeanKernel Solid

#eval do
  let (a, bounds) ← (ring (vec 0 0 0) (vec 0 0 1) 4 1 ∩ halfSpace (vec 1 0 0) 4).account
  return (toString (repr a.faces), a.edges, a.vertices, toString a.exactness, (← bounds).told)
```

* `a.measures` is the volume and the area as in the report, or the reason why there are none.
* `a.faces` is `none` where the number of faces is not told. That is so for a face that is not measured, on a torus and with several
  loops. On another surface the parts of such a face are found in floating point, and the mark is then approximate.
* `a.exactness` is the mark of the counts, and of the measures where they are there. It says nothing of the bounds, which rest on
  the recipe alone.
* An exact or rounded volume outside the bounds is refused as `contradicted`. An approximate one is left out.

There is no account where the boundary does not close, where a face is not bounded by its edges, or where a sign is not decided.

### Smooth lofts

`Loft.through` makes a solid with a skin through two or more outlines, given from the lowest up. An outline is a closed
curve of lines and arcs at a height, which is its last number. What the kernel cannot show to be clear of itself is
refused.

```lean
import LeanKernel
open LeanKernel

def outlines : List Loft.Outline := [.square 40 0, .circle 15 40, .regular 6 25 80]

#eval (Loft.through outlines).map (·.told)   -- "volume 81680.7685197 ± 0.0000002 (computed bounds, not proved)"
```

Every kind of loft is this one command with arguments that have names. A choice that does not fit the outlines is
refused with the reason. `lake exe lofts DIR` draws them all.

| Argument | What it does |
| --- | --- |
| `(skin := .smooth)` | The default: no crease at the outlines between the first and the last |
| `(skin := .straight)` | Straight from each outline to the next. It takes no `below` or `above` |
| `(matching := .leastTwist)` | The default: leg to leg, starting where the corners move the least. Outlines with different numbers of legs are matched by direction |
| `(matching := .byDirection)` | Each corner goes to what lies in its direction from the centre of the other outlines |
| `(matching := .inOrder)` | The first leg to the first leg, and so on. The outlines need the same number of legs |
| `(matching := .starting [0, 3])` | The same from these corners on, one for each outline, counterclockwise. The start of an outline is corner 0 |
| `(matching := .byHand [[0, 1, 2, 3], [1, 2, 3, 0]])` | The places that belong together, one list for each outline. `1/2` is halfway from corner 0 to corner 1, and on a circle half of the way round. Each corner has to be among them |
| `(below := .free)`, `(above := .free)` | The default at the lowest and the highest outline: no bend there |
| `(below := .square)`, `(above := .square)` | The skin leaves the outline at a right angle to its plane |
| `(below := .leaning 20)`, `(above := .leaning 20)` | At 20 degrees from the right angle, so that the solid widens from the outline on. A negative angle narrows it. Each side of the outline leans by the angle |
| `.square (hold := 5)`, `.leaning 20 (hold := 5)` | The skin keeps this direction for a height of 5, and then begins to bend |

The first outline or the last may be one point, `.point x y z`: `Loft.through [.square 40 0, .point 0 0 60]` is a pyramid, of volume
32000. The skin comes to it as the spline runs (`.free`). A point has no corners, so the lists of `.starting` and `.byHand` leave it out.

The plane of an outline can be tilted, less than 90 degrees either way. `s.tilted a` tilts the outline `s` by `a` degrees about the line
through the origin along x, `(axis := 90)` about the one along y, and `(about := (x, y))` about a line through another point. What is to
the left of the line goes up. The outline keeps its shape in its plane, and `moved` takes the line along. So this is an elbow
between two round pipes:

```lean
import LeanKernel
open LeanKernel

def elbow := Loft.through [.circle 15 0, ((Loft.Outline.circle 15 60).tilted 45 (axis := 90)).moved 20 0]
  (below := .square) (above := .square)

#eval elbow.map (·.told)                          -- "volume 44329.8218505 ± 0.0000004 (computed bounds, not proved)"
```

* The cross-sections of such a loft are in planes that turn from the one outline's to the next one's, as the skin goes. `.square` and
  `.leaning` are measured from the tilted plane. A skin that is `.straight` is straight seen from above.
* It is refused where these planes meet beside the loft: where the outlines are tilted much, and are close to each other.
* `Loft.hollow` needs holes whose outlines have the same planes, `((Loft.Outline.circle 12 60).tilted 45 (axis := 90)).moved 20 0`
  here. For any other two lofts that meet, one of them with a tilted outline, there is no volume.

A loft is joined to solids, cut by them and intersected with them by the same signs as solids are with one another, once
one part is written as a recipe by `built`:

```lean
import LeanKernel
open LeanKernel

def adapter := Loft.through [.square 40 0, .circle 15 60]
def flange := Solid.cylinder (vec 0 0 (-5)) (vec 0 0 0) 40
def drill := Solid.cylinder (vec (-60) 0 30) (vec 60 0 30) 6

def part := (adapter.built ∪ flange) \ drill

#eval repr (part.place (vec 0 0 30))              -- LeanKernel.Loft.Spot.outside, as this is in the drilled hole
#eval part.told                                   -- "volume 88938.0 ± 0.5 (computed bounds, not proved)"
#eval part.mesh.map (·.triangles.size)            -- its triangles; also `part.picture` and `part.step`
```

* `part.place p` tells whether `p` is inside or outside, by the exact signs of the solids' surfaces and enclosures of the
  skin. It says `near` where that is not told: on the boundary, and where two parts are joined.
* `part.mesh` has triangles that close up without gaps. The faces are found in floating point. Where that fails, or where
  they do not close up, it is refused. The solids may have planes, balls, circular cylinders and cones, and tori that do not meet
  their own axis; a part may be a loft again, as for a hollow duct.
* `part.placed o i j k` moves and turns a recipe.
* `part.told` tells the volume, and `part.volumeWithin ask` gives its bounds, as close together as is asked for
  (see [Tight bounds on a volume](#tight-bounds-on-a-volume)). For a drill or anything else with one cross-section all along a direction,
  the volume that it takes from the loft is an integral over the skin and the ends of the loft. Countersinks and balls take more work.
  Bounds further apart than a hundredth of the volume are told as `volume between 111000 and 117000 (the bounds are wide; computed
  bounds, not proved)`.
* Two lofts in a recipe have a volume where they are shown to be apart or end to end, or one inside the other between the ends of both,
  as a bore is. Their outlines have to be in parallel planes if they meet. Lofts whose skins cross or touch are refused there, but drawn.

A hollow loft has holes in its outlines. `Loft.hollow` takes the outlines, and a list of outlines for each hole, with the arguments of
`Loft.through`; `(within := …)` matches the outlines of the holes. A hole has to be inside, and apart from the others. It may
end between the ends of the loft, as in a vase with a bottom:

```lean
import LeanKernel
open LeanKernel

def duct := Loft.hollow [.square 40 0, .circle 15 60] [[.square 34 0, .circle 12 60]]
def vase := Loft.hollow [.circle 20 0, .circle 30 25, .circle 12 60] [[.circle 18 3, .circle 28 25, .circle 10 60]]

#eval duct.told                                   -- "volume 20883.80940690 ± 0.00000008 (computed bounds, not proved)"
#eval vase.told
```

`Loft.stated` takes the arguments of `Loft.through` and gives the loft with what may be said of its volume:

```lean
#eval (Loft.stated [.square 40 0, .square 20 30]).map (·.told)        -- "volume 28000.00000000 ± 0.00000002 (guaranteed)"
#eval (Loft.stated [.regular 7 25 0, .square 20 30]).map (·.told)     -- "volume … (guaranteed for the corners as rounded and the places joined as computed)"
#eval (Loft.stated [.square 40 0, .circle 15 60]).map (·.standing.word)   -- "guaranteed for the places joined as computed"
#eval (Loft.stated [.circle 20 0, .circle 30 25, .circle 12 60]).map (·.standing.word)   -- "guaranteed"
#eval (Loft.stated [.square 40 0, .square 30 30] (below := .leaning 10)).map (·.standing.why?)   -- some "a skin that leans at an end"
```

It says "guaranteed" where the skin is straight, or smooth and at each end free or upright (`.square`, also held for a height), no outline is
tilted, and all numbers are well formed; and that this is of the corners as rounded where an outline is
marked so, as `Outline.regular` and `turned` do for an angle that `degrees` rounds. Corners that you make from `degrees` yourself are to be
marked with `withMark .rounded`. Where a direction from the centre of an outline tells which places belong together (`.byDirection`, least twist
through outlines with different numbers of legs, a circle beside an outline with corners), those places are computed, and the words say that
the bounds are for the places joined as computed. Leg to leg, by hand and through circles only they are the very places. That a theorem holds wherever it says so is proved (`Loft.stated_spec`). It is about the loft by itself:
recipes with lofts, hollow lofts, triangles and STEP files are not covered, and `Loft.told` always says "not proved".

The volume of a loft by itself is the integral over the height of the area of the cross-section, which is computed with
enclosures. For a loft through outlines of lines and arcs, points included, that are not tilted, with a straight skin or a smooth one
that is free or upright at each end, it is proved that the volume lies between the two numbers (`Spec.loftBetween_holds` in
`proofs/Proofs/LoftTraced.lean`, `Spec.heldBetween_holds` in `proofs/Proofs/LoftNatural.lean` and, for the number that is written with
its ±, `Loft.stated_spec`): there are closed curves that trace the outlines as given, and the volume
is that of the solid between these, which join the outlines point by point: by lines for a straight skin, and for a smooth one by cubic splines over the height, natural
ones where both ends are free. Through any points there is exactly one of these (`Spec.oneSpline_holds`, `Spec.oneHeld_holds`). Which points belong together is the kernel's choice,
by the matching that was asked for; the picture shows it. No cross-section between two outlines meets itself
(`Loft.Made.section_simple` in `proofs/Proofs/LoftSection.lean`). For a skin that leans at an end and tilted
outlines there is no statement: that the steps are right is tested there against numbers integrated outside the kernel. The
triangles, the picture and the STEP file (`Loft.mesh`, `Loft.picture`, `Loft.step`) are in floating point.

For a simple closed curve of smooth pieces, whatever they are, `proofs/Proofs/RoundArea.lean` proves that the integral round it is
twice the area inside, up to its sign (`ClosedCurve.volume_inside`), that it winds once, always the same way, round each point inside and
not at all round those outside (`ClosedCurve.exists_winding`), and that its own points have no area (`SmoothPieces.volume_track`).

### Threads, pipes and smooth outlines

These shapes are features of a part as solids are, but they are computed in floating point and **approximate**: nothing about
them is exact or proved. A solid that one is joined to, or that it is cut from, gives a part that is approximate too.

```lean
import LeanKernel
open LeanKernel Solid Loft

def plate : Res Solid := feature do return block (vec (-15) (-15) 0) (vec 15 15 8)
def bolt : Res Built := feature do Approx.thread 10 (3 / 2) 20
def tapped : Res Built := feature do
  return (← plate) \ (← Approx.thread 10 (3 / 2) 10 (side := .inside) (plane := { Approx.flat with o := vec 0 0 (-1) }))
def pipe : Res Built := feature do
  Approx.pipe (.bent [vec 0 0 0, vec 40 0 0, vec 40 30 0] 8) 3 (wall := 1 / 2)
def wire : Res Built := feature do Approx.pipe (.through [vec 0 0 0, vec 10 0 5, vec 20 10 0]) 2
def cam : Res Built := feature do Approx.extruded [(14, 0), (0, 10), (-10, -4), (0, -9)] 0 6
def bowl : Res Built := feature do Approx.revolved [(10, 0), (13, 4), (10, 9), (6, 4)] 270
```

| Shape | Its arguments |
| --- | --- |
| `Approx.thread` | The outer diameter, the pitch and the length. `(hand := .left)`, `(side := .inside)`, `(clearance := …)` of the radius, and `(depth := …)`, which is otherwise that of ISO 68-1 |
| `Approx.pipe` | The path, the outer radius, and `(wall := …)` for a bore. The path is `.legs start [.line p, .turn p, .arc through p, …]`, where a turn is the arc that goes on in the same direction, `.bent points radius` with a bend at each corner, or `.through points`, a smooth curve |
| `Approx.extruded` | The points of a smooth closed outline, in order round it, and two heights |
| `Approx.revolved` | The same points, to the right of the second axis of the plane, about which they are revolved, and an angle |

* Each takes `(plane := …)`, a frame such as `Solid.faceFrame` gives, in which its numbers are meant.
* A shape that would cross itself is refused with the number that would work: the pitch or the depth of a thread, and the radius
  of a pipe on a path that bends too tightly or comes too close to itself. A path with a corner is refused.
* `b.told` and `b.volumeWithin` are for exact solids and lofts, and refuse these. `b.approximateVolume` gives a volume where two computations agree:
  the triangles and a formula for one shape by itself, within half a percent, and the triangles and a count of points for a part of
  several, within one percent. This is no bound.
* `b.mark` is `approximate`. No such part can be turned into a `Solid`. Rounds, chamfers, shells, drafts, splits and frames on faces are
  refused for it, so they are to be made on the exact solid before it is joined to a thread or a pipe.
* `b.faces` gives the triangles with the names of the faces, as `bolt.crest`, `bolt.flank`, `bolt.root`, `pipe.outside`, `pipe.inside`,
  `cam.wall`, and `start` and `end` or `top` and `bottom` for the flat ones. The names are for a picture and pick nothing.
* `b.step` writes the file. Its edges are compared with the surfaces beside them, and the surfaces are not compared with the shape.
* `bodies.beside "wire" x` puts such a shape as a body of its own beside others, which stay exact. It is neither split nor changed there.

### What the tests compare

`Tests.lean` checks so the volume of every bench case, of the solids worked out by hand, of a list of further solids,
and of both parts of each random pair, their union, their intersection and their difference. Where a recipe gives no
box, it computes the bounds over the box of the boundary that the kernel found, and such bounds are not proved. Some of
the solids worked out by hand have no box either way, and their volumes are compared with their closed forms alone.

### The floating-point tracer and the tested path

This is the state of taking the tracer (`traced`, called from `Brep.lean`) off the path that the
tests and the bench exercise ([#10](https://github.com/netrondev/leancad/issues/10)).

Before `Curve.crossed`, a trace on each call of `traced`, with the cases run on one worker, showed that 36 of the 490
cases called the tracer:

* 20 kept no traced edge. These are the torus intersections of fillets (a plane, cylinder or sphere with a torus),
  where the tracer only establishes that nothing crosses within the faces.
* 16 kept traced edges, all of them a cylinder or cone with a quadric: the Viviani cases, crossed, grazing and tangent
  cylinders, `plate-cross-drilled-through-its-holes`, `skew-cylinders-united`, `offset-hole-sphere`, and the saddle
  drums.

`Curve.crossed`, the exact curve of `Along.lean`, replaced these, and since then no case keeps a traced edge. It was
built from what was already there:

1. The parameter is $t = \tan(θ/2)$ about the axis, together with the choice of root. The height is a root of a
   quadratic whose coefficients are polynomials in $t$, as in `Along`, which already measured these curves exactly,
   with a proved walk.
2. Where it meets a third surface is given by a resultant in $t$, handled by `Alg` (exact count and order), with the
   shared root picked out as `Conic.meet` does (`Proofs/Meet.lean`), and as `Surf.meetsRound` does for circles.
3. In the pieces of `Brep.lean`, cuts are compared by their exact numbers, as for circles, and not by `Tol.corner`;
   the sides are evaluated at a piece's midpoint, at a rational $t$ on the correct root.

The tracer is still called, but everything it follows is discarded afterwards, because the curve misses the faces:

* Counted by a `dbgTrace` at the call in `Brep.lean` over all cases, it was called 221 times, never in error, and no
  case kept a traced edge in its body (`b.edges` with `.traced`: 0 of 490). By surface pair: plane and torus 77,
  cylinder and torus 87, torus and sphere 12, cone and torus 16, two tori 5, cone and plane 16, plane and saddle 8. For
  example, the saddle of `saddleDrum` is $z = 10 + xy/8$ over a drum of radius 8, so $|xy| \le 32$ on it, and its planes
  $z = 0, 15, 20$ meet it where $xy = -80, 40, 80$: hyperbolas outside the drum, which the tracer follows inside the
  points' bounding boxes. The exact way to drop these is to compute the curves exactly, so that the exact intersections
  with the other edges find nothing. Attributing calls to cases with `dbgTrace` does not work, because the bench's
  solids are built when the module is initialised; match a call's surfaces against the cases' sources instead.
* After the hyperbolas and parabolas of a plane with a saddle, and a plane's hyperbola on a cone whose asymptotes need
  a nested root, were made exact, it is called 197 times, all with a torus: with a plane 77, a cylinder 87, a sphere
  12, a cone 16 and another torus 5.
* An earlier count, made another way, found 101 calls: 45 a plane parallel to a torus's axis, 55 a cylinder and a
  torus, and 1 two tori.
* After the curves round a torus's tube (`Curve.tubed`) were made exact, a count over the 502 cases, made the same way,
  went from 213 calls to 55: a plane with a torus from 93 to 20, a cylinder parallel to a torus's axis from 69 to 0, a
  cone from 16 to 0, and unchanged a cylinder aslant a torus's axis 18, a sphere with a torus 12, two tori with parallel
  axes 4, and two other tori 1. Each call left is with a torus that is no ring (a plane with a spindle torus of radii
  1/4 and 1 in `shell/l-tray-with-a-rounded-floor`, a sphere, plane or cylinder with a horn torus in the offsets and
  `fillet/l-prism-convex-edges`), with a cylinder aslant, or with another torus. Two cases became exact,
  `fillet/nurbs-cylinder-rim` and `swept/ball-swung-groove`, and every volume and area came out the same.

A box test cannot replace the tracer (tried 2026-12-17). Over each face's bounding box, halved up to 12 times, a box is
cleared when one of the two surfaces has one sign on it, when it lies outside the faces' planes, or when the recipe,
by three-valued sides of all the other surfaces, does not depend on both. This clears only 59 of the 197 calls. In the
others, five to eight other surfaces of a filleted recipe remain undecided in every box left (250 boxes at 10 halvings
for a plane and a torus of radii 2 and 1, cut by an inclined wall). So the traced arcs are genuine candidates, dropped
only by `usesAt` at their points. Removing the tracer requires the intersections with a torus to be computed exactly,
as curves of degree four with their vertices in `Alg`. Clearing the points with `apart` (halving boxes with exact
enclosures) before tracing was also tried: it removes 28 of 129 calls, but slows `fillet/lobed-plate-rims` from 17 s to
62 s and `fillet/nurbs-cylinder-rim` from 2.5 s to 44 s, so it was not kept.

Only traced curves still use floating point on the measured path (`sideNear`, `outward`, `ownSheet`, `usesNear`); the
other floats there write STEP (`Coedge.trail`, `crossedSweep`). The tested path, by imports, is checked in CI by
`.github/floats.py`, which fails if the floats on it grow, and which names each module on it that mentions floats. In `Tight`
and `TightGraph`, which find the bounds on a volume, floats only propose what to try, and whole numbers bound the error. `Net`
and the sweeps, moulds, rolls and the lofts of `Loft.lean` are not on it: every case's recipe consists of surfaces only (`Solid.prim`),
and the bench imports none of them.

The torus intersections are now exact where the other surface is a plane, or about an axis parallel to the torus's
(`Tubed.lean`). By the angle $φ$ round the tube, with $\rho = R + r \cos φ$ the distance from the axis, the curve is at
$r \sin φ$ along the axis, at $A$ across it toward the plane's normal or the other surface's axis, and at
$w = \pm\sqrt{\rho^2 - A^2}$ along the third direction. For a plane, $A$ is linear in $\sin φ$; for a cylinder of
radius $\rho_c$ at the distance $δ$, $A = (\rho^2 + δ^2 - \rho_c^2) / 2δ$; for a cone and a sphere, the same with the
radius at the height $r \sin φ$. In each case $\rho^2 - A^2$ is a product of factors linear in $\cos φ$ and $\sin φ$,
so where the two roots meet is given by square roots, and the curve is cut and walked as `Along` is
(`Branched`, `meetsOn`). What remains for the tracer:

* A cylinder or cone aslant a torus's axis, and two tori. There, $w^2$ is no product of such factors, and the vertices
  where the two roots meet are roots of a polynomial of higher degree, in `Alg` rather than `Surd`: either `Turn`
  over `Alg`, or the whole curve as a plane curve $F(t, z) = 0$ described by its discriminant in $z$ (Sturm sequences
  between its roots), which would handle every torus intersection at once.
* A torus that is no ring, whose tube meets its axis. Round the tube the curve then passes the axis, where the angle
  about it is not defined.

### Roots that are not expressible with square roots

`Alg.lean` represents such a number exactly, as the unique root of a polynomial between two rationals. This is how the
kernel represents the points where a line meets a surface of any degree, including a torus:

```lean
def ring : Surf := .torus (vec 0 0 0) (vec 0 0 1) 2 1
#eval (ring.meetsLine (vec (1/2) (-4) (1/3)) (vec (1/5) 1 (-(1/10)))).map (·.map fun x => ((x.within 40).decimal? 10).getD "not told")
-- some ["1.1140788286", "6.3619924879"]: two exact intersection points; the decimals are only for display
#eval (ring.meetsLine (vec 3 0 0) (vec 0 1 0)).map (·.map (·.cmpRat 0))
-- some [0]: a tangent line meets the torus once, at exactly 0
```

When a line, circle or ellipse meets a surface at points not expressible with square roots, the boundary uses this to
determine how many intersection points there are and which ones: a tangent curve meets the surface once, and a curve
that misses it is not counted. Each point is still passed on as a nearby rational, however, so a vertex there is only
approximate ([#10](https://github.com/netrondev/leancad/issues/10), item 2).

Such numbers can be added and multiplied exactly, and their negatives and reciprocals taken, with a result of the same
kind (`Alg.add`, `Alg.mul`, `Alg.neg`, `Alg.inv`, and `Alg.addSurd`, `Alg.mulSurd` with an exact number). The
polynomial of a sum or product is found by elimination in the ring of polynomials in two variables modulo the two
polynomials, and then checked there by evaluating it again; it divides their resultant, and is often of lower degree.
Its square-free part is kept, and the root is picked out by narrowing both intervals until the interval of the result
holds one root of it and none at its ends. A result that is rational comes out as that number where its polynomial has
rational coefficients; otherwise it may stay a root between two bounds, which is as exact:

```lean
def sqrt2 : Alg := ((Poly.trim [-2, 0, 1]).roots.getD [])[1]!
def sqrt3 : Alg := ((Poly.trim [-3, 0, 1]).roots.getD [])[1]!
#eval (sqrt2.add sqrt3).map (·.p.c.map toString)   -- some ["1", "0", "-10", "0", "1"]: a root of x⁴ - 10x² + 1
#eval (sqrt2.mul sqrt2).map fun z => (z.lo, z.hi)   -- some (2, 2): exactly 2
```

The sum of a point where a line meets the torus above and √3 takes about 3 ms; the sum and product of points on two
different lines through it, of degree 16, about 150 ms. The degree is up to the product of the two degrees, and the time
grows steeply with it: a sum of degree 64 takes about three minutes. Each may give `none`, as `roots` does when it runs
out of steps; none of the cases tested does.

## What it refuses

A refusal is a `Refusal` (`LeanKernel/Refusal.lean`), and `Res` is `Except Refusal`. It holds the sentence that says
why, which is what is printed, its kind, which a program can match on without reading the sentence, and what it is
about, where the kernel has that at hand. The kinds are:

* `invalid`: what was asked for is not a solid, or the operation does not apply to it, such as a ball of radius 0, a
  surface whose numbers are not those of a surface of its kind, or a round wider than its faces.
* `unsupported`: a case for which the kernel has no method, such as a face it does not measure, or where two surfaces
  cross in a curve it does not find.
* `tooClose`: surfaces that touch, faces that meet along an edge, or two corners of a crossing, too closely to be told
  apart; and one surface that the recipe writes in two ways. So are parts that cross in a curve that is traced and are some
  10⁵ times smaller than the whole recipe, since the crossing could be lost there.
* `undecided`: a sign, a winding or a placement that neither exact numbers nor enclosures decide, or a traced curve that
  cannot be followed.
* `noRoot`: a number that square roots do not give, such as the root of a number below zero.
* `digits`: digits that an enclosure does not determine, where a STEP file needs them.
* `contradicted`: a report that the kernel's own bounds on the volume contradict, one with a volume or an area below
  zero (`checkedReport`), or a STEP file that, read back, is not one of its solid. This is a defect of the kernel, not of what was asked for, unless a box given by hand does not
  hold its part.
* `unclosed`: a boundary that does not close, or a solid that goes on without end, is not shown to have one, or goes on
  past the box given to a part of it.
* `unclassified`: any other. `throw` with a sentence alone gives this kind; `refuse` gives one of the others, and the
  kernel's own functions give no refusal of this kind.

What a refusal is about are surfaces, numbers, points and measures, where the kernel has them at hand:

* the two surfaces of a crossing that is not found or not measured, and the surface of a face that is not measured or
  not moved along its normals;
* the surfaces through a point where they touch too closely, and that point;
* the surface that a curve was to meet;
* the values given to a shape or an operation that refuses them, such as the corners of a block or the ends and radius
  of a cylinder;
* a surface of the recipe that is not proper, as it is in the recipe;
* the surfaces of the parts of a recipe that are not shown to have an end, and the planes of a part without end that
  is slid or turned;
* the volume that a check contradicts, with its lower and its upper bound where it has them, or the area below zero;
* the ends of the edge of a bevel that would take nothing away.

Other refusals are about nothing. A refusal while the boundary is built gives the surfaces as the recipe writes them, at
the solid's own size, and its sentence names them so (`Refusal.atSize`). One while the boundary is measured gives each at
that size too, as the same surface as one of the recipe's (`Surf.same`), though not always in the same numbers. A number
is a value that was given, such as the radius of a ball, and a measure is a quantity whose sign was not decided.

A refusal names the operation that refused, `r.operation`, by the name a user writes, such as `filleted` or `extrude`.
Where one operation is made of others, the innermost that a user could have written is named, so a round of a block with
its corners reversed is refused by `block`. An operation on a solid also says what was asked for, with its numbers, before
the reason: "a round of radius 12 cannot be made: it does not fit a face beside its edge, at (0, 12, 5); take a smaller
size" (`Res.asked`). What is refused where a recipe is measured, such as a part without end or two surfaces too close to
tell apart, names no operation: the surfaces it is about lead back to the parts that made them. Neither does `sharply`
called by itself.

Read the sentence of a refusal `r` as `r.why`, or `toString r`, and compare sentences as `r.why == "…"`; a
refusal is not compared with a sentence. In `Res`, `throw` takes a sentence, and `try … catch` gives its handler
the sentence alone, so a refusal caught that way and thrown again is `unclassified`. Pass a refusal on whole with
`throwThe Refusal`, and catch it with `tryCatchThe Refusal`.

The kernel refuses:

* A number whose enclosure is not tight enough for the digits it is written with: 17 places in a STEP file and 20 in a
  report. Reports are recomputed at higher precision first, but not where an elliptic integral in them has a peak too
  narrow for the first precision to reach: that would often help, but takes many minutes.
* A face on a ball whose centre is so near the wall of a cylinder or a cone, and not on it, that the first enclosures do
  not tell how much of the ball the face covers. For a ball of radius 1 and a cylinder of radius 2, this is where the
  centre is less than about 2·10⁻³⁰ from the wall; for a cone the distance can be somewhat larger. This is a limit on
  time, not on what the method can do: at 10⁻³⁰ and 10⁻³² more bits give the right volume, after a quarter of an hour
  or more, and the kernel refuses instead. From about 10⁻²⁰ down to the limit it does answer, but takes minutes. The
  refusal is `undecided`.
* A recipe or a measure with a number that is not well formed, such as `√(-1)` written by hand.
* The square root of a negative number.
* Some tangent contacts so close that the kernel cannot determine on which side of each surface a point lies, such as a
  cylinder whose flat end just touches the side of another ([#2](https://github.com/netrondev/leancad/issues/2)).
* Offsetting an elliptic cylinder that has been cut obliquely, and cutting anything defined by an offset of an ellipse
  (a grown or shrunk spheroid or elliptic cylinder, an obliquely cut cylinder that has been grown, or a chamfer or fillet
  along an elliptic rim) other than along or beyond it.
* Offsetting a revolved conic or a revolved plane cubic, cutting one with anything not revolved about the same axis,
  and any cut that would need a polynomial of degree three or more. An outline segment that is a hyperbola, drawn
  along a line; one that is turned is measured only where the axis of revolution is the hyperbola's axis that meets both
  its branches.
* A fillet on an elliptic rim wider than its smallest radius of curvature, and a chamfer that reaches past the point
  where the ellipse's normals meet.
* A fillet or chamfer wider than the adjacent faces, an empty outline, a ball or cone of zero size, and any solid whose
  computed boundary does not close.
* An outline that is not simple: two of its sides or legs cross, touch, overlap or run back along each other, as a slit
  or a spike out of it does, or it touches itself at a corner. The refusal names the two and is about the points where
  they meet. A leg that ends where it starts, as a whole circle does, is refused where it is not the only leg. Before
  the test, an outline of points has each point that repeats the one before it left out, and its last point is joined
  to its first; a path has each straight leg of no length left out, and a straight leg back to its start added where it
  stops elsewhere. A path with no legs, an arc of no radius or that ends off its circle, and a conic arc
  whose weight is not above zero or whose pole is on the line through its ends are refused too. An outline of points is
  not supported where the convex parts the kernel cuts it into do not each enclose some area and together make it up;
  no simple outline is known to come to this.
* An outline to be turned that has a point, an arc or a conic arc past the axis, at ρ below 0. Its sides may lie on the
  axis. `revolveCut`, which turns the part of an outline at ρ of 0 or above, refuses an outline with no point at ρ
  above 0.
* A turned conic whose conic has no point off the axis where its gradient is not zero and its mirror image across the
  axis does not pass (`Conic.proper`), such as one centred on the axis, which the surface's polynomial only touches, one
  of no points, or a line given twice; and an ellipsoid whose semi-axes are not perpendicular. Both are surfaces whose
  numbers are not those of a surface of their kind.
* A parallel of a spheroid with skew semi-axes, unequal equatorial radii, or the wrong indication of which radius is
  longer. A parallel of an elliptic cylinder needs perpendicular semi-axes with the longer one first. Either parallel
  can move inward only as far as the smallest radius of curvature, the square of the shorter radius divided by the
  longer. Equal radii and a zero offset are allowed. A plate also needs perpendicular semi-axes with the longer first,
  allowing equality, and its offset must be positive. So do a slope round an ellipse (`Surf.eave`) and a round along one
  (`Surf.bead`), whose rise must be perpendicular to both; the round's ball can be no wider than the ellipse's smallest
  radius of curvature. The refusal is `invalid`, about the surface, even for a part with a box supplied. `boxed` checks
  the surfaces before giving any box, and `shrunk`, `sharply` and `shell` before they move any, since a surface moved
  could become a proper one of another kind.
* The face of a turned conic that reaches its axis, such as a conic arc turned from the axis back to it, is not
  measured. Nor is a turned cubic or a parallel of an elliptic cylinder with no edges on it. The kernel refuses
  such a surface as `unsupported` unless it can exclude it from the boundary in each region where it can matter.
* A block whose corners are in the other order along an axis: `block lo hi` takes the corner with the least coordinates
  first. The refusal is `invalid`, names the axis and is about the two corners.
* An outline drawn up (`extrude`, `extrudePath`), an elliptic cylinder or a quadric whose upper height is below its
  lower one. The refusal is `invalid` and about the two heights.
* Rounds by `rounded` that need one place on a face, where nothing says what is to be there. Across a flat face with
  no room for the ball between two edges alike, it rolls from the face on one side to the face on the other, and
  nothing past the narrow face changes. Such rounds may meet at a corner of a rim. They are refused where the narrow
  face is curved, has a groove along it or something standing on it, goes on past the ends of its edges to other
  rounded ones, as where two ribs cross, or has a notch in one edge; and along an ellipse. A groove, a notch or a face
  that bulges out would do no harm to the round, but the kernel does not tell these cases from those where it would.
  Refused too are a ridge's round and a hollow's that overlap on a face in one call, as on a step lower than the two
  radii, or at a corner where the two edges meet; there `filleted`, first the one and then the other, rolls the second
  ball over the first round where it can. The refusal is `unsupported`. A round wider than the hole whose floor it
  goes round is `invalid`. Two rounds of ridges that overlap otherwise, of different radii or along edges that draw
  together, are not refused: each is made for itself, and they meet in a crease.
* A hull of points that span no solid: fewer than four points, or points all in one plane (`solidly`). `slidHull`
  refuses the points and the points moved when together they span no solid, as when the points lie on one line, or in
  one plane that the move is parallel to; `loft` refuses sections that together span no solid, such as two in one
  plane. The refusal is `invalid`, about the points that the hull was given.
* A recipe that is not shown to have an end: one that the kernel's test of an end (`Solid.bounded`) does not pass.
  The refusal is `unclosed`, about the surfaces of the parts it finds no end for. A part with a box counts as having
  one. Of a part without a box the test reads the sides (`Solid.boundedBy`):
  * the inside of a ball, an ellipsoid, a torus, a quadric that closes, an ellipse turned about an axis, the points
    near a flat elliptical plate, or a surface at a distance from an ellipsoid whose semi-axes span space;
  * the inside of a cone, a cubic cylinder or a turned cubic that half-spaces cut off (`Solid.endsWithin`, whose
    docstring gives the reason for each);
  * a saddle, where half-spaces bound the two coordinates it is drawn over, and its height on its other side;
  * sides that bound the part along the axis of one of them (`Solid.boundedAlong`): a cylinder along it, circular or
    elliptic, or a surface at a distance from an elliptic one, cut both ways along it by half-spaces, by the outside of
    a cone or a quadric about it, or by a turned conic about it; or a cone, a quadric or a turned conic about it that
    keeps the part near its axis where the height along it is bounded, cut both ways by half-spaces across the axis,
    or on one side by itself, as a cone is at its apex and a paraboloid at its tip;
  * two such cylinders along axes that are not parallel;
  * half-spaces, by Fourier–Motzkin elimination, which decides exactly whether they bound a region, so a part of
    planes alone that the test refuses has no end.

  Other surfaces (horns, troughs, eaves, beads), and sides that bound a part only together in other ways, such as a
  paraboloid cut by a plane aslant or a cone that two half-spaces cut off only together, are not read, so a part
  without a box that only they bound is refused although it has an end: so are a double cone between two planes and a
  parabolic cylinder between three planes. A union has an end where
  both its parts do, an intersection where either part does or their sides together give one, and a difference where
  what it takes from does. Half-spaces that no point is in all of have an end, and so does the union of no solids: both
  are measured as nothing. `Brep.make` refuses such a recipe, and so `report`, `unite`, STEP files and each
  operation that reads a recipe's boundary; the parts the kernel builds for itself within an operation are built
  without the test (`Brep.makeUnbounded`). `boxed` gives a part the box of its boundary only where its sides pass the
  test, since the boundary of a part without end can have a small box: the outside of a ball has the ball's. A part
  that does not pass gets no box, so a recipe with it is measured where the rest of the recipe gives it an end, as the
  outside of a ball cut by a block is, and refused otherwise.
* A part of planes without end slid (`slid`), turned whole (`spin`) or turned part of the way (`turn`), as
  `unclosed`, about its planes. A flat part, such as a square, is turned as a solid part is: it sweeps a solid.
* A report whose volume lies outside the bounds computed from its recipe, or whose volume or area is below zero, as
  `contradicted`, where the report is asked for with `checkedReport`. `report` does not compare.
* A STEP file that, read back, is not one of its solid, as `contradicted`. `Step.file` reads each file it writes and
  compares every edge and face with the solid's, to the accuracy that the file states (`Reread.check`): a curve or a
  surface from end to end of what is written of it and not at sample points, that each edge runs along its curve once
  (to and fro within about six times the accuracy along an edge is not seen), that a surface which ends somewhere
  covers its face once (`LeanKernel.Extent`), and that a seam is where the surface is cut open. The lines before the
  entities, with the units and the accuracy, are compared as text (`Reread.wrapped`). The file's description says to
  what accuracy it was checked, as "checked against its solid within 1.E-7", or "not checked:" with what was not decided: so it is for
  rounded plates, the round and the slope along an ellipse, and edges that run to where a surface comes to a point on
  its axis. It compares which holes belong to one face and which hollows to one body too, and leaves that open for
  several loops on a torus that reaches its axis or on a surface turned from a conic that does (`Unrolled.of`). The
  check does a limited amount of work (`Reread.patience`), and what is not decided by then is "not checked". Of the
  check, these steps are proved. Where `Patch.lies` accepts Bézier pieces, the surface of the solid is within the
  accuracy of each of their points, also near an axis where the surface comes to a point (`Patch.lies_on`); for rounded
  plates, ellipses' rounds and offset ellipsoids this is proved of a zero of the surface's polynomial, and not of the
  sheet that it is on (`Patch.lies_spec`). Where `Extent.ahead` accepts an edge, its curve is cut into pieces, and each
  wider than six times the accuracy is at most 8/7 times as long as its chord and does not turn back
  (`Patch.steady_spec`, `Steady.length_le`). The chords of two such pieces, one after the other, are less than 60°
  apart, smaller pieces between them stay together, and the way over these and the next larger one leads along that
  one's chord (`Extent.ahead_spec`). That such a curve, within the accuracy of two surfaces, does not lead back along
  the edge in which they meet is argued in the comments and not proved. Whether a curve comes near a point
  (`Patch.comes_spec`, `Patch.comes_not`), and whether two surfaces meet along one strand near a curve
  (`Patch.crosses_spec`), is proved too. The rest is tested, not proved: the reading of the text, the ends of the
  edges, that an edge runs once (`Extent.once`), that its pieces lead one way where surfaces meet at a slight angle
  (`Extent.oneWay`), the extent of the surfaces, and what belongs to one face or body.
* The STEP file of a freeform body (`Net.Shape.step`, `Loft.Built.step`, and `Loft.step` where what follows below is not shown) that, read back, does not fit together,
  as `contradicted`: a face or an edge that is not the body's, a shell that does not close, or an edge's curve that is
  shown to be off its vertices, off a surface beside it, or away from where the body's edge runs (`Reread.fits`). The
  description of the others says "written, its edges fit within 1.E-7; the surfaces are not compared". That means: each
  curve is within the stated accuracy of the surfaces of both its faces as they are written, from end to end and not at
  sample points (`Upon.lies`). It does not mean that these surfaces are the body's: a spline with another shape
  between its edges has the same description. The stated accuracy is 10⁻⁷, or a thousand-millionth of the size of a body that
  reaches further than 100 from the origin, rounded up to a power of ten. What is not decided is "not checked", as where
  the check comes to the limit of its work (`Reread.patient`): so it is for a bent reducer drilled across. All of this is
  tested, not proved.
  The file of a loft alone, straight or smooth, is compared with the loft (`Reread.lofted`), tilted outlines included.
  Its description then says "checked against the loft whose numbers the kernel holds within 1.E-7". That loft is the one of
  which the volume is told: the numbers of its lines and arcs are enclosures of the given ones, rounded to
  120 bits, and its skin joins equal shares of the pieces that the matching made. Each surface is within the
  stated accuracy of that skin or that flat end from end to end, as are the edges, point for point (`Loft.follows`,
  `Loft.isOn`); the faces cover the skin and the ends once and leave nothing out (`Loft.role`, `Loft.whole`); and each faces
  out. What this does not say: that the outlines are the ones meant, or that the comparison is proved. It is tested. Where it
  is not decided, the description is the one above, and nothing is refused for it. A loft that is joined with other
  solids or cut by them has that one, too.
* No bounds on the volume (`volumeBetween`) of a recipe with a part that is refused, or whose surface is not proper or
  has a number that is not well formed (`Solid.no`), and no picture (`picture`) of it, with the same reason; and no
  picture of a recipe without end.
* No tight bounds on the volume (`volumeWithin`) of a solid for which no box is found that it is shown to lie in, as `undecided`:
  one without an end, and some offsets of ellipses and outlines of splines. Where a fillet
  along an ellipse, or two tori about different lines, are in the recipe, the bounds come together slowly: at the usual number of
  cells they can still be a tenth of the volume apart, or more.

