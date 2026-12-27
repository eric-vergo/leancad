import LeanKernel.Rotations
import LeanKernel.Several

/-!
# Mirrored parts and patterns of copies

In this file we define the features that repeat something: a part with its mirror image, and copies of a part, of a tool
or of a body, along one or two directions or round an axis:

    def plate : Res Solid := feature do return block (vec 0 0 0) (vec 20 10 1)
    def drill : Res Solid := feature do return cylinder (vec 2 2 (-1)) (vec 2 2 2) 1
    def holes : Res Solid := feature do (← plate).cutAlong (← drill) (vec 1 0 0) 4 5 (vec 0 1 0) 3 2
    def whole : Res Solid := feature do (← holes).mirrored ⟨vec 0 0 0, vec 0 1 0, vec 0 0 1, vec 1 0 0⟩

Every copy has a number, which is that of its place and not of its turn: the third along the first direction is `3`, the
third along the first and second along the second is `3-2`. So a copy keeps its number when more are added, or when others are
left out. The faces of the copy `3` that the feature `holes` makes of a tool are `holes.3.wall` and so on. Of a whole part,
the copy `1` is the part itself, with the names it has, and the face `base.top` of another copy is `whole.2.base.top`: the
name of the feature that made it, its number, and the name of the face that it is a copy of.

A copy is placed by a rigid motion or a reflection, which is checked for each. Copies that overlap or touch are joined by the
kernel's union, and copies that are bodies of their own are refused where two overlap.

## Main definitions

* `LeanKernel.Axis`: a line in space, and `LeanKernel.Solid.faceAxis`, that of a round face picked by name.
* `LeanKernel.Solid.edgeAxis`: the line along a straight edge, or the axis of a round one, and `LeanKernel.Solid.edgeFrame`, the frame at
  the centre of a round one.
* `LeanKernel.Pattern`: where copies are.
* `LeanKernel.Pattern.copies`: the copies, each with its number and its frame.
* `LeanKernel.Pattern.copiesFor`: those of a thing that need not be the same all round the direction of the pattern.
* `LeanKernel.Solid.mirrored`, `LeanKernel.Solid.mirroredApart`, `LeanKernel.Bodies.mirrored`: mirror images of a part, joined to it
  or in its place, or as bodies.
* `LeanKernel.Solid.cutCopies`, `LeanKernel.Solid.joinCopies`: a part with copies of a tool cut away, or of a piece added.
* `LeanKernel.Solid.copied`, `LeanKernel.Solid.copiedApart`, `LeanKernel.Bodies.copied`: copies of a whole part, joined or as bodies.
* `LeanKernel.Solid.cutAlong`, `LeanKernel.Solid.cutAround` and those named like them: the same, with the numbers of the pattern as
  arguments.

## Tags

mirror, reflection, pattern, array, copy, name
-/

namespace LeanKernel

/-- The line through `point` along `dir`. Angles about it are right-handed. -/
structure Axis where
  point : P3
  dir : P3
deriving BEq, Repr, Inhabited

namespace Axis

/-- The x axis. -/
def x : Axis := ⟨vec 0 0 0, vec 1 0 0⟩
/-- The y axis. -/
def y : Axis := ⟨vec 0 0 0, vec 0 1 0⟩
/-- The z axis. -/
def z : Axis := ⟨vec 0 0 0, vec 0 0 1⟩

/-- The frame at the point of the axis `a`, with `k` along it. `i` is level, and along x where `k` is upright. -/
def frame (a : Axis) : Res FaceFrame := do
  if a.dir.isZero then refuse .invalid "an axis of no direction: one of its three numbers has to differ from 0" [.point a.dir]
  let k := a.dir.smul (← rootOf "the length of an axis" (a.dir.dot a.dir)).inv
  let level := (vec 0 0 1).cross k
  let i ← if level.isZero then pure (vec 1 0 0) else
    (rootOf "a level direction square to an axis" (level.dot level)).map fun len => level.smul len.inv
  return ⟨a.point, i, k.cross i, k⟩

end Axis

/-- A copy of something: its number in the pattern, and the frame `o`, `i`, `j`, `k` that it is placed by (`Solid.placed`). -/
structure Copy where
  number : String
  o : P3 := vec 0 0 0
  i : P3 := vec 1 0 0
  j : P3 := vec 0 1 0
  k : P3 := vec 0 0 1
  /-- How exact the numbers of the frame are. -/
  mark : Exactness := .exact
  /-- Whether this is the thing itself, where it is. -/
  first : Bool := false
  /-- What is to be said of what it places. -/
  remarks : List String := []
deriving Repr, Inhabited

/-- `c.place s` is the solid `s` where the copy `c` is. The frame has to be one that keeps every length. -/
def Copy.place (c : Copy) (s : Solid) : Res Solid := do
  if c.first then return s
  if c.i.dot c.i != 1 then refuse .invalid s!"the copy {c.number} would have another size" [.point c.i]
  return ((← s.placed c.o c.i c.j c.k).withMark c.mark).withRemarks c.remarks

/-- Where copies are. The first of them is the thing itself. -/
inductive Pattern where
  /-- `count` copies along `dir`, each at `distance` from the one before, and of that row `count2` along `dir2`, each at
  `distance2` from the one before. The length of a direction does not matter. A distance below zero goes the other way. -/
  | along (dir : P3) (distance : Surd) (count : Nat) (dir2 : P3 := vec 0 1 0) (distance2 : Surd := 1) (count2 : Nat := 1)
  /-- `count` copies turned about `axis`, each by `angle`, in degrees, from the one before. Where it is not given, they share a
  whole turn evenly. An angle whose cosine and sine square roots do not give is rounded and marked so (`Angle.ofDegrees`). -/
  | around (axis : Axis) (count : Nat) (angle : Rat := 360 / count)
  /-- The thing and its mirror image at `plane`. -/
  | mirror (plane : FaceFrame)
  /-- The thing and five more of it, turned about `centre` by whole turns of the axes. A direction along one axis goes to each of the
  six directions of the axes once, whichever of them it is. -/
  | sixWays (centre : P3 := vec 0 0 0)
  /-- The thing turned about `centre` by the rotations of a tetrahedron, a cube or a dodecahedron. Without `dir` there is a copy for each
  rotation: 12, 24 or 60. With `dir` there is one for each direction that the rotations take `dir` to, for a thing that is the same all round
  `dir` as far as the group goes, as a cylinder along `dir` is: 12 of them for the direction of a face of the dodecahedron. Of a thing that its
  recipe does not show to be so, all copies are made (`Pattern.copiesFor`). -/
  | turns (group : RotationGroup) (dir : Option P3 := none) (centre : P3 := vec 0 0 0)
deriving Repr, Inhabited

namespace Pattern

/-- The step of `distance` along `dir`, where `count` copies need one. -/
def step (dir : P3) (distance : Surd) (count : Nat) : Res P3 := do
  if count = 0 then refuse .invalid "a pattern of no copies: the count is 1 or more"
  if count = 1 then return vec 0 0 0
  if dir.isZero then refuse .invalid "a pattern along no direction: one of its three numbers has to differ from 0" [.point dir]
  if distance.isZero then refuse .invalid "a pattern whose copies are at the distance 0, so all in one place" [.number distance]
  return dir.smul (distance / (← rootOf "the length of a pattern's direction" (dir.dot dir)))

/-- The frame of the turn by `t` about `axis`, whose direction is not zero. -/
def turn (axis : Axis) (t : Angle) (number : String) : Res Copy := do
  let a := axis.dir
  let a2 := a.dot a
  let s ← if t.sin.isZero then pure 0 else (rootOf "the length of an axis" a2).map (t.sin / ·)
  -- What is along the axis stays, and what is across it turns.
  let to := fun (v : P3) => v.smul t.cos + (a.cross v).smul s + a.smul (a.dot v * (1 - t.cos) / a2)
  return { number, o := axis.point - to axis.point, i := to (vec 1 0 0), j := to (vec 0 1 0), k := to (vec 0 0 1), mark := t.mark }

/-- The frame of the reflection at the plane through `p` square to `n`, which is not zero. -/
def reflection (p n : P3) (number : String) : Copy :=
  let n2 := n.dot n
  let to := fun (v : P3) => v - n.smul (2 * n.dot v / n2)
  { number, o := n.smul (2 * n.dot p / n2), i := to (vec 1 0 0), j := to (vec 0 1 0), k := to (vec 0 0 1) }

/-- The frame of the turn about `centre` that takes the x axis along `i` and the y axis along `j`, two of the six directions of the
axes that are square to each other. -/
def axesTo (centre i j : P3) (number : String) : Copy :=
  let k := i.cross j
  { number, i, j, k, o := centre - (i.smul centre.x + j.smul centre.y + k.smul centre.z) }

/-- The copies of the pattern `p`, in the order of their numbers. No two are in one place. -/
def copies : Pattern → Res (List Copy)
  | along dir distance count dir2 distance2 count2 => do
    let d ← step dir distance count
    let e ← step dir2 distance2 count2
    if count > 1 && count2 > 1 && (d.cross e).isZero then
      refuse .invalid s!"a pattern whose two directions {dir} and {dir2} are along one line" [.point dir, .point dir2]
    return (List.range count2).flatMap fun (m : Nat) => (List.range count).map fun (n : Nat) =>
      { number := if m = 0 then s!"{n + 1}" else s!"{n + 1}-{m + 1}", first := m = 0 && n = 0
        o := d.smul (.ofRat n) + e.smul (.ofRat m) }
  | around axis count angle => do
    if count = 0 then refuse .invalid "a pattern of no copies: the count is 1 or more"
    if count > 1 && axis.dir.isZero then
      refuse .invalid "a pattern about an axis of no direction: one of its three numbers has to differ from 0" [.point axis.dir]
    (List.range count).mapM fun (n : Nat) => do
      let a := angle * n
      let number := s!"{n + 1}"
      if n = 0 then return { number, first := true }
      if (a / 360).den = 1 then
        refuse .invalid s!"the copy {number}, turned by {Flat.showRat a}°, is where the first is: give a smaller count or another angle"
      turn axis (Angle.ofDegrees a) number
  | mirror plane => do
    if plane.k.isZero then refuse .invalid "a mirror whose plane has no normal" [.point plane.k]
    return [{ number := "1", first := true }, reflection plane.o plane.k "2"]
  | sixWays centre =>
    -- The turns about the diagonal of x, y and z, and each of them after the half turn that takes z to -z, x to -y and y to -x.
    return [{ number := "1", first := true }, axesTo centre (vec 0 1 0) (vec 0 0 1) "2", axesTo centre (vec 0 0 1) (vec 1 0 0) "3",
      axesTo centre (vec 0 (-1) 0) (vec (-1) 0 0) "4", axesTo centre (vec (-1) 0 0) (vec 0 0 (-1)) "5",
      axesTo centre (vec 0 0 (-1)) (vec 0 (-1) 0) "6"]
  | turns group dir centre => do
    if dir.any (·.isZero) then refuse .invalid "a pattern about no direction: one of its three numbers has to differ from 0"
    let l : List Rotation := match dir with
      | none => group.all
      | some v => (group.toEach v).map (·.1)
    return l.zipIdx.map fun (g, n) =>
      { number := s!"{n + 1}", first := n = 0, o := centre - g.on centre, i := g.i, j := g.j, k := g.k }

/-- The copies `l` but for those whose numbers are in `without`. Where places have several copies, `3`, `3-2` and so on, the number of a place
stands for all of them. -/
def left (l : List Copy) (without : List String) (places : Bool := false) : Res (List Copy) := do
  let means := fun (t : String) (c : Copy) => c.number == t || places && c.number.startsWith s!"{t}-"
  if let some t := without.find? fun t => !l.any (means t) then
    let last := (l.getLast?.map (·.number)).getD ""
    refuse .invalid <| s!"there is no copy {t} to leave out: the copies are 1 to {last}" ++
      if places then ", several in each place: 1, 1-2 and so on in the first" else ""
  let l := l.filter fun c => !without.any (means · c)
  if l.isEmpty then refuse .invalid "a pattern with every copy left out"
  return l

/-- Whether `s` and `t` are shown to have the same points inside, with the same way out. For the kinds named here `Surf.same` is proved to show
it, and a surface of another kind has to be written with the same numbers. -/
def _root_.LeanKernel.Surf.alike (s t : Surf) : Bool :=
  match s with
  | .plane .. | .sphere .. | .cyl .. | .cone .. | .torus .. | .tube .. => s.same t == some false
  | _ => s = t

/-- `s.joined any out` is the parts that the recipe `s`, or its outside where `out` is true, is written as a union of, where `any` is true, or else
as an intersection of. Each part has whether its outside is meant. What is written in no such way is one part. -/
def _root_.LeanKernel.Solid.joined (any out : Bool) : Solid → List (Bool × Solid)
  | .union a b => if any == out then [(out, .union a b)] else a.joined any out ++ b.joined any out
  | .inter a b => if any == out then a.joined any out ++ b.joined any out else [(out, .inter a b)]
  | .diff a b => if any == out then a.joined any out ++ b.joined any !out else [(out, .diff a b)]
  | .prim sides box => if any == out then sides.map fun s => (out, .prim [s] none) else [(out, .prim sides box)]
  | .refused e => [(out, .refused e)]
  | .note _ s => s.joined any out

/-- Whether two recipes, or their outsides, are the same but for the order, the repetition and the nesting of the parts of a union or an
intersection, and for how a surface is written (`Surf.alike`). What is left when the number of steps runs out is not shown to be the same. -/
def alike : Nat → Bool × Solid → Bool × Solid → Bool
  | 0, _, _ => false
  | n + 1, (out, a), (out', b) => match a, b with
    | .prim [(s, flip)] _, .prim [(t, flip')] _ => s.alike t && (flip != out) == (flip' != out')
    | .prim [_] _, _ => false
    | a, b =>
      let any := match a with | .union .. => !out | _ => out
      let l := a.joined any out
      let m := b.joined any out'
      -- Each part of the one is one of the other. A part that was found once is not compared again.
      match l.mapM fun x => m.findIdx? (alike n x) with
      | none => false
      | some found => m.zipIdx.all fun (y, i) => found.contains i || l.any (alike n · y)

/-- Whether the recipe of `thing` shows that the rotation `g` about `centre` takes it to itself: the turned recipe is the same one (`alike`). -/
def keeps (thing : Solid) (g : Rotation) (centre : P3) : Bool :=
  match thing.bare.placed (centre - g.on centre) g.i g.j g.k with
  | .error _ => false
  | .ok turned => alike (thing.surfsOf.length + 1) (false, turned) (false, thing.bare)

/-- The copies of `thing` in the pattern `p`, but for those whose numbers are in `without`. They are those of `copies`, except for a pattern of
rotations with a direction (`Pattern.turns`) and a thing that is not shown to be the same after the turns about that direction. Then the place
`3` has the copies `3`, `3-2`, `3-3` and so on, one for each of these turns that is not shown to give an earlier copy again, and a remark says
so. In `without`, `3-2` is that one copy, and `3` the whole place. -/
def copiesFor (p : Pattern) (thing : Solid) (without : List String) : Res (List Copy) := do
  let l ← p.copies
  let .turns group (some dir) centre := p | left l without
  let about := group.about dir
  let own := about.filter (keeps thing · centre)
  -- A turn that is one of the thing's own after an earlier one gives that copy again.
  let turns := (about.zipIdx.filter fun (h, n) => !(.one :: about.take n).any fun (k : Rotation) => own.any fun t =>
    k.after t = h).map (·.1)
  if turns.isEmpty then left l without else
    let remark := s!"the recipe of what is copied does not show that it is the same after each turn about {dir} that the pattern has, " ++
      s!"so there are {turns.length + 1} copies in each place"
    left (places := true) (without := without) <| l.flatMap fun c => { c with remarks := [remark] } :: turns.zipIdx.map fun (h, n) =>
      let g := (⟨c.i, c.j, c.k⟩ : Rotation).after h
      { number := s!"{c.number}-{n + 2}", o := centre - g.on centre, i := g.i, j := g.j, k := g.k, remarks := [remark] }

end Pattern

namespace Solid

/-- `s.faceAxis pick` is the axis of the one face of `s` that `pick` picks, which is round: that of a cylinder, a cone, a ring or
another surface of revolution. -/
def faceAxis (s : Solid) (pick : FacePick) : Res Axis := Res.asked "faceAxis" "an axis on a face" do
  let b ← Brep.make s
  let [f] ← b.pickFaces s [pick] | refuse .invalid "one face has to be picked"
  match b.shown[f]? with
  | some (.cyl c a _) | some (.cone c a _) | some (.torus c a _ _) | some (.quad c a ..) | some (.spun c a _) | some (.lathe c a ..) =>
    return ⟨c, a⟩
  | some t => refuse .invalid s!"the face is on {t.told}, which has no axis" [.surf t]
  | none => refuse .invalid "one face has to be picked"

/-- `s.edgeAxis pick` is the line along the one straight edge of `s` that `pick` picks, or the axis of a round one. With `n` and `m` pointing
out of the solid at the first and the second face that `pick` names, a straight edge runs along `n × m`, and a round one turns
that way about its axis. So the direction does not change when the part is made in another way. -/
def edgeAxis (s : Solid) (pick : EdgePick) : Res Axis := Res.asked "edgeAxis" "an axis along an edge" do
  let b ← Brep.make s
  let [k] ← b.pickEdges s [pick] | refuse .invalid "one edge has to be picked"
  let some e := b.edges[k]? | refuse .invalid "one edge has to be picked"
  let p := e.mark
  let names : List (List String) := (b.edgeNames s)[k]?.getD []
  let first := match pick with | .edge a .. | .around a _ => a
  -- the normal at the place `i` among the faces of the edge
  let normal := fun (i : Nat) => show Option P3 from do
    let u ← e.uses[i]?
    let n := (← b.surfs[u.surf]?).grad p
    return if u.out then n else -n
  let along : Option P3 := do
    let i ← names.findIdx? fun (l : List String) => l.contains first
    return (← normal i).cross (← normal (if i = 0 then 1 else 0))
  let some d := along | refuse .invalid "the edge has no two faces that tell its direction" [.point p]
  if d.isZero then refuse .invalid "the two faces of the edge run on smoothly there, so they tell no direction of it" [.point p]
  match e.curve with
  | .line q v => return ⟨q, if (v.dot d).sign < 0 then -v else v⟩
  | .circle c a .. => return ⟨c, if (a.dot ((p - c).cross d)).sign < 0 then -a else a⟩
  | _ => refuse .invalid "the edge is neither straight nor a circle, so it has no axis" [.point p]

/-- `s.edgeFrame pick` is the frame at the one round edge of `s` that `pick` picks: the centre `o` of its circle, and `k` along its axis. Where
one of its two faces is flat, `k` points out of the solid there, and else as `Solid.edgeAxis` has it. `i` is level, as for a face. -/
def edgeFrame (s : Solid) (pick : EdgePick) : Res FaceFrame := Res.asked "edgeFrame" "a frame at a round edge" do
  let b ← Brep.make s
  let [n] ← b.pickEdges s [pick] | refuse .invalid "one edge has to be picked"
  let some e := b.edges[n]? | refuse .invalid "one edge has to be picked"
  let .circle c a .. := e.curve | refuse .invalid "the edge is no circle" [.point e.mark]
  let flat : Option P3 := e.uses.findSome? fun (u : Use) => match b.surfs[u.surf]? with
    | some (Surf.plane n _) => some (if u.out then n else -n)
    | _ => none
  let up ← match flat with
    | some n => pure (if (a.dot n).sign < 0 then -a else a)
    | none => return ← (← s.edgeAxis pick).frame
  Axis.frame ⟨c, up⟩

/-- `s.numberedBy f number tool` is the recipe `s` for the copy `number` that the feature `f` makes of it. The name of each surface has the
feature and the number in front: `f.3.base.top`. Names of `f` itself, and where `s` is a tool that one feature made, those of that
feature, have them in its place: `f.3.wall`. -/
def numberedBy (s : Solid) (f number : String) (tool : Bool) : Solid :=
  let s := s.called f
  let feature := fun (t : String) => String.ofList (t.toList.takeWhile (· != '.'))
  let one := match (s.tags.map feature).eraseDups with
    | [g] => if tool then g else f
    | _ => f
  let name := fun (t : String) =>
    if isQualified t && (feature t == f || feature t == one) then s!"{f}.{number}" ++ String.ofList (t.toList.dropWhile (· != '.'))
    else s!"{f}.{number}.{t}"
  s.renoted fun n => { n with sides := n.sides.map fun (t, l) => (t, l.map name) }

/-- The copies `l` of a tool or a piece `s` that the feature `f` makes. -/
def toolCopies (s : Solid) (l : List Copy) (f : String) : Res (List Solid) :=
  l.mapM fun c => c.place (s.numberedBy f c.number true)

/-- The copies `l` of a part `s` that the feature `f` makes. The first is `s` with the names it has. -/
def partCopies (s : Solid) (l : List Copy) (f : String) : Res (List Solid) :=
  l.mapM fun c => c.place (if c.first then s else s.numberedBy f c.number false)

/-- `s.cutCopies tool p` is `s` with the copies of `tool` in the pattern `p` cut away, but for those whose numbers are in `without`. -/
def cutCopies (s tool : Solid) (p : Pattern) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid := Res.during "cutCopies" do
  return cuts s (← tool.toolCopies (← p.copiesFor tool without) name)

/-- `s.joinCopies piece p` is `s` joined to the copies of `piece` in the pattern `p`, but for those whose numbers are in `without`. -/
def joinCopies (s piece : Solid) (p : Pattern) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid := Res.during "joinCopies" do
  return (← piece.toolCopies (← p.copiesFor piece without) name).foldl (· ∪ ·) s

/-- `s.copied p` is the copies of `s` in the pattern `p` joined to one part, but for those whose numbers are in `without`. -/
protected def copied (s : Solid) (p : Pattern) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid := Res.during "copied" do
  match ← s.partCopies (← p.copiesFor s without) name with
  | [] => refuse .invalid "a pattern with every copy left out"
  | a :: l => return l.foldl (· ∪ ·) a

/-- `s.mirrored plane` is the part `s` joined to its mirror image at `plane`. Without `keep` it is the image alone, whose faces have
the names that they have in `s`. -/
protected def mirrored (s : Solid) (plane : FaceFrame) (keep : Bool := true)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid := Res.during "mirrored" do
  if keep then s.copied (.mirror plane) [] name else
    match ← (Pattern.mirror plane).copies with
    | [_, c] => c.place s
    | _ => refuse .invalid "a mirror has two copies"

end Solid

namespace Bodies

/-- `apart l` is the bodies of `l`, and is refused where two of them overlap, that is where some volume is in both, and one of the two
is new, as its flag says. Bodies that touch pass; at an angle that is rounded they can overlap by as much as that is off, and are
refused. What shows that two bodies do not overlap can be other than exact: the boundary of what they have in common, or, where their boxes
do not overlap, the bodies themselves, unless these are rounded only and far apart (`Body.boxMark`). Then the two are marked as no more
exact than that. `remarks` is what a pattern says of its copies (`Copy.remarks`): that it made several in a place. -/
def apart (l : List (Body × Bool)) (remarks : List String := []) : Res (List Body) := do
  let help := match remarks with
    | [] => "join them to one part, or give them more room"
    | remark :: _ => s!"{remark}. Name in `without` those that are too many, as 1-2 for the second in the first place, or join them to one part"
  let boxed := l.map fun (x, new) => (x, new, x.solid.extent)
  let near : Option Box → Option Box → Bool := fun a b => match a, b with
    | some a, some b => (a.meet b).any fun c => c.lo.1 < c.hi.1 && c.lo.2.1 < c.hi.2.1 && c.lo.2.2 < c.hi.2.2
    | _, _ => true
  let pairs := (Brep.pairs boxed).filter fun ((_, m, _), (_, n, _)) => m || n
  let look := fun (x y : Body) => show Res (Bool × Exactness) from do
    let both := Body.of "" (x.solid ∩ y.solid)
    return (← both.isEmpty, (← both.boundary.get).exactness)
  let tried := pairs.map fun ((x, _, a), (y, _, b)) =>
    (x.name, y.name, if near a b then Task.spawn fun _ => look x y else Task.pure (.ok (true, x.boxMark y.solid)))
  let marks ← tried.mapM fun (x, y, t) => match t.get with
    | .ok (true, m) => pure (x, y, m)
    | .ok (false, m) => refuse .invalid <| match m with
      | .exact => s!"the bodies {x} and {y} overlap: {help}"
      | m => s!"the bodies {x} and {y} overlap, or touch, which numbers that are {m} do not tell apart: " ++ help
    | .error e => throwThe Refusal (e.reworded (s!"whether the bodies {x} and {y} overlap is not decided: {·}"))
  return l.map fun (x, _) =>
    x.marked (marks.foldl (fun m (a, b, n) => if x.name == a || x.name == b then m.min n else m) .exact)

/-- `b.copied p only` is `b` with the copies in the pattern `p` of the bodies that `only` names, or of all of them where it names none, as
bodies of their own, but for those whose numbers are in `without`. The body `b` stays as it is, as the first copy, and the copy `3` of
it by the feature `f` is `b.f.3`, after it. Where that name is taken the copy gets a suffix
like `b.f.3_` (`Bodies.issued`). -/
def copied (b : Bodies) (p : Pattern) (only : List String := []) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "copied" do
  b.refuseUnknown only
  let copies ← p.copiesFor (.unions ((b.list.filter fun x => only.isEmpty || only.contains x.name).map (·.solid))) without
  let l ← b.list.mapM fun x => do
    if !only.isEmpty && !only.contains x.name then return [(x, false)]
    let under := if x.name.isEmpty then name else s!"{x.name}.{name}"
    copies.mapM fun c => do
      if c.first && !x.name.isEmpty then return (x, false)
      let s := if c.first then x.solid else x.solid.numberedBy name c.number false
      return (.of s!"{under}.{c.number}" (← c.place s), true)
  return ⟨← apart (distinguish b.names l.flatten) (copies.flatMap (·.remarks))⟩

/-- `b.mirrored plane only` is `b` with the mirror images at `plane` of the bodies that `only` names, or of all of them where it names
none, as bodies of their own: that of the body `b` by the feature `f` is `b.f.2`. Without `keep` each image takes the place and the name
of its body. -/
def mirrored (b : Bodies) (plane : FaceFrame) (only : List String := []) (keep : Bool := true)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "mirrored" do
  if keep then b.copied (.mirror plane) only [] name else
    b.onEach (if only.isEmpty then b.names else only) (·.mirrored plane false name)

end Bodies

/-- `s.copiedApart p` is the copies of `s` in the pattern `p` as bodies of their own, `f.1`, `f.2` and so on by the feature `f`, but for
those whose numbers are in `without`. -/
def Solid.copiedApart (s : Solid) (p : Pattern) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
  (Bodies.mk [.of "" s]).copied p [] without name

/-- `s.mirroredApart plane` is the part `s` and its mirror image at `plane` as two bodies, `f.1` and `f.2` by the feature `f`. -/
def Solid.mirroredApart (s : Solid) (plane : FaceFrame)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
  s.copiedApart (.mirror plane) [] name

/-! ### With the numbers of the pattern as arguments -/

namespace Solid

/-- `s.cutAlong tool dir distance count` is `s` with copies of `tool` along one or two directions cut away (`Pattern.along`). -/
def cutAlong (s tool : Solid) (dir : P3) (distance : Surd) (count : Nat) (dir2 : P3 := vec 0 1 0) (distance2 : Surd := 1)
    (count2 : Nat := 1) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid :=
  s.cutCopies tool (.along dir distance count dir2 distance2 count2) without name

/-- `s.cutAround tool axis count` is `s` with copies of `tool` round an axis cut away (`Pattern.around`). -/
def cutAround (s tool : Solid) (axis : Axis) (count : Nat) (angle : Rat := 360 / count) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid :=
  s.cutCopies tool (.around axis count angle) without name

/-- `s.joinAlong piece dir distance count` is `s` joined to copies of `piece` along one or two directions (`Pattern.along`). -/
def joinAlong (s piece : Solid) (dir : P3) (distance : Surd) (count : Nat) (dir2 : P3 := vec 0 1 0) (distance2 : Surd := 1)
    (count2 : Nat := 1) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid :=
  s.joinCopies piece (.along dir distance count dir2 distance2 count2) without name

/-- `s.joinAround piece axis count` is `s` joined to copies of `piece` round an axis (`Pattern.around`). -/
def joinAround (s piece : Solid) (axis : Axis) (count : Nat) (angle : Rat := 360 / count) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid :=
  s.joinCopies piece (.around axis count angle) without name

/-- `s.copiedAlong dir distance count` is copies of `s` along one or two directions, joined to one part (`Pattern.along`). -/
def copiedAlong (s : Solid) (dir : P3) (distance : Surd) (count : Nat) (dir2 : P3 := vec 0 1 0) (distance2 : Surd := 1)
    (count2 : Nat := 1) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid :=
  s.copied (.along dir distance count dir2 distance2 count2) without name

/-- `s.copiedAround axis count` is copies of `s` round an axis, joined to one part (`Pattern.around`). -/
def copiedAround (s : Solid) (axis : Axis) (count : Nat) (angle : Rat := 360 / count) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid :=
  s.copied (.around axis count angle) without name

/-- `s.apartAlong dir distance count` is copies of `s` along one or two directions, as bodies of their own (`Pattern.along`). -/
def apartAlong (s : Solid) (dir : P3) (distance : Surd) (count : Nat) (dir2 : P3 := vec 0 1 0) (distance2 : Surd := 1)
    (count2 : Nat := 1) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
  s.copiedApart (.along dir distance count dir2 distance2 count2) without name

/-- `s.apartAround axis count` is copies of `s` round an axis, as bodies of their own (`Pattern.around`). -/
def apartAround (s : Solid) (axis : Axis) (count : Nat) (angle : Rat := 360 / count) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
  s.copiedApart (.around axis count angle) without name

end Solid

namespace Bodies

/-- `b.copiedAlong dir distance count` is `b` with copies of the bodies that `only` names along one or two directions
(`Pattern.along`). -/
def copiedAlong (b : Bodies) (dir : P3) (distance : Surd) (count : Nat) (dir2 : P3 := vec 0 1 0) (distance2 : Surd := 1)
    (count2 : Nat := 1) (only : List String := []) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
  b.copied (.along dir distance count dir2 distance2 count2) only without name

/-- `b.copiedAround axis count only` is `b` with copies of the bodies that `only` names round an axis (`Pattern.around`). -/
def copiedAround (b : Bodies) (axis : Axis) (count : Nat) (angle : Rat := 360 / count)
    (only : List String := []) (without : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
  b.copied (.around axis count angle) only without name

end Bodies
end LeanKernel
