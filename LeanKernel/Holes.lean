import LeanKernel.Planes
import LeanKernel.Joining

/-!
# Holes drilled into a face

In this file we define round holes, straight or with a widened mouth, at places on a flat face:

    def drilled : Res Solid := feature do (← base).drilledOn (.face "base.top") [(1, 1), (3, 1)] (.through 1)
    def screwed : Res Solid := feature do
      (← drilled).drilledOn (.face "base.top") [(2, 1)] (.blind (1 / 2) 1 (head := .countersink 1))

A place is a point `(x, y)` of the plane of the face, as `Solid.faceFrame` lays it out: measured from the point of the plane
nearest to the origin. For the top of a block these are the x and y of space. A hole goes in square to the face, against its
normal. The sizes are diameters, as on a drill.

The holes have numbers in the order of their places, and the wall of the second is `drilled.2.wall`. The bottom of a blind one is
`drilled.2.floor`, and what the widened mouth makes is `drilled.2.head`, with the ledge `drilled.2.seat` of a counterbore.

## Main definitions

* `LeanKernel.HoleHead`: how the mouth of a hole is widened.
* `LeanKernel.Hole`: a hole, `Hole.through` or `Hole.blind`.
* `LeanKernel.Solid.drilled`: holes at places of a plane.
* `LeanKernel.Solid.drilledOn`: holes at places of a face.
* `LeanKernel.Bodies.drilled`, `LeanKernel.Bodies.drilledOn`: the same in a part of several bodies.

## Tags

hole, drill, counterbore, countersink, face
-/

namespace LeanKernel

open Solid (P2)

/-- How wide a countersink opens: `depth` is how much deeper it gets for each unit that its radius gets less. It is written
as the angle between its two sides, in degrees: `90`, `82`, `118`. -/
structure Opening where
  depth : Surd
  /-- How exact `depth` is. -/
  mark : Exactness := .exact
deriving BEq, Repr, Inhabited

/-- `Opening.degrees a` is the opening whose sides are at the angle `a`, in degrees. An angle that is not above 0 and below 180 gives one
of the depth 0, which no hole takes. -/
def Opening.degrees (a : Rat) : Opening :=
  if a ≤ 0 || a ≥ 180 then ⟨0, .exact⟩ else
    let t := Angle.ofDegrees (a / 2)
    ⟨t.cos / t.sin, t.mark⟩

instance (n : Nat) : OfNat Opening n := ⟨.degrees n⟩
instance : OfNat Opening 90 := ⟨⟨1, .exact⟩⟩
instance : OfScientific Opening := ⟨fun m s e => .degrees (OfScientific.ofScientific m s e)⟩
instance : Coe Rat Opening := ⟨Opening.degrees⟩

/-- How the mouth of a hole is widened. -/
inductive HoleHead where
  /-- Not at all. -/
  | plain
  /-- To a wider hole of the diameter `diameter`, `depth` deep. -/
  | counterbore (diameter depth : Surd)
  /-- To a cone, which has the diameter `diameter` at the face and the angle `angle` between its sides. -/
  | countersink (diameter : Surd) (angle : Opening := 90)
deriving BEq, Repr, Inhabited

/-- A round hole: its diameter, its depth from the face, which is `none` where it goes right through, and its head. -/
structure Hole where
  diameter : Surd
  depth : Option Surd := none
  head : HoleHead := .plain
deriving BEq, Repr, Inhabited

namespace Hole

/-- A hole that goes right through all that is behind the face. -/
def through (diameter : Surd) (head : HoleHead := .plain) : Hole := { diameter, head }

/-- A hole with a flat bottom, `depth` below the face. -/
def blind (diameter depth : Surd) (head : HoleHead := .plain) : Hole := { diameter, depth := some depth, head }

/-- `h.check` refuses a hole whose sizes do not fit together. -/
def check (h : Hole) : Res Unit := do
  if h.diameter.sign ≤ 0 then refuse .invalid s!"a hole of the diameter {h.diameter}, which has to be above 0" [.number h.diameter]
  if let some t := h.depth then
    if t.sign ≤ 0 then refuse .invalid s!"a hole of the depth {t}, which has to be above 0" [.number t]
  let wide := fun (what : String) (d : Surd) => do
    if !h.diameter.lt d then
      refuse .invalid s!"a {what} of the diameter {d} on a hole of the diameter {h.diameter}: it has to be the wider of the two"
        [.number d, .number h.diameter]
  let deep := fun (what : String) (t : Surd) => do
    if let some all := h.depth then
      if !t.lt all then
        refuse .invalid s!"a {what} that is {t} deep in a hole that is {all} deep: it has to end above the bottom" [.number t, .number all]
  match h.head with
  | .plain => return ()
  | .counterbore d t =>
    wide "counterbore" d
    if t.sign ≤ 0 then refuse .invalid s!"a counterbore of the depth {t}, which has to be above 0" [.number t]
    deep "counterbore" t
  | .countersink d a =>
    wide "countersink" d
    if a.depth.sign ≤ 0 then refuse .invalid "a countersink whose angle is not above 0° and below 180°"
    deep "countersink" ((d - h.diameter) / 2 * a.depth)

/-- `h.tool f p` is what the hole `h` takes away at the place `p` of the plane `f`: everything in it from the plane down, against
the normal. -/
def tool (h : Hole) (f : FaceFrame) (p : P2) : Solid :=
  let c := f.point p
  let half := fun (d : Surd) => d / 2
  let down := fun (t : Surd) => c - f.k.smul t
  let r := half h.diameter
  let shaft := match h.depth with
    | some t => (Solid.cylinder c (down t) r).withSides
        [(.cyl c (-f.k) (r * r), ["wall"]), (.plane (-f.k) (-(f.k.dot (down t))), ["floor"])]
    | none => (Solid.prim [(.cyl c (-f.k) (r * r), false), (.plane f.k (f.k.dot c), false)] none).withSides
        [(.cyl c (-f.k) (r * r), ["wall"])]
  match h.head with
  | .plain => shaft
  | .counterbore d t =>
    let r := half d
    shaft ∪ (Solid.cylinder c (down t) r).withSides
      [(.cyl c (-f.k) (r * r), ["head"]), (.plane (-f.k) (-(f.k.dot (down t))), ["seat"])]
  | .countersink d a =>
    shaft ∪ ((Solid.frustum c (down ((half d - r) * a.depth)) (half d) r).withMark a.mark).tagged "head"

/-- `h.tools f places flip` is what the hole `h` takes away at each of the places `places` of the plane `f`, numbered, going in against its
normal from the plane on, or along the normal with `flip`. It is refused where two places are the same. -/
def tools (h : Hole) (f : FaceFrame) (places : List P2) (flip : Bool := false) : Res (List Solid) := do
  h.check
  f.check
  let f := if flip then { f with k := -f.k } else f
  if places.isEmpty then refuse .invalid "no place is given for it"
  for (p, i) in places.zipIdx do
    if (places.take i).any fun q => q.1 == p.1 && q.2 == p.2 then
      refuse .invalid s!"the place ({p.1}, {p.2}) is given twice" [.point (f.point p)]
  return Solid.numbered (places.map (h.tool f))

end Hole

namespace Solid

/-- `s.drilled f places h` is the solid `s` with the hole `h` at each of the places `places` of the plane `f`, going in against its
normal from the plane on, or along the normal with `flip`. It is refused where two places are the same, where a hole meets
nothing of `s`, and where the holes would leave nothing of it. -/
protected def drilled (s : Solid) (f : FaceFrame) (places : List P2) (h : Hole) (flip : Bool := false) : Res Solid :=
    Res.asked "drilled" "a hole" do
  let tools ← h.tools f places flip
  let body := Body.of "" s
  for (p, t) in places.zip tools do
    match (← body.lies t).1 with
    | .through => pure ()
    | .clear =>
      refuse .invalid s!"at ({p.1}, {p.2}) there is nothing of the part on the side that the hole goes to" [.point (f.point p)]
    | .within => refuse .invalid s!"nothing would be left of the part: the hole at ({p.1}, {p.2}) takes all of it" [.point (f.point p)]
  let rest := cuts s tools
  if tools.length > 1 then
    if ← (Body.of "" rest).isEmpty then refuse .invalid "nothing would be left of the part: the holes together take all of it"
  return rest

/-- `s.drilledOn face places h` is the solid `s` with the hole `h` at each of the places `places` of its flat face `face`, in the
coordinates of `Solid.faceFrame`. A place may lie in the plane of the face beside it: the hole then goes through whatever of `s` is below
the plane there. It is no more exact than the boundary that the frame is read from. -/
protected def drilledOn (s : Solid) (face : FacePick) (places : List P2) (h : Hole) : Res Solid := do
  let (f, mark) ← s.faceFrameTold face
  return (← s.drilled f places h).withMark mark

end Solid

namespace Bodies

/-- `b.cutByEach tools only` is `b` with each solid of `tools` cut away from the bodies that `only` names, or from all of them where it names
none, one after the other (`Bodies.cutBy`). Each has to meet a body. -/
def cutByEach (b : Bodies) (tools : List Solid) (only : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
  tools.foldlM (fun b t => b.cutBy t only name) b

/-- `b.drilled f places h` is `b` with the hole `h` at each of the places `places` of the plane `f`, going in against its normal from the plane
on, or along the normal with `flip`. The bodies that `only` names get them, or all of them where it names none. A body that no hole
meets stays as it is. It is refused where a hole meets none of them, and where nothing of a body would be left. -/
protected def drilled (b : Bodies) (f : FaceFrame) (places : List Solid.P2) (h : Hole) (flip : Bool := false) (only : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.asked "drilled" "a hole" do
  b.cutByEach (← h.tools f places flip) only name

/-- `b.faceFrameTold face only` is the frame of the flat face `face` of the bodies that `only` names, or of all of them where it names none, with
how exact its numbers are. A face that a split cut in two lies on several bodies, in one plane. It is refused where the bodies have
faces of that name in several planes. -/
def faceFrameTold (b : Bodies) (face : FacePick) (only : List String := []) : Res (FaceFrame × Exactness) := do
  b.refuseUnknown only
  let asked := b.list.filter fun x => x.shown.isNone && (only.isEmpty || only.contains x.name)
  let tried := (asked.map fun x => Task.spawn fun _ => x.solid.faceFrameTold face).map Task.get
  match tried.filterMap Except.toOption, tried with
  | (f, m) :: rest, _ =>
    if rest.any fun (g, _) => !(f.k - g.k).isZero || !(f.o - g.o).isZero then
      refuse .invalid "the bodies have faces of that name in several planes: pick the body that has the holes"
    return (f, rest.foldl (fun m (_, n) => m.min n) m)
  | [], .error why :: _ => throwThe Refusal why
  | [], _ => refuse .invalid "no body has that face"

/-- `b.drilledOn face places h` is `b` with the hole `h` at each of the places `places` of the flat face `face` of its bodies, in the
coordinates of `Solid.faceFrame`. The bodies that `only` names get them, or all of them where it names none. The holes are no more exact
than the boundaries that the frame is read from. -/
protected def drilledOn (b : Bodies) (face : FacePick) (places : List Solid.P2) (h : Hole) (only : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.asked "drilled" "a hole" do
  let (f, mark) ← b.faceFrameTold face only
  b.cutByEach ((← h.tools f places).map (·.withMark mark)) only name

end Bodies

end LeanKernel
