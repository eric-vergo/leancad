import LeanKernel.Several
import LeanKernel.Outlined
import LeanKernel.Fewer
import LeanKernel.Step

/-!
# Surfaces that split bodies

In this file we define what bodies are split by (`Cutter`): a plane, and a profile that is revolved about an axis or extruded.

    def top : Res Bodies := feature do
      (← cube).split (.revolved (0, 10) [.to (8, 10), .to (12, 8), .to (30, 8)] (a := vec 0 0 1))

A profile is a chain of straight sides, arcs and conic arcs in a plane, from a start along its legs. It is *closed* where its last
leg stops at the start, and *open* otherwise.

* The inside of a closed profile is what it encloses.
* The inside of an open profile is what lies to the left of it, as one goes along it from its start, in a plane drawn with the first
  coordinate to the right and the second up. For a profile that is revolved, these are the distance from the axis and the height
  along it. So a profile drawn outwards from the axis has its inside on the side that the axis points to, and one drawn
  upwards has the axis in its inside. Sizes do not enter into this.
* The inside of a plane is the side that its normal points to.

An open profile is carried on at both ends, straight on in the direction it ends in, until it is past all the bodies. For a profile that
is revolved, an end on the axis stops there, and so does the continuation where it comes to the axis. Past the bodies
the outline is closed, where no body is cut by it.

A straight side that is carried on is the same surface, so it may end inside a body. The continuation of an arc is another
surface, which nobody drew, so a split where it would cut a body is refused (`Carried`).

The recipe of a cutter is over the surfaces that its sides sweep, where that is found (`Solid.fewer`).

A profile that crosses or touches itself, or the axis other than with an end, is refused, and so is one whose
continuation does.

## Main definitions

* `LeanKernel.Cutter.plane`, `LeanKernel.Cutter.revolved`, `LeanKernel.Cutter.extruded`: what bodies are split by.
* `LeanKernel.Cutter.placed`: a cutter moved by a frame.
* `LeanKernel.Leg.reversed`: a profile gone along the other way, which swaps the two sides of an open one.
* `LeanKernel.Body.pieces`, `LeanKernel.Bodies.loose`: how many loose pieces a body is in.
* `LeanKernel.Bodies.reports`: the measures of all bodies.
* `LeanKernel.Body.label`: a short name of a body, to be shown.

## Tags

split, profile, open, surface, revolve, extrude, plane
-/

namespace LeanKernel

open Solid

/-! ### Open profiles -/

/-- `Leg.reversed start legs` is the profile from `start` along `legs` gone along from its end to its start. The names of its legs are
those of `legs`, in the other order. -/
def Solid.Leg.reversed (start : P2) (legs : List Leg) : P2 × List Leg :=
  legs.foldl (init := (start, [])) fun (a, back) l =>
    (l.stop, (match l with
      | .to _ => .to a
      | .arc c ccw _ => .arc c (!ccw) a
      | .bend p w2 _ => .bend p w2 a) :: back)

/-- A rectangle that a profile is carried on to. For a profile that is revolved, its left side is on the axis. -/
structure Window where
  lo : Rat × Rat
  hi : Rat × Rat
deriving Repr, Inhabited

/-- `outward g lo hi` is an interval that has all numbers from `lo` to `hi` inside it, with multiples of `g` for its ends, where `g`
is positive. -/
private def outward (g lo hi : Rat) : Rat × Rat := (((lo / g).floor - 1 : Int) * g, ((hi / g).ceil + 1 : Int) * g)

namespace Window

/-- A window with all of the boxes `l`, whose third coordinate is left out, in its inside. Its corners are multiples of a power of
two that goes with its size. How far it reaches past the boxes changes no body. -/
def around (l : List Box) : Window :=
  match joinBoxes l with
  | none => ⟨(-1, -1), (1, 1)⟩
  | some b =>
    let size := max (b.hi.1 - b.lo.1) (b.hi.2.1 - b.lo.2.1)
    let g := if size ≤ 0 then 1 else Brep.binade size / 4
    let x := outward g b.lo.1 b.hi.1
    let y := outward g b.lo.2.1 b.hi.2.1
    ⟨(x.1, y.1), (x.2, y.2)⟩

/-- Where the ray from the point `e` of the window in the direction `d` leaves it. It is `none` where `d` is zero. -/
def leave (w : Window) (e d : P2) : Option P2 :=
  let x := Surd.ofRat (if d.1.sign > 0 then w.hi.1 else w.lo.1)
  let y := Surd.ofRat (if d.2.sign > 0 then w.hi.2 else w.lo.2)
  let onX := if d.1.isZero then none else let t := (x - e.1) / d.1; some (t, ((x, e.2 + d.2 * t) : P2))
  let onY := if d.2.isZero then none else let t := (y - e.2) / d.2; some (t, ((e.1 + d.1 * t, y) : P2))
  match onX, onY with
  | some (s, p), some (t, q) => some (if t.lt s then q else p)
  | p, q => (p <|> q).map (·.2)

/-- The side of the window that its border point `p` is on, counted from 0 at the bottom, anticlockwise, and how far along it. -/
def along (w : Window) (p : P2) : Nat × Surd :=
  if p.2 == Surd.ofRat w.lo.2 then (0, p.1) else if p.1 == Surd.ofRat w.hi.1 then (1, p.2)
  else if p.2 == Surd.ofRat w.hi.2 then (2, -p.1) else (3, -p.2)

/-- The corners of the window on the way from its border point `p` to its border point `q`, anticlockwise. -/
def corners (w : Window) (p q : P2) : List P2 :=
  let (i, s) := w.along p
  let (j, t) := w.along q
  let n := if i = j then (if s.lt t then 0 else 4) else (j + 4 - i) % 4
  let all : List P2 := [(w.hi.1, w.lo.2), (w.hi.1, w.hi.2), (w.lo.1, w.hi.2), (w.lo.1, w.lo.2)].map
    fun ((x, y) : Rat × Rat) => (Surd.ofRat x, Surd.ofRat y)
  ((all ++ all).drop i).take n

end Window

/-- The directions in which the leg `l` from `a` goes on, straight, from its start backwards and from its stop. -/
def Solid.Leg.onward (a : P2) (l : Leg) : P2 × P2 :=
  let from_ := fun (p q : P2) => ((q.1 - p.1, q.2 - p.2) : P2)
  match l with
  | .to b => (from_ b a, from_ a b)
  | .arc c ccw b =>
    let u := from_ c a
    let v := from_ c b
    if ccw then ((u.2, -u.1), (-v.2, v.1)) else ((-u.2, u.1), (v.2, -v.1))
  | .bend p _ b => (from_ p a, from_ p b)

/-- A piece of a profile as it is carried on: a leg, with the point it starts from and its name, and whether it was drawn or is the
continuation of an end. -/
structure ProfilePiece where
  start : P2
  leg : Leg
  name : String
  drawn : Bool := true

namespace ProfilePiece

/-- How a refusal names the piece. The continuation of a profile is told by the end that it goes on from. -/
def told (s : ProfilePiece) : String :=
  if s.drawn then Leg.toldAs s.start s.leg
  else s!"straight continuation past its end {toldPoint (if s.name == "before" then s.leg.stop else s.start)}"

/-- The refusal of a profile two of whose pieces meet, at the points `ps`. -/
def crossing (s t : ProfilePiece) (ps : List P2) (at_ : P2 → P3) : Refusal :=
  let place := match ps with | p :: _ => s!" at {toldPoint p}" | [] => ""
  let todo := if s.drawn && t.drawn then "two of its pieces may meet only where one ends and the next starts"
    else "turn that end another way, or draw the profile on past the bodies"
  { kind := .invalid, why := s!"a profile that crosses or touches itself: its {s.told} and its {t.told} meet{place}; {todo}",
    operands := ps.map fun p => .point (at_ p) }

/-- The first refusal of the profile of the pieces `l`, in order, of which two meet other than where one ends and the next
starts. -/
def crossed (l : List ProfilePiece) (at_ : P2 → P3) : Option Refusal :=
  let l := l.zipIdx
  l.findSome? fun (s, i) => (l.drop (i + 1)).findSome? fun (t, j) =>
    match Leg.meets (s.start, s.leg) (t.start, t.leg) (if j = i + 1 then [s.leg.stop] else []) with
    | none => some
        { kind := .unsupported, why := s!"whether a profile's {s.told} and its {t.told} meet is not told",
          operands := [s.start, s.leg.stop, t.start, t.leg.stop].map fun p => .point (at_ p) }
    | some [] => none
    | some ps => some (s.crossing t ps at_)

end ProfilePiece

/-- An open profile carried on past the bodies: its pieces, those that were not drawn included, and its window. -/
structure Opened where
  window : Window
  pieces : List ProfilePiece

/-- `Opened.of start legs names window turned at_` is the open profile from `start` along `legs`, carried on to the border of
`window`, which has it inside. The leg in the place `i` has the name that `names` has there, or `side1`, `side2` and so on, and
the continuations are `before` and `after`. Where `turned`, the profile is revolved, and an end on the axis is not carried on. A
refusal is about points placed in space by `at_`. -/
def Opened.of (start : P2) (legs : List Leg) (names : List String) (window : Window) (turned : Bool) (at_ : P2 → P3) :
    Res Opened := do
  let all := ((start :: legs.map Leg.stop).zip legs).zipIdx.map fun ((a, l), i) =>
    ({ start := a, leg := l, name := names[i]?.getD s!"side{i + 1}" } : ProfilePiece)
  let drawn := all.filter fun s => match s.leg with | .to b => s.start != b | _ => true
  let (some first, some last) := (drawn.head?, drawn.getLast?) | refuse .invalid "a profile with no pieces" [.point (at_ start)]
  for s in drawn do
    if let some why := Leg.unfit s.start s.leg then refuse .invalid why ([s.start, s.leg.stop].map fun p => .point (at_ p))
    if turned && (s.start.1.sign < 0 || s.leg.stop.1.sign < 0 || (← Leg.past s.start s.leg)) then
      refuse .invalid (s!"a profile that reaches past the axis, on its {s.told}: its first coordinate is the distance from the axis; " ++
        "end it on the axis") ([s.start, s.leg.stop].map fun p => .point (at_ p))
  let ends := fun (p : P2) => turned && p.1.isZero
  let before := if ends first.start then none else window.leave first.start (first.leg.onward first.start).1
  let after := if ends last.leg.stop then none else window.leave last.leg.stop (last.leg.onward last.start).2
  let pieces := (before.map fun p => { start := p, leg := .to first.start, name := "before", drawn := false }).toList ++ drawn ++
    (after.map fun p => { start := last.leg.stop, leg := .to p, name := "after", drawn := false }).toList
  if let some why := ProfilePiece.crossed pieces at_ then throwThe Refusal why
  if turned then
    -- The two ends of the whole may be on the axis, and nothing else.
    let free := ((pieces.head?.map (·.start)).toList ++ (pieces.getLast?.map (·.leg.stop)).toList).filter ends
    let axis : P2 × Leg := ((0, Surd.ofRat window.lo.2), .to (0, Surd.ofRat window.hi.2))
    for s in pieces do
      match Leg.meets (s.start, s.leg) axis free with
      | some [] => pure ()
      | some ps =>
        let place := match ps with | p :: _ => s!" at {toldPoint p}" | [] => ""
        refuse .invalid s!"a profile whose {s.told} touches the axis{place}: only its two ends may be on the axis" (ps.map fun p => .point (at_ p))
      | none => refuse .unsupported s!"whether a profile's {s.told} touches the axis is not told" [.point (at_ s.start)]
  return ⟨window, pieces⟩

/-- The closed outline of what lies to the left of the profile in its window, with the names of its legs. A straight side is one leg
with its continuation. The sides on the border of the window are called `far`. -/
def Opened.outline (o : Opened) : P2 × List Leg × List String :=
  let merged := match o.pieces with
    | a :: b :: rest => if !a.drawn && b.leg matches .to _ then { b with start := a.start } :: rest else o.pieces
    | l => l
  let merged := match merged.reverse with
    | a :: b :: rest => if !a.drawn && b.leg matches .to _ then (({ b with leg := a.leg } : ProfilePiece) :: rest).reverse else merged
    | _ => merged
  let start := (merged.head?.map (·.start)).getD (0, 0)
  let stop := (merged.getLast?.map (·.leg.stop)).getD start
  let far := (o.window.corners stop start).map Leg.to
  (start, merged.map (·.leg) ++ far, merged.map (·.name) ++ (far ++ [Leg.to start]).map fun _ => "far")

/-- The box `b` of the plane, made wider and higher where it is flat, by as much as it is long. A straight leg along an axis has a flat box,
and what that sweeps has no volume, so that every body would have none in common with it. -/
private def thickened (b : Box) : Box :=
  let (w, h) := (b.hi.1 - b.lo.1, b.hi.2.1 - b.lo.2.1)
  let (x, y) := (if w = 0 then h else 0, if h = 0 then w else 0)
  ⟨(b.lo.1 - x, b.lo.2.1 - y, b.lo.2.2), (b.hi.1 + x, b.hi.2.1 + y, b.hi.2.2)⟩

/-- The continuations of the profile that are surfaces of their own, since the leg that they go on from is curved, each with a box of the
plane that it lies in, which is not flat, and the refusal of a body that it would cut. -/
def Opened.carried (o : Opened) (at_ : P2 → P3) : List (String × Box × Refusal) :=
  let next := fun (l : List ProfilePiece) => match l with
    | a :: b :: _ =>
      if a.drawn || b.leg matches .to _ then none else
        let place := if a.name == "before" then a.leg.stop else a.start
        some (a.name, thickened (Leg.box a.start a.leg),
          ({ kind := .invalid,
             why := s!"the profile does not pass right through: it ends inside the body, on an arc, at {toldPoint place}; draw it on " ++
               "until it is outside the body, or end it with a straight side, which is carried on",
             operands := [.point (at_ place)] } : Refusal))
    | _ => none
  (next o.pieces).toList ++ (next o.pieces.reverse).toList

/-! ### Cutters -/

namespace Cutter

/-- The point `p` in the coordinates of the frame at `o` of the vectors `i`, `j` and `k`, which are at right angles and of one length,
for all points `p` of the box `b`. -/
private def seenIn (b : Box) (o i j k : P3) : Box :=
  let v := b.ivs - V3.of o
  let l := Iv.ofSurd (i.dot i).inv
  let x := v.dot (V3.of i) * l
  let y := v.dot (V3.of j) * l
  let z := v.dot (V3.of k) * l
  ⟨(x.lo, y.lo, z.lo), (x.hi, y.hi, z.hi)⟩

/-- `t.placed o i j k` is the cutter `t` with `(x, y, z)` moved to `o + x·i + y·j + z·k`, where `i`, `j` and `k` are of one length and
at right angles (`Solid.placed`). What it gives is as exact as what `t` does. -/
def placed (t : Cutter) (o i j k : P3) : Cutter :=
  let local_ := fun (b : Option Box) => if i.isZero then none else b.map (seenIn · o i j k)
  let moved := fun (r : Refusal) => { r with operands := r.operands.map fun
    | .point p => .point (o + V3.way i j k p)
    | x => x }
  { solidFor := fun b => do (← (t.solidFor (local_ b)).mapError moved).placed o i j k
    carried := fun b => (t.carried (local_ b)).filterMap fun c => do
      return { c with zone := ← (c.zone.placed o i j k).toOption, why := moved c.why } }

/-- Three unit vectors at right angles, the third along `a`. For an axis that is not along z the first is level. -/
def axes (a : P3) : Res (P3 × P3 × P3) := do
  if a.isZero then refuse .invalid "an axis of no length, which has no direction" [.point a]
  let k := a.smul (← rootOf "the axis's length" (a.dot a)).inv
  let level := (vec 0 0 1).cross k
  let i ← if level.isZero then pure (vec 1 0 0) else
    (rootOf "a direction square to the axis" (level.dot level)).map fun l => level.smul l.inv
  return (i, k.cross i, k)

/-- `r.elim x` is the cutter `r`, or one that refuses. -/
private def orRefuse : Res Cutter → Cutter
  | .ok t => t
  | .error why => ⟨fun _ => .error why, fun _ => []⟩

/-- `Cutter.plane p n` is the plane through `p` square to `n`. Its inside is the side that `n` points to. Where a number of these was
rounded, `Cutter.withMark` says so. -/
def plane (p n : P3) : Cutter where
  solidFor _ :=
    if n.isZero then refuse .invalid "a plane whose normal has no length" [.point p] else
      return (halfSpace (-n) (-(n.dot p))).taggedOn (fun _ => true) "plane"

/-- `needed b` is the box `b`, which a cutter needs to know how far to reach. -/
private def needed : Option Box → Res Box
  | some b => return b
  | none => refuse .unsupported "how far the bodies reach is not known, so a profile cannot be carried on past them"

/-- Whether the profile from `start` along `legs` stops where it starts. -/
def isClosed (start : P2) (legs : List Leg) : Bool := legs.getLast?.any (·.stop == start)

/-- `Cutter.revolvedZ start legs names` is `Cutter.revolved` about the z axis, with heights from the origin. -/
def revolvedZ (start : P2) (legs : List Leg) (names : List String := []) : Cutter :=
  let at_ := fun (p : P2) => vec p.1 0 p.2
  let opened := fun (b : Option Box) => do
    let b ← needed b
    let far := fun (lo hi : Rat) => max lo.abs hi.abs
    let (x, y) := (far b.lo.1 b.hi.1, far b.lo.2.1 b.hi.2.1)
    let section_ : Box := ⟨(0, b.lo.2.2, 0), (Iv.sqrtHi (x * x + y * y), b.hi.2.2, 0)⟩
    let w := Window.around (section_ :: ((start :: legs.map Leg.stop).zip legs).map fun (a, l) => Leg.box a l)
    Opened.of start legs names { w with lo := (0, w.lo.2) } true at_
  { solidFor := fun b => do
      if isClosed start legs then return (← revolvedPath start legs names).fewer true
      let (start, legs, names) := (← opened b).outline
      return (← revolvedPath start legs names).fewer true
    carried := fun b => if isClosed start legs then [] else
      ((opened b).toOption.map (·.carried at_)).getD [] |>.map fun (face, b, why) =>
        let ring : Rat → Surf := fun r => .cyl (vec 0 0 0) (vec 0 0 1) (Surd.ofRat (r * r))
        { face, why
          zone := prim ([(ring b.hi.1, false), (.plane (vec 0 0 1) (Surd.ofRat b.hi.2.1), false),
            (.plane (vec 0 0 (-1)) (Surd.ofRat (-b.lo.2.1)), false)] ++ if b.lo.1 > 0 then [(ring b.lo.1, true)] else []) none } }

/-- `Cutter.revolved start legs p a names` is the surface that a profile sweeps, turned once about the axis through `p` along `a`. The
profile goes from `start` along `legs`, in points `(ρ, h)` with the distance `ρ` from the axis and the height `h` along it, measured
from `p`. Its legs have the names that `names` has in their place, or `side1`, `side2` and so on.

The inside of a closed profile is what it encloses, and that of an open one is to its left, with `ρ` to the right and `h` up. An open one is
carried on straight at its ends, past the bodies or up to the axis. Where a number of the profile or of the axis was rounded,
`Cutter.withMark` says so. -/
def revolved (start : P2) (legs : List Leg) (p : P3 := vec 0 0 0) (a : P3 := vec 0 0 1) (names : List String := []) : Cutter :=
  orRefuse <| (axes a).map fun (i, j, k) => (revolvedZ start legs names).placed p i j k

/-- `Cutter.extrudedZ start legs names` is `Cutter.extruded` in the plane of x and y. -/
def extrudedZ (start : P2) (legs : List Leg) (names : List String := []) : Cutter :=
  let at_ := fun (p : P2) => vec p.1 p.2 0
  let opened := fun (b : Option Box) => do
    let w := Window.around ((← needed b) :: ((start :: legs.map Leg.stop).zip legs).map fun (a, l) => Leg.box a l)
    Opened.of start legs names w false at_
  { solidFor := fun b => do
      let box ← needed b
      let height := box.hi.2.2 - box.lo.2.2
      let (lo, hi) := outward (if height ≤ 0 then 1 else Brep.binade height) box.lo.2.2 box.hi.2.2
      let made := fun (start : P2) (legs : List Leg) (names : List String) => do
        let s := extrudedPath start legs (Surd.ofRat lo) (Surd.ofRat hi) names
        match s.refusal? with
        | some why => throwThe Refusal why
        | none => return s.fewer false
      if isClosed start legs then return ← made start legs names
      let (start, legs, names) := (← opened b).outline
      made start legs names
    carried := fun b => if isClosed start legs then [] else
      ((opened b).toOption.map (·.carried at_)).getD [] |>.map fun (face, b, why) =>
        { face, why
          zone := prim [(.plane (vec 1 0 0) (Surd.ofRat b.hi.1), false), (.plane (vec (-1) 0 0) (Surd.ofRat (-b.lo.1)), false),
            (.plane (vec 0 1 0) (Surd.ofRat b.hi.2.1), false), (.plane (vec 0 (-1) 0) (Surd.ofRat (-b.lo.2.1)), false)] none } }

/-- `Cutter.extruded start legs o i j names` is the surface that a profile sweeps, moved square to its plane through all the bodies, both
ways. The profile goes from `start` along `legs`, in points `(x, y)` that stand for `o + x·i + y·j`, where `i` and `j` are of one length and at
right angles. Its legs have the names that `names` has in their place, or `side1`, `side2` and so on.

The inside of a closed profile is what it encloses, and that of an open one is to its left, with `i` to the right and `j` up. An open one is
carried on straight at its ends, past the bodies. Where a number of the profile or of its frame was rounded, `Cutter.withMark` says so. -/
def extruded (start : P2) (legs : List Leg) (o : P3 := vec 0 0 0) (i : P3 := vec 1 0 0) (j : P3 := vec 0 1 0)
    (names : List String := []) : Cutter :=
  orRefuse <| do
    if i.isZero then refuse .invalid "a sketch plane whose first direction has no length" [.point i]
    let l ← rootOf "the length of a sketch plane's direction" (i.dot i)
    return (extrudedZ start legs names).placed o i j ((i.cross j).smul l.inv)

end Cutter

/-! ### Loose pieces -/

/-- `b.lumps` is how many solids the boundary `b` bounds, of which no two share more than an edge. A boundary of one shell bounds
one solid. Where there are more, some can be cavities, and they are sorted as for a file (`Step.body`). -/
def Brep.lumps (b : Brep) : Res Nat := do
  let shells := (Solid.shellsOf b).toOption.map (·.length + b.whole.length)
  if shells == some 1 then return 1
  return (← (Step.body b).run {}).1.length

/-- `x.pieces` is how many loose pieces the body `x` is in. -/
def Body.pieces (x : Body) : Res Nat := do (← x.boundary.get).lumps

/-- `b.loose` is a sentence for each body of `b` that is in several loose pieces. A body whose boundary is refused has none. -/
def Bodies.loose (b : Bodies) : List String := b.list.filterMap fun x => match x.pieces with
  | .ok n => if n > 1 then some s!"{x.name} is in {n} loose pieces" else none
  | .error _ => none

/-- `b.reports` is the name and the report of each body of `b`, in order, worked out side by side. Each is kept in its body, so that
asking again costs nothing. -/
def Bodies.reports (b : Bodies) : List (String × Res Report) :=
  (b.list.map fun x => (x.name, Task.spawn fun _ => x.measures.get)).map fun (t, r) => (t, r.get)

/-! ### Short names -/

/-- The features among the parts of the name of a body that it is inside of, in order. It is `none` where the name is not one that splits give. -/
private def insides : List String → Option (List String)
  | [] => some []
  | f :: side :: rest =>
    if side == "inside" then (insides rest).map (f :: ·) else if side == "outside" then insides rest else none
  | [_] => none

/-- `x.label` is a short name of the body `x`, to be shown: the features that it lies inside of, as `right.back.top` for
`right.inside.back.inside.top.inside`, or `rest` where it is outside of all. Two bodies that splits made of one solid have different ones: at the
first split that parts them only one of them is inside. A body of another name is shown by that. -/
def Body.label (x : Body) : String :=
  let l := x.name.splitOn "."
  -- A body that was split has its own name in front.
  match insides l <|> insides (l.drop 1) with
  | some [] => "rest"
  | some l => ".".intercalate l
  | none => x.name

end LeanKernel
