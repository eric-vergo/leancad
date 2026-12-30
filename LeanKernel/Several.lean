import LeanKernel.LoftBuilt
import LeanKernel.Select
import LeanKernel.Apart

/-!
# Parts of several bodies

In this file we define parts that are several solids, each with a name, as a split makes them of one:

    def halves : Res Bodies := feature do (← base).split (← knife)
    def eased : Res Bodies := feature do
      (← halves).on "halves.inside" fun s => s.filletedOn [.edge "base.top" "base.left"] 1

A split of the body `b` by the feature `f` gives the bodies `b.f.inside` and `b.f.outside` in its place, and
`f.inside` and `f.outside` where a part of one body is split. A body that the tool misses keeps its name. An operation says
which bodies it changes, and the others go on as they are, with what was worked out about them.

If a generated name is already in use, the body that keeps its name takes priority.
Otherwise the first body in order takes the name. Add the fewest underscores needed
to each later request, avoiding all original names, all proposed names and the names
already assigned. Thus a new half can be `stock.cut.inside_` while the existing
`stock.cut.inside` still names the same body.

A body can be approximate: a thread, a pipe or a smooth outline, or a solid joined to one (`Body.ofBuilt`). It stands beside
the others in the part, and no operation changes it.

## Main definitions

* `LeanKernel.Body`: a solid with a name, its boundary and its measures, each worked out once, when it is asked for.
* `LeanKernel.Body.ofBuilt`: a body that is a recipe with a thread, a pipe, a smooth outline or a loft in it.
* `LeanKernel.Bodies`: a part of several bodies, in order.
* `LeanKernel.Solid.bodies`, `LeanKernel.Loft.Built.bodies`: a part of one body.
* `LeanKernel.Bodies.on`, `LeanKernel.Bodies.onEach`: a change of the bodies that are named.
* `LeanKernel.Bodies.beside`: a part with a body more.
* `LeanKernel.Cutter`: what a body is split by.
* `LeanKernel.Cutter.withMark`: a cutter that takes a number rounded before it came in.
* `LeanKernel.Bodies.split`, `LeanKernel.Solid.split`: the bodies on either side of a cutter.
* `LeanKernel.Bodies.splitAs`: the same, given which bodies the cutter goes through.

## Tags

body, bodies, split, name
-/

namespace LeanKernel

/-- A solid with a name. Its boundary and its report are worked out when they are first asked for, and kept: a body that goes
through a feature unchanged takes them along. The proofs say that they are those of the solid. -/
structure Body where
  name : String
  solid : Solid
  boundary : Thunk (Res Brep) := Thunk.mk fun _ => Brep.make solid
  measures : Thunk (Res Report) := Thunk.mk fun _ => boundary.get.bind Brep.measure
  boundary_eq : boundary.get = Brep.make solid := by rfl
  measures_eq : measures.get = boundary.get.bind Brep.measure := by rfl
  /-- The recipe of a body that is no exact solid. Then `solid` is a refusal that says so. -/
  shown : Option Loft.Built := none

/-- The body `solid` with the name `name`. -/
def Body.of (name : String) (solid : Solid) : Body := { name, solid }

/-- The body `b` with the name `name`. It is no exact solid, and what asks for one is refused with a sentence. -/
def Body.ofBuilt (name : String) (b : Loft.Built) : Body where
  name
  solid := .refused { kind := .unsupported, why := s!"the body {name} is {b.kindTold}: it has no exact solid. {b.notChanged}" }
  shown := b

instance : Inhabited Body := ⟨.of "" default⟩
instance : Repr Body := ⟨fun b _ => match b.shown with
  | some s => s!"Body.ofBuilt {repr b.name} ({s.kindTold})"
  | none => s!"Body.of {repr b.name} " ++ reprArg b.solid⟩

/-- A part of several bodies, in order. -/
structure Bodies where
  list : List Body
deriving Repr, Inhabited

/-- A face of a cutter that nobody drew, where a surface was carried on: the name `face` of it, a region `zone` that it lies in, and
the refusal `why` of a split in which a body would be cut by it. The region is that of a solid with volume all about: a body that has no
volume in common with it is not cut by the face, which could not be said of a flat one. -/
structure Carried where
  face : String
  zone : Solid
  why : Refusal

/-- What a body is split by: a solid that divides space into its inside and its outside. It is made from a box that holds
the bodies, where they have one, so that a surface can be carried on past them. That solid has the marks of how exact its numbers are
(`Solid.exactness`), and what a split makes with it has them too. A cutter takes its numbers as exact: one that was rounded before
it came in, such as a point of a profile at an angle of 72.1°, has to be told by `Cutter.withMark`. -/
structure Cutter where
  solidFor : Option Box → Res Solid
  /-- The faces of that solid that may cut no body. -/
  carried : Option Box → List Carried := fun _ => []

instance : Coe Solid Cutter := ⟨fun s => { solidFor := fun _ => .ok s }⟩

/-- `c.withMark m` is the cutter `c`, no more exact than `m`: each solid that it gives is marked so (`Solid.withMark`), and is itself
where `m` is `exact`. It is how a cutter says that it takes a number rounded before it came in, as
`(Cutter.revolved start legs).withMark (degreesExactness a)` does for a profile with a point at the angle `a`. Each half that it cuts of
a body is then no more exact than `m`, and so is a body that it leaves whole, unless a clear gap is between the two
(`Body.farFrom`). -/
def Cutter.withMark (c : Cutter) (m : Exactness) : Cutter := { c with solidFor := fun b => (c.solidFor b).map (·.withMark m) }

/-- `s.bodies name` is the part of one body, the solid `s` with the name `name`. -/
def Solid.bodies (s : Solid) (name : String) : Bodies := ⟨[.of name s]⟩

/-- `b.nameAll f` is the recipe with the names of the feature `f` for every solid and every shape in floating point that has none. -/
def Loft.Built.nameAll (f : String) : Loft.Built → Loft.Built
  | .solid s => .solid (s.called f)
  | .loft t seat => .loft t seat
  | .approx t seat name => .approx t seat (if name.isEmpty then f else name)
  | .union a b => .union (a.nameAll f) (b.nameAll f)
  | .inter a b => .inter (a.nameAll f) (b.nameAll f)
  | .diff a b => .diff (a.nameAll f) (b.nameAll f)
  | .refused why => .refused why

/-- `Body.ofAny name x` is the body `x` with the name `name`: an exact one where the recipe is an exact solid. A recipe with a refused part is none. -/
def Body.ofAny (name : String) (x : Loft.Built) : Res Body := do
  if let some why := x.no then throwThe Refusal why
  return match x with | .solid s => .of name s | _ => .ofBuilt name x

/-- `x.bodies name` is the part of one body, the recipe `x` with the name `name`. -/
def Loft.Built.bodies (x : Loft.Built) (name : String) : Res Bodies := return ⟨[← Body.ofAny name x]⟩

namespace Bodies

/-- The names of the bodies, in order. -/
def names (b : Bodies) : List String := b.list.map (·.name)

/-- Append the fewest positive number of underscores that makes a name free.
There are more candidates than occupied names. -/
def unused (taken : List String) (n : String) : String :=
  let suffix := fun i => n ++ String.ofList (List.replicate (i + 1) '_')
  ((List.range (taken.length + 1)).find? (fun i => !taken.contains (suffix i))).map
    suffix |>.getD n

/-- Assign names in order. The names already used include those of all bodies
that stay. Every proposed name is reserved, even one not reached yet. -/
def issue (reserved used : List String) : List (String × Bool) → List String
  | [] => []
  | (n, made) :: rest =>
    let t := if made && used.contains n then unused (reserved ++ used) n else n
    t :: issue reserved (t :: used) rest

/-- The names that bodies keep. A true flag denotes a new name. -/
def held (l : List (String × Bool)) : List String :=
  (l.filter fun p => !p.2).map Prod.fst

/-- The names given to a list of bodies. Existing bodies come first in a tie,
then the first new body, in the order of the part. Only a conflicting generated
name takes a suffix. -/
def issued (old : List String) (l : List (String × Bool)) : List String :=
  let names := l.map Prod.fst
  if names.Nodup then names else issue (old ++ names) (held l) l

/-- Tag the proposed name with whether it is new. -/
def request (p : Body × Bool) : String × Bool := (p.1.name, p.2)

/-- Give the generated bodies distinct names without touching their recipes. -/
def resolve (old : List String) (l : List (Body × Bool)) : List (Body × Bool) :=
  l.zipWith (fun x n => ({ x.1 with name := n }, x.2)) (issued old (l.map request))

/-- A single body left by a split keeps its name. A pair is new. -/
def tagCut (g : List Body) : List (Body × Bool) :=
  g.map fun x => (x, g.length != 1)

/-- Preserve the order of the split and settle the names of all the halves at once. -/
def cutList (old : List String) (groups : List (List Body)) : List Body :=
  (resolve old (groups.flatMap tagCut)).map Prod.fst

/-- Assign names to copies and to the final pieces of a sequence of cuts.
If two requests to keep an old name conflict, treat all requests as new. -/
def distinguish (old : List String) (l : List (Body × Bool)) : List (Body × Bool) :=
  resolve old (if ((l.filter fun p => !p.2).map (·.1.name)).Nodup then l
    else l.map fun p => (p.1, true))

/-- `b.refuseUnknown l` refuses where a name of `l` is not that of one body of `b`. -/
def refuseUnknown (b : Bodies) (l : List String) : Res Unit := do
  for t in l do
    let n := b.names.count t
    if n = 0 then refuse .invalid <| if b.names == [""] then s!"there is no body {t}; the part is one body, which nothing has split yet"
      else s!"there is no body {t}; the bodies are {", ".intercalate b.names}"
    if n > 1 then refuse .invalid s!"{n} bodies have the name {t}"

/-- The body of the name `t`. -/
def body (b : Bodies) (t : String) : Res Solid := do
  b.refuseUnknown [t]
  match b.list.find? (·.name == t) with
  | some x => return x.solid
  | none => refuse .invalid s!"there is no body {t}"

/-- `s.sound name` is the solid `s` of the body `name`, or the refusal that stands in its recipe (`Solid.refusal?`). A body
with a refused part is no body: the part would count as nothing, joined or cut away. -/
def _root_.LeanKernel.Solid.sound (s : Solid) (name : String) : Res Solid :=
  match s.refusal? with
  | some why => .error (if name.isEmpty then why else why.reworded (s!"in the body {name}: {·}"))
  | none => .ok s

/-- `b.onEach l change` is `b` with `change` made to each body that `l` names. The others stay as they are. It is refused
where the change is, or makes a recipe with a refused part. -/
def onEach (b : Bodies) (l : List String) (change : Solid → Res Solid) : Res Bodies := do
  b.refuseUnknown l
  return ⟨← b.list.mapM fun x => do
    if !l.contains x.name then return x
    let s ← (change x.solid).mapError (·.reworded (s!"in the body {x.name}: {·}"))
    return .of x.name (← s.sound x.name)⟩

/-- `b.on t change` is `b` with `change` made to the body `t`. The others stay as they are. -/
def on (b : Bodies) (t : String) (change : Solid → Res Solid) : Res Bodies := b.onEach [t] change

/-- `b.beside name x` is `b` with one body more, the recipe `x`. The others stay as they are. Whether it runs into one of them is not
looked at. -/
def beside (b : Bodies) (name : String) (x : Loft.Built) : Res Bodies := do
  let x ← Body.ofAny name x
  if name.isEmpty || b.names.contains name then refuse .invalid s!"a body beside others needs a name of its own; {repr name} is none"
  return ⟨b.list ++ [x]⟩

/-- `x.halves tool f` is the two bodies on either side of `tool`, made of the body `x` by the feature `f`. -/
def _root_.LeanKernel.Body.halves (x : Body) (tool : Solid) (f : String) : List Body :=
  let under := if x.name.isEmpty then f else s!"{x.name}.{f}"
  [.of s!"{under}.inside" (x.solid ∩ tool), .of s!"{under}.outside" (x.solid \ tool)]

/-- `b.splitAs tool f through` is `b` with each body that `through` names split by `tool` in the feature `f`. No boundary is
built for it, so that Lean's kernel can work out what the bodies are. That `tool` goes through each of them is not looked
at. -/
def splitAs (b : Bodies) (tool : Solid) (f : String) (through : List String) : Bodies :=
  ⟨cutList b.names (b.list.map fun x => if through.contains x.name then x.halves tool f else [x])⟩

/-- `x.isEmpty` is whether the body `x` has no point inside: its boundary has no face. -/
def _root_.LeanKernel.Body.isEmpty (x : Body) : Res Bool := do
  let b ← x.boundary.get
  return b.edges.isEmpty && b.whole.isEmpty

/-- `x.box?` is a box that holds the body `x`: that of its recipe, or else of its boundary. -/
def _root_.LeanKernel.Body.box? (x : Body) : Option Box :=
  x.solid.extent <|> (x.boundary.get.toOption.bind Brep.extent)

/-- `x.cut tool carried f` is the two bodies on either side of `tool` that the feature `f` makes of the body `x`, or `x` itself where it is
wholly on one side. Boxes tell which where they can (`Solid.seenBy`), and then no boundary is built. It is refused where a
face of `carried` would cut the body. -/
def _root_.LeanKernel.Body.cut (x : Body) (tool : Solid) (carried : List Carried) (f : String) : Res (List Body) := do
  let l := x.halves tool f
  let seen := fun (t : Solid) => x.box?.bind (x.solid.seenBy t)
  let whole ← match seen tool with
    | some s => pure (s != .through)
    | none => l.anyM (·.isEmpty)
  if whole then return [x]
  for c in carried do
    if seen c.zone == some .clear then continue
    for y in l do
      -- Where the face lies on one that the body had, it cuts nothing: there the side has a name of the body too.
      -- Where it is not told whose the side is, it may cut.
      if ((← y.boundary.get).edgeNaming y.solid).any (·.any fun names => names.all.contains s!"{f}.{c.face}" &&
          names.sure.all (·.startsWith s!"{f}.")) then
        throwThe Refusal (if x.name.isEmpty then c.why else c.why.reworded (s!"in the body {x.name}: {·}"))
  return l

/-- `b.knife s f` is the solid `s` as what the feature `f` splits `b` by, with names. Where a body has a name of `s` already, as
where one tool splits a part twice in two places, the names get `f` before them: `right.knife.wall`. So each face keeps a
name of its own. -/
def knife (b : Bodies) (s : Solid) (f : String) : Solid :=
  -- A solid with no name of a feature gets names of `f`, which no body has yet.
  if s.tags.any fun t => isQualified t && b.list.any (·.solid.tags.contains t) then (s.called f).under f else s.called f

theorem bare_knife (b : Bodies) (s : Solid) (f : String) : (b.knife s f).bare = s.bare := by
  unfold knife
  split
  · rw [Solid.bare_under, Solid.bare_called]
  · rw [Solid.bare_called]

/-- `x.boundMark` is how exact the box `x.box?` is: `exact` where the recipe tells it, and else as the boundary is. -/
def _root_.LeanKernel.Body.boundMark (x : Body) : Exactness :=
  if x.solid.extent.isSome then .exact else ((x.boundary.get.toOption).map (·.exactness)).getD .exact

/-- `x.farFrom tool` is whether boxes of the body `x` and of the solid `tool` have a clear gap between them, for numbers that are exact or
`rounded`: one of more than a millionth of the largest coordinate. An angle that is rounded is off by far less (`degrees`). -/
def _root_.LeanKernel.Body.farFrom (x : Body) (tool : Solid) : Bool := match x.box?, tool.extent with
  | some a, some b =>
    let reach := [a.lo, a.hi, b.lo, b.hi].foldl (fun m (x, y, z) => [x, y, z].foldl (fun m c => max m c.abs) m) 0
    ((a.grow (reach / 1000000)).meet b).isNone
  | _, _ => false

/-- `x.boxMark tool` is how exact it is what boxes tell of the body `x` and the solid `tool` (`Solid.seenBy`). They tell it for the numbers
of the recipes: with others than exact ones, whether the two touch or overlap a little is no more exact than these. Rounded ones tell it
exactly of solids that are far apart (`Body.farFrom`). Of an `approximate` solid no bound on the error is known, so no gap is wide enough. -/
def _root_.LeanKernel.Body.boxMark (x : Body) (tool : Solid) : Exactness :=
  let mark := x.solid.exactness.min tool.exactness
  if mark == .exact || mark == .rounded && x.farFrom tool then x.boundMark else x.boundMark.min mark

/-- `x.cutMark tool carried l` is how exact what decides `x.cut tool carried` is, where `l` is the two halves of `x`. Where boxes tell on
which side of `tool` the body is, and that no face of `carried` is near, it is as exact as that (`Body.boxMark`). A region of `carried` is
no more exact than `tool`. Else it is no more exact than the box of `x` and the boundaries of the halves, which are then asked. A half
whose boundary is refused counts as its recipe does. -/
def _root_.LeanKernel.Body.cutMark (x : Body) (tool : Solid) (carried : List Carried) (l : List Body) : Exactness :=
  let seen := fun (t : Solid) => x.box?.bind (x.solid.seenBy t)
  if (seen tool).isSome && carried.all (seen ·.zone == some .clear) then
    carried.foldl (fun m c => m.min (x.boxMark (c.zone.withMark tool.exactness))) (x.boxMark tool) else
  l.foldl (fun m y => m.min (((y.boundary.get.toOption).map (·.exactness)).getD y.solid.exactness)) x.boundMark

/-- `x.marked m` is the body `x`, no more exact than `m`: `x` itself where `m` is `exact`. -/
def _root_.LeanKernel.Body.marked (x : Body) (m : Exactness) : Body :=
  if m == .exact then x else .of x.name (x.solid.withMark m)

/-- Split by position. The selection has one flag per input body.
Each output flag records whether that input gave a pair, inside then outside,
or a singleton. The groups determine both the flags and the body order. -/
def splitMask (b : Bodies) (tool : Cutter) (take : List Bool) (name : String) :
    Res (Bodies × List Bool) := Res.during "split" do
  if take.length ≠ b.list.length then refuse .invalid "the selection needs one flag per body"
  -- A body that is no exact solid has no box, and is split only where it is named, and then refused.
  let box := ((b.list.filter (·.shown.isNone)).mapM Body.box?).bind Solid.joinBoxes
  let solid ← tool.solidFor box
  if let some why := solid.no then throwThe Refusal why
  let solid := b.knife solid name
  let carried := tool.carried box
  -- The surfaces of the tool can depend on the box of all the bodies.
  let bound := (b.list.filter (·.shown.isNone)).foldl (fun m y => m.min y.boundMark) Exactness.exact
  let tried := (b.list.zip take).map fun (x, chosen) =>
    if !chosen then .pure (.ok [x])
    else Task.spawn fun _ => (x.cut solid carried name).map fun l =>
      let mark := bound.min (x.cutMark solid carried (if l.length = 1 then x.halves solid name else l))
      l.map (·.marked mark)
  let l ← (tried.map Task.get).mapM id
  if l.all (·.length = 1) then refuse .invalid "the tool goes through no body"
  return (⟨cutList b.names l⟩, l.map (·.length != 1))

/-- Check the named selection and give the positional worker a flag for each body.
By default only the bodies without a separate display shape are selected. -/
def splitStep (b : Bodies) (tool : Cutter) (only : List String) (name : String) :
    Res (Bodies × List Bool) := do
  Res.during "split" (b.refuseUnknown only)
  b.splitMask tool (b.list.map fun x =>
    if only.isEmpty then x.shown.isNone else only.contains x.name) name

/-- `b.split tool only` splits the bodies of `b` that `only` names, or all of them where it names none, by `tool`. A body
that is wholly on one side of it stays as it is and keeps its name. It is refused where `tool` goes through none, or has a
refused part. What it gives of a body is no more exact than what decides on which side the body is: the boundaries that are asked, or the
recipes that boxes are asked about, unless these are rounded only and far apart (`Body.cutMark`). -/
def split (b : Bodies) (tool : Cutter) (only : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := do
  return (← b.splitStep tool only name).1

end Bodies

/-- `s.split tool` is the two bodies of the solid `s` on either side of `tool`, named after the feature:
`halves.inside` and `halves.outside`. -/
def Solid.split (s : Solid) (tool : Cutter)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
  (Bodies.mk [.of "" s]).split tool [] name

/-- `x.whole` is the part `x` of one solid as a part of several bodies: the one body, which has no name. -/
def Res.whole (x : Res Solid) : Res Bodies := x.map fun s => ⟨[.of "" s]⟩

/-- Where a part of several bodies is wanted, one solid is one body. So the first split of a part can be left out as any feature
can: `def top : Res Bodies := suppressed cube <| feature do (← cube).split (← lid)`. -/
instance : Coe (Res Solid) (Res Bodies) := ⟨Res.whole⟩

/-- A feature of several bodies is refused where one of them holds a refusal. The bodies whose faces all have names of features
pass as they are, so that nothing about them is worked out twice, and so does a body that is no exact solid. -/
instance : Named Bodies where
  called f b := do
    return ⟨← b.list.mapM fun x => do
      if x.shown.isSome then return x
      let s ← x.solid.sound x.name
      if s.isNamed then return x else return .of x.name (s.called f)⟩

end LeanKernel
