import LeanKernel.Copies

/-!
# Solids added to a part of several bodies

In this file we define what a new solid does with a part of several bodies: it is cut away from them, the bodies are kept where
they lie in it, it is joined to one of them, or it becomes a body of its own.

    def slotted : Res Bodies := feature do (← halves).cutBy (← slot)
    def pinned : Res Bodies := feature do (← slotted).joinTo "halves.inside" (← pin)
    def lidded : Res Bodies := feature do (← pinned).withBody (← lid)

Where no body is named, all of them are meant, also those that a changed part has more of. A body that the solid does not meet stays as
it is, with its name and with what was worked out about it. Where only rounded numbers tell that it is not met, it is marked so.

## Main definitions

* `LeanKernel.Bodies.cutBy`, `LeanKernel.Bodies.keptIn`: the bodies without a solid, and what lies in it.
* `LeanKernel.Bodies.joinTo`: a solid joined to one body.
* `LeanKernel.Bodies.withBody`, `LeanKernel.Solid.withBody`: a solid as one more body.

## Tags

bodies, union, cut, common
-/

namespace LeanKernel

/-- `x.farFrom tool` is whether boxes of the body `x` and of the solid `tool` have a gap between them of more than a millionth of the largest
coordinate. An angle that is `rounded` is off by far less (`degrees`). -/
def Body.farFrom (x : Body) (tool : Solid) : Bool := match x.box?, tool.extent with
  | some a, some b =>
    let reach := [a.lo, a.hi, b.lo, b.hi].foldl (fun m (x, y, z) => [x, y, z].foldl (fun m c => max m c.abs) m) 0
    ((a.grow (reach / 1000000)).meet b).isNone
  | _, _ => false

/-- `x.lies tool` is how the body `x` lies to the solid `tool`, and how exact what tells it is. Boxes tell it where they can, for the
numbers of the recipes: with others than exact ones, whether two solids touch or overlap a little is no more exact than these. Rounded ones
tell it exactly of solids that are far apart (`Body.farFrom`). Else the boundaries of the two parts tell it: that `x` is clear of `tool` the boundary of what they have in common,
that it is within, the boundary of the rest. -/
def Body.lies (x : Body) (tool : Solid) : Res (Solid.Seen × Exactness) := do
  match x.box?.bind (x.solid.seenBy tool) with
  | some s =>
    let mark := x.solid.exactness.min tool.exactness
    return (s, if mark == .exact || mark == .rounded && x.farFrom tool then x.boundMark else x.boundMark.min mark)
  | none =>
    let common := Body.of "" (x.solid ∩ tool)
    let mark := (← common.boundary.get).exactness
    if ← common.isEmpty then return (.clear, mark)
    let rest := Body.of "" (x.solid \ tool)
    let other := (← rest.boundary.get).exactness
    if ← rest.isEmpty then return (.within, other)
    return (.through, mark.min other)

namespace Bodies

/-- `b.extent` is a box that contains all bodies of `b`, where their recipes give one (`Solid.extent`). -/
def extent (b : Bodies) : Option Box := do Solid.joinBoxes (← b.list.mapM (·.solid.extent))

/-- `b.met tool only change` is `b` with `change x how` in the place of each body `x` that `only` names, or of each where it names none, where
`how` is how `x` lies to `tool` (`Body.lies`). It is refused where `tool` meets none of them. -/
def met (b : Bodies) (tool : Solid) (only : List String) (change : Body → Solid.Seen × Exactness → Res Body) : Res Bodies := do
  b.refuseUnknown only
  if let some why := tool.no then throwThe Refusal why
  let tried := b.list.map fun x =>
    if !only.isEmpty && !only.contains x.name then (x, none) else (x, some (Task.spawn fun _ => x.lies tool))
  let l ← (tried.map fun (x, t) => (x, t.map Task.get)).mapM fun (x, r) => do
    let some r := r | return (x, none)
    return (x, some (← r.mapError (·.reworded (s!"in the body {x.name}: {·}"))))
  if l.all fun (_, s) => s.all (·.1 == .clear) then refuse .invalid "the new solid meets no body that it is to change"
  return ⟨← l.mapM fun (x, s) => match s with
    | none => return x
    | some s => change x s⟩

/-- `b.cutBy tool only` is `b` with `tool` cut away from the bodies that `only` names, or from all of them where it names none. A body
that `tool` does not meet stays, no more exact than what tells so. It is refused where nothing of a body would be left. -/
def cutBy (b : Bodies) (tool : Solid) (only : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "cutBy" do
  let tool := tool.called name
  b.met tool only fun x s => match s with
    | (.clear, mark) => return x.marked mark
    | (.through, _) => return .of x.name (x.solid \ tool)
    | (.within, _) => refuse .invalid s!"nothing would be left of the body {x.name}"

/-- `b.keptIn tool only` is `b` with only what lies in `tool` left of the bodies that `only` names, or of all of them where it names none. A body
that lies in `tool` stays, no more exact than what tells so. It is refused where nothing of a body would be left. -/
def keptIn (b : Bodies) (tool : Solid) (only : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "keptIn" do
  let tool := tool.called name
  b.met tool only fun x s => match s with
    | (.within, mark) => return x.marked mark
    | (.through, _) => return .of x.name (x.solid ∩ tool)
    | (.clear, _) => refuse .invalid s!"nothing would be left of the body {x.name}; name the bodies that are to change"

/-- `b.joinTo t piece` is `b` with `piece` joined to the body `t`. It is refused where `piece` overlaps another body. -/
def joinTo (b : Bodies) (t : String) (piece : Solid)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "joinTo" do
  b.refuseUnknown [t]
  let piece := piece.called name
  if let some why := piece.no then throwThe Refusal why
  return ⟨← apart (b.list.map fun x => if x.name == t then (.of t (x.solid ∪ piece), true) else (x, false))⟩

/-- `b.withBody s` is `b` with the solid `s` as one more body, the last, of the name of the feature. It is refused where `s` overlaps
another body, and where a body has that name already. -/
def withBody (b : Bodies) (s : Solid) (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
    Res.during "withBody" do
  if name.isEmpty || b.names.contains name then
    refuse .invalid s!"a body beside others needs a name of its own; {repr name} is none"
  let s := s.called name
  if let some why := s.no then throwThe Refusal why
  return ⟨← apart (b.list.map (·, false) ++ [(.of name s, true)])⟩

end Bodies

/-- `s.withBody new` is the solid `s` and the solid `new` as two bodies. By the feature `f` the first is `f.base` and the second
`f`. It is refused where the two overlap. -/
protected def Solid.withBody (s new : Solid) (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
  (Bodies.mk [.of s!"{name}.base" s]).withBody new name

end LeanKernel
