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
* `LeanKernel.Bodies.withBody`, `LeanKernel.Solid.withBody`, `LeanKernel.Loft.Built.withBody`: a solid, or a recipe with a gear or a
  thread in it, as one more body.

## Tags

bodies, union, cut, common
-/

namespace LeanKernel

/-- `x.lies tool` is how the body `x` lies to the solid `tool`, and how exact what tells it is. Boxes tell it where they can
(`Body.boxMark`). Else the boundaries of the two parts tell it: that `x` is clear of `tool` the boundary of what they have in common,
that it is within, the boundary of the rest. -/
def Body.lies (x : Body) (tool : Solid) : Res (Solid.Seen × Exactness) := do
  match x.box?.bind (x.solid.seenBy tool) with
  | some s => return (s, x.boxMark tool)
  | none =>
    let common := Body.of "" (x.solid ∩ tool)
    let mark := (← common.boundary.get).exactness
    if ← common.isEmpty then return (.clear, mark)
    let rest := Body.of "" (x.solid \ tool)
    let other := (← rest.boundary.get).exactness
    if ← rest.isEmpty then return (.within, other)
    return (.through, mark.min other)

/-- What can be a body of a part: a solid, or a recipe with a thread, a pipe, a gear, a smooth outline or a loft in it. -/
class AsBody (α : Type) where
  /-- `recipe x` is `x` as a recipe. -/
  recipe : α → Loft.Built

/-- A solid is what is meant where nothing else tells the kind. -/
@[default_instance] instance Solid.asBody : AsBody Solid := ⟨.solid⟩

instance Loft.Built.asBody : AsBody Loft.Built := ⟨id⟩

namespace Bodies

/-- `b.extent` is a box that contains all bodies of `b`, where their recipes give one (`Solid.extent`). -/
def extent (b : Bodies) : Option Box := do Solid.joinBoxes (← b.list.mapM (·.solid.extent))

/-- `b.met tool only change` is `b` with `change x how` in the place of each body `x` that `only` names, or of each where it names none, where
`how` is how `x` lies to `tool` (`Body.lies`). It is refused where `tool` meets none of them
or the change assigns the same name to two bodies. -/
def met (b : Bodies) (tool : Solid) (only : List String) (change : Body → Solid.Seen × Exactness → Res Body) : Res Bodies := do
  b.refuseUnknown only
  if let some why := tool.no then throwThe Refusal why
  let tried := b.list.map fun x =>
    if !only.isEmpty && !only.contains x.name then (x, none) else (x, some (Task.spawn fun _ => x.lies tool))
  let l ← (tried.map fun (x, t) => (x, t.map Task.get)).mapM fun (x, r) => do
    let some r := r | return (x, none)
    return (x, some (← r.mapError (·.reworded (s!"in the body {x.name}: {·}"))))
  if l.all fun (_, s) => s.all (·.1 == .clear) then refuse .invalid "the new solid meets no body that it is to change"
  let out ← l.mapM fun (x, s) => match s with
    | none => return x
    | some s => change x s
  let part := Bodies.mk out
  if part.names.Nodup then return part
  let clash := (part.names.find? fun n => part.names.count n > 1).getD ""
  let sources := (b.list.zip out).filterMap fun (x, y) =>
    if y.name == clash then some (toString (repr x.name)) else none
  refuse .invalid s!"the change gives the bodies {", ".intercalate sources} the same name {repr clash}"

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

/-- `b.joinTo t piece` is `b` with `piece` joined to the body `t`. It is refused where `piece` overlaps another body. Whether `t` did so
before is not looked at. -/
def joinTo (b : Bodies) (t : String) (piece : Solid)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "joinTo" do
  b.refuseUnknown [t]
  let piece := piece.called name
  if let some why := piece.no then throwThe Refusal why
  let l ← apart (b.list.map fun x => if x.name == t then (.of t piece, true) else (x, false))
  return ⟨List.zipWith (fun x y => if x.name == t then .of t (x.solid ∪ y.solid) else y) b.list l⟩

/-- `b.withBody x` is `b` with the solid or the recipe `x` as one more body, the last, of the name of the feature. The others stay as they
are, and nothing about the new one is decided by them, so it is as exact as `x`. It is refused where a body has that name already. The new body may overlap another one, as where a later feature makes room for it
(`Bodies.overlaps`). -/
def withBody {α : Type} [AsBody α] (b : Bodies) (x : α) (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
    Res.during "withBody" do
  if name.isEmpty || b.names.contains name then
    refuse .invalid s!"a body beside others needs a name of its own; {repr name} is none"
  return ⟨b.list ++ [← Body.ofAny name ((AsBody.recipe x).nameAll name)]⟩

end Bodies

/-- `s.withBody new` is the solid `s` and the solid or the recipe `new` as two bodies. By the feature `f` the first is `f.base` and the second
`f`. The two may overlap. -/
protected def Solid.withBody {α : Type} [AsBody α] (s : Solid) (new : α)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
  (Bodies.mk [.of s!"{name}.base" s]).withBody new name

/-- `x.withBody new` is the recipe `x` and the solid or the recipe `new` as two bodies, named as those of `Solid.withBody`. -/
protected def Loft.Built.withBody {α : Type} [AsBody α] (x : Loft.Built) (new : α)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := do
  (Bodies.mk [← Body.ofAny s!"{name}.base" x]).withBody new name

end LeanKernel
