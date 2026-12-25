import LeanKernel.Copies

/-!
# Solids added to a part of several bodies

In this file we define what a new solid does with a part of several bodies: it is cut away from them, the bodies are kept where
they lie in it, it is joined to one of them, or it becomes a body of its own.

    def slotted : Res Bodies := feature do (← halves).cutBy (← slot)
    def pinned : Res Bodies := feature do (← slotted).joinTo "halves.inside" (← pin)
    def lidded : Res Bodies := feature do (← pinned).withBody (← lid)

Where no body is named, all of them are meant, also those that a changed part has more of. A body that the solid does not meet stays as
it is, with its name and with what was worked out about it.

## Main definitions

* `LeanKernel.Bodies.cutBy`, `LeanKernel.Bodies.keptIn`: the bodies without a solid, and what lies in it.
* `LeanKernel.Bodies.joinTo`: a solid joined to one body.
* `LeanKernel.Bodies.withBody`, `LeanKernel.Solid.withBody`: a solid as one more body.

## Tags

bodies, union, cut, common
-/

namespace LeanKernel

/-- `x.lies tool` is how the body `x` lies to the solid `tool`. Boxes tell it where they can, and else the boundaries of the two parts. -/
def Body.lies (x : Body) (tool : Solid) : Res Solid.Seen := do
  match x.box?.bind (x.solid.seenBy tool) with
  | some s => return s
  | none =>
    if ← (Body.of "" (x.solid ∩ tool)).isEmpty then return .clear
    if ← (Body.of "" (x.solid \ tool)).isEmpty then return .within
    return .through

namespace Bodies

/-- `b.extent` is a box that contains all bodies of `b`, where their recipes give one (`Solid.extent`). -/
def extent (b : Bodies) : Option Box := do Solid.joinBoxes (← b.list.mapM (·.solid.extent))

/-- `b.met tool only change` is `b` with `change x how` in the place of each body `x` that `only` names, or of each where it names none, where
`how` is how `x` lies to `tool`. It is refused where `tool` meets none of them. -/
private def met (b : Bodies) (tool : Solid) (only : List String) (change : Body → Solid.Seen → Res Body) : Res Bodies := do
  b.refuseUnknown only
  if let some why := tool.no then throwThe Refusal why
  let tried := b.list.map fun x =>
    if !only.isEmpty && !only.contains x.name then (x, none) else (x, some (Task.spawn fun _ => x.lies tool))
  let l ← (tried.map fun (x, t) => (x, t.map Task.get)).mapM fun (x, r) => do
    let some r := r | return (x, none)
    return (x, some (← r.mapError (·.reworded (s!"in the body {x.name}: {·}"))))
  if l.all fun (_, s) => s == none || s == some .clear then refuse .invalid "the new solid meets no body that it is to change"
  return ⟨← l.mapM fun (x, s) => match s with
    | none => return x
    | some s => change x s⟩

/-- `b.cutBy tool only` is `b` with `tool` cut away from the bodies that `only` names, or from all of them where it names none. It is refused
where nothing of a body would be left. -/
def cutBy (b : Bodies) (tool : Solid) (only : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "cutBy" do
  let tool := tool.called name
  b.met tool only fun x s => match s with
    | .clear => return x
    | .through => return .of x.name (x.solid \ tool)
    | .within => refuse .invalid s!"nothing would be left of the body {x.name}"

/-- `b.keptIn tool only` is `b` with only what lies in `tool` left of the bodies that `only` names, or of all of them where it names none. It is
refused where nothing of a body would be left. -/
def keptIn (b : Bodies) (tool : Solid) (only : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "keptIn" do
  let tool := tool.called name
  b.met tool only fun x s => match s with
    | .within => return x
    | .through => return .of x.name (x.solid ∩ tool)
    | .clear => refuse .invalid s!"nothing would be left of the body {x.name}; name the bodies that are to change"

/-- `b.joinTo t piece` is `b` with `piece` joined to the body `t`. It is refused where `piece` overlaps another body. -/
def joinTo (b : Bodies) (t : String) (piece : Solid)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "joinTo" do
  b.refuseUnknown [t]
  let piece := piece.called name
  if let some why := piece.no then throwThe Refusal why
  return ⟨← apart (b.list.map fun x => if x.name == t then (.of t (x.solid ∪ piece), true) else (x, false))⟩

/-- `b.withBody s` is `b` with the solid `s` as one more body, the last, of the name of the feature. It is refused where `s` overlaps
another body. -/
def withBody (b : Bodies) (s : Solid) (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
    Res.during "withBody" do
  let s := s.called name
  if let some why := s.no then throwThe Refusal why
  return ⟨← apart (b.list.map (·, false) ++ [(.of name s, true)])⟩

end Bodies

/-- `s.withBody new` is the solid `s` and the solid `new` as two bodies. By the feature `f` the first is `f.base` and the second
`f`. It is refused where the two overlap. -/
protected def Solid.withBody (s new : Solid) (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
  (Bodies.mk [.of s!"{name}.base" s]).withBody new name

end LeanKernel
