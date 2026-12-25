import LeanKernel.Select

/-!
# Parts of several bodies

In this file we define parts that are several solids, each with a name, as a split makes them of one:

    def halves : Res Bodies := feature do (← base).split (← knife)
    def eased : Res Bodies := feature do
      (← halves).on "halves.inside" fun s => s.filletedOn [.edge "base.top" "base.left"] 1

A split of the body `b` by the feature `f` gives the bodies `b.f.inside` and `b.f.outside` in its place, and
`f.inside` and `f.outside` where a part of one body is split. A body that the tool misses keeps its name. An operation says
which bodies it changes, and the others go on as they are, with what was worked out about them.

## Main definitions

* `LeanKernel.Body`: a solid with a name, its boundary and its measures, each worked out once, when it is asked for.
* `LeanKernel.Bodies`: a part of several bodies, in order.
* `LeanKernel.Bodies.on`, `LeanKernel.Bodies.onEach`: a change of the bodies that are named.
* `LeanKernel.Cutter`: what a body is split by.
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

/-- The body `solid` with the name `name`. -/
def Body.of (name : String) (solid : Solid) : Body := { name, solid }

instance : Inhabited Body := ⟨.of "" default⟩
instance : Repr Body := ⟨fun b _ => s!"Body.of {repr b.name} " ++ reprArg b.solid⟩

/-- A part of several bodies, in order. -/
structure Bodies where
  list : List Body
deriving Repr, Inhabited

/-- What a body is split by: a solid that divides space into its inside and its outside. It is made from a box that holds
the bodies, where they have one, so that a surface can be carried on past them. -/
structure Cutter where
  solidFor : Option Box → Res Solid

instance : Coe Solid Cutter := ⟨fun s => ⟨fun _ => .ok s⟩⟩

namespace Bodies

/-- The names of the bodies, in order. -/
def names (b : Bodies) : List String := b.list.map (·.name)

/-- `b.refuseUnknown l` refuses where a name of `l` is not that of one body of `b`. -/
def refuseUnknown (b : Bodies) (l : List String) : Res Unit := do
  for t in l do
    let n := b.names.count t
    if n = 0 then refuse .invalid s!"there is no body {t}; the bodies are {", ".intercalate b.names}"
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

/-- `x.halves tool f` is the two bodies on either side of `tool`, made of the body `x` by the feature `f`. -/
def _root_.LeanKernel.Body.halves (x : Body) (tool : Solid) (f : String) : List Body :=
  let under := if x.name.isEmpty then f else s!"{x.name}.{f}"
  [.of s!"{under}.inside" (x.solid ∩ tool), .of s!"{under}.outside" (x.solid \ tool)]

/-- `b.splitAs tool f through` is `b` with each body that `through` names split by `tool` in the feature `f`. No boundary is
built for it, so that Lean's kernel can work out what the bodies are. That `tool` goes through each of them is not looked
at. -/
def splitAs (b : Bodies) (tool : Solid) (f : String) (through : List String) : Bodies :=
  ⟨b.list.flatMap fun x => if through.contains x.name then x.halves tool f else [x]⟩

/-- `x.isEmpty` is whether the body `x` has no point inside: its boundary has no face. -/
def _root_.LeanKernel.Body.isEmpty (x : Body) : Res Bool := do
  let b ← x.boundary.get
  return b.edges.isEmpty && b.whole.isEmpty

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

/-- `b.split tool only` splits the bodies of `b` that `only` names, or all of them where it names none, by `tool`. A body
that is wholly on one side of it stays as it is and keeps its name. It is refused where `tool` goes through none, or has a
refused part. -/
def split (b : Bodies) (tool : Cutter) (only : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "split" do
  b.refuseUnknown only
  let box := b.list.foldl (init := (none : Option Box)) fun acc x => match acc, x.solid.extent with
    | some a, some c => some (a.join c)
    | a, c => a <|> c
  let solid ← tool.solidFor box
  if let some why := solid.no then throwThe Refusal why
  let tool := b.knife solid name
  let l ← b.list.mapM fun x => do
    if !only.isEmpty && !only.contains x.name then return [x]
    let l := x.halves tool name
    if ← l.anyM (·.isEmpty) then return [x] else return l
  if l.all (·.length = 1) then refuse .invalid "the tool goes through no body"
  return ⟨l.flatten⟩

end Bodies

/-- `s.split tool` is the two bodies of the solid `s` on either side of `tool`, named after the feature:
`halves.inside` and `halves.outside`. -/
def Solid.split (s : Solid) (tool : Cutter)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
  (Bodies.mk [.of "" s]).split tool [] name

/-- A feature of several bodies is refused where one of them holds a refusal. The bodies whose faces all have names of features
pass as they are, so that nothing about them is worked out twice. -/
instance : Named Bodies where
  called f b := do
    return ⟨← b.list.mapM fun x => do
      let s ← x.solid.sound x.name
      if s.isNamed then return x else return .of x.name (s.called f)⟩

end LeanKernel
