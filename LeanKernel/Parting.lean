import LeanKernel.Several

/-!
# Several cuts in one feature, and bodies left out

In this file we split the bodies of a part by several tools in one feature, and take the bodies of a part that are wanted.

    def cuts : Res Bodies := feature do (← cube).splitEach [("up", ← lid), ("right", ← side)]
    def pieces : Res Bodies := feature do (← cuts).keep ["cuts.up", "cuts.up.right", "cuts.core"]

Each tool has a name, its way. A body that `splitEach` makes is named after the ways it lies in: `cuts.up.right` is inside both tools,
`cuts.up` inside the first alone, and `cuts.core` inside none. A new body whose name is taken
gets underscores at the end as in `Bodies.issued`.

## Main definitions

* `LeanKernel.Bodies.splitEach`, `LeanKernel.Solid.splitEach`: bodies split by each tool of a list.
* `LeanKernel.Bodies.keep`, `LeanKernel.Bodies.without`: the bodies that are named, and the others.

## Tags

bodies, split, pattern
-/

namespace LeanKernel

namespace Bodies

/-- What `splitEach` knows of a body that it may split: its name now, the name it had before, and the ways it lies in. -/
private structure Piece where
  now : String
  before : String
  ways : List String := []

/-- The two working names after a cut. Inside and outside requests end in a
letter. A fresh extension of either cannot be another requested half.
The old names are reserved even when a cut removes one of them. -/
def cutNames (now f : String) (old names : List String) : Option (String × String) :=
  let under := if now.isEmpty then f else s!"{now}.{f}"
  let actual := fun n =>
    if old.contains n then
      let other := unused old n
      if names.contains other then other else n
    else n
  let left := s!"{under}.inside"
  if names.contains left then some (actual left, actual s!"{under}.outside") else none

/-- The pieces after a tool of the given way, with their working names. -/
private def Piece.after (p : Piece) (f way : String) (old names : List String) : List Piece :=
  match cutNames p.now f old names with
  | some (i, o) => [{ p with now := i, ways := p.ways ++ [way] }, { p with now := o }]
  | none => [p]

/-- The name that the feature `name` gives the piece `p`, which keeps the one it had where no tool went through it. -/
private def Piece.called (p : Piece) (name : String) : String :=
  if p.now == p.before then p.before else
  let under := if p.before.isEmpty then name else s!"{p.before}.{name}"
  ".".intercalate (under :: if p.ways.isEmpty then ["core"] else p.ways)

/-- `b.splitEach tools only` splits the bodies of `b` that `only` names, or all of them where it names none, by each tool of `tools` in turn,
in one feature. Each tool has the name of its way. A new body is named after the ways that it lies in, `cuts.up.right`, or `cuts.core`
where it lies in none; the faces that a tool cuts are named after the feature and the way, `cuts.up.wall`. It is refused where two ways
have one name, where a way has a full stop in its name, and where a tool goes through none of the bodies, as `Bodies.split` is. -/
def splitEach (b : Bodies) (tools : List (String × Cutter)) (only : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := do
  b.refuseUnknown only
  if tools.isEmpty then refuse .invalid "no tool to split by"
  let ways := tools.map (·.1)
  if ways.any fun w => w.isEmpty || w == "core" || '.' ∈ w.toList || ways.count w > 1 then
    refuse .invalid s!"each tool needs a name of its own, not \"core\" and without a full stop: {", ".intercalate ways}"
  let mut now := b
  -- As in `split`, a body that is no exact solid is meant only where it is named.
  let mut pieces : List Piece := (b.list.filter fun x => if only.isEmpty then x.shown.isNone else only.contains x.name).map fun x =>
    { now := x.name, before := x.name }
  if pieces.isEmpty then refuse .invalid "no body that a tool can split"
  for (way, tool) in tools do
    let f := s!"{name}.{way}"
    let old := now.names
    now ← (now.split tool (pieces.map (·.now)) f).mapError (·.reworded (s!"{way}: {·}"))
    let names := now.names
    pieces := pieces.flatMap (·.after f way old names)
  -- What was worked out about a body stays with it under its new name.
  let proposed := now.list.map fun x => match pieces.find? (·.now == x.name) with
    | some p => ({ x with name := p.called name }, p.now != p.before)
    | none => (x, false)
  return ⟨(distinguish b.names proposed).map Prod.fst⟩

/-- `b.keep l` is the bodies of `b` that `l` names, as they are. The others are left out. -/
def keep (b : Bodies) (l : List String) : Res Bodies := Res.during "keep" do
  b.refuseUnknown l
  if l.isEmpty then refuse .invalid "no body to keep"
  return ⟨b.list.filter (l.contains ·.name)⟩

/-- `b.without l` is `b` without the bodies that `l` names. It is refused where nothing would be left. -/
def without (b : Bodies) (l : List String) : Res Bodies := Res.during "without" do
  b.refuseUnknown l
  let rest := b.list.filter (!l.contains ·.name)
  if rest.isEmpty then refuse .invalid "nothing would be left: no body is kept"
  return ⟨rest⟩

end Bodies

/-- `s.splitEach tools` is the solid `s` split by each tool of `tools` in turn, in one feature: `Bodies.splitEach` of the one body. -/
protected def Solid.splitEach (s : Solid) (tools : List (String × Cutter))
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies :=
  (Bodies.mk [.of "" s]).splitEach tools [] name

end LeanKernel
