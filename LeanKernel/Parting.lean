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

/-- Each selected piece has the name of its original body and the ways it lies in.
An outside half is new even when it lies in none of the ways. -/
private structure Piece where
  before : String
  ways : List String := []
  made : Bool := false

/-- The labels to check for ambiguity if a part contains duplicate names. -/
private def selected (names : List String) (ps : List (Option Piece)) : List String :=
  (names.zip ps).filterMap fun p => if p.2.isSome then some p.1 else none

/-- Use the groups from `splitMask` in order. Only the inside child takes the way. -/
private def advance (way : String) (ps : List (Option Piece)) (flags : List Bool) :
    List (Option Piece) :=
  (ps.zip flags).flatMap fun (p, cut) =>
    if cut then
      [p.map fun x => { x with made := true, ways := x.ways ++ [way] },
        p.map fun x => { x with made := true }]
    else [p]

/-- Which bodies to cut is given by their places alone. For a malformed part
with duplicate names, keep the refusal for an ambiguous selected name. -/
private def splitWay (name : String) (tool : String × Cutter)
    (s : Bodies × List (Option Piece)) : Res (Bodies × List (Option Piece)) := do
  if !s.2.any Option.isSome then refuse .invalid "no body that a tool can split"
  if ¬s.1.names.Nodup then
    (Res.during "split" (s.1.refuseUnknown (selected s.1.names s.2))).mapError
      (·.reworded (s!"{tool.1}: {·}"))
  let step ← (s.1.splitMask tool.2 (s.2.map Option.isSome) s!"{name}.{tool.1}").mapError
    (·.reworded (s!"{tool.1}: {·}"))
  return (step.1, advance tool.1 s.2 step.2)

/-- The name that the feature `name` gives the piece `p`, which keeps the one it had where no tool went through it. -/
private def Piece.called (p : Piece) (name : String) : String :=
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
  -- As in `split`, a body that is no exact solid is meant only where it is named.
  let pieces : List (Option Piece) := b.list.map fun x =>
    if (if only.isEmpty then x.shown.isNone else only.contains x.name) then
      some { before := x.name }
    else none
  let mut state := (b, pieces)
  for tool in tools do
    state ← splitWay name tool state
  let (now, pieces) := state
  -- What was worked out about a body stays with it under its new name.
  let proposed := (now.list.zip pieces).map fun (x, piece) => match piece with
    | some p => if p.made then ({ x with name := p.called name }, true) else (x, false)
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
