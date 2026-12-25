import LeanKernel.Ops
import LeanKernel.Tags

/-!
# Extruded and revolved outlines with names

In this file we extrude and revolve outlines with a name for the wall over each side of the outline. The outline is cut
into convex parts, and where it is cut can change with its sizes, so the names are given to the parts as they are cut:
two sides of the outline whose walls lie in one plane have different names.

The names change nothing else (`bare_extruded` and the theorems after it).

A note says that the parts are one shape (`Note.whole`), so that a feature that draws several outlines numbers them, however many
parts each is cut into.

## Main definitions

* `LeanKernel.Solid.extruded`, `LeanKernel.Solid.extrudedPath`: `extrude` and `extrudePath` with names.
* `LeanKernel.Solid.revolved`, `LeanKernel.Solid.revolvedPath`: `revolve` and `revolvePath` with names.

## Tags

outline, extrude, revolve, name, wall
-/

namespace LeanKernel.Solid

/-- `labelling labels s` is the recipe `s` with names for the sides of its parts. The recipe `labels` is of the shape
of `s`, and has in the place of each part a note with the names of the part's sides, in order (`label`). -/
protected def labelling : Solid → Solid → Solid
  | union a b, union c d => union (Solid.labelling a c) (Solid.labelling b d)
  | inter a b, inter c d => inter (Solid.labelling a c) (Solid.labelling b d)
  | diff a b, diff c d => diff (Solid.labelling a c) (Solid.labelling b d)
  | note n _, prim sides box =>
    note { sides := (sides.zip n.sides).map fun ((t, _), (_, l)) => (t, l) } (prim sides box)
  | _, s => s

theorem bare_labelling (l s : Solid) : (Solid.labelling l s).bare = s.bare := by
  induction l generalizing s with
  | union a b ha hb | inter a b ha hb | diff a b ha hb =>
    cases s <;> simp [Solid.labelling, bare, ha, hb]
  | prim | refused => cases s <;> rfl
  | note n s' _ => cases s <;> rfl

/-- `s.asWhole` is the recipe `s` with a note that says that its parts are one shape (`Note.whole`). -/
protected def asWhole : Solid → Solid
  | refused why => refused why
  | s => note { whole := true } s

theorem bare_asWhole (s : Solid) : s.asWhole.bare = s.bare := by cases s <;> rfl

/-- The outline from `start` along `legs`, each leg with the point it starts from and its name: that of `names` in its
place, or its place, counted from 1. The leg that closes the outline comes last. -/
def legNames (start : P2) (legs : List Leg) (names : List String) : List (P2 × Leg × String) :=
  ((start :: legs.map Leg.stop).zip (legs ++ [.to start])).zipIdx.map fun ((a, l), i) =>
    (a, l, names[i]?.getD s!"side{i + 1}")

/-- The straight legs on the line through `p` and `q`, each from its first point to its last, with its name. -/
def onLine (l : List (P2 × Leg × String)) (p q : P2) : List (P2 × P2 × String) := l.filterMap fun
  | (a, .to b, t) => if a != b && Solid.left p q a = 0 && Solid.left p q b = 0 then some (a, b, t) else none
  | _ => none

/-- The names of the straight legs that the line from `p` to `q` has a stretch in common with: more than one where legs run
on straight, and none where the outline was cut. -/
def legsAlong (l : List (P2 × Leg × String)) (p q : P2) : List String :=
  let on := fun (a b x : P2) =>
    Solid.left a b x = 0 && ((x.1 - a.1) * (x.1 - b.1)).sign ≤ 0 && ((x.2 - a.2) * (x.2 - b.2)).sign ≤ 0
  ((onLine l p q).filter fun (a, b, _) => (([a, b].filter (on p q ·)) ++ [p, q].filter (on a b ·)).eraseDups.length > 1).map (·.2.2)

/-- The names of the side from `p` to `q` of a convex part of the outline, which the part lies left of: those of the legs
along it. A side where the outline was cut is no wall. It has the names of the legs on its line that have the outline's
corners on the same side, whose walls lie in its plane, or is a `cut`. -/
def sideNames (l : List (P2 × Leg × String)) (p q : P2) : List String :=
  -- Which way the corners go round. Where they enclose no area, no way is told apart.
  let turn := (l.foldl (fun acc (a, leg, _) => acc + (a.1 * leg.stop.2 - a.2 * leg.stop.1)) (0 : Surd)).sign
  let same := (onLine l p q).filter fun (a, b, _) => turn * ((b.1 - a.1) * (q.1 - p.1) + (b.2 - a.2) * (q.2 - p.2)).sign ≥ 0
  match legsAlong l p q, same with
  | [], [] => ["cut"]
  | [], l => l.map (·.2.2)
  | l, _ => l

/-- The names of the flat side of the cap `c`: those of the legs along its chord, or `cut`. -/
def chordNames (l : List (P2 × Leg × String)) (c : Cap) : List String :=
  match legsAlong l c.a c.b with
  | [] => ["cut"]
  | l => l

/-- The name of the curved leg that the cap `c` is over. -/
def capName (l : List (P2 × Leg × String)) (c : Cap) : String :=
  (l.findSome? fun (a, leg, t) =>
    let ends := a == c.a && leg.stop == c.b || a == c.b && leg.stop == c.a
    -- An arc one way round and the arc that completes its circle have the same ends.
    let turned := match leg, c.by_ with
      | .arc o ccw _, .inl (o', _) => o == o' && (a == leg.stop || (if ccw then a == c.b else a == c.a))
      | .bend p _ _, .inr (p', _) => p == p'
      | _, _ => false
    if ends && turned then some t else none).getD "cut"

/-- A note with the names `l` of the sides of a part, in order, in the place of the part. -/
protected def label (l : List (List String)) : Solid := note { sides := l.map (.plane (vec 0 0 1) 0, ·) } (prim [] none)

/-- `extruded outline lo hi names` is `extrude outline lo hi`, with names: `top`, `bottom`, and for the wall over each side
of the outline the name that `names` has in its place, or `side1`, `side2` and so on. The first side runs from the first
point to the second, and the last back to the first. -/
def extruded (outline : List P2) (lo hi : Surd) (names : List String := []) : Solid :=
  let l := match outline with
    | [] => []
    | p :: rest => legNames p (rest.map .to) names
  let outline' := ccw (tidied outline)
  let labels := (convexParts outline'.length outline').map fun part =>
    Solid.label (((Solid.sides part).filter fun (a, b) => a != b).map (fun (a, b) => sideNames l a b) ++ [["top"], ["bottom"]])
  (Solid.labelling (unions labels) (extrude outline lo hi)).asWhole

/-- `revolved outline names` is `revolve outline`, with names for the faces that the sides of the outline sweep, as
`extruded` gives them to its walls. -/
def revolved (outline : List P2) (names : List String := []) : Solid :=
  let l := match outline with
    | [] => []
    | p :: rest => legNames p (rest.map .to) names
  let outline' := ccw (tidied outline)
  let labels := ((convexParts outline'.length outline').filter fun part => part.any (·.1.sign > 0)).map fun part =>
    Solid.label ((Solid.sides part).filterMap fun (a, b) => (turnedSide a b).map fun _ => sideNames l a b)
  (Solid.labelling (unions labels) (revolve outline)).asWhole

/-- `extrudedPath start legs lo hi names` is `extrudePath start legs lo hi`, with names: `top`, `bottom`, and for the wall
over each leg the name that `names` has in its place, or `side1`, `side2` and so on. The leg that closes the outline comes
last. -/
def extrudedPath (start : P2) (legs : List Leg) (lo hi : Surd) (names : List String := []) : Solid :=
  let l := legNames start legs names
  Solid.asWhole <| Solid.labelling (within start legs (fun part => Solid.label ((Solid.sides part).map (fun (a, b) => sideNames l a b) ++ [["top"], ["bottom"]]))
    fun c => Solid.label ([capName l c] :: ((if c.a == c.b then [] else [chordNames l c]) ++ [["top"], ["bottom"]])))
    (extrudePath start legs lo hi)

/-- `revolvedPath start legs names` is `revolvePath start legs`, with names for the faces that the legs sweep, as
`extrudedPath` gives them to its walls. -/
def revolvedPath (start : P2) (legs : List Leg) (names : List String := []) : Res Solid :=
  let l := legNames start legs names
  (revolvePath start legs).map <| Solid.asWhole ∘ (Solid.labelling <| within start legs
    (fun part => Solid.label ((Solid.sides part).filterMap fun (a, b) => (turnedSide a b).map fun _ => sideNames l a b))
    fun c => Solid.label ([capName l c] :: ((turnedSide c.a c.b).map fun _ => chordNames l c).toList ++ [["cut"]]))

theorem bare_extruded (outline : List P2) (lo hi : Surd) (names : List String) :
    (extruded outline lo hi names).bare = (extrude outline lo hi).bare :=
  (bare_asWhole _).trans (bare_labelling _ _)

theorem bare_revolved (outline : List P2) (names : List String) :
    (revolved outline names).bare = (revolve outline).bare :=
  (bare_asWhole _).trans (bare_labelling _ _)

theorem bare_extrudedPath (start : P2) (legs : List Leg) (lo hi : Surd) (names : List String) :
    (extrudedPath start legs lo hi names).bare = (extrudePath start legs lo hi).bare :=
  (bare_asWhole _).trans (bare_labelling _ _)

theorem bare_revolvedPath (start : P2) (legs : List Leg) (names : List String) :
    (revolvedPath start legs names).map bare = (revolvePath start legs).map bare := by
  unfold revolvedPath
  cases revolvePath start legs with
  | error => rfl
  | ok s => exact congrArg Except.ok ((bare_asWhole _).trans (bare_labelling _ s))

end LeanKernel.Solid
