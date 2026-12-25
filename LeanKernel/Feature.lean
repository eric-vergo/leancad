import LeanKernel.Tags

/-!
# Features

In this file we define the steps that a part is written in. A feature is a definition whose value is a solid or a
refusal, and which is written with the word `feature`:

    def base : Res Solid := feature do return block (vec 0 0 0) (vec 4 2 1)
    def drilled : Res Solid := feature do return (← base) \ cylinder (vec 1 1 (-1)) (vec 1 1 2) (1 / 4)

It takes its name from the definition. It gives that name to the faces it makes, so that the top of the block is
`base.top` and the wall of the hole `drilled.wall`, and to a refusal, so that a part built on a feature that is refused
is refused with that reason and the name of that feature.

A name is a note in the recipe. It changes no point, no measure and no mark.

## Main definitions

* `LeanKernel.feature`: a step of a part, with the name of its definition.
* `LeanKernel.suppressed`: a step that is left out and still checked.
* `LeanKernel.Named`: what a feature can give, and how it is named.
* `LeanKernel.Solid.called`: a recipe with a name for every surface that has none.
* `LeanKernel.Solid.numbered`: copies of a part, told apart by their numbers.

## Tags

feature, name, face, refusal, suppress
-/

namespace LeanKernel

/-- The last component of the name of a definition: `base` for `Bracket.base`. -/
def featureName : Lean.Name → String
  | .str _ s => s
  | .num p _ => featureName p
  | .anonymous => "part"

/-- `isQualified t` is whether the name `t` says which feature it is of, as `base.top` does. -/
def isQualified (t : String) : Bool := t.toList.contains '.'

namespace Solid

/-- `s.refusal?` is the first refusal that stands in the recipe `s` in the place of a part. -/
def refusal? : Solid → Option Refusal
  | prim .. => none
  | union a b | inter a b | diff a b => a.refusal? <|> b.refusal?
  | refused why => some why
  | note _ s => s.refusal?

/-- The name of the side with the outward normal `n`, where that is along a coordinate axis. -/
def axisName (n : P3) : Option String :=
  match n.x.sign, n.y.sign, n.z.sign with
  | 0, 0, 1 => some "top"
  | 0, 0, -1 => some "bottom"
  | 1, 0, 0 => some "right"
  | -1, 0, 0 => some "left"
  | 0, 1, 0 => some "back"
  | 0, -1, 0 => some "front"
  | _, _, _ => none

/-- The names that the sides of a part have by their shape. A flat side square to a coordinate axis is the `top`,
`bottom`, `right`, `left`, `back` or `front`, by the way it faces out of the part, and a curved side is the `wall`. A flat
side aslant to the axes is the `end` or the `start` of a cylinder, by the direction the cylinder runs in, or the `wide` or
the `narrow` end of a cone. Any other side is a `face`, with its place where the part is a shape of its own
(`isPlain`): `face1` to `face6` in a block that stands aslant. -/
def shapeNames (sides : List (Surf × Bool)) (plain : Bool := false) : List String :=
  let curved := sides.filter fun (t, _) => !(t matches .plane ..)
  let face := fun (i : Nat) => if plain && sides.length > 1 then s!"face{i + 1}" else "face"
  sides.zipIdx.map fun ((t, flip), i) => match t with
    | .plane n _ =>
      let n := if flip then -n else n
      (axisName n).getD <| match curved with
        | [(.cyl _ a _, _)] => if !n.parallel a then face i else if (n.dot a).sign > 0 then "end" else "start"
        | [(.cone _ a _, _)] => if !n.parallel a then face i else if (n.dot a).sign > 0 then "wide" else "narrow"
        | _ => face i
    | _ => "wall"

/-- `isPlain sides` is whether a part with the sides `sides` is one shape as a recipe states it, by the order of its sides: a
block, a cylinder, a cone, or a part with one side, as a ball or a half-space. The parts that `extrude`, `revolve` or a
round make of one shape are not: how many there are can change with a size. -/
def isPlain : List (Surf × Bool) → Bool
  | [_] => true
  | [(.cyl p a _, false), (.plane n _, false), (.plane m e, false)] => n == a && m == -a && (m.dot p - e).isZero
  | [(.cone .., false), (.plane n _, false), (.plane m _, false)] => m == -n
  | [(.plane a _, false), (.plane b _, false), (.plane c _, false), (.plane a' _, false), (.plane b' _, false),
      (.plane c' _, false)] => a' == -a && b' == -b && c' == -c
  | _ => false

/-- `s.plainPieces path` is the tags around each part of the recipe `s`, in order, of those parts that have no name of a feature,
where `s` stands in notes with the tags `path`. It is nothing where one of them is no shape of its own (`isPlain`), or where single
surfaces have names of their own, as `extruded` gives them to each part that it makes of one outline. -/
def plainPieces (path : List String) : Solid → Option (List (List String))
  | prim sides _ => if isPlain sides then some [path] else none
  | union a b | inter a b | diff a b => match a.plainPieces path, b.plainPieces path with
    | some l, some m => some (l ++ m)
    | _, _ => none
  | refused _ => some []
  | note n s => if n.named then some [] else if n.sides.isEmpty then s.plainPieces (path ++ n.tags) else none

/-- `s.called f` is the recipe `s` with a name of the feature `f` for every surface that has none of a feature: `f.top`,
or `f.bolt.top` where the part was tagged `bolt`. A surface that has a name of its own, as `taggedOn` gives it, keeps that
after the feature's: `f.seat`. Else it is named by its shape (`shapeNames`), or `face` where an operation made it. A
surface that has the name of a feature keeps it, with the number of the copy in it where the part was numbered
(`numbered`): `hole.3.wall`.

Where the feature makes several shapes, the faces of the first have the names above, and those of the second and third are
`f.piece2.top` and `f.piece3.top`. The number is the place in the recipe and does not depend on a size, and it stays when a
shape is added at the end. It is given only where each part is a shape of its own (`plainPieces`). Else a name can belong to
several faces, and then nothing is picked by it (`Brep.pickEdges`). -/
def called (s : Solid) (f : String) : Solid :=
  if s.isNamed then s else go (s.plainPieces []).isSome false [] [] [] s
where
  /-- The name `t` with the numbers of `path` after its feature. -/
  counted (path : List String) (t : String) : String :=
    match path.filter fun p => !p.isEmpty && p.all Char.isDigit with
    | [] => t
    | l => ".".intercalate (String.ofList (t.toList.takeWhile (· != '.')) :: l) ++ String.ofList (t.toList.dropWhile (· != '.'))
  /-- The names of a surface to which notes give the names `own`, and its shape the name `shape`. -/
  full (path own : List String) (shape : String) : List String :=
    match own.filter isQualified with
    | [] => (if own.isEmpty then [shape] else own).map fun t => ".".intercalate (f :: path ++ [t])
    | l => l.map (counted path)
  /-- `path` with the number of a part that stands after the parts with the tags `before`. -/
  placed (before : List (List String)) (path : List String) : List String :=
    match before.count path with
    | 0 => path
    | k => path ++ [s!"piece{k + 1}"]
  /-- `count` is whether the parts are counted, and `before` the tags of those that come first. `path` is the tags of the parts
  around this one, `around` the names of single surfaces in the notes around it, and `turned` whether it is cut away. -/
  go (count turned : Bool) (before : List (List String)) (path : List String) (around : List (Surf × List String)) :
      Solid → Solid
    | prim sides box =>
      note { sides := (sides.zip (shapeNames sides count)).map fun ((t, flip), shape) =>
        let made := around.any fun (u, _) => (t.same u).isSome
        let path := if count then placed before path else path
        -- Beside what an operation makes, a part of it can have other sides, which are not the face that was made.
        let shape := if shape == "face" && around.any (·.2.isEmpty) then "side" else shape
        (t, full path ((t.facingOut (flip == turned)).tagsFacing around) (if made then "face" else shape)), named := true }
        (prim sides box)
    | union a b => union (go count turned before path around a) (go count turned (after count before path a) path around b)
    | inter a b => inter (go count turned before path around a) (go count turned (after count before path a) path around b)
    | diff a b => diff (go count turned before path around a) (go count (!turned) (after count before path a) path around b)
    | refused why => refused why
    | note n s =>
      if n.named then note { n with sides := n.sides.map fun (t, l) => (t, l.map (counted path)) } s else
      let inner := go count turned before (path ++ n.tags) (around ++ n.sides) s
      if n.mark = .exact then inner else note { mark := n.mark } inner
  /-- The tags of the parts that come before what stands after `a`. -/
  after (count : Bool) (before : List (List String)) (path : List String) (a : Solid) : List (List String) :=
    if count then before ++ (a.plainPieces path).getD [] else []

/-- `s.under f` is the recipe `s` with the name of the feature `f` before each name of a feature in it: `f.knife.wall`. -/
def under (s : Solid) (f : String) : Solid :=
  s.renoted fun n => { n with sides := n.sides.map fun (t, l) => (t, l.map fun a => if isQualified a then s!"{f}.{a}" else a) }

/-- `numbered l` is the parts `l`, each tagged with its place in the list, counted from 1, so that a feature tells their
faces apart: `hole.1.wall`, `hole.2.wall`. A part keeps its number where more are added at the end. -/
def numbered (l : List Solid) : List Solid := l.zipIdx.map fun (s, i) => s.tagged (toString (i + 1))

end Solid

/-- What a feature can give: something that is named after it, or refused where it holds a refusal. -/
class Named (α : Type) where
  /-- `called f x` is `x` with the names of the feature `f`. -/
  called : String → α → Res α

instance : Named Solid where
  called f s := match s.refusal? with
    | some why => .error why
    | none => .ok (s.called f)

/-- `feature x` is the step `x` of a part, named after the definition it stands in. The faces that it makes get the names
of the feature (`Solid.called`), and where it is refused, the refusal names it (`Refusal.within`). A refusal that comes from
an earlier feature keeps the name of that one. -/
def feature {α : Type} [Named α] (x : Res α) (name : String := by exact LeanKernel.featureName decl_name%) : Res α :=
  (x.bind (Named.called name)).mapError (·.within name)

/-! ### What a name does not change -/

/-- Names change nothing else in a recipe. -/
theorem Solid.bare_called (s : Solid) (f : String) : (s.called f).bare = s.bare := by
  have go : ∀ (s : Solid) count turned before path around, (Solid.called.go f count turned before path around s).bare = s.bare := by
    intro s
    induction s with
    | prim sides box => intros; simp [Solid.called.go, Solid.bare]
    | union a b ha hb | inter a b ha hb | diff a b ha hb =>
      intros; simp [Solid.called.go, Solid.bare, ha, hb]
    | refused why => intros; simp [Solid.called.go, Solid.bare]
    | note n s h =>
      intro count turned before path around
      simp only [Solid.called.go]
      split
      · rfl
      · split <;> simp [Solid.bare, h]
  unfold Solid.called
  split
  · rfl
  · exact go s _ false [] [] []

theorem Solid.bare_renoted (g : Note → Note) (s : Solid) : (s.renoted g).bare = s.bare := by
  induction s with
  | note n s h => simp only [Solid.renoted]; split <;> simp [Solid.bare, h]
  | _ => simp_all [Solid.renoted, Solid.bare]

theorem Solid.bare_under (s : Solid) (f : String) : (s.under f).bare = s.bare := Solid.bare_renoted _ s

/-- Names leave a refusal in a recipe where it is. -/
theorem Solid.refusal?_called (s : Solid) (f : String) : (s.called f).refusal? = s.refusal? := by
  have go : ∀ (s : Solid) count turned before path around,
      (Solid.called.go f count turned before path around s).refusal? = s.refusal? := by
    intro s
    induction s with
    | prim sides box => intros; simp [Solid.called.go, Solid.refusal?]
    | union a b ha hb | inter a b ha hb | diff a b ha hb => intros; simp [Solid.called.go, Solid.refusal?, ha, hb]
    | refused why => intros; simp [Solid.called.go, Solid.refusal?]
    | note n s h =>
      intro count turned before path around
      simp only [Solid.called.go]
      split
      · rfl
      · split <;> simp [Solid.refusal?, h]
  unfold Solid.called
  split
  · rfl
  · exact go s _ false [] [] []

/-- What a feature gives holds no refusal. -/
theorem refusal?_of_feature {x : Res Solid} {f : String} {t : Solid} (h : feature x f = .ok t) : t.refusal? = none := by
  cases x with
  | error e => simp [feature, Except.bind, Except.mapError] at h
  | ok s =>
    simp only [feature, Except.bind, Named.called] at h
    cases hs : s.refusal? with
    | some why => simp [hs, Except.mapError] at h
    | none =>
      simp only [hs, Except.mapError, Except.ok.injEq] at h
      rw [← h, Solid.refusal?_called, hs]

/-- A feature whose step gives the solid `s`, which holds no refusal, gives a solid with the recipe of `s` but for its
notes. So a theorem about the part follows from one about `s`. -/
theorem feature_ok {x : Res Solid} {s : Solid} (h : x = .ok s) (hs : s.refusal? = none) (f : String) :
    ∃ t, feature x f = .ok t ∧ t.bare = s.bare := by
  subst h
  exact ⟨s.called f, by simp [feature, Except.bind, Except.mapError, Named.called, hs], s.bare_called f⟩

/-- `suppressed input x` is the feature `x` left out: it gives `input`, the part that `x` works on. Lean still checks
`x`, and nothing computes it. -/
@[macro_inline] def suppressed {α : Type} (input : Res α) (_x : Res α) : Res α := input

end LeanKernel
