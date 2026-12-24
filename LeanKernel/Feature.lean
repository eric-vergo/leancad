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
the `narrow` end of a cone. Any other side is a `face`. -/
def shapeNames (sides : List (Surf × Bool)) : List String :=
  let curved := sides.filter fun (t, _) => !(t matches .plane ..)
  sides.map fun (t, flip) => match t with
    | .plane n _ =>
      let n := if flip then -n else n
      (axisName n).getD <| match curved with
        | [(.cyl _ a _, _)] => if !n.parallel a then "face" else if (n.dot a).sign > 0 then "end" else "start"
        | [(.cone _ a _, _)] => if !n.parallel a then "face" else if (n.dot a).sign > 0 then "wide" else "narrow"
        | _ => "face"
    | _ => "wall"

/-- `s.isNamed` is whether each surface of the recipe `s` has the name of a feature (`Note.named`), with no other name around
it. It reads no name, so that Lean's kernel can work it out. -/
def isNamed : Solid → Bool
  | prim .. => false
  | union a b | inter a b | diff a b => a.isNamed && b.isNamed
  | refused _ => true
  | note n s => n.named || n.tags.isEmpty && n.sides.isEmpty && s.isNamed

/-- `s.called f` is the recipe `s` with a name of the feature `f` for every surface that has none of a feature: `f.top`,
or `f.bolt.top` where the part was tagged `bolt`. A surface that has a name of its own, as `taggedOn` gives it, keeps that
after the feature's: `f.seat`. Else it is named by its shape (`shapeNames`), or `face` where an operation made it. A
surface that has the name of a feature keeps it, with the number of the copy in it where the part was numbered
(`numbered`): `hole.3.wall`. -/
def called (s : Solid) (f : String) : Solid := if s.isNamed then s else go [] [] s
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
  /-- `path` is the tags of the parts around this one, and `around` the names of single surfaces in the notes around
  it. -/
  go (path : List String) (around : List (Surf × List String)) : Solid → Solid
    | prim sides box =>
      note { sides := (sides.zip (shapeNames sides)).map fun ((t, _), shape) =>
        let made := around.any fun (u, _) => (t.same u).isSome
        (t, full path (t.tagsIn around) (if made then "face" else shape)), named := true } (prim sides box)
    | union a b => union (go path around a) (go path around b)
    | inter a b => inter (go path around a) (go path around b)
    | diff a b => diff (go path around a) (go path around b)
    | refused why => refused why
    | note n s =>
      if n.named then note { n with sides := n.sides.map fun (t, l) => (t, l.map (counted path)) } s else
      let inner := go (path ++ n.tags) (around ++ n.sides) s
      if n.mark = .exact then inner else note { mark := n.mark } inner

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
  have go : ∀ (s : Solid) path around, (Solid.called.go f path around s).bare = s.bare := by
    intro s
    induction s with
    | prim sides box => intros; simp [Solid.called.go, Solid.bare]
    | union a b ha hb | inter a b ha hb | diff a b ha hb =>
      intros; simp [Solid.called.go, Solid.bare, ha, hb]
    | refused why => intros; simp [Solid.called.go, Solid.bare]
    | note n s h =>
      intro path around
      simp only [Solid.called.go]
      split
      · rfl
      · split <;> simp [Solid.bare, h]
  unfold Solid.called
  split
  · rfl
  · exact go s [] []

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
