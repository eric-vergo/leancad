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

/-- `s.isOutline` is whether the recipe `s` is one shape that is made of several parts (`Note.whole`) and has no name of a feature
yet, or what is left of one where others are cut out of it or it is cut off by them. What is cut out of an outline has its ends
in the planes of the outline's, and belongs to it: a plate with holes, drawn in one sketch, has one top. -/
def isOutline : Solid → Bool
  | prim .. | refused _ | union .. => false
  | inter a _ | diff a _ => a.isOutline
  | note n s => !n.named && (n.whole || n.sides.isEmpty && s.isOutline)

/-- `s.pieces path` is the tags around each shape of the recipe `s`, in order, of those that have no name of a feature, where `s`
stands in notes with the tags `path`. An outline is one shape with what is cut out of it (`isOutline`). It is nothing where a part
is not known to be a shape of its own (`isPlain`, `Note.whole`), or where single surfaces of a part have names of their own. -/
def pieces (path : List String) : Solid → Option (List (List String))
  | prim sides _ => if isPlain sides then some [path] else none
  | union a b => both (a.pieces path) (b.pieces path)
  | inter a b | diff a b => both (a.pieces path) (if a.isOutline then (b.pieces path).map fun _ => [] else b.pieces path)
  | refused _ => some []
  | note n s =>
    if n.named then some [] else if n.whole then some [path ++ n.tags] else
    if n.sides.isEmpty then s.pieces (path ++ n.tags) else none
where both : Option (List (List String)) → Option (List (List String)) → Option (List (List String))
  | some l, some m => some (l ++ m)
  | _, _ => none

/-- What stands after the name of a face where several shapes that a feature makes have a face of that name: nothing is picked by
it. -/
def shared : String := "*"

/-- `s.origins t` is, for each part of the recipe `s`, the names that its sides got from a feature, each with the shape that has it:
its place in the recipe and its surfaces. Here `t` is what `Solid.called` makes of `s` before it marks the names of several
shapes. A shape is what an operation told the name of in one note (`around`, the innermost first); else the outline around the
part (`whole`); else the part. What is cut out of an outline, or cuts it off, is left out with the names that every part of the
outline has, as its ends do: the outline lies on one side of such a face, so nothing else has a face there. -/
def origins (s t : Solid) : List (List (String × Nat × List Surf)) := go [] none 1 s t
where
  go (around : List (Note × Nat × List Surf)) (whole : Option (Nat × List Surf)) (place : Nat) :
      Solid → Solid → List (List (String × Nat × List Surf))
    | prim sides _, note m _ => [m.sides.flatMap fun (t, l) => l.map fun a =>
        let tells := fun ((n, _) : Note × Nat × List Surf) =>
          n.sides.any fun (u, own) => (t.same u).isSome && (own.isEmpty || own.any (a.endsWith s!".{·}"))
        (a, match around.filter tells with
          | [] => whole.getD (place, sides.map (·.1))
          | n :: l => (l.getLastD n).2)]
    | union a b, union c d => go around whole (2 * place) a c ++ go around whole (2 * place + 1) b d
    | inter a b, inter c d | diff a b, diff c d =>
      let l := go around whole (2 * place) a c
      let ends := if !a.isOutline then [] else match l with
        | p@((_, outline, _) :: _) :: _ =>
          let parts := l.filter fun q => q.head?.any (·.2.1 == outline)
          (p.map (·.1)).filter fun t => parts.all fun q => q.any (·.1 == t)
        | _ => []
      l ++ (go around whole (2 * place + 1) b d).map (·.filter fun (t, _) => !ends.contains t)
    | note n s, t =>
      if n.named then [] else
      let t := if n.mark = .exact && n.remarks.isEmpty then t else match t with | note _ t => t | t => t
      if n.whole then go around (whole <|> some (place, s.surfsOf)) (2 * place) s t else
      go (if n.sides.isEmpty || whole.isSome then around else (n, place, s.surfsOf) :: around) whole (2 * place) s t
    | _, _ => []

/-- `s.isLone` is whether the recipe `s` is one part or one outline alone. -/
def isLone : Solid → Bool
  | prim .. => true
  | note n s => n.whole || s.isLone
  | _ => false

/-- `s.hasOutline` is whether an outline without the name of a feature is in the recipe `s` (`Note.whole`). -/
def hasOutline : Solid → Bool
  | prim .. | refused _ => false
  | union a b | inter a b | diff a b => a.hasOutline || b.hasOutline
  | note n s => !n.named && (n.whole || s.hasOutline)

/-- `s.sharedNames t f` is the names of the feature `f` that several shapes of the recipe `s` have in `t` (`origins`). Where each
shape is a part that has a number of its own, there are none. A name of an earlier feature that an operation carried on is
no new one. -/
def sharedNames (s t : Solid) (f : String) : List String :=
  if s.isLone || !s.hasOutline && (s.pieces []).isSome then [] else
  (((s.origins t).flatten.filter (·.1.startsWith s!"{f}.")).foldl (init := (([] : List (String × Nat × List Surf)), ([] : List String))) fun (seen, l) (t, u) =>
    match seen.lookup t with
    | none => ((t, u) :: seen, l)
    -- The same shape can stand in several places of what an operation made.
    | some v => if u.1 == v.1 || l.contains t || u.2 == v.2 then (seen, l) else (seen, t :: l)).2

/-- `s.called f` is the recipe `s` with a name of the feature `f` for every surface that has none of a feature: `f.top`,
or `f.bolt.top` where the part was tagged `bolt`. A surface that has a name of its own, as `taggedOn` gives it, keeps that
after the feature's: `f.seat`. Else it is named by its shape (`shapeNames`), or `face` where an operation made it. A
surface that has the name of a feature keeps it, with the number of the copy in it where the part was numbered
(`numbered`): `hole.3.wall`.

Where the feature makes several shapes, the faces of the first have the names above, and those of the second and third are
`f.piece2.top` and `f.piece3.top`. The number is the place in the recipe and does not depend on a size, and it stays when a
shape is added at the end. An outline is one shape, however many parts it is cut into, and what is cut out of it has the names of
that shape: `extruded` twice in one feature gives `f.top` and `f.piece2.top`. The numbers are given only where each part is known to
be a shape of its own or a part of an outline (`pieces`). A name that several shapes have all the same gets a mark at its end,
`f.top*`, and nothing is picked by it (`Brep.pickEdges`), also where only one of them shows. -/
def called (s : Solid) (f : String) : Solid :=
  if s.isNamed then s else
  let t := go (s.pieces []).isSome false [] [] [] s
  match s.sharedNames t f with
  | [] => t
  | l => t.renoted fun n => { n with sides := n.sides.map fun (t, names) =>
      (t, names.map fun a => if l.contains a then a ++ shared else a) }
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
    | inter a b => inter (go count turned before path around a)
        (go count turned (if a.isOutline then before else after count before path a) path around b)
    | diff a b => diff (go count turned before path around a)
        (go count (!turned) (if a.isOutline then before else after count before path a) path around b)
    | refused why => refused why
    | note n s =>
      if n.named then note { n with sides := n.sides.map fun (t, l) => (t, l.map (counted path)) } s else
      let path := path ++ n.tags
      -- The parts of an outline have one number, that of the outline.
      let path := if count && n.whole then placed before path else path
      let inner := go (count && !n.whole) turned before path (around ++ n.sides) s
      if n.mark = .exact && n.remarks.isEmpty then inner else note { mark := n.mark, remarks := n.remarks } inner
  /-- The tags of the parts that come before what stands after `a`. -/
  after (count : Bool) (before : List (List String)) (path : List String) (a : Solid) : List (List String) :=
    if count then before ++ (a.pieces path).getD [] else []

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

theorem Solid.bare_renoted (g : Note → Note) (s : Solid) : (s.renoted g).bare = s.bare := by
  induction s with
  | note n s h => simp only [Solid.renoted]; split <;> simp [Solid.bare, h]
  | _ => simp_all [Solid.renoted, Solid.bare]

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
  · dsimp only
    split
    · exact go s _ false [] [] []
    · rw [Solid.bare_renoted]; exact go s _ false [] [] []

theorem Solid.bare_under (s : Solid) (f : String) : (s.under f).bare = s.bare := Solid.bare_renoted _ s

theorem Solid.refusal?_renoted (g : Note → Note) (s : Solid) : (s.renoted g).refusal? = s.refusal? := by
  induction s with
  | note n s h => simp only [Solid.renoted]; split <;> simp [Solid.refusal?, h]
  | _ => simp_all [Solid.renoted, Solid.refusal?]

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
  · dsimp only
    split
    · exact go s _ false [] [] []
    · rw [Solid.refusal?_renoted]; exact go s _ false [] [] []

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
