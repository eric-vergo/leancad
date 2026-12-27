import LeanKernel.Curve

/-!
# Solids

In this file we define `Solid`, a solid given as a recipe: what is inside given surfaces, combined by union, difference
and intersection.

## Main definitions

* `LeanKernel.Surf.proper`: whether a surface's numbers are those of a surface of its kind, and its polynomial varies.
* `LeanKernel.Exactness`: how a value that the kernel reports was obtained, ordered from the least exact kind to the
  most.
* `LeanKernel.Note`: a note on a part of a recipe, with a mark of how exact its numbers are and names for it.
* `LeanKernel.Solid`: the recipe.
* `LeanKernel.Solid.holds`: whether a recipe contains a point.
* `LeanKernel.Solid.exactness`: the least mark of the notes in a recipe.
* `LeanKernel.Solid.bare`: a recipe without its notes.
* `LeanKernel.Solid.tagged`: a recipe with a note that names it.
* `LeanKernel.Solid.taggedOn`: a recipe with a name for some of its surfaces.
* `LeanKernel.Solid.withTags`: a recipe with a note of some tags, where there are any.
* `LeanKernel.Solid.withSides`: a recipe with a note of names of single surfaces, where there are any.
* `LeanKernel.Solid.unnamed`: a recipe without its names.
* `LeanKernel.Solid.withMark`: a recipe marked no more exact than a given mark.
* `LeanKernel.Solid.surfTags`: the surfaces of a recipe, each with the tags of the notes around it.
* `LeanKernel.Solid.tags`: every tag of the notes in a recipe.
* `LeanKernel.Solid.sharedTags`: the tags that every surface of a recipe carries.
* `LeanKernel.Surf.tagsIn`: the tags of a surface among the surfaces of a recipe.
* `LeanKernel.Solid.placed`: a recipe moved and scaled by a frame.
* `LeanKernel.Solid.halvesBounded`, `LeanKernel.Solid.boundedBy`: whether half-spaces, or the sides of a part, bound
  it.
* `LeanKernel.Solid.Along`, `LeanKernel.Solid.boundedAlong`, `LeanKernel.Solid.saddleBy`: how the sides of a part bound
  it along an axis, and whether half-spaces bound a saddle.
* `LeanKernel.Solid.bounded`: whether a recipe is shown to have an end.
* `LeanKernel.Rule`: a recipe over numbered surfaces.
* `LeanKernel.Solid.number`: a recipe over its numbered surfaces.

## Tags

CSG, solid, union, intersection, difference, note
-/

namespace LeanKernel

open scoped Quick

/-! ### Proper surfaces -/

/-- `s.frame` is the point the surface `s` is placed at, and the vectors it is drawn along. A plane is placed at the
origin, along its normal. -/
def Surf.frame : Surf → P3 × List P3
  | .plane n _ => (vec 0 0 0, [n])
  | .sphere c _ => (c, [])
  | .cyl c a _ | .cone c a _ | .torus c a .. | .quad c a .. | .spun c a _ | .lathe c a .. => (c, [a])
  | .tube c u w | .trough c u w | .wall c u w _ | .plate c u w _ => (c, [u, w])
  | .horn c u w m | .egg c u w m | .husk c u w m .. | .saddle c u w m | .eave c u w m | .bead c u w m _ =>
    (c, [u, w, m])

/-- `s.varies` holds when the polynomial of the surface `s` is shown not to be constant: along some line through the
point `s` is placed at, along one of its vectors, a coordinate axis, or one of its vectors plus or minus a coordinate
axis, it is a polynomial of positive degree. Its gradient is then not zero everywhere. -/
def Surf.varies (s : Surf) : Bool :=
  let (o, l) := s.frame
  let axes := [vec 1 0 0, vec 0 1 0, vec 0 0 1]
  (l ++ axes ++ l.flatMap fun v => axes.flatMap fun e => [v + e, v - e]).any fun d => (s.onLine o d).c.length > 1

/-- `s.proper` holds when the numbers of the surface `s` are those of a surface of its kind, and its polynomial is not
constant. Its vectors are not zero and span what they are said to, the semi-axes of an ellipsoid are perpendicular, its
radii and the slope of a cone are positive, and its polynomial varies (`Surf.varies`). For a parallel of a spheroid
or elliptic cylinder the semi-axes are perpendicular, the longest one is indicated, and the offset reaches at most
as far in as the normals first meet. A plate, a slope round an ellipse and a round along one have perpendicular
semi-axes, the longer first. The plate's offset is positive, the other two rise perpendicular to their ellipse, and the
round's ball fits the ellipse where that bends the most. A round along the inside needs that; of one along the outside
more is asked than it needs, since no operation makes a wider one. A turned conic's conic is proper (`Conic.proper`): it
has a point off the axis where its polynomial is zero and its gradient is not. A turned cubic is tested no further than
its vectors, so its zero set can still be empty, a line, or a surface its polynomial only touches. Every surface of a
solid that the kernel accepts is proper (`Solid.no`). -/
def Surf.proper (s : Surf) : Bool :=
  let pos := fun (x : Surd) => x.sign > 0
  let spans := fun (u w : P3) => !(u.cross w).isZero
  let ellipse := fun (u w : P3) => !w.isZero && (u.dot w).isZero && (u.dot u - w.dot w).sign ≥ 0
  let across := fun (a u w : P3) => !a.isZero && (a.dot u).isZero && (a.dot w).isZero
  (match s with
    | .plane .. => true
    | .sphere _ r2 => pos r2
    | .cyl _ a r2 => !a.isZero && pos r2
    | .cone _ a k2 => !a.isZero && pos k2
    -- A lemon is the part of the disc across the axis, so its disc must cross it.
    | .torus _ a R r => !a.isZero && !R.isZero && pos r && (pos R || pos (r + R))
    -- Somewhere along the axis, `p + q h + s h²` is positive.
    | .quad _ a p q s => !a.isZero && (pos s || pos (q * q - 4 * p * s) || s.isZero && pos p)
    | .tube _ u w | .trough _ u w | .wall _ u w _ => spans u w
    | .horn _ u w m | .saddle _ u w m => !(u.dot (w.cross m)).isZero
    -- An ellipsoid's semi-axes are perpendicular.
    | .egg _ u v w => !(u.dot (v.cross w)).isZero && (u.dot v).isZero && (v.dot w).isZero && (w.dot u).isZero
    | .husk _ u v w long s =>
      let (far, short) := if long then (w, u) else (u, w)
      -- The offset is in units of the longest semi-axis. For a cylinder the rims use u as that axis.
      ellipse far short && (s * far.dot far + short.dot short).sign ≥ 0 &&
        (if v.isZero then (u.dot u - w.dot w).sign ≥ 0
         else (u.dot v).isZero && (v.dot w).isZero && (u.dot u - v.dot v).isZero)
    | .plate _ u w s => ellipse u w && pos s
    | .eave _ u w a => ellipse u w && across a u w
    -- Its ball is no wider than the ellipse's tightest bend, `|w|² / |u|`.
    | .bead _ u w a _ => ellipse u w && across a u w && (w.dot w * w.dot w - a.dot a * u.dot u).sign ≥ 0
    | .spun _ a q => !a.isZero && q.proper
    | .lathe _ a _ v w _ => !a.isZero && !(v.1 * w.2 - v.2 * w.1).isZero) && s.varies

/-! ### Exactness -/

/-- How a value that the kernel reports was obtained, from the most exact kind to the least. -/
inductive Exactness where
  /-- By exact arithmetic alone, from the numbers of the recipe. -/
  | exact
  /-- By exact arithmetic from numbers rounded on purpose to nearby rationals, as an angle in degrees that square roots
  do not express is by `degrees`. It is exact for a solid near the one described. -/
  | rounded
  /-- With floating point in some part of it: along a curve traced in floating point, or where vertices were told apart
  by their distance (`Tol.corner`). No bound on its error is known. -/
  | approximate
deriving BEq, DecidableEq, Repr, Inhabited

instance : ToString Exactness := ⟨fun | .exact => "exact" | .rounded => "rounded" | .approximate => "approximate"⟩

/-- `a.min b` is the less exact of `a` and `b`, which is how exact a value obtained from both is. -/
def Exactness.min : Exactness → Exactness → Exactness
  | .approximate, _ | _, .approximate => .approximate
  | .rounded, _ | _, .rounded => .rounded
  | .exact, .exact => .exact

/-- `a ≤ b` holds when `a` is no more exact than `b`, that is when `a.min b` is `a`. So
`approximate < rounded < exact`. -/
instance : LE Exactness := ⟨fun a b => a.min b = a⟩

/-- `a < b` holds when `a` is less exact than `b`. -/
instance : LT Exactness := ⟨fun a b => a ≤ b ∧ ¬b ≤ a⟩

instance (a b : Exactness) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.min b = a))

instance (a b : Exactness) : Decidable (a < b) := inferInstanceAs (Decidable (a ≤ b ∧ ¬b ≤ a))

/-! ### Notes -/

/-- A note on a part of a recipe. It changes no point of the part: it says how exact the part's numbers are, and gives
the part names. The boundary of a recipe and its report are no more exact than the mark of any note in it. -/
structure Note where
  /-- How the numbers of the part were obtained. -/
  mark : Exactness := .exact
  /-- Names given to the part, as a user wrote them. -/
  tags : List String := []
  /-- Names of single surfaces of the part, each with the surface it is for, which is the same whatever way it is
  written (`Surf.same`). An operation gives them, so that a face keeps its name where the faces beside it have others. A
  surface with no name here is one that an operation made and found none for (`Solid.naming`). -/
  sides : List (Surf × List String) := []
  /-- Whether `sides` has names for every surface of the part, which a feature gave them (`Solid.called`). They then stand
  for themselves: no name in a note further out is added to them. -/
  named : Bool := false
  /-- What was assumed when the part was made and its reader should know, each in a sentence, as that a sketch was drawn
  with some of its sizes left free. A report shows them (`Solid.remarks`). -/
  remarks : List String := []
  /-- Whether the part is one shape as a user drew it, though it is made of several: an outline that was cut into convex parts.
  A feature numbers such a shape as a whole (`Solid.called`). -/
  whole : Bool := false
deriving BEq, DecidableEq, Repr, Inhabited

inductive Solid where
  /-- The points inside every surface, or outside those marked `true`. The box contains all of it. -/
  | prim (sides : List (Surf × Bool)) (box : Option Box)
  | union (a b : Solid)
  | inter (a b : Solid)
  | diff (a b : Solid)
  /-- What was requested is not a solid, and `why` gives the reason. Nothing built from it is a solid either. -/
  | refused (why : Refusal)
  /-- The solid `s` with the note `n` on it. It has the points of `s`. -/
  | note (n : Note) (s : Solid)
deriving Repr, Inhabited

namespace Solid

instance : Union Solid := ⟨union⟩
instance : Inter Solid := ⟨inter⟩
instance : SDiff Solid := ⟨diff⟩

/-- `s.holds p` holds when the recipe `s` contains the point `p`. -/
protected def holds : Solid → P3 → Bool
  | prim sides _, p => sides.all fun (s, flip) => if flip then s.side p ≥ 0 else s.side p ≤ 0
  | union a b, p => a.holds p || b.holds p
  | inter a b, p => a.holds p && b.holds p
  | diff a b, p => a.holds p && !b.holds p
  | refused _, _ => false
  | note _ s, p => s.holds p

/-- `surfsOf s` lists the surfaces that the recipe `s` is made of. -/
def surfsOf : Solid → List Surf
  | prim sides _ => sides.map (·.1)
  | union a b | inter a b | diff a b => surfsOf a ++ surfsOf b
  | refused _ => []
  | note _ s => surfsOf s

/-- `s.exactness` is the least mark of the notes in the recipe `s`, and `exact` where it has none. Every note counts,
also one on a part that turns out not to matter. -/
def exactness : Solid → Exactness
  | prim .. | refused _ => .exact
  | union a b | inter a b | diff a b => a.exactness.min b.exactness
  | note n s => n.mark.min s.exactness

/-- `s.bare` is the recipe `s` without its notes. It has the same points. -/
def bare : Solid → Solid
  | prim sides box => prim sides box
  | union a b => union a.bare b.bare
  | inter a b => inter a.bare b.bare
  | diff a b => diff a.bare b.bare
  | refused why => refused why
  | note _ s => s.bare

/-- `s.peeled` is the notes around the recipe `s`, the outermost first, and what they are around. -/
def peeled : Solid → List Note × Solid
  | note n s => let (l, t) := s.peeled; (n :: l, t)
  | s => ([], s)

/-- `s.noted l` is the recipe `s` with the notes `l` around it, the first outermost. So `t.noted t.peeled.1` puts back
the notes that `peeled` takes off. -/
def noted (s : Solid) (l : List Note) : Solid := l.foldr note s

/-- `s.tagged t` is the recipe `s` with a note that names it `t`. Every face of its boundary on a surface of `s` carries
the name (`Brep.faceTags`). -/
def tagged (s : Solid) (t : String) : Solid := note { tags := [t] } s

/-- `s.withTags l` is the recipe `s` with a note of the tags `l` around it, or `s` itself where `l` is empty. -/
def withTags (s : Solid) (l : List String) : Solid := if l.isEmpty then s else note { tags := l } s

/-- `s.withMark m` is the recipe `s` with a note of the mark `m` around it, or `s` itself where its notes already
make it no more exact than `m` (`Solid.exactness`), as where `m` is `exact`. It has the points of `s`. A report is
no more exact than any mark in its recipe, so this can lower the mark of a report and never raise it. An operation that
builds a recipe from a boundary it read, or from an angle that was rounded, marks what it makes so; a recipe that takes
a number rounded before it entered, as a coordinate made from `degrees`, says so with `withMark .rounded`. -/
def withMark (s : Solid) (m : Exactness) : Solid := if s.exactness ≤ m then s else note { mark := m } s

/-- `s.withSides l` is the recipe `s` with a note around it of the names `l` of single surfaces, or `s` itself where `l`
is empty. -/
def withSides (s : Solid) (l : List (Surf × List String)) : Solid := if l.isEmpty then s else note { sides := l } s


/-- `t.tagsIn l` is the tags of the surfaces of `l` that are the surface `t` (`Surf.same`), each tag once, in the order
of `l`. With `l` a recipe's `Solid.surfTags`, a surface that `Table.put` merged from several parts carries the tags of
each. -/
def _root_.LeanKernel.Surf.tagsIn (t : Surf) (l : List (Surf × List String)) : List String :=
  (l.filter fun (u, tags) => !tags.isEmpty && (t.same u).isSome).flatMap (·.2) |>.eraseDups

/-- `s.surfTags` is every surface written in the recipe `s`, in the order of the recipe, each with the tags of the notes
around the part it bounds, the outermost first: those of the whole part, and those of the surface itself
(`Note.sides`). -/
def surfTags (s : Solid) : List (Surf × List String) := go (fun _ => []) s
where
  /-- `go above s` is `surfTags s` with the tags that `above` gives a surface in front of the surface's own. -/
  go (above : Surf → List String) : Solid → List (Surf × List String)
    | prim sides _ => sides.map fun (t, _) => (t, above t)
    | union a b | inter a b | diff a b => go above a ++ go above b
    | refused _ => []
    | note n s => go (fun t => if n.named then t.tagsIn n.sides else above t ++ n.tags ++ t.tagsIn n.sides) s

/-- `s.sideTags` is the names of single surfaces in the notes of the recipe `s` (`Note.sides`), in the order of the
recipe. -/
def sideTags : Solid → List (Surf × List String)
  | prim .. | refused _ => []
  | union a b | inter a b | diff a b => a.sideTags ++ b.sideTags
  | note n s => n.sides ++ s.sideTags

/-- `s.tags` is every tag of the notes in the recipe `s`, each once, in the order of the recipe. -/
def tags : Solid → List String
  | prim .. | refused _ => []
  | union a b | inter a b | diff a b => (a.tags ++ b.tags).eraseDups
  | note n s => (n.tags ++ n.sides.flatMap (·.2) ++ s.tags).eraseDups

/-- `s.remarks` is the remarks of the notes in the recipe `s` (`Note.remarks`), each once, in the order of the recipe. -/
def remarks : Solid → List String
  | prim .. | refused _ => []
  | union a b | inter a b | diff a b => (a.remarks ++ b.remarks).eraseDups
  | note n s => (n.remarks ++ s.remarks).eraseDups

/-- `s.withRemarks l` is the recipe `s` with a note of the remarks `l` around it, or `s` itself where `l` is empty. -/
def withRemarks (s : Solid) (l : List String) : Solid := if l.isEmpty then s else note { remarks := l } s

/-- `s.renoted g` is the recipe `s` with each note `n` in it replaced by `g n`, or left out where that says nothing. -/
def renoted (g : Note → Note) : Solid → Solid
  | prim sides box => prim sides box
  | union a b => union (a.renoted g) (b.renoted g)
  | inter a b => inter (a.renoted g) (b.renoted g)
  | diff a b => diff (a.renoted g) (b.renoted g)
  | refused why => refused why
  | note n s => if g n = {} then s.renoted g else note (g n) (s.renoted g)

/-- `s.unnamed` is the recipe `s` without its names. It keeps its marks and its remarks. -/
def unnamed (s : Solid) : Solid := s.renoted fun n => { mark := n.mark, remarks := n.remarks }

/-- `s.oriented` is every surface written in the recipe `s`, with whether the recipe has its solid outside of it. -/
def oriented : Solid → List (Surf × Bool)
  | prim sides _ => sides
  | union a b | inter a b => a.oriented ++ b.oriented
  | diff a b => a.oriented ++ b.oriented.map fun (t, flip) => (t, !flip)
  | refused _ => []
  | note _ s => s.oriented

/-- `s.faced` is every surface written in the recipe `s`, as it faces out of the solid (`Surf.facingOut`). A question about
faces that reads no boundary is asked about these. -/
def faced (s : Solid) : List Surf := s.oriented.map fun (t, flip) => t.facingOut !flip

/-- `misnamed faces pick` is a surface of `faces` that `pick` accepts the other way round (`Surf.flipped`), where it accepts
none as they are. That is how a recipe goes wrong which names the wall of a hole by the direction out of the hole. -/
protected def misnamed (faces : List Surf) (pick : Surf → Bool) : Option Surf :=
  if faces.any pick then none else faces.find? fun t => pick t.flipped

/-- What an operation is refused with where `misnamed` gives the surface `t`. -/
def misnamedWhy (t : Surf) : Refusal :=
  { kind := .invalid, operands := [.surf t],
    why := s!"no face is picked, but {t.told} would be the other way round; each face is asked about as it faces out of the \
      solid, so the wall of a hole faces into the hole: turn the direction round" }

/-- `turnedRight faces pick` refuses where `pick` accepts none of `faces` but would accept one the other way round. A
question that accepts none either way is let through: `fun _ => false` is how an operation is told of no face. -/
def turnedRight (faces : List Surf) (pick : Surf → Bool) : Res Unit :=
  match Solid.misnamed faces pick with
  | some t => throwThe Refusal (misnamedWhy t)
  | none => pure ()

/-- `missed faces pick` is what an operation that needs a face is refused with where `pick` accepts none of `faces`. -/
protected def missed (faces : List Surf) (pick : Surf → Bool) : Option Refusal :=
  if faces.any pick then none else match Solid.misnamed faces pick with
    | some t => some (misnamedWhy t)
    | none => some { kind := .invalid, why := "no face is picked, so check which faces `pick` accepts" }

/-- `s.sharedTags` is the tags that every surface of the recipe `s` carries (`surfTags`), each once. It is empty where
`s` has no surface. -/
def sharedTags (s : Solid) : List String :=
  match s.surfTags with
  | [] => []
  | (_, l) :: rest => l.eraseDups.filter fun t => rest.all (·.2.contains t)

/-- `r.markedAs s` is the recipe `r`, built from numbers read out of the recipe `s`, with a note around it of the mark
and the remarks of `s`, of the tags that every surface of `s` carries (`sharedTags`) and of the other tags of each
surface `t`, on the surfaces `to t` of `r` that its face goes to. It has no note where all of that says nothing. A tag
on only some surfaces of `s` is given up where `to` tells none for them. -/
def markedAs (r s : Solid) (to : Surf → List Surf := fun _ => []) : Solid :=
  let shared := s.sharedTags
  let sides := s.surfTags.flatMap fun (t, l) =>
    let own := l.filter (!shared.contains ·)
    if own.isEmpty then [] else (to t).map (·, own)
  let n : Note := { mark := s.exactness, tags := shared, sides, remarks := s.remarks }
  if n == {} then r else note n r

/-- `n.moved to` is the note `n` for a part whose surfaces have moved, each surface `t` to the surfaces `to t`. The names
of a surface that goes nowhere are given up, so it is no longer taken to name every surface. -/
def _root_.LeanKernel.Note.moved (n : Note) (to : Surf → List Surf) : Note :=
  { n with sides := n.sides.flatMap fun (t, l) => (to t).map (·, l), named := false }

/-! ### Placing -/

/-- `s.mapped f g` is the recipe `s` with each surface transformed by `f`, also in its notes, and each box by `g`. -/
def mapped (f : Surf → Res (Surf × Bool)) (g : Box → Box) : Solid → Res Solid
  | prim sides box => do
    return prim (← sides.mapM fun (s, flip) => do let (t, turn) ← f s; return (t, flip != turn)) (box.map g)
  | union a b => do return union (← a.mapped f g) (← b.mapped f g)
  | inter a b => do return inter (← a.mapped f g) (← b.mapped f g)
  | diff a b => do return diff (← a.mapped f g) (← b.mapped f g)
  | refused why => throwThe Refusal why
  | note n s => do
    return note { n.moved fun t => match f t with | .ok (u, _) => [u] | .error _ => [] with named := n.named } (← s.mapped f g)

/-- `V3.way i j k v` is `x·i + y·j + z·k`, where `v` is `(x, y, z)`. -/
def _root_.LeanKernel.V3.way {α : Type} [Arith α] (i j k v : V3 α) : V3 α := i.smul v.x + j.smul v.y + k.smul v.z

/-- `s.placed o i j k l2 l` is the surface `s` transformed by the frame at `o` of three mutually perpendicular vectors
`i`, `j` and `k` of equal length `l`, with `l2` its square. -/
def _root_.LeanKernel.Surf.placed (s : Surf) (o i j k : P3) (l2 l : Surd) : Surf :=
  let way := V3.way i j k
  let at_ := fun (p : P3) => o + way p
  match s with
  | .plane n d => let m := way n; .plane m (d * l2 + m.dot o)
  | .sphere c r2 => .sphere (at_ c) (r2 * l2)
  | .cyl c a r2 => .cyl (at_ c) (way a) (r2 * l2)
  | .cone c a k2 => .cone (at_ c) (way a) k2
  | .torus c a R r => .torus (at_ c) (way a) (R * l) (r * l)
  | .quad c a p q s => .quad (at_ c) (way a) (p * l2) (q * l2) (s * l2)
  | .tube c u w => .tube (at_ c) (way u) (way w)
  | .trough c u w => .trough (at_ c) (way u) (way w)
  | .wall c v w b => .wall (at_ c) (way v) (way w) b
  | .horn c u w m => .horn (at_ c) (way u) (way w) (way m)
  | .egg c u v w => .egg (at_ c) (way u) (way v) (way w)
  | .husk c u v w long s => .husk (at_ c) (way u) (way v) (way w) long s
  | .plate c u w s => .plate (at_ c) (way u) (way w) s
  | .eave c u w a => .eave (at_ c) (way u) (way w) (way a)
  | .bead c u w a outer => .bead (at_ c) (way u) (way w) (way a) outer
  | .spun c a q => .spun (at_ c) (way a) ⟨q.xx, q.xy * l, q.yy * l2, q.x * l, q.y * l2, q.o * l2⟩
  -- Its heights are in units of its axis, which is scaled by the same factor, so they stay as they are.
  | .lathe c a o v w b => .lathe (at_ c) (way a) (o.1 * l, o.2) (v.1 * l, v.2) (w.1 * l, w.2) b
  | .saddle c u v w => .saddle (at_ c) (way u) (way v) (way w)

/-- `s.placed o i j k` is `s` with `(x, y, z)` mapped to `o + x·i + y·j + z·k`, where `i`, `j` and `k` are of equal
length and mutually perpendicular. Their length scales the solid. -/
def placed (s : Solid) (o i j k : P3) : Res Solid := do
  let l2 := i.dot i
  if j.dot j != l2 || k.dot k != l2 || !(i.dot j).isZero || !(j.dot k).isZero || !(k.dot i).isZero then
    refuseIn "placed" .invalid s!"placed by a frame that is not square: its axes {i}, {j} and {k} have to be at right angles and of one length" [.point i, .point j, .point k]
  if l2.isZero then
    refuseIn "placed" .invalid "placed by a frame of no length, which is no placement: a solid is not scaled by 0" [.point i, .point j, .point k]
  let l ← rootOf "a frame's length" l2
  let box := fun (b : Box) =>
    let v := b.ivs
    let of := fun (o x y z : Surd) => Iv.ofSurd o + v.x * Iv.ofSurd x + v.y * Iv.ofSurd y + v.z * Iv.ofSurd z
    let x := of o.x i.x j.x k.x
    let y := of o.y i.y j.y k.y
    let z := of o.z i.z j.z k.z
    (⟨(x.lo, y.lo, z.lo), (x.hi, y.hi, z.hi)⟩ : Box)
  s.mapped (fun s => .ok (s.placed o i j k l2 l, false)) box

/-- `r.scaledBy k` is the refusal `r` about a solid scaled by `1 / k`, made about the solid itself: its surfaces and
points scaled by `k`, which is positive. Its numbers and measures are left out, since what they measure is not known. -/
def _root_.LeanKernel.Refusal.scaledBy (r : Refusal) (k : Surd) : Refusal :=
  { r with operands := r.operands.filterMap fun
    | .surf s => some (.surf (s.placed (vec 0 0 0) (vec k 0 0) (vec 0 k 0) (vec 0 0 k) (k * k) k))
    | .point p => some (.point (p.smul k))
    | _ => none }

/-- `r.asIn s` is the refusal `r` with each surface it is about written as the recipe `s` writes it, where `s` has it. -/
def _root_.LeanKernel.Refusal.asIn (r : Refusal) (s : Solid) : Refusal :=
  { r with operands := r.operands.map fun
    | .surf t => .surf ((s.surfsOf.find? fun u => (t.same u).isSome).getD t)
    | o => o }

/-- What the sentence of a refusal writes for the operand, where it is a surface or a point. -/
def _root_.LeanKernel.Refusal.Operand.told? : Refusal.Operand → Option String
  | .surf s => some s.told
  | .point p => some (toString p)
  | _ => none

/-- `r.atSize k s` is the refusal `r` about the recipe `s` scaled by `1 / k`, made about `s` itself: its surfaces and
points are those of `s` (`Refusal.scaledBy`, `Refusal.asIn`), and its sentence names each as it is in `s`. -/
def _root_.LeanKernel.Refusal.atSize (r : Refusal) (k : Surd) (s : Solid) : Refusal :=
  let back := (r.scaledBy k).asIn s
  let names := ((r.operands.filterMap (·.told?)).zip (back.operands.filterMap (·.told?))).eraseDups
  -- The longest first, since a surface is written with the points it goes through. A name that is put in is not read
  -- again: each is first replaced by a sign of its own.
  let names := (names.mergeSort fun a b => b.1.length ≤ a.1.length).zipIdx
  let sign := fun (i : Nat) => s!"\x00{i}\x00"
  back.reworded fun why =>
    names.foldl (fun w ((_, new), i) => w.replace (sign i) new) (names.foldl (fun w ((old, _), i) => w.replace old (sign i)) why)

def moved (s : Solid) (o : P3) : Res Solid :=
  (s.placed o (vec 1 0 0) (vec 0 1 0) (vec 0 0 1)).calledAs "moved" "placed"
def scaled (s : Solid) (k : Surd) : Res Solid :=
  (s.placed (vec 0 0 0) (vec k 0 0) (vec 0 k 0) (vec 0 0 k)).calledAs "scaled" "placed"

/-- `s.extent` is a box that contains `s`, where its parts give one. For a union, there is one only where both parts
have one. -/
def extent : Solid → Option Box
  | .prim _ b => b
  | .union a b => do return (← a.extent).join (← b.extent)
  | .inter a b => a.extent <|> b.extent
  | .diff a _ => a.extent
  | .refused _ => none
  | .note _ s => s.extent

/-- The boxes of those of its parts that have one. They indicate the scale of the object, and may not contain it. -/
def boxes : Solid → List Box
  | .prim _ b => b.toList
  | .union a b | .inter a b | .diff a b => a.boxes ++ b.boxes
  | .refused _ => []
  | .note _ s => s.boxes

/-- `s.no` is the reason why `s` is not a solid, if any part of it was refused or is bounded by a surface whose numbers
are not well formed (`Surf.fits`) or that is not proper (`Surf.proper`). -/
def no : Solid → Option Refusal
  | .prim sides _ => (sides.find? fun (s, _) => !s.fits || !s.proper).map fun (s, _) =>
    if s.fits then
        { kind := .invalid, why := s!"{s.told} whose numbers are not those of a surface of its kind: a size, a radius or a distance of 0 or less gives one",
          operands := [.surf s] }
    else
        { kind := .invalid,
          why := s!"{s.told} with a number that is not well formed, as a root of a number below zero is not",
          operands := [.surf s] }
  | .union a b | .inter a b | .diff a b => a.no <|> b.no
  | .refused why => some why
  | .note _ s => s.no

/-- `s.taggedOn pick t` is the recipe `s` with the name `t` on those of its surfaces that `pick` accepts, as
`(block o p).taggedOn (facing (vec 0 0 1) 1) "top"` names the top of a block (`Solid.facing`). It asks about each as it
faces out of the solid (`Solid.faced`), and is refused where `pick` accepts none. The name goes on the whole surface,
so where `s` has faces on one plane that look opposite ways, both take it. -/
def taggedOn (s : Solid) (pick : Surf → Bool) (t : String) : Solid :=
  if s.no.isSome then s else match Solid.missed s.faced pick with
    | some why => refused (why.asked "taggedOn" s!"the name {t}")
    | none => s.withSides ((s.oriented.filter fun (u, flip) => pick (u.facingOut !flip)).map fun (u, _) => (u, [t]))

/-! ### Recipes with an end -/

/-- `eliminate c rows` is a list of half-spaces `n · x ≤ d` that every point in all of the half-spaces `rows` lies in,
with no term along the coordinate `c`: the rows with `c n` zero, and each sum of a row with `c n` above zero and a row
with `c n` below zero, each times the other's coefficient, which cancels it (Fourier–Motzkin elimination). It has a
point in it exactly where `rows` has one there, whatever the coordinate `c`. -/
def eliminate (c : P3 → Surd) (rows : List (P3 × Surd)) : List (P3 × Surd) :=
  let up := rows.filter fun (n, _) => (c n).sign > 0
  let down := rows.filter fun (n, _) => (c n).sign < 0
  rows.filter (fun (n, _) => (c n).sign = 0) ++ up.flatMap fun (n, d) => down.map fun (m, e) =>
    (n.smul (-c m) + m.smul (c n), d * -c m + e * c n)

/-- Among rows whose coefficients along `w` have the same nonzero sign, keep one with least and one with greatest
coefficient along `c` after division by the absolute value of the coefficient along `w`. At a tie keep the tighter
bound. Compare by cross multiplication. -/
def extremeRows (c w : P3 → Surd) (rows : List (P3 × Surd)) : List (P3 × Surd) :=
  match rows with
  | [] => []
  | r :: rest =>
    let pick := fun (high : Bool) (a b : P3 × Surd) =>
      let x := (w a.1).abs
      let y := (w b.1).abs
      let k := (c b.1 * x - c a.1 * y).sign
      if (if k = 0 then (b.2 * x).lt (a.2 * y) else decide (k > 0) == high) then b else a
    [rest.foldl (pick false) r, rest.foldl (pick true) r]

/-- Rows needed to test for bounds along `c` when eliminating the last other coordinate `w`. Each pair of opposite
signs along `w` gives, up to a positive factor, the sum of two rows scaled to coefficients `1` and `-1`. The least
and greatest coefficients along `c` in those sums come from the extremes of both lists. If the sums do not have
both signs, a zero coefficient can only be an extreme, where the tightest bounds detect a contradiction. This
keeps the second elimination from forming a list of size quartic in the number of planes. -/
def lastRows (c w : P3 → Surd) (rows : List (P3 × Surd)) : List (P3 × Surd) :=
  rows.filter (fun r => (w r.1).isZero) ++
    extremeRows c w (rows.filter fun r => (w r.1).sign > 0) ++
    extremeRows c w (rows.filter fun r => (w r.1).sign < 0)

/-- A contradiction or a bound of each sign after all coordinates but `c` have been eliminated. -/
def axisBounded (c : P3 → Surd) (l : List (P3 × Surd)) : Bool :=
  (l.any fun (n, d) => (c n).sign = 0 && d.sign < 0) ||
    (l.any fun (n, _) => (c n).sign > 0) && l.any fun (n, _) => (c n).sign < 0

/-- `halvesBounded rows` holds when the points in all of the half-spaces `n · x ≤ d` of `rows` lie between two bounds in
each coordinate, or there are none. For each coordinate, it eliminates the other two (`eliminate`, `lastRows`). What is left
bounds that coordinate from above where a half-space has a positive coefficient for it, from below where one has a
negative one, and shows that no point is in them all where a half-space has no coefficient and a negative `d`. This
decides exactly whether the points are bounded. -/
def halvesBounded (rows : List (P3 × Surd)) : Bool :=
  let axes : List ((P3 → Surd) × (P3 → Surd) × (P3 → Surd)) :=
    [(V3.x, V3.y, V3.z), (V3.y, V3.z, V3.x), (V3.z, V3.x, V3.y)]
  axes.all fun (c, u, w) =>
    axisBounded c (eliminate w (lastRows c w (eliminate u rows)))

/-- `feasible rows budget` holds when some point is in all of the half-spaces `n · x ≤ d` of `rows`, or may be: when, after
the first two coordinates are eliminated (`eliminate`), no half-space with no coefficient for the third has a negative
bound, and the least bound from above on the third is not below the greatest bound from below. That comparison is what
eliminating the third would give, without the product of the rows above and below that it would make. Each elimination
makes a half-space for each pair of one with a positive and one with a negative coefficient; where either would make
more than `budget`, it holds without eliminating, which is the answer that asks least of what follows. Where `strict`
holds, the half-spaces are open, `n · x < d`, and so are the comparisons. -/
def feasible (rows : List (P3 × Surd)) (budget : Nat := 4096) (strict : Bool := false) : Bool :=
  let fits := fun (d : Surd) => if strict then decide (d.sign > 0) else decide (d.sign ≥ 0)
  let size := fun (c : P3 → Surd) (l : List (P3 × Surd)) =>
    (l.filter fun (n, _) => (c n).sign > 0).length * (l.filter fun (n, _) => (c n).sign < 0).length +
      (l.filter fun (n, _) => (c n).sign = 0).length
  if size V3.x rows > budget then true else
  let x := eliminate V3.x rows
  if size V3.y x > budget then true else
  let l := eliminate V3.y x
  let up := l.filterMap fun (n, d) => if n.z.sign > 0 then some (d / n.z) else none
  let down := l.filterMap fun (n, d) => if n.z.sign < 0 then some (d / n.z) else none
  let least := up.foldl (fun x y => if y.lt x then y else x) <$> up.head?
  let greatest := down.foldl (fun x y => if x.lt y then y else x) <$> down.head?
  (l.all fun (n, d) => n.z.sign ≠ 0 || fits d) && match least, greatest with
    | some hi, some lo => fits (hi - lo)
    | _, _ => true

/-- `boundedAbove f rows budget` holds when `f · x` is shown to be bounded above on the points in all of the half-spaces
`n · x ≤ d` of `rows`: when there are none, or when no direction `r` that all of them keep (`n · r ≤ 0`) has `f · r`
above zero. Where some point is in all of them, those points are a point of a bounded polyhedron plus such a direction
(Minkowski–Weyl), so this decides exactly, except where `feasible` runs past its `budget`, where that check gives no bound. -/
def boundedAbove (f : P3) (rows : List (P3 × Surd)) (budget : Nat := 4096) : Bool :=
  !feasible rows budget || !feasible ((-f, -1) :: rows.map fun (n, _) => (n, 0)) budget

/-- `s.closes` holds where the inside of the surface `s` is bounded by itself: that of a ball, an ellipsoid, a torus, a quadric that
closes (`ρ² ≤ p + q h + s h²` with `s` below zero), an ellipse turned about an axis, the points near a flat elliptical plate,
or a surface at a distance from an ellipsoid whose three semi-axes span space. -/
def _root_.LeanKernel.Surf.closes : Surf → Bool
  | .sphere .. | .egg .. | .torus .. => true
  | .quad _ _ _ _ k => k.sign < 0
  -- The inside of a turned conic is where the conic is not positive at the distance from the axis and the height.
  | .spun _ _ q => q.xx.sign > 0 && (4 * q.xx * q.yy - q.xy * q.xy).sign > 0
  | .plate .. => true
  -- Inside, the three coordinates along its semi-axes are bounded, and so is a point where they span space.
  | .husk _ u v w _ _ => !v.isZero && !(u.dot (v.cross w)).isZero
  | _ => false

/-- `signBounded rows c u w` holds when, after the coordinates `u` and `w` are eliminated from the half-spaces `rows`
(`eliminate`), one of those left bounds the coordinate `c` from above and one from below. It does not depend on the
bounds `d` of `rows`, so it holds as well where they are other numbers. -/
def signBounded (rows : List (P3 × Surd)) (c u w : P3 → Surd) : Bool :=
  let l := eliminate w (lastRows c w (eliminate u rows))
  (l.any fun (n, _) => (c n).sign > 0) && l.any fun (n, _) => (c n).sign < 0

/-- `halvesOf sides` is the half-spaces `n · x ≤ d` of the planes among `sides`, each turned about where it is marked
`true`. -/
def halvesOf (sides : List (Surf × Bool)) : List (P3 × Surd) :=
  sides.filterMap fun (s, flip) => match s with
    | .plane n d => some (if flip then (-n, -d) else (n, d))
    | _ => none

/-- `ended sides` is `sides` with a plane more for each slope round an ellipse (`Surf.eave`) of which they keep what is outside the elliptic cylinder that
stands on its ellipse. Above the ellipse the slope is within that cylinder, so the points kept are below it. -/
def ended (sides : List (Surf × Bool)) : List (Surf × Bool) :=
  sides ++ sides.filterMap fun (s, flip) => match s with
    | .eave c u w a =>
      if !flip && sides.any (fun (t, flip) => match t with
        | .tube b u' w' => flip && u == u' && w == w' && ((b - c).cross a).isZero
        | _ => false) then some (.plane a (a.dot c), false) else none
    | _ => none

/-- How a side bounds the points it keeps along a direction `a`: their height, `a · x`, and their distance from a line
along `a` (`Along.of`). -/
structure Along where
  /-- It keeps them within a distance of a line along `a`. -/
  near : Bool := false
  /-- It keeps them within a distance of a line along `a` wherever their height is bounded. -/
  ring : Bool := false
  /-- It bounds their height from above. -/
  up : Bool := false
  /-- It bounds their height from below. -/
  down : Bool := false
  /-- It bounds their height from above wherever their distance from a line along `a` is bounded. -/
  upNear : Bool := false
  /-- It bounds their height from below wherever their distance from a line along `a` is bounded. -/
  downNear : Bool := false

/-- `Along.of a (s, flip)` is how the inside of the surface `s`, or its outside where `flip` holds, bounds the points it
keeps along the direction `a` (`Along`). A surface other than a plane is read only where its own axis `b` is
parallel to `a` and neither is zero. Its height `h` along `b` is then the height along `a` times a number and plus
another, and its distance `ρ` from its axis is a distance from a line along `a`.

* A half-space bounds the height from above where its normal leans along `a`, and from below where it leans against
  it; wherever the distance is bounded, and whatever it is where the normal is parallel to `a`.
* The inside of a cylinder, an elliptic one, or a surface at a distance from an elliptic one, keeps the points near.
* The inside of a cone is one nappe, `ρ ≤ k h` with `h ≥ 0`, so it bounds the height from below, and keeps the points
  near where that is bounded. Its outside bounds the height from above where the distance is bounded.
* The inside of a quadric, `ρ² ≤ p + q h + s h²`, keeps the points near where the height is bounded, and everywhere
  where `s` and `q` are zero. Where `s` is zero and `q` is not, `q h ≥ -p` bounds the height on one side. Its
  outside, `ρ² ≥ p + q h + s h²`, bounds the height where the distance is bounded: on both sides where `s` is above
  zero, and on one where `s` is zero and `q` is not.
* A turned conic is `Q(ρ, h) = xx ρ² + xy ρ h + yy h² + x ρ + y h + o ≤ 0` inside and `≥ 0` outside; outside is
  read as the inside of `-Q`. Where `xx` is above zero, it keeps the points near where the height is bounded. Where
  `yy` is above zero, it bounds the height on both sides where the distance is bounded. Where `xy` and `yy` are
  zero, `y h ≤ -(xx ρ² + x ρ + o)` bounds the height on one side, where the distance is bounded, and everywhere where
  `xx` is above zero.

Other surfaces are not read. -/
def Along.of (a : P3) : Surf × Bool → Along
  | (s, flip) =>
    let par := fun (b : P3) => !a.isZero && !b.isZero && (b.cross a).isZero
    -- What bounds the height along `b` from above bounds the height along `a` from below where `b` points against it.
    let turned := fun (b : P3) (r : Along) =>
      if (b.dot a).sign < 0 then
        { r with up := r.down, down := r.up, upNear := r.downNear, downNear := r.upNear }
      else r
    match s with
    | .plane n _ =>
      let n := if flip then -n else n
      let k := (n.dot a).sign
      { up := k > 0 && par n, down := k < 0 && par n, upNear := k > 0, downNear := k < 0 }
    | .cyl _ b _ => { near := !flip && par b }
    | .tube _ u w => { near := !flip && par (u.cross w) }
    | .husk _ u v w _ _ => { near := !flip && v.isZero && par (u.cross w) }
    | .cone _ b _ =>
      if !par b then {} else turned b (if flip then { upNear := true } else { ring := true, down := true })
    | .quad _ b _ q s => if !par b then {} else turned b <|
      if flip then { upNear := s.sign > 0 || s.isZero && q.sign > 0, downNear := s.sign > 0 || s.isZero && q.sign < 0 }
      else { near := s.isZero && q.isZero, ring := true, up := s.isZero && q.sign < 0, down := s.isZero && q.sign > 0 }
    | .spun _ b c => if !par b then {} else turned b <|
      let k : Surd := if flip then -1 else 1
      let (xx, yy, x, y) := ((k * c.xx).sign, (k * c.yy).sign, (k * c.x).sign, (k * c.y).sign)
      let flat := c.xy.isZero && yy = 0
      -- An ellipse, or a parabola that opens towards the axis, ends at some distance from it.
      { near := yy > 0 && ((4 * c.xx * c.yy - c.xy * c.xy).sign > 0 || xx = 0 && c.xy.isZero && x > 0)
        ring := xx > 0
        up := xx > 0 && flat && y > 0
        down := xx > 0 && flat && y < 0
        upNear := yy > 0 || flat && y > 0
        downNear := yy > 0 || flat && y < 0 }
    | _ => {}

/-- `axesOf sides` is the axes of those of `sides` that are turned about an axis or drawn along one. -/
def axesOf (sides : List (Surf × Bool)) : List P3 :=
  sides.filterMap fun (s, _) => match s with
    | .cyl _ a _ | .cone _ a _ | .quad _ a .. | .spun _ a _ => some a
    | .tube _ u w | .husk _ u _ w _ _ => some (u.cross w)
    | _ => none

/-- `boundedAlong sides a` holds when the sides bound the points they keep along the direction `a` (`Along.of`): where
one keeps them near a line along `a` and others bound their height above and below wherever they are near it, or where
one keeps them near it wherever their height is bounded and others bound their height above and below. -/
def boundedAlong (sides : List (Surf × Bool)) (a : P3) : Bool :=
  let l := sides.map (Along.of a)
  l.any (·.near) && l.any (fun r => r.up || r.upNear) && l.any (fun r => r.down || r.downNear) ||
    l.any (·.ring) && l.any (·.up) && l.any (·.down)

/-- `saddleBy sides` holds where one of `sides` keeps the points below a saddle, `z ≤ x y` in the coordinates
`c + x u + y v + z w` it is drawn in, or above it, `z ≥ x y`, where it is marked `true`, and the half-spaces among
`sides`, in those coordinates, bound `x` and `y` (`signBounded`), and bound `z` on its other side wherever `z` is
bounded on the side of the saddle. Where `x` and `y` are bounded, so is `x y`, and so `z` is bounded on that side. -/
def saddleBy (sides : List (Surf × Bool)) : Bool :=
  sides.any fun (s, flip) => match s with
    | .saddle c u v w =>
      let rows := (halvesOf sides).map fun (n, d) => (vec (n.dot u) (n.dot v) (n.dot w), d - n.dot c)
      signBounded rows V3.x V3.y V3.z && signBounded rows V3.y V3.z V3.x &&
        signBounded ((vec 0 0 (if flip then -1 else 1), 0) :: rows) V3.z V3.x V3.y
    | _ => false

/-- `endsWithin sides` holds where one of `sides` keeps the inside of a cubic cylinder or a turned cubic that
the half-spaces of the planes among `sides` cut off. In the coordinates `X` and `Y` in which a cubic's polynomial is
`Y² - X (X + b)²` (`Surf.wall`, `Surf.lathe`), its inside is where `X ≥ 0` and `Y² ≤ X (X + b)²`, so `Y` is bounded
wherever `X` is.

* A cubic cylinder, where the half-spaces bound `X` from above (`boundedAbove`) and cut both ways along its axis.
  Then `X` and `Y` are bounded, and so is the distance along the axis.
* A turned cubic whose `X` does not grow with the distance from the axis, where the half-spaces bound from above the
  part of `X` that grows with the height (`boundedAbove`). Then `X` is bounded, so `Y` is, and so are the distance
  from the axis and the height. -/
def endsWithin (sides : List (Surf × Bool)) : Bool :=
  let halves := halvesOf sides
  sides.any fun (s, flip) => match s, flip with
    -- `X` is the coordinate along `v` that `Surf.flat` gives, a positive multiple of `m · x`.
    | .wall _ v w _, false =>
      let a := v.cross w
      let m := w.cross a
      boundedAbove (m.smul (v.dot m)) halves && halves.any (fun (n, _) => (n.dot a).sign > 0) &&
        halves.any fun (n, _) => (n.dot a).sign < 0
    -- `X` is `k (w₂ ρ - w₁ h)` and a constant, with `k` the inverse of `v₁ w₂ - v₂ w₁` (`Surf.lathed`).
    | .lathe _ a _ v w _, false =>
      let det := v.1 * w.2 - v.2 * w.1
      !det.isZero && (w.2 * det).sign ≤ 0 && boundedAbove (a.smul (-(w.1 * det))) halves
    | _, _ => false

/-! #### Directions at infinity

Points of a part that go farther and farther out have, some of them, a limit of the directions they lie in. Each side of the
part says something of that limit, from the terms of the highest degree in it: the inside of a cylinder leaves only the two
directions of its axis, and that of a cone those of the cone. So a part is bounded where its sides leave no direction
together. -/

/-- The directions `x u + y w + z m` with `x² / a + y² / b ≤ z²` and `z ≥ 0`, for vectors `u`, `w`, `m` that span space
and positive numbers `a` and `b`. -/
structure Nappe where
  u : P3
  w : P3
  m : P3
  a : Surd
  b : Surd

/-- Some of the directions: those `r` with `n · r ≤ 0` for each `n` of `rows` that lie in each of `cones`. -/
structure Ways where
  rows : List P3 := []
  cones : List Nappe := []

/-- `Ways.along a` is the two directions of a line along `a`, which is not zero. -/
def Ways.along (a : P3) : Ways :=
  let u := a.cross (vec 1 0 0); let v := a.cross (vec 0 1 0); let w := a.cross (vec 0 0 1)
  { rows := [u, -u, v, -v, w, -w] }

/-- `Nappe.round a s` is the directions of the cone about `a` whose distance from `a` is at most `√s` where their part along `a` is `a`
itself. -/
def Nappe.round (a : P3) (s : Surd) : Nappe :=
  let u := if (a.cross (vec 1 0 0)).isZero then a.cross (vec 0 1 0) else a.cross (vec 1 0 0)
  let w := a.cross u
  ⟨u, w, a, s / u.dot u, s / w.dot w⟩

/-- `Ways.of (s, flip)` is lists of directions, of which one holds each limit of the directions of points of the inside of `s`, or of its
outside where `flip` holds, that go farther and farther out. It is empty where there are no such points, and one list of all
directions where the side is not read. -/
def Ways.of : Surf × Bool → List Ways
  | (.plane n _, flip) => [{ rows := [if flip then -n else n] }]
  | (.cyl _ a _, false) => [along a]
  | (.tube _ u w, false) => [along (u.cross w)]
  | (.cone _ a k2, false) => [{ cones := [.round a (k2 * a.dot a)] }]
  | (.quad _ a _ q s, false) =>
    if s.sign < 0 then [] else
      if s.sign > 0 then [{ cones := [.round a s] }, { cones := [.round (-a) s] }] else
        if q.isZero then [along a] else [{ along a with rows := a.smul (-q) :: (along a).rows }]
  | (.horn _ u w m, false) => [{ cones := [⟨u, w, m, 1, 1⟩] }, { cones := [⟨u, w, -m, 1, 1⟩] }]
  -- `x² ≤ y`, which leaves the direction in which `y` grows, and those of the line where both are zero.
  | (.trough _ u w, false) =>
    let a := u.cross w; let m := w.cross a
    [{ rows := [m, -m, u.cross a] }]
  -- `X ≥ 0` inside. Outside, `Y² ≥ X (X + b)²` where `X` is above zero, and `Y` would have to grow faster than any distance.
  | (.wall _ v w _, flip) => let m := w.cross (v.cross w); [{ rows := [if flip then m else -m] }]
  -- `z ≤ x y` leaves `x y ≥ 0`, and `z ≥ x y` leaves `x y ≤ 0`.
  | (.saddle _ u v w, flip) =>
    let k : Surd := if (u.dot (v.cross w)).sign < 0 then -1 else 1
    let x := (v.cross w).smul k
    let y := (w.cross u).smul (if flip then -k else k)
    [{ rows := [x, y] }, { rows := [-x, -y] }]
  | (.husk c u v w long s, false) =>
    if (Surf.husk c u v w long s).closes then [] else
      if v.isZero && !(u.cross w).isZero then [along (u.cross w)] else [{}]
  | (s, flip) => if !flip && s.closes then [] else [{}]

/-- `k.above n` holds where `n · r` is above zero for every direction `r` of `k` but zero. -/
def Nappe.above (k : Nappe) (n : P3) : Bool :=
  let (x, y, z) := (n.dot k.u, n.dot k.w, n.dot k.m)
  z.sign > 0 && (z * z - k.a * (x * x) - k.b * (y * y)).sign > 0

/-- `k.misses rows` holds where no direction `r` of `k` but zero has `n · r ≤ 0` for each `n` of `rows`.

That is so where a sum of the rows, each times a number not below zero, is above zero on all of `k` (`Nappe.above`), and only then,
since one of two convex cones that meet in zero alone can be moved off the other. The sums are a cone, and those above zero on `k` the inside of a round one. If the two meet, an
edge or a face of the first meets the second, or all of the second lies in the first, with its axis. We try them in that order. On a face
between `p` and `q`, the sum farthest inside the round cone is found from the quadratic form of it. For the axis we ask whether
a direction that the rows keep has its part along `m` above zero (`feasible`). -/
def Nappe.misses (k : Nappe) (rows : List P3) : Bool :=
  let form := fun (p q : P3) =>
    p.dot k.m * q.dot k.m - k.a * (p.dot k.u * q.dot k.u) - k.b * (p.dot k.w * q.dot k.w)
  rows.any k.above ||
    (rows.any fun p => rows.any fun q =>
      let (x, y, z) := (form p p, form p q, form q q)
      y.sign > 0 && x.sign ≤ 0 && z.sign ≤ 0 &&
        [p.smul (-z) + q.smul y, p.smul y + q.smul (-x), p + q].any k.above) ||
    !feasible ((vec 0 0 (-1), -1) :: rows.map fun n => (vec (n.dot k.u) (n.dot k.w) (n.dot k.m), 0))

/-- `w.empty` holds where the directions `w` are shown to be zero alone: by its rows, or by them and one of its cones. -/
def Ways.empty (w : Ways) : Bool :=
  halvesBounded (w.rows.map (·, 0)) || w.cones.any (·.misses w.rows)

/-- `closedAtInfinity sides` holds where the sides leave no direction together. Each choice of one list of directions for each side is
tried. A side that would make more than 64 choices is left out, which only makes it say `false` more often. -/
def closedAtInfinity (sides : List (Surf × Bool)) : Bool :=
  let all := sides.foldl (fun (l : List Ways) s =>
    let m := Ways.of s
    if l.length * m.length > 64 then l else
      l.flatMap fun a => m.map fun b => ⟨a.rows ++ b.rows, a.cones ++ b.cones⟩) [{}]
  all.all (·.empty)

/-- `coned sides` holds where the sides keep the inside of a cone and the outside of a steeper one, of parallel axes and
open to the same side: from some height on the outer one holds all of the inner one. -/
def coned (sides : List (Surf × Bool)) : Bool :=
  sides.any fun (s, flip) => match s with
    | .cone _ a k => !flip && sides.any fun (t, flip) => match t with
      | .cone _ b l => flip && (a.cross b).isZero && (a.dot b).sign > 0 && (l - k).sign > 0
      | _ => false
    | _ => false

/-- `boundedBy sides` holds when the points inside the surfaces `sides`, or outside those marked `true`, are shown to
be bounded: where the half-spaces bound it (`halvesBounded`); where they cut off a cubic cylinder or a turned cubic
(`endsWithin`); where they bound a saddle (`saddleBy`); where the sides bound the points along the axis of one of them
(`boundedAlong`); where they keep what lies between two cones that cross (`coned`); or where they leave no direction at
infinity together (`closedAtInfinity`). Other surfaces are not read, which only makes it say `false` more often. It reads surfaces as `Surf.proper` makes them, and is meant for those. -/
def boundedBy (sides : List (Surf × Bool)) : Bool :=
  let sides := ended sides
  halvesBounded (halvesOf sides) || endsWithin sides || saddleBy sides || (axesOf sides).any (boundedAlong sides) ||
    coned sides || closedAtInfinity sides

/-- `s.sides?` is a list of sides whose insides, or outsides for those marked `true`, hold every point of the recipe
`s`, where one is read from its parts: the sides of a part, those of both parts of an intersection, and those of what
a difference takes from. -/
def sides? : Solid → Option (List (Surf × Bool))
  | .prim sides _ => some sides
  | .inter a b => match a.sides?, b.sides? with
    | some x, some y => some (x ++ y)
    | some x, none => some x
    | none, y => y
  | .diff a _ => a.sides?
  | .note _ s => s.sides?
  | .union .. | .refused _ => none

/-- `s.bounded` holds when the recipe `s` is shown to have an end, so that its points lie in a bounded region. A part
with a box counts as bounded, since its box is taken to hold it (`Boxed` in the proofs), and so does a part whose
sides bound it (`boundedBy`). A union is bounded when both its parts are; an intersection when either part is, or
when the sides of both bound it together (`sides?`); a difference when what it takes from is. A refused part has no
points. Where it cannot tell, it says `false`. It is meant never to say `true` for a recipe without end whose parts lie
in their boxes and whose surfaces are proper; that is `Spec.boundedPoints_holds` in the proofs. `Brep.make` refuses a
recipe for which it is `false`. -/
def bounded : Solid → Bool
  | .prim sides box => box.isSome || boundedBy sides
  | .union a b => a.bounded && b.bounded
  | .inter a b => a.bounded || b.bounded || ((Solid.inter a b).sides?.any boundedBy)
  | .diff a _ => a.bounded
  | .refused _ => true
  | .note _ s => s.bounded

/-- `s.endless` is whether the recipe `s` passes `bounded`, and, where it does not, the surfaces of the parts it finds
no end for, as the recipe gives them. It tests each part once. -/
def endless : Solid → Bool × List Surf
  | .prim sides box => if box.isSome || boundedBy sides then (true, []) else (false, sides.map (·.1))
  | .union a b => let (x, l) := a.endless; let (y, m) := b.endless; (x && y, l ++ m)
  | .inter a b =>
    let (x, l) := a.endless
    let (y, m) := b.endless
    if x || y || (Solid.inter a b).sides?.any boundedBy then (true, []) else (false, l ++ m)
  | .diff a _ => a.endless
  | .refused _ => (true, [])
  | .note _ s => s.endless

/-- `s.endlessSurfs` is the surfaces of the parts of the recipe `s` that `bounded` finds no end for, as the recipe
gives them (`endless`): what a refusal of a recipe without end is about. -/
def endlessSurfs (s : Solid) : List Surf := s.endless.2

end Solid

/-- A recipe over numbered surfaces. `lit i flip` is inside surface `i`, or outside it. -/
inductive Rule where
  | lit (i : Nat) (flip : Bool)
  | all (l : List (Nat × Bool))
  | or (a b : Rule)
  | and (a b : Rule)
  | but (a b : Rule)
deriving Repr, Inhabited

def Rule.eval (within : Nat → Bool) : Rule → Bool
  | lit i flip => within i != flip
  | all l => l.all fun (i, flip) => within i != flip
  | or a b => a.eval within || b.eval within
  | and a b => a.eval within && b.eval within
  | but a b => a.eval within && !b.eval within

/-- The distinct surfaces of a recipe, each with the regions in which its side can matter. -/
abbrev Table := List (Surf × List Place)

/-- `t.put s at_` gives the index of the surface `s` in the table `t` and whether it faces the opposite way, with the
table extended by `s` where it is new. -/
def Table.put (s : Surf) (at_ : Option Place) : Table → Table × Nat × Bool
  | [] => ([(s.short, at_.toList)], 0, false)
  | (t, l) :: rest =>
    match t.same s with
    | some flip => ((t, l ++ at_.toList.filter (!l.contains ·)) :: rest, 0, flip)
    | none =>
      let (rest, i, flip) := put s at_ rest
      ((t, l) :: rest, i + 1, flip)

/-- A region that contains the whole recipe. -/
def Solid.place : Solid → Option Place
  | .prim sides box => (⟨none, []⟩ : Place).meet ⟨box, sides.filterMap fun (s, flip) => match s with
    | .plane n d => some (if flip then Place.half (-n) (-d) else Place.half n d)
    | _ => none⟩
  | .union a b => match a.place, b.place with
    | some ⟨some x, _⟩, some ⟨some y, _⟩ => some ⟨some (x.join y), []⟩
    | none, p => p
    | p, none => p
    | _, _ => some ⟨none, []⟩
  | .inter a b => do (← a.place).meet (← b.place)
  | .diff a _ => a.place
  | .refused _ => none
  | .note _ s => s.place

/-- `s.number limit tab` is the recipe `s` over its numbered surfaces. Outside `limit` nothing matters. A part
intersected with another matters only inside the other, and a part subtracted only inside what it is subtracted
from. -/
def Solid.number (limit : Option Place) (tab : Table) : Solid → Table × Rule
  | .prim sides box =>
    let own := do (← limit).meet (← (Solid.prim sides box).place)
    let (tab, l) := sides.foldl (fun (acc : Table × List (Nat × Bool)) (s, flip) =>
      let (tab, i, turned) := acc.1.put s own
      (tab, (i, flip != turned) :: acc.2)) (tab, [])
    (tab, .all l)
  | .union a b => let (tab, x) := a.number limit tab; let (tab, y) := b.number limit tab; (tab, .or x y)
  | .inter a b =>
    let (tab, x) := a.number (do (← limit).meet (← b.place)) tab
    let (tab, y) := b.number (do (← limit).meet (← a.place)) tab
    (tab, .and x y)
  | .diff a b =>
    let (tab, x) := a.number limit tab
    let (tab, y) := b.number (do (← limit).meet (← a.place)) tab
    (tab, .but x y)
  | .refused _ => (tab, .all [])
  | .note _ s => s.number limit tab

end LeanKernel
