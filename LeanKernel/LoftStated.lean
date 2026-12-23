import LeanKernel.LoftBody

/-!
# What may be said of the volume of a loft

For a loft with a straight skin through untilted outlines of lines and arcs it is proved that the volume lies between the kernel's two
numbers. In this file we decide from the outlines, and from the way that the loft is made, whether that theorem applies, and give the
volume with the word that is right for it.

`Loft.stated` takes the arguments of `Loft.through`. The word is

* "guaranteed", where the theorem applies and no number of the outlines was rounded;
* "guaranteed for the corners as rounded", where it applies to outlines whose corners, or centres of arcs, are near those that were meant, as those of
  a regular outline of seven sides;
* "computed bounds, not proved" for any other loft, with the reason.

It is about the volume of the loft by itself: not about its triangles, and not about a recipe that the loft is a part of.

## Main definitions

* `LeanKernel.Loft.Standing`: what the bounds on the volume of a loft rest on.
* `LeanKernel.Loft.standing`: that, from the arguments of `Loft.through`.
* `LeanKernel.Loft.stated`: a loft with what may be said of its volume, and `LeanKernel.Loft.Stated.told` the same in words.

## Tags

loft, volume, bounds, label
-/

namespace LeanKernel.Loft

/-- What the bounds on the volume of a loft rest on. -/
inductive Standing where
  /-- A theorem, for the outlines as given. -/
  | proved
  /-- A theorem, for the outlines as given, whose numbers were rounded to ones near those that were meant. -/
  | rounded
  /-- No theorem, for the reason `why`. -/
  | computed (why : String)
deriving BEq, DecidableEq, Repr, Inhabited

/-- What the bounds rest on, in words. -/
def Standing.word : Standing → String
  | proved => "guaranteed"
  | rounded => "guaranteed for the corners as rounded"
  | computed _ => Tight.standing

/-- Why no theorem applies, where none does. -/
def Standing.why? : Standing → Option String
  | computed why => some why
  | _ => none

/-- Whether all numbers of an outline of lines and arcs are well formed (`Surd.fits`). It is `false` where a leg is another conic. -/
def Outline.fits (s : Outline) : Bool :=
  s.start.1.fits && s.start.2.fits && s.legs.all fun
    | .to p => p.1.fits && p.2.fits
    | .arc c _ p => c.1.fits && c.2.fits && p.1.fits && p.2.fits
    | .bend .. => false

/-- What the bounds on the volume of `Loft.through l skin matching below above` rest on, which does not depend on the matching. A
smooth skin through two outlines that is free at both ends is the straight one. -/
def standing (l : List Outline) (skin : Skin := .smooth) (below above : End := .free) : Standing :=
  match below, above with
  | .free, .free =>
    if (match skin with | .straight => false | .smooth => l.length != 2) then
      .computed "a smooth skin through more than two outlines"
    else if l.any (·.tilt.isSome) then .computed "an outline that is tilted"
    else if !l.all (·.legs.all fun | .bend .. => false | _ => true) then
      .computed "an outline with a parabola or another conic"
    else if !l.all Outline.fits then .computed "an outline with a number that is not well formed"
    else match l.foldl (fun m s => m.min s.mark) Exactness.exact with
      | .exact => .proved
      | .rounded => .rounded
      | .approximate => .computed "an outline from numbers in floating point"
  | _, _ => .computed "a skin whose direction at an end is given"

/-- A loft with what the bounds on its volume rest on. -/
structure Stated where
  loft : Loft
  standing : Standing

/-- The bounds on the volume. -/
def Stated.bounds (s : Stated) : Tight.Answer := s.loft.bounds

/-- The volume in words, and what its bounds rest on: `volume 28000.00000000 ± 0.00000002 (guaranteed)`. -/
def Stated.told (s : Stated) : String := s.bounds.line s.standing.word

/-- `Loft.stated` takes the arguments of `Loft.through`, and gives that loft with what may be said of its volume. It is refused
where the loft is. -/
def stated (l : List Outline) (skin : Skin := .smooth) (matching : Matching := .leastTwist) (below above : End := .free) :
    Res Stated :=
  (through l skin matching below above).map fun t => ⟨t, standing l skin below above⟩

end LeanKernel.Loft
