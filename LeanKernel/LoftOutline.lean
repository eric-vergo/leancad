import LeanKernel.Patch

/-!
# The outlines of a loft, and how their points are matched

In this file we define the outlines that a loft runs through, each in a plane at a height of its own, and match them:
each is cut into the same number of pieces, and the pieces with the same number belong together. Every point of a
piece goes to the point of the other piece at the same share of its length.

The ways to match (`Matching`) are:

* `.leastTwist`, the default. Outlines with the same number of legs are matched leg to leg. Of the ways round, the one
  that moves the corners the least is taken: the sum of the squares of the distances between matching corners, each
  measured from the centre of area of its outline. Outlines with different numbers of legs have no such way round, and
  are matched by direction.
* `.byDirection`. Each corner of any outline goes to the points that lie in the same direction from the centres of the
  others.
* `.inOrder`. The first leg of each goes to the first legs of the others, and so on.
* `.starting corners`. The same from the corners with these numbers on, one for each outline.
* `.byHand places`. It says of each outline which places on it belong together.

A whole circle has no corners. Unless they are given by hand, its points are matched by direction to the corners of the
outline before it, or else after it.

A choice that the outlines do not allow is refused.

## Main definitions

* `LeanKernel.Loft.Outline`: an outline of lines and arcs at a height.
* `LeanKernel.Loft.Outline.square`, `.rect`, `.circle`, `.polygon`, `.path`: outlines, and `.point` for an end in a point.
* `LeanKernel.Loft.Matching`: how points of the outlines are matched.
* `LeanKernel.Loft.Outline.matched`: the outlines cut into pieces that belong together.
* `LeanKernel.Loft.Outline.outward`: which way each point of an outline moves when its sides move out.

## Tags

loft, outline, section, matching, twist
-/

namespace LeanKernel.Loft
open Solid

/-- How the plane of an outline is tilted: by `degrees` about the line through the point `about` in the direction `axis`, whose length
is one. What lies to the left of the line is lifted by a positive angle. -/
structure Tilt where
  degrees : Rat
  axis : P2
  about : P2

/-- A closed outline of lines and arcs in the plane at `height`: from `start` along `legs`, and straight back to the
start if they do not end there. The plane may then be tilted. Its `mark` says how exact its numbers are, as the note on a part of
a recipe does (`Exactness`): `rounded` where the outline is one near the outline meant. -/
structure Outline where
  start : P2
  legs : List Leg
  height : Rat
  tilt : Option Tilt := none
  mark : Exactness := .exact
deriving Inhabited

namespace Outline

/-- The outline from `start` along `legs`, at the height `z`. -/
def path (start : P2) (legs : List Leg) (z : Rat) : Outline := { start, legs, height := z }

/-- `s.withMark m` is the outline `s` with its numbers marked as no more exact than `m`. An outline whose numbers were rounded before
they entered, as a corner made from `degrees`, says so with `withMark .rounded`. -/
def withMark (s : Outline) (m : Exactness) : Outline := { s with mark := s.mark.min m }

/-- The outline with straight sides through `points`, at the height `z`. -/
def polygon (points : List P2) (z : Rat) : Outline := match points with
  | [] => path (0, 0) [] z
  | p :: rest => path p (rest.map .to ++ [.to p]) z

/-- The point `(x, y)` at the height `z`, in which a loft ends. -/
def point (x y : Surd) (z : Rat) : Outline := path (x, y) [.to (x, y)] z

/-- Where the outline is one point, that point. -/
def point? (s : Outline) : Option P2 := match s.legs with
  | [.to p] => if p == s.start then some p else none
  | _ => none

/-- A rectangle `w` wide along x and `d` deep along y about the z axis, at the height `z`. -/
def rect (w d : Surd) (z : Rat) : Outline :=
  let (x, y) := (w / 2, d / 2)
  polygon [(-x, -y), (x, -y), (x, y), (-x, y)] z

/-- A square of side `a` about the z axis, at the height `z`. -/
def square (a : Surd) (z : Rat) : Outline := rect a a z

/-- A circle of radius `r` about the z axis, at the height `z`. -/
def circle (r : Surd) (z : Rat) : Outline := path (r, 0) [.arc (0, 0) true (r, 0)] z

/-- The regular outline of `n` straight sides with its corners `r` from the z axis, the first of them on the x axis,
at the height `z`. Its corners are those of `degrees`, exact where that is, and marked as rounded where it is not. -/
def regular (n : Nat) (r : Surd) (z : Rat) : Outline :=
  let angle := fun (i : Nat) => 360 * (i : Rat) / (n : Nat)
  (polygon ((List.range n).map fun i => let (c, s) := degrees (angle i); (r * c, r * s)) z).withMark
    ((List.range n).foldl (fun m i => m.min (degreesExactness (angle i))) .exact)

/-- A rectangle as `rect`, with its corners rounded by the radius `r`. -/
def rounded (w d r : Surd) (z : Rat) : Outline :=
  let (x, y) := (w / 2, d / 2)
  let (u, v) := (x - r, y - r)
  path (-u, -y) [.to (u, -y), .arc (u, -v) true (x, -v), .to (x, v), .arc (u, v) true (u, y), .to (-u, y),
    .arc (-u, v) true (-x, v), .to (-x, -v), .arc (-u, -v) true (-u, -y)] z

/-- `s.map f` is the outline with `f` applied to its points and centres. For `f` a motion of the plane that keeps its
orientation. -/
def map (s : Outline) (f : P2 → P2) : Outline :=
  let tilt := s.tilt.map fun t => let (o, p) := (f (0, 0), f t.axis); { t with about := f t.about, axis := (p.1 - o.1, p.2 - o.2) }
  { s with start := f s.start, tilt, legs := s.legs.map fun
    | .to p => .to (f p) | .arc c w p => .arc (f c) w (f p) | .bend c w p => .bend (f c) w (f p) }

/-- `s.tilted a` is the outline with its plane tilted by `a` degrees, less than 90 either way, about the line through the point
`about` of the plane, which makes the angle `axis` with the x axis, in degrees (`degrees`). The points of that line stay at the
outline's height, and what lies to the left of it is lifted by a positive angle. The outline keeps its shape in its plane. An
outline is tilted once; `moved` and `turned` take the line with them. -/
def tilted (s : Outline) (a : Rat) (axis : Rat := 0) (about : P2 := (0, 0)) : Outline :=
  { s.withMark (degreesExactness axis) with tilt := some ⟨a, degrees axis, about⟩ }

/-- `s.moved dx dy` is the outline moved within its plane. -/
def moved (s : Outline) (dx dy : Surd) : Outline := s.map fun p => (p.1 + dx, p.2 + dy)

/-- `s.turned a` is the outline turned by `a` degrees about the z axis, counterclockwise (`degrees`). It is marked as rounded
where the angle is. -/
def turned (s : Outline) (a : Rat) : Outline :=
  let (c, k) := degrees a
  (s.map fun p => (p.1 * c - p.2 * k, p.1 * k + p.2 * c)).withMark (degreesExactness a)

/-- A leg with both its ends: a line, or an arc with its centre, the square of its radius and its way round. -/
inductive Piece where
  | line (p q : P2)
  | arc (c : P2) (r2 : Surd) (ccw : Bool) (p q : P2)

/-- The legs of the outline, without those of no length, with the one that closes it. -/
def pieces (s : Outline) : Res (List Piece) := do
  let l ← along s.start (s.legs ++ [.to s.start])
  if l.isEmpty then refuse .invalid "a loft through an outline that is one point"
  return l
where
  /-- The legs from the point `p` on. -/
  along (p : P2) : List Leg → Res (List Piece)
  | [] => return []
  | .to q :: rest => do
    let l ← along q rest
    return if p != q then .line p q :: l else l
  | .arc c ccw q :: rest => do
    let far := fun (p : P2) => (p.1 - c.1) * (p.1 - c.1) + (p.2 - c.2) * (p.2 - c.2)
    if (far q).isZero then refuse .invalid "an arc of a loft's outline with no radius" [.number (far q)]
    if far q != far p then
      refuse .invalid s!"an arc of a loft's outline whose ends {toldPoint p} and {toldPoint q} are not as far from its centre"
    return .arc c (far q) ccw p q :: (← along q rest)
  | .bend .. :: _ => refuse .unsupported "a loft through an outline with a parabola or another conic"

/-- For a whole circle, its centre. -/
def round? (l : List Piece) : Option P2 := match l with
  | .arc c r2 w _ _ :: rest =>
    if rest.all fun | .arc c' r2' w' _ _ => c == c' && r2 == r2' && w == w' | _ => false then some c else none
  | _ => none

end Outline

/-- The plane of an outline, and where its points go when it is tilted. All is in the units of the loft, but for the height `z`: the
plane is at the height `z + a x + b y` more than that of the outline, and the point `(x, y)` of the outline goes to `o + x i + y j`, seen
from above. The upward direction of length one across the plane is `up`, of which the last number is the cosine of the tilt. -/
structure Plane where
  a : Fix
  b : Fix
  z : Fix
  o : Fix × Fix
  i : Fix × Fix
  j : Fix × Fix
  up : (Fix × Fix) × Fix
deriving Inhabited

/-- How the points of a loft's outlines are matched. Corners are numbered from 0 as the outline gives them: its start
is corner 0, the end of its first leg is corner 1. Legs of no length are not counted. -/
inductive Matching where
  /-- Leg to leg with the least twist, or by direction where the outlines have different numbers of legs. -/
  | leastTwist
  /-- By direction from each outline's centre of area. -/
  | byDirection
  /-- Leg to leg, from the first leg of each outline on. -/
  | inOrder
  /-- Leg to leg, counterclockwise from the corner with the number that is given for each outline. That of a whole circle,
  whose points are matched by direction, is 0. -/
  | starting (corners : List Nat)
  /-- For each outline a list of places on it. The first places of all lists belong together, and so do the second ones, and
  so on. The place `2` is corner 2, and `2.5` is halfway along the leg from there to the next corner. A circle is one leg, so
  `0.25` is a quarter of the way round from its start. Each corner of each outline has to be among its places. -/
  | byHand (places : List (List Rat))
deriving BEq, Repr, Inhabited

namespace Outline

/-- Numbers of a loft are kept to this many bits after the point, in a unit no smaller than any of its coordinates. -/
def bits : Nat := 120

local notation "B" => bits

/-- An outline in enclosures, counterclockwise: its pieces, whether it is a whole circle, a point at its centre of area
as nearly as that is known, or the centre of the circle, and twice its area. -/
structure Traced where
  spans : Array Span
  whole : Bool
  centre : Fix × Fix
  twice : Fix
  /-- Whether the outline was given clockwise, so that the pieces run the other way. -/
  back : Bool
deriving Inhabited

/-- Twice the area inside a closed curve of pieces, counted as positive on the left, or with `m` twice what the two
curves add together to that of their sum. Its numbers have the bits of `Tight`. -/
def twiceArea (l : Array Span.Lines) (m : Array Span.Lines := l) : Fix :=
  (l.zip m).foldl (init := Fix.zero) fun a (p, q) => a + (Span.integral p.x q.dy - Span.integral p.y q.dx)

/-- An enclosure of a coordinate, divided by `2ᵏ`. -/
def shrunk (k : Int) (x : Iv) : Fix := Fix.ofIv B <|
  let q : Rat := if k ≥ 0 then mkRat 1 (2 ^ k.toNat) else (2 ^ (-k).toNat : Nat)
  ⟨x.lo * q, x.hi * q⟩

/-- The bits to which a coordinate is worked out before it is divided by `2ᵏ`. -/
def finer (k : Int) : Nat := B + k.natAbs + 8

/-- A coordinate, and a point, divided by `2ᵏ`. -/
def shrunk1 (k : Int) (x : Surd) : Fix := shrunk k (Iv.ofSurd x (finer k))
def shrunk2 (k : Int) (p : P2) : Fix × Fix := (shrunk1 k p.1, shrunk1 k p.2)

/-- The angle of the direction from `c` to `p`. -/
def bearing (k : Int) (c p : P2) : Res Fix :=
  match Fix.angle B (shrunk1 k (p.1 - c.1)) (shrunk1 k (p.2 - c.2)) with
  | some a => return a
  | none => refuse .undecided "the direction of an end of an arc of a loft's outline"

/-- The piece in enclosures, with its coordinates divided by `2ᵏ`. The angles at the two ends of an arc are less than a whole turn
apart, so one turn more or less is all that may be missing. -/
def Piece.span (k : Int) : Piece → Res Span
  | .line p q => return .line (shrunk2 k p) (shrunk2 k q)
  | .arc c r2 ccw p q => do
    let r := shrunk k (Iv.sqrtOfSquare (Iv.ofSurd r2 (2 * finer k)) (finer k))
    let a ← bearing k c p
    let turn := (Fix.pi B).times 2
    if p == q then return .arc (shrunk2 k c) r a (if ccw then a + turn else a - turn)
    let e ← bearing k c q
    let d := e - a
    if d.hasZero || (turn - d).lo ≤ 0 || (turn + d).lo ≤ 0 then refuse .undecided "how far an arc of a loft's outline turns"
    return .arc (shrunk2 k c) r a (if ccw then (if d.lo > 0 then e else e + turn) else (if d.hi < 0 then e else e - turn))

/-- Whether the arcs `l`, which close a circle, all of them counterclockwise, go round it more than once: they turn by whole turns in all,
so it is enough to tell one from two. -/
def overlaps (l : Array Span) : Bool :=
  let all := l.foldl (init := Fix.zero) fun s p => match p with | .arc _ _ a e => s + (e - a) | _ => s
  (all - (Fix.pi B).times 3).hi ≥ 0

/-- `traced k s` is the outline `s` with its coordinates divided by `2ᵏ`. -/
def traced (k : Int) (s : Outline) : Res Traced := do
  if let some p := s.point? then return ⟨#[.line (shrunk2 k p) (shrunk2 k p)], false, shrunk2 k p, Fix.zero, false⟩
  let l ← s.pieces
  let spans ← l.mapM (·.span k)
  let spans := spans.toArray
  let area := twiceArea (spans.flatMap (·.halves B))
  if area.hasZero then refuse .invalid s!"a loft through an outline at height {s.height} that encloses no area"
  let back := area.hi < 0
  let (spans, twice) := if back then (spans.reverse.map Span.back, area.neg) else (spans, area)
  match round? l with
  | some c =>
    if overlaps spans then
      refuse .invalid s!"a loft through an outline at height {s.height} that meets itself: it goes round its circle more than once"
    return ⟨spans, true, shrunk2 k c, twice, back⟩
  | none =>
    let whole := spans.flatMap (·.halves B)
    -- The integrals of `x` and of `y` over the inside, from those of `x² dy / 2` and `-y² dx / 2` around it.
    let x := whole.foldl (init := Fix.zero) fun a p => a + Span.integral (Span.times p.x p.x) p.dy
    let y := whole.foldl (init := Fix.zero) fun a p => a - Span.integral (Span.times p.y p.y) p.dx
    let some gx := x.over? Tight.fine twice | refuse .undecided "the centre of a loft's outline"
    let some gy := y.over? Tight.fine twice | refuse .undecided "the centre of a loft's outline"
    -- Any point serves to tell directions from, so one is taken where the centre is known to be.
    let more := fun (x : Fix) => let m := x.mid * 2 ^ (B - Tight.fine); (⟨m, m⟩ : Fix)
    return ⟨spans, false, (more gx, more gy), twice, back⟩

/-- The plane of an outline that is tilted, with coordinates divided by `2ᵏ`. -/
def plane? (k : Int) (s : Outline) : Res (Option Plane) := do
  let some t := s.tilt | return none
  if t.degrees ≤ -90 || t.degrees ≥ 90 then
    refuse .invalid s!"a loft through an outline that is tilted by {t.degrees} degrees; it is less than 90, either way"
  if t.degrees == 0 then return none
  let q : Rat := if k ≥ 0 then mkRat 1 (2 ^ k.toNat) else (2 ^ (-k).toNat : Nat)
  let more := B + k.natAbs + 8
  let one := fun (x : Surd) (q : Rat) => let x := Iv.ofSurd x more; Fix.ofIv B ⟨x.lo * q, x.hi * q⟩
  let (s, c) := Fix.sinCos B (Fix.mul B (Fix.pi B) (Fix.ofRat B (t.degrees / 180)))
  let some tan := s.over? B c | refuse .undecided "how far a loft's outline is tilted"
  -- The direction `f` to the left of the axis is lifted, and gets shorter by the cosine, seen from above.
  let f := (one (-t.axis.2) 1, one t.axis.1 1)
  let at_ := (one t.about.1 q, one t.about.2 q)
  let r := c - Fix.ofRat B 1
  let (x, y, w) := (Fix.mul B r (Fix.mul B f.1 f.1), Fix.mul B r (Fix.mul B f.1 f.2), Fix.mul B r (Fix.mul B f.2 f.2))
  let far := fun (p q : Fix × Fix) => Fix.mul B p.1 q.1 + Fix.mul B p.2 q.2
  -- The height is in the unit of what was given.
  let lift := Fix.mul B tan (one (t.about.2 * t.axis.1 - t.about.1 * t.axis.2) 1)
  return some { a := Fix.mul B tan f.1, b := Fix.mul B tan f.2, z := lift.neg
                o := ((far at_ (x, y)).neg, (far at_ (y, w)).neg)
                i := (Fix.ofRat B 1 + x, y), j := (y, Fix.ofRat B 1 + w)
                up := ((Fix.mul B s f.1.neg, Fix.mul B s f.2.neg), c) }

/-- An angle moved by whole turns to within half a turn of `near`, as far as the middles of both tell. -/
def lifted (a near : Fix) : Fix :=
  let turn := (Fix.pi B).times 2
  a - turn.times ((2 * (a.mid - near.mid) + turn.mid) / (2 * turn.mid))

def less (p q : Fix × Fix) : Fix × Fix := (p.1 - q.1, p.2 - q.2)
def dot (p q : Fix × Fix) : Fix := Fix.mul B p.1 q.1 + Fix.mul B p.2 q.2
def cross (p q : Fix × Fix) : Fix := Fix.mul B p.1 q.2 - Fix.mul B p.2 q.1

/-- `hit s g d` is the share of the piece `s` up to the place where the ray from `g` in the direction `d` leaves the inside through it. It is
the middle of an enclosure. (Outlines are matched before their planes are tilted, so there are no ellipses here.) It is `none` where that is
not shown to be a place between the ends of the piece. -/
def hit (s : Span) (g d : Fix × Fix) : Option Rat := match s with
  | .line p q => do
    let e := less q p
    let t ← (cross (less g p) d).over? B (cross e d)
    if t.lo > 0 && t.hi < 2 ^ B then some (mkRat t.mid (2 ^ B)) else none
  | .arc c r a e => do
    -- The line and the circle meet where `l² d² + 2 l (w·d) + w² = r²`, for `w` from the centre to `g`. The ray
    -- leaves the inside at the farther of them where the circle is run counterclockwise, and at the nearer where it
    -- is not.
    let w := less g c
    let (x, y, z) := (dot d d, dot w d, dot w w - Fix.mul B r r)
    let disc := Fix.mul B y y - Fix.mul B x z
    if disc.lo ≤ 0 then none else
    let root := Fix.sqrt B disc
    let turn := e - a
    let l ← (if turn.lo > 0 then root - y else y.neg - root).over? B x
    let at_ := lifted (← Fix.angle B (w.1 + Fix.mul B d.1 l) (w.2 + Fix.mul B d.2 l)) ((a + e).parts 2)
    let t ← (at_ - a).over? B turn
    if t.lo > 0 && t.hi < 2 ^ B then some (mkRat t.mid (2 ^ B)) else none
  | .oval .. => none

/-- The pieces of a whole circle between the directions `l`, which run once around. -/
def circleAt (t : Traced) (l : Array Fix) : Res (Array Span) := do
  let some (Span.arc c r _ _) := t.spans[0]? | refuse .unsupported "a loft through a circle that is not one"
  unless !l.isEmpty && l.all (fun x => x.lo ≤ x.hi) do refuse .undecided "the directions in which a circle is cut"
  let ends := l.push (l[0]! + (Fix.pi B).times 2)
  (Array.range l.size).mapM fun i => do
    if (ends[i + 1]! - ends[i]!).lo ≤ (0 : Int) then
      refuse .unsupported "a loft through a circle beside an outline whose corners are not in order around its centre"
    return .arc c r ends[i]! ends[i + 1]!

/-- The directions of the corners of an outline from its centre, each less than half a turn past the one before. -/
def ways (t : Traced) : Res (Array Fix) := do
  let mut out : Array Fix := #[]
  for s in t.spans do
    let p := less (s.start B) t.centre
    let some a := Fix.angle B p.1 p.2 | refuse .undecided "the direction of a corner of a loft's outline from its centre"
    out := out.push (match out.back? with | some last => lifted a last | none => a)
  return out

/-- `turnedOn n l` is `l` from its place `n` on, and then from its start. -/
def turnedOn {α : Type} (n : Nat) (l : Array α) : Array α := l.extract n l.size ++ l.extract 0 n

/-- How many places on from its first the pieces of `t` begin, matched to those of `s` with the least sum of the
squares of the distances between corners. Of two that are not told apart it is the first. -/
def leastTwist (s t : Traced) : Nat := Id.run do
  let p := s.spans.map fun x => less (x.start B) s.centre
  let q := t.spans.map fun x => less (x.start B) t.centre
  let sum := fun (n : Nat) => (p.zip (turnedOn n q)).foldl (init := Fix.zero) fun a (x, y) => let d := less x y; a + dot d d
  let mut best := 0
  let mut least := sum 0
  for n in [1:q.size] do
    let x := sum n
    if x.hi < least.lo then best := n; least := x
  return best

/-- Where an outline is cut into pieces: at places, of which `2 1/3` is a third of the way along the leg after the corner 2, or for a whole
circle in directions from its centre. -/
inductive Cuts where
  | places (l : Array Rat)
  | ways (l : Array Fix)
deriving Inhabited

/-- Whether the places go round an outline of `n` legs: each is followed by one further along the same leg, or by the next corner, and each
corner is one of them. -/
def inTurn (n : Nat) (l : Array Rat) : Bool :=
  (List.range l.size).all (fun k =>
    let (x, y) := (l[k]!, l[(k + 1) % l.size]!)
    0 ≤ x && x < (n : Nat) && (y.floor == x.floor && x < y || y == ((x.floor.toNat + 1) % n : Nat))) &&
  (List.range n).all fun c => l.contains (c : Nat)

/-- The outline `t` cut at `l`. -/
def Traced.cut (t : Traced) : Cuts → Res (Array Span)
  | .ways l => do
    unless t.whole do refuse .invalid "a loft matched by directions on an outline that is no circle"
    circleAt t l
  | .places l => do
    let n := t.spans.size
    unless inTurn n l do refuse .invalid "a loft matched at places that do not go round its outlines"
    return (Array.range l.size).map fun k =>
      let (x, y) := (l[k]!, l[(k + 1) % l.size]!)
      let j := x.floor.toNat
      t.spans[j]!.sub B (x - (j : Nat)) (if y.floor == x.floor && x < y then y - (j : Nat) else 1)

/-- Cuts of the outlines `l` where any of them has a corner, in the same directions from the centre of each. Corners in
directions that differ by less than one part in `2⁴⁰` of a unit are taken as one. -/
def byDirection (l : Array Traced) : Res (Array Cuts) := do
  let apart : Int := 2 ^ (B - 40)
  let turn := (Fix.pi B).times 2
  let cornered := (Array.range l.size).filter fun i => !l[i]!.whole
  let some i₀ := cornered[0]? | refuse .invalid "a loft matched by corners it does not have"
  let first := (← ways l[i₀]!)[0]!
  -- Each direction in which some outline has a corner: its angle, itself, and which corners those are.
  let mut all : Array (Fix × (Fix × Fix) × Nat × Nat) := #[]
  for i in cornered do
    let a ← ways l[i]!
    for j in [0:a.size] do
      let p := less (l[i]!.spans[j]!.start B) l[i]!.centre
      let x := a[j]! - turn.times ((a[j]!.mid - first.mid + apart) / turn.mid)
      all := all.push (x, p, i, j)
  all := all.qsort fun x y => x.1.mid < y.1.mid
  let mut groups : Array (Fix × (Fix × Fix) × Array (Nat × Nat)) := #[]
  for (x, p, at_) in all do
    match groups.back? with
    | some (y, q, l) => if x.mid - y.mid ≤ apart then groups := groups.pop.push (y, q, l.push at_) else groups := groups.push (x, p, #[at_])
    | none => groups := #[(x, p, #[at_])]
  let unseen {α : Type} (i : Nat) : Res α := refuse .unsupported
    s!"a loft matched by direction, through an outline (number {i + 1} from below) not all of which is seen from its centre; say with `matching := .byHand` which places belong together"
  (Array.range l.size).mapM fun i => do
    let t := l[i]!
    if t.whole then return .ways (groups.map (·.1))
    let n := t.spans.size
    -- For each direction, the leg that it is on, and where on it, with nothing for its start.
    let corner := fun (g : Nat) => (groups[g]!.2.2.find? (·.1 == i)).map (·.2)
    let some g₀ := (List.range groups.size).find? fun g => (corner g).isSome | unseen i
    let mut leg := (corner g₀).getD 0
    let mut cuts : Array Rat := #[]
    for k in [0:groups.size] do
      let g := (g₀ + k) % groups.size
      match corner g with
      | some j =>
        -- The corners must come in the order in which the outline has them.
        if k > 0 && j != (leg + 1) % n then unseen i
        leg := j
        cuts := cuts.push (j : Nat)
      | none =>
        let some h := hit t.spans[leg]! t.centre groups[g]!.2.1 | unseen i
        cuts := cuts.push ((leg : Nat) + h)
    unless inTurn n cuts do unseen i
    return .places (turnedOn ((groups.size - g₀) % groups.size) cuts)

/-- The place `x` of an outline of `n` legs as it was given, on the pieces that run counterclockwise. -/
def Traced.along (t : Traced) (x : Rat) : Rat :=
  let n : Rat := (t.spans.size : Nat)
  if t.back && x != 0 then n - x else x

/-- Cuts of the outlines `l` at the places that are given for each. -/
def byHand (l : Array Traced) (places : Array (Array Rat)) : Res (Array Cuts) := do
  if places.size != l.size then
    refuse .invalid s!"a loft matched by hand with places on {places.size} outlines, through {l.size}"
  let rows := places[0]!.size
  if rows < 2 then refuse .invalid "a loft matched by hand with fewer than two places on an outline"
  let mut out : Array Cuts := #[]
  -- The places are taken in the order in which they come on the first outline.
  let mut order : Array Nat := #[]
  for i in [0:l.size] do
    let t := l[i]!
    let n := t.spans.size
    let given := places[i]!
    if given.size != rows then
      refuse .invalid s!"a loft matched by hand with {rows} places on its first outline and {given.size} on outline {i + 1}"
    if let some x := given.find? fun (x : Rat) => x < 0 || x ≥ (n : Rat) then
      refuse .invalid s!"a loft matched by hand at place {x} of outline {i + 1}, whose corners are numbered from 0 to {n - 1}"
    let at_ := given.map t.along
    if i == 0 then order := (Array.range rows).qsort fun a b => at_[a]! < at_[b]!
    let at_ := order.map (at_[·]!)
    let gap := fun (k : Nat) => let d := at_[(k + 1) % rows]! - at_[k]!; if d ≤ 0 then d + (n : Nat) else d
    if (List.range rows).foldl (fun s k => s + gap k) 0 != (n : Nat) then
      refuse .invalid s!"a loft matched by hand with places that do not come in the same order round outline {i + 1} as round the first"
    if t.whole then
      let mut ways : Array Fix := #[]
      let turn := (Fix.pi B).times 2
      for x in at_ do
        let j := x.floor.toNat
        let .arc _ _ a e := t.spans[j]! | refuse .unsupported "a loft through a circle that is not one"
        let w := a + Fix.mul B (e - a) (Fix.ofRat B (x - (j : Nat)))
        ways := ways.push (match ways.back? with | some last => if w.mid < last.mid then w + turn else w | none => w)
      out := out.push (.ways ways)
    else
      if let some c := (List.range n).find? fun c => !at_.contains (c : Nat) then
        let c := if t.back && c != 0 then n - c else c
        refuse .invalid s!"a loft matched by hand that leaves out corner {c} of outline {i + 1}"
      out := out.push (.places at_)
  return out

/-- The cuts of the outlines `l` that `how` asks for. -/
def cutsOf (l : Array Traced) (how : Matching) : Res (Array Cuts) := do
  if let .byHand places := how then return ← byHand l (places.toArray.map (·.toArray))
  let cornered := (Array.range l.size).filter fun i => !l[i]!.whole
  let legs := l[cornered[0]?.getD 0]!.spans.size
  let same := cornered.all fun i => l[i]!.spans.size == legs
  -- How many legs on from its first each outline begins, where that is given.
  let starts : Option (Array Nat) ← match how with
    | .inOrder => pure (some (l.map fun _ => 0))
    | .starting corners => do
      let c := corners.toArray
      if c.size != l.size then refuse .invalid s!"a loft with a first corner given for {c.size} outlines, through {l.size}"
      for i in [0:l.size] do
        let n := if l[i]!.whole then 1 else l[i]!.spans.size
        if c[i]! ≥ n then
          refuse .invalid s!"a loft matched from corner {c[i]!} of outline {i + 1}, {if n = 1 then "a circle, which has none but its start, 0"
            else s!"whose corners are numbered from 0 to {n - 1}"}"
      pure (some ((Array.range l.size).map fun i => if l[i]!.back && c[i]! != 0 then l[i]!.spans.size - c[i]! else c[i]!))
    | _ => pure none
  if cornered.isEmpty then
    let quarter := (Fix.pi B).parts 2
    return l.map fun _ => .ways ((Array.range 4).map fun i => quarter.times (i : Nat))
  if how == .byDirection || how == .leastTwist && !same then return ← byDirection l
  if !same then
    refuse .invalid "a loft matched leg to leg, through outlines with different numbers of legs; match them by direction or by hand"
  let mut out : Array Traced := #[]
  let mut firsts : Array Nat := #[]
  let mut last : Option Traced := none
  for i in [0:l.size] do
    let t := l[i]!
    let first := if t.whole then 0 else match starts, last with
      | some c, _ => c[i]!
      | none, some s => leastTwist s t
      | none, none => 0
    let t := { t with spans := turnedOn first t.spans }
    if !t.whole then last := some t
    out := out.push t
    firsts := firsts.push first
  (Array.range l.size).mapM fun i => do
    if !out[i]!.whole then return .places ((Array.range legs).map fun k => ((firsts[i]! + k) % legs : Nat))
    let beside := (cornered.toList.reverse.find? (· < i)).getD cornered[0]!
    return .ways (← ways out[beside]!)

/-- `matched l how` is the outlines `l` cut into the same number of pieces, those with the same number belonging
together. -/
def matched (l : Array Traced) (how : Matching) : Res (Array (Array Span)) := do
  let cuts ← cutsOf l how
  if cuts.size != l.size then refuse .undecided "how the outlines of a loft are matched"
  (l.zip cuts).mapM fun (t, c) => t.cut c

/-! ### Which way is out -/

/-- The direction of length one that points out of an outline at the start of its piece `s`, or at its end. -/
def normal? (s : Span) (atEnd : Bool) : Option (Fix × Fix) := match s with
  | .line p q => do
    let d := less q p
    let l := Fix.sqrt B (dot d d)
    return (← d.2.over? B l, ← d.1.neg.over? B l)
  | .arc _ _ a e =>
    let (s, c) := Fix.sinCos B (if atEnd then e else a)
    some (if (e - a).lo > 0 then (c, s) else (c.neg, s.neg))
  | .oval .. => none

/-- For the outline `l` of a loft, the way that each of its points moves, times `k`, when all of its sides move out by
one: a corner goes along the line that halves it. Each piece gives a piece. An arc has to go on smoothly at both ends,
since it would not stay an arc about its centre otherwise. -/
def outward (l : Array Span) (k : Fix) : Res (Array Span) := do
  let n := l.size
  let near : Int := 2 ^ (B - 40)
  -- The way at the start of each piece, but where a straight side goes on.
  let corners ← (Array.range n).mapM fun i => do
    let some p := normal? l[(i + n - 1) % n]! true | refuse .undecided "which way is out at a corner of a loft's outline"
    let some q := normal? l[i]! false | refuse .undecided "which way is out at a corner of a loft's outline"
    let straight := Fix.size (p.1 - q.1) ≤ near && Fix.size (p.2 - q.2) ≤ near
    let round := match l[(i + n - 1) % n]!, l[i]! with | .line .., .line .. => false | _, _ => true
    if straight && !round then return none
    if round && !straight then
      refuse .unsupported "a loft whose skin leans at an outline in which an arc ends in a corner"
    let sum := Fix.ofRat B 1 + dot p q
    let some x := (p.1 + q.1).over? B sum | refuse .invalid "a loft whose skin leans at an outline with a corner that turns back"
    let some y := (p.2 + q.2).over? B sum | refuse .invalid "a loft whose skin leans at an outline with a corner that turns back"
    return some (Fix.mul B x k, Fix.mul B y k)
  let some first := corners.findIdx? (·.isSome) | refuse .invalid "a loft whose skin leans at an outline with no corner"
  -- Along a side it changes evenly from one corner to the next.
  let long := fun (i : Nat) => match l[i % n]! with
    | .line p q => let d := less q p; Fix.sqrt B (dot d d)
    | .arc .. | .oval .. => Fix.zero
  let mut ways : Array (Fix × Fix) := Array.replicate n (Fix.zero, Fix.zero)
  for j in [0:n] do
    let i := (first + j) % n
    match corners[i]! with
    | some w => ways := ways.set! i w
    | none =>
      let back := ((List.range n).find? fun m => corners[(i + n - m) % n]!.isSome).getD 0
      let on := ((List.range n).find? fun m => corners[(i + m) % n]!.isSome).getD 0
      let before := (List.range back).foldl (fun s m => s + long (i + n - 1 - m)) Fix.zero
      let after := (List.range on).foldl (fun s m => s + long (i + m)) Fix.zero
      let some u := before.over? B (before + after) | refuse .undecided "how long a side of a loft's outline is"
      let p := (corners[(i + n - back) % n]!).getD (Fix.zero, Fix.zero)
      let q := (corners[(i + on) % n]!).getD (Fix.zero, Fix.zero)
      ways := ways.set! i (p.1 + Fix.mul B (q.1 - p.1) u, p.2 + Fix.mul B (q.2 - p.2) u)
  return (Array.range n).map fun i =>
    let (p, q) := (ways[i]!, ways[(i + 1) % n]!)
    match l[i]! with
    | .line .. => .line p q
    | .arc _ _ a e =>
      -- What is beside the arc and the arc itself agree on the way at the point between them only as far as it is known,
      -- and the centre takes up the difference.
      let k := if (e - a).lo > 0 then k else k.neg
      let off := fun (w : Fix × Fix) (a : Fix) => let (s, c) := Fix.sinCos B a
        max (Fix.size (w.1 - Fix.mul B c k)) (Fix.size (w.2 - Fix.mul B s k))
      let c := Fix.zero.wider (max (off p a) (off q e))
      .arc (c, c) k a e
    | .oval .. => l[i]!

end Outline
end LeanKernel.Loft
