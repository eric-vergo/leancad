import LeanKernel.Patch

/-!
# The outlines of a loft, and how their points are matched

In this file we define the outlines that a loft runs through, each in a plane at a height of its own, and match them:
each is cut into the same number of pieces, and the pieces with the same number belong together. Every point of a
piece goes to the point of the other piece at the same share of its length.

There are three ways to match.

* Outlines with the same number of legs are matched leg to leg. Of the ways round, the one that moves the corners the
  least is taken: the sum of the squares of the distances between matching corners, each measured from the centre of
  area of its outline.
* Outlines with different numbers of legs are matched by direction. Each corner of any of them goes to the points that
  lie in the same direction from the centres of the others.
* A whole circle has no corners. Its points are matched by direction to the corners of the outline before it, or else
  after it.

`Matching.inOrder` takes the legs as they are given, from the first leg of each. So it can turn one end against the
other.

## Main definitions

* `LeanKernel.Loft.Outline`: an outline of lines and arcs at a height.
* `LeanKernel.Loft.Outline.square`, `.rect`, `.circle`, `.polygon`, `.path`: outlines.
* `LeanKernel.Loft.Outline.matched`: the outlines cut into pieces that belong together.

## Tags

loft, outline, section, matching, twist
-/

namespace LeanKernel.Loft
open Solid

/-- A closed outline of lines and arcs in the plane at `height`: from `start` along `legs`, and straight back to the
start if they do not end there. -/
structure Outline where
  start : P2
  legs : List Leg
  height : Rat

namespace Outline

/-- The outline from `start` along `legs`, at the height `z`. -/
def path (start : P2) (legs : List Leg) (z : Rat) : Outline := ⟨start, legs, z⟩

/-- The outline with straight sides through `points`, at the height `z`. -/
def polygon (points : List P2) (z : Rat) : Outline := match points with
  | [] => ⟨(0, 0), [], z⟩
  | p :: rest => ⟨p, rest.map .to ++ [.to p], z⟩

/-- A rectangle `w` wide along x and `d` deep along y about the z axis, at the height `z`. -/
def rect (w d : Surd) (z : Rat) : Outline :=
  let (x, y) := (w / 2, d / 2)
  polygon [(-x, -y), (x, -y), (x, y), (-x, y)] z

/-- A square of side `a` about the z axis, at the height `z`. -/
def square (a : Surd) (z : Rat) : Outline := rect a a z

/-- A circle of radius `r` about the z axis, at the height `z`. -/
def circle (r : Surd) (z : Rat) : Outline := ⟨(r, 0), [.arc (0, 0) true (r, 0)], z⟩

/-- The regular outline of `n` straight sides with its corners `r` from the z axis, the first of them on the x axis,
at the height `z`. Its corners are those of `degrees`, exact where that is. -/
def regular (n : Nat) (r : Surd) (z : Rat) : Outline :=
  polygon ((List.range n).map fun i => let (c, s) := degrees (360 * (i : Nat) / (n : Nat)); (r * c, r * s)) z

/-- A rectangle as `rect`, with its corners rounded by the radius `r`. -/
def rounded (w d r : Surd) (z : Rat) : Outline :=
  let (x, y) := (w / 2, d / 2)
  let (u, v) := (x - r, y - r)
  ⟨(-u, -y), [.to (u, -y), .arc (u, -v) true (x, -v), .to (x, v), .arc (u, v) true (u, y), .to (-u, y),
    .arc (-u, v) true (-x, v), .to (-x, -v), .arc (-u, -v) true (-u, -y)], z⟩

/-- `s.map f` is the outline with `f` applied to its points and centres. For `f` a motion of the plane that keeps its
orientation. -/
def map (s : Outline) (f : P2 → P2) : Outline :=
  { s with start := f s.start, legs := s.legs.map fun
    | .to p => .to (f p) | .arc c w p => .arc (f c) w (f p) | .bend c w p => .bend (f c) w (f p) }

/-- `s.moved dx dy` is the outline moved within its plane. -/
def moved (s : Outline) (dx dy : Surd) : Outline := s.map fun p => (p.1 + dx, p.2 + dy)

/-- `s.turned a` is the outline turned by `a` degrees about the z axis, counterclockwise (`degrees`). -/
def turned (s : Outline) (a : Rat) : Outline :=
  let (c, k) := degrees a
  s.map fun p => (p.1 * c - p.2 * k, p.1 * k + p.2 * c)

/-- A leg with both its ends: a line, or an arc with its centre, the square of its radius and its way round. -/
inductive Piece where
  | line (p q : P2)
  | arc (c : P2) (r2 : Surd) (ccw : Bool) (p q : P2)

/-- The legs of the outline, without those of no length, with the one that closes it. -/
def pieces (s : Outline) : Res (List Piece) := do
  let mut at_ := s.start
  let mut out : List Piece := []
  let legs := s.legs ++ [.to s.start]
  for leg in legs do
    match leg with
    | .to q => if at_ != q then out := .line at_ q :: out
    | .arc c ccw q =>
      let far := fun (p : P2) => (p.1 - c.1) * (p.1 - c.1) + (p.2 - c.2) * (p.2 - c.2)
      if (far q).isZero then refuse .invalid "an arc of a loft's outline with no radius" [.number (far q)]
      if far q != far at_ then
        refuse .invalid s!"an arc of a loft's outline whose ends {toldPoint at_} and {toldPoint q} are not as far from its centre"
      out := .arc c (far q) ccw at_ q :: out
    | .bend .. => refuse .unsupported "a loft through an outline with a parabola or another conic"
    at_ := leg.stop
  if out.isEmpty then refuse .invalid "a loft through an outline that is one point"
  return out.reverse

/-- For a whole circle, its centre. -/
def round? (l : List Piece) : Option P2 := match l with
  | .arc c r2 w _ _ :: rest =>
    if rest.all fun | .arc c' r2' w' _ _ => c == c' && r2 == r2' && w == w' | _ => false then some c else none
  | _ => none

end Outline

/-- How the points of a loft's outlines are matched. -/
inductive Matching where
  /-- Leg to leg with the least twist where the numbers of legs are the same, and by direction where they are not. -/
  | auto
  /-- By direction from each outline's centre of area. -/
  | direction
  /-- Leg to leg, from the first leg of each outline on. -/
  | inOrder
deriving BEq, Repr, Inhabited

namespace Outline

/-- Numbers of a loft are kept to this many bits after the point, in a unit no smaller than any of its coordinates. -/
def bits : Nat := 120

local notation "B" => bits

/-- An outline in enclosures, counterclockwise: its pieces, whether it is a whole circle, its centre of area, or of
the circle, and twice its area. -/
structure Traced where
  spans : Array Span
  whole : Bool
  centre : Fix × Fix
  twice : Fix
deriving Inhabited

/-- Twice the area inside a closed curve of pieces, counted as positive on the left, or with `m` twice what the two
curves add together to that of their sum. Its numbers have the bits of `Tight`. -/
def twiceArea (l : Array Span.Lines) (m : Array Span.Lines := l) : Fix :=
  (l.zip m).foldl (init := Fix.zero) fun a (p, q) => a + (Span.integral p.x q.dy - Span.integral p.y q.dx)

/-- `traced k s` is the outline `s` with its coordinates divided by `2ᵏ`. -/
def traced (k : Int) (s : Outline) : Res Traced := do
  let l ← s.pieces
  let small := fun (x : Iv) (k : Int) => Fix.ofIv B <|
    let q : Rat := if k ≥ 0 then mkRat 1 (2 ^ k.toNat) else (2 ^ (-k).toNat : Nat)
    ⟨x.lo * q, x.hi * q⟩
  let more := B + k.natAbs + 8
  let one := fun (x : Surd) => small (Iv.ofSurd x more) k
  let two := fun (p : P2) => (one p.1, one p.2)
  let spans : List Span ← l.mapM fun
    | .line p q => return .line (two p) (two q)
    | .arc c r2 ccw p q => do
      let r := small (Iv.sqrtOfSquare (Iv.ofSurd r2 (2 * more)) more) k
      let at_ := fun (p : P2) => match Fix.angle B (one (p.1 - c.1)) (one (p.2 - c.2)) with
        | some a => (return a : Res Fix)
        | none => refuse .undecided "the direction of an end of an arc of a loft's outline"
      let a ← at_ p
      let turn := (Fix.pi B).times 2
      if p == q then return .arc (two c) r a (if ccw then a + turn else a - turn)
      let e ← at_ q
      let d := e - a
      -- Both angles are within half a turn of zero, so one turn more or less is all that may be missing.
      if d.hasZero then refuse .undecided "how far an arc of a loft's outline turns"
      return .arc (two c) r a (if ccw then (if d.lo > 0 then e else e + turn) else (if d.hi < 0 then e else e - turn))
  let spans := spans.toArray
  let area := twiceArea (spans.flatMap (·.halves B))
  if area.hasZero then refuse .invalid s!"a loft through an outline at height {s.height} that encloses no area"
  let (spans, twice) := if area.lo > 0 then (spans, area) else (spans.reverse.map Span.back, area.neg)
  match round? l with
  | some c => return ⟨spans, true, two c, twice⟩
  | none =>
    let whole := spans.flatMap (·.halves B)
    -- The integrals of `x` and of `y` over the inside, from those of `x² dy / 2` and `-y² dx / 2` around it.
    let x := whole.foldl (init := Fix.zero) fun a p => a + Span.integral (p.x.mul p.x) p.dy
    let y := whole.foldl (init := Fix.zero) fun a p => a - Span.integral (p.y.mul p.y) p.dx
    let some gx := x.over? Tight.fine twice | refuse .undecided "the centre of a loft's outline"
    let some gy := y.over? Tight.fine twice | refuse .undecided "the centre of a loft's outline"
    let more := fun (x : Fix) => (⟨x.lo * 2 ^ (B - Tight.fine), x.hi * 2 ^ (B - Tight.fine)⟩ : Fix)
    return ⟨spans, false, (more gx, more gy), twice⟩

/-- An angle moved by whole turns to within half a turn of `near`, as far as the middles of both tell. -/
def lifted (a near : Fix) : Fix :=
  let turn := (Fix.pi B).times 2
  a - turn.times ((2 * (a.mid - near.mid) + turn.mid) / (2 * turn.mid))

def less (p q : Fix × Fix) : Fix × Fix := (p.1 - q.1, p.2 - q.2)
def dot (p q : Fix × Fix) : Fix := Fix.mul B p.1 q.1 + Fix.mul B p.2 q.2
def cross (p q : Fix × Fix) : Fix := Fix.mul B p.1 q.2 - Fix.mul B p.2 q.1

/-- `hit s g d` is the place where the ray from `g` in the direction `d` leaves the inside through the piece `s`: a
point for a line, and an angle for an arc. It is `none` where that is not shown to be a place between the ends of the
piece. -/
def hit (s : Span) (g d : Fix × Fix) : Option ((Fix × Fix) ⊕ Fix) := match s with
  | .line p q => do
    let e := less q p
    let t ← (cross (less g p) d).over? B (cross e d)
    if t.lo > 0 && t.hi < 2 ^ B then some (.inl (p.1 + Fix.mul B e.1 t, p.2 + Fix.mul B e.2 t)) else none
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
    if (if turn.lo > 0 then (at_ - a).lo > 0 && (e - at_).lo > 0 else (a - at_).lo > 0 && (at_ - e).lo > 0) then some (.inr at_) else none

/-- The pieces of a whole circle between the directions `l`, which run once around. -/
def circleAt (t : Traced) (l : Array Fix) : Res (Array Span) := do
  let some (Span.arc c r _ _) := t.spans[0]? | refuse .unsupported "a loft through a circle that is not one"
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

/-- The outlines `l` cut where any of them has a corner, in the same directions from the centre of each. Corners in
directions that differ by less than one part in `2⁴⁰` of a unit are taken as one. -/
def byDirection (l : Array Traced) : Res (Array (Array Span)) := do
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
    s!"a loft matched by direction, through an outline (number {i + 1} from below) not all of which is seen from its centre; give all outlines as many legs"
  (Array.range l.size).mapM fun i => do
    let t := l[i]!
    if t.whole then return ← circleAt t (groups.map (·.1))
    let n := t.spans.size
    -- For each direction, the leg that it is on, and where on it, with nothing for its start.
    let corner := fun (g : Nat) => (groups[g]!.2.2.find? (·.1 == i)).map (·.2)
    let some g₀ := (List.range groups.size).find? fun g => (corner g).isSome | unseen i
    let mut leg := (corner g₀).getD 0
    let mut cuts : Array (Nat × Option ((Fix × Fix) ⊕ Fix)) := #[]
    for k in [0:groups.size] do
      let g := (g₀ + k) % groups.size
      match corner g with
      | some j =>
        -- The corners must come in the order in which the outline has them.
        if k > 0 && j != (leg + 1) % n then unseen i
        leg := j
        cuts := cuts.push (j, none)
      | none =>
        let some h := hit t.spans[leg]! t.centre groups[g]!.2.1 | unseen i
        cuts := cuts.push (leg, some h)
    if (cuts.filter (·.2.isNone)).size != n then unseen i
    let made ← (Array.range cuts.size).mapM fun k => do
      let (j, from_) := cuts[k]!
      let to_ := (cuts[(k + 1) % cuts.size]!).2
      match t.spans[j]! with
      | .line p q =>
        let p' := match from_ with | some (.inl x) => x | _ => p
        let q' := match to_ with | some (.inl x) => x | _ => q
        if (dot (less q' p') (less q p)).lo ≤ 0 then unseen i
        return Span.line p' q'
      | .arc c r a e =>
        let a' := match from_ with | some (.inr x) => x | _ => a
        let e' := match to_ with | some (.inr x) => x | _ => e
        if (Fix.mul B (e' - a') (e - a)).lo ≤ 0 then unseen i
        return Span.arc c r a' e'
    return turnedOn ((groups.size - g₀) % groups.size) made

/-- `matched l how` is the outlines `l` cut into the same number of pieces, those with the same number belonging
together. -/
def matched (l : Array Traced) (how : Matching) : Res (Array (Array Span)) := do
  let cornered := (Array.range l.size).filter fun i => !l[i]!.whole
  if cornered.isEmpty then
    let quarter := (Fix.pi B).parts 2
    return ← l.mapM fun t => circleAt t ((Array.range 4).map fun i => quarter.times (i : Nat))
  let same := cornered.all fun i => l[i]!.spans.size == l[cornered[0]!]!.spans.size
  if how == .direction || how == .auto && !same then return ← byDirection l
  if !same then refuse .invalid "a loft matched leg to leg, through outlines with different numbers of legs"
  let mut out : Array Traced := #[]
  let mut last : Option Traced := none
  for t in l do
    let mut t := t
    if !t.whole then
      if let some s := last then
        if how == .auto then t := { t with spans := turnedOn (leastTwist s t) t.spans }
      last := some t
    out := out.push t
  (Array.range l.size).mapM fun i => do
    if !out[i]!.whole then return out[i]!.spans
    let beside := (cornered.toList.reverse.find? (· < i)).getD cornered[0]!
    circleAt out[i]! (← ways out[beside]!)

end Outline
end LeanKernel.Loft
