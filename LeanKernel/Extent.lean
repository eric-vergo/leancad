import LeanKernel.Region

/-!
# Whether a surface that ends somewhere covers a face

A surface in a file may be written without ends, as a cylinder is, or only as far as a curve or a net of control points goes.
In this file we show of one that ends that it reaches past every loop of a face on it, and that it covers the face once.

For a surface that a curve sweeps out, along a direction or about an axis, all is seen in the plane of the curve, as a `Sweep`
takes the points of space there. The loops start on the curve and do not pass its ends, so that they never leave it. What a face
has beyond its loops could then only be where the swept surface comes to its axis. So there the curve has to go too, or the
surface must not come to its axis again.

A net is taken to the plane by the chart of its surface (`Unrolled`). It is nowhere folded over, its rim does not meet the loops,
the loops are to the left of the rim, and the rim is not in the face. Then the net covers the face, and once. Two sides of a net
that are one are no part of its rim, and neither is a side that is one point.

## Main definitions

* `Patch.range`: bounds of the polynomial of a surface along a piece.
* `Extent.ahead`: whether a curve does not turn back.
* `Extent.oneWay`: whether a curve leads one way where two surfaces meet.
* `Extent.once`: whether a curve runs once between its ends.
* `Extent.Sweep`, `Extent.Sweep.covers`: a swept surface.
* `Extent.Net`, `Extent.Net.covers`: a net.

## Tags

trimmed surface, parameter domain, winding number, immersion
-/

namespace LeanKernel

namespace Patch

/-- Bounds of the polynomial of `s` over the piece `p`: those of its Bernstein coefficients. -/
def range (p : Patch) (s : Surf) : Option Iv := do
  let (f, w) := p.along s
  let one : Weighed := ⟨⟨[⟨[Fine.ofRat 1]⟩]⟩, 0⟩
  let w := one.raised w f.k
  guard (f.num.c.length = w.c.length && (f.num.c.zip w.c).all fun (a, b) => a.c.length = b.c.length)
  let l := (f.num.c.zip w.c).flatMap fun (a, b) => (a.c.zip b.c).map fun (x, y) => x.iv.mul (Iv.over y.iv) Fine.bits
  return l.tail.foldl (fun a b => ⟨min a.lo b.lo, max a.hi b.hi⟩) (← l.head?)

/-- `above s b n l` holds only if the polynomial of `s` is at least `b` along the pieces `l`, which are halved in at most `n` steps. -/
def above (s : Surf) (b : Rat) : Nat → List Patch → Bool
  | _, [] => true
  | 0, _ => false
  | n + 1, p :: l => match p.range s with
    | none => false
    | some x => if x.lo ≥ b then above s b n l else if x.hi < b then false else let (u, v) := p.halves; above s b n (u :: v :: l)

/-- A piece of a curve the other way round. -/
def back (p : Patch) : Patch := ⟨p.net.reverse⟩

/-- The point `q` as a piece. -/
def dot (q : Pole) : Patch := .curve [q]

end Patch

namespace Extent

/-- Pieces no wider than this say nothing of which way a curve goes that is known within `d`. Where a curve turns back by corners of less than
60°, one of its pieces is at 60° or more to the way there. Its chord is 7/8 of its width or more, so that it leads more than `4 d` to the side,
and there is no room for that: two curves that are both within `d` of the same surfaces across each other are not `4 d` apart. -/
def fine (d : Rat) : Rat := 6 * d

/-- `gathered m start l` holds only if pieces of `l` no wider than `m` that follow each other all stay within `m` of the start of the first of
them. That is `start` where such pieces came before `l`. -/
def gathered (m : Rat) : Option (V3 Iv) → List Patch → Bool
  | _, [] => true
  | start, p :: l =>
    if p.wide ≤ m then
      let o := start.getD p.first.place
      let v := p.box - o
      [v.x, v.y, v.z].all (fun x => -m ≤ x.lo && x.hi ≤ m) && gathered m (some o) l
    else gathered m none l

/-- The pieces of `l` wider than `m`, each with the smaller pieces just before it. Those are `small` where they came before `l`, the last
of them first. -/
def strides (m : Rat) (small : List Patch) : List Patch → List (List Patch × Patch)
  | [] => []
  | p :: l => if p.wide ≤ m then strides m (p :: small) l else (small.reverse, p) :: strides m [] l

/-- The way from the start of the pieces `small` to the end of the piece `p` that follows them. -/
def stride (small : List Patch) (p : Patch) : V3 Iv := p.last.place - ((small.head?.getD p).first).place

/-- The way in which the curve of the pieces `l`, which is known within `d`, sets out: the chord of its first part that is not too small to
tell (`fine`). A smaller part may lead anywhere. -/
def outset (d : Rat) (l : List Patch) : Option (V3 Iv) :=
  (strides (fine d) [] (l.flatMap (Patch.parts (fine d) 8))).head?.map fun (_, p) => p.chord

/-- Whether the curve of the pieces `l`, which is known within `d`, does not turn back: it is cut into parts of which each is `Patch.steady` or
too small to tell (`fine`), the small ones stay together, and the chords of the others are less than 60° apart, each from the next. Small
ones may lead back a little, but not so far that the next piece does not make up for it. -/
def ahead (d : Rat) (l : List Patch) : Bool :=
  let l := l.flatMap (Patch.parts (fine d) 8)
  let long := strides (fine d) [] l
  long.all (fun (small, p) => p.steady && Patch.slight (mkRat 7 8) (stride small p) p.chord) && gathered (fine d) none l &&
    (long.zip (long.drop 1)).all fun (a, b) => Patch.slight (mkRat 1 2) a.2.chord b.2.chord

/-- At most this many pieces are looked at for `l`: some for each, and more for the few that are halved down to the accuracy. It limits
the time that a check takes, and what it cuts short is noted as not shown. -/
def steps {α : Type} (l : List α) : Nat := 256 + 16 * l.length

/-- Whether the curve of the pieces `l` goes one way along the curve in which the surfaces `s` and `t` meet, at an angle (`Patch.crosses`).
Where small pieces lead back, the next piece makes up for it there too. -/
def oneWay (s t : Surf) (d : Rat) (l : List Patch) : Bool :=
  let l := l.flatMap (Patch.parts (fine d) 8)
  Patch.crosses s t (fine d) none (steps l) l && (strides (fine d) [] l).all fun (small, p) => small.isEmpty ||
    let b := (Patch.mk ((p :: small).flatMap (·.net))).box
    let w := (s.gradOver b).cross (t.gradOver b)
    let (x, y) := ((stride small p).dot w, p.chord.dot w)
    x.lo > 0 && y.lo > 0 || x.hi < 0 && y.hi < 0

/-- The first part of a curve that is steady, and the rest. -/
private def first : Nat → List Patch → Option (Patch × List Patch)
  | _, [] => none
  | n, p :: l => if p.steady then some (p, l) else match n with
    | 0 => none
    | n + 1 => let (a, b) := p.halves; first n (a :: b :: l)

/-- `once d l` holds only if the curve of the pieces `l`, which goes ahead (`ahead`), comes back to neither of its ends in between. On a
curve that closes on itself it could otherwise go round again. A part at each end goes straight on from there, and the rest does not
come within `4 d`, which is more than two curves can be apart that are both within `d` of the same surfaces. -/
def once (d : Rat) (l : List Patch) : Bool :=
  let clear := fun (q : Pole) (l : List Patch) => l.isEmpty || Patch.comes q.place (4 * d) (steps l) l == some false
  -- A piece at an end that is shorter than `d` says nothing of where the curve goes.
  let long := fun (l : List Patch) => l.dropWhile fun p => p.wide ≤ d
  match l.head?, l.getLast?, first 24 (long l) with
  | some _, some _, some (_, []) => true
  | some p, some q, some (a, rest) =>
    let rest := long (rest.reverse.map Patch.back)
    if rest.isEmpty then true else match first 24 rest with
    | none => false
    | some (b, rest) =>
      let (p, q) := (p.first, q.last)
      clear p rest && clear q rest && ((p.place - q.place).long.hi ≤ d || clear p [b] && clear q [a])
  | _, _, _ => false

/-- How the points of space are seen in the plane of a curve that sweeps out a surface. -/
inductive Sweep where
  /-- Along a direction, by two coordinates across it. -/
  | drawn (e g : P3)
  /-- About the axis through `o` along `z`, by the distance from it and the height along it. -/
  | turned (o z : P3)

namespace Sweep

/-- The middle of a box. -/
def exact (v : V3 Iv) : P3 := let v := v.mid; ⟨Surd.ofRat v.x, Surd.ofRat v.y, Surd.ofRat v.z⟩

/-- Two directions across `v` and each other. -/
def across (v : P3) : P3 × P3 :=
  let less := fun (x y : Surd) => x.abs.lt y.abs
  let u := v.cross (if less v.x v.y && less v.x v.z then vec 1 0 0 else if less v.y v.z then vec 0 1 0 else vec 0 0 1)
  (u, v.cross u)

def along (v : V3 Iv) : Sweep := let (e, g) := across (exact v); .drawn e g
def about (o z : V3 Iv) : Sweep := .turned (exact o) (exact z)

/-- How far a piece is from the plane through `o` across `n`, on the side of `n`. -/
def height (p : Patch) (o n : P3) : Option Iv := do return (← p.range (.plane n (n.dot o))).mul (Iv.over (V3.of n : V3 Iv).long) Fine.bits

/-- Where a piece is. -/
def at_ (k : Sweep) (p : Patch) : Option (Iv × Iv) := do
  match k with
  | .drawn e g => return (← height p (vec 0 0 0) e, ← height p (vec 0 0 0) g)
  | .turned o z => return (Iv.sqrtOfSquare (← p.range (.cyl o z 0)), ← height p o z)

/-- Whether a difference is at most `d` either way. -/
def within (x : Iv) (d : Rat) : Bool := x.hi ≤ d && -d ≤ x.lo

/-- Whether the curve `w` comes near the point `q`, within `3 d` along each coordinate. -/
def meets (k : Sweep) (q : Iv × Iv) (d : Rat) : Nat → List Patch → Bool
  | _, [] => false
  | 0, _ => false
  | n + 1, p :: l => match k.at_ p with
    | none => false
    | some (x, y) =>
      let apart := fun (a b : Iv) => a.lo > b.hi + 2 * d || b.lo > a.hi + 2 * d
      if apart x q.1 || apart y q.2 then meets k q d n l
      else if x.hi - x.lo ≤ d && y.hi - y.lo ≤ d then true
      else let (a, b) := p.halves; meets k q d n (a :: b :: l)

/-- `stays k e i d n l` holds only if the pieces `l` do not pass the end `e` of the curve, from which it goes in the direction `i`:
what is within `4 d` of the end is no more than `2 d` beyond it. Something that starts on the curve, and is always within `d` of the
surface, would come to a point between these before it had left the curve there. -/
def stays (k : Sweep) (e : Iv × Iv) (i : Rat × Rat) (d : Rat) : Nat → List Patch → Bool
  | _, [] => true
  | 0, _ => false
  | n + 1, p :: l => match k.at_ p with
    | none => false
    | some (x, y) =>
      let (x, y) := (x - e.1, y - e.2)
      let off := fun (x : Iv) => x.lo ≥ 4 * d || x.hi ≤ -4 * d
      if off x || off y || (.ofRat i.1 * x + .ofRat i.2 * y).lo ≥ -2 * d then stays k e i d n l
      else let (a, b) := p.halves; stays k e i d n (a :: b :: l)

/-- The direction in which a curve sets out from the start of the piece `p`, with 1 for its larger part. -/
private def inward (k : Sweep) (p : Patch) : Option (Rat × Rat) := do
  let l ← p.net.mapM fun r => k.at_ (.dot (r.headD default))
  let (x, y) ← l.head?
  l.tail.findSome? fun (u, v) =>
    let (u, v) := (u - x, v - y)
    let m := max u.mid.abs v.mid.abs
    if u.signOf.isNone && v.signOf.isNone || m = 0 then none else some (Iv.down (u.mid / m), Iv.down (v.mid / m))

/-- The direction from the axis on which the curve `w` is furthest from it. -/
def aside (o z : P3) (w : List Patch) : P3 :=
  let out := fun (p : Pole) => let d := exact p.place - o; d - z.smul (z.dot d / z.dot z)
  let e := (w.flatMap fun p => [out p.first, out p.last, out p.halves.1.last]).foldl (fun m v => if (m.dot m).lt (v.dot v) then v else m) (vec 0 0 0)
  -- A vector of few digits near it does as well, as it is made square to the axis.
  let round := fun (x : Surd) => Surd.ofRat (Iv.down (Iv.ofSurd x).mid)
  let e : P3 := ⟨round e.x, round e.y, round e.z⟩
  e - z.smul (z.dot e / z.dot z)

/-- Whether the pieces `l` are in the plane through the axis `(o, z)` and the vector `e`, within `d`, and for a `half` on the side of `e`. -/
def meridian (o z e : P3) (half : Bool) (d : Rat) (l : List Patch) : Bool :=
  let n := z.cross e
  !e.isZero && l.all (fun p => (height p o n).any fun x => -d ≤ x.lo && x.hi ≤ d) &&
    (!half || Patch.above (.plane e (e.dot o)) (-(d * (V3.of e : V3 Iv).long.lo)) (steps l) l)

/-- The function of a point of the axis that is zero where the surface comes to it, with its slope along the axis. -/
private def poleAt (s : Surf) (p : V3 Brep.Slope) : Option Brep.Slope := match s with
  | .spun c a q => some (Surf.turning a q (p - V3.of c)).2.1
  | .lathe c a o v w b => some (Surf.lathed a o v w b (p - V3.of c)).2.1
  | _ => none

/-- Whether the surface `s` comes to its axis `(o, z)` nowhere between the heights `lo` and `hi` but at the ones `known`. -/
private def noPole (s : Surf) (o z : P3) (known : List Iv) : Nat → Rat → Rat → Bool
  | 0, _, _ => false
  | n + 1, lo, hi =>
    let at_ := fun (t : Iv) =>
      let one := fun (o z : Surd) => (⟨.ofSurd o + .ofSurd z * t, ⟨.ofSurd z, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩ : Brep.Slope)
      poleAt s ⟨one o.x z.x, one o.y z.y, one o.z z.z⟩
    match at_ ⟨lo, hi⟩ with
    | none => false
    | some v =>
      let sign := fun (t : Rat) => (at_ ⟨t, t⟩).bind (·.at_.signOf)
      if v.at_.signOf.isSome then true
      else if v.d.x.signOf.isSome && ((sign lo).isSome && sign lo == sign hi || known.any fun h => lo ≤ h.lo && h.hi ≤ hi) then true
      else
        -- A zero is less likely off the middle.
        let m := lo + (hi - lo) * mkRat 5 11
        noPole s o z known n lo m && noPole s o z known n m hi

/-- `covers k s w ends loops d far` holds only if the curve `w`, swept out as `k` says, covers a face of the surface `s` with these
loops, where the curve and the edges are within `d` of the surface, and nothing is further than `far` from the origin. The curve
has `ends`, or is a whole section of the surface as far as anything goes. -/
def covers (k : Sweep) (s : Surf) (w : List Patch) (ends : Bool) (loops : List (List Patch)) (d far : Rat) : Bool := Id.run do
  let place := fun (q : Pole) => k.at_ (.dot q)
  let (some p, some q) := (w.head?, w.getLast?) | return false
  let (some a, some b) := (place p.first, place q.last) | return false
  if let .turned o z := k then unless meridian o z (aside o z w) ends d w do return false
  unless loops.all fun l => ((l.head?.map (·.first)).bind place).any fun q => k.meets q d (steps w) w do return false
  if !ends then return true
  unless ahead d w do return false
  let onAxis := fun (e : Iv × Iv) => k matches .turned .. && e.1.hi ≤ d
  let stays := fun (e : Iv × Iv) (p : Patch) => (k.inward p).any fun i => k.stays e i d (steps loops.flatten) loops.flatten
  let free := (onAxis a || stays a p) && (onAxis b || stays b q.back)
  match k with
  | .drawn .. =>
    -- One that closes is a whole section if it goes round once.
    if within (a.1 - b.1) d && within (a.2 - b.2) d then
      return ((Unrolled.of s (w.map (·.first.place))).bind fun (c, _) => Loop.of c w).any fun l => l.round.1.natAbs = 1 && l.round.2 = 0
    return !loops.isEmpty && free
  | .turned o z =>
    if onAxis a && onAxis b then return true
    if loops.isEmpty || !free then return false
    let known := (if onAxis a then [a.2] else []) ++ if onAxis b then [b.2] else []
    -- A sheet of a quadric that goes on without end comes to its axis once.
    if let .quad _ _ _ _ q := s then return q.sign ≥ 0 && !known.isEmpty
    let far := far + (V3.of o : V3 Iv).long.hi
    return noPole s o z known 24 (-far) far
end Sweep

/-- A net of Bézier pieces: rows along the first parameter, each with its pieces along the second. -/
abbrev Net := List (List Patch)

namespace Net

private def same (p q : Pole) : Bool :=
  let one := fun (x y : Fine) => x.iv.lo = y.iv.lo && x.iv.hi = y.iv.hi
  one p.x q.x && one p.y q.y && one p.z q.z && one p.w q.w

/-- Whether two control points may be at one place, for weights that differ. -/
private def meet (p q : Pole) : Bool :=
  let one := fun (x y : Iv) => x.lo ≤ y.hi && y.lo ≤ x.hi
  let (p, q) := (p.place, q.place)
  one p.x q.x && one p.y q.y && one p.z q.z

/-- The four sides of a net, each along its parameter: at the start and the end of the first, and of the second. -/
def sides (l : Net) : (List Patch × List Patch) × (List Patch × List Patch) :=
  let on := fun (l : List (List Pole)) => l.map Patch.curve
  ((on ((l.headD []).map fun p => p.net.headD []), on ((l.getLastD []).map fun p => p.net.getLastD [])),
    (on (l.map fun r => (r.headD default).net.map (·.headD default)), on (l.map fun r => (r.getLastD default).net.map (·.getLastD default))))

/-- Whether two sides are written as one. -/
def one (a b : List Patch) : Bool :=
  let (a, b) := (a.flatMap (·.net.flatten), b.flatMap (·.net.flatten))
  a.length = b.length && (a.zip b).all fun (p, q) => same p q

/-- Whether a side is one point. -/
def point (l : List Patch) : Bool :=
  let l := l.flatMap (·.net.flatten)
  l.all (meet (l.headD default))

/-- The rim of a net, as loops with the net on the left where its first parameter goes to the right and its second one up. -/
def rim (l : Net) : List (List Patch) :=
  let ((a, b), (c, d)) := l.sides
  let back := fun (l : List Patch) => l.reverse.map Patch.back
  let l := if one a b then if one c d then [] else [c, back d] else if one c d then [b, back a] else
    [[c, b, back d, back a].flatMap fun s => if point s then [] else s]
  l.filter (!point ·)

/-- A vector along the normal of a piece, the first parameter to the right and the second one up, times the third power of its
weight. For the weighted coordinates `a` and the weight `w` it is `w (a₁ × a₂) + w₂ (a × a₁) + w₁ (a₂ × a)`, where 1 and 2 stand for
the two derivatives. -/
private def normal (p : Patch) : V3 Grid :=
  let less := fun (p q : Pole) => (⟨p.x + -q.x, p.y + -q.y, p.z + -q.z, p.w + -q.w⟩ : Pole)
  let on := fun (p : Patch) => ((⟨p.table (·.x), p.table (·.y), p.table (·.z)⟩ : V3 Grid), p.table (·.w))
  let neg := fun (g : Grid) => (⟨g.c.map fun r => ⟨r.c.map (- ·)⟩⟩ : Grid)
  let cross := fun (a b : V3 Grid) => (⟨a.y * b.z + neg (a.z * b.y), a.z * b.x + neg (a.x * b.z), a.x * b.y + neg (a.y * b.x)⟩ : V3 Grid)
  let ((a, w), (a₁, w₁), (a₂, w₂)) :=
    (on p, on ⟨List.zipWith (List.zipWith less) (p.net.drop 1) p.net⟩, on ⟨p.net.map fun r => List.zipWith less (r.drop 1) r⟩)
  let (x, y, z) := (cross a₁ a₂, cross a a₁, cross a₂ a)
  let sum := fun (x y z : Grid) => w * x + w₂ * y + w₁ * z
  ⟨sum x.x y.x z.x, sum x.y y.y z.y, sum x.z y.z z.z⟩

/-- Whether a net is nowhere folded over, and then whether its normal is on the side of the vector `up` at each of its points, which
is given over a box. At a side that is one point there is no normal. There its zero may be off by as much as half of the digits. -/
private def unfolded (up : V3 Iv → V3 Iv) (l : List Patch) : Option Bool := go (steps l) l none
where go : Nat → List Patch → Option Bool → Option Bool
  | _, [], told => told
  | 0, _, _ => none
  | n + 1, p :: l, told =>
    let g := up p.box
    let m := normal p
    let flat := fun (g : Grid) => g.c.flatMap fun r => r.c.map Fine.iv
    let on := ((flat m.x).zip ((flat m.y).zip (flat m.z))).map fun (x, y, z) =>
      g.x.mul x Fine.bits + g.y.mul y Fine.bits + g.z.mul z Fine.bits
    let small := (on.foldl (fun (m : Rat) x => max m (max x.hi (-x.lo))) 0) / (2 ^ (Fine.bits / 2) : Nat)
    let side := if !on.any (·.signOf.isSome) then none else if on.all (·.lo ≥ -small) then some true
      else if on.all (·.hi ≤ small) then some false else none
    match side with
    | some k => if told.all (· == k) then go n l (some k) else none
    | none => let (a, b) := p.halves; go n (a :: b :: l) told

/-- `covers l s out loops` holds only if the net `l` covers a face of the surface `s` with these loops once. The face is on the side
`out` of the surface. A net without a rim covers all of it, and it covers it once if the line halfway between two sides that are each a
point goes once round. -/
def covers (l : Net) (s : Surf) (out : Bool) (loops : List (List Patch)) : Bool := (do
  let (k, _) ← Unrolled.of s (l.flatten.flatMap fun p => [p.first.place, p.last.place])
  let up : V3 Iv → V3 Iv ← match k with
    | .flat e g => some fun _ => e.cross g
    | .ball o .. => some fun b => b - o
    | _ => none
  let k := if ← unfolded up l.flatten then k else k.turned
  let rim := l.rim
  if rim.isEmpty then
    let ((a, b), (c, d)) := l.sides
    guard (one a b && point c && point d && l.all fun r => r.length ≥ 2)
    let o := (c.headD default).first.place
    let z := (d.headD default).first.place - o
    let (e, g) := Sweep.across (Sweep.exact z)
    let half ← l.mapM fun r => do return Patch.curve ((← r[r.length / 2]?).net.map (·.headD default))
    let r := (← Loop.of (.round o (V3.of e) (V3.of g) z) half).round
    return r.1.natAbs = 1
  guard (!loops.isEmpty)
  let rims ← rim.mapM fun r => do Loop.side k (← Loop.of k r)
  let inside ← (Region.Side.of s out loops).within
  -- No loop meets the rim, so that one of its points tells of all.
  guard (rim.all fun r => r.any fun p => inside p.first.place == some false)
  return (← loops.mapM (Loop.of k)).all fun t => rims.all (Loop.Side.keeps k · t) : Option Bool).getD false

end Net
end Extent
end LeanKernel
