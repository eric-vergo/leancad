import LeanKernel.Several

/-!
# Faces of a body set back

In this file we move chosen faces of a solid along their normals, into it or out of it, while all its other faces stay:

    def printable : Res Bodies := feature do (← pieces).setback ["split1"] (1 / 10)

The faces beside a chosen one are cut shorter or run on until they meet it where it is now. A plane, a ball, a cylinder and a
cone stay surfaces of their kinds, so the new solid is as exact as the old one.

The sides of the recipe are moved, each by itself, and a part of the recipe whose sides are more than its faces, as a turned profile
that is put together from triangles, is first written anew over its faces alone. Neither step is believed as such: the boundary of what
is made has to be that of the solid with the chosen faces moved, face by face and edge by edge (`Brep.opensTo`). Where it is not, the change
is made from the faces (`Solid.passedOver`) with the same check, or refused.

## Main definitions

* `LeanKernel.Solid.setbackOn`: a solid with chosen faces set back.
* `LeanKernel.Solid.setback`, `LeanKernel.Bodies.setback`: the faces that some features made, set back, on every body that has them.
* `LeanKernel.Bodies.facesMadeBy`: how many faces on which bodies that moves.
* `LeanKernel.Solid.overFaces`: a recipe over the faces of a solid alone.

## Tags

set back, offset, clearance, gap, face, move
-/

namespace LeanKernel

/-! ### A recipe over faces alone -/

namespace Refit

/-- Points in and around the solid with the boundary `b`, whose box is `box`: `n` that fill the box evenly, and some close to each edge
and each corner, in every direction. -/
def points (b : Brep) (box : Box) (n : Nat) : List P3 :=
  let size := (max (box.hi.1 - box.lo.1) (max (box.hi.2.1 - box.lo.2.1) (box.hi.2.2 - box.lo.2.2)))
  let near := fun (x : Rat) => mkRat (x * 4096).floor 4096
  let place := fun (x y z : Rat) => vec (.ofRat x) (.ofRat y) (.ofRat z)
  -- The digits of `k` in the base `p`, read backwards behind the point.
  let spread := fun (p k : Nat) => (digits p k k).foldr (fun (d : Nat) (x : Rat) => (x + (d : Rat)) / (p : Rat)) 0
  let even := (List.range n).map fun k =>
    let at_ := fun (lo hi : Rat) (p : Nat) => near (lo + (hi - lo) * spread p (k + 1))
    place (at_ box.lo.1 box.hi.1 2) (at_ box.lo.2.1 box.hi.2.1 3) (at_ box.lo.2.2 box.hi.2.2 5)
  let marks := (b.edges.flatMap fun e => e.mark :: e.corners).eraseDups
  let ways : List Rat := [-1, 0, 1]
  let close := marks.flatMap fun p =>
    let m := Box.point p
    [size / 100, size / 1000].flatMap fun r => ways.flatMap fun x => ways.flatMap fun y => ways.map fun z =>
      -- The steps differ a little, so that no point lies on a plane through `p` that is square to an axis or halfway between two.
      place (near (m.lo.1 + r * (x + 1 / 7))) (near (m.lo.2.1 + r * (y + 1 / 11))) (near (m.lo.2.2 + r * (z - 1 / 13)))
  close ++ even
where
  /-- The digits of a number in the base `p`, the last first. -/
  digits (p : Nat) : Nat → Nat → List Nat
    | 0, _ => []
    | f + 1, k => if k = 0 then [] else k % p :: digits p f (k / p)

/-- `clauses full yes no` is sets of places, as bits of a number below `full + 1`, such that each set of `yes` has a place in common with
each of them, and each set of `no` has none in common with one. They are few and small, not the fewest. There are none where a set of
`yes` lies in one of `no`. -/
def clauses (full : Nat) (yes no : List Nat) : Option (List Nat) := do
  let bits := (List.range (full.log2 + 1)).map (1 <<< ·)
  let found ← no.mapM fun f => do
    let all := full ^^^ (f &&& full)
    if yes.any (· &&& all = 0) then none
    return bits.foldl (fun c k => if c &&& k = 0 then c else let less := c ^^^ k; if yes.any (· &&& less = 0) then c else less) all
  let rec cover : Nat → List Nat → List Nat → List Nat
    | 0, _, _ => []
    | n + 1, left, l =>
      if left.isEmpty then [] else
        let best := l.foldl (fun (c, k) d => let m := left.countP (· &&& d = 0); if m > k then (d, m) else (c, k)) (0, 0)
        best.1 :: cover n (left.filter (· &&& best.1 ≠ 0)) l
  return cover no.length no found.eraseDups

end Refit

/-- `s.overFaces` is a recipe with the points of `s` whose sides are the faces of `s`, each once or a few times, and no other surface,
or none where such a recipe is not found. It is found from points of which it is known whether `s` holds them, and then its boundary is
compared with that of `s` (`Brep.bounds`). The mark is that of the boundaries that were compared. -/
def Solid.overFaces (s : Solid) : Option (Solid × Exactness) := do
  let b ← (Brep.make s).toOption
  let box ← b.extent
  let faces := b.sided.foldl (fun l f => if l.any (Solid.facesAs f) then l else l ++ [f]) []
  if faces.length < 2 || faces.length > 32 then none
  let full := (1 <<< faces.length) - 1
  let at_ := fun (p : Rat × Rat × Rat) => vec (.ofRat p.1) (.ofRat p.2.1) (.ofRat p.2.2)
  let around := box.grow ((box.hi.1 - box.lo.1 + (box.hi.2.1 - box.lo.2.1) + (box.hi.2.2 - box.lo.2.2)) / 40)
  let told := (Refit.points b around 1500).filterMap fun p =>
    let sides : List Int := faces.map fun (f, out) => if out then -(f.side p) else f.side p
    if sides.contains 0 then none else
      some ((sides.zipIdx.foldl (fun m (x, i) => if x > 0 then m ||| 1 <<< i else m) 0), s.holds p)
  let sets := fun (inside : Bool) => ((told.filter (·.2 == inside)).map (·.1)).eraseDups
  let (yes, no) := (sets true, sets false)
  let turn := fun (l : List Nat) => l.map (full ^^^ ·)
  let size := fun (l : List Nat) => l.foldl (fun n c => n + (List.range faces.length).countP (c.testBit ·)) 0
  let side := fun (f : Surf × Bool) => Solid.prim [(f.1, !f.2)] none
  let of := fun (c : Nat) => faces.zipIdx.filterMap fun (f, i) => if c.testBit i then some (side f) else none
  let all := fun (l : List Solid) => match l with | x :: rest => rest.foldl Solid.inter x | [] => .prim [] none
  let any := fun (l : List Solid) => match l with | x :: rest => rest.foldl Solid.union x | [] => .prim [] none
  let one := (Refit.clauses full yes no).map fun l => (size l, all (l.map fun c => any (of c)))
  let two := (Refit.clauses full (turn no) (turn yes)).map fun l => (size l, any (l.map fun c => all (of c)))
  let made ← match one, two with
    | some (n, x), some (m, y) => some (if m < n then y else x)
    | x, y => (x.or y).map (·.2)
  let c ← (Brep.make (block (at_ around.lo) (at_ around.hi) ∩ made)).toOption
  if !b.bounds c then none
  return (made, b.exactness.min c.exactness)

/-! ### The sides of a recipe moved -/

namespace Solid

/-- Whether the recipe `s` has no name, no remark and no mark in it, so that nothing of it is lost where it is written anew. -/
def isUnnoted (s : Solid) : Bool := s.tags.isEmpty && s.remarks.isEmpty && s.exactness == .exact

/-- Whether the recipe `s` has a union in it in which nothing is noted, as a profile that is put together from triangles has. Its parts share
sides that are no faces. -/
def isPieced : Solid → Bool
  | prim .. | refused _ => false
  | union a b => a.isUnnoted && b.isUnnoted || a.isPieced || b.isPieced
  | inter a b | diff a b => a.isPieced || b.isPieced
  | note _ s => s.isPieced

/-- `s.plainly anew` is the recipe `s` with each part that is a union, and in which nothing is noted, replaced by what `anew` gives for it, and
the least mark that `anew` gives. A part for which it gives none stays as it is, with what is in it replaced so. -/
protected def plainly (anew : Solid → Option (Solid × Exactness)) (s : Solid) : Solid × Exactness :=
  let parts := fun (_ : Unit) => match s with
    | prim .. | refused _ => (s, .exact)
    | union a b => let (a, m) := a.plainly anew; let (b, n) := b.plainly anew; (union a b, m.min n)
    | inter a b => let (a, m) := a.plainly anew; let (b, n) := b.plainly anew; (inter a b, m.min n)
    | diff a b => let (a, m) := a.plainly anew; let (b, n) := b.plainly anew; (diff a b, m.min n)
    | note n s => let (s, m) := s.plainly anew; (note n s, m)
  if s.isUnnoted && s.hasUnion then (anew s).getD (parts ()) else parts ()

/-- `f.awayBy t` is the surface `f` moved out along its normals by `t` or a little more, or in where `t` is negative (`Surf.out`). It is for a
side that no face lies on, where only the side matters: a plane and a cone move by a fraction, so that no root comes into the recipe. -/
def _root_.LeanKernel.Surf.awayBy (f : Surf) (t : Surd) : Res (Option Surf) := do
  let further := fun (x : Surd) => Surd.ofRat (mkRat ((up x.abs * 64).ceil) 64 * (if x.sign < 0 then -1 else 1))
  match f with
  | .plane n d => return some (.plane n (d + further (t * (← rootOf "a plane's normal" (n.dot n)))))
  | .cone c a k2 => return some (.cone (c - a.smul (further (t / (← rootOf "a cone's angle" (k2 / (1 + k2) * a.dot a))))) a k2)
  | _ => Surf.out f t

/-- `f.lies near g` is whether the surfaces `f` and `g` are one, or are parallel planes no further than `near` from each other. -/
def _root_.LeanKernel.Surf.lies (f : Surf) (near : Surd) (g : Surf) : Bool := match f, g with
  | .plane n d, .plane m e =>
    let k := n.dot m
    let apart := d - e * n.dot n / k
    ((n.cross m).dot (n.cross m)).isZero && (near * near * n.dot n - apart * apart).sign ≥ 0
  | _, _ => (g.same f).isSome

/-- `s.sidesCut turned` is the sides of the parts of the recipe `s`, each with whether its part is outside of it, and whether the part is
itself cut away, where `turned` says so of `s`. -/
def sidesCut (turned : Bool) : Solid → List (Surf × Bool × Bool)
  | prim sides _ => sides.map fun (f, flip) => (f, flip, turned)
  | union a b | inter a b => a.sidesCut turned ++ b.sidesCut turned
  | diff a b => a.sidesCut turned ++ b.sidesCut (!turned)
  | refused _ => []
  | note _ s => s.sidesCut turned

/-- `f.besideRound g g'` is where the plane `f` goes when the round face on `g` moves to `g'`, where `f` goes through the tip of the cone `g`,
along the axis of the cylinder `g`, or past the ball `g` in which rounds meet at a corner. A round is cut out of a part that such a
plane bounds: the plane through the two lines in which the round touches the faces beside it. After the change it goes through the
new lines, so it keeps its direction, and its distance from the axis or from the centre grows as the radius does. It is none for
other surfaces. -/
def _root_.LeanKernel.Surf.besideRound (f g g' : Surf) : Res (Option Surf) := do
  let grown := fun (n : P3) (d : Surd) (c c' : P3) (r2 r2' : Surd) => show Res (Option Surf) from do
    let far := d - n.dot c
    if far.isZero then return some (.plane n (n.dot c'))
    return some (.plane n (n.dot c' + far * (← rootOf "how a round grows" (r2' / r2))))
  match f, g, g' with
  | .plane n d, .cone c _ _, .cone c' _ _ => return if (n.dot c - d).isZero then some (.plane n (n.dot c')) else none
  | .plane n d, .cyl c a r2, .cyl c' _ r2' => if (n.dot a).isZero then grown n d c c' r2 r2' else return none
  | .plane n d, .sphere c r2, .sphere c' r2' => grown n d c c' r2 r2'
  | _, _, _ => return none

/-- `s.sidesMoved shown move grow turned` is the recipe `s` with each side of its parts moved: to where `move` says, asked about its surface with
whether the solid is inside it (`Use.out`), and where `move` says nothing, because no face of the solid is there, away from its own
part by what `grow` says. So where two parts share such a side, they go on overlapping, and a tool goes on reaching out of what it cuts.
The sides of what a round is cut out of go with the round (`Surf.besideRound`), except for faces, those that `shown` holds for.
`turned` is whether `s` is itself cut away. A name goes where its surface goes. -/
def sidesMoved (shown : Surf × Bool → Bool) (move : Surf × Bool → Option (Option Surf)) (grow : Surf → Surd) (turned : Bool) :
    Solid → Res Solid
  | prim sides box => do
    let l ← sides.mapM fun (f, flip) => do
      let to ← match move (f, flip == turned) with
        | some to => pure to
        | none => f.awayBy (if flip then -(grow f) else grow f)
      return (f, flip, to)
    -- Nothing is left inside a ball that shrinks away, and everything is outside of it.
    if l.any fun (_, flip, to) => to.isNone && !flip then
      return prim [(.plane (vec 0 0 1) 0, false), (.plane (vec 0 0 (-1)) (-1), false)] (some ⟨(0, 0, 0), (0, 0, 0)⟩)
    let made := l.filterMap fun (_, flip, to) => to.map (·, flip)
    let same := l.all fun (f, _, to) => to.any fun t => (t.same f).isSome
    if box.isNone || same then return prim made box else boxed made
  | union a b => return union (← a.sidesMoved shown move grow turned) (← b.sidesMoved shown move grow turned)
  | inter a b => return inter (← a.sidesMoved shown move grow turned) (← b.sidesMoved shown move grow turned)
  | diff a b => do
    let tool ← b.sidesMoved shown move grow (!turned)
    let round := match b.bare with
      | prim [(g, false)] _ => (move (g, turned)).join.map fun g' => (g, g')
      | _ => none
    let some (g, g') := round | return diff (← a.sidesMoved shown move grow turned) tool
    -- What a round is cut out of has sides that go with the round.
    let beside ← (a.oriented.filter fun (f, _) => f matches .plane ..).filterMapM fun (f, _) => do
      if (g.same f).isSome then return none
      return (← f.besideRound g g').map (f, ·)
    let moves := fun (f : Surf × Bool) => match beside.find? fun (h, _) => !shown f && (h.same f.1).isSome with
      | some (_, h) => some (some h)
      | none => move f
    return diff (← a.sidesMoved shown moves grow turned) tool
  | refused why => throwThe Refusal why
  | note n s => do
    let went := (s.sidesCut turned).map fun (f, flip, turned) => (f, flip, move (f, flip == turned))
    -- A side that is no face keeps its name only where no face has it, so that the name goes on meaning the face.
    let went ← went.filterMapM fun (f, flip, to) => match to with
      | some to => pure (to.map (f, ·))
      | none =>
        if went.any fun (g, _, to) => to.isSome && (g.same f).isSome then pure none else
          return (← f.awayBy (if flip then -(grow f) else grow f)).map (f, ·)
    let noted := went.filterMap fun (f, to) => if f.among (n.sides.map (·.1)) then some to else none
    let sides := (agreed (went.map fun (f, to) => (to, f.tagsIn n.sides))).filter (·.1.among noted)
    return note { n with sides := if n.sides.isEmpty then [] else sides } (← s.sidesMoved shown move grow turned)

/-! ### Set-backs -/

/-- `b.shapeTo to` is the shape of the boundary `b`, its faces told by the numbers that `to` gives them: its edges, each with which way it
bends, the faces beside it, its ends and its middle; its corners, each with the faces that meet there; and its whole faces. There is none
where `to` has no number for a face. -/
def _root_.LeanKernel.Brep.shapeTo (b : Brep) (to : Surf × Bool → Option Nat) :
    Option (List (Int × List Nat × List P3 × P3) × List (P3 × List Nat) × List Nat) := do
  let known := b.faceSides.map fun f => (f, (b.surfs[f.1]?).bind fun s => to (s, f.2))
  let at_ := fun (f : Nat × Bool) => (known.find? (·.1 == f)).bind (·.2)
  let edges ← b.edges.mapM fun e => do
    let start := match e.curve, e.ends with
      | _, some (x, _) => x
      | .line .., _ => .t 0
      | _, _ => .turn 1 0
    let p := e.curve.point start
    -- The way out of the solid at `p`.
    let out := fun (u : Use) => (b.surfs[u.surf]?).map fun s => if u.out then s.grad p else -(s.grad p)
    let bend := match e.uses.map fun u => (u, out u) with
      | [(u, some n), (_, some m)] => (m.dot (n.cross (if u.fwd then e.curve.way start else -(e.curve.way start)))).sign
      | _ => 0
    return (bend, sortBy (α := Nat) (decide <| · < ·) (← e.uses.mapM fun u => at_ (u.surf, u.out)), e.corners, e.mark)
  let corners := (edges.flatMap (·.2.2.1)).eraseDups.map fun p => (p, ((edges.filter (·.2.2.1.contains p)).flatMap (·.2.1)).eraseDups)
  return (edges, corners, ← b.whole.mapM at_)

/-- `b.opensTo c move near` is whether the boundary `c` is found to be that of `b` with each face moved to where `move` says, and extended
until the faces meet, where a corner at which more than three faces meet may come apart into several, with short edges between them. It
does so where faces that go through one point move by themselves: two pieces of one ball, one of them hollow, no longer do.

Every face of `b` has moved to one of `c`, and `c` has no other. Each corner of `c` goes with one of `b`, the nearest of those at which all its
faces meet. An edge of `c` whose two ends go with one corner of `b`, and which is no longer than `near`, is one that came with it. All others
correspond to the edges of `b`: between the same faces, bent the same way, from the same corners. Three faces have to meet at a corner of `c`.
Where fewer do, as where a hole's rim touches an edge, none of them may move, and `b` has the same point. -/
def _root_.LeanKernel.Brep.opensTo (b c : Brep) (move : Surf × Bool → Option (Surf × Bool)) (near : Rat) : Bool :=
  let there := c.sided
  let place := fun (f : Surf × Bool) => there.findIdx? (facesAs f)
  let sorted := sortBy (α := Nat) (decide <| · < ·)
  let ordered := fun (l : List Nat) => match l with
    | [i, j] => [min i j, max i j]
    | l => l
  let middle := fun (p : P3) => let x := Box.point p; ((x.lo.1 + x.hi.1) / 2, (x.lo.2.1 + x.hi.2.1) / 2, (x.lo.2.2 + x.hi.2.2) / 2)
  let apart := fun (p q : Rat × Rat × Rat) => max (p.1 - q.1).abs (max (p.2.1 - q.2.1).abs (p.2.2 - q.2.2).abs)
  let still := b.sided.filterMap fun f => if (move f).any (facesAs f) then place f else none
  match b.shapeTo (fun f => (move f).bind place), c.shapeTo place with
  | some (l, corners, whole), some (m, points, whole') =>
    let old : List ((Rat × Rat × Rat) × List Nat) := corners.map fun (p, faces) => (middle p, faces)
    let goes : List (P3 × Option Nat) := points.map fun (q, faces) =>
      if faces.length < 3 then (q, if faces.all still.contains then corners.findIdx? (·.1 == q) else none) else
        let q' := middle q
        let l : List (Rat × Nat) := old.zipIdx.filterMap fun ((p, all), i) => if faces.all all.contains then some (apart p q', i) else none
        (q, (l.foldl (fun (m : Option (Rat × Nat)) x => if m.any (·.1 ≤ x.1) then m else some x) none).map (·.2))
    let cornerOf := fun (p : P3) => corners.findIdx? fun (x : P3 × List Nat) => x.1 == p
    let goal := fun (q : P3) => (goes.find? fun (x : P3 × Option Nat) => x.1 == q).bind fun (x : P3 × Option Nat) => x.2
    let ofOld := l.map fun (bend, faces, ends, _) => (bend, faces, ordered (ends.filterMap cornerOf))
    let ofNew := m.map fun (bend, faces, ends, mark) => (bend, faces, ordered (ends.filterMap goal), mark)
    let more := ofNew.filter fun (bend, faces, ends, _) => !ofOld.contains (bend, faces, ends)
    let rest := (ofNew.map fun (bend, faces, ends, _) => (bend, faces, ends)).filter ofOld.contains
    goes.all (·.2.isSome) && b.sided.all (fun f => ((move f).bind place).isSome) &&
      (List.range there.length).all (fun i => ofOld.any (·.2.1.contains i) || whole.contains i) &&
      sorted whole = sorted whole' && rest.length = ofOld.length && ofOld.all (fun x => ofOld.count x = rest.count x) &&
      more.all fun (_, _, ends, mark) => match ends with
        | [i, j] => i = j && (old[i]?).any fun (p, _) => apart p (middle mark) ≤ near
        | _ => false
  | _, _ => false

/-- `setHolds called before after picked t` is nothing where the boundary `after` is that of the solid with the boundary `before`, its
faces moved to where `move` says (`Brep.opensTo`), and else why not, in words. The faces are `called` so in words. -/
def setHolds (called : Surf × Bool → String) (before after : Brep) (move : Surf × Bool → Option (Surf × Bool)) (near : Rat) : Res Unit := do
  if before.opensTo after move near then return
  let there := after.sided
  let moved := before.sided.map fun f => (f, move f)
  if let some (f, _) := moved.find? fun (_, to) => !to.any fun g => there.any (facesAs g) then
    refuse .invalid s!"nothing would be left of {called f}" [.surf f.1]
  if let some (f, _) := there.find? fun f => !moved.any fun (_, to) => to.any (facesAs f) then
    refuse .unsupported s!"it would leave a face on {f.told}, where the solid has none" [.surf f]
  let beside := (before.edges.filter fun e => !after.edges.any fun h =>
    e.uses.length = h.uses.length && e.uses.all fun u => (before.surfs[u.surf]?).any fun f => (move (f, u.out)).any fun g =>
      h.uses.any fun v => (after.surfs[v.surf]?).any fun k => facesAs g (k, v.out)).flatMap (·.uses)
  match beside.findSome? fun u => (before.surfs[u.surf]?).bind fun f =>
      if (move (f, u.out)).any (facesAs (f, u.out)) then none else some (f, u.out) with
  | some f => refuse .unsupported s!"{called f} would not meet the faces beside it as before" [.surf f.1]
  | none => refuse .unsupported "its faces would not meet each other as before"

/-- Whether `t` is the number of a copy (`Copy.number`): `3`, or `3-2` in a pattern along two directions. -/
def isCopyNumber (t : String) : Bool := t.toList.head?.any Char.isDigit && t.toList.all fun c => c.isDigit || c == '-'

/-- `isMadeBy t f` is whether the feature `f` made the face of the name `t`, or copied it. The name begins with that of the feature that made
it, after what copies put in front, which is a name and a number for each: `mir.2.cut.plane` is made by `cut` and by `mir`. What
follows is no feature: `cuts.up.plane`, where `cuts` split by a tool called `up`, is made by `cuts` alone. -/
def isMadeBy (t f : String) : Bool :=
  let rec go : List String → Bool
    | x :: n :: rest => !rest.isEmpty && isCopyNumber n && go rest || x == f
    | _ => false
  go (t.splitOn ".")

/-- `s.withTheirFeature shown picked features` is the sides of the parts of the recipe `s`, each with whether the solid is inside its surface,
that have a name of one of `features`, or of a feature with faces among the faces `shown` of `s` that are all `picked`. -/
def withTheirFeature (s : Solid) (shown picked : List (Surf × Bool)) (features : List String) : List (Surf × Bool) :=
  let named : List ((Surf × Bool) × List String) := (s.surfTags.zip s.oriented).map fun ((f, tags), (_, flip)) =>
    ((f, !flip), ((tags.filter isQualified).map fun (t : String) => (t.splitOn ".").headD "").eraseDups)
  let of := fun (faces : List (Surf × Bool)) => (named.filter fun (f, _) => faces.any (facesAs f)).flatMap (·.2)
  let left := of (shown.filter fun f => !picked.any (facesAs f))
  let whole := (of picked).filter (!left.contains ·)
  let made := s.surfTags.map fun (_, tags) => tags.any fun t => features.any (isMadeBy t)
  ((named.zip made).filter fun ((_, l), m) => m || l.any whole.contains).map (·.1.1)

/-- `s.namedBy names turned` is the recipe `s` with a name for each side of its parts: what `names` says of the surface, with whether the solid is
inside it (`Use.out`). `turned` is whether `s` is itself cut away. No other name is left. -/
def namedBy (names : Surf × Bool → List String) (turned : Bool) : Solid → Solid
  | prim sides box => note { sides := sides.map fun (f, flip) => (f, names (f, flip == turned)), named := true } (prim sides box)
  | union a b => union (a.namedBy names turned) (b.namedBy names turned)
  | inter a b => inter (a.namedBy names turned) (b.namedBy names turned)
  | diff a b => diff (a.namedBy names turned) (b.namedBy names (!turned))
  | refused why => refused why
  | note n s =>
    let inner := s.namedBy names turned
    if n.mark == .exact && n.remarks.isEmpty then inner else note { mark := n.mark, remarks := n.remarks } inner

/-- `made.keepingNames s b c names move` is the solid `made`, with the boundary `c`, in which each face has the names of the face of `s` that
it was, or of all those that came to lie on one surface: `names` is those of the faces of its boundary `b` (`Brep.faceNaming`), and `move`
says where each face went. It is `made` itself where that is so already, or where the surfaces of `s` have no names of features. It is
refused where a face cannot keep its names. -/
def keepingNames (made s : Solid) (b c : Brep) (names : List Naming) (move : Surf × Bool → Option (Surf × Bool)) : Res Solid := do
  if !s.isNamed then return made
  let went : List ((Surf × Bool) × Naming) := (b.faceSides.zip names).filterMap fun ((i, out), n) => do
    let f ← b.surfs[i]?
    return (← move (f, out), n)
  -- Faces that come to lie on one surface are one face with the names of all.
  let want := went.map fun (f, _) => (f, Naming.join ((went.filter fun (g, _) => facesAs f g).map (·.2)))
  let alike := fun (l m : List String) => l.all m.contains && m.all l.contains
  let lost := fun (made : Solid) =>
    let now : List ((Surf × Bool) × Naming) := (c.faceSides.zip (c.faceNaming made (c.edgeNaming made))).filterMap fun ((i, out), n) =>
      (c.surfs[i]?).map fun f => ((f, out), n)
    want.find? fun (f, n) => !now.any fun (g, m) => facesAs f g && alike n.sure m.sure && n.maybe.all m.all.contains
  if (lost made).isNone then return made
  let had := (want.flatMap (·.2.all)).eraseDups
  let old := made.surfTags
  let again := made.namedBy (turned := false) fun (f, out) => match want.find? fun (g, _) => facesAs (f, out) g with
    | some (_, n) => n.sure
    | none => (f.tagsIn old).filter fun t => isQualified t && !had.contains t
  match lost again with
  | none => return again
  | some (f, n) => refuse .undecided s!"the face {(n.all.head?).getD "without a name"} would lose its name" [.surf f.1]

/-- Whether the boundary `b` is quick to read anew, so that a change of it can be tried several times: it has few edges, or not very many, and flat
and cylindrical faces alone. -/
def _root_.LeanKernel.Brep.isQuick (b : Brep) : Bool :=
  b.edges.length ≤ 20 || b.edges.length ≤ 60 && b.surfs.all fun | .plane .. | .cyl .. => true | _ => false

/-- `firstMade l` is the first of the results `l` that is not refused, or the first refusal where all are. -/
def firstMade {α : Type} : List (Unit → Res α) → Res α
  | [] => refuse .unsupported "there is no way to make it"
  | x :: rest => match x () with
    | .ok made => .ok made
    | .error why => match rest.findSome? fun y => (y ()).toOption with
      | some made => .ok made
      | none => .error why

/-- `s.setBy b names plain called picked t features parts` is the solid `s` with the boundary `b`, whose faces have the `names`,
where the faces `picked` are set back by `t`, and how exact the boundary of it is. It is made in the first of these ways whose boundary
is shown to be right: from the recipe as it stands, from the recipe `plain` over faces alone, and, unless `parts`, from the faces. In a
recipe the sides that are no faces first move like the faces of their feature, where these are all picked or it is one of `features`: a
tool that cut two bodies apart moves as a whole. Else those move away from their part that a moving face lies on or comes near to, so
that a boss still reaches into what it stands on, and the others stay. Then all stay, and then all move away. -/
def setBy (s : Solid) (b : Brep) (names : Thunk (List Naming)) (plain : Thunk (Solid × Exactness)) (called : Surf × Bool → String)
    (picked : List (Surf × Bool)) (t : Surd) (features : List String) (parts : Bool := false) : Res (Solid × Exactness) := do
  let still := fun (f : Surf) => !picked.any fun (g, out) => (g.facingOut out).same f == some false
  let there := b.sided
  let sure := fun (made : Solid) (mark : Exactness) => show Res (Solid × Exactness) from do
    let after ← Brep.make made
    setHolds called b after (shifted (-t) still) (32 * (Iv.ofSurd t.abs).hi)
    let made ← made.keepingNames s b after names.get (shifted (-t) still)
    return (made, mark.min after.exactness)
  let moving := fun (s : Solid) (mark : Exactness) => show Res (Solid × Exactness) from do
    let along := (s.withTheirFeature there picked features).filter fun f => !there.any (facesAs f)
    let to := fun (along : List (Surf × Bool)) (f : Surf × Bool) => show Option (Option Surf) from
      let all := along.any (facesAs f)
      if all || there.any (facesAs f) then some ((shifted (-t) (fun g => !all && still g) f).map fun (g : Surf × Bool) => g.1) else none
    let tried := fun (along : List (Surf × Bool)) (grow : Surf → Surd) => show Res (Solid × Exactness) from do
      sure (← s.sidesMoved (fun f => there.any (facesAs f)) (to along) grow false) mark
    let far := 2 * t.abs
    let near := fun (f : Surf) => picked.any fun (g, _) => f.lies far g
    let bare := (s.oriented.filter fun (f, flip) => !there.any (facesAs (f, !flip))).map (·.1)
    if bare.isEmpty then tried [] (fun _ => 0) else
    let stay : Surf → Surd := fun _ => 0
    let reach : Surf → Surd := fun _ => far
    let mixed : Surf → Surd := fun f => if near f then far else 0
    let ways : List (List (Surf × Bool) × (Surf → Surd)) := (if along.isEmpty then [] else [(along, reach)]) ++ [([], mixed)] ++
      (if !b.isQuick then [] else (if bare.any near then [([], stay)] else []) ++ (if bare.all near then [] else [([], reach)]))
    firstMade (ways.map fun (w : List (Surf × Bool) × (Surf → Surd)) => fun _ => tried w.1 w.2)
  match moving s .exact with
  | .ok made => return made
  | .error first =>
    let second := if s.isPieced then moving plain.get.1 plain.get.2 else .error first
    match second with
    | .ok made => return made
    | .error (why : Refusal) =>
      -- For a part of many edges the faces' own pieces take long, and hardly ever fit together.
      if parts || why.kind matches .invalid || b.edges.length > 20 then .error why else
      let l ← (s.passedOver b (-t) still).mapError fun _ => why
      let made := if t.sign > 0 then cuts s l else s ∪ unions l
      (sure (made.renamed s fun () => nearNames b t.abs (t.sign > 0) (fun f => !still f) s.surfTags false) .exact).mapError fun _ => why

/-- `twoDigits x` is `x` with everything after its first two digits left out, where `x` is above 0. -/
def twoDigits (x : Rat) : Rat :=
  let rec go : Nat → Rat → Rat
    | 0, u => u
    | n + 1, u => if x < 10 * u then go n (u / 10) else if 100 * u ≤ x then go n (u * 10) else u
  let u := go 40 1
  u * (x / u).floor

/-- `s.setBack b picked t features` is the solid `s` with the boundary `b` where the faces `picked`, all those on their surfaces with the solid on
the same side, are set back by `t`, among them all that `features` made, and how exact the boundaries read for it are. Where that is
refused, the refusal gives a smaller amount that was tried and can be made, if a few trials find one. -/
def setBack (s : Solid) (b : Brep) (picked : List (Surf × Bool)) (t : Surd) (features : List String := []) : Res (Solid × Exactness) :=
  let names := Thunk.mk fun _ => b.faceNaming s (b.edgeNaming s)
  let plain := Thunk.mk fun _ => s.plainly overFaces
  let called := b.called s
  match s.setBy b names plain called picked t features with
  | .ok made => .ok made
  | .error why =>
    -- Each trial reads a boundary anew. For a part that is not quick to read that takes too long to say no.
    if !b.isQuick then .error why else
    let tried := fun (x : Rat) => s.setBy b names plain called picked (.ofRat (if t.sign < 0 then -x else x)) features true
    let most := (Iv.ofSurd t.abs).lo
    let (lo, last) := (List.range 7).foldl (init := ((0, most), why)) fun ((lo, hi), last) _ =>
      let x := twoDigits (if lo = 0 then hi / 2 else (lo + hi) / 2)
      if x ≤ lo then ((lo, hi), last) else match tried x with
        | .ok _ => ((x, hi), last)
        | .error e => ((lo, x), e)
    if lo.1 = 0 then .error why else
      let size := Surd.ofRat (if t.sign < 0 then -lo.1 else lo.1)
      .error { last with why := s!"{last.why}; {size} fits", operands := last.operands ++ [.number size] }

/-- `s.facesMadeBy b features` is the faces of the boundary `b` of `s` that have a name of one of `features`, each as in `Brep.faceSides`. It is
refused where one of them has a name of another feature too, and where it is not told whether a face has such a name. -/
def facesMadeBy (s : Solid) (b : Brep) (features : List String) : Res (List (Nat × Bool)) := do
  let of := fun (t : String) => features.any (isMadeBy t)
  let names := b.faceNaming s (b.edgeNaming s)
  -- Where features gave all names and a face has none, nobody can say that these are all.
  if let some ((i, _), _) := (b.faceSides.zip names).find? fun (_, n) => s.isNamed && !n.sure.any isQualified && !n.all.any of then
    refuse .undecided s!"a face has no name of a feature, so it is not told whether {" or ".intercalate features} made it; pick the faces"
      ((b.surfs[i]?).toList.map .surf)
  let found ← (b.faceSides.zip names).filterMapM fun (f, n) => do
    let shown := (b.surfs[f.1]?).toList.map Refusal.Operand.surf
    if !n.all.any of then return none
    if !n.sure.any of then refuse .undecided s!"it is not told whether a face was made by {" or ".intercalate features}" shown
    if let some t := n.sure.find? fun t => isQualified t && !of t then
      refuse .invalid s!"the face {((n.sure.find? of).getD "")} is one face with {t}; name the feature that made that too, or pick the faces" shown
    return some f
  return found

/-- `s.setbackOn faces t madeBy` sets the faces that `faces` picks back by `t`: each moves along its normals, into the solid where `t` is above 0,
so that material comes off, and out of it where `t` is below 0, so that some is added. All other faces stay on their surfaces, and
where they meet a face that moved, they end sooner or run on to it. Every face and every edge is still there
afterwards, with a new short edge at most where more than three faces met, and the faces keep their names; where a face or an edge would
vanish, the change is refused, with the face and an amount that fits.

`madeBy` picks more faces, all those that the features of these names made, as a split made the walls of the bodies on
either side of it. A face that is one with a face of a feature that is not named is refused, as is one that runs on smoothly into a
face that stays.

The numbers are as exact as the boundary of `s` and that of what is made: the mark is the least of them. -/
protected def setbackOn (s : Solid) (faces : List FacePick) (t : Surd) (madeBy : List String := []) : Res Solid :=
    Res.asked "setbackOn" s!"a set-back of {t}" do
  if t.isZero then refuse .invalid "its amount is 0, so nothing moves" [.number t]
  if faces.isEmpty && madeBy.isEmpty then refuse .invalid "no face is picked"
  let b ← Brep.make s
  let named ← if madeBy.isEmpty then pure [] else s.facesMadeBy b madeBy
  let l := ((← b.pickFaces s faces).filterMap (b.faceSides[·]?) ++ named).eraseDups
  if l.isEmpty then refuse .invalid s!"no face was made by {" or ".intercalate madeBy}"
  s.smoothOut b l "set it back before the round is made, or pick both"
  let made ← s.setBack b (l.filterMap fun (i, out) => (b.surfs[i]?).map (·, out)) t madeBy
  return made.1.withMark (b.exactness.min made.2)

/-- `s.setback features t` sets every face that `features` made back by `t` (`Solid.setbackOn`). It is refused where one of them made no
face of `s`. The same call on a part of several bodies is `Bodies.setback`. -/
protected def setback (s : Solid) (features : List String) (t : Surd) : Res Solid := do
  if features.isEmpty then refuse .invalid "no feature is named"
  if let some f := features.find? fun f => !s.tags.any (isMadeBy · f) then
    refuse .invalid s!"no face of the part was made by {f}"
  s.setbackOn [] t features
end Solid

/-- `x.hasFaceOf f` is whether a side of the recipe of the body `x` has a name of the feature `f`. -/
def Body.hasFaceOf (x : Body) (f : String) : Bool := x.shown.isNone && x.solid.tags.any (Solid.isMadeBy · f)

/-- `x.setback features t` is the body `x` with every face that `features` made set back by `t` (`Solid.setbackOn`), under the same name, or
`x` as it is where it has no such face. -/
def Body.setback (x : Body) (features : List String) (t : Surd) : Res Body := do
  if !features.any x.hasFaceOf then return x
  if (← x.solid.facesMadeBy (← x.boundary.get) features).isEmpty then return x
  let s ← (x.solid.setbackOn [] t features).mapError fun e => if x.name.isEmpty then e else e.reworded (s!"in the body {x.name}: {·}")
  return .of x.name (← s.sound x.name)

/-- `b.facesMadeBy features only` is the name of each body of `b` that `only` names, or of every one where it names none, with how many of its
faces `features` made: those that `Bodies.setback` moves. -/
def Bodies.facesMadeBy (b : Bodies) (features : List String) (only : List String := []) : Res (List (String × Nat)) := do
  b.refuseUnknown only
  (b.list.filter fun x => only.isEmpty || only.contains x.name).mapM fun x => do
    if !features.any x.hasFaceOf then return (x.name, 0)
    return (x.name, (← x.solid.facesMadeBy (← x.boundary.get) features).length)

/-- `b.setback features t only` sets every face that `features` made back by `t` (`Solid.setbackOn`), on the bodies that `only` names, or on
all where it names none. A body without such a face stays as it is. So after a split, `(← pieces).setback ["split1"] (1 / 10)` leaves a
gap of twice as much between any two bodies that touched, and what was the outside of the part stays where it was. It is refused where
one of `features` made no face of these bodies. The copies of a body that `features` made are set back too. `Bodies.facesMadeBy` counts the
faces beforehand. With an amount below 0, bodies that touched have some volume in common afterwards; that is not refused. -/
def Bodies.setback (b : Bodies) (features : List String) (t : Surd) (only : List String := []) : Res Bodies :=
    Res.asked "setback" s!"a set-back of {t}" do
  if features.isEmpty then refuse .invalid "no feature is named"
  if t.isZero then refuse .invalid "its amount is 0, so nothing moves" [.number t]
  b.refuseUnknown only
  let asked := fun (x : Body) => only.isEmpty || only.contains x.name
  if let some f := features.find? fun f => !(b.list.filter asked).any (·.hasFaceOf f) then
    refuse .invalid s!"no face of the bodies was made by {f}"
  let tried := b.list.map fun x => if asked x then Task.spawn fun _ => x.setback features t else .pure (.ok x)
  return ⟨← (tried.map Task.get).mapM id⟩

end LeanKernel
