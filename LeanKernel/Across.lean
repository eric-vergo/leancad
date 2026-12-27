import LeanKernel.Select

/-!
# Rounds between faces that need not meet

In this file we round from one face of a solid to another, over whatever faces lie between them, and round a face away
into the two faces beside it with the one ball that touches all three:

    def eased : Res Solid := feature do (← part).filletedAcross [.face "floor.top"] [.face "wall.left"] 3
    def blade : Res Solid := feature do (← rib).filletedOver [.face "rib.left"] [.face "rib.top"] [.face "rib.right"]

The two faces and those between them have to share one cross-section: they run along one line, or round one axis. There
each is a straight line or a circle, and the ball is a disc. We follow the outline of the solid in that cross-section from
the one face to the other, and find the disc that touches both sides and has the given radius, or touches a third side. The
new face is a cylinder, a ring or a ball. What lies between the disc and the outline is taken where it is in the solid and
filled where it is not.

Of the discs that touch both faces, those are meant that rest on the outline between them (`Run.rests`). The solid that is made
is looked at again (`Rest.holds`, `Rest.only`): it has to follow the ball all along the two faces and to be the old one elsewhere.
Otherwise the round is refused.

## Main definitions

* `LeanKernel.Solid.balls`: the discs that satisfy three conditions, each that of touching a line or a circle, or linear.
* `LeanKernel.Solid.Run`: the faces that lie between two others along the outline of a cross-section.
* `LeanKernel.Solid.Rest`: a ball that rests on such faces. `LeanKernel.Solid.Rest.region` is what its round takes or fills.
* `LeanKernel.Solid.roundedRuns`: the round over the faces between two others.
* `LeanKernel.Solid.filletedAcross`: a round between two faces with a given radius.
* `LeanKernel.Solid.filletedOver`, `LeanKernel.Solid.radiiOver`: a round over a face between two others, and its radius.

## Tags

fillet, face blend, full round, rolling ball, tangent circles
-/

namespace LeanKernel.Solid
open LeanKernel

/-! ### Discs that touch lines and circles -/

/-- A condition on a disc with the centre `(x, y)` and the radius `r`, as `v = (x, y, r)`: that `lin · v + d` is zero, or,
where it is `round`, that `x² + y² - r² + lin · v + d` is. -/
structure Tangent where
  round : Bool
  lin : P3
  d : Surd

/-- The condition that a disc touches the side `s`, which runs through `p`, from outside the solid where `outer` holds and
from inside it otherwise. -/
def Side.tangent (s : Side) (p : P2) (outer : Bool) : Res Tangent := do
  let k : Surd := if outer then 1 else -1
  match s.centre with
  | none => return ⟨false, ⟨s.out.1, s.out.2, -k⟩, -(dot2 s.out p)⟩
  | some m =>
    let w := (p.1 - m.1, p.2 - m.2)
    let r2 := dot2 w w
    let r ← rootOf "an arc's radius" r2
    let k := if (dot2 w s.out).sign > 0 then k else -k
    return ⟨true, ⟨-(2 * m.1), -(2 * m.2), -(2 * k * r)⟩, dot2 m m - r2⟩

/-- `ballsOn a b c` is the centre and the radius of each disc that satisfies the conditions `a`, `b` and `c`, of which
the first two are not `round`, where these leave finitely many. The two leave a line of values `v`, on which the third
is of degree two at most. -/
def ballsOn (a b c : Tangent) : Res (List (P2 × Surd)) := do
  let w := a.lin.cross b.lin
  if (w.dot w).isZero then return []
  let v := ((b.lin.cross w).smul (-a.d) + (w.cross a.lin).smul (-b.d)).smul (w.dot w).inv
  let form := fun (u v : P3) => if c.round then u.x * v.x + u.y * v.y - u.z * v.z else 0
  let ts ← Curve.roots (form w w) (2 * form v w + c.lin.dot w) (form v v + c.lin.dot v + c.d)
  return (ts.map fun t => v + w.smul t).filterMap fun v => if v.z.sign > 0 then some ((v.x, v.y), v.z) else none

/-- `balls l` is the discs that satisfy the three conditions `l`, as `ballsOn` gives them. The difference of two `round`
conditions is linear, so two of the three can be taken to be so. -/
def balls (l : List Tangent) : Res (List (P2 × Surd)) :=
  let less := fun (a b : Tangent) => (⟨false, a.lin - b.lin, a.d - b.d⟩ : Tangent)
  match l.partition (·.round) with
  | ([], [a, b, c]) | ([c], [a, b]) => ballsOn a b c
  | ([b, c], [a]) => ballsOn a (less b c) c
  | ([a, b, c], []) => ballsOn (less a c) (less b c) c
  | _ => return []

/-- `s.touch p o r outer` is where the disc of radius `r` about `o` that `Side.tangent` is of touches the side `s`
through `p`. It is `none` for a disc that has the circle of `s` within it. -/
def Side.touch (s : Side) (p o : P2) (r : Surd) (outer : Bool) : Res (Option P2) := do
  let k := if outer then r else -r
  match s.centre with
  | none => return some (add2 o s.out (-k))
  | some m =>
    let w := (p.1 - m.1, p.2 - m.2)
    let R ← rootOf "an arc's radius" (dot2 w w)
    let far := if (dot2 w s.out).sign > 0 then R + k else R - k
    return if far.sign ≤ 0 then none else some (add2 m (o.1 - m.1, o.2 - m.2) (R / far))

/-- `s.order p x` is a key by which the points `x` of the side `s`, which starts at `p`, are in order along it (`Turn.before`).
Its first part holds for the points ahead of `p`, on a circle for those up to half a turn on. It is `none` for `p` itself. -/
def Side.order (s : Side) (p x : P2) : Option (Bool × Surd) :=
  match s.centre with
  | none => let t := dot2 (x.1 - p.1, x.2 - p.2) s.into; if t.isZero then none else some (t.sign > 0, t)
  | some m =>
    let (a, w) : P2 × P2 := ((p.1 - m.1, p.2 - m.2), (x.1 - m.1, x.2 - m.2))
    Turn.ahead a ((a.1 * s.into.2 - a.2 * s.into.1).sign > 0) w

/-- `s.holds p q x` is whether the point `x` of the side `s` lies on it from `p`, where it starts, to `q`, or at one of
the two. -/
def Side.holds (s : Side) (p q x : P2) : Bool := match s.order p x, s.order p q with
  | none, _ => true
  | some k, some k' => (s.centre.isSome || k.1) && !Turn.before k' k
  | _, _ => false

/-! ### The faces between two others -/

/-- A stretch of the outline of a cross-section: where it starts, the face it is on, and that face's cross-section. -/
abbrev Stretch := P2 × Use × Side

/-- `c.crossing e` is where the curve of the edge `e` goes through the cross-section of `c`, where it runs along the edge of `c`
or round its axis. -/
def Corner.crossing (c : Corner) (e : Edge) : Res (Option P3) := do
  let (o, i, n) := c.frame
  let d := i.cross n
  match e.curve, c.axis with
  | .circle m a w .., some (q, k) =>
    if a.parallel k && k.parallel (m - q) then return some (m + i.smul (← rootOf "a rim's radius" (w.dot w))) else return none
  | .line q w, none => return if w.parallel d then some (q + w.smul ((o - q).dot w / w.dot w)) else none
  | _, _ => return none

/-- `c.next b z` is the edge of the boundary `b` where the stretch `z` of the outline ends, in the cross-section of `c`, with
the stretch that goes on from there. It is `none` where no edge that runs as that of `c` does ends it. -/
def Corner.next (c : Corner) (b : Brep) (z : Stretch) : Res (Option (Edge × Stretch)) := do
  let (from_, u, s) := z
  let (o, i, n) := c.frame
  let on := fun (v : Use) => v.surf = u.surf && v.out == u.out
  let found : List ((Edge × P3 × Curve.At × P2 × Use) × (Bool × Surd)) ← b.edges.filterMapM fun e => do
    let (true, some v) := (e.uses.any on, e.uses.find? (!on ·)) | return none
    let some p ← c.crossing e | return none
    let some t := e.curve.at? p | return none
    if (← waysFrom b e p).isEmpty then return none
    let x : P2 := ((p - o).dot i, (p - o).dot n)
    match s.order from_ x with
    | some k => return if s.centre.isNone && !k.1 then none else some ((e, p, t, x, v), k)
    | none => return none
  let some (((e, p, t, x, v), _), _) := firstBy (some ·.2) found | return none
  let (f, m, j) ← Solid.beside b e p (e.curve.way t) v
  return some (e, x, v, ← c.side f m j)

/-- `c.walk b n z` is the edges and stretches that follow the stretch `z` along the outline, `n` of them, or fewer where
it cannot be followed so far. -/
def Corner.walk (c : Corner) (b : Brep) : Nat → Stretch → List (Edge × Stretch)
  | 0, _ => []
  | n + 1, z => match c.next b z with
    | .ok (some (e, z)) => (e, z) :: c.walk b n z
    | _ => []

/-- A `Run` is an edge between two faces with the outline of its cross-section both ways from it. The last stretch of each is on
one of the two faces that a round goes to, and the others are what it goes over. -/
structure Run where
  edge : Corner
  a : List Stretch
  z : List Stretch
  /-- The edges that a round goes over: `edge` and those that the outline goes through before its last stretches. -/
  edges : List Edge

/-- `w.over` is the stretches of `w` that a round goes over, each with where it ends. -/
def Run.over (w : Run) : List (Stretch × P2) := [w.a, w.z].flatMap fun l => l.zip ((l.drop 1).map (·.1))

/-- The last stretches of the two sides of a run, on the faces that the round goes to. -/
def Run.last (w : Run) : Stretch × Stretch :=
  let c := w.edge
  (w.a.getLast?.getD (c.at_, c.uses.1, c.first), w.z.getLast?.getD (c.at_, c.uses.2, c.second))

/-- `along l x` is the stretches `l`, each with where it ends, the last of them at `x`. -/
def along (l : List Stretch) (x : P2) : List (Stretch × P2) := l.zip ((l.drop 1).map (·.1) ++ [x])

/-- Whether the solid lies to the left of the outline of `w`, taken from its first side to its second. -/
def Run.left (w : Run) : Bool := let s := w.edge.second; (s.into.1 * s.out.2 - s.into.2 * s.out.1).sign < 0

/-- `cornerAs b e convex` is the cross-section at the edge `e` for a change that takes from the solid where `convex` holds and
fills otherwise, with whether that is what the edge itself asks for. An edge where its faces run on smoothly into each other
asks for either. -/
def cornerAs (b : Brep) (e : Edge) (convex : Bool) : Res (Corner × Bool) := do
  let [c] ← cornersOn b (·.is e) fun _ => false | refuse .unsupported "an edge without a cross-section is not done" [.point e.mark]
  if c.convex == convex then return (c, true)
  let bend := match e.curve with
    | .circle m .. => fun p => (m - p).smul (Surd.ofRat (1 / 2))
    | _ => fun _ => vec 0 0 0
  let ends ← e.ends.mapM fun (x, y) => do
    return (← stopAt b e x (-(e.curve.way x)) (bend (e.curve.point x)) convex, ← stopAt b e y (e.curve.way y) (bend (e.curve.point y)) convex)
  return ({ c with convex, ends }, (dot2 c.second.out c.first.into).isZero)

/-- `waysOn b one other` is, for each way along an outline from a face of `one` to one of `other`, the edges on
that way. It can lead over other faces of these, as where a groove parts one of them. -/
def waysOn (b : Brep) (one other : Use → Bool) : List (List Edge) :=
  (b.edges.filter fun e => e.uses.countP one = 1).flatMap fun e => match cornersOn b (·.is e) fun _ => false with
    | .ok [c] =>
      let (u, s) := if one c.uses.1 then (c.uses.2, c.second) else (c.uses.1, c.first)
      let z : Stretch := (c.at_, u, s)
      let l := (e, z) :: (c.walk b b.edges.length z).takeWhile fun (h, _) => !h.is e
      l.zipIdx.filterMap fun ((_, _, u, _), k) => if other u then some ((l.take (k + 1)).map (·.1)) else none
    | _ => []

/-- Whether two ways have an edge in common. -/
def shareEdge (l l' : List Edge) : Bool := l.any fun e => l'.any e.is

/-- `waysBetween b one other` is the ways that `waysOn` finds from `one` to `other` and from `other` to `one`, each once, those
over the fewest edges first. What lies between two faces can change along them, and the edges at either end of a way tell it at
other places. The two faces the other way round give the same list. -/
def waysBetween (b : Brep) (one other : Use → Bool) : List (List Edge) :=
  let l := (waysOn b one other ++ waysOn b other one).map fun es =>
    let es := es.map fun e => b.edges.findIdx (·.is e)
    if es.head?.getD 0 ≤ es.getLast?.getD 0 then es else es.reverse
  let l := sorted (fun x y => x.length :: x ≤ y.length :: y) (l.eraseDupsBy fun x y => x == y || x == y.reverse)
  l.map (·.filterMap (b.edges[·]?))

/-- `runsAlong b es convex` is the run over the edges `es` as seen from each of them that asks for what `convex` says
(`cornerAs`). Where none does, as over a dome that stands on its two edges, it is seen from each of them. -/
def runsAlong (b : Brep) (es : List Edge) (convex : Bool) : Res (List Run) := do
  let l ← es.zipIdx.filterMapM fun (e, k) => do
    let (c, own) ← cornerAs b e convex
    let (back, on) := ((es.take k).reverse, es.drop (k + 1))
    let way := fun (u : Use) (s : Side) (l : List Edge) =>
      let z : Stretch := (c.at_, u, s)
      let found := c.walk b l.length z
      if found.length = l.length && (found.zip l).all fun ((e, _), h) => e.is h then some (z :: found.map (·.2)) else none
    let (u, v) := c.uses
    return match way u c.first back, way v c.second on, way u c.first on, way v c.second back with
      | some a, some z, _, _ | _, _, some a, some z => some (Run.mk c a z es, own)
      | _, _, _, _ => none
  return (if l.any (·.2) then l.filter (·.2) else l).map (·.1)

/-- What a round is told of its ball: its radius, or a face between the two that it touches as well. -/
inductive Ball where
  | radius (r : Surd)
  | touching (middle : Use → Bool)

/-- A ball at rest on a run: its centre and radius, where it touches the last stretch of either side, and the stretches that it
touches, on a middle face too. -/
structure Rest where
  run : Run
  centre : P2
  r : Surd
  x : P2
  y : P2
  on : List Stretch

/-- `w.rests ball` is the balls that touch both last stretches of the run `w` ahead of where these start and, as `ball`
says, have a radius or touch a stretch on a middle face between its ends. They touch from inside the solid at a convex edge,
and from outside at a concave one. The arc that takes the place of the outline has to turn the way the outline goes, so that
the solid stays on the same side of it: by less than half a turn for a ball of a given radius, and else by way of where it
touches the middle face. The way round the back of the solid fails this. -/
def Run.rests (w : Run) (ball : Ball) : Res (List Rest) := do
  let outer := !w.edge.convex
  let ((p, _, s), (q, _, t)) := w.last
  let ahead := fun (s : Side) (p x : P2) => s.centre.isSome || (s.order p x).all (·.1)
  let sides := [← s.tangent p outer, ← t.tangent q outer]
  let from_ := fun (r : Surd) (o x : P2) => (((x.1 - o.1) / r, (x.2 - o.2) / r) : Turn)
  let thirds : List (Tangent × Option (Stretch × P2)) ← match ball with
    | .radius r => pure [(⟨false, vec 0 0 1, -r⟩, none)]
    | .touching on => (w.over.filter fun ((_, u, _), _) => on u).mapM fun ((m, u, f), n) => do
      return (← f.tangent m outer, some ((m, u, f), n))
  return (← thirds.mapM fun (third, middle) => do
    (← balls (sides ++ [third])).filterMapM fun (o, r) => do
      let (some x, some y) := (← s.touch p o r outer, ← t.touch q o r outer) | return none
      -- Round an axis, a cross-section ends there. The ball's centre may lie past it, as over an edge in a narrow bore.
      if w.edge.axis.isSome && (x.1.sign < 0 || y.1.sign < 0) then return none
      if !(ahead s p x && ahead t q y) then return none
      let (a, b) := if w.left == w.edge.convex then (from_ r o x, from_ r o y) else (from_ r o y, from_ r o x)
      let turns ← match middle with
        | none => pure (decide ((turnFrom a b).2.sign > 0))
        | some ((m, _, f), n) => do
          let some z ← f.touch m o r outer | return none
          let z' := from_ r o z
          pure (f.holds m n z && turnLt (1, 0) (turnFrom a z') && turnLt (turnFrom a z') (turnFrom a b))
      return if turns then some ⟨w, o, r, x, y, [w.last.1, w.last.2] ++ (middle.map (·.1)).toList⟩ else none).flatten

/-- `t.clears z f q` is whether the ball at rest `t` has nothing of the stretch `z`, which ends at `q`, within it. -/
def Rest.clears (t : Rest) : Stretch × P2 → Res Bool := fun ((p, _, f), q) => do
  let near ← match f.centre with
    | none => pure (add2 t.centre f.out (dot2 f.out (p.1 - t.centre.1, p.2 - t.centre.2)))
    | some m =>
      let (R, far) := (apart2 p m, apart2 t.centre m)
      if far.isZero then pure p else
        pure (add2 m (t.centre.1 - m.1, t.centre.2 - m.2) (← rootOf "how near a round face comes" (R / far)))
  return (p :: q :: if f.holds p q near then [near] else []).all fun z => (apart2 z t.centre - t.r * t.r).sign ≥ 0

/-- `w.touchingAll l` is the radius of each ball that touches both last stretches of `w` and satisfies one of the
conditions `l`. -/
def Run.touchingAll (w : Run) (l : List Tangent) : Res (List Surd) := do
  let ((p, _, s), (q, _, t)) := w.last
  let (a, b) := (← s.tangent p !w.edge.convex, ← t.tangent q !w.edge.convex)
  return ((← l.mapM fun c => balls [a, b, c]).flatten).map (·.2)

/-- `w.least` is the radius up to which a ball that touches both last stretches of `w` does not reach over all that is
between them: the greatest of those with which it goes through a corner there or touches a face. -/
def Run.least (w : Run) : Res (Option Surd) := do
  let through := fun (z : P2) => (⟨true, ⟨-(2 * z.1), -(2 * z.2), 0⟩, dot2 z z⟩ : Tangent)
  let l ← w.touchingAll ((w.over.flatMap fun ((p, _), q) => [through p, through q]) ++
    (← w.over.mapM fun ((p, _, f), _) => f.tangent p !w.edge.convex))
  return l.foldl (fun m x => if m.any (!·.lt x) then m else some x) none

/-- `w.most b` is the radius of each ball that touches one of the last stretches of `w` where its face ends on the
boundary `b`, the greatest first. -/
def Run.most (w : Run) (b : Brep) : Res (List Surd) := do
  let (s, t) := w.last
  let l ← [s, t].filterMapM fun ((p, u, s) : Stretch) => show Res (Option Tangent) from do
    let some (_, e, _) ← w.edge.next b (p, u, s) | return none
    let way := match s.centre with
      | none => s.into
      | some m => (-(e.2 - m.2), e.1 - m.1)
    return some ⟨false, ⟨way.1, way.2, 0⟩, -(dot2 way e)⟩
  return sorted (fun x y => !x.lt y) (← w.touchingAll l)

/-- `t.region g` is what the ball `t` leaves between it and the outline of its run, along the edge of that run in the solid of
`g`: what the outline bounds with the chord between the two places where the ball touches, less the ball. -/
def Rest.region (t : Rest) (g : Solid × Brep) : Res Solid := do
  let ⟨w, o, r, x, y, _⟩ := t
  let c := w.edge
  let d ← c.disc o r
  if w.a.length = 1 && w.z.length = 1 then return (← c.piece g x y (some d)).getD (unions [])
  let ends ← c.ends.mapM fun (x, y) => do
    let [some f, some f'] := [x.wide, y.wide] |
      refuse .unsupported s!"a round over the faces between two others: {untold}" [.point x.at_, .point y.at_]
    return ({ x with faces := f }, { y with faces := f' })
  let c := { c with ends }
  -- The outline from `x` to `y`: of each piece its side, where that starts, and the two ends.
  let sides := ((along w.a x).reverse.map fun ((p, _, s), q) => (s, p, q, p)) ++ (along w.z y).map fun ((p, _, s), q) => (s, p, p, q)
  let sides := sides.filter fun (_, _, p, q) => p != q
  let legs := sides.map fun (s, p, _, q) => match s.centre with
    | none => Leg.to q
    | some m => .arc m (((dot2 (p.1 - m.1, p.2 - m.2) s.out).sign > 0) == w.left) q
  -- An arc of less than half a turn lies within its chord and the tangents at its ends, and any within a square.
  let hull ← sides.mapM fun (s, _, p, q) => do
    let some m := s.centre | return [p]
    let (u, v) : P2 × P2 := ((p.1 - m.1, p.2 - m.2), (q.1 - m.1, q.2 - m.2))
    let k := dot2 u u + dot2 u v
    if k.sign > 0 then
      let f := dot2 u u / k
      return [p, (m.1 + (u.1 + v.1) * f, m.2 + (u.2 + v.2) * f)]
    let R ← rootOf "an arc's radius" (dot2 u u)
    return [(m.1 - R, m.2 - R), (m.1 + R, m.2 - R), (m.1 + R, m.2 + R), (m.1 - R, m.2 + R)]
  let hull := y :: hull.flatten
  -- Each part is ended by itself, so that each is shown to have an end.
  let ended := fun (part : Res (List (Surf × Bool))) =>
    match (do c.between ⟨g.1, g.2, [], []⟩ hull hull [prim (← part) none] (some d) : Res Solid) with
      | .ok s => s
      | .error e => refused e
  let made := Solid.within x legs (fun l => ended ((Solid.sides l).filterMapM fun (p, q) => c.half p q)) fun cap => ended do
    let .inl (m, r2) := cap.by_ | refuse .unsupported "a round over a face that is neither flat nor round is not done"
    return (← c.half cap.a cap.b).toList ++ [(← c.disc m (← rootOf "an arc's radius" r2), false)]
  return made \ prim [(d, false)] none

/-- Whether all that the ball `t` goes over keeps to the solid's side of the faces that it touches, or, where it fills, to the other. -/
def Rest.tucked (t : Rest) : Bool := t.run.over.all fun ((z, _, _), z') => [z, z'].all fun z => t.on.all fun (p, _, s) =>
  let k : Int := match s.centre with
    | none => (dot2 s.out (z.1 - p.1, z.2 - p.2)).sign
    | some m => (apart2 z m - apart2 p m).sign * (dot2 s.out (p.1 - m.1, p.2 - m.2)).sign
  if t.run.edge.convex then k ≤ 0 else k ≥ 0

/-- `t.covers s b made` refuses the round of the ball `t`, which makes `made` of the solid `s` with the boundary `b`, where it leaves a
part of the length out. The lines along which the ball touches the two faces are divided where a surface of `s` crosses either and where
one of the edges `ways` between the two faces ends, so that one place decides for each piece. Where both faces reach the ball, or
a middle face does, or an edge that the round goes over is there, or one face does beside another whole way to the other, what is
made has to follow the ball and not the face. A place with none of these, as in a slot through all of it, has nothing to round. -/
def Rest.covers (t : Rest) (s : Solid) (b : Brep) (ways : List (List Edge)) (made : Solid) : Res Unit := do
  let ⟨w, o, r, x, y, touched⟩ := t
  let c := w.edge
  let (f, i, n) := c.frame
  let d := i.cross n
  let at_ := fun (z : P2) => f + i.smul z.1 + n.smul z.2
  let cut := fun (m : P3) => match c.axis with
    | some (q, k) => let v := k.cross (m - q); Surf.plane v (v.dot q)
    | none => .plane d (d.dot m)
  let far := sorted Surd.le (b.edges.flatMap fun e => e.corners.map fun m => d.dot (m - f) / d.dot d)
  let line := fun (z : P2) => show Edge from match c.axis with
    | some _ => ⟨.circle (f + n.smul z.2) n (i.smul z.1) ((n.cross i).smul z.1) (z.1 * z.1), none, [], none⟩
    | none => ⟨.line (at_ z) d, some (.t (far.head?.getD 0), .t (far.getLast?.getD 0)), [], none⟩
  -- A ball that touches a face on the axis touches it in a point.
  let lines := ([x, y].filter fun z => c.axis.isNone || z.1.sign > 0).map line
  let some first := lines.head? | return
  -- With each edge comes where it goes through the cross-section.
  let place := fun (es : List Edge) => es.filterMapM fun e => do
    return (← c.crossing e).map fun p => (e, (((p - f).dot i, (p - f).dot n) : P2))
  let ways := (← ways.mapM fun es => return (es.length, ← place es)).filterMap fun (n, l) => if l.length = n then some l else none
  let over := (← place b.edges).filter fun (_, z) => (w.a ++ w.z).any (·.1 == z)
  -- The solid starts and stops on a line only at a face of its own, and not where a surface of its recipe shows none.
  let shown := (b.edges.flatMap (·.uses.map (·.surf)) ++ b.whole.map (·.1)).eraseDups.filterMap (b.surfs[·]?)
  let cuts ← lines.flatMapM fun l => shown.flatMapM fun u => do
    return ((← l.curve.meets u).getD []).map fun t => cut (l.curve.point t)
  let cuts := cuts ++ (over ++ ways.flatten).flatMap fun (e, _) => e.corners.map cut
  -- Which way the arc leaves each of the two places where it meets the faces.
  let turn := fun (z : P2) (on : Bool) => (if on then (o.2 - z.2, z.1 - o.1) else (z.2 - o.2, o.1 - z.1) : P2)
  let on := w.left == c.convex
  let ((_, _, g), (_, _, h)) := w.last
  let middle ← (touched.drop 2).filterMapM fun (p, _, m) => do return (← m.touch p o r !c.convex).map fun z => (z, m, turn z on)
  let beds := ([(x, g, turn x on), (y, h, turn y !on)] ++ middle).map fun (z, side, v) =>
    let ball : P2 := ((o.1 - z.1) / 2, (o.2 - z.2) / 2)
    let face : P2 := match side.centre with
      | none => (0, 0)
      | some m => let u := (m.1 - z.1, m.2 - z.2); let k := r * r / (2 * dot2 u u); (u.1 * k, u.2 * k)
    -- One step between the face and the ball, and one beyond the face.
    (z, v, ((face.1 + ball.1) / 2, (face.2 + ball.2) / 2), ((3 * face.1 - ball.1) / 2, (3 * face.2 - ball.2) / 2))
  for m in ← first.middles cuts do
    let m := first.curve.point m
    let (f', i') := match c.axis with
      | some _ => let q := f + n.smul (n.dot (m - f)); (f, (m - q).smul (if x.1.sign > 0 then x.1 else y.1).inv)
      | none => (f + d.smul (d.dot (m - f) / d.dot d), i)
    let up := fun (z : P2) => i'.smul z.1 + n.smul z.2
    let (is, isnt) : (Solid → V3 Jet → Bool) × (Solid → V3 Jet → Bool) :=
      if c.convex then (without.within, without) else (without, without.within)
    let here := beds.map fun (z, v, a, a') =>
      let step := fun (a : P2) => Surf.along (f' + up z) (up v) (up a)
      (is s (step a) && isnt s (step a'), isnt made (step a))
    let runs := fun ((e, z) : Edge × P2) => show Res Bool from return !(← waysFrom b e (f' + up z)).isEmpty
    let some_ := here.any (·.1)
    let asked := (here.take 2).all (·.1) || (here.drop 2).any (·.1) || (← over.anyM runs) || some_ && (← ways.anyM (·.allM runs))
    if asked && !(some_ && here.all fun (there, done) => !there || done) then
      refuse .unsupported ("what lies between the two faces changes along them, and the ball does not rest everywhere as it does at " ++
        "one place: a part would be left without a round; make the round before the notch or the boss that is in the way") [.point m]

/-- `t.alone s made` refuses the round of the ball `t` where its face in `made`, the boundary of what it makes of `s`, ends along its
length elsewhere than where the ball touches the two faces: it would run into another part of the solid, or leave one hanging. -/
def Rest.alone (t : Rest) (made : Brep) : Res Unit := do
  let c := t.run.edge
  let (f, i, n) := c.frame
  let d ← c.disc t.centre t.r
  for e in made.edges do
    if !(e.uses.any fun u => (made.surfs[u.surf]?).any fun s => (s.same d).isSome) then continue
    let some p ← c.crossing e | continue
    let z : P2 := ((p - f).dot i, (p - f).dot n)
    if z != t.x && z != t.y then
      refuse .invalid (s!"its ball runs into another part of the solid between the two faces, at {e.mark}; take another size, or make " ++
        "the round before what is in the way") [.point e.mark]

/-- `t.only s region` refuses the round of the ball `t`, which changes the solid `s` in `region`, unless each part of `s` that is
taken, or of what is filled, has a piece of an edge that the round goes over. So nothing across a gap is changed with it, which
the surfaces of the solid's recipe alone would not tell. -/
def Rest.only (t : Rest) (s region : Solid) : Res Unit := do
  let x ← Brep.make (if t.run.edge.convex then s.bare ∩ region else region \ s.bare)
  let own := fun (e : Edge) => t.run.edges.any fun h => h.curve.key == e.curve.key && h.overlaps e
  for l in ← shellsOf x do
    let l := l.filterMap (x.edges[·]?)
    if !l.any own then
      let at_ := (l.head?.map (·.mark)).toList
      refuse .unsupported (s!"it would change another part of the solid than what lies between the two faces" ++
        String.join (at_.map fun p => s!", at {p}") ++ "; round it before that part is joined") (at_.map .point)
  if !x.whole.isEmpty then refuse .unsupported "it would change a part of the solid that has no edge between the two faces"

/-- `t.lands b` is whether the ball `t` touches both faces before they end on the boundary `b`. -/
def Rest.lands (t : Rest) (b : Brep) : Res Bool := do
  let (s, z) := t.run.last
  [(s, t.x), (z, t.y)].allM fun ((p, u, s), x) => do
    return (← t.run.edge.next b (p, u, s)).all fun (_, q, _) => s.holds p q x

/-- `t.holds s b ways made b'` refuses the round of the ball `t`, which makes `made`, with the boundary `b'`, of the solid `s` with the
boundary `b` and the `ways` between the two faces: where a face that it goes over is not beyond the ball, where a round along an edge is refused, as a face does not run
on to where the ball touches it (`Corner.fits`) or another edge of a face is in the way (`Corner.beds`), where a part of the length
is left out (`Rest.covers`), and where the ball's face meets anything but the two (`Rest.alone`). -/
def Rest.holds (t : Rest) (s : Solid) (b : Brep) (ways : List (List Edge)) (made : Solid) (b' : Brep) : Res Unit := do
  let ⟨w, _, r, x, y, _⟩ := t
  let c := w.edge
  let ((p, _, f), (q, _, h)) := w.last
  let (at_, i, n) := c.frame
  for z in w.over do
    if !(← t.clears z) then
      let z := at_ + i.smul z.1.1.1 + n.smul z.1.1.2
      refuse .invalid s!"its ball does not reach over the face between the two that starts at {z}" [.point z, .number r]
  if !(← t.lands b) then
    refuse .invalid "it does not fit a face beside its edge: its ball touches one of the two faces only past where that ends" [.number r]
  { c with at_ := p }.fits s made x y (p, f) (q, h) (false, true)
  { c with at_ := q }.fits s made x y (p, f) (q, h) (true, false)
  c.beds b true (Bed.along c.uses.1 c.first c.at_ (w.a.drop 1) x false ++ Bed.along c.uses.2 c.second c.at_ (w.z.drop 1) y false)
  t.covers s b ways made
  t.alone b'

/-- `restsOn b one other ball` is the balls at rest between the faces `one` and `other` of the boundary `b`, each as seen from
every edge that its run can be taken along, and the runs between the two faces, those over the fewest edges first. A ball rests
where it touches both faces before they end and has none of the faces between them within it. Where none does, one that fails
this comes instead, for `Rest.holds` to say why. Two balls on ways that share an edge are two answers, and refused. -/
def restsOn (b : Brep) (one other : Use → Bool) (ball : Ball) : Res (List (List Rest) × List Run) := do
  let l ← (waysBetween b one other).mapM fun es => do
    let runs := (← [true, false].mapM (runsAlong b es)).flatten
    let rests ← runs.flatMapM fun w => do
      (← w.rests ball).mapM fun t => do
        return (t, ← t.run.edge.disc t.centre t.r, ← t.run.over.allM t.clears, ← t.lands b)
    return (es, runs, rests)
  if l.all (·.2.1.isEmpty) then
    refuse .unsupported ("no faces that share a cross-section lead from the one face to the other: they and those between them have to " ++
      "run along one line or round one axis; round the edges between them one after the other")
  -- The balls of one way, each once, with all that see it.
  let each := l.flatMap fun (es, _, rests) => rests.foldl (init := ([] : List (List Edge × Surf × Bool × Bool × List Rest)))
    fun acc (t, d, clear, lands) => match acc.findIdx? fun (_, d', _) => (d.same d').isSome with
      | some k => acc.modify k fun (es, d, c, a, l) => (es, d, c, a, l ++ [t])
      | none => acc ++ [(es, d, clear, lands, [t])]
  let good := each.filter fun (_, _, clear, lands, _) => clear && lands
  for ((es, d, _, _, l), k) in good.zipIdx do
    for (es', d', _, _, l') in good.drop (k + 1) do
      if shareEdge es es' && (d.same d').isNone then
        let at_ := (l.take 1 ++ l'.take 1).map fun t => let (o, i, n) := t.run.edge.frame; (o + i.smul t.centre.1 + n.smul t.centre.2, t.r)
        refuse .undecided ("two balls come to rest between the two faces over the same edge, " ++
          " and ".intercalate (at_.map fun (o, r) => s!"one of radius {r} about {o}") ++ "; pick faces that leave only one of them")
          (at_.map fun (o, _) => .point o)
      let line := fun (es : List Edge) => es.map (·.curve.key)
      if (d.same d').isSome && line es != line es' && line es.reverse != line es' && !(l ++ l').all Rest.tucked then
        refuse .unsupported ("what lies between the two faces changes along them, and stands out past a face that the ball touches, or " ++
          "goes in behind it, on a part of the length only; make the round before that part")
  -- A ball that touches both faces and only has something between them within it says more than one that misses a face.
  let near := (each.find? (·.2.2.2.1)).or each.head?
  return ((if good.isEmpty then near.toList else good).map (·.2.2.2.2), (l.map (·.2.1)).flatten)

/-- `s.roundedRuns b ways rests` is the solid `s`, with the boundary `b` and the `ways` between the two faces, rounded by the
balls `rests`, all at once. Each new face carries the tags that both faces it goes between carry. What it makes is no more exact than `b`
(`Solid.withMark`). -/
def roundedRuns (s : Solid) (b : Brep) (ways : List (List Edge)) (rests : List Rest) : Res Solid := do
  let named := s.surfTags
  let regions ← rests.mapM fun t => return (t, ← t.region (s, b))
  let made := regions.foldl (fun m (t, x) => t.run.edge.put m (some x)) s
  let b' ← Brep.make made
  for (t, x) in regions do
    t.holds s b ways made b'
    t.only s x
  if rests.any (·.run.edge.convex) then oneFrom b b'
  let new := fun () => rests.flatMap fun t =>
    let ((_, u, _), (_, v, _)) := t.run.last
    { t.run.edge with uses := (u, v) }.names b named (some <$> t.run.edge.disc t.centre t.r)
  return (made.carrying b.shown s new).withMark b.exactness

/-- The ways between two faces that the runs `l` go along, each once. -/
def waysOf (l : List Run) : List (List Edge) := l.foldl (init := []) fun l w =>
  if l.any fun es => es.length == w.edges.length && (es.zip w.edges).all fun (e, h) => e.is h then l else l ++ [w.edges]

/-- `s.roundedBy b ways l` is `s.roundedRuns b ways` for the balls `l`, seen from the first edges of their runs from which that can be made. -/
def roundedBy (s : Solid) (b : Brep) (ways : List (List Edge)) (l : List (List Rest)) : Res Solid := do
  let from_ := fun (k : Nat) => s.roundedRuns b ways (l.filterMap fun t => t[k]?.or t.head?)
  let rec go : List Nat → Refusal → Res Solid
    | [], e => .error e
    | k :: rest, e => match from_ k with
      | .ok s => .ok s
      | .error _ => go rest e
  match from_ 0 with
  | .ok s => .ok s
  | .error e => go ((List.range (l.foldl (fun m t => max m t.length) 0)).drop 1) e

/-- `b.usesOf s l` is whether a face of the boundary `b` of `s` is one that `l` picks by name. -/
def _root_.LeanKernel.Brep.usesOf (b : Brep) (s : Solid) (l : List FacePick) : Res (Use → Bool) := do
  if l.isEmpty then refuse .invalid "no face is picked"
  let sides := (← b.pickFaces s l).filterMap (b.faceSides[·]?)
  return fun u => sides.contains (u.surf, u.out)

/-- `b.twoSides s one other` is the faces that `one` and `other` pick, which have to be different ones. -/
def _root_.LeanKernel.Brep.twoSides (b : Brep) (s : Solid) (one other : List FacePick) : Res ((Use → Bool) × (Use → Bool)) := do
  let (f, g) := (← b.usesOf s one, ← b.usesOf s other)
  if b.faceSides.any fun (surf, out) => f ⟨surf, out, true⟩ && g ⟨surf, out, true⟩ then
    refuse .invalid "one face is picked for both sides; to round the end of a rod into half a ball, round its rim with the rod's radius"
  return (f, g)

/-- `s.filletedAcross one other r` rounds from the faces that `one` picks to those that `other` picks with the radius
`r`. The faces need not meet: the round takes, or fills, whatever lies between them, as a chamfer, a smaller round, a
step or a groove. They and the faces between them have to share a cross-section. Where the radius is too small to reach
over what is between, or more than a face has room for, the refusal gives one at the end of what fits, where it is found
and can be made. Where another part of the solid buries one of the faces, or what lies between them, along a part of the length, the
round stops there, as the round of an edge does; to round all along, make the round before the parts are joined. -/
def filletedAcross (s : Solid) (one other : List FacePick) (r : Surd) : Res Solid :=
    Res.asked "filletedAcross" s!"a round of radius {r} between two faces" do
  if r.sign ≤ 0 then refuse .invalid "its radius is not above 0" [.number r]
  let b ← Brep.make s
  let (f, g) ← b.twoSides s one other
  let (rests, runs) ← restsOn b f g (.radius r)
  let made := fun (r : Surd) => do
    let (l, _) ← restsOn b f g (.radius r)
    if l.isEmpty then refuse .invalid "no ball of that radius touches both faces" [.number r]
    s.roundedBy b (waysOf runs) l
  -- A radius at an end of what fits, by the round that is refused, or else by the way over the fewest edges, at a ridge or at a hollow.
  let told := fun (e : Refusal) => ((if rests.isEmpty then runs.take 2 else rests.flatMap fun l => (l.take 1).map (·.run)).findSome? fun w =>
    let least := match w.least with | .ok m => m.filter r.lt | _ => none
    let most := match w.most b with | .ok m => m.filter fun (x : Surd) => x.lt r | _ => []
    (least.toList ++ most).findSome? fun m => match made m with
      | .ok s => some (fitting e [m] s!"a radius of {m} fits" fun _ => .ok s)
      | .error _ => none).getD e
  if !rests.isEmpty then return ← (s.roundedBy b (waysOf runs) rests).mapError told
  let level := runs.any fun w => let ((_, _, s), (_, _, t)) := w.last
    s.centre.isNone && t.centre.isNone && (dot2 s.into t.out).isZero
  if level then
    refuse .invalid ("the two faces are parallel there, so a ball touches both only where its radius is half their distance; round over the face " ++
      "between them instead, which finds that radius") [.number r]
  throwThe Refusal <| told { kind := .invalid, operands := [.number r], why :=
    "no ball of that radius touches both faces, on one side of the solid, and reaches over all that lies between them" }

/-- The balls that touch a face of `one`, one of `middle` between them, and one of `other`, and the runs between these, as
`restsOn` gives them. -/
def restsOver (s : Solid) (b : Brep) (one middle other : List FacePick) : Res (List (List Rest) × List Run) := do
  let (f, g) ← b.twoSides s one other
  let m ← b.usesOf s middle
  let (rests, runs) ← restsOn b f g (.touching m)
  if !rests.isEmpty then return (rests, runs)
  if !runs.any fun w => w.over.any (m ·.1.2.1) then
    refuse .invalid "the middle face does not lie between the other two; pick the face that is to be rounded away as the middle one"
  refuse .invalid ("no ball touches all three faces, the middle one between its ends, on one side of the solid; where the middle face " ++
    "bends up to the one and down to the other, or an edge of it is cut off far, round from the one face to the other with a radius")

/-- `s.filletedOver one middle other` rounds the face that `middle` picks away, into the faces beside it that `one` and
`other` pick, with the ball that touches all three. Its radius follows from them (`Solid.radiiOver`), and is exact. The
faces need not meet, and where another part of the solid buries one of them along a part of the length the round stops there, as
`filletedAcross` says. -/
def filletedOver (s : Solid) (one middle other : List FacePick) : Res Solid := Res.asked "filletedOver" "a round over a face" do
  let b ← Brep.make s
  let (rests, runs) ← s.restsOver b one middle other
  s.roundedBy b (waysOf runs) rests

/-- `s.radiiOver one middle other` is the radius of each round that `s.filletedOver one middle other` makes, each once. -/
def radiiOver (s : Solid) (one middle other : List FacePick) : Res (List Surd) := Res.asked "radiiOver" "a round over a face" do
  return ((← s.restsOver (← Brep.make s) one middle other).1.flatMap (·.map (·.r))).eraseDups

end LeanKernel.Solid
