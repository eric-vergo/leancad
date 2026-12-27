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
filled where it is not, and what `Solid.filleted` asks of a round is asked of this one.

## Main definitions

* `LeanKernel.Solid.balls`: the discs that satisfy three conditions, each that of touching a line or a circle, or linear.
* `LeanKernel.Solid.Run`: the faces that lie between two others along the outline of a cross-section.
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

/-- `c.next b z` is the edge of the boundary `b` where the stretch `z` of the outline ends, in the cross-section of `c`, with
the stretch that goes on from there. It is `none` where no edge that runs as that of `c` does ends it. -/
def Corner.next (c : Corner) (b : Brep) (z : Stretch) : Res (Option (Edge × Stretch)) := do
  let (from_, u, s) := z
  let (o, i, n) := c.frame
  let d := i.cross n
  let on := fun (v : Use) => v.surf = u.surf && v.out == u.out
  let found : List ((Edge × P3 × Curve.At × P2 × Use) × (Bool × Surd)) ← b.edges.filterMapM fun e => do
    let (true, some v) := (e.uses.any on, e.uses.find? (!on ·)) | return none
    let p? : Option P3 ← match e.curve, c.axis with
      | .circle m a w .., some (q, k) => if a.parallel k && k.parallel (m - q) then
          pure (some (m + i.smul (← rootOf "a rim's radius" (w.dot w)))) else pure none
      | .line q w, none => pure (if w.parallel d then some (q + w.smul ((o - q).dot w / w.dot w)) else none)
      | _, _ => pure none
    let some p := p? | return none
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

/-- `w.over` is the stretches of `w` that a round goes over, each with where it ends. -/
def Run.over (w : Run) : List (Stretch × P2) := [w.a, w.z].flatMap fun l => l.zip ((l.drop 1).map (·.1))

/-- The last stretches of the two sides of a run, on the faces that the round goes to. -/
def Run.last (w : Run) : Stretch × Stretch :=
  let c := w.edge
  (w.a.getLast?.getD (c.at_, c.uses.1, c.first), w.z.getLast?.getD (c.at_, c.uses.2, c.second))

/-- `along l x` is the stretches `l`, each with where it ends, the last of them at `x`. -/
def along (l : List Stretch) (x : P2) : List (Stretch × P2) := l.zip ((l.drop 1).map (·.1) ++ [x])

/-- `w.sides x y` is the outline of `w` from the point `x` of the last stretch of its first side to the point `y` of that of its
second: the piece of a face's cross-section between each corner and the next. -/
def Run.sides (w : Run) (x y : P2) : List (Side × P2 × P2) :=
  ((along w.a x).reverse.map fun ((p, _, s), q) => (s, q, p)) ++ (along w.z y).map fun ((p, _, s), q) => (s, p, q)

/-- The corners of the region between the outline of a run and the chord from `y` to `x`. -/
def Run.corners (w : Run) (x y : P2) : List P2 := tidied ((w.sides x y).map (·.2.1) ++ [y])

/-- `cornerAs b e convex` is the cross-section at the edge `e`, as that of a `convex` edge or of a concave one. It is `none`
where the edge is the other of the two. An edge where its faces run on smoothly into each other can be taken as either. -/
def cornerAs (b : Brep) (e : Edge) (convex : Bool) : Res (Option Corner) := do
  let [c] ← cornersOn b (·.is e) fun _ => false | return none
  if c.convex == convex then return some c
  if !(dot2 c.second.out c.first.into).isZero then return none
  let bend := match e.curve with
    | .circle m .. => fun p => (m - p).smul (Surd.ofRat (1 / 2))
    | _ => fun _ => vec 0 0 0
  let ends ← e.ends.mapM fun (x, y) => do
    return (← stopAt b e x (-(e.curve.way x)) (bend (e.curve.point x)) convex, ← stopAt b e y (e.curve.way y) (bend (e.curve.point y)) convex)
  return some { c with convex, ends }

/-- `waysBetween b one other` is, for each way along an outline from a face of `one` to one of `other`, the edges on
that way. It can lead over other faces of these, as where a groove parts one of them. -/
def waysBetween (b : Brep) (one other : Use → Bool) : List (List Edge) :=
  (b.edges.filter fun e => e.uses.countP one = 1).flatMap fun e => match cornersOn b (·.is e) fun _ => false with
    | .ok [c] =>
      let (u, s) := if one c.uses.1 then (c.uses.2, c.second) else (c.uses.1, c.first)
      let z : Stretch := (c.at_, u, s)
      let l := (e, z) :: (c.walk b b.edges.length z).takeWhile fun (h, _) => !h.is e
      l.zipIdx.filterMap fun ((_, _, u, _), k) => if other u then some ((l.take (k + 1)).map (·.1)) else none
    | _ => []

/-- `runAlong b es convex` is the run over the edges `es` as seen from the first of them that `cornerAs` takes as a
`convex` one, or else as a concave one. -/
def runAlong (b : Brep) (es : List Edge) (convex : Bool) : Res (Option Run) :=
  es.zipIdx.findSomeM? fun (e, k) => do
    let some c ← cornerAs b e convex | return none
    let (back, on) := ((es.take k).reverse, es.drop (k + 1))
    let way := fun (u : Use) (s : Side) (l : List Edge) =>
      let z : Stretch := (c.at_, u, s)
      let found := c.walk b l.length z
      if found.length = l.length && (found.zip l).all fun ((e, _), h) => e.is h then some (z :: found.map (·.2)) else none
    let (u, v) := c.uses
    return match way u c.first back, way v c.second on, way u c.first on, way v c.second back with
      | some a, some z, _, _ | _, _, some a, some z => some ⟨c, a, z⟩
      | _, _, _, _ => none

/-- What a round is told of its ball: its radius, or a face between the two that it touches as well. -/
inductive Ball where
  | radius (r : Surd)
  | touching (middle : Use → Bool)

/-- A ball at rest on a run: its centre and radius, and where it touches the last stretch of either side. -/
structure Rest where
  run : Run
  centre : P2
  r : Surd
  x : P2
  y : P2

/-- `w.rests ball` is the balls that touch both last stretches of the run `w` ahead of where these start and, as `ball`
says, have a radius or touch the stretch on a middle face between its ends. What such a ball leaves beyond it has to be
in the solid at a convex edge, and out of it at a concave one: the outline of `w` goes round it that way. A ball of a
given radius goes less than half a turn from the one face to the other. -/
def Run.rests (w : Run) (ball : Ball) : Res (List Rest) := do
  let outer := !w.edge.convex
  let ((p, _, s), (q, _, t)) := w.last
  let ahead := fun (s : Side) (p x : P2) => (s.order p x).all (·.1)
  let middle : List (Stretch × P2) := match ball with
    | .radius _ => []
    | .touching on => w.over.filter fun ((_, u, _), _) => on u
  let third ← match ball, middle with
    | .radius r, _ => pure (⟨false, vec 0 0 1, -r⟩ : Tangent)
    | _, [((m, _, f), _)] => f.tangent m outer
    | _, _ => return []
  let found ← balls [← s.tangent p outer, ← t.tangent q outer, third]
  found.filterMapM fun (o, r) => do
    let (some x, some y) := (← s.touch p o r outer, ← t.touch q o r outer) | return none
    if !(ahead s p x && ahead t q y) then return none
    let held ← middle.allM fun ((m, _, f), n) => do
      let some z ← f.touch m o r outer | return false
      return f.holds m n z
    let area := (twiceArea (w.corners x y)).sign
    let into := w.edge.second.into
    let inLeft := (dot2 (-into.2, into.1) w.edge.second.out).sign < 0
    -- The last sides do not cross on their way to the ball, as they do round the back of the solid.
    let apart := w.over.isEmpty || (segmentsMeet p x q y).isEmpty
    let past := (w.corners x y).map fun z => (Solid.left x y o * Solid.left x y z).sign
    let short := ball matches .touching _ || past.isEmpty || past.any (· < 0)
    return if held && apart && short && area ≠ 0 && decide (area > 0) == (inLeft == w.edge.convex) then some ⟨w, o, r, x, y⟩ else none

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
`g`: the polygon of the outline's corners, in convex parts, with what arcs of the outline add to it, less the ball. -/
def Rest.region (t : Rest) (g : Solid × Brep) : Res Solid := do
  let ⟨w, o, r, x, y⟩ := t
  let c := w.edge
  let d ← c.disc o r
  if w.a.length = 1 && w.z.length = 1 then return (← c.piece g x y (some d)).getD (unions [])
  let l := w.corners x y
  let turn := (twiceArea l).sign < 0
  let l := if turn then l.reverse else l
  let within := fun (l : List (P2 × P2)) => l.filterMapM fun (p, q) => c.half p q
  let parts ← (convexParts l.length l).mapM fun l => return prim (← within (Solid.sides l)) none
  -- An arc that bends out of the polygon adds what lies between it and its chord, within the tangents at its ends.
  let bent : List (Solid × P2) ← ((w.sides x y).map fun (s, p, q) => if turn then (s, q, p) else (s, p, q)).filterMapM fun (s, p, q) => do
    let some m := s.centre | return none
    if Solid.left p q m ≤ 0 then return none
    let (u, v) : P2 × P2 := ((p.1 - m.1, p.2 - m.2), (q.1 - m.1, q.2 - m.2))
    let k := dot2 u u + dot2 u v
    if k.sign ≤ 0 then refuse .unsupported "a round over a face that goes half a turn or more across it is not done"
    let some h ← c.half q p | return none
    let f := dot2 u u / k
    return some (prim [h, (← c.disc m (← rootOf "an arc's radius" (dot2 u u)), false)] none,
      ((m.1 + (u.1 + v.1) * f, m.2 + (u.2 + v.2) * f) : P2))
  let ends ← c.ends.mapM fun (x, y) => do
    let [some f, some f'] := [x.wide, y.wide] |
      refuse .unsupported s!"a round over the faces between two others: {untold}" [.point x.at_, .point y.at_]
    return ({ x with faces := f }, { y with faces := f' })
  let hull := l ++ bent.map (·.2)
  -- Each part is ended by itself, so that each is shown to have an end.
  let ended ← (parts ++ bent.map Prod.fst).mapM fun s => { c with ends }.between ⟨g.1, g.2, []⟩ hull hull [s] (some d)
  return unions ended \ prim [(d, false)] none

/-- `t.holds s b made` refuses the round of the ball `t`, which makes `made` of the solid `s` with the boundary `b`,
where a face that it goes over is not beyond the ball, and where a round along an edge is refused: where a face does not
run on to where the ball touches it (`Corner.fits`), or another edge of a face is in the way (`Corner.beds`). -/
def Rest.holds (t : Rest) (s : Solid) (b : Brep) (made : Solid) : Res Unit := do
  let ⟨w, _, r, x, y⟩ := t
  let c := w.edge
  let ((p, _, f), (q, _, h)) := w.last
  let (at_, i, n) := c.frame
  for z in w.over do
    if !(← t.clears z) then
      let z := at_ + i.smul z.1.1.1 + n.smul z.1.1.2
      refuse .invalid s!"its ball does not reach over the face between the two that starts at {z}" [.point z, .number r]
  { c with at_ := p }.fits s made x y (p, f) (q, h) (false, true)
  { c with at_ := q }.fits s made x y (p, f) (q, h) (true, false)
  c.beds b true (Bed.along c.uses.1 c.first c.at_ (w.a.drop 1) x false ++ Bed.along c.uses.2 c.second c.at_ (w.z.drop 1) y false)

/-- `restsOn b one other ball` is the balls at rest between the faces `one` and `other` of the boundary `b`, and the
runs between them, those over the fewest edges first. Of two ways that share an edge only one can be meant. That is the
one where the ball touches the faces between their ends, and of several or none the one over the fewest edges. A ball
that touches a face past its end stays among them, for `Rest.holds` to refuse. -/
def restsOn (b : Brep) (one other : Use → Bool) (ball : Ball) : Res (List Rest × List Run) := do
  let l ← (waysBetween b one other).mapM fun es => do
    let runs := ← [true, false].filterMapM (runAlong b es)
    let near := fun (t : Rest) => apart2 t.centre t.run.edge.at_
    let rest ← runs.findSomeM? fun w => do
      let l ← w.rests ball
      return (l.drop 1).foldl (fun m t => m.map fun m => if (near t).lt (near m) then t else m) l.head?
    let on ← rest.mapM fun t => do
      let (s, z) := t.run.last
      [(s, t.x), (z, t.y)].allM fun ((p, u, s), x) => do
        return (← t.run.edge.next b (p, u, s)).all fun (_, q, _) => s.holds p q x
    return (es, rest, on.getD false, runs)
  if l.all (·.2.2.2.isEmpty) then
    refuse .unsupported ("no faces that share a cross-section lead from the one face to the other: they and those between them have to " ++
      "run along one line or round one axis; round the edges between them one after the other")
  let order := sorted (fun (x, _, on, _) (y, _, on', _) => if on == on' then x.length ≤ y.length else on) (l.filter (·.2.1.isSome))
  let kept := order.foldl (init := []) fun kept x => if kept.any fun y => x.1.any fun e => y.1.any e.is then kept else kept ++ [x]
  return (kept.filterMap (·.2.1), (sorted (·.1.length ≤ ·.1.length) l).flatMap (·.2.2.2))

/-- `s.roundedRuns b rests` is the solid `s`, with the boundary `b`, rounded by the balls `rests`, all at
once. Each new face carries the tags that both faces it goes between carry. What it makes is no more exact than `b`
(`Solid.withMark`). -/
def roundedRuns (s : Solid) (b : Brep) (rests : List Rest) : Res Solid := do
  let named := s.surfTags
  let made ← rests.foldlM (init := s) fun m t => return t.run.edge.put m (some (← t.region (s, b)))
  for t in rests do t.holds s b made
  inOne b made (rests.any (·.run.edge.convex))
  let new := fun () => rests.flatMap fun t =>
    let ((_, u, _), (_, v, _)) := t.run.last
    { t.run.edge with uses := (u, v) }.names b named (some <$> t.run.edge.disc t.centre t.r)
  return (made.carrying b.shown s new).withMark b.exactness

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
and can be made. -/
def filletedAcross (s : Solid) (one other : List FacePick) (r : Surd) : Res Solid :=
    Res.asked "filletedAcross" s!"a round of radius {r} between two faces" do
  if r.sign ≤ 0 then refuse .invalid "its radius is not above 0" [.number r]
  let b ← Brep.make s
  let (f, g) ← b.twoSides s one other
  let (rests, runs) ← restsOn b f g (.radius r)
  let made := fun (r : Surd) => do
    let (l, _) ← restsOn b f g (.radius r)
    if l.isEmpty then refuse .invalid "no ball of that radius touches both faces" [.number r]
    s.roundedRuns b l
  -- A radius at an end of what fits, by the round that is refused, or else by the way over the fewest edges, at a ridge or at a hollow.
  let told := fun (e : Refusal) => ((if rests.isEmpty then runs.take 2 else rests.map (·.run)).findSome? fun w =>
    let least := match w.least with | .ok m => m.filter r.lt | _ => none
    let most := match w.most b with | .ok m => m.filter fun (x : Surd) => x.lt r | _ => []
    (least.toList ++ most).findSome? fun m => match made m with
      | .ok s => some (fitting e [m] s!"a radius of {m} fits" fun _ => .ok s)
      | .error _ => none).getD e
  if !rests.isEmpty then return ← (s.roundedRuns b rests).mapError told
  let level := runs.any fun w => let ((_, _, s), (_, _, t)) := w.last
    s.centre.isNone && t.centre.isNone && (dot2 s.into t.out).isZero
  if level then
    refuse .invalid ("the two faces are parallel there, so a ball touches both only where its radius is half their distance; round over the face " ++
      "between them instead, which finds that radius") [.number r]
  throwThe Refusal <| told { kind := .invalid, operands := [.number r], why :=
    "no ball of that radius touches both faces, on one side of the solid, and reaches over all that lies between them" }

/-- The balls that touch a face of `one`, one of `middle` between them, and one of `other`. -/
def restsOver (s : Solid) (b : Brep) (one middle other : List FacePick) : Res (List Rest) := do
  let (f, g) ← b.twoSides s one other
  let m ← b.usesOf s middle
  let (rests, runs) ← restsOn b f g (.touching m)
  if !rests.isEmpty then return rests
  if !runs.any fun w => w.over.any (m ·.1.2.1) then
    refuse .invalid "the middle face does not lie between the other two; pick the face that is to be rounded away as the middle one"
  refuse .invalid ("no ball touches all three faces, the middle one between its ends, on one side of the solid; where the middle face " ++
    "bends up to the one and down to the other, or an edge of it is cut off far, round from the one face to the other with a radius")

/-- `s.filletedOver one middle other` rounds the face that `middle` picks away, into the faces beside it that `one` and
`other` pick, with the ball that touches all three. Its radius follows from them (`Solid.radiiOver`), and is exact. The
faces need not meet, as `filletedAcross` says. -/
def filletedOver (s : Solid) (one middle other : List FacePick) : Res Solid := Res.asked "filletedOver" "a round over a face" do
  let b ← Brep.make s
  s.roundedRuns b (← s.restsOver b one middle other)

/-- `s.radiiOver one middle other` is the radius of each round that `s.filletedOver one middle other` makes, each once. -/
def radiiOver (s : Solid) (one middle other : List FacePick) : Res (List Surd) := Res.asked "radiiOver" "a round over a face" do
  return ((← s.restsOver (← Brep.make s) one middle other).map (·.r)).eraseDups

end LeanKernel.Solid
