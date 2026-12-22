import LeanKernel.Crossing

/-!
# Volume and area

In this file we compute a solid's volume and area in closed form from the edges of its faces.

A face's vector area is half the integral of `x × dx` around its edges, whatever surface it lies on. The volume is a
third of the integral of `x · n`. Taken about a reference point `c` of the surface (a plane's point, an axis, a centre,
an apex), this integral is `c` times the vector area plus a known multiple of the area, since `(x - c) · n` is constant
over the surface. Each area also comes from the edges: by **Green's theorem** on a cylinder and a cone, and by the
**Gauss–Bonnet theorem** on a sphere.

## Main definitions

* `signOf`: the sign of a measure, or a refusal where it is not decided.
* `Brep.faces`: the faces of a boundary, each with its loops of coedges.
* `Face.measure`: a face's vector area, its area and the integral of `(x - c) · n` over it.
* `Brep.measure`: a boundary's volume and area, and how many faces, edges and vertices it has.
* `Solid.report`: the measures of a recipe.
* `Solid.unite`: combines solids into bodies.

## Tags

volume, area, vector area, Green's theorem, Gauss–Bonnet theorem, coedge, loop
-/

namespace LeanKernel

/-- `signOf what a` is the sign of `a` (`Val.sign?`), or an error about `what` where it is not decided. -/
def signOf (what : String) (a : Val) : Res Int :=
  match a.sign? with
  | some s => .ok s
  | none => .error ⟨.undecided, s!"{what} is not told", [.measure a]⟩

/-- `windsOf what a` is whether the angle `a`, a whole number of revolutions, is not zero. Where `Val.sign?` does
not decide its sign, an enclosure of a well-formed `a` that lies within one revolution of zero shows that it is zero,
since no other whole number of revolutions lies there. It is an error about `what` where neither decides it. -/
def windsOf (what : String) (a : Val) : Res Bool :=
  match a.sign? with
  | some s => .ok (s ≠ 0)
  | none =>
    let e := a.enclose
    if a.fits && -(2 * Iv.pi.lo) < e.lo && e.hi < 2 * Iv.pi.lo then .ok false
    else .error ⟨.undecided, s!"{what} is not told", [.measure a]⟩

/-- An edge as traversed by one face. -/
structure Coedge where
  edge : Edge
  fwd : Bool
deriving Repr, Inhabited

structure Face where
  surf : Surf
  out : Bool
  loops : List (List Coedge)
deriving Repr, Inhabited

namespace Coedge

def ends (c : Coedge) : Option (P3 × P3) :=
  c.edge.ends.map fun (a, b) =>
    let (p, q) := c.edge.tips.getD (c.edge.curve.point a, c.edge.curve.point b)
    if c.fwd then (p, q) else (q, p)

/-- The tangent directions in which the coedge `c` leaves its start and arrives at its end. -/
def ways (c : Coedge) : Option (P3 × P3) :=
  c.edge.ends.map fun (a, b) =>
    let p := c.edge.curve.way a; let q := c.edge.curve.way b
    if c.fwd then (p, q) else (-q, -p)

/-- How the coedge `c` curves at its start, or at its end (`Curve.bend`). -/
def bend (c : Coedge) (start : Bool) : Option P3 :=
  c.edge.ends.bind fun (a, b) => c.edge.curve.bend (if c.fwd = start then a else b)

/-- The angle that the arc `c` sweeps about its circle's axis. -/
def sweep (c : Coedge) : Val :=
  let v := match c.edge.ends with
    | some (.turn x y, .turn x' y') => angle (x, y) (x', y')
    | _ => 2 * Val.pi
  if c.fwd then v else -v

/-- `besideOf u w s` is the length of the parallel curve at `s` of the ellipse with semi-axes `u` and `w`, where `u`
is the longer, together with the area that the parallel curve encloses. By **Steiner's formula**, if the ellipse has
length `l` and area `A`, then the parallel curve at distance `d` has length `l + 2 π d` and encloses area
`A + l d + π d²`. -/
def _root_.LeanKernel.besideOf (u w : P3) (s : Surd) : Res (Val × Val) := do
  let l := 2 * (← Val.swing .one (w.dot w - u.dot u) 0 (u.dot u) (-1) 1)
  let d := s * (← rootOf "an ellipse's half axis" (u.dot u))
  let area ← rootOf "an ellipse's area" (u.dot u * w.dot w)
  return (l + Val.ofSurd (2 * d) * Val.pi, Val.ofSurd (area + d * d) * Val.pi + Val.ofSurd d * l)

/-- Half the integral of `x × dx` along the coedge `c`. -/
def moment (c : Coedge) : Res (V3 Val) := do
  if let .traced g := c.edge.curve then
    -- We approximate it by the chords between its ends and knots, since it is only used to distinguish the two sides.
    let (some (.t a, .t b), some (p, q)) := (c.edge.ends, c.ends) | throw "an arc with no ends"
    let (some a, some b) := (a.rat?, b.rat?) | throw "a place on an arc that is not told by a fraction"
    let inner := (g.knots.zipIdx.filter fun (_, i) => a < i && (i : Rat) < b).map (·.1.1)
    let l := p :: (if c.fwd then inner else inner.reverse) ++ [q]
    let sum := (l.zip (l.drop 1)).foldl (fun acc (p, q) => acc + p.cross (q - p)) (vec 0 0 0)
    return V3.of (sum.smul (Surd.ofRat (1 / 2)))
  if let .crossed _ _ al := c.edge.curve then
    -- We approximate this one too, by the chords to a point inside it.
    let (some (.on x y r _, .on x' y' _ _), some (p, q)) := (c.edge.ends, c.ends) | throw "a crossing with no ends"
    let some m := (if r then between (x, y) (x', y') else between (x', y') (x, y)) | throw "no place found within a crossing's piece"
    let some mid := al.at m.1 m.2 r | throw "a crossing's piece that is not there"
    return V3.of ((p.cross (mid - p) + mid.cross (q - mid)).smul (Surd.ofRat (1 / 2)))
  if let .tubed _ _ al := c.edge.curve then
    -- We approximate this one by the chords through thirty-one points inside it, so that a piece from a vertex all the
    -- way round to it is not taken as no area.
    let (some (.on x y r m, .on x' y' _ m'), some (p, q)) := (c.edge.ends, c.ends) | throw "a crossing with no ends"
    let some inner := (List.range 31).mapM fun (i : Nat) => al.piece r (x, y) (x', y') m.isSome m'.isSome (mkRat (i + 1) 32)
      | throw "a crossing's piece that is not there"
    let l := p :: (if c.fwd then inner else inner.reverse) ++ [q]
    let sum := (l.zip (l.drop 1)).foldl (fun acc (p, q) => acc + p.cross (q - p)) (vec 0 0 0)
    return V3.of (sum.smul (Surd.ofRat (1 / 2)))
  if let .bow o u w back := c.edge.curve then
    -- About `o`, `x × dx` is `t² u × w dt`, or `-2 t⁻¹ u × w dt` when `back` holds.
    let (some (.t a, .t b), some (p, q)) := (c.edge.ends, c.ends) | throw "a conic with no ends"
    let part : Val := if back then Val.ofSurd (-1) * Val.log (b / a) else Val.ofSurd ((b * b * b - a * a * a) * Surd.ofRat (1 / 6))
    return V3.of ((o.cross (q - p)).smul (Surd.ofRat (1 / 2))) + (V3.of (u.cross w)).smul (if c.fwd then part else -part)
  if let .cube o v w k := c.edge.curve then
    -- About `o`, `x × dx` is `(t⁴ - b t²) v × w dt`.
    let (some (.t a, .t b), some (p, q)) := (c.edge.ends, c.ends) | throw "a cubic with no ends"
    let part := (⟨[0, 0, -k, 0, 1]⟩ : Poly).over a b / 2
    return V3.of ((o.cross (q - p)).smul (Surd.ofRat (1 / 2)) + (v.cross w).smul (if c.fwd then part else -part))
  if let .beside _ u w s := c.edge.curve then
    if c.edge.ends.isSome then refuse .unsupported "a part of an ellipse's parallel is not measured"
    let (_, area) ← besideOf u w s
    return (V3.of (u.cross w)).smul ((if c.fwd then area else -area) * Val.ofSurd (← rootOf "an ellipse's area" ((u.cross w).dot (u.cross w))).inv)
  match c.edge.curve.frame? with
  | none =>
    let some (p, q) := c.ends | throw "a line with no ends"
    return (V3.of ((p.cross q).smul (Surd.ofRat (1 / 2))))
  | some (o, u, w) =>
    let turned := (V3.of ((u.cross w).smul (Surd.ofRat (1 / 2))) : V3 Val).smul c.sweep
    match c.ends with
    | none => return turned
    | some (p, q) => return V3.of ((o.cross (q - p)).smul (Surd.ofRat (1 / 2))) + turned

end Coedge

/-- A full revolution, as a float, for drawing. -/
def wholeTurn : Float := 2 * Float.acos (-1)

/-- The point at angle `angle` on the parallel curve of the ellipse with centre `c` and semi-axes `u` and `w`, offset
by `s` times `|u|`. We compute it in floats. -/
def besideF (c u w : F3) (s angle : Float) : F3 :=
  let n := u.smul (angle.cos / u.dot u) + w.smul (angle.sin / w.dot w)
  c + u.smul angle.cos + w.smul angle.sin + n.smul (s * F3.len u / F3.len n)

/-- `tubedPiece a x y` is the piece of the curve `a` round a torus's tube from the corner `x` to the next corner `y`, as
`Tubed.piece` gives it. -/
def tubedPiece (a : Tubed) : Curve.At → Curve.At → Option (Rat → Option P3)
  | .on cx sx r m, .on cy sy _ m' => some (a.piece r (cx, sx) (cy, sy) m.isSome m'.isSome)
  | _, _ => none

/-- Points along the coedge `c`, in its face's direction, up to its end. -/
def Coedge.trail (c : Coedge) : List F3 :=
  let l : List F3 := match c.edge.curve, c.edge.ends with
    | .traced g, some (.t a, .t b) => (g.part (Surd.float a) (Surd.float b)).map (·.1)
    | .crossed _ _ al, some (x, y) => match al.floatPiece x y with
      | some on => (List.range 33).map fun i => on (i.toFloat / 32)
      | none => []
    | .tubed _ _ a, some (x, y) => match tubedPiece a x y with
      | some on => (List.range 33).filterMap fun (i : Nat) => (on (mkRat i 32)).map P3.float
      | none => []
    | .line p v, some (.t a, .t b) =>
      let (a, b) := (Surd.float a, Surd.float b)
      (List.range 33).map fun i => P3.float p + (P3.float v).smul (a + (b - a) * i.toFloat / 32)
    | g@(.bow ..), some (.t a, .t b) | g@(.cube ..), some (.t a, .t b) => (List.range 33).map fun (i : Nat) => P3.float (g.point (.t (a + (b - a) * Surd.ofRat (mkRat i 32))))
    | .beside o u w s, _ => (List.range 97).map fun i => besideF (P3.float o) (P3.float u) (P3.float w) (Surd.float s) (wholeTurn * i.toFloat / 96)
    | g, ends => match g.frame? with
      | some (o, u, w) =>
        let angle := fun | Curve.At.turn x y => Float.atan2 (Surd.float y) (Surd.float x) | _ => 0
        let (a, b) := match ends with
          | some (a, b) => let a := angle a; let b := angle b; (a, if b > a then b else b + wholeTurn)
          | none => (0, wholeTurn)
        (List.range 97).map fun i =>
          let t := a + (b - a) * i.toFloat / 96
          P3.float o + (P3.float u).smul t.cos + (P3.float w).smul t.sin
      | none => []
  if c.fwd then l else l.reverse

/-- The direction from which a face on `s` is seen from outside at its point `p`, near which it goes on along `d`. This is the
outward normal, where there is one.

At the apex of a cone and at the poles of a torus that reaches its axis there is none. Near such a point the surface has one ray
from `p` for each angle about its axis, so seen along the axis its edges there come in their order. We take the way along the
axis to which the outward normals near by lean. The axis is then given too, since a double cone has another side beyond `p`,
which also has a ray for each angle. -/
def _root_.LeanKernel.Surf.seenFrom (s : Surf) (p d : P3) : Res (P3 × Option P3) := do
  let n := s.grad p
  if !n.isZero then return (n, none)
  let (a, over) ← match s with
    | .cone _ a _ | .quad _ a .. => pure (a, false)
    | .torus c a R r =>
      if R == r && p == c then refuse .unsupported "a corner at the centre of a torus whose tube touches itself there" [.surf s, .point p]
      pure (a, R.sign < 0)
    | .horn _ _ _ m => pure (m, false)
    | _ => refuse .unsupported s!"a corner where a {s.kind} has no normal" [.surf s, .point p]
  -- The second derivative of its polynomial along both is how far the normals near by lean along the axis.
  let twice := fun (d : P3) => (s.onLine p d).c.getD 2 0
  let lean := (twice (a + d) - twice (a - d)).sign
  if lean = 0 then refuse .unsupported s!"a corner where a {s.kind} has no normal" [.surf s, .point p]
  return (if decide (lean > 0) != over then a else -a, some a)

/-- `onward n last outs` is the edge among `outs`, the edges leaving a point, along which the face continues after
arriving by `last`. The face lies to the left, so this is the first edge clockwise from the reversed incoming
direction. Of two edges that leave in the same direction, the one that curves more that way comes later. -/
def onward (n : P3) (last : Coedge) (outs : List Coedge) : Res (Option Coedge) := do
  match outs, last.ways with
  | [], _ => return none
  | [c], _ => return some c
  | c :: rest, some (_, i) =>
    -- Seen along `n`. The directions are across it but at a point with no normal.
    let flat := fun (d : P3) => let k := d.dot n; if k.isZero then d else d - n.smul (k / n.dot n)
    let i := flat i
    -- Whether, of two edges leaving along `o`, one curves more to the right than the other.
    let right := fun (o : P3) (x y : Option P3) => (match x, y with | some x, some y => ((x - y).dot (o.cross n)).sign | _, _ => 0 : Int)
    let turn := fun (c : Coedge) => (flat ((c.ways.map (·.1)).getD (vec 0 0 0)), c.bend true)
    -- Whether `x` comes before `y`, ordering angles from just above zero up to a full turn.
    let before := fun ((x, u) : P3 × Option P3) ((y, v) : P3 × Option P3) => do
      -- These are the cosine and the sine. The sine is scaled by the length of `n`, which does not change the order.
      let (c, s) := ((-i).dot x, (x.cross (-i)).dot n); let (c', s') := ((-i).dot y, (y.cross (-i)).dot n)
      let part := fun (o : P3) (w : Option P3) (c s : Surd) =>
        if s.sign > 0 then 1 else if s.sign < 0 then 3 else if c.sign < 0 then 2 else if right o w (last.bend false) > 0 then 0 else 4
      let unknown := fun (l : List (Option P3)) => l.any (·.isNone)
      -- An edge that leaves back along the one that arrived is first or last, by which of the two curves more to the right.
      if [(u, c, s), (v, c', s')].any fun (w, c, s) => s.isZero && c.sign > 0 && unknown [w, last.bend false] then
        refuse .unsupported "a cusp between edges whose curvature is not known"
      let p : Nat := part x u c s; let q := part y v c' s'
      if p ≠ q then return decide (p < q)
      let k := (c * s' - s * c').sign
      if k = 0 && unknown [u, v] then refuse .unsupported "two edges that leave a corner one way, and whose curvature is not known"
      let k := if k = 0 then -(right x u v) else k
      if k = 0 then throw "two edges leave a corner one way"
      return decide (k > 0)
    let best ← rest.foldlM (init := c) fun best d => do
      return if ← before (turn d) (turn best) then d else best
    return some best
  | c :: _, none => return some c

def Coedge.is (c d : Coedge) : Bool := c.fwd = d.fwd && c.edge.ends == d.edge.ends && c.edge.curve == d.edge.curve

/-- `follow out first fuel last rest` is the rest of the loop from the end of `last` back to `first`, together with the
unused edges. The function `out` gives where the face is looked at from at a point near which it goes on in some direction
(`Surf.seenFrom`). -/
def follow (out : P3 → P3 → Res (P3 × Option P3)) (first : Coedge) : Nat → Coedge → List Coedge → Res (List Coedge × List Coedge)
  | 0, _, _ => .error ⟨.unclosed, "a loop does not close", []⟩
  | fuel + 1, last, rest => do
    let some (_, here) := last.ends | return ([], rest)
    let at_ := fun (c : Coedge) => c.ends.any (·.1 == here)
    let outs := rest.filter at_ ++ (if at_ first then [first] else [])
    let next ← if outs.length < 2 then pure outs.head? else do
      let some (_, i) := last.ways | throw "an edge with ends and no direction"
      let (n, axis) ← out here (-i)
      -- Of a double cone's two sides, the face goes on along the one it came by.
      let on := fun (c : Coedge) => axis.all fun a => c.ways.any fun (o, _) => (a.dot o).sign = -(a.dot i).sign
      onward n last (outs.filter on)
    match next with
    | none =>
      -- A point with long numbers is told in decimals.
      let (exact, near) := (s!"at {here}", P3.float here)
      refuse .unclosed s!"a loop is open {if exact.length ≤ 60 then exact else s!"about ({near.x}, {near.y}, {near.z})"}" [.point here]
    | some c =>
      if c.is first then return ([], rest)
      let (loop, rest) ← follow out first fuel c (rest.filter fun d => !d.is c)
      return (c :: loop, rest)

def loopsOf (out : P3 → P3 → Res (P3 × Option P3)) : Nat → List Coedge → Res (List (List Coedge))
  | _, [] => .ok []
  | 0, _ => .error "too many loops"
  | fuel + 1, c :: rest =>
    match c.ends with
    | none => do return [c] :: (← loopsOf out fuel rest)
    | some _ => do
      let (loop, rest) ← follow out c (rest.length + 1) c rest
      return (c :: loop) :: (← loopsOf out fuel rest)

/-- The faces of `b`, one per surface and orientation. `Face.parts` counts the separate parts of a face. -/
def Brep.faces (b : Brep) : Res (List Face) := do
  let made ← (b.surfs.zipIdx.flatMap fun (s, i) => [(s, i, true), (s, i, false)]).filterMapM
    fun (s, i, out) => do
      let own := b.edges.flatMap fun e =>
        (e.uses.filter fun u => u.surf = i && u.out = out).map fun u => (⟨e, u.fwd⟩ : Coedge)
      if own.isEmpty then return none
      return some ⟨s, out, ← loopsOf (fun p d => do
        let (n, a) ← s.seenFrom p d
        return (if out then n else -n, a)) own.length own⟩
  let whole := b.whole.filterMap fun (i, out) => (b.surfs[i]?).map fun s => (⟨s, out, []⟩ : Face)
  return made ++ whole

/-- `shells fuel l` groups the items of `l` that share something, transitively. We use it to put faces into shells, each
face given by its edges, and to put face corners into vertices. -/
def shells : Nat → List (Nat × List Nat) → List (List Nat)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, (f, es) :: rest =>
    let rec grow : Nat → List Nat → List Nat → List (Nat × List Nat) → List Nat × List (Nat × List Nat)
      | 0, got, _, rest => (got, rest)
      | fuel + 1, got, es, rest =>
        let (more, rest) := rest.partition fun (_, l) => l.any es.contains
        if more.isEmpty then (got, rest)
        else grow fuel (got ++ more.map (·.1)) (more.flatMap (·.2)) rest
    let (got, rest) := grow rest.length [f] es rest
    got :: shells fuel rest

/-- The index of the boundary edge of `b` that the coedge `c` runs along. -/
def Coedge.number (c : Coedge) (b : Brep) : Option Nat :=
  b.edges.findIdx? fun e => e.uses == c.edge.uses && e.curve == c.edge.curve && e.ends == c.edge.ends

/-- The vertices of `b`, each with the edge ends there. The number `2i` stands for the start of edge `i`, and `2i + 1`
for its end. Faces around a point share one vertex when edges join them there. Faces that only touch them there get a
vertex of their own. -/
def Brep.vertices (b : Brep) (faces : List Face) : List (P3 × List Nat) :=
  let corners := faces.flatMap fun f => f.loops.flatMap fun l => (l.zip (l.drop 1 ++ l.take 1)).filterMap fun (c, d) => do
    let (_, p) ← c.ends
    return (p, [2 * (← c.number b) + c.fwd.toNat, 2 * (← d.number b) + (!d.fwd).toNat])
  (shells corners.length (corners.zipIdx.map fun (c, i) => (i, c.2))).filterMap fun l => do
    let own := l.filterMap (corners[·]?)
    return ((← own.head?).1, own.flatMap (·.2))

namespace Face

/-- The measures of a face. These are its vector area, its area, the integral of `(x - c) · n` about its surface's
reference point `c`, and the number of its parts. -/
structure Part where
  vector : V3 Val
  /-- This is `none` where there is no closed form. -/
  area : Option Val
  about : Val
  centre : P3
  parts : Int

/-- How far the centre of the circle `g` lies from `c` along `a`, where `a` may have any length `len`. -/
def height (c a : P3) (len : Surd) (g : Curve) : Surd :=
  match g with
  | .circle o .. => a.dot (o - c) / len
  | _ => 0

/-- The angle that the coedge `c` turns about the axis `a`. It is zero along a line. -/
def turnAbout (a : P3) (c : Coedge) : Val :=
  match c.edge.curve.frame? with
  | some (_, u, w) => if (a.dot (u.cross w)).sign < 0 then -c.sweep else c.sweep
  | none => 0

/-- `turnsAbout c a l` is the angle through which the loop `l` turns about the axis through `c` along `a`, a whole
number of revolutions. We add up each edge from one end to the other. A line on a cone does not turn about its axis. A
plane meets each line through the axis at most once, so a conic on it turns about the axis in one direction, the one it
starts in, and a closed conic goes around the axis as it goes around its own centre. An arc goes from each of its knots
to the next, which are less than half a revolution apart. A loop that reaches the axis, as one through a cone's apex
does, has no angle about it there. The face it bounds reaches the axis, so it is not a band round it, and we count the
loop as not winding. -/
def turnsAbout (c a : P3) (l : List Coedge) : Res Val := do
  let len ← rootOf "an axis" (a.dot a)
  let flat := fun (p : P3) => let d := p - c; d.smul (a.dot a) - a.smul (d.dot a)
  -- The angle about the axis from one point to another, in the direction `ccw` (`true` for counter-clockwise), or, with
  -- `none`, the one of less than half a revolution.
  let angle := fun (p q : P3) (ccw : Option Bool) => do
    let (p, q) := (flat p, flat q)
    let l ← rootOf "a place about an axis" (p.dot p * q.dot q)
    let (co, si) := (p.dot q / l, (p.cross q).dot a / (l * len))
    return match ccw with
      | some true => Coedge.angle (1, 0) (co, si)
      | some false => -Coedge.angle (1, 0) (co, -si)
      | none => if si.isZero && co.sign > 0 then 0 else if si.sign < 0 then -Coedge.angle (1, 0) (co, -si) else Coedge.angle (1, 0) (co, si)
  if l.any fun e => (e.ends.map fun (p, q) => (flat p).isZero || (flat q).isZero).getD false then return 0
  return Val.sum (← l.mapM fun e => do
    match e.edge.curve with
    | .line .. => return 0
    | .crossed sa sb al =>
      -- About its own axis, it turns through the angle between its ends.
      let some (.on x y r _, .on x' y' _ _) := e.edge.ends | throw "a crossing with no ends"
      let sign : Val := if e.fwd then 1 else -1
      if al.k.parallel a && ((al.c - c).cross a).isZero then
        let v := if r then Coedge.angle (x, y) (x', y') else -Coedge.angle (x', y') (x, y)
        return (if (al.k.dot a).sign > 0 then v else -v) * sign
      -- About another axis, a piece that lies on one side of a plane through the axis turns about it by less than half a
      -- revolution, so by the angle from one end to the other. Otherwise we bisect it. Past a fixed number of bisections
      -- the edge is refused rather than measured wrongly.
      let rec part (fuel : Nat) (s t : Turn) : Res Val := do
        let (some p, some q) := (al.at s.1 s.2 r, al.at t.1 t.2 r) | throw "a crossing's piece that is not there"
        let box := al.arcBox r s t - V3.of c
        let across := box.smul (Iv.ofSurd (a.dot a)) - (V3.of a).smul (box.dot (V3.of a))
        if (across.dot (V3.of (flat p))).lo > 0 && (across.dot (V3.of (flat q))).lo > 0 then return ← angle p q none
        let some m := (if r then between s t else between t s) | throw "no place found within a crossing's piece"
        match fuel with
        | 0 =>
          refuse .undecided "how far a crossing turns about an axis it comes too near is not told" [.surf sa, .surf sb]
        | fuel + 1 => return (← part fuel s m) + (← part fuel m t)
      return (← part 64 (x, y) (x', y')) * sign
    | .tubed .. => refuse .unsupported "how far a crossing round a torus's tube turns about an axis is not measured"
    | .traced g =>
      let (some (.t s, .t t), some (p, q)) := (e.edge.ends, e.ends) | throw "an arc with no ends"
      let (some s, some t) := (s.rat?, t.rat?) | throw "a place on an arc that is not told by a fraction"
      let inner := (g.knots.zipIdx.filter fun (_, i) => s < i && (i : Rat) < t).map (·.1.1)
      let pts := p :: (if e.fwd then inner else inner.reverse) ++ [q]
      return Val.sum (← (pts.zip (pts.drop 1)).mapM fun (x, y) => angle x y none)
    | g =>
      match e.ends, e.ways with
      | some (p, q), some (u, v) =>
        -- Its direction about the axis, from its direction at the start, or else at the end.
        let spin := fun (x w : P3) => ((x - c).cross w).dot a
        let s := if (spin p u).isZero then spin q v else spin p u
        if s.isZero then refuse .unsupported "an edge that goes along its axis's plane at both ends is not measured"
        angle p q (some (s.sign > 0))
      | _, _ =>
        let some (_, u, w) := g.frame? | refuse .unsupported "an edge all round an axis that is no circle or ellipse is not measured"
        return if decide ((a.dot (u.cross w)).sign > 0) == e.fwd then 2 * Val.pi else -(2 * Val.pi))

/-- `goesRound c a l` holds when the loop `l` winds around the axis through `c` along `a`. -/
def goesRound (c a : P3) (l : List Coedge) : Res Bool := do
  windsOf "whether a loop winds about an axis" (← turnsAbout c a l)

/-- The integral along the coedge `c` of the height above `o` along `a`, with respect to the turn angle about that
axis. -/
def heightTurn (o a : P3) (len : Surd) (c : Coedge) : Val :=
  match c.edge.curve.frame? with
  | none => 0
  | some (m, u, w) =>
    let flat := Val.ofSurd (a.dot (m - o) / len) * c.sweep
    let v := match c.edge.ends with
      | some (.turn x y, .turn x' y') =>
        let d := (a.dot u * (y' - y) - a.dot w * (x' - x)) / len
        flat + Val.ofSurd (if c.fwd then d else -d)
      | _ => flat
    if (a.dot (u.cross w)).sign < 0 then -v else v

/-- The integral, along the edge `e` on the elliptic cylinder with semi-axes `u` and `w`, of the height above `c` with
respect to the arc length of the cross-section. With `u` and `w` perpendicular, that arc length is
`√(|u|² sin² θ + |w|² cos² θ) dθ`. -/
def heightAlong (c u w : P3) (e : Coedge) : Res Val := do
  let some (m, u', w') := e.edge.curve.frame? |
    if e.edge.curve matches .line .. then return 0
    else refuse .unsupported "an edge of an elliptic cylinder that is no line or ellipse"
  let axis := u.cross w
  let (u, w) ← squared u w
  let (p, r) := (w.dot w - u.dot u, u.dot u)
  let len ← rootOf "an elliptic cylinder's axis" (axis.dot axis)
  -- The edge lies in a plane, which gives its height at each angle.
  let n := u'.cross w'
  let at_ := fun (v : P3) => n.dot v * len / n.dot axis
  let on := ((axis.dot n).sign > 0) == e.fwd
  let (flat, cos, sin) ← match e.ends with
    | none => do pure (2 * (← Val.swing .one p 0 r (-1) 1), 0, 0)
    | some (a, b) => do
      let turn := fun (p : P3) => let d := p - c; ((d.dot u / u.dot u, d.dot w / w.dot w) : Turn)
      let (a, b) := if on then (turn a, turn b) else (turn b, turn a)
      pure (← swept p 0 r .one false 4 a b, ← swept p 0 r .cos false 4 a b, ← swept p 0 r .one true 4 a b)
  let v := Val.ofSurd (at_ (m - c)) * flat - Val.ofSurd (at_ u) * cos - Val.ofSurd (at_ w) * sin
  return if on then v else -v

/-- `overPart u w h0 h1 h2 t` gives, up to the parameter `t` of the cross-section `t u + t² w` of a parabolic
cylinder, the integrals of the height `h0 + h1 t + h2 t²` with respect to arc length and with respect to `t² dt`. That
arc length is `√R dt`, with `R = A t² + B t + C`. The integrals of `t √R` and `t² √R` each reduce to the one before. -/
def overPart (u w : P3) (h0 h1 h2 t : Surd) : Res (Val × Surd) := do
  let (A, B, C) := (4 * w.dot w, 4 * u.dot w, u.dot u)
  let s0 ← rootSum A B C t
  let R := A * t * t + B * t + C
  let R3 := R * (← rootOf "a parabola's length" R)
  let s1 := Val.ofSurd (R3 / (3 * A)) - Val.ofSurd (B / (2 * A)) * s0
  let s2 := Val.ofSurd (t * R3 / (4 * A)) - Val.ofSurd (5 * B / (8 * A)) * s1 - Val.ofSurd (C / (4 * A)) * s0
  let t3 := t * t * t
  return (Val.ofSurd h0 * s0 + Val.ofSurd h1 * s1 + Val.ofSurd h2 * s2, h0 * t3 / 3 + h1 * t3 * t / 4 + h2 * t3 * t * t / 5)

/-- Along the edge `e` on the parabolic cylinder given by `u` and `w`, the integrals of the height above `c` with
respect to the arc length of the cross-section, and with respect to `t² dt`. -/
def heightOver (c u w : P3) (e : Coedge) : Res (Val × Surd) := do
  if e.edge.curve matches .line .. then return (0, 0)
  let (.bow o u' w' _, some (p, q)) := (e.edge.curve, e.ends) | refuse .unsupported "an edge of a parabolic cylinder that is no line or parabola"
  let axis := u.cross w
  let len ← rootOf "a parabolic cylinder's axis" (axis.dot axis)
  let n := u'.cross w'
  let k := len / n.dot axis
  let (h0, h1, h2) := (n.dot (o - c) * k, -(n.dot u * k), -(n.dot w * k))
  let m := w.cross axis
  let at_ := fun (p : P3) => m.dot (p - c) / m.dot u
  let (a, b) := (← overPart u w h0 h1 h2 (at_ p), ← overPart u w h0 h1 h2 (at_ q))
  return (b.1 - a.1, b.2 - a.2)

/-- Along the edge `e` on the cubic cylinder given by `v` and `w`, the integrals of the height above `c` with respect
to `dt`, with respect to twice the area that the cross-section sweeps, and with respect to its arc length. The last is
given only where it needs no root, that is, where the squared speed is a perfect square. -/
def heightCubed (c v w : P3) (e : Coedge) : Res (Surd × Surd × Option Surd) := do
  if e.edge.curve matches .line .. then return (0, 0, some 0)
  let (.cube o v' w' k, some (.t a, .t b)) := (e.edge.curve, e.edge.ends) | refuse .unsupported "an edge of a cubic cylinder that is no line or cubic"
  let axis := v.cross w
  let up := axis.smul (← rootOf "a cubic cylinder's axis" (axis.dot axis)).inv
  let high : Poly := ⟨[up.dot (o - c), k * up.dot w', up.dot v', up.dot w']⟩
  let (v', w') := (v' - up.smul (up.dot v'), w' - up.smul (up.dot w'))
  -- We take the cross-section relative to `c`, from which each of these curves is drawn. Its own `t` may run opposite
  -- to the surface's.
  let way : Surd := (if e.fwd then 1 else -1) * Surd.ofRat (w'.dot w).sign
  let (l2, x) := (w'.dot w', w'.dot v')
  let (p, q2) := (2 * x / (3 * l2), (6 * k * l2 + 4 * v'.dot v') / (9 * l2))
  let q := (q2 - p * p) / 2
  let length ← if 2 * k * x == 9 * l2 * p * q && k * k == 9 * q * q && (p * p - 4 * q).sign ≤ 0 then
      pure (some (way * 3 * (← rootOf "a cubic's length" l2) * (high.mul ⟨[q, p, 1]⟩).over a b))
    else pure none
  return (way * high.over a b, (if e.fwd then 1 else -1) * (v'.cross w').dot up * (high.mul ⟨[0, 0, -k, 0, 1]⟩).over a b, length)

/-- `footFrame u w m` rotates the semi-axes `u` and `w` of a circular base so that the first points in the direction in
which the base is offset from the apex, which is `m` away from it. -/
def footFrame (u w m : P3) : Res (P3 × P3) := do
  let aside := u.smul (m.dot u) + w.smul (m.dot w)
  if aside.isZero then return (u, w)
  let u' := aside.smul (← rootOf "a leaning cone's foot" (u.dot u / aside.dot aside))
  return (u', ((u.cross w).cross u').smul (1 / u.dot u))

/-- On an oblique cone with a circular base, half of `∫ |x × dx|` from the apex along the edge `e`. This is the area
of the cone between the apex and the edge. At fraction `t` of the way to the base it is
`t² / 2 ∫ |u × w + cos θ m × w - sin θ m × u| dθ`, with `u` taken in the direction in which the base is offset from
the apex, so that the three are perpendicular to one another but for the first two. -/
def sliceFrom (c u w m : P3) (e : Coedge) : Res Val := do
  if let .line p v := e.edge.curve then
    if (v.cross (c - p)).isZero then return 0
  let some (o, u', w') := e.edge.curve.frame? | refuse .unsupported "an edge of a leaning cone that is no line or ellipse of it"
  let axis := u.cross w
  if !((u'.cross w').cross axis).isZero then refuse .unsupported "an edge of a leaning cone that is aslant on it is not measured"
  if !((u.dot w).isZero && (u.dot u - w.dot w).isZero) then refuse .unsupported "a leaning cone with no round foot is not measured"
  let (u, w) ← footFrame u w m
  let (b, d) := (m.cross w, m.cross u)
  let t := axis.dot (o - c) / axis.dot m
  let (p, q, r) := (b.dot b - d.dot d, 2 * axis.dot b, axis.dot axis + d.dot d)
  let on := ((axis.dot (u'.cross w')).sign > 0) == e.fwd
  let v ← match e.ends with
    | none => do pure (2 * (← Val.swing .one p q r (-1) 1))
    | some (x, y) => do
      let turn := fun (x : P3) => let z := (x - o).smul t.inv; ((z.dot u / u.dot u, z.dot w / w.dot w) : Turn)
      let (x, y) := if on then (turn x, turn y) else (turn y, turn x)
      swept p q r .one false 4 x y
  return Val.ofSurd (t * t / 2 * (if on then 1 else -1)) * v

/-- A run is the part of a loop along one intersection curve of two surfaces, with its ends if it does not close. -/
structure Run where
  /-- The two surfaces whose intersection it lies on. -/
  a : Surf
  b : Surf
  ends : Option (P3 × P3)
  /-- Its start point, and its direction there. -/
  start : P3
  way : P3
  /-- For a closed run, its knots and its directions there. -/
  knots : List (P3 × P3) := []

/-- `knotsAlong c g` lists the knots of the arc `g` between the ends of the coedge `c`, in the coedge's direction. -/
def knotsAlong (c : Coedge) (g : Arc) : Res (List (P3 × P3)) := do
  let some (.t s, .t t) := c.edge.ends | throw "an arc with no ends"
  let (some s, some t) := (s.rat?, t.rat?) | throw "a place on an arc that is not told by a fraction"
  let l := (g.knots.zipIdx.filter fun (_, i) => s < i && (i : Rat) < t).map (·.1)
  return if c.fwd then l else l.reverse.map fun (p, v) => (p, -v)

/-- `setOut c g p` is the direction in which the coedge `c` along the arc `g` leaves its first end `p`. It is the
cross product of the two surfaces' normals there, oriented the way the arc's cubics go, or, where the surfaces are
tangent, the cubics' own direction. -/
def setOut (c : Coedge) (g : Arc) (p : P3) : Res P3 := do
  let some (.t s, .t t) := c.edge.ends | throw "an arc with no ends"
  let k ← g.wayAt (if c.fwd then s else t)
  let k := if c.fwd then k else -k
  let n := (g.a.grad p).cross (g.b.grad p)
  if n.isZero then return k
  let o := k.dot n
  if o.isZero then refuse .unsupported "an arc whose cubics go across it"
  return if o.sign > 0 then n else -n

/-- The edges of the loop `l` that are not part of a run, and its runs along intersection curves. A run covering a whole
intersection curve goes from a vertex back to it, at a vertex that the loop passes twice, where the two surfaces touch, or
at the one vertex on the curve. Other runs are cut short, and their ends must be known exactly. An edge between two
places so close that they were taken for one vertex would read as a run round the whole curve, so it is refused. -/
def runs (l : List Coedge) : Res (List Coedge × List Run) := do
  let own := fun (c : Coedge) => match c.edge.curve with
    | .traced g => some (g.a, g.b) | .crossed s t _ | .tubed s t _ => some (s, t) | _ => none
  -- The start direction of each coedge, and for an arc its knots. The direction of an intersection curve is known
  -- exactly.
  let along := fun (c : Coedge) (p : P3) => do match c.edge.curve with
    | .traced g => return (← knotsAlong c g, ← setOut c g p)
    | _ => match c.ways with
      | some (w, _) => return ([], w)
      | none => throw "a crossing with no ends"
  for c in l do
    if let (some (sa, sb), some (p, q), some (a, b)) := (own c, c.edge.tips, c.edge.ends) then
      let apart := match c.edge.curve, a, b with
        | .traced g, .t s, .t t => (t - s - 1).sign < 0 && g.knots.length > 2
        | _, .on x y .., .on x' y' .. => !((x - x').isZero && (y - y').isZero)
        | _, _, _ => false
      if p == q && apart then
        refuse .tooClose "a crossing's edge whose ends are too close to be told apart is not measured" [.surf sa, .surf sb, .point p]
  let plain := l.filter fun c => (own c).isNone
  if plain.length = l.length then return (l, [])
  let turned := fun (n : Nat) => l.drop n ++ l.take n
  let mut out : List Run := []; let mut open_ := false; let mut from_ : Option P3 := none; let mut knots : List (P3 × P3) := []
  let mut way : P3 := vec 0 0 0
  if plain.isEmpty && (l.map own).eraseDups.length = 1 then
    let starts := l.filterMap fun c => c.ends.map (·.1)
    for c in turned ((starts.zipIdx.find? fun (p, i) => (starts.drop (i + 1)).contains p).elim 0 (·.2)) do
      let (some (sa, sb), some (p, q)) := (own c, c.ends) | throw "an arc with no ends"
      let (k, w) ← along c p
      open_ := true; knots := knots ++ k
      if from_.isNone then from_ := some p; way := w
      if from_ == some q then
        out := ⟨sa, sb, none, q, way, knots⟩ :: out; open_ := false; from_ := none; knots := []
    if open_ then refuse .unclosed "a crossing that does not close"
    return ([], out)
  -- We start where one run ends, so that none is split in two.
  let first := ((l.zip (turned 1)).findIdx? fun (c, d) => own c != own d).getD 0
  let l := turned (first + 1)
  for (c, d) in l.zip (l.drop 1 ++ [l.head!]) do
    if let some (sa, sb) := own c then
      let some (p, q) := c.ends | throw "an arc with no ends"
      open_ := true
      if from_.isNone then from_ := some p; way := (← along c p).2
      -- Where the two surfaces touch, branches of the curve cross, and each continues its own way from there.
      let touch := (sa.poly q).isZero && (sb.poly q).isZero && (sa.grad q).parallel (sb.grad q)
      if own c != own d || c.is l.getLast! || touch then
        let p := from_.getD p
        if ![p, q].all fun p => [sa, sb].all fun s => (s.poly p).isZero then
          refuse .unsupported "a crossing cut short at a corner that no roots say is not measured" [.surf sa, .surf sb]
        out := ⟨sa, sb, some (p, q), p, way, []⟩ :: out; open_ := false; from_ := none
  return (plain, out)

/-- The cylinder, or else the cone, along whose rulings the run `x` is measured. It is the same for the faces on both
sides. -/
def Run.by_ (x : Run) : Surf :=
  if x.a matches .cyl .. then x.a else if x.b matches .cyl .. then x.b else if x.a matches .cone .. then x.a else x.b

/-- The measures of the run `x` along `s`, a cylinder that is one of its two surfaces. -/
def Run.about (x : Run) (s : Surf) : Res (Along × Round) :=
  let t := if s == x.a then x.b else x.a
  let go : Res (Along × Round) := do
    let a ← s.crossed t
    return (a, ← a.round x.start x.way x.knots x.ends)
  go.mapError (·.about [.surf s, .surf t])

/-- Half the integral of `x × dx` along the run. With `x = c + ρ + z k` and `k` along the axis, this is half of
`∫ ρ × dρ`, minus `∫ z ρ dθ`, plus half of `c × x + z ρ × k` evaluated at the run's ends. -/
def Run.moment (x : Run) : Res (V3 Val) := do
  let (a, v) ← x.about x.by_
  let half := Surd.ofRat (1 / 2)
  if let (some h, (m, n, _), some (_, _, r)) := (a.flare, a.mean, a.root) then
    -- On a cone it is half of `c × dx` and of `ρ² (k - h cos θ e - h sin θ f) dθ`, where `ρ² = 2 m² + Δ - m² ± 2 m √Δ`
    -- and `m` is the mean.
    let (one, cos, sin) := v.first (m * m + r, 4 * m * n, 0, 2 * n * n, 0, 0)
    let by_ := fun (w w' : Weight) (sine : Bool) => do return Val.ofSurd (2 * m) * (← v.root w sine) + Val.ofSurd (2 * n) * (← v.root w' sine)
    let (one, cos, sin) := (one + (← by_ .one .cos false), cos + (← by_ .cos .square false), sin + (← by_ .one .cos true))
    let round := ((V3.of a.k).smul one - (V3.of (a.e.smul h)).smul cos - (V3.of (a.f.smul h)).smul sin).smul (Val.ofSurd half)
    let some (p, q) := x.ends | return round
    return round + V3.of ((a.c.cross (q - p)).smul half)
  let round := (V3.of (a.e.cross a.f)).smul (Val.ofSurd half * v.turn) - (V3.of a.e).smul v.cos - (V3.of a.f).smul v.sin
  let some (p, q) := x.ends | return round
  let at_ := fun (p : P3) => let d := p - a.c; a.c.cross p + (d.cross a.k).smul (d.dot a.k)
  return round + V3.of ((at_ q - at_ p).smul half)

/-- The vector area of the loop `l`, which is half the integral of `x × dx` around it. -/
def loopMoment (l : List Coedge) : Res (V3 Val) := do
  let (plain, runs) ← runs l
  return ((← plain.mapM Coedge.moment) ++ (← runs.mapM Run.moment)).foldl (· + ·) (V3.of (vec 0 0 0))

/-- The direction from the centre `o` of a sphere to the pole from which its face is measured along the run `x`. It
points along the cylinder, or away from the cone's apex. -/
def Run.pole (x : Run) (o : P3) : Res P3 := do
  let k := match x.by_ with | .cyl _ a _ => a | .cone c .. => o - c | _ => vec 0 0 0
  return k.smul (← rootOf "a ball's pole" (k.dot k)).inv

/-- For a sphere's face about `o`, the area that the closed run `x` bounds, up to a multiple of the whole sphere's
area. It is `r² - r z` per radian about the centre around the cylinder's axis, measured from the upper pole for a run
along the higher root and from the lower pole for the other. With `θ` the run's angle about the cylinder, whose axis
is `d` from the centre, that radian advances by half of `1 + (c² - d²) / (c² + d² + 2 c d cos θ)`, where `c` is the
cylinder's radius. A run that is cut short is measured entirely from the upper pole. On a cone, the line through the poles
is the one through its apex, and a run goes around it where it lies within the cone. Seen along the pole, the run then
goes around the way it goes about the cone's axis where the centre is on the side the cone opens to, and the other way
where it is beyond the apex. -/
def ballRun (r : Surd) (o : P3) (x : Run) : Res Val := do
  let (a, v) ← x.about x.by_
  let pole ← x.pole o
  let flat := fun (p : P3) => let w := p - o; w - pole.smul (w.dot pole)
  -- Whether the pole points against the axis that the run's angle is about, as for a centre beyond a cone's apex.
  let against := decide ((pole.dot a.k).sign < 0)
  -- This is how far it turns about the poles. The value `more` is positive where what it goes around contains them, and
  -- zero where they lie on it.
  let turned := fun (more : Surd) => do match x.ends with
    | none =>
      let turn : Surd := Surd.ofRat v.about * (1 + Surd.ofRat more.sign)
      -- A run through the lower pole also gets the half turn it makes at that point. It passes there once, if it passes
      -- where the centre is.
      let here := (a.place o).1.1
      -- One all round a cone passes there on the lower root, or on the higher one where the centre is beyond the apex.
      let low := more.isZero && if v.about = 0 then !(Surd.lt here v.span.1 || Surd.lt v.span.2 here) else a.flare.isSome && v.high == against
      return Val.ofSurd ((if a.flare.isSome then if against then -turn else turn else if v.high then turn else -turn) + if low then 2 else 0) * Val.pi
    | some (p, q) =>
      if more.isZero then refuse .unsupported "a crossing cut short on a bore through a ball's middle is not measured" [.surf x.a, .surf x.b]
      let (p, q) := (flat p, flat q)
      let angle := fun (p q : P3) => do
        let l ← rootOf "a corner on a ball" (p.dot p * q.dot q)
        let (c, s) := (p.dot q / l, (p.cross q).dot pole / l)
        return if s.isZero && c.sign > 0 then (0 : Val) else if s.sign < 0 && more.sign < 0 then Coedge.angle (1, 0) (c, s) - 2 * Val.pi
          else Coedge.angle (1, 0) (c, s)
      -- About a pole outside it, it turns by less than half a revolution, in one direction or the other. Otherwise it turns
      -- about the poles as it turns about its own axis, on each leg by the angle from one end of the leg to the other.
      if more.sign < 0 then angle p q else
      let at_ := fun ((c, s) : Turn) => flat (o + (if let some h := a.flare then a.k.smul h else a.c - o) + a.e.smul c + a.f.smul s)
      return Val.sum (← v.legs.mapM fun (_, on, x, y) => do
        if x == y then return (0 : Val)
        if on != against then angle (at_ x) (at_ y) else return -(← angle (at_ y) (at_ x)))
  if let some h := a.flare then
    -- About the line from the cone's apex, of length `l`, the angle depends on the cone's angle alone, and the sphere's
    -- height there depends on the squared distance out. Then
    -- `z dφ = (-(z₀ - h d cos θ) / s ± v (s z₀ - h v) / (p² - v²) √Δ) dθ`, with `v = d cos θ + h z₀` and `p² = s l²`.
    let w := o - a.c
    let (d, z) := (w.dot a.e, w.dot a.k)
    let s := 1 + h * h
    let p ← rootOf "a cone's apex from a ball's middle" (s * w.dot w)
    let over := fun (c k : Surd) => do if c.isZero then return (0 : Val) else return Val.ofSurd c * (← v.root (.over k) false)
    let root := Val.ofSurd h * (← v.root .one false) + (← over ((h * p - s * z) / (2 * d)) ((h * z - p) / d)) +
      (← over (-(h * p + s * z) / (2 * d)) ((h * z + p) / d))
    return Val.ofSurd (r * r) * (← turned (z.abs - h * d)) + Val.ofSurd (r / s) * (v.first (z, -(h * d), 0, 0, 0, 0)).1 - Val.ofSurd r * root
  let w := flat a.c
  let c2 := a.e.dot a.e
  let d2 := w.dot w
  let twice := 2 * (← rootOf "a bore beside a ball's middle" (c2 * d2))
  let more := c2 - d2
  let half := Val.ofSurd (Surd.ofRat (1 / 2))
  let beside ← if more.isZero then pure 0 else v.root (.over ((c2 + d2) / twice)) false
  let z := (← v.root .one false) + Val.ofSurd (more / twice) * beside
  return Val.ofSurd (r * r) * (← turned more) - Val.ofSurd r * half * z

/-- How much more a part of a sphere's face measures from the pole `n` than from `m`, for an edge from `p` to `q`, up
to a multiple of the whole sphere. This is the sum of the spherical triangles of the two poles with one end and with
the other. The tangent of half a triangle's area is the volume its vertices span, over one plus the cosines of its
sides. -/
def ballShift (r2 : Surd) (o n m : P3) (ends : Option (P3 × P3)) : Res Val := do
  if n == m then return 0
  let some (p, q) := ends | refuse .unsupported "a circle in a ball's loop that is all round"
  let r ← rootOf "a ball's radius" r2
  let triangle := fun (a b c : P3) => do
    let x := 1 + a.dot b + b.dot c + c.dot a; let y := (a.cross b).dot c
    let l ← rootOf "a corner between a ball's poles" (x * x + y * y)
    if l.isZero then refuse .unsupported "a ball's poles and a corner on one line"
    return Val.ofSurd (2 * r2) * Coedge.angle (1, 0) (x / l, y / l)
  let (p, q) := ((p - o).smul r.inv, (q - o).smul r.inv)
  return (← triangle n p m) + (← triangle n m q)

/-- The same for a circle on the sphere, measured from the pole `k`. -/
def ballRim (r : Surd) (o k : P3) (c : Coedge) : Res Val := do
  let .circle m a .. := c.edge.curve | throw "a line on a ball"
  let own ← if (a.cross k).isZero then pure k else pure (a.smul (← rootOf "a circle's axis" (a.dot a)).inv)
  let part := Val.ofSurd (r * (r - own.dot (m - o))) * (if (a.dot own).sign > 0 then c.sweep else -c.sweep)
  return part + (← ballShift (r * r) o k own c.ends)

/-- Which way the angle `a`, a whole number of revolutions, turns: 1, -1, or 0 where it is zero (`windsOf`). -/
def wayOf (what : String) (a : Val) : Res Int := do
  if ← windsOf what a then signOf what a else return 0

/-- Which way the loop `l` winds around the axis `a`: 1, -1, or 0 where it does not. An arc in a plane along the axis does not
turn about it. Between such arcs a loop can turn by part of a revolution, and only the sign of its turn tells whether it
winds. -/
def windingOf (a : P3) (l : List Coedge) : Res Int := do
  let flat := fun (e : Coedge) => (e.edge.curve.frame?.map fun (_, u, w) => (a.dot (u.cross w)).isZero).getD false
  let turn := Val.sum ((l.filter (!flat ·)).map (turnAbout a))
  if turn.terms.isEmpty then return 0
  if l.any flat then signOf "whether a loop winds about an axis" turn else wayOf "whether a loop winds about an axis" turn

/-- Whether the loop `l` winds around the axis `a` (`windingOf`). -/
def round (a : P3) (l : List Coedge) : Res Bool := return (← windingOf a l) ≠ 0

/-- The number of faces on a tube. Loops that wind around the tube bound the faces in pairs, and `round` records which
loops do. -/
def bands (round : List Bool) (tip : Bool) : Int :=
  if round.isEmpty then 1 else
  let loops := round
  let round := loops.filter id
  let flat := loops.length - round.length
  let n : Int := if tip then (round.length + 1) / 2 else round.length / 2
  -- A loop that does not wind around it is a hole if there is a band, and otherwise a face of its own.
  if n = 0 then flat else n

/-- The number of parts of the face `f` on a tube, which nothing closes over its axis. Each loop comes with the way it winds
around the tube, 0 where it does not, and with the area inside it, positive where the face is there. Loops that wind bound
the parts in pairs, one each way, so a face whose loops wind more one way than the other goes on without end, and an edge
of it was not found. A loop that does not wind is the edge of a part of its own, or a hole. -/
def strips (f : Face) (loops : List (Int × Val)) : Res Int := do
  if loops.isEmpty then return 1
  if (loops.map (·.1)).sum ≠ 0 then refuse .unclosed s!"a {f.surf.kind}'s face open at one end" [.surf f.surf]
  let outer ← loops.filterM fun (way, own) => do
    if way ≠ 0 then return false
    return (← signOf "which way a loop on a tube runs" own) > 0
  return outer.length + (loops.filter (·.1 ≠ 0)).length / 2

/-- A band of a torus between two circles. It holds the circles and the angle each is at. That angle is around the tube
where the circles are `about` the axis, and about the axis where they go around the tube. -/
structure Span where
  /-- This is `none` where the surface reaches its axis. -/
  first : Option Coedge
  last : Option Coedge
  start : Surd × Surd
  stop : Surd × Surd
  about : Bool

/-- The bands that make up the face `f` on a torus, where whole circles of one kind bound it. -/
def ringSpans (f : Face) : Res (List Span) := do
  let .torus c a R r := f.surf | throw "a ring is wanted"
  let all := f.loops.flatten
  let len ← rootOf "a torus's axis" (a.dot a)
  if all.any fun e => e.edge.ends.isSome then
    refuse .unsupported "a torus's face with corners is not measured" [.surf f.surf]
  let go := fun (e : Coedge) => (e.fwd = f.out)   -- as seen from outside the torus
  let tip ← if (R - r).sign > 0 then pure none else do
    let co := -(R / r)
    let si ← rootOf "where a torus meets its axis" (1 - co * co)
    pure (some ((co, -si), (co, si)))
  -- Each band runs from a circle with the face on its left to the next one facing the other way.
  let next := fun (about : Bool) (l : List ((Surd × Surd) × Bool)) => do
    let l : List (Option Coedge × (Surd × Surd) × Bool) := (all.map some).zip l
    -- An apple or lemon torus goes from the axis around to the axis.
    -- Where it does is an angle around the tube, so this is not for circles that go around the tube.
    let l : List (Option Coedge × (Surd × Surd) × Bool) := match tip, about with
      | none, _ | _, false => l
      | some (bottom, top), true =>
        let l := sortBy (fun (x y : Option Coedge × (Surd × Surd) × Bool) => turnLt (turnFrom bottom x.2.1) (turnFrom bottom y.2.1)) l
        let l := if (l.head?.map (·.2.2)).getD false then l else (none, bottom, true) :: l
        if (l.getLast?.map (·.2.2)).getD true then l ++ [(none, top, false)] else l
    let stops := l.filter (!·.2.2)
    let spans ← (l.filter (·.2.2)).mapM fun (e, s, _) =>
      -- A stop at exactly the start angle is a full turn away.
      let sooner := fun (x y : Surd × Surd) => let round := fun (z : Surd × Surd) => z.2.isZero && z.1.sign > 0
        !round x && (round y || turnLt x y)
      match sortBy (fun x y => sooner (turnFrom s x.2.1) (turnFrom s y.2.1)) stops with
      | (g, t, _) :: _ => (.ok ⟨e, g, s, t, about⟩ : Res Span)
      | [] => refuse .unclosed "a torus's face open round" [.surf f.surf]
    -- Every circle ends one band or starts one.
    if spans.length ≠ stops.length || (spans.map (·.stop)).eraseDups.length ≠ spans.length then
      refuse .unclosed "a torus's face open round" [.surf f.surf]
    return spans
  if all.all fun e => (match e.edge.curve with | .circle _ b .. => a.parallel b | _ => false) then
    -- The circles go about the axis, each at an angle around the tube.
    next true (← all.mapM fun (e : Coedge) => do
      match e.edge.curve with
      | .circle _ b _ _ r2 =>
        let rho ← rootOf "a torus's circle" r2
        return ((((rho - R) / r, height c a len e.edge.curve / r) : Surd × Surd),
          decide (go e = decide ((a.dot b).sign > 0)))
      | _ => throw "a line on a torus")
  else if all.all fun e => (match e.edge.curve with | .circle _ b .. => (a.dot b).isZero | _ => false) then
    -- The circles go around the tube, each at an angle about the axis. Where the tube goes past the axis, none is whole.
    if (R - r).sign < 0 then refuse .unsupported "a whole circle round the tube of a torus that crosses its axis" [.surf f.surf]
    let first := match all with
      | e :: _ => (match e.edge.curve with | .circle o .. => o - c | _ => a)
      | [] => a
    let side := a.cross first
    next false (all.map fun (e : Coedge) =>
      match e.edge.curve with
      | .circle o b .. =>
        let w := o - c
        let at_ : Surd × Surd := (w.dot first / (R * R), w.dot side / (R * R * len))
        -- Up the outside of the tube, the circle's own axis points against the direction around.
        (at_, decide (go e = decide ((b.dot (a.cross w)).sign > 0)))
      | _ => ((1, 0), true))
  else refuse .unsupported "a torus's face between circles of two kinds is not measured" [.surf f.surf]

/-- `overWhole what whole sum` reduces `sum`, an area known only up to a multiple of the whole surface's area `whole`,
to at least zero and less than the whole. It also gives how many times the whole was subtracted. Where the enclosure of
`sum` holds more than one multiple of the whole, it does not tell how many times, and the face is refused. So it is where
an area is not well formed (`Val.fits`), or the whole is not told from nothing. -/
def overWhole (what : String) (whole sum : Val) : Res (Val × Int) := do
  let v := sum.enclose
  let w := whole.enclose
  let less := fun (k : Int) => sum - Val.ofSurd (Surd.ofRat k) * whole
  let k := (v.lo / (if v.lo < 0 then w.lo else w.hi)).floor
  let more := (v.hi / (if v.hi < 0 then w.hi else w.lo)).floor
  if !whole.fits || !sum.fits || w.lo ≤ 0 || more > k + 1 then
    refuse .undecided s!"how much of {what} a face covers is not told"
  -- When the sum is too close to a multiple of the whole to decide, we use the remainder over it.
  let over : Iv := if k = more then Iv.ofRat (-1) else (less more).enclose
  if over.hasZero then refuse .undecided s!"a face on {what} too near nothing or the whole of it"
  let k := if over.lo > 0 then more else k
  return (less k, k)

/-- The integrals of `r (R + r cos v)` and `r (r + R cos v) (R + r cos v)` up to an angle `v`, which comes together with
its cosine and sine `at_`. -/
def ringTo (R r : Surd) (v : Val) (at_ : Surd × Surd) : Val × Val :=
  (Val.ofSurd (R * r) * v + Val.ofSurd (r * r * at_.2),
    Val.ofSurd (Surd.ofRat (3 / 2) * R * r * r) * v + Val.ofSurd (r * ((R * R + r * r) * at_.2 + R * r * at_.2 * at_.1 / 2)))

/-- The area of the torus face `f` with vertices, the integral of `(x - c) · n` over it taken as facing outward, and
its number of parts. Let `u` be the angle about the axis and `v` the angle around the tube, increasing up its outside.
Then these are integrals over `du dv`, so by **Green's theorem** they are integrals of the two `ringTo` terms over
`-du` around the edges. The angle `v` runs from `-tip` to `tip`. Where the torus reaches its axis, this goes up to the
axis. Otherwise it goes all the way around, and each extra turn of `v` at a loop adds one whole torus's worth to the
integrals. -/
def ringPatch (f : Face) (c a : P3) (len R r : Surd) : Res (Val × Val × Int) := do
  let split := (R - r).sign > 0
  let tip : Surd × Surd ← if split then pure (-1, 0) else
    pure (-(R / r), ← rootOf "where a torus meets its axis" (1 - R * R / (r * r)))
  let add := fun (x y : Val × Val) => (x.1 + y.1, x.2 + y.2)
  let by_ := fun (t : Val) (x : Val × Val) => (t * x.1, t * x.2)
  let loops ← f.loops.mapM fun l => do
    -- Along each edge, and about the axis at a vertex on it, we take the angle turned, and the angle around the tube if
    -- it is about the axis.
    let steps ← (l.zip (l.drop 1 ++ l.take 1)).mapM fun (e, next) => do
      let some (m, u, w) := e.edge.curve.frame? | throw "a line on a torus"
      let b := u.cross w
      let o := m - c
      if a.parallel b then
        let rho ← rootOf "a torus's circle" (u.dot u)
        return [(some ((rho - R) / r, a.dot o / (len * r)), turnAbout a e)]
      else if !((a.dot b).isZero && (a.dot o).isZero && (o.dot o - R * R).isZero) then
        refuse .unsupported "a torus's face with an edge that runs aslant on it is not measured" [.surf f.surf]
      -- With its centre circle past the axis, a lemon's arc is across the axis from the centre `m`.
      let up := ((R * b.dot (a.cross o)).sign < 0) = e.fwd
      let along := (none, if up = e.fwd then e.sweep else -e.sweep)
      let some (_, p) := e.ends | return [along]
      let some (m, _) := next.edge.curve.frame? | throw "a line on a torus"
      if !((p - c).cross a).isZero then return [along]
      -- Seen from outside, the face is on the left. It lies below the edge there, and above one at the bottom.
      let on := fun (x y : P3) => Coedge.angle (1, 0) (x.dot y / (R * R), (a.cross x).dot y / (R * R * len))
      return [along, (some (tip.1, if up then tip.2 else -tip.2), if up = f.out then -(on (m - c) o) else on o (m - c))]
    let steps := steps.flatten
    let some i := steps.findIdx? (·.1.isSome)
      | refuse .unsupported "a torus's face with corners and no edge about its axis" [.surf f.surf]
    if !(Val.sum (steps.filterMap fun (at_, t) => if at_.isNone then some t else none)).isZero then
      refuse .unsupported "a torus's face with corners that runs round its tube is not measured" [.surf f.surf]
    let start := (steps[i]?.bind (·.1)).getD tip
    let (_, sums) := (steps.drop i ++ steps.take i).foldl (init := (signed (start.2.sign ≥ 0) (Val.acos start.1), ((0, 0) : Val × Val)))
      fun (v, sums) (at_, t) => match at_ with
        | none => (v + t, sums)
        | some at_ => (v, add sums (by_ (-t) (ringTo R r v at_)))
    let about := Val.sum (steps.filterMap fun (at_, t) => at_.map fun _ => t)
    if !([0, 2 * Val.pi, -(2 * Val.pi)].any fun t => (about - t).isZero) then
      refuse .unclosed "a loop on a torus does not close" [.surf f.surf]
    return (sums, about)
  -- A loop that does not wind around the axis is a hole, or the whole boundary of a part.
  let turns ← loops.mapM fun l => signOf "whether a loop on a torus winds about its axis" l.2
  let (flat, round) := (loops.zip turns).partition (·.2 = 0)
  let (flat, round) := (flat.map (·.1), round.map (·.1))
  let own ← flat.filterM fun l => do return (← signOf "which way a loop on a torus runs" (signed f.out l.1.1)) > 0
  let net := Val.sum (round.map (·.2))
  -- Whatever winds around it, with no other way to close, runs on to the axis.
  let closing := fun (net : Val) => do
    if net.isZero then return ((0, 0) : Val × Val)
    if split then refuse .unclosed "a torus's face open round" [.surf f.surf]
    let top := ((← signOf "which way a torus's face winds about its axis" net) > 0) = f.out
    return by_ net (ringTo R r (signed top (Val.acos tip.1)) (tip.1, if top then tip.2 else -tip.2))
  let (area, about) := loops.foldl (fun x l => add x l.1) (← closing net)
  let whole := by_ (4 * Val.pi) (ringTo R r (Val.acos tip.1) tip)
  let (area, k) ← overWhole "a ring" whole.1 (signed f.out area)
  -- A torus that reaches its axis is a sphere bent out of shape, so what its loops bound adds up to the face and a whole
  -- torus less for each part than it has loops.
  -- On one that does not reach it, each loop in `own` bounds a part, and each two that wind about the axis do. Where none
  -- winds, what is around all the holes is a part too, if it is there: what the loops bound is then a whole torus short.
  let count ← if split then pure (own.length + round.length / 2 + (if round.isEmpty && k = -1 then 1 else 0) : Int) else do
    let each ← loops.mapM fun (sums, turn) => do
      return (← overWhole "a ring" whole.1 (signed f.out ((← closing turn).1 + sums.1))).1
    pure ((loops.length : Int) - (← overWhole "a ring" whole.1 (Val.sum each)).2)
  return (area, signed f.out about - Val.ofSurd (Surd.ofRat k) * whole.2, count)

/-- Whether all the edges of `f` lie in one plane through `c`, with the face on only one side of each. For a surface
that is its own image through `c`, the face is then the half on one side of that plane, and the other half is its
image. An edge with the face on both sides, as where another surface only touches it, is a slit and separates
nothing. -/
def halved (f : Face) (c : P3) : Bool :=
  let all := f.loops.flatten
  all.all (fun e => (all.filter fun d => { d with fwd := e.fwd }.is e).length = 1) && match all.mapM (fun e => match e.edge.curve with
    | .beside c u w _ => some (c, u, w)
    | g => g.frame?) with
  | some l@((_, u, w) :: _) => let n := u.cross w; l.all fun (o, u, w) => n.parallel (u.cross w) && (n.dot (o - c)).isZero
  | _ => false

/-- `sideArea high off near t` is, for a saddle equally steep in both directions and scaled to height `high` above its
centre, the area over the triangle from the point below the centre, through the foot of a side at signed distance `off`
from it, to the point at `t` along that side. It is `∫₀ᵗ off (far³ - high³) / (off² + t²)`, with `far² = near² + t²` and
`near² = high² + off²` (`edgeArea_deriv`, `sideArea_spec`). -/
def sideArea (high off near t : Surd) : Res Val := do
  let signOf := fun (x : Surd) => Surd.ofRat x.sign
  if off.isZero || t.isZero then return (0 : Val)
  let far ← rootOf "a saddle's corner" (near * near + t * t)
  let round := Val.acos ((off * off * far + high * t * t) / ((off * off + t * t) * near))
  return Val.ofSurd (off * t * far / 2) + Val.ofSurd (off * signOf t * (near * near / 2 + high * high)) * Val.acosh (far / near) -
    Val.ofSurd (signOf t * signOf off * high * high * high) * round

/-- A line in the saddle's parameter plane lifts to a ruling or a parabola with its
quadratic term along `w`. -/
private def straightOn (w : P3) : Curve → Bool
  | .line .. => true
  | .bow _ _ d false => d.parallel w
  | _ => false

/-- The oriented integral of `(p - c) · n dA` over a saddle is `-det ∫∫ x y dx dy` in its
parameters. By Green's theorem each edge contributes `∫ x² y / 2 dy` to the double integral. -/
private def saddleAbout (f : Face) (c u v w : P3) : Res Val := do
  let place := fun (p : P3) => let (x, y, _) := Surf.shares u v w p; (x, y)
  let edges ← f.loops.flatten.mapM fun e => do
    let some (p, q) := e.ends | refuse .unsupported "a saddle's edge with no ends" [.surf f.surf]
    let ((x, y), (z, t)) := (place (p - c), place (q - c))
    if straightOn w e.edge.curve then
      -- Along the segment the integrand is cubic. Simpson's rule is exact.
      let middle := (x + z) * (x + z) * (y + t) / 2
      return Val.ofSurd ((t - y) * (x * x * y + middle + z * z * t) / 12)
    let unsupported : Res Val := refuse .unsupported "a saddle's edge with an unsupported projection"
      [.surf f.surf, .point p, .point q]
    let .bow o d g true := e.edge.curve | return ← unsupported
    -- A plane cuts out (x - m) (y - n) = k. With r = x - m the integrand is
    -- -k/2 times (r + m)² (n + k/r) / r² dr. The ends lie on the same branch.
    let (m, n) := place (o - c)
    let ((a, b), (h, i)) := (place d, place g)
    let k := a * i + b * h
    let (r, s) := (x - m, z - m)
    unless (a * h).isZero && (b * i).isZero && !k.isZero && (r * s).sign > 0 do return ← unsupported
    let flat := fun (r : Surd) => n * r - (2 * m * k + m * m * n) / r - m * m * k / (2 * r * r)
    return Val.ofSurd (-k / 2) * (Val.ofSurd (flat s - flat r) + Val.ofSurd (k + 2 * m * n) * Val.log (s / r))
  return Val.ofSurd (-((u.cross v).dot w)) * Val.sum edges

/-- The area of the saddle's face `f` with straight sides in its parameter plane, and the integral of `(x - c) · n dA` over it. At
parameters `x` and `y`, `n dA` is `u × v + x u × w - y v × w`, which moves over a plane as they vary. The area is the
integral of the distance from the centre over the matching region of that plane. We compute it one side at a time, each
with its point nearest the centre. -/
def ruled (f : Face) (c u v w : P3) : Res (Val × Val) := do
  let det := (u.cross v).dot w
  let signOf := fun (x : Surd) => Surd.ofRat x.sign
  let up ← rootOf "a saddle's way up" (w.dot w)
  let high := det.abs / up
  let foot := w.smul (det / w.dot w)
  let edges ← f.loops.flatten.mapM fun e => do
    unless straightOn w e.edge.curve do
      refuse .unsupported "the area of a saddle with a curved edge in its parameter plane is not measured" [.surf f.surf]
    let some (p, q) := e.ends | refuse .unsupported "a saddle's edge with no ends" [.surf f.surf]
    let place := fun (p : P3) => let (x, y, _) := Surf.shares u v w (p - c); (x, y)
    let normal := fun ((x, y) : Surd × Surd) => u.cross v + (u.cross w).smul x - (v.cross w).smul y
    let (a, b) := (place p, place q)
    let (p, q) := (normal a - foot, normal b - foot)
    let way := q - p
    let len ← rootOf "a saddle's edge" (way.dot way)
    -- How far the side is from the point nearest the centre, signed by whether that point is on its left, and how far
    -- along the side its ends are.
    let off := -(w.dot (p.cross way)) / (up * len) * signOf det
    let near ← rootOf "a saddle's edge" (high * high + off * off)
    let upTo := fun (p : P3) => sideArea high off near (p.dot way / len)
    return (← upTo q) - (← upTo p)
  let third := Surd.ofRat (1 / 3)
  -- Reversing the face reverses the traversal. Only the unsigned area needs a second change of sign.
  return (signed f.out (Val.ofSurd (third / (det * up)) * Val.sum edges), ← saddleAbout f c u v w)

/-- Whether a point on a hyperboloid of two sheets lies above its middle. The sign of
`q + 2 s h` is constant along each loop, since the section there cannot pass through the gap. -/
def upperSheet (c a : P3) (q s : Surd) (l : List Coedge) : Bool :=
  l.head?.any fun e =>
    let p := e.edge.curve.point ((e.edge.ends.map (·.1)).getD (.turn 1 0))
    (q * a.dot a + 2 * s * a.dot (p - c)).sign > 0

/-- Split a face that spans both sheets of a hyperboloid. -/
def sheets? (f : Face) : Option (Face × Face) := do
  let .quad c a p q s := f.surf | none
  guard (s.sign > 0 && (q * q - 4 * p * s).sign > 0)
  let (above, below) := f.loops.partition (upperSheet c a q s)
  guard (!above.isEmpty && !below.isEmpty)
  return ({ f with loops := above }, { f with loops := below })

/-- Each sheet of a hyperboloid of two sheets is a graph over the plane normal to its axis.
The gradient on the upper sheet points down that axis and on the lower one up it. -/
def sheetNormal? (f : Face) : Option P3 := do
  let .quad c a p q s := f.surf | none
  guard (s.sign > 0 && (q * q - 4 * p * s).sign > 0)
  return if upperSheet c a q s (← f.loops.head?) then -a else a

/-- The signed area of each loop projected along `n`, scaled by its length. When the face is a graph
and its own normal points along `n`, the outer loops have positive area and the holes negative area. -/
def projectedLoops (f : Face) (n : P3) : Res (List (List Coedge × Val × Bool)) :=
  f.loops.mapM fun l => do
    let size := signed f.out ((← loopMoment l).dot (V3.of n))
    let sign ← signOf "which way a projected loop runs" size
    if sign = 0 then refuse .unsupported "a loop with no projected area" [.surf f.surf]
    return (l, size, decide (sign > 0))

/-- What a loop on a quadric of revolution bounds, seen from outside the solid, where the face is on the loop's left. -/
structure Bound where
  /-- Its edges about the axis, each with its height and the angle it turns. -/
  rims : List (Surd × Val)
  /-- The angle the loop turns about the axis, and that angle's sign. -/
  turn : Val
  way : Int
  /-- The integral over what it bounds of `dh dθ`, less what the vertices add to it. -/
  own : Val
  /-- What it bounds holds this much of a revolution about the upper vertex, and about the lower one. -/
  caps : Val × Val := (0, 0)

/-- Whether the coedge `e` of a circle or an ellipse goes through the point `p` between its ends. -/
private def goesThrough (e : Coedge) (p : P3) : Bool :=
  match e.edge.curve.at? p, e.edge.ends with
  | some _, none => true
  | some (.turn x y), some (.turn c s, .turn c' s') =>
    let at_ := turnFrom (c, s) (x, y)
    !(at_.2.isZero && at_.1.sign > 0) && turnLt at_ (turnFrom (c, s) (c', s'))
  | _, _ => false

/-- The angles about the upper vertex of a spheroid, at the height `high`, and about the lower, at `low`, that the loop `l`
has on its left. What a loop bounds holds all of a vertex or none of it, unless the loop passes through it. The loop turns
about the axis by the first angle less the second. -/
private def spheroidCaps (f : Face) (c a : P3) (low high : Surd) (l : List Coedge) (x : Bound) : Res (Val × Val) := do
  let all := 2 * Val.pi
  -- The angles at one vertex that the loop makes there, where it has a corner and where it goes straight through.
  let at_ := fun (h : Surd) (n : P3) => do
    let p := c + a.smul h
    let corners ← (l.zip (l.drop 1 ++ l.take 1)).filterMapM fun (e, next) => do
      let (some (_, q), some (_, i), some (o, _)) := (e.ends, e.ways, next.ways) | return none
      if q != p then return none
      let size ← rootOf "a corner on a spheroid" (i.dot i * o.dot o)
      let turn : Turn := (-(o.dot i) / size, n.dot (i.cross o) / (size * (← rootOf "a quadric's axis" (a.dot a))))
      if turn.2.isZero && turn.1.sign > 0 then refuse .unsupported "a slit from a spheroid's vertex is not measured" [.surf f.surf]
      return some (Coedge.angle (1, 0) turn)
    return corners ++ (l.filter (goesThrough · p)).map fun _ => Val.pi
  let up := if f.out then a else -a
  let (top, bottom) := (← at_ high up, ← at_ low (-up))
  if !top.isEmpty && !bottom.isEmpty then return (Val.sum top, Val.sum top - x.turn)
  if x.way = 0 then
    return if (← signOf "which way a loop on a spheroid runs" x.own) > 0 then (0, 0) else (all, all)
  return if x.way > 0 then (if bottom.isEmpty then (x.turn, 0) else (all, all - x.turn))
    else if top.isEmpty then (0, -x.turn) else (all + x.turn, all)

/-- The area, signed integral about `c` and number of parts on a quadric of revolution. Its two sheets or two
vertices, where it has them, close independently, even where the face turns about the axis by nothing in total. -/
private def quadricParts (f : Face) (c a : P3) (p q s : Surd) : Res (Option Val × Val × Int) := do
  let all := f.loops.flatten
  -- Per radian around, `(x - c) · n dA = (ρ² - h ρρ') dh`, with `ρ²` a quadratic in `h`.
  let a2 := a.dot a
  let len ← rootOf "a quadric's axis" a2
  -- An edge in a plane through the axis does not turn about it, so by Green's theorem in the height and the angle it
  -- contributes nothing.
  let flat := fun (o n : P3) => (n.dot a).isZero && (n.dot (o - c)).isZero
  let meridian := fun (g : Curve) => match g with
    | .line p v => ((a.cross v).dot (p - c)).isZero
    | .bow o u w _ => flat o (u.cross w)
    | g => (g.frame?.map fun (o, u, w) => flat o (u.cross w)).getD false
  let bounds ← f.loops.mapM fun l => do
    let rims ← (l.filter (!meridian ·.edge.curve)).mapM fun e => match e.edge.curve with
      | .circle o b .. => if a.parallel b && ((o - c).cross a).isZero then .ok (a.dot (o - c) / a2, turnAbout a e)
        else refuse .unsupported "a quadric's face with a circle aslant on it is not measured" [.surf f.surf]
      | _ => refuse .unsupported "a quadric's face with an edge aslant on it is not measured" [.surf f.surf]
    let turn := signed f.out (Val.sum (rims.map (·.2)))
    -- A loop turns a whole number of revolutions about the axis unless it reaches the axis.
    let reaches := l.any fun e => e.ends.any fun (p, _) => ((p - c).cross a).isZero
    let what := "whether a quadric's face winds about its axis"
    let way ← if turn.terms.isEmpty then pure 0 else if reaches then signOf what turn
      else do if ← windsOf what turn then signOf what turn else pure 0
    return ({ rims, turn, way, own := signed f.out (-(Val.sum (rims.map fun (h, t) => Val.ofSurd h * t))) } : Bound)
  if !all.isEmpty && bounds.all (·.rims.isEmpty) then refuse .unsupported "a quadric's face between its own sections alone is not measured" [.surf f.surf]
  -- The surface reaches its axis at the two heights `low` and `high`, unless it goes round it all along.
  let gap := q * q - 4 * p * s
  let tube := !s.isZero && gap.sign < 0
  let (low, high) ← do
    if s.isZero then pure (-(p / q), -(p / q)) else
      if tube then pure (0, 0) else
        let root ← rootOf "a quadric's vertex" gap
        let x := (-q - root) / (2 * s); let y := (-q + root) / (2 * s)
        pure (if (x - y).sign < 0 then (x, y) else (y, x))
  -- How much of a revolution the face holds about each vertex, negative where the vertex is below the face, and how many
  -- parts it has.
  let (ends, count) ← if all.isEmpty then pure ([(high, 2 * Val.pi), (low, -(2 * Val.pi))], 1)
    else if tube then do pure ([], ← strips f (bounds.map fun x => (x.way, x.own)))
    else if s.sign < 0 then do
      let bounds ← (f.loops.zip bounds).mapM fun (l, x) => do return { x with caps := ← spheroidCaps f c a low high l x }
      -- What the loops bound adds up to the face and some whole spheroids, one less for each part than it has loops.
      let whole := Val.ofSurd (2 * (high - low)) * Val.pi
      let (_, k) ← overWhole "a spheroid" whole (Val.sum (bounds.map fun x => x.own + Val.ofSurd high * x.caps.1 - Val.ofSurd low * x.caps.2))
      let over := Val.ofSurd (Surd.ofRat (2 * k)) * Val.pi
      pure ([(high, Val.sum (bounds.map (·.caps.1)) - over), (low, over - Val.sum (bounds.map (·.caps.2)))], (bounds.length : Int) - k)
    else do
      -- Seen along the axis, each sheet lies flat, so as on a plane each part has one loop around it.
      let sides ← (f.loops.zip bounds).mapM fun (l, x) => do
        let some (h, _) := x.rims.head? | refuse .unsupported "a quadric's face between its own sections alone is not measured" [.surf f.surf]
        let up := decide ((q + 2 * s * h).sign > 0)
        return (up, x.turn, decide ((← signOf "which way a loop on a quadric runs" (signed (f.out != up) ((← loopMoment l).dot (V3.of a)))) > 0))
      let turned := fun (up : Bool) => Val.sum ((sides.filter (·.1 == up)).map (·.2.1))
      pure ([(high, turned true), (low, turned false)], (sides.filter (·.2.2)).length)
  -- `over up` is the integral over the face of a quantity whose integral up to a height, per radian around, is `up`.
  let over := fun (up : Surd → Res Val) => do
    let edges ← (bounds.flatMap (·.rims)).mapM fun (h, t) => do return (← up h) * t
    let ends ← (ends.filter (!·.2.terms.isEmpty)).mapM fun (h, t) => do return t * (← up h)
    return -(Val.sum edges) + signed f.out (Val.sum ends)
  -- This is `∫ p + q h + s h² - h (q / 2 + s h) dh`.
  let about ← over fun h => .ok (Val.ofSurd (p * h + q * h * h / 4))
  -- The integrand `ρ √(a² + ρ'²) dh` is the square root of a quadratic in `h`.
  let area := over (rootSum (s * (a2 + s)) (q * (a2 + s)) (a2 * p + q * q / 4))
  return (area.toOption.map (signed f.out), Val.ofSurd len * about, count)

def measure (f : Face) : Res Part := do
  -- A face with an edge round a torus's tube is bounded by a curve of the fourth degree, which nothing here measures.
  if f.loops.any (·.any (·.edge.curve matches .tubed ..)) then
    refuse .unsupported s!"a {f.surf.kind}'s face with a crossing for an edge is not measured" [.surf f.surf]
  let crossings ← f.loops.mapM runs
  let traced := crossings.flatMap (·.2)
  if !traced.isEmpty && !(f.surf matches .cyl .. | .cone .. | .sphere .. | .saddle ..) then
    refuse .unsupported s!"a {f.surf.kind}'s face with a crossing for an edge is not measured" [.surf f.surf]
  let all := crossings.flatMap (·.1)
  -- The total turn of a loop's edges about an axis, which is zero or a full turn, determines whether the loop winds
  -- around it.
  let vs ← f.loops.mapM loopMoment
  let vector : V3 Val := ⟨Val.sum (vs.map (·.x)), Val.sum (vs.map (·.y)), Val.sum (vs.map (·.z))⟩
  match f.surf with
  | .plane n d =>
    let len ← rootOf "a plane's normal" (n.dot n)
    let up := fun (v : V3 Val) => signed f.out (v.dot (V3.of (n.smul len.inv)))
    let outer ← f.loops.filterM fun l => do
      let v ← l.mapM Coedge.moment
      return (← signOf "which way a loop on a plane runs" (Val.sum (v.map up))) > 0
    return ⟨vector, up vector, 0, n.smul (d / n.dot n), outer.length⟩
  | .cyl c a r2 =>
    let r ← rootOf "a cylinder's radius" r2
    let len ← rootOf "a cylinder's axis" (a.dot a)
    let runs ← crossings.mapM fun (_, l) => l.mapM fun x => return (← x.about f.surf).2
    let own := (crossings.zip runs).map fun ((l, _), own) =>
      signed f.out (-(Val.ofSurd r * (Val.sum (l.map (heightTurn c a len)) + Val.sum (own.map (·.plain)))))
    let area := Val.sum own
    let round ← (crossings.zip runs).mapM fun ((l, _), own) =>
      wayOf "whether a loop on a cylinder winds about its axis" (Val.sum (l.map (turnAbout a) ++ own.map (·.turn)))
    return ⟨vector, area, signed f.out (r * area), c, ← strips f (round.zip own)⟩
  | .cone c a k2 =>
    -- Its normal is tilted back by the same angle everywhere, so the vector area gives the area.
    let sin ← rootOf "a cone's angle" (k2 / (1 + k2) * a.dot a)
    let area := signed f.out (-(vector.dot (V3.of (a.smul sin.inv))))
    return ⟨vector, area, 0, c, bands (← f.loops.mapM (goesRound c a)) true⟩
  | .quad c a p q s =>
    let (area, about, parts) ← quadricParts f c a p q s
    return ⟨vector, area, about, c, parts⟩
  | .tube c u w =>
    let a := u.cross w
    let len ← rootOf "an elliptic cylinder's axis" (a.dot a)
    -- The integrand `(x - c) · n dA` is `|u × w|` per radian and per unit length.
    let area := do return signed f.out (-(Val.sum (← all.mapM (heightAlong c u w))))
    let loops ← f.loops.mapM fun l => do
      return (← windingOf a l, signed f.out (-(Val.ofSurd len * Val.sum (l.map (heightTurn c a len)))))
    return ⟨vector, area.toOption, signed f.out (Val.sum (loops.map (·.2))), c, ← strips f loops⟩
  | .trough c u w =>
    let a := u.cross w
    let len ← rootOf "a parabolic cylinder's axis" (a.dot a)
    -- The integrand `(x - c) · n dA` is `t² |u × w|` per unit length of the axis.
    let loops ← f.loops.mapM fun l => do
      let l ← l.mapM (heightOver c u w)
      return (signed f.out (-(Val.sum (l.map (·.1)))), -(len * (l.map (·.2)).foldl (· + ·) 0))
    return ⟨vector, some (Val.sum (loops.map (·.1))), Val.sum (loops.map fun l => Val.ofSurd l.2), c,
      (← loops.filterM fun l => do return (← signOf "which way a loop on a parabolic cylinder runs" l.1) > 0).length⟩
  | .wall c v w _ =>
    let loops ← f.loops.mapM (·.mapM (heightCubed c v w))
    let sum := fun (l : List Surd) => l.foldl (· + ·) 0
    let plain := loops.map fun l => sum (l.map (·.1))
    let way := Surd.ofRat (sum plain).sign
    let area := (loops.flatten.mapM fun ((_, _, x) : Surd × Surd × Option Surd) => x).map fun l => Val.ofSurd (way * sum l)
    return ⟨vector, area, Val.ofSurd (-(sum (loops.flatten.map (·.2.1)))), c, (plain.filter fun x => (way * x).sign > 0).length⟩
  | .horn c u w m =>
    -- An edge with the apex on its left runs in the base's direction around, if the apex is below it.
    let way : Surd := if ((u.cross w).dot m).sign > 0 then 1 else -1
    let own ← f.loops.flatMapM fun l => do
      -- A loop can run through the apex from one side of it to the other, and then bounds a part on each.
      let (above, rest) := l.partition fun e => e.edge.curve.frame?.any fun (o, _, _) => (way * (u.cross w).dot (o - c)).sign > 0
      -- Beyond the apex, the same way about the axis has the apex on the edge's other side.
      [(above, -way), (rest, way)].mapM fun (l, way) => do return signed f.out (Val.ofSurd way * Val.sum (← l.mapM (sliceFrom c u w m)))
    -- No loop on it winds around its axis, since the axis lies on the surface and a loop on it that misses the axis lies
    -- on one side of it. From the apex each part has one loop around it, as on a plane.
    return ⟨vector, some (Val.sum own), 0, c,
      (← own.filterM fun x => do return (← signOf "which way a loop on a leaning cone runs" x) > 0).length⟩
  | .spun c a q =>
    -- From its profile, with `ρ` and the height in true lengths, we take the integrals of `ρ dl` and of
    -- `ρ (ρ dh - h dρ)`, all the way around.
    let len ← rootOf "a turned conic's axis" (a.dot a)
    let (g, inward) ← Surf.profile (vec 0 0 0) (vec 0 0 len) q (vec 1 0 0)
    let out := f.out != inward
    let rims ← all.mapM fun e => do
      let (.circle o b _ _ r2, none) := ((e.edge.curve, e.edge.ends) : Curve × _) | refuse .unsupported "a turned conic's face with corners is not measured" [.surf f.surf]
      -- We also note whether the face continues from it in the direction in which the profile runs.
      return ((vec (← rootOf "a turned conic's circle" r2) 0 (a.dot (o - c) / len) : P3), decide ((e.fwd = out) = decide ((a.dot b).sign > 0)))
    let times := fun (k : Surd) (v : Res Val) => if k.isZero then (.ok 0 : Res Val) else v.map (Val.ofSurd k * ·)
    -- Where the conic crosses the axis, a face on it can close over the axis, and its part past the axis is not on it.
    let reaches : Refusal := ⟨.unsupported, "a turned conic's face that reaches its axis is not measured", [.surf f.surf]⟩
    let open_ : Refusal :=
      if q.crossesAxis then reaches else ⟨.unclosed, "a turned conic's face open round", [.surf f.surf]⟩
    let parts : List (Val × Val) ← match g with
      | .ellipse m u w =>
        let turn := fun (p : P3) => (((p - m).dot u / u.dot u, (p - m).dot w / w.dot w) : Turn)
        let stops := (rims.filter (!·.2)).map fun x => turn x.1
        let starts := (rims.filter (·.2)).map fun x => turn x.1
        if starts.length ≠ stops.length then throwThe Refusal open_
        if starts.isEmpty && q.crossesAxis then throwThe Refusal reaches
        -- Where nothing bounds it, the face goes all the way around.
        let ways ← if starts.isEmpty then pure [((1, 0), (-1, 0)), ((-1, 0), (1, 0))] else starts.mapM fun s => do
          let t :: _ := sortBy (fun x y => turnLt (turnFrom s x) (turnFrom s y)) stops | throwThe Refusal open_
          -- The profile is nearest the axis, and past it if it crosses it, a half turn from `(u.x, w.x)`.
          let near : Turn := (-u.x, -w.x)
          if q.crossesAxis && near != s && turnLt (turnFrom s near) (turnFrom s t) then throwThe Refusal reaches
          return ((s, t) : Turn × Turn)
        ways.mapM fun (s, t) => do
          let way := fun (k : Weight) (sine : Bool) => swept (w.dot w - u.dot u) 0 (u.dot u) k sine 4 s t
          let area := (← times m.x (way .one false)) + (← times u.x (way .cos false)) + (← times w.x (way .one true))
          let on := fun (f : Surd → Surd → Surd) => f t.1 t.2 - f s.1 s.2
          let x := fun (c s : Surd) => u.x * c + w.x * s; let z := fun (c s : Surd) => u.z * c + w.z * s
          let j := u.x * w.z - w.x * u.z
          let half := Surd.ofRat (1 / 2)
          return (area, Val.ofSurd (m.x * m.x * on z - m.x * m.z * on x + m.x * half * on (fun c s => x c s * z c s) -
            m.z * half * on (fun c s => x c s * x c s) + j * on fun c s => u.x * s - w.x * c) + Val.ofSurd (3 * half * m.x * j) * Coedge.angle s t)
      | .bow m u w _ =>
        let at_ := fun (p : P3) => (p - m).dot u / u.dot u
        (Brep.byTwos (sortBy (fun (x y : Surd × Bool) => x.1.lt y.1) (rims.map fun (p, b) => (at_ p, b)))).mapM fun l => do
          let [(s, true), (t, false)] := l | throwThe Refusal open_
          -- Its distance from the axis, `m.x + τ u.x + τ² w.x`, is least between the rims where it is below zero.
          let low := -(u.x / (2 * w.x))
          if w.x.sign > 0 && (s.lt low && low.lt t) && (m.x * 4 * w.x - u.x * u.x).sign < 0 then throwThe Refusal reaches
          let (A, C) := (4 * w.dot w, u.dot u)
          let rec sum : List Surd → List Surd → List Surd
            | x :: l, y :: m => (x + y) :: sum l m
            | [], m => m
            | l, [] => l
          let mul := fun (p q : List Surd) => p.foldr (fun x acc => sum (q.map (x * ·)) (0 :: acc)) []
          let (x, z) := ([m.x, u.x, w.x], [m.z, u.z, w.z])
          let flow := mul x (sum (mul x [u.z, 2 * w.z]) ((mul z [u.x, 2 * w.x]).map (-·)))
          let upTo := fun (t : Surd) => do
            let s0 ← rootSum A 0 C t
            let R := A * t * t + C
            let R3 := R * (← rootOf "a parabola's length" R)
            let area := Val.ofSurd m.x * s0 + Val.ofSurd (u.x * R3 / (3 * A)) + Val.ofSurd (w.x / (4 * A)) * (Val.ofSurd (t * R3) - Val.ofSurd C * s0)
            return ((area, (flow.zipIdx.foldr (fun (k, i) acc => (acc + k * Surd.ofRat (1 / (i + 1))) * t) 0)) : Val × Surd)
          let (a, b) := (← upTo s, ← upTo t)
          return (b.1 - a.1, Val.ofSurd (b.2 - a.2))
      | _ => throw "a turned conic of another kind"
    let round := fun (l : List Val) => 2 * Val.pi * Val.sum l
    return ⟨vector, some (round (parts.map (·.1))), signed out (round (parts.map (·.2))), c, if rims.isEmpty then 1 else parts.length⟩
  | .lathe c a o g k b =>
    -- From its profile, with `ρ` and the height in true lengths as polynomials in the cubic's `t`, we take the integrals
    -- of `ρ |c'| dt` and of `ρ (ρ h' - h ρ') dt`, all the way around. Each runs from a rim in the direction the face
    -- continues, to the next rim or to where the cubic reaches the axis and the face closes over it.
    let len ← rootOf "a turned cubic's axis" (a.dot a)
    let cube := fun (x : Surd × Surd → Surd) => Poly.trim [x o, b * x k, x g, x k]
    let (rho, high) := (cube (·.1), (cube (·.2)).mul (Poly.const len))
    let det := g.1 * k.2 - g.2 * k.1
    -- Whether the face's outside is to the right of the cubic's direction, which differs on the two sides of the point
    -- where it crosses itself. At a cusp, where `b` and `t` are zero, both sides of it have the outside on the same side.
    let right := fun (t : Surd) => decide ((if (t * t + b).sign < 0 then -1 else 1) * det.sign < 0) == f.out
    let rims ← all.mapM fun e => do
      let (.circle m _ u w r2, none) := ((e.edge.curve, e.edge.ends) : Curve × _) | refuse .unsupported "a turned cubic's face with corners is not measured" [.surf f.surf]
      let some t := Surf.latheAt o g k b (← rootOf "a turned cubic's circle" r2) (a.dot (m - c) / a.dot a)
        | refuse .unsupported "a turned cubic's face from where its cubic crosses itself is not measured" [.surf f.surf]
      -- The face continues from the rim in the cubic's direction when the rim goes around the axis in the direction that
      -- matches the face's outside.
      return (t, some (decide (((if e.fwd then 1 else -1) * (a.dot (u.cross w)).sign > (0 : Int)) == right t)))
    let poles := (sortBy Surd.lt (← solved (rho.degree + 1) rho)).map ((·, (none : Option Bool)))
    let events := sortBy (fun x y => x.1.lt y.1) (rims ++ poles)
    let pieces ← if rims.isEmpty then
        match ((poles.zip (poles.drop 1)).filter fun ((s, _), (t, _)) => (rho.eval ((s + t) / 2)).sign > 0) with
        | [((s, _), (t, _))] => pure [(s, t)]
        | _ => refuse .unsupported "a turned cubic's face with no rim is not measured" [.surf f.surf]
      else do
        if events.head?.any (·.2 == some false) || events.getLast?.any (·.2 == some true) then refuse .unclosed "a turned cubic's face open along it" [.surf f.surf]
        (events.zip (events.drop 1)).filterMapM fun ((s, x), (t, y)) => do
          if x == some true && y == some true || x == some false && y == some false then refuse .unclosed "a turned cubic's face open along it" [.surf f.surf]
          if x == some true || y == some false then return some (s, t)
          -- Between two places on the axis with no rim there, the surface closes. That part of it, if it is there, is a face
          -- of its own (`Brep.latheApart`). Elsewhere the face is on the other side of the rim.
          return none
    let (drho, dhigh) := (rho.deriv, high.deriv)
    let speed := (drho.mul drho).add (dhigh.mul dhigh)
    let parts ← pieces.mapM fun (s, t) => do
      if b.sign < 0 then
        let r ← rootOf "where a cubic crosses itself" (-b)
        if [r, -r].any fun x => s.lt x && x.lt t then refuse .unsupported "a turned cubic's face past where its cubic crosses itself is not measured" [.surf f.surf]
      let about := (rho.mul ((rho.mul dhigh).sub (high.mul drho))).over s t
      -- Its arc length, where the squared speed is a perfect square, from the pieces between the zeros of the speed.
      let area ← match speed.sqrt? with
        | none => pure none
        | some q => do
          let cuts := (← solved (q.degree + 1) q).filter fun x => s.lt x && x.lt t
          let at_ := sortBy (fun x y => x.lt y) (s :: t :: cuts)
          pure (some ((at_.zip (at_.drop 1)).foldl (fun acc (x, y) => let v := (rho.mul q).over x y; acc + (if v.sign < 0 then -v else v)) (0 : Surd)))
      return (area, if right ((s + t) / 2) then about else -about)
    let round := fun (x : Surd) => 2 * Val.pi * Val.ofSurd x
    let area := (parts.mapM fun (x : Option Surd × Surd) => x.1).map fun l => round (l.foldl (· + ·) 0)
    return ⟨vector, area, round (parts.foldl (fun acc (x : Option Surd × Surd) => acc + x.2) 0), c, parts.length⟩
  | .bead c u w a outer =>
    -- We measure a quarter of the ball's round, from the ellipse to the way of its middle. The area comes from how
    -- long each place's parallel is, and the volume from how far that goes along the way out there, all round
    -- `2 A + s L` and up and down.
    let heights := all.filterMap fun e => match e.edge.curve, e.edge.ends with
      | .beside o .., none | .ellipse o .., none => some (a.dot (o - c) / a.dot a)
      | _, _ => none
    let end_ := fun (t : Surd) => (1 - t * t).isZero
    -- Or two quarters, from as far below the ellipse as above it.
    let quarters : Surd ← match heights with
      | [x, y] =>
        if x.isZero && end_ y || y.isZero && end_ x then .ok 1 else if end_ x && (x + y).isZero then .ok 2 else
          refuse .unsupported "a round along an ellipse that is not a quarter of one is not measured" [.surf f.surf]
      | _ => refuse .unsupported "a round along an ellipse that does not end above and below is not measured" [.surf f.surf]
    if all.length ≠ 2 then refuse .unsupported "a round along an ellipse that does not end above and below is not measured" [.surf f.surf]
    let r ← rootOf "a round's radius" (a.dot a)
    let (l, plate) ← besideOf u w 0
    let way : Surd := if outer then 1 else -1
    let q := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
    let area := Val.ofSurd r * (q (1 / 2) * Val.pi * l + Val.ofSurd (way * r) * Val.pi * (Val.pi - 2))
    let about := Val.ofSurd (-r) * (Val.ofSurd (2 * way) * plate + Val.ofSurd r * l * (2 - q (3 / 4) * Val.pi) +
      Val.ofSurd (way * r * r) * Val.pi * (4 - q (3 / 2) * Val.pi))
    return ⟨vector, some (Val.ofSurd quarters * area), signed f.out (Val.ofSurd quarters * about), c, 1⟩
  | .eave c u w a =>
    -- The face lies between two heights. With `d` so far out of its ellipse and `n` the way out there, its places
    -- less `c` go along its own way out by as much as the ellipse's do along `n`, which all round is twice the
    -- ellipse's area, and as long as that is to a radian more.
    let len ← rootOf "a slope's height" (a.dot a)
    let far ← rootOf "an ellipse's half axis" (u.dot u)
    if all.length ≠ 2 then refuse .unsupported "a slope round an ellipse that does not end above and below is not measured" [.surf f.surf]
    let ends ← all.mapM fun e => match e.edge.curve, e.edge.ends with
      | .beside o u' w' _, none | .ellipse o u' w', none =>
        if !(u'.cross w').parallel a then refuse .unsupported "a slope round an ellipse that ends aslant is not measured" [.surf f.surf] else
        .ok (a.dot (o - c) / len, ((a.dot (u'.cross w')).sign > 0) == e.fwd)
      | _, _ => refuse .unsupported "a slope round an ellipse that ends aslant is not measured" [.surf f.surf]
    let (l, plate) ← besideOf u w 0
    let m := far / len
    let over := fun (up : Surd → Val) => -(Val.sum (ends.map fun (h, left) => if left then up h else -(up h)))
    let area := over fun h => Val.ofSurd h * l - Val.ofSurd (m * h * h) * Val.pi
    let steep ← rootOf "a slope's steepness" (1 + m * m)
    return ⟨vector, some (signed f.out (Val.ofSurd steep * area)), over fun h => Val.ofSurd (2 * h) * plate - Val.ofSurd (m * h * h / 2) * l, c,
      ← strips f (ends.map fun (_, left) => (if left then 1 else -1, 0))⟩
  | .plate c u w s =>
    -- We use **Steiner's formula** for a body of zero thickness. A plane through its centre halves it.
    let half := f.halved c
    if !(all.isEmpty || half) then refuse .unsupported "a plate's parallel with an edge that is not about its middle is not measured" [.surf f.surf]
    let share : Surd := if half then Surd.ofRat (1 / 2) else 1
    let (l, _) ← besideOf u w 0
    let plate := Val.ofSurd (← rootOf "an ellipse's area" (u.dot u * w.dot w)) * Val.pi
    let d := s * (← rootOf "an ellipse's half axis" (u.dot u))
    let area := 2 * plate + Val.ofSurd d * Val.pi * l + Val.ofSurd (4 * d * d) * Val.pi
    let volume := Val.ofSurd (2 * d) * plate + Val.ofSurd (d * d / 2) * Val.pi * l + Val.ofSurd (4 * d * d * d / 3) * Val.pi
    return ⟨vector, some (Val.ofSurd share * area), signed f.out (Val.ofSurd (3 * share) * volume), c, 1⟩
  | .husk c u v w long s =>
    if v.isZero then
      -- Between cross-sections perpendicular to it, the face is the same amount longer than its ellipse all along.
      let axis := u.cross w
      let len ← rootOf "an elliptic cylinder's axis" (axis.dot axis)
      let heights ← all.mapM fun e => match e.edge.curve, e.edge.ends with
        | .beside o u' w' _, none =>
          let h := axis.dot (o - c) / len
          .ok (h, ((axis.dot (u'.cross w')).sign > 0) == e.fwd)
        | _, _ => refuse .unsupported "a face on an elliptic cylinder's parallel that ends aslant is not measured" [.surf f.surf]
      let high := Val.ofSurd (-(heights.foldl (fun x (h, left) => if left then x + h else x - h) 0))
      let (l, section_) ← besideOf u w s
      return ⟨vector, some (signed f.out (high * l)), 2 * high * section_, c, ← strips f (heights.map fun (_, left) => (if left then 1 else -1, 0))⟩
    if !all.isEmpty then refuse .unsupported "a part of a spheroid's parallel is not measured" [.surf f.surf]
    -- By **Steiner's formula**, the volume and the area follow from the spheroid's own measures and the offset distance
    -- `d`. They are `V + S d + M d² + 4/3 π d³` and `S + 2 M d + 4 π d²`, where `M` is half the integral of its two
    -- principal curvatures over it.
    let len := fun (a : P3) => rootOf "a spheroid's half axis" (a.dot a)
    let (a, c') := (← len u, ← len w)
    let d := s * (if long then c' else a)
    let off ← rootOf "a spheroid's focus" (a * a - c' * c').abs
    let part := if long then Val.acosh (c' / a) else Val.acos (c' / a)
    -- A spheroid with no focus is a ball, with area `4 π a²` and `M = 4 π a`.
    let mean := if off.isZero then Val.ofSurd (4 * a) * Val.pi else
      Val.ofSurd (2 * c') * Val.pi + Val.ofSurd (2 * a * a / off) * Val.pi * part
    let own := if off.isZero then Val.ofSurd (4 * a * a) * Val.pi else
      Val.ofSurd (2 * a * a) * Val.pi + Val.ofSurd (2 * a * c' * c' / off) * Val.pi * (if long then Val.acos (a / c') else Val.acosh (a / c'))
    let area := own + Val.ofSurd (2 * d) * mean + Val.ofSurd (4 * d * d) * Val.pi
    let volume := Val.ofSurd (4 * a * a * c' / 3) * Val.pi + Val.ofSurd d * own + Val.ofSurd (d * d) * mean + Val.ofSurd (4 * d * d * d / 3) * Val.pi
    return ⟨vector, some area, signed f.out (3 * volume), c, 1⟩
  | .egg c u v w =>
    -- A plane through the centre halves it. No integral here gives how much of it another plane cuts off.
    let half := f.halved c
    if !(all.isEmpty || half) then refuse .unsupported "an ellipsoid's face whose edge is not about its middle is not measured" [.surf f.surf]
    let share : Surd := if half then Surd.ofRat (1 / 2) else 1
    let size := (u.cross v).dot w
    let size := if size.sign < 0 then -size else size
    let axes ← [u, v, w].mapM fun a => rootOf "an ellipsoid's half axis" (a.dot a)
    return ⟨vector, some (Val.ofSurd share * (← Val.ellipsoid axes)), signed f.out (Val.ofSurd (4 * size * share) * Val.pi), c, 1⟩
  | .saddle c u v w =>
    -- Over a plane perpendicular to `w`, its slope at any point is proportional to the distance from `c`, so a ring
    -- about `c` there is measured as on a surface of revolution. Also, `(x - c) · n dA` is its height negated, which
    -- comes to `∫ z ρ² / 4 dθ` in total from the centre out.
    -- Project along w. The signed vector area distinguishes outer loops from holes,
    -- including when both branches of a hyperbolic section occur.
    let outer ← vs.filterM fun v => do
      return (← signOf "which way a loop on a saddle runs" (signed f.out (v.dot (V3.of w)))) > 0
    if traced.isEmpty then
      if all.any (fun e => !straightOn w e.edge.curve) then
        -- A hyperbolic edge still gives an exact volume. Its chord gives no area formula.
        return ⟨vector, none, ← saddleAbout f c u v w, c, outer.length⟩
      let (area, about) ← ruled f c u v w
      return ⟨vector, some area, about, c, outer.length⟩
    let l2 := u.dot u
    if ![v.dot v - l2, u.dot v, v.dot w, w.dot u].all (·.isZero) then refuse .unsupported "a saddle's face that is not as steep both ways is not measured" [.surf f.surf]
    -- A line through the axis is a ray from it, and turns through no angle.
    if !all.all fun e => match e.edge.curve with
        | .line p t => (((p - c).cross t).dot w).isZero
        | _ => false then
      refuse .unsupported "a saddle's face with an edge that is not about its middle is not measured" [.surf f.surf]
    let k2 := w.dot w / (l2 * l2)
    let parts ← traced.mapM fun x => do
      let cyl := if x.a matches .cyl .. then x.a else x.b
      let (a, v) ← x.about cyl
      let off := (c - a.c).cross a.k
      if !a.k.parallel w || !off.isZero then
        refuse .unsupported "a saddle's face with a crossing off its axis is not measured" [.surf f.surf, .surf cyl]
      let s2 := 1 + k2 * a.e.dot a.e
      let s ← rootOf "a saddle's slope" s2
      let up : Surd := if (a.k.dot w).sign > 0 then 1 else -1
      let high := v.plain - Val.ofSurd ((c - a.c).dot a.k) * v.turn
      return (Val.ofSurd (up * (s2 * s - 1) / (3 * k2)) * v.turn, Val.ofSurd (-(a.e.dot a.e) / 4) * high)
    -- As along the rulings, the integral of height follows the oriented boundary.
    return ⟨vector, signed f.out (Val.sum (parts.map (·.1))), Val.sum (parts.map (·.2)), c, outer.length⟩
  | .sphere c r2 =>
    let r ← rootOf "a ball's radius" r2
    let whole := Val.ofSurd (4 * r2) * Val.pi
    if f.loops.isEmpty then
      return ⟨vector, whole, signed f.out (r * whole), c, 1⟩
    -- On a sphere, by the **Gauss–Bonnet theorem**, the area is r² (2π - the edges' turning - the vertices'), one
    -- loop at a time.
    let loops ← (f.loops.zip crossings).mapM fun (l, plain, own) => do
      if let first :: _ := own then
        let k ← first.pole c
        let parts := (← own.mapM fun x => do return (← ballRun r c x) + (← ballShift r2 c k (← x.pole c) x.ends)) ++ (← plain.mapM (ballRim r c k))
        return (← overWhole "a ball" whole (signed f.out (Val.sum parts))).1
      let edges ← l.mapM fun e => do
        match e.edge.curve with
        | .circle _ a .. =>
          let len ← rootOf "an arc's axis" (a.dot a)
          return signed f.out (Val.ofSurd (r * height c a len e.edge.curve) * e.sweep)
        | _ => throw "a line on a ball"
      let corners ← (l.zip (l.drop 1 ++ l.take 1)).mapM fun (e, next) => do
        match e.ways, next.ways, e.ends with
        | some (_, i), some (o, _), some (_, p) =>
          let len ← rootOf "a corner on a ball" (i.dot i * o.dot o)
          let s := (i.cross o).dot (p - c) |>.sign
          let turn := Val.acos (i.dot o / len)
          -- At a cusp the loop turns by half a turn, towards the side of `e` on which the next edge leaves.
          let s ← if s ≠ 0 || (i.dot o).sign ≥ 0 then pure s else match e.bend false, next.bend true with
            | some b, some b' =>
              let s := (((p - c).cross i).dot (b' - b)).sign
              if s = 0 then refuse .unsupported "a slit in a ball's face" [.surf f.surf]
              pure s
            | _, _ => refuse .unsupported "a cusp on a ball between edges whose curvature is not known" [.surf f.surf]
          return signed (f.out = (s ≥ 0)) (r2 * turn)
        -- A circle all round is a loop of its own, and has no corner.
        | _, _, _ => return 0
      return Val.ofSurd (2 * r2) * Val.pi - Val.sum edges - Val.sum corners
    -- The loops' own areas add up to the face's plus some whole spheres, which are subtracted.
    let (area, k) ← overWhole "a ball" whole (Val.sum loops)
    return ⟨vector, area, signed f.out (r * area), c, f.loops.length - k⟩
  | .torus c a R r =>
    let len ← rootOf "a torus's axis" (a.dot a)
    let ring := Val.ofSurd (2 * R * r) * Val.pi   -- the area per radian around
    if all.isEmpty && (R - r).sign ≥ 0 then
      let area := 2 * Val.pi * ring
      return ⟨vector, area, signed f.out (Val.ofSurd (Surd.ofRat (3 / 2) * r) * area), c, 1⟩
    if (R - r).sign > 0 && f.halved c then
      let area := Val.pi * ring
      return ⟨vector, area, signed f.out (Val.ofSurd (Surd.ofRat (3 / 2) * r) * area), c, 1⟩
    if all.any fun e => e.edge.ends.isSome then
      let (area, about, parts) ← ringPatch f c a len R r
      return ⟨vector, area, signed f.out about, c, parts⟩
    let spans ← ringSpans f
    if spans.all fun s => s.about then
      let parts := spans.map fun ⟨_, _, s, t, _⟩ =>
        let turn := Coedge.angle s t
        let ds := t.2 - s.2
        let d2 := t.2 * t.1 - s.2 * s.1
        let area := 2 * Val.pi * (Val.ofSurd (R * r) * turn + Val.ofSurd (r * r * ds))
        let about := 2 * Val.pi * (Val.ofSurd (r * (R * R + r * r) * ds + R * r * r * d2 / 2) +
          Val.ofSurd (Surd.ofRat (3 / 2) * R * r * r) * turn)
        (area, about)
      return ⟨vector, Val.sum (parts.map (·.1)), signed f.out (Val.sum (parts.map (·.2))), c, parts.length⟩
    else
      let area := ring * Val.sum (spans.map fun s => Coedge.angle s.start s.stop)
      return ⟨vector, area, signed f.out (Val.ofSurd (Surd.ofRat (3 / 2) * r) * area), c, spans.length⟩

end Face

structure Report where
  volume : Val
  area : Option Val
  /-- The number of faces of each kind of surface. -/
  faces : List (String × Int)
  edges : Nat
  vertices : Nat
  /-- How the volume, the area and the counts were obtained from the recipe (`Brep.exactness`). -/
  exactness : Exactness

/-- What a face adds to the volume. -/
def Face.Part.volume (p : Face.Part) : Val :=
  Val.ofSurd (Surd.ofRat (1 / 3)) * ((V3.of p.centre).dot p.vector + p.about)

/-- Whether `a` is shown to be zero or less. A few bits show most measures to be above zero, and they cost little where one
holds an integral. `Val.sign?` decides the others. -/
def notAbove (a : Val) : Bool :=
  a.fits && (a.encloseTo 16).lo ≤ 0 && a.sign?.any (· ≤ 0)

/-- The measures of `faces`, each with the kind of its surface. A face with edges has an area above zero and at least one part,
and faces that bound a solid a volume above zero. Where one is shown not to have it, an edge or a face was not found, and we
refuse. A face with no edges is a whole surface, which can have shrunk to a point. -/
def Face.measures (faces : List Face) : Res (List (String × Face.Part)) := do
  let parts ← faces.mapM fun f => do
    let p ← f.measure
    if !f.loops.isEmpty && (p.area.any notAbove || p.parts ≤ 0) then
      refuse .unclosed s!"a {f.surf.kind}'s face whose edges do not bound it" [.surf f.surf]
    return (f.surf.kind, p)
  if faces.any (!·.loops.isEmpty) && notAbove (Val.sum (parts.map (·.2.volume))) then
    refuse .unclosed "the faces found bound no solid" ((faces.map (·.surf)).eraseDups.map .surf)
  return parts

def Brep.measure (b : Brep) : Res Report := do
  if !b.closed then refuse .unclosed "the boundary found does not close"
  let faces ← b.faces
  let parts ← Face.measures faces
  -- The count for each kind of surface present, in order of first appearance.
  let kinds := (parts.map (·.1)).eraseDups.filterMap fun k =>
    let n : Int := (parts.filter (·.1 = k)).foldl (fun n p => n + p.2.parts) 0
    if n = 0 then none else some (k, n)
  let volume := Val.sum (parts.map (·.2.volume))
  let area := (parts.mapM fun (p : String × Face.Part) => p.2.area).map Val.sum
  -- What is proved about closed forms is about well-formed ones, so a report gives no other.
  if !volume.fits || area.any (!·.fits) then refuse .undecided "the volume or the area found is not a well-formed number"
  return ⟨volume, area, kinds,
    b.edges.length, (b.vertices faces).length, b.exactness⟩

/-- The measures of the recipe `s`. -/
def Solid.report (s : Solid) : Res Report := do (← Brep.make s).measure

/-- `Solid.unite l merge` combines the solids in `l`. Solids that share volume become one. Solids that only touch,
sharing area, become one too if `merge` holds, and otherwise stay separate bodies, each with a face there. Solids that
share less, an edge or a point, never become one, and stay separate bodies either way. Within one recipe, its boundary
decides that. Where `merge` does not hold, the boundaries of the pairs decide which solids become one, so each solid it
gives is no more exact than any of them (`Solid.withMark`). -/
def Solid.unite (l : List Solid) (merge : Bool := true) : Res (List Solid) := do
  let join := fun (l : List Solid) => match l with | a :: rest => [rest.foldl (· ∪ ·) a] | [] => []
  if merge then return join l
  let read ← (Brep.pairs l.zipIdx).mapM fun ((a, i), (b, j)) => do
    let c ← Brep.make (a ∩ b)
    return (if c.edges.isEmpty && c.whole.isEmpty then none else some (i, j), c.exactness)
  let meets := read.filterMap (·.1)
  let mark := read.foldl (fun m x => m.min x.2) .exact
  let groups := shells l.length (l.zipIdx.map fun (_, i) =>
    (i, meets.zipIdx.filterMap fun ((a, b), k) => if a = i || b = i then some k else none))
  return (groups.flatMap fun g => join (g.filterMap (l[·]?))).map (·.withMark mark)

end LeanKernel
