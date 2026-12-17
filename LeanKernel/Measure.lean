/-
A solid's volume and area in closed form, from its faces' edges.

A face's vector area is half the integral of `x × dx` round its edges, whatever surface it
lies on. The volume is a third of the integral of `x · n`: about a point `c` of the surface's
own (a plane's point, an axis, a centre, an apex) that is `c` times the vector area and, as
`(x - c) · n` is the same all over, a known multiple of the area. Each area comes from the
edges too: Green's theorem on a cylinder and a cone, Gauss and Bonnet's on a ball.
-/
import LeanKernel.Crossing
namespace LeanKernel

/-- An edge as one face goes along it. -/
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

/-- The ways it sets out and comes in. -/
def ways (c : Coedge) : Option (P3 × P3) :=
  c.edge.ends.map fun (a, b) =>
    let p := c.edge.curve.way a; let q := c.edge.curve.way b
    if c.fwd then (p, q) else (-q, -p)

/-- The angle an arc turns through about its circle's axis. -/
def sweep (c : Coedge) : Val :=
  let v := match c.edge.ends with
    | some (.turn x y, .turn x' y') => angle (x, y) (x', y')
    | _ => 2 * Val.pi
  if c.fwd then v else -v

/-- How long the parallel at `s` of the ellipse by `u`, the longer, and `w` is, and the area within it: those of the ellipse, `l` and
`A`, come to `l + 2 π d` and `A + l d + π d²` at `d` out (Steiner). -/
def _root_.LeanKernel.besideOf (u w : P3) (s : Surd) : Res (Val × Val) := do
  let l := 2 * (← Val.swing .one (w.dot w - u.dot u) 0 (u.dot u) (-1) 1)
  let d := s * (← rootOf "an ellipse's half axis" (u.dot u))
  let area ← rootOf "an ellipse's area" (u.dot u * w.dot w)
  return (l + Val.ofSurd (2 * d) * Val.pi, Val.ofSurd (area + d * d) * Val.pi + Val.ofSurd d * l)

/-- Half the integral of `x × dx` along it. -/
def moment (c : Coedge) : Res (V3 Val) := do
  if let .traced g := c.edge.curve then
    -- (Roughly, by the chords between its corners and knots: it only tells one side from the other.)
    let (some (.t a, .t b), some (p, q)) := (c.edge.ends, c.ends) | throw "an arc with no ends"
    let (some a, some b) := (a.rat?, b.rat?) | throw "a place on an arc that is not told by a fraction"
    let inner := (g.knots.zipIdx.filter fun (_, i) => a < i && (i : Rat) < b).map (·.1.1)
    let l := p :: (if c.fwd then inner else inner.reverse) ++ [q]
    let sum := (l.zip (l.drop 1)).foldl (fun acc (p, q) => acc + p.cross (q - p)) (vec 0 0 0)
    return V3.of (sum.smul (Surd.ofRat (1 / 2)))
  if let .crossed _ _ al := c.edge.curve then
    -- (Roughly too, by the chords to a place within it.)
    let (some (.on x y r _, .on x' y' _ _), some (p, q)) := (c.edge.ends, c.ends) | throw "a crossing with no ends"
    let some m := (if r then between (x, y) (x', y') else between (x', y') (x, y)) | throw "no place found within a crossing's piece"
    let some mid := al.at m.1 m.2 r | throw "a crossing's piece that is not there"
    return V3.of ((p.cross (mid - p) + mid.cross (q - mid)).smul (Surd.ofRat (1 / 2)))
  if let .bow o u w back := c.edge.curve then
    -- `x × dx` about `o` is `t² u × w dt`, or `-2 t⁻¹ u × w dt`.
    let (some (.t a, .t b), some (p, q)) := (c.edge.ends, c.ends) | throw "a conic with no ends"
    let part : Val := if back then Val.ofSurd (-1) * Val.log (b / a) else Val.ofSurd ((b * b * b - a * a * a) * Surd.ofRat (1 / 6))
    return V3.of ((o.cross (q - p)).smul (Surd.ofRat (1 / 2))) + (V3.of (u.cross w)).smul (if c.fwd then part else -part)
  if let .cube o v w k := c.edge.curve then
    -- `x × dx` about `o` is `(t⁴ - b t²) v × w dt`.
    let (some (.t a, .t b), some (p, q)) := (c.edge.ends, c.ends) | throw "a cubic with no ends"
    let part := (⟨[0, 0, -k, 0, 1]⟩ : Poly).over a b / 2
    return V3.of ((o.cross (q - p)).smul (Surd.ofRat (1 / 2)) + (v.cross w).smul (if c.fwd then part else -part))
  if let .beside _ u w s := c.edge.curve then
    if c.edge.ends.isSome then throw "a part of an ellipse's parallel is not measured"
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

/-- A whole turn, as a float: for drawing. -/
def wholeTurn : Float := 2 * Float.acos (-1)

/-- In floats, the place beside that of an ellipse at an angle, `s` of `u` off it. -/
def besideF (c u w : F3) (s angle : Float) : F3 :=
  let n := u.smul (angle.cos / u.dot u) + w.smul (angle.sin / w.dot w)
  c + u.smul angle.cos + w.smul angle.sin + n.smul (s * F3.len u / F3.len n)

/-- Points along an edge as its face goes, to its end. -/
def Coedge.trail (c : Coedge) : List F3 :=
  let l : List F3 := match c.edge.curve, c.edge.ends with
    | .traced g, some (.t a, .t b) => (g.part (Surd.float a) (Surd.float b)).map (·.1)
    | .crossed _ _ al, some (x, y) => match Curve.crossedSweep x y with
      | some (from_, d, r) => (List.range 33).map fun i => al.floatAt (from_ + d * i.toFloat / 32) r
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

/-- Which of some edges out of a point the face goes on along, having come in by `last`: the
face lies to the left, so the first one clockwise from the way back. Of two that set out alike
the one that bends more that way is the later. -/
def onward (n : P3) (last : Coedge) (outs : List Coedge) : Res (Option Coedge) := do
  match outs, last.ways with
  | [], _ => return none
  | [c], _ => return some c
  | c :: rest, some (_, i) =>
    let bend := fun (c : Coedge) (start : Bool) => c.edge.ends.bind fun (a, b) => c.edge.curve.bend (if c.fwd = start then a else b)
    -- Whether one of two that set out along `o` bends more to its right than the other.
    let right := fun (o : P3) (x y : Option P3) => (match x, y with | some x, some y => ((x - y).dot (o.cross n)).sign | _, _ => 0 : Int)
    let turn := fun (c : Coedge) => ((c.ways.map (·.1)).getD (vec 0 0 0), bend c true)
    -- `x` before `y`, turns from just above nothing up to a whole one.
    let before := fun ((x, u) : P3 × Option P3) ((y, v) : P3 × Option P3) => show Option Bool from
      -- (The cosine and sine, the sine `n`'s length too long: that changes no order.)
      let (c, s) := ((-i).dot x, (x.cross (-i)).dot n); let (c', s') := ((-i).dot y, (y.cross (-i)).dot n)
      let part := fun (o : P3) (w : Option P3) (c s : Surd) =>
        if s.sign > 0 then 1 else if s.sign < 0 then 3 else if c.sign < 0 then 2 else if right o w (bend last false) > 0 then 0 else 4
      let p : Nat := part x u c s; let q := part y v c' s'
      if p ≠ q then some (decide (p < q)) else
        let k := (c * s' - s * c').sign
        let k := if k = 0 then -(right x u v) else k
        if k = 0 then none else some (decide (k > 0))
    let best ← rest.foldlM (init := c) fun best d => do
      let some sooner := before (turn d) (turn best) | throw "two edges leave a corner one way"
      return if sooner then d else best
    return some best
  | c :: _, none => return some c

def Coedge.is (c d : Coedge) : Bool := c.fwd = d.fwd && c.edge.ends == d.edge.ends && c.edge.curve == d.edge.curve

/-- The loop on from the end of `last` back to `first`, with the edges not used. `out` is the
way out of the face at a point. -/
def follow (out : P3 → P3) (first : Coedge) : Nat → Coedge → List Coedge → Res (List Coedge × List Coedge)
  | 0, _, _ => .error "a loop does not close"
  | fuel + 1, last, rest => do
    let some (_, here) := last.ends | return ([], rest)
    let at_ := fun (c : Coedge) => c.ends.any (·.1 == here)
    let outs := rest.filter at_ ++ (if at_ first then [first] else [])
    match ← onward (out here) last outs with
    | none => throw s!"a loop is open at {here}"
    | some c =>
      if c.is first then return ([], rest)
      let (loop, rest) ← follow out first fuel c (rest.filter fun d => !d.is c)
      return (c :: loop, rest)

def loopsOf (out : P3 → P3) : Nat → List Coedge → Res (List (List Coedge))
  | _, [] => .ok []
  | 0, _ => .error "too many loops"
  | fuel + 1, c :: rest =>
    match c.ends with
    | none => do return [c] :: (← loopsOf out fuel rest)
    | some _ => do
      let (loop, rest) ← follow out c (rest.length + 1) c rest
      return (c :: loop) :: (← loopsOf out fuel rest)

/-- The faces, one to a surface and the way it looks (its parts are counted by `Face.parts`). -/
def Brep.faces (b : Brep) : Res (List Face) := do
  let made ← (b.surfs.zipIdx.flatMap fun (s, i) => [(s, i, true), (s, i, false)]).filterMapM
    fun (s, i, out) => do
      let own := b.edges.flatMap fun e =>
        (e.uses.filter fun u => u.surf = i && u.out = out).map fun u => (⟨e, u.fwd⟩ : Coedge)
      if own.isEmpty then return none
      return some ⟨s, out, ← loopsOf (fun p => if out then s.grad p else -(s.grad p)) own.length own⟩
  let whole := b.whole.filterMap fun (i, out) => (b.surfs[i]?).map fun s => (⟨s, out, []⟩ : Face)
  return made ++ whole

/-- What shares something is one's: by that the faces are put in shells, each given by the edges it has, and
the corners of faces in vertices. -/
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

/-- Which of the boundary's edges it goes along. -/
def Coedge.number (c : Coedge) (b : Brep) : Option Nat :=
  b.edges.findIdx? fun e => e.uses == c.edge.uses && e.curve == c.edge.curve && e.ends == c.edge.ends

/-- The vertices, each with the ends of edges there, `2i` the start of edge `i` and `2i + 1` its end. Faces are
about one vertex that are joined by edges there: where others only touch them, those have a vertex of their own. -/
def Brep.vertices (b : Brep) (faces : List Face) : List (P3 × List Nat) :=
  let corners := faces.flatMap fun f => f.loops.flatMap fun l => (l.zip (l.drop 1 ++ l.take 1)).filterMap fun (c, d) => do
    let (_, p) ← c.ends
    return (p, [2 * (← c.number b) + c.fwd.toNat, 2 * (← d.number b) + (!d.fwd).toNat])
  (shells corners.length (corners.zipIdx.map fun (c, i) => (i, c.2))).filterMap fun l => do
    let own := l.filterMap (corners[·]?)
    return ((← own.head?).1, own.flatMap (·.2))

namespace Face

/-- What a face comes to: its vector area, its area, the integral of `(x - c) · n` about its
surface's own point `c`, and how many parts it is in. -/
structure Part where
  vector : V3 Val
  /-- None where it is no closed form here. -/
  area : Option Val
  about : Val
  centre : P3
  parts : Int

/-- How far out of `c` along `a` (of any length, `len`) a circle's centre lies. -/
def height (c a : P3) (len : Surd) (g : Curve) : Surd :=
  match g with
  | .circle o .. => a.dot (o - c) / len
  | _ => 0

/-- A coedge's turn about an axis: nothing along a line. -/
def turnAbout (a : P3) (c : Coedge) : Val :=
  match c.edge.curve.frame? with
  | some (_, u, w) => if (a.dot (u.cross w)).sign < 0 then -c.sweep else c.sweep
  | none => 0

/-- How far a loop turns about an axis through `c` along `a`, a whole number of turns: each edge on from its one end to the other
about it. A line on a cone does not turn about its axis; a plane meets each of its lines once at most, so that a conic on it
turns about it one way, as it sets out, and a whole one goes round as it goes round its own middle; an arc goes from each of
its knots to the next, which are less than half a turn on. -/
def turnsAbout (c a : P3) (l : List Coedge) : Res Val := do
  let len ← rootOf "an axis" (a.dot a)
  let flat := fun (p : P3) => let d := p - c; d.smul (a.dot a) - a.smul (d.dot a)
  -- From one place on to another about it: the one way about (`true` counter-clockwise), or (`none`) by less than half a turn.
  let angle := fun (p q : P3) (ccw : Option Bool) => do
    let (p, q) := (flat p, flat q)
    let l ← rootOf "a place about an axis" (p.dot p * q.dot q)
    let (co, si) := (p.dot q / l, (p.cross q).dot a / (l * len))
    return match ccw with
      | some true => Coedge.angle (1, 0) (co, si)
      | some false => -Coedge.angle (1, 0) (co, -si)
      | none => if si.isZero && co.sign > 0 then 0 else if si.sign < 0 then -Coedge.angle (1, 0) (co, -si) else Coedge.angle (1, 0) (co, si)
  return Val.sum (← l.mapM fun e => do
    match e.edge.curve with
    | .line .. => return 0
    | .crossed _ _ al =>
      -- (About its own axis, as far as the angle it turns through.)
      let some (.on x y r _, .on x' y' _ _) := e.edge.ends | throw "a crossing with no ends"
      let sign : Val := if e.fwd then 1 else -1
      if al.k.parallel a && ((al.c - c).cross a).isZero then
        let v := if r then Coedge.angle (x, y) (x', y') else -Coedge.angle (x', y') (x, y)
        return (if (al.k.dot a).sign > 0 then v else -v) * sign
      -- About another axis: a part all on one side of a plane through the axis turns about it by less than half a turn, so as
      -- the turn from its one end to the other; else it is halved. (Past so many halvings it is refused, and not told wrong.)
      let rec part (fuel : Nat) (s t : Turn) : Res Val := do
        let (some p, some q) := (al.at s.1 s.2 r, al.at t.1 t.2 r) | throw "a crossing's piece that is not there"
        let box := al.arcBox r s t - V3.of c
        let across := box.smul (Iv.ofSurd (a.dot a)) - (V3.of a).smul (box.dot (V3.of a))
        if (across.dot (V3.of (flat p))).lo > 0 && (across.dot (V3.of (flat q))).lo > 0 then return ← angle p q none
        let some m := (if r then between s t else between t s) | throw "no place found within a crossing's piece"
        match fuel with
        | 0 => throw "how far a crossing turns about an axis it comes too near is not told"
        | fuel + 1 => return (← part fuel s m) + (← part fuel m t)
      return (← part 64 (x, y) (x', y')) * sign
    | .traced g =>
      let (some (.t s, .t t), some (p, q)) := (e.edge.ends, e.ends) | throw "an arc with no ends"
      let (some s, some t) := (s.rat?, t.rat?) | throw "a place on an arc that is not told by a fraction"
      let inner := (g.knots.zipIdx.filter fun (_, i) => s < i && (i : Rat) < t).map (·.1.1)
      let pts := p :: (if e.fwd then inner else inner.reverse) ++ [q]
      return Val.sum (← (pts.zip (pts.drop 1)).mapM fun (x, y) => angle x y none)
    | g =>
      match e.ends, e.ways with
      | some (p, q), some (u, v) =>
        -- (The way about it it goes, from how it sets out, or else comes in.)
        let spin := fun (x w : P3) => ((x - c).cross w).dot a
        let s := if (spin p u).isZero then spin q v else spin p u
        if s.isZero then throw "an edge that goes along its axis's plane at both ends is not measured"
        angle p q (some (s.sign > 0))
      | _, _ =>
        let some (_, u, w) := g.frame? | throw "an edge all round an axis that is no circle or ellipse is not measured"
        return if decide ((a.dot (u.cross w)).sign > 0) == e.fwd then 2 * Val.pi else -(2 * Val.pi))

/-- Whether a loop goes round an axis through `c` along `a`. -/
def goesRound (c a : P3) (l : List Coedge) : Res Bool := do return !(← turnsAbout c a l).enclose.hasZero

/-- The integral of the height along `a` above `o`, over the turn about it. -/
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

/-- The integral of the height above `c` along an edge on the elliptic cylinder of `u` and `w`, over the length of its section:
`√(|u|² sin² θ + |w|² cos² θ) dθ`, `u` and `w` taken square to each other. -/
def heightAlong (c u w : P3) (e : Coedge) : Res Val := do
  let some (m, u', w') := e.edge.curve.frame? | return 0
  let axis := u.cross w
  let (u, w) ← squared u w
  let (p, r) := (w.dot w - u.dot u, u.dot u)
  let len ← rootOf "an elliptic cylinder's axis" (axis.dot axis)
  -- (The edge is in a plane, which tells how high it is at an angle.)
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

/-- At `t` along the section `t u + t² w` of a parabolic cylinder: the integrals up to there of the height `h0 + h1 t + h2 t²` over
its length, and over `t² dt`. `√R dt` is that length, `R = A t² + B t + C`; of `t √R` and `t² √R` each goes back to the one before
it. -/
def overPart (u w : P3) (h0 h1 h2 t : Surd) : Res (Val × Surd) := do
  let (A, B, C) := (4 * w.dot w, 4 * u.dot w, u.dot u)
  let s0 ← rootSum A B C t
  let R := A * t * t + B * t + C
  let R3 := R * (← rootOf "a parabola's length" R)
  let s1 := Val.ofSurd (R3 / (3 * A)) - Val.ofSurd (B / (2 * A)) * s0
  let s2 := Val.ofSurd (t * R3 / (4 * A)) - Val.ofSurd (5 * B / (8 * A)) * s1 - Val.ofSurd (C / (4 * A)) * s0
  let t3 := t * t * t
  return (Val.ofSurd h0 * s0 + Val.ofSurd h1 * s1 + Val.ofSurd h2 * s2, h0 * t3 / 3 + h1 * t3 * t / 4 + h2 * t3 * t * t / 5)

/-- Along an edge on the parabolic cylinder of `u` and `w`: the integral of the height above `c` over the length of the section, and
over `t² dt`. -/
def heightOver (c u w : P3) (e : Coedge) : Res (Val × Surd) := do
  if e.edge.curve matches .line .. then return (0, 0)
  let (.bow o u' w' _, some (p, q)) := (e.edge.curve, e.ends) | throw "an edge of a parabolic cylinder that is no line or parabola"
  let axis := u.cross w
  let len ← rootOf "a parabolic cylinder's axis" (axis.dot axis)
  let n := u'.cross w'
  let k := len / n.dot axis
  let (h0, h1, h2) := (n.dot (o - c) * k, -(n.dot u * k), -(n.dot w * k))
  let m := w.cross axis
  let at_ := fun (p : P3) => m.dot (p - c) / m.dot u
  let (a, b) := (← overPart u w h0 h1 h2 (at_ p), ← overPart u w h0 h1 h2 (at_ q))
  return (b.1 - a.1, b.2 - a.2)

/-- Along an edge on the cubic cylinder of `v` and `w`: the integral of the height above `c` over `dt`; over what the section sweeps,
twice; and over its length, where that is of no root: where how fast it goes is a square, squared. -/
def heightCubed (c v w : P3) (e : Coedge) : Res (Surd × Surd × Option Surd) := do
  if e.edge.curve matches .line .. then return (0, 0, some 0)
  let (.cube o v' w' k, some (.t a, .t b)) := (e.edge.curve, e.edge.ends) | throw "an edge of a cubic cylinder that is no line or cubic"
  let axis := v.cross w
  let up := axis.smul (← rootOf "a cubic cylinder's axis" (axis.dot axis)).inv
  let high : Poly := ⟨[up.dot (o - c), k * up.dot w', up.dot v', up.dot w']⟩
  let (v', w') := (v' - up.smul (up.dot v'), w' - up.smul (up.dot w'))
  -- (The section is told from `c`, which any of these curves is drawn from. Its own `t` may go the other way than the surface's.)
  let way : Surd := (if e.fwd then 1 else -1) * Surd.ofRat (w'.dot w).sign
  let (l2, x) := (w'.dot w', w'.dot v')
  let (p, q2) := (2 * x / (3 * l2), (6 * k * l2 + 4 * v'.dot v') / (9 * l2))
  let q := (q2 - p * p) / 2
  let length ← if 2 * k * x == 9 * l2 * p * q && k * k == 9 * q * q && (p * p - 4 * q).sign ≤ 0 then
      pure (some (way * 3 * (← rootOf "a cubic's length" l2) * (high.mul ⟨[q, p, 1]⟩).over a b))
    else pure none
  return (way * high.over a b, (if e.fwd then 1 else -1) * (v'.cross w').dot up * (high.mul ⟨[0, 0, -k, 0, 1]⟩).over a b, length)

/-- A round foot's half axes `u` and `w`, turned so that the first goes the way the foot lies aside of the tip, `m` off it. -/
def footFrame (u w m : P3) : Res (P3 × P3) := do
  let aside := u.smul (m.dot u) + w.smul (m.dot w)
  if aside.isZero then return (u, w)
  let u' := aside.smul (← rootOf "a leaning cone's foot" (u.dot u / aside.dot aside))
  return (u', ((u.cross w).cross u').smul (1 / u.dot u))

/-- On a leaning cone of a round foot: half of `∫ |x × dx|` from the tip along an edge, which is so much of it as lies between. At `t` of
the way to the foot that is `t² / 2 ∫ |u × w + cos θ m × w - sin θ m × u| dθ`, `u` taken the way the foot lies aside of the tip, so
that the three are square to one another but for the first two. -/
def sliceFrom (c u w m : P3) (e : Coedge) : Res Val := do
  if let .line p v := e.edge.curve then
    if (v.cross (c - p)).isZero then return 0
  let some (o, u', w') := e.edge.curve.frame? | throw "an edge of a leaning cone that is no line or ellipse of it"
  let axis := u.cross w
  if !((u'.cross w').cross axis).isZero then throw "an edge of a leaning cone that is aslant on it is not measured"
  if !((u.dot w).isZero && (u.dot u - w.dot w).isZero) then throw "a leaning cone with no round foot is not measured"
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

/-- A run of a loop along one crossing of two surfaces, with its ends if it does not close. -/
structure Run where
  /-- The two surfaces it is of. -/
  a : Surf
  b : Surf
  ends : Option (P3 × P3)
  /-- Where it sets out, and the way it goes there. -/
  start : P3
  way : P3
  /-- One that closes: its knots, and the ways it goes there. -/
  knots : List (P3 × P3) := []

/-- The knots of an arc between a coedge's ends, as it goes. -/
def knotsAlong (c : Coedge) (g : Arc) : Res (List (P3 × P3)) := do
  let some (.t s, .t t) := c.edge.ends | throw "an arc with no ends"
  let (some s, some t) := (s.rat?, t.rat?) | throw "a place on an arc that is not told by a fraction"
  let l := (g.knots.zipIdx.filter fun (_, i) => s < i && (i : Rat) < t).map (·.1)
  return if c.fwd then l else l.reverse.map fun (p, v) => (p, -v)

/-- The way a coedge along an arc sets out from its first end `p`: across both surfaces there, the way about that its arc's cubics
go; where the surfaces touch, as they go. -/
def setOut (c : Coedge) (g : Arc) (p : P3) : Res P3 := do
  let some (.t s, .t t) := c.edge.ends | throw "an arc with no ends"
  let k ← g.wayAt (if c.fwd then s else t)
  let k := if c.fwd then k else -k
  let n := (g.a.grad p).cross (g.b.grad p)
  if n.isZero then return k
  let o := k.dot n
  if o.isZero then throw "an arc whose cubics go across it"
  return if o.sign > 0 then n else -n

/-- A loop's runs along crossings, and its edges that are no part of one. One all along a crossing is taken from a corner back to
it, at one that the loop comes by twice: two surfaces touch there. Others are cut short, and their ends have to be known exactly. -/
def runs (l : List Coedge) : Res (List Coedge × List Run) := do
  let own := fun (c : Coedge) => match c.edge.curve with | .traced g => some (g.a, g.b) | .crossed s t _ => some (s, t) | _ => none
  -- (Where each sets out, and for an arc its knots: a crossing's way is told exactly.)
  let along := fun (c : Coedge) (p : P3) => do match c.edge.curve with
    | .traced g => return (← knotsAlong c g, ← setOut c g p)
    | _ => match c.ways with
      | some (w, _) => return ([], w)
      | none => throw "a crossing with no ends"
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
    if open_ then throw "a crossing that does not close"
    return ([], out)
  -- (From where one ends, so that none is taken in two.)
  let first := ((l.zip (turned 1)).findIdx? fun (c, d) => own c != own d).getD 0
  let l := turned (first + 1)
  for (c, d) in l.zip (l.drop 1 ++ [l.head!]) do
    if let some (sa, sb) := own c then
      let some (p, q) := c.ends | throw "an arc with no ends"
      open_ := true
      if from_.isNone then from_ := some p; way := (← along c p).2
      -- (Where the two surfaces touch, branches of it cross: each has its own way on from there.)
      let touch := (sa.poly q).isZero && (sb.poly q).isZero && (sa.grad q).parallel (sb.grad q)
      if own c != own d || c.is l.getLast! || touch then
        let p := from_.getD p
        if ![p, q].all fun p => [sa, sb].all fun s => (s.poly p).isZero then
          throw "a crossing cut short at a corner that no roots say is not measured"
        out := ⟨sa, sb, some (p, q), p, way, []⟩ :: out; open_ := false; from_ := none
  return (plain, out)

/-- The cylinder, or else the cone, whose lines a run is measured by, the same for the faces on both sides. -/
def Run.by_ (x : Run) : Surf :=
  if x.a matches .cyl .. then x.a else if x.b matches .cyl .. then x.b else if x.a matches .cone .. then x.a else x.b

/-- What it comes to along a cylinder that is one of the two. -/
def Run.about (x : Run) (s : Surf) : Res (Along × Round) := do
  let a ← s.crossed (if s == x.a then x.b else x.a)
  return (a, ← a.round x.start x.way x.knots x.ends)

/-- Half the integral of `x × dx` along it. With `x = c + ρ + z k`, `k` along the axis, that is half of `∫ ρ × dρ`, less
`∫ z ρ dθ`, and what is at its ends: half of `c × x + z ρ × k`. -/
def Run.moment (x : Run) : Res (V3 Val) := do
  let (a, v) ← x.about x.by_
  let half := Surd.ofRat (1 / 2)
  if let (some h, (m, n, _), some (_, _, r)) := (a.flare, a.mean, a.root) then
    -- On a cone it is half of `c × dx` and of `ρ² (k - h cos θ e - h sin θ f) dθ`, `ρ² = 2 m² + Δ - m² ± 2 m √Δ`, `m` as the mean is.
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

/-- A loop's vector area: half the integral of `x × dx` round it. -/
def loopMoment (l : List Coedge) : Res (V3 Val) := do
  let (plain, runs) ← runs l
  return ((← plain.mapM Coedge.moment) ++ (← runs.mapM Run.moment)).foldl (· + ·) (V3.of (vec 0 0 0))

/-- The way from a ball's middle to the pole its face is measured from along a run: along the cylinder, or on from the cone's apex. -/
def Run.pole (x : Run) (o : P3) : Res P3 := do
  let k := match x.by_ with | .cyl _ a _ => a | .cone c .. => o - c | _ => vec 0 0 0
  return k.smul (← rootOf "a ball's pole" (k.dot k)).inv

/-- Of a ball's face about `o`, what a closed run bounds, but for so many times the whole ball's area: `r² - r z` to a radian about
the middle along the cylinder's axis, as far from the pole above as a run along the higher root goes, and from the one below for the
other. With the run's angle `θ` about the cylinder, `d` beside the middle, that radian goes by half of `1 + (c² - d²) / (c² + d² +
2 c d cos θ)`, `c` the cylinder's radius. One that is cut short has all its part from the pole above. -/
def ballRun (r : Surd) (o : P3) (x : Run) : Res Val := do
  let (a, v) ← x.about x.by_
  let pole ← x.pole o
  let flat := fun (p : P3) => let w := p - o; w - pole.smul (w.dot pole)
  -- How far it turns about the poles: `more` above zero where what it goes about has them in it, zero where they are on that.
  let turned := fun (more : Surd) => do match x.ends with
    | none =>
      let turn : Surd := Surd.ofRat v.about * (1 + Surd.ofRat more.sign)
      -- (One through the lower pole has the half turn it makes in that point besides: it is there once, if it comes by where the
      -- middle is.)
      let here := (a.place o).1.1
      let low := more.isZero && if v.about = 0 then !(Surd.lt here v.span.1 || Surd.lt v.span.2 here) else a.flare.isSome && !v.high
      return Val.ofSurd ((if v.high || a.flare.isSome then turn else -turn) + if low then 2 else 0) * Val.pi
    | some (p, q) =>
      if more.isZero then throw "a crossing cut short on a bore through a ball's middle is not measured"
      let (p, q) := (flat p, flat q)
      let angle := fun (p q : P3) => do
        let l ← rootOf "a corner on a ball" (p.dot p * q.dot q)
        let (c, s) := (p.dot q / l, (p.cross q).dot pole / l)
        return if s.isZero && c.sign > 0 then (0 : Val) else if s.sign < 0 && more.sign < 0 then Coedge.angle (1, 0) (c, s) - 2 * Val.pi
          else Coedge.angle (1, 0) (c, s)
      -- What it goes about from outside it turns about by less than half a turn, the one way or the other. Else it turns about
      -- the poles as it turns about its own axis, on each leg as far as from the leg's one end to the other.
      if more.sign < 0 then angle p q else
      let at_ := fun ((c, s) : Turn) => flat (o + (if let some h := a.flare then a.k.smul h else a.c - o) + a.e.smul c + a.f.smul s)
      return Val.sum (← v.legs.mapM fun (_, on, x, y) => do
        if x == y then return (0 : Val)
        if on then angle (at_ x) (at_ y) else return -(← angle (at_ y) (at_ x)))
  if let some h := a.flare then
    -- About the line from the cone's apex, `l` long, the angle goes by that of the cone alone, and how high the ball is there by the
    -- square of how far out: `z dφ = (-(z₀ - h d cos θ) / s ± v (s z₀ - h v) / (p² - v²) √Δ) dθ`, `v = d cos θ + h z₀`, `p² = s l²`.
    let w := o - a.c
    let (d, z) := (w.dot a.e, w.dot a.k)
    let s := 1 + h * h
    let p ← rootOf "a cone's apex from a ball's middle" (s * w.dot w)
    let over := fun (c k : Surd) => do if c.isZero then return (0 : Val) else return Val.ofSurd c * (← v.root (.over k) false)
    let root := Val.ofSurd h * (← v.root .one false) + (← over ((h * p - s * z) / (2 * d)) ((h * z - p) / d)) +
      (← over (-(h * p + s * z) / (2 * d)) ((h * z + p) / d))
    return Val.ofSurd (r * r) * (← turned (z - h * d)) + Val.ofSurd (r / s) * (v.first (z, -(h * d), 0, 0, 0, 0)).1 - Val.ofSurd r * root
  let w := flat a.c
  let c2 := a.e.dot a.e
  let d2 := w.dot w
  let twice := 2 * (← rootOf "a bore beside a ball's middle" (c2 * d2))
  let more := c2 - d2
  let half := Val.ofSurd (Surd.ofRat (1 / 2))
  let beside ← if more.isZero then pure 0 else v.root (.over ((c2 + d2) / twice)) false
  let z := (← v.root .one false) + Val.ofSurd (more / twice) * beside
  return Val.ofSurd (r * r) * (← turned more) - Val.ofSurd r * half * z

/-- What a part of a ball's face comes to more from the pole `n` than from `m`, for an edge from `p` to `q`, but for so many whole balls:
the triangles of the two poles and the one end, and the other. The tangent of half a triangle's area is the volume its corners span,
over one and the cosines of its sides. -/
def ballShift (r2 : Surd) (o n m : P3) (ends : Option (P3 × P3)) : Res Val := do
  if n == m then return 0
  let some (p, q) := ends | throw "a circle in a ball's loop that is all round"
  let r ← rootOf "a ball's radius" r2
  let triangle := fun (a b c : P3) => do
    let x := 1 + a.dot b + b.dot c + c.dot a; let y := (a.cross b).dot c
    let l ← rootOf "a corner between a ball's poles" (x * x + y * y)
    if l.isZero then throw "a ball's poles and a corner on one line"
    return Val.ofSurd (2 * r2) * Coedge.angle (1, 0) (x / l, y / l)
  let (p, q) := ((p - o).smul r.inv, (q - o).smul r.inv)
  return (← triangle n p m) + (← triangle n m q)

/-- The same of a circle on the ball, from the pole `k`. -/
def ballRim (r : Surd) (o k : P3) (c : Coedge) : Res Val := do
  let .circle m a .. := c.edge.curve | throw "a line on a ball"
  let own ← if (a.cross k).isZero then pure k else pure (a.smul (← rootOf "a circle's axis" (a.dot a)).inv)
  let part := Val.ofSurd (r * (r - own.dot (m - o))) * (if (a.dot own).sign > 0 then c.sweep else -c.sweep)
  return part + (← ballShift (r * r) o k own c.ends)

/-- Whether a loop runs round an axis. -/
def round (a : P3) (l : List Coedge) : Bool := !((Val.sum (l.map (turnAbout a))).terms.isEmpty)

/-- Faces on a tube: the loops that run round it bound them in twos. `round` says which of them do. -/
def bands (round : List Bool) (tip : Bool) : Int :=
  if round.isEmpty then 1 else
  let loops := round
  let round := loops.filter id
  let flat := loops.length - round.length
  let n : Int := if tip then (round.length + 1) / 2 else round.length / 2
  -- (One that does not run round is a hole where there is a band, else a face of its own.)
  if n = 0 then flat else n

/-- A band of a ring between two circles: the circles, and the turn each is at, round the tube
where they are `about` the axis, about the axis where they go round the tube. -/
structure Span where
  /-- None where the surface comes to its axis. -/
  first : Option Coedge
  last : Option Coedge
  start : Surd × Surd
  stop : Surd × Surd
  about : Bool

/-- The bands a face on a ring is in, where whole circles of one kind bound it. -/
def ringSpans (f : Face) : Res (List Span) := do
  let .torus c a R r := f.surf | throw "a ring is wanted"
  let all := f.loops.flatten
  let len ← rootOf "a torus's axis" (a.dot a)
  if all.any fun e => e.edge.ends.isSome then throw "a torus's face with corners is not measured"
  let go := fun (e : Coedge) => (e.fwd = f.out)   -- as if looked at from out of the ring
  let tip ← if (R - r).sign > 0 then pure none else do
    let co := -(R / r)
    let si ← rootOf "where a torus meets its axis" (1 - co * co)
    pure (some ((co, -si), (co, si)))
  -- From each circle with the face on its left on to the next the other way.
  let next := fun (about : Bool) (l : List ((Surd × Surd) × Bool)) =>
    let l : List (Option Coedge × (Surd × Surd) × Bool) := (all.map some).zip l
    -- An apple or a lemon goes from the axis round to the axis.
    let l : List (Option Coedge × (Surd × Surd) × Bool) := match tip with
      | none => l
      | some (bottom, top) =>
        let l := sortBy (fun (x y : Option Coedge × (Surd × Surd) × Bool) => turnLt (turnFrom bottom x.2.1) (turnFrom bottom y.2.1)) l
        let l := if (l.head?.map (·.2.2)).getD false then l else (none, bottom, true) :: l
        if (l.getLast?.map (·.2.2)).getD true then l ++ [(none, top, false)] else l
    let stops := l.filter (!·.2.2)
    (l.filter (·.2.2)).mapM fun (e, s, _) =>
      -- (One at the very turn it starts from is all the way round.)
      let sooner := fun (x y : Surd × Surd) => let round := fun (z : Surd × Surd) => z.2.isZero && z.1.sign > 0
        !round x && (round y || turnLt x y)
      match sortBy (fun x y => sooner (turnFrom s x.2.1) (turnFrom s y.2.1)) stops with
      | (g, t, _) :: _ => (.ok ⟨e, g, s, t, about⟩ : Res Span)
      | [] => throw "a torus's face open round"
  if all.all fun e => (match e.edge.curve with | .circle _ b .. => a.parallel b | _ => false) then
    -- Circles about the axis: each at a turn round the tube.
    next true (← all.mapM fun (e : Coedge) => do
      match e.edge.curve with
      | .circle _ b _ _ r2 =>
        let rho ← rootOf "a torus's circle" r2
        return ((((rho - R) / r, height c a len e.edge.curve / r) : Surd × Surd),
          decide (go e = decide ((a.dot b).sign > 0)))
      | _ => throw "a line on a torus")
  else if all.all fun e => (match e.edge.curve with | .circle _ b .. => (a.dot b).isZero | _ => false) then
    -- Circles round the tube: each at a turn about the axis.
    let first := match all with
      | e :: _ => (match e.edge.curve with | .circle o .. => o - c | _ => a)
      | [] => a
    let side := a.cross first
    next false (all.map fun (e : Coedge) =>
      match e.edge.curve with
      | .circle o b .. =>
        let w := o - c
        let at_ : Surd × Surd := (w.dot first / (R * R), w.dot side / (R * R * len))
        -- (Up the outside of the tube the circle's own axis is against the way round.)
        (at_, decide (go e = decide ((b.dot (a.cross w)).sign > 0)))
      | _ => ((1, 0), true))
  else throw "a torus's face between circles of two kinds is not measured"

/-- An area known but for so many times the whole surface's: more than none of it and less than all, with how many
times the whole was taken off. -/
def overWhole (what : String) (whole sum : Val) : Res (Val × Int) := do
  let v := sum.enclose
  let w := whole.enclose
  let less := fun (k : Int) => sum - Val.ofSurd (Surd.ofRat k) * whole
  let k := (v.lo / (if v.lo < 0 then w.lo else w.hi)).floor
  let more := (v.hi / (if v.hi < 0 then w.hi else w.lo)).floor
  -- (Too near so many wholes to tell: by what is left over them.)
  let over : Iv := if k = more then Iv.ofRat (-1) else (less more).enclose
  if over.hasZero then throw s!"a face on {what} too near nothing or the whole of it"
  let k := if over.lo > 0 then more else k
  return (less k, k)

/-- The integrals of `r (R + r cos v)` and `r (r + R cos v) (R + r cos v)` up to a turn `v`, given with its cosine and sine. -/
def ringTo (R r : Surd) (v : Val) (at_ : Surd × Surd) : Val × Val :=
  (Val.ofSurd (R * r) * v + Val.ofSurd (r * r * at_.2),
    Val.ofSurd (Surd.ofRat (3 / 2) * R * r * r) * v + Val.ofSurd (r * ((R * R + r * r) * at_.2 + R * r * at_.2 * at_.1 / 2)))

/-- The area of a ring's face with corners, the integral of `(x - c) · n` over it as if it looked out, and its parts. With `u`
the turn about the axis and `v` the turn round the tube, up the outside of it, these are integrals over `du dv`, so by
Green's theorem of the two of `ringTo`, over `-du`, round the edges.
`v` goes from `-tip` to `tip`: to the axis where the ring comes to it, and else all round, where a turn more of `v` at a loop
makes them so much more as so many whole rings are. -/
def ringPatch (f : Face) (c a : P3) (len R r : Surd) : Res (Val × Val × Int) := do
  let split := (R - r).sign > 0
  let tip : Surd × Surd ← if split then pure (-1, 0) else
    pure (-(R / r), ← rootOf "where a torus meets its axis" (1 - R * R / (r * r)))
  let add := fun (x y : Val × Val) => (x.1 + y.1, x.2 + y.2)
  let by_ := fun (t : Val) (x : Val × Val) => (t * x.1, t * x.2)
  let loops ← f.loops.mapM fun l => do
    -- Along each edge, and about the axis at a corner on it: the turn, and where round the tube if it is about the axis.
    let steps ← (l.zip (l.drop 1 ++ l.take 1)).mapM fun (e, next) => do
      let some (m, u, w) := e.edge.curve.frame? | throw "a line on a torus"
      let b := u.cross w
      let o := m - c
      if a.parallel b then
        let rho ← rootOf "a torus's circle" (u.dot u)
        return [(some ((rho - R) / r, a.dot o / (len * r)), turnAbout a e)]
      else if !((a.dot b).isZero && (a.dot o).isZero && (o.dot o - R * R).isZero) then
        throw "a torus's face with an edge that runs aslant on it is not measured"
      let up := ((b.dot (a.cross o)).sign < 0) = e.fwd
      let along := (none, if up = e.fwd then e.sweep else -e.sweep)
      let some (_, p) := e.ends | return [along]
      let some (m, _) := next.edge.curve.frame? | throw "a line on a torus"
      if !((p - c).cross a).isZero then return [along]
      -- (The face is on the left, seen from out of it: under the edge there, and over one at the bottom.)
      let on := fun (x y : P3) => Coedge.angle (1, 0) (x.dot y / (R * R), (a.cross x).dot y / (R * R * len))
      return [along, (some (tip.1, if up then tip.2 else -tip.2), if up = f.out then -(on (m - c) o) else on o (m - c))]
    let steps := steps.flatten
    let some i := steps.findIdx? (·.1.isSome) | throw "a torus's face with corners and no edge about its axis"
    if !(Val.sum (steps.filterMap fun (at_, t) => if at_.isNone then some t else none)).isZero then
      throw "a torus's face with corners that runs round its tube is not measured"
    let start := (steps[i]?.bind (·.1)).getD tip
    let (_, sums) := (steps.drop i ++ steps.take i).foldl (init := (signed (start.2.sign ≥ 0) (Val.acos start.1), ((0, 0) : Val × Val)))
      fun (v, sums) (at_, t) => match at_ with
        | none => (v + t, sums)
        | some at_ => (v, add sums (by_ (-t) (ringTo R r v at_)))
    let about := Val.sum (steps.filterMap fun (at_, t) => at_.map fun _ => t)
    if !([0, 2 * Val.pi, -(2 * Val.pi)].any fun t => (about - t).isZero) then throw "a loop on a torus does not close"
    return (sums, about)
  -- (A loop that does not run round the axis is a hole, or the whole edge of a part.)
  let (flat, round) := loops.partition (·.2.isZero)
  let own := flat.filter fun l => (signed f.out l.1.1).enclose.lo > 0
  let net := Val.sum (round.map (·.2))
  -- What runs round it, with no other way about, goes on to the axis.
  let close ← if net.isZero then pure (0, 0) else if split then throw "a torus's face open round" else
    let top := (net.enclose.lo > 0) = f.out
    pure (by_ net (ringTo R r (signed top (Val.acos tip.1)) (tip.1, if top then tip.2 else -tip.2)))
  let (area, about) := loops.foldl (fun x l => add x l.1) close
  let whole := by_ (4 * Val.pi) (ringTo R r (Val.acos tip.1) tip)
  let (area, k) ← overWhole "a ring" whole.1 (signed f.out area)
  return (area, signed f.out about - Val.ofSurd (Surd.ofRat k) * whole.2,
    max 1 (own.length + (if split then round.length else round.length + 1) / 2))

/-- Whether all its edges lie in one plane through `c`, and it is to one side only of each. Of a surface that is its own image
through `c`, the face is then the half to one side of that plane: the other half is its image. (An edge it is to both sides of, as
where another surface only touches it, is a slit and parts nothing.) -/
def halved (f : Face) (c : P3) : Bool :=
  let all := f.loops.flatten
  all.all (fun e => (all.filter fun d => { d with fwd := e.fwd }.is e).length = 1) && match all.mapM (fun e => match e.edge.curve with
    | .beside c u w _ => some (c, u, w)
    | g => g.frame?) with
  | some l@((_, u, w) :: _) => let n := u.cross w; l.all fun (o, u, w) => n.parallel (u.cross w) && (n.dot (o - c)).isZero
  | _ => false

/-- Of a saddle as steep both ways, scaled so that it is `high` over its middle: what is over the triangle from the place under
the middle, by the foot of a side `off` from it (to its left or not), to `t` along that side, `∫₀ᵗ off (far³ - high³) / (off² + t²)`,
`far² = near² + t²`, `near² = high² + off²` (`edgeArea_deriv`, `sideArea_spec`). -/
def sideArea (high off near t : Surd) : Res Val := do
  let signOf := fun (x : Surd) => Surd.ofRat x.sign
  if off.isZero || t.isZero then return (0 : Val)
  let far ← rootOf "a saddle's corner" (near * near + t * t)
  let round := Val.acos ((off * off * far + high * t * t) / ((off * off + t * t) * near))
  return Val.ofSurd (off * t * far / 2) + Val.ofSurd (off * signOf t * (near * near / 2 + high * high)) * Val.acosh (far / near) -
    Val.ofSurd (signOf t * signOf off * high * high * high) * round

/-- The area of a saddle's face between lines of its own, and what `(x - c) · n dA` comes to over it. At `x` and `y` of it `n dA` is
`u × v + x u × w - y v × w`, and that goes over a plane as they do: the area is how far from the middle the places of the one part of
that plane are, all over it, which its sides tell one by one, each with the place nearest to the middle. -/
def ruled (f : Face) (c u v w : P3) : Res (Val × Val) := do
  let det := (u.cross v).dot w
  let signOf := fun (x : Surd) => Surd.ofRat x.sign
  let up ← rootOf "a saddle's way up" (w.dot w)
  let high := det.abs / up
  let foot := w.smul (det / w.dot w)
  let edges ← f.loops.flatten.mapM fun e => do
    let some (p, q) := e.ends | throw "a saddle's edge with no ends"
    let place := fun (p : P3) => let (x, y, _) := Surf.shares u v w (p - c); (x, y)
    let normal := fun ((x, y) : Surd × Surd) => u.cross v + (u.cross w).smul x - (v.cross w).smul y
    let (a, b) := (place p, place q)
    let (p, q) := (normal a - foot, normal b - foot)
    let way := q - p
    let len ← rootOf "a saddle's edge" (way.dot way)
    -- How far the side is from the place nearest to the middle, which is to its left or not, and from that how far along it its ends are.
    let off := -(w.dot (p.cross way)) / (up * len) * signOf det
    let near ← rootOf "a saddle's edge" (high * high + off * off)
    let upTo := fun (p : P3) => sideArea high off near (p.dot way / len)
    let (x, y) := (a.1 + b.1, b.2 - a.2)
    -- (`∫∫ x y` by the sides: one along which `x` stays, or `y`.)
    return ((← upTo q) - (← upTo p), x * x * (b.2 + a.2) * y / 16)
  let third := Surd.ofRat (1 / 3)
  return (signed f.out (Val.ofSurd (third / (det * up)) * Val.sum (edges.map (·.1))), signed f.out (Val.ofSurd (-det * (edges.map (·.2)).foldl (· + ·) 0)))

def measure (f : Face) : Res Part := do
  let crossings ← f.loops.mapM runs
  let traced := crossings.flatMap (·.2)
  if !traced.isEmpty && !(f.surf matches .cyl .. | .cone .. | .sphere .. | .saddle ..) then
    throw s!"a {f.surf.kind}'s face with a crossing for an edge is not measured"
  let all := crossings.flatMap (·.1)
  -- (Whether each runs round an axis, which the turns of its edges about it come to as a whole: nothing, or a full one.)
  let vs ← f.loops.mapM loopMoment
  let vector : V3 Val := ⟨Val.sum (vs.map (·.x)), Val.sum (vs.map (·.y)), Val.sum (vs.map (·.z))⟩
  match f.surf with
  | .plane n d =>
    let len ← rootOf "a plane's normal" (n.dot n)
    let up := fun (v : V3 Val) => signed f.out (v.dot (V3.of (n.smul len.inv)))
    let outer ← f.loops.filterM fun l => do
      let v ← l.mapM Coedge.moment
      return (Val.sum (v.map up)).enclose.lo > 0
    return ⟨vector, up vector, 0, n.smul (d / n.dot n), outer.length⟩
  | .cyl c a r2 =>
    let r ← rootOf "a cylinder's radius" r2
    let len ← rootOf "a cylinder's axis" (a.dot a)
    let runs ← crossings.mapM fun (_, l) => l.mapM fun x => return (← x.about f.surf).2
    let area := signed f.out (-(Val.ofSurd r * (Val.sum (all.map (heightTurn c a len)) + Val.sum (runs.flatten.map (·.plain)))))
    let round := (crossings.zip runs).map fun ((l, _), own) => !(Val.sum (l.map (turnAbout a) ++ own.map (·.turn))).enclose.hasZero
    return ⟨vector, area, signed f.out (r * area), c, bands round false⟩
  | .cone c a k2 =>
    -- (Its normal leans back by one angle all over, so the vector area tells the area.)
    let sin ← rootOf "a cone's angle" (k2 / (1 + k2) * a.dot a)
    let area := signed f.out (-(vector.dot (V3.of (a.smul sin.inv))))
    return ⟨vector, area, 0, c, bands (← f.loops.mapM (goesRound c a)) true⟩
  | .quad c a p q s =>
    -- (x - c) · n dA = (ρ² - h ρρ') dh to a radian round, `ρ²` a square in `h`.
    let a2 := a.dot a
    let len ← rootOf "a quadric's axis" a2
    -- (Along an edge in a plane through the axis it does not turn: by Green's theorem, in the height and the turn, it adds nothing.)
    let flat := fun (o n : P3) => (n.dot a).isZero && (n.dot (o - c)).isZero
    let meridian := fun (g : Curve) => match g with
      | .line p v => ((a.cross v).dot (p - c)).isZero
      | .bow o u w _ => flat o (u.cross w)
      | g => (g.frame?.map fun (o, u, w) => flat o (u.cross w)).getD false
    let rounds ← (all.filter (!meridian ·.edge.curve)).mapM fun e => match e.edge.curve with
      | .circle o b .. => if a.parallel b && ((o - c).cross a).isZero then .ok (a.dot (o - c) / a2, turnAbout a e)
        else throw "a quadric's face with a circle aslant on it is not measured"
      | _ => throw "a quadric's face with an edge aslant on it is not measured"
    if rounds.isEmpty && !all.isEmpty then throw "a quadric's face between its own sections alone is not measured"
    -- Where it comes to its axis: `low` and `high` the two heights.
    let (low, high) ← do
      if s.isZero then pure (-(p / q), -(p / q)) else
        let root := (q * q - 4 * p * s)
        if root.sign < 0 then pure (0, 0) else
          let root ← rootOf "a quadric's vertex" root
          let x := (-q - root) / (2 * s); let y := (-q + root) / (2 * s)
          pure (if (x - y).sign < 0 then (x, y) else (y, x))
    let turn := (Val.sum (rounds.map (·.2)))
    -- (An edge with the face above it runs forward about the axis, seen from out of it: that
    -- face is closed above by a vertex, and one below its edge by one below.)
    let tips : List (Surd × Bool) :=
      if all.isEmpty then [(high, true), (low, false)]
      else if turn.terms.isEmpty then []
      else if (turn.enclose.lo > 0) = f.out then [((if s.sign > 0 then low else high), true)]
      else [((if s.sign > 0 then high else low), false)]
    -- What is so much `up` to a height, to a radian round, all over the face.
    let over := fun (up : Surd → Res Val) => do
      let edges ← rounds.mapM fun (h, t) => do return (← up h) * t
      let ends ← tips.mapM fun (h, top) => do return signed top (← up h)
      -- (A tip closes as much of a turn as its edges go round, all of one where it has none.)
      let whole := if all.isEmpty then 2 * Val.pi else signed (turn.enclose.lo > 0) turn
      return -(Val.sum edges) + signed f.out (whole * Val.sum ends)
    -- ∫ p + q h + s h² - h (q / 2 + s h) dh
    let about ← over fun h => .ok (Val.ofSurd (p * h + q * h * h / 4))
    -- ρ √(a² + ρ'²) dh: the root of a square in `h`.
    let area := over (rootSum (s * (a2 + s)) (q * (a2 + s)) (a2 * p + q * q / 4))
    return ⟨vector, area.toOption.map (signed f.out), Val.ofSurd len * about, c, bands (f.loops.map (round a)) true⟩
  | .tube c u w =>
    let a := u.cross w
    let len ← rootOf "an elliptic cylinder's axis" (a.dot a)
    -- (x - c) · n dA is |u × w| to a radian and a length.
    let area := do return signed f.out (-(Val.sum (← all.mapM (heightAlong c u w))))
    return ⟨vector, area.toOption, -(Val.ofSurd len * Val.sum (all.map (heightTurn c a len))), c, bands (f.loops.map (round a)) false⟩
  | .trough c u w =>
    let a := u.cross w
    let len ← rootOf "a parabolic cylinder's axis" (a.dot a)
    -- (x - c) · n dA is t² |u × w| to a length of the axis.
    let loops ← f.loops.mapM fun l => do
      let l ← l.mapM (heightOver c u w)
      return (signed f.out (-(Val.sum (l.map (·.1)))), -(len * (l.map (·.2)).foldl (· + ·) 0))
    return ⟨vector, some (Val.sum (loops.map (·.1))), Val.sum (loops.map fun l => Val.ofSurd l.2), c, (loops.filter (·.1.enclose.lo > 0)).length⟩
  | .wall c v w _ =>
    let loops ← f.loops.mapM (·.mapM (heightCubed c v w))
    let sum := fun (l : List Surd) => l.foldl (· + ·) 0
    let plain := loops.map fun l => sum (l.map (·.1))
    let way := Surd.ofRat (sum plain).sign
    let area := (loops.flatten.mapM fun ((_, _, x) : Surd × Surd × Option Surd) => x).map fun l => Val.ofSurd (way * sum l)
    return ⟨vector, area, Val.ofSurd (-(sum (loops.flatten.map (·.2.1)))), c, (plain.filter fun x => (way * x).sign > 0).length⟩
  | .horn c u w m =>
    -- (An edge that has the tip to its left goes with the foot's way round, if the tip is under it.)
    let way : Surd := if ((u.cross w).dot m).sign > 0 then 1 else -1
    let area := Val.sum (← all.mapM (sliceFrom c u w m))
    -- (No loop on it goes round its axis: that lies on it, and a loop on it that misses it is on one side of it.)
    return ⟨vector, some (signed f.out (Val.ofSurd (-way) * area)), 0, c, if f.loops.length = 1 then 1 else bands (f.loops.map fun _ => false) true⟩
  | .spun c a q =>
    -- By its section, `ρ` and how high it is in true lengths: of `ρ dl` and of `ρ (ρ dh - h dρ)`, all round.
    let len ← rootOf "a turned conic's axis" (a.dot a)
    let (g, inward) ← Surf.profile (vec 0 0 0) (vec 0 0 len) q (vec 1 0 0)
    let out := f.out != inward
    let rims ← all.mapM fun e => do
      let (.circle o b _ _ r2, none) := ((e.edge.curve, e.edge.ends) : Curve × _) | throw "a turned conic's face with corners is not measured"
      -- (And whether the face is on from it, the way the section goes.)
      return ((vec (← rootOf "a turned conic's circle" r2) 0 (a.dot (o - c) / len) : P3), decide ((e.fwd = out) = decide ((a.dot b).sign > 0)))
    let times := fun (k : Surd) (v : Res Val) => if k.isZero then (.ok 0 : Res Val) else v.map (Val.ofSurd k * ·)
    let parts : List (Val × Val) ← match g with
      | .ellipse m u w =>
        let turn := fun (p : P3) => (((p - m).dot u / u.dot u, (p - m).dot w / w.dot w) : Turn)
        let stops := (rims.filter (!·.2)).map fun x => turn x.1
        let starts := (rims.filter (·.2)).map fun x => turn x.1
        if starts.length ≠ stops.length then throw "a turned conic's face open round"
        -- (All the way round, where nothing bounds it.)
        let ways ← if starts.isEmpty then pure [((1, 0), (-1, 0)), ((-1, 0), (1, 0))] else starts.mapM fun s => do
          let t :: _ := sortBy (fun x y => turnLt (turnFrom s x) (turnFrom s y)) stops | throw "a turned conic's face open round"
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
          let [(s, true), (t, false)] := l | throw "a turned conic's face open round"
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
    -- By its section: `ρ`, and how high it is in true lengths, as polynomials of the cubic's `t`. Of `ρ |c'| dt` and of `ρ (ρ h' - h ρ') dt`,
    -- all round: from each rim the way the face goes on, to the next rim or to where the cubic comes to the axis, and the face closes
    -- over it there.
    let len ← rootOf "a turned cubic's axis" (a.dot a)
    let cube := fun (x : Surd × Surd → Surd) => Poly.trim [x o, b * x k, x g, x k]
    let (rho, high) := (cube (·.1), (cube (·.2)).mul (Poly.const len))
    let det := g.1 * k.2 - g.2 * k.1
    -- (Whether the face's outside is to the right of the way the cubic goes: so on either side of where it crosses itself.)
    let right := fun (t : Surd) => decide ((t * t + b).sign * det.sign < 0) == f.out
    let rims ← all.mapM fun e => do
      let (.circle m _ u w r2, none) := ((e.edge.curve, e.edge.ends) : Curve × _) | throw "a turned cubic's face with corners is not measured"
      let some t := Surf.latheAt o g k b (← rootOf "a turned cubic's circle" r2) (a.dot (m - c) / a.dot a)
        | throw "a turned cubic's face from where its cubic crosses itself is not measured"
      -- (On the way the cubic goes from there, if the rim goes round the axis that way of the face's outside.)
      return (t, some (decide (((if e.fwd then 1 else -1) * (a.dot (u.cross w)).sign > (0 : Int)) == right t)))
    let poles := (← solved (rho.degree + 1) rho).map ((·, (none : Option Bool)))
    let events := sortBy (fun x y => x.1.lt y.1) (rims ++ poles)
    let pieces ← if rims.isEmpty then
        match ((poles.zip (poles.drop 1)).filter fun ((s, _), (t, _)) => (rho.eval ((s + t) / 2)).sign > 0) with
        | [((s, _), (t, _))] => pure [(s, t)]
        | _ => throw "a turned cubic's face with no rim is not measured"
      else do
        if events.head?.any (·.2 == some false) || events.getLast?.any (·.2 == some true) then throw "a turned cubic's face open along it"
        (events.zip (events.drop 1)).filterMapM fun ((s, x), (t, y)) => do
          if x == some true && y == some true || x == some false && y == some false then throw "a turned cubic's face open along it"
          return if x == some true || y == some false then some (s, t) else none
    let (drho, dhigh) := (rho.deriv, high.deriv)
    let speed := (drho.mul drho).add (dhigh.mul dhigh)
    let parts ← pieces.mapM fun (s, t) => do
      if b.sign < 0 then
        let r ← rootOf "where a cubic crosses itself" (-b)
        if [r, -r].any fun x => s.lt x && x.lt t then throw "a turned cubic's face past where its cubic crosses itself is not measured"
      let about := (rho.mul ((rho.mul dhigh).sub (high.mul drho))).over s t
      -- (Its length where how fast it goes is a square: by the parts between where that is nothing.)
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
    -- A quarter of the ball's round from the ellipse to the way of its middle: by how long each place's parallel is, and for the volume
    -- by how far that goes along the way out there, all round `2 A + s L` and up and down.
    let heights := all.filterMap fun e => match e.edge.curve, e.edge.ends with
      | .beside o .., none | .ellipse o .., none => some (a.dot (o - c) / a.dot a)
      | _, _ => none
    let end_ := fun (t : Surd) => (1 - t * t).isZero
    -- (Or two, from as far under the ellipse as over it.)
    let quarters : Surd ← match heights with
      | [x, y] =>
        if x.isZero && end_ y || y.isZero && end_ x then .ok 1 else if end_ x && (x + y).isZero then .ok 2 else
          throw "a round along an ellipse that is not a quarter of one is not measured"
      | _ => throw "a round along an ellipse that does not end above and below is not measured"
    if all.length ≠ 2 then throw "a round along an ellipse that does not end above and below is not measured"
    let r ← rootOf "a round's radius" (a.dot a)
    let (l, plate) ← besideOf u w 0
    let way : Surd := if outer then 1 else -1
    let q := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
    let area := Val.ofSurd r * (q (1 / 2) * Val.pi * l + Val.ofSurd (way * r) * Val.pi * (Val.pi - 2))
    let about := Val.ofSurd (-r) * (Val.ofSurd (2 * way) * plate + Val.ofSurd r * l * (2 - q (3 / 4) * Val.pi) +
      Val.ofSurd (way * r * r) * Val.pi * (4 - q (3 / 2) * Val.pi))
    return ⟨vector, some (Val.ofSurd quarters * area), signed f.out (Val.ofSurd quarters * about), c, 1⟩
  | .eave c u w a =>
    -- Between two heights: with `d` so far out of its ellipse and `n` the way out there, its places less `c` go along its own way out by
    -- as much as the ellipse's do along `n`, which all round is twice the ellipse's area, and as long as that is to a radian more.
    let len ← rootOf "a slope's height" (a.dot a)
    let far ← rootOf "an ellipse's half axis" (u.dot u)
    if all.length ≠ 2 then throw "a slope round an ellipse that does not end above and below is not measured"
    let ends ← all.mapM fun e => match e.edge.curve, e.edge.ends with
      | .beside o u' w' _, none | .ellipse o u' w', none =>
        if !(u'.cross w').parallel a then throw "a slope round an ellipse that ends aslant is not measured" else
        .ok (a.dot (o - c) / len, ((a.dot (u'.cross w')).sign > 0) == e.fwd)
      | _, _ => throw "a slope round an ellipse that ends aslant is not measured"
    let (l, plate) ← besideOf u w 0
    let m := far / len
    let over := fun (up : Surd → Val) => -(Val.sum (ends.map fun (h, left) => if left then up h else -(up h)))
    let area := over fun h => Val.ofSurd h * l - Val.ofSurd (m * h * h) * Val.pi
    let steep ← rootOf "a slope's steepness" (1 + m * m)
    return ⟨vector, some (signed f.out (Val.ofSurd steep * area)), over fun h => Val.ofSurd (2 * h) * plate - Val.ofSurd (m * h * h / 2) * l, c,
      bands (f.loops.map fun _ => true) false⟩
  | .plate c u w s =>
    -- (Steiner, of a thing of no thickness: a plane through its middle halves it.)
    let half := f.halved c
    if !(all.isEmpty || half) then throw "a plate's parallel with an edge that is not about its middle is not measured"
    let share : Surd := if half then Surd.ofRat (1 / 2) else 1
    let (l, _) ← besideOf u w 0
    let plate := Val.ofSurd (← rootOf "an ellipse's area" (u.dot u * w.dot w)) * Val.pi
    let d := s * (← rootOf "an ellipse's half axis" (u.dot u))
    let area := 2 * plate + Val.ofSurd d * Val.pi * l + Val.ofSurd (4 * d * d) * Val.pi
    let volume := Val.ofSurd (2 * d) * plate + Val.ofSurd (d * d / 2) * Val.pi * l + Val.ofSurd (4 * d * d * d / 3) * Val.pi
    return ⟨vector, some (Val.ofSurd share * area), signed f.out (Val.ofSurd (3 * share) * volume), c, 1⟩
  | .husk c u v w long s =>
    if v.isZero then
      -- Between sections square across it: so much longer than its ellipse all along.
      let axis := u.cross w
      let len ← rootOf "an elliptic cylinder's axis" (axis.dot axis)
      let heights ← all.mapM fun e => match e.edge.curve, e.edge.ends with
        | .beside o u' w' _, none =>
          let h := axis.dot (o - c) / len
          .ok (if ((axis.dot (u'.cross w')).sign > 0) == e.fwd then h else -h)
        | _, _ => throw "a face on an elliptic cylinder's parallel that ends aslant is not measured"
      let high := Val.ofSurd (-(heights.foldl (· + ·) 0))
      let (l, section_) ← besideOf u w s
      return ⟨vector, some (signed f.out (high * l)), 2 * high * section_, c, bands (f.loops.map fun _ => true) false⟩
    if !all.isEmpty then throw "a part of a spheroid's parallel is not measured"
    -- From the spheroid's own by how far `d` out it is (Steiner): `V + S d + M d² + 4/3 π d³` and `S + 2 M d + 4 π d²`, `M` half of what
    -- its two bends come to all over it.
    let len := fun (a : P3) => rootOf "a spheroid's half axis" (a.dot a)
    let (a, c') := (← len u, ← len w)
    let d := s * (if long then c' else a)
    let off ← rootOf "a spheroid's focus" (a * a - c' * c').abs
    let part := if long then Val.acosh (c' / a) else Val.acos (c' / a)
    let mean := Val.ofSurd (2 * c') * Val.pi + Val.ofSurd (2 * a * a / off) * Val.pi * part
    let own := Val.ofSurd (2 * a * a) * Val.pi + Val.ofSurd (2 * a * c' * c' / off) * Val.pi * (if long then Val.acos (a / c') else Val.acosh (a / c'))
    let area := own + Val.ofSurd (2 * d) * mean + Val.ofSurd (4 * d * d) * Val.pi
    let volume := Val.ofSurd (4 * a * a * c' / 3) * Val.pi + Val.ofSurd d * own + Val.ofSurd (d * d) * mean + Val.ofSurd (4 * d * d * d / 3) * Val.pi
    return ⟨vector, some area, signed f.out (3 * volume), c, 1⟩
  | .egg c u v w =>
    -- (A plane through the middle halves it. How much of it another cuts off no integral here tells.)
    let half := f.halved c
    if !(all.isEmpty || half) then throw "an ellipsoid's face whose edge is not about its middle is not measured"
    let share : Surd := if half then Surd.ofRat (1 / 2) else 1
    let size := (u.cross v).dot w
    let size := if size.sign < 0 then -size else size
    let axes ← [u, v, w].mapM fun a => rootOf "an ellipsoid's half axis" (a.dot a)
    return ⟨vector, some (Val.ofSurd share * (← Val.ellipsoid axes)), signed f.out (Val.ofSurd (4 * size * share) * Val.pi), c, 1⟩
  | .saddle c u v w =>
    -- Over a plane across `w` it is as steep at any place as it is far from `c`: a ring about `c` there is measured as a
    -- surface of revolution's is. And `(x - c) · n dA` is what it is high, taken off: `∫ z ρ² / 4 dθ` in all from the middle out.
    if traced.isEmpty then
      let (area, about) ← ruled f c u v w
      return ⟨vector, some area, about, c, 1⟩
    let l2 := u.dot u
    if ![v.dot v - l2, u.dot v, v.dot w, w.dot u].all (·.isZero) then throw "a saddle's face that is not as steep both ways is not measured"
    -- (A line through the axis is a ray from it, and turns through nothing.)
    if !all.all fun e => match e.edge.curve with
        | .line p t => (((p - c).cross t).dot w).isZero
        | _ => false then
      throw "a saddle's face with an edge that is not about its middle is not measured"
    let k2 := w.dot w / (l2 * l2)
    let parts ← traced.mapM fun x => do
      let cyl := if x.a matches .cyl .. then x.a else x.b
      let (a, v) ← x.about cyl
      let off := (c - a.c).cross a.k
      if !(off.dot off).isZero then throw "a saddle's face with an edge that is not about its middle is not measured"
      let s2 := 1 + k2 * a.e.dot a.e
      let s ← rootOf "a saddle's slope" s2
      let up : Surd := if (a.k.dot w).sign > 0 then 1 else -1
      let high := v.plain - Val.ofSurd ((c - a.c).dot a.k) * v.turn
      return (Val.ofSurd (up * (s2 * s - 1) / (3 * k2)) * v.turn, Val.ofSurd (-(a.e.dot a.e) / 4) * high)
    return ⟨vector, signed f.out (Val.sum (parts.map (·.1))), signed f.out (Val.sum (parts.map (·.2))), c, 1⟩
  | .sphere c r2 =>
    let r ← rootOf "a ball's radius" r2
    let whole := Val.ofSurd (4 * r2) * Val.pi
    if f.loops.isEmpty then
      return ⟨vector, whole, signed f.out (r * whole), c, 1⟩
    -- On a ball: area = r² (2π - the edges' turning - the corners'), a loop at a time.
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
          if s = 0 && (i.dot o).sign < 0 then throw "a cusp on a ball"
          return signed (f.out = (s ≥ 0)) (r2 * turn)
        | _, _, _ => return 0
      return Val.ofSurd (2 * r2) * Val.pi - Val.sum edges - Val.sum corners
    -- The loops' own areas are the face's and whole balls more: so many are taken off.
    let (area, k) ← overWhole "a ball" whole (Val.sum loops)
    return ⟨vector, area, signed f.out (r * area), c, f.loops.length - k⟩
  | .torus c a R r =>
    let len ← rootOf "a torus's axis" (a.dot a)
    let ring := Val.ofSurd (2 * R * r) * Val.pi   -- the area to a radian round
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
  /-- Faces by kind of surface. -/
  faces : List (String × Int)
  edges : Nat
  vertices : Nat

def Brep.measure (b : Brep) : Res Report := do
  if !b.closed then throw "the boundary found does not close"
  let faces ← b.faces
  let parts ← faces.mapM fun f => do return (f.surf.kind, ← f.measure)
  let third := fun (p : Face.Part) =>
    Val.ofSurd (Surd.ofRat (1 / 3)) * ((V3.of p.centre).dot p.vector + p.about)
  -- (Of each kind there is, in the order they come.)
  let kinds := (parts.map (·.1)).eraseDups.filterMap fun k =>
    let n : Int := (parts.filter (·.1 = k)).foldl (fun n p => n + p.2.parts) 0
    if n = 0 then none else some (k, n)
  return ⟨Val.sum (parts.map fun p => third p.2), (parts.mapM fun (p : String × Face.Part) => p.2.area).map Val.sum, kinds,
    b.edges.length, (b.vertices faces).length⟩

/-- A recipe's measures. -/
def Solid.report (s : Solid) : Res Report := do (← Brep.make s).measure

/-- Solids brought together. Those that share volume are one. Those that share only area, touching, are one
too if `merge`, and else stay bodies of their own, each with a face there. Those that share less, an edge or a
point, are never one: they are bodies of their own either way. (Within one recipe, its boundary tells that.) -/
def Solid.unite (l : List Solid) (merge : Bool := true) : Res (List Solid) := do
  let join := fun (l : List Solid) => match l with | a :: rest => [rest.foldl (· ∪ ·) a] | [] => []
  if merge then return join l
  let meets ← (Brep.pairs l.zipIdx).filterMapM fun ((a, i), (b, j)) => do
    let c ← Brep.make (a ∩ b)
    return if c.edges.isEmpty && c.whole.isEmpty then none else some (i, j)
  let groups := shells l.length (l.zipIdx.map fun (_, i) =>
    (i, meets.zipIdx.filterMap fun ((a, b), k) => if a = i || b = i then some k else none))
  return groups.flatMap fun g => join (g.filterMap (l[·]?))

end LeanKernel
