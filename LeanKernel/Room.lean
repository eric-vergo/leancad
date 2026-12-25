import LeanKernel.Edit

/-!
# How large a change along an edge can be

In this file we read off the faces beside an edge how far they go on from it. A round of radius `r` takes a strip of each of
the two faces, and so does a chamfer, so where a face ends there is no room for a larger one. This is worked out from the
boundary alone, before anything is made, for straight edges between flat faces and for circles on a flat face or about a
cylinder's or a cone's axis. It tells a size to try, and not that this size can be made: that is for the operation to say.

## Main definitions

* `LeanKernel.Brep.gap`: how far a face goes on from one of its edges until another comes.
* `LeanKernel.Brep.roundRoom`, `LeanKernel.Brep.bevelRoom`: the largest radius, and the largest sizes of a chamfer, that the faces
  leave room for.
* `LeanKernel.Brep.crowded`: whether changes along two edges would touch or cross on a face.
* `LeanKernel.fitting`: a refusal with a smaller size that can be made.

## Tags

fillet, chamfer, radius, limit
-/

namespace LeanKernel

/-- The smaller of two numbers, where there are any. -/
def least (a b : Option Surd) : Option Surd :=
  match a, b with
  | some a, some b => some (if b.lt a then b else a)
  | a, b => a.or b

namespace Brep
open Solid

/-- `b.gap e u h` is how far the face `u` of the edge `e` goes on from `e`, square to it, until the edge `h` of that
face comes, over the length of `e`. It is none where `h` does not lie beside `e`, as an edge that starts at its end
does not, and where it is not told. -/
def gap (b : Brep) (e : Edge) (u : Use) (h : Edge) : Option Surd := do
  if e.is h || !h.uses.any (fun w => w.surf = u.surf && w.out == u.out) then none
  if e.corners.any h.corners.contains then none
  let at_ ← match e.curve, e.ends with
    | .line .., some (.t x, .t y) => some (Curve.At.t ((x + y) * Surd.ofRat (1 / 2)))
    | .circle .., some (x, _) => some x
    | .circle .., none => some (.turn 1 0)
    | _, _ => none
  let p := e.curve.point at_
  let (s, _, i) ← (Solid.beside b e p (e.curve.way at_) u).toOption
  let positive := fun (x : Surd) => if x.sign > 0 then some x else none
  let root := fun (x : Surd) => (rootOf "a distance" x).toOption
  match e.curve, e.ends, s with
  | .line .., some (x, y), .plane .. =>
    let (p, q) := (e.curve.point x, e.curve.point y)
    let v := (q - p).smul ((q - p).dot (q - p)).inv
    let seen := fun (z : P3) => ((v.dot (z - p), i.dot (z - p)) : P2)
    let within := fun (a : P2) => a.1.sign ≥ 0 && (a.1 - 1).sign ≤ 0
    match h.curve, h.ends with
    | .line .., some (z, w) =>
      let (a, c) := (seen (h.curve.point z), seen (h.curve.point w))
      let (a, c) := if c.1.lt a.1 then (c, a) else (a, c)
      if c.1.sign ≤ 0 || (a.1 - 1).sign ≥ 0 then none
      let deep := fun (x : Surd) => if a.1 == c.1 then a.2 else a.2 + (c.2 - a.2) * ((x - a.1) / (c.1 - a.1))
      let lo := deep (if a.1.sign < 0 then 0 else a.1)
      let hi := if a.1 == c.1 then c.2 else deep (if (c.1 - 1).sign > 0 then 1 else c.1)
      positive (if hi.lt lo then hi else lo)
    | .circle c _ _ _ r2, ends =>
      let near := c - i.smul (← root r2)
      let stops := [p, q].flatMap fun z => match h.curve.meets (.plane v (v.dot z)) with
        | .ok (some l) => l.map h.curve.point
        | _ => []
      let on := (near :: stops).filter (Edge.overlaps.holds h)
      let tips := (ends.map fun (z, w) => [h.curve.point z, h.curve.point w]).getD []
      ((on ++ tips).map seen |>.filter within).foldl (fun m a => least m (positive a.2)) none
    | _, _ => none
  | .circle c a _ _ r2, _, .plane .. =>
    let r ← root r2
    let outward := (i.dot (p - c)).sign > 0
    let off := fun (z : P3) => root ((z - c).dot (z - c))
    match h.curve, h.ends with
    | .line .., some (z, w) =>
      let (z, w) := (h.curve.point z, h.curve.point w)
      if !outward then
        let (x, y) := (← off z, ← off w)
        positive (r - if x.lt y then y else x)
      else
        let v := w - z
        let k := (c - z).dot v / v.dot v
        positive ((← off (z + v.smul (if k.sign < 0 then 0 else if (k - 1).sign > 0 then 1 else k))) - r)
    | .circle c' a' _ _ r2', _ =>
      if !a.parallel a' then none
      let (d, r') := (← off c', ← root r2')
      positive (if !outward then r - (d + r') else if r'.lt d then d - r' - r else r' - d - r)
    | _, _ => none
  | .circle c a .., _, .cyl .. | .circle c a .., _, .cone .. => match h.curve with
    | .circle c' a' .. =>
      -- On a cone the way along the face has only a part along the axis.
      let along := if s matches .cyl .. then 1 else i.dot (a.smul (i.dot a / a.dot a))
      if a.parallel a' then positive (i.dot (c' - c) / along) else none
    | _ => none
  | _, _, _ => none

/-- `b.strip e` is how wide a strip a round of radius 1 along the edge `e` takes of each of its two faces: `1 / tan (θ
/ 2)` for faces that meet at the angle `θ`. -/
def strip (b : Brep) (e : Edge) : Option Surd := do
  let [u, v] := e.uses | none
  let at_ ← match e.curve, e.ends with
    | .line .., some (.t x, .t y) => some (Curve.At.t ((x + y) * Surd.ofRat (1 / 2)))
    | _, some (x, _) => some x
    | .circle .., none => some (.turn 1 0)
    | _, _ => none
  let p := e.curve.point at_
  let (_, _, i) ← (Solid.beside b e p (e.curve.way at_) u).toOption
  let (_, _, j) ← (Solid.beside b e p (e.curve.way at_) v).toOption
  let cos := i.dot j
  let sin ← (rootOf "a sine" (1 - cos * cos)).toOption
  if sin.isZero then none else some ((1 + cos) / sin)

/-- `b.roomFor l size` is the largest `k` for which strips of the faces beside the edges `l`, each `k` times as wide
as `size` says, do not reach another edge of the face, nor the strip of another edge of `l`, and on a disc not its
centre. The number `size` is asked for an edge and which of its faces it is. -/
def roomFor (b : Brep) (l : List Edge) (size : Edge → Use → Option Surd) : Option Surd :=
  l.foldl (init := none) fun m e => e.uses.foldl (init := m) fun m u => match size e u with
    | none => m
    | some w =>
      if w.sign ≤ 0 then m else
      let m := match e.curve, b.surfs[u.surf]? with
        | .circle c a _ _ r2, some s@(.plane ..) =>
          let at_ := (e.ends.map (·.1)).getD (.turn 1 0)
          let p := e.curve.point at_
          let inward := (Solid.beside b e p (e.curve.way at_) u).toOption.any fun (_, _, i) => (i.dot (p - c)).sign < 0
          if inward && (s.grad p).parallel a then least m ((rootOf "a radius" r2).toOption.map (· / w)) else m
        | _, _ => m
      b.edges.foldl (init := m) fun m h => match b.gap e u h with
        | none => m
        | some g =>
          let too := if l.any (·.is h) then (h.uses.find? fun v => v.surf = u.surf && v.out == u.out).bind (size h) else none
          least m (some (g / (w + too.getD 0)))

/-- The largest radius that the faces beside the edges `l` leave room for, where it is told. -/
def roundRoom (b : Brep) (l : List Edge) : Option Surd :=
  let wide := l.map fun e => (e, b.strip e)
  b.roomFor l fun e _ => (wide.find? (·.1.is e)).bind (·.2)

/-- The largest sizes, on the face for which `first` holds and on the other one, that the faces beside the edges `l`
leave room for, each where it is told. The two are the same where `first` holds for none. -/
def bevelRoom (b : Brep) (l : List Edge) (first : Option (Use → Bool)) : Option Surd × Option Surd :=
  match first with
  | none => let m := b.roomFor l fun _ _ => some 1; (m, m)
  | some first =>
    (b.roomFor l fun _ u => if first u then some 1 else none, b.roomFor l fun _ u => if first u then none else some 1)

/-- `b.crowded l` is an edge of `l` on whose face the change along it comes up to that along another edge of `l`, or
past it, where one of the two is a rim and they do not run side by side, so that they touch in a point or cross. In
`l` each edge has how wide a strip the change takes of its faces. The number is what the sizes would have to be
multiplied by for the two just to touch. -/
def crowded (b : Brep) (l : List (Edge × Surd)) : Option (Edge × Surd) :=
  l.foldl (init := none) fun m (e, w) => l.foldl (init := m) fun m (h, w') =>
    let aside := match e.curve, h.curve with
      | .line .., .line .. => true
      | .circle c a .., .circle c' .. => ((c' - c).cross a).isZero
      | _, _ => false
    if aside then m else e.uses.foldl (init := m) fun m u => match b.gap e u h with
      | none => m
      | some g =>
        let k := g / (w + w')
        if k.sign > 0 && !(1 : Surd).lt k && !m.any (fun (_, k') => !k.lt k') then some (e, k) else m

end Brep

/-- `fitting e size told` is the refusal `e` with the words `told` and the numbers `size` of a smaller change, where
`made`, which makes that, is not refused. -/
def fitting (e : Refusal) (size : List Surd) (told : String) (made : Unit → Res Solid) : Refusal :=
  match made () with
  | .ok _ => { e with why := s!"{e.why}; {told}", operands := e.operands ++ size.map .number }
  | .error _ => e

end LeanKernel
