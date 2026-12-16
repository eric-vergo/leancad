import LeanKernel.Edit
import LeanKernel.Mould

/-!
# Fillets that meet other fillets

In this file we fillet edges whose fillets meet other fillets: across a face too narrow for the ball, at a vertex whose
third edge is left sharp, and with different radii at once.

A face whose two edges are both filleted, and on which the two fillets would overlap, leaves no room for the ball. The
ball then rolls directly from the face on one side to the face on the other, as if they were extended until they meet.
Where two fillets end at a vertex and the third edge there stays sharp, each fillet is extended past the vertex, and
the part beyond both is mitred.

## Main definitions

* `LeanKernel.Solid.Corner.over`: the edge that the ball rolls along across a face with no room for it.
* `LeanKernel.Solid.rounded`: a solid with some of its edges filleted.
* `LeanKernel.Net.roundedCommon`: the intersection of some bodies with the edges between them filleted.

## Tags

fillet, rolling ball, mitre, vertex
-/
namespace LeanKernel.Solid
open LeanKernel

/-- The squared distance between two points of a cross-section. -/
def apart2 (a b : P2) : Surd := dot2 (a.1 - b.1, a.2 - b.2) (a.1 - b.1, a.2 - b.2)

/-- `Side.meet p s q t` is where the sides `s` and `t` of a cross-section meet, each extended backwards past the edge
it starts at. The side `s` starts at `p`, and `t` starts at `q`. -/
def Side.meet (p : P2) (s : Side) (q : P2) (t : Side) : Res P2 := do
  let none_ := "a round with no room between its faces"
  -- `on a v c b` is the point nearer to `p` where the line through `a` along `v` is as far from `c` as `b` is.
  let on := fun (a v c b : P2) => (do
    let w : P2 := (a.1 - c.1, a.2 - c.2)
    let l ← Curve.roots (dot2 v v) (2 * dot2 w v) (dot2 w w - apart2 b c)
    match l.map (add2 a v) with
    | x :: rest => return rest.foldl (fun x y => if (apart2 y p - apart2 x p).sign < 0 then y else x) x
    | [] => throw none_ : Res P2)
  let x : P2 ← match s.centre, t.centre with
    | none, none =>
      let k := dot2 s.into t.out
      if k.isZero then throw none_ else pure (add2 p s.into (dot2 (q.1 - p.1, q.2 - p.2) t.out / k))
    | none, some c => on p s.into c q
    | some c, none => on q t.into c p
    | some c, some d =>
      -- The point lies on the radical line of the two circles.
      let n : P2 := (d.1 - c.1, d.2 - c.2)
      let k := (dot2 d d - dot2 c c + apart2 p c - apart2 q d) / 2
      on (add2 c n ((k - dot2 n c) / dot2 n n)) (-n.2, n.1) c p
  let back := fun (p : P2) (s : Side) => decide ((dot2 (x.1 - p.1, x.2 - p.2) s.into).sign < 0)
  if back p s && back q t then return x else throw none_

/-- `s.from_ p x` is the side `s`, which starts at `p`, as it is at another point `x` of it. -/
def Side.from_ (s : Side) (p x : P2) : Side :=
  match s.centre with
  | none => s
  | some c =>
    let w : P2 := (p.1 - c.1, p.2 - c.2); let v : P2 := (x.1 - c.1, x.2 - c.2)
    let k := (dot2 w w).inv
    let cos := dot2 w v * k; let sin := (w.1 * v.2 - w.2 * v.1) * k
    let turn := fun (a : P2) => ((a.1 * cos - a.2 * sin, a.1 * sin + a.2 * cos) : P2)
    { s with into := turn s.into, out := turn s.out }

/-- `c.seen d` is the edge `d`, which runs alongside `c`, with its cross-section in the coordinates of `c`. -/
def Corner.seen (c d : Corner) : Option Corner :=
  let (p, i, n) := c.frame; let (q, j, m) := d.frame
  let middle := q + j.smul d.at_.1 + m.smul d.at_.2
  let along := match c.ends with
    | some (x, y) => [x, y].all fun t => decide ((t.on.dot (middle - t.at_)).sign ≤ 0)
    | none => true
  let put := fun (way at_ : P2 → P2) =>
    let side := fun (s : Side) => (⟨way s.into, way s.out, s.centre.map at_⟩ : Side)
    some { d with at_ := at_ d.at_, first := side d.first, second := side d.second }
  if !along then none else
  match c.axis, d.axis with
  | none, none =>
    if !((i.cross n).parallel (j.cross m)) then none else
      let flat := fun (w : P3) => ((w.dot i, w.dot n) : P2)
      let way := fun (x : P2) => flat (j.smul x.1 + m.smul x.2)
      put way fun x => add2 (flat (q - p)) (way x) 1
  | some (_, a), some (_, b) =>
    if !(a.parallel b && a.parallel (q - p)) then none else
      let k := n.dot m
      put (fun x => (x.1, x.2 * k)) fun x => (x.1, (q - p).dot n + x.2 * k)
  | _, _ => none

/-- Let `c` and `d` be two edges with a face between them that has no room for a ball of radius `r`. Then `c.over d r`
is the single edge that the ball rolls along instead, where the faces on either side of that face would meet. -/
def Corner.over (c d : Corner) (r : Surd) : Res (Option Corner) := do
  if c.convex != d.convex then return none
  let some d := c.seen d | return none
  let w : P2 := (d.at_.1 - c.at_.1, d.at_.2 - c.at_.2)
  let level := fun (x : P2) => (x.1 * w.2 - x.2 * w.1).isZero
  let shared := fun (s t : Side) =>
    decide ((dot2 s.into w).sign > 0) && decide ((dot2 t.into w).sign < 0) && decide ((dot2 s.out t.out).sign > 0) &&
      s.centre == t.centre && match s.centre with
        | none => level s.into && level t.into
        | some o => apart2 c.at_ o == apart2 d.at_ o
  let sides := fun (c : Corner) => [(c.first, c.second), (c.second, c.first)]
  let all := (sides c).flatMap fun x => (sides d).map fun y => (x, y)
  let some ((s, s'), (t, t')) := all.find? fun (x, y) => shared x.1 y.1 | return none
  let (_, x, _) ← touching c.at_ s s' r c.convex
  let (_, y, _) ← touching d.at_ t t' r d.convex
  if (dot2 (y.1 - x.1, y.2 - x.2) w).sign ≥ 0 then return none
  let o ← Side.meet c.at_ s' d.at_ t'
  return some { c with at_ := o, first := s'.from_ c.at_ o, second := t'.from_ d.at_ o }

/-- `past k l` is the edges `l`, each with its radius, with those that have a face between them merged. -/
def past : Nat → List (Corner × Surd) → Res (List (Corner × Surd))
  | 0, l => return l
  | k + 1, l => do
    let found ← (Brep.pairs l.zipIdx).findSomeM? fun (a, b) => (do
      if a.1.2 != b.1.2 then return none
      return (← a.1.1.over b.1.1 a.1.2).map fun c => ((c, a.1.2), a.2, b.2) : Res (Option ((Corner × Surd) × Nat × Nat)))
    match found with
    | none => return l
    | some (c, i, j) => past k (c :: (l.zipIdx.filter fun x => x.2 != i && x.2 != j).map (·.1))

/-- `c.run t x y d far` is what a fillet between `x` and `y` of the cross-section, outside the disc `d`, removes or
fills around the end `t` of its edge, extended `far` to both sides. -/
def Corner.run (c : Corner) (t : Stop) (x y : P2) (d : Surf) (far : Surd) : Res Solid := do
  let ends := some ((⟨t.at_ - t.on.smul far, -t.on, [], []⟩ : Stop), (⟨t.at_ + t.on.smul far, t.on, [], []⟩ : Stop))
  match ← Corner.apply { c with convex := false, ends := ends } (unions []) x y (some d) with
  -- We take the piece on its own, without what it was added to.
  | .union _ piece => return piece
  | s => return s

/-- One end of a filleted straight edge between planar faces. -/
structure Tip where
  at_ : P3
  /-- `on` is the direction onward out of the edge, and `out` holds the faces' outward normals. -/
  on : P3
  out : List P3
  convex : Bool
  r : Surd
  /-- The squared distance from the edge to where the fillet begins. -/
  reach : Surd
  /-- `run d` is the fillet extended `d` past the end. -/
  run : Surd → Res Solid

/-- `s.rounded radius` fillets the edges of `s`, each to the radius given for its midpoint, if there is one. The
fillets also cross a face with no room for the ball. A vertex of three alike edges gets a sphere, and at a vertex of two
the fillets are mitred. -/
def rounded (s : Solid) (radius : P3 → Option Surd) : Res Solid := do
  let l ← corners' (← Brep.make s) (fun p => (radius p).isSome) fun _ => false
  let l := l.filterMap fun c =>
    let (o, i, n) := c.frame
    (radius (o + i.smul c.at_.1 + n.smul c.at_.2)).map fun r => (c, r)
  let l ← (← past l.length l).mapM fun (c, r) => do
    let (o, x, y) ← touching c.at_ c.first c.second r c.convex
    return (c, r, x, y, ← c.disc o r)
  let s ← l.foldlM (init := s) fun s (c, _, x, y, d) => c.apply s x y (some d)
  let most := fun (a b : Surd) => if (a - b).sign > 0 then a else b
  let tips : List Tip := l.flatMap fun (c, r, x, y, d) =>
    match c.ends, c.axis, c.first.centre, c.second.centre with
    | some (a, b), none, none, none =>
      let (_, i, n) := c.frame
      let way := fun (v : P2) => i.smul v.1 + n.smul v.2
      [a, b].map fun t => ⟨t.at_ + way c.at_, t.on, [way c.first.out, way c.second.out], c.convex, r,
        most (apart2 x c.at_) (apart2 y c.at_), c.run t x y d⟩
    | _, _, _, _ => []
  let places := tips.foldl (fun acc t => if acc.contains t.at_ then acc else t.at_ :: acc) ([] : List P3)
  places.foldlM (init := s) fun s p => do
    let here := tips.filter fun t => t.at_ == p
    let put := fun (t : Tip) (x : Solid) => if t.convex then s \ x else s ∪ x
    match here with
    | [a, b] =>
      let across := a.on.cross b.on
      if a.convex != b.convex || across.isZero || !(a.out.any fun n => b.out.contains n) then return s
      -- Both fillets lie within this distance along either edge, which we get from the squared sine of the angle
      -- between the edges.
      let sin2 := across.dot across / (a.on.dot a.on * b.on.dot b.on)
      let far := fun (t : Tip) => Surd.ofRat (Iv.sqrtHi (up (4 * most a.reach b.reach / (sin2 * sin2 * t.on.dot t.on))))
      let x ← a.run (far a)
      let y ← b.run (far b)
      return put a (x ∩ y)
    | [a, b, c] =>
      if a.convex != b.convex || a.convex != c.convex || a.r != b.r || a.r != c.r then return s
      let faces := (here.flatMap (·.out)).foldl (fun acc n => if acc.contains n then acc else n :: acc) ([] : List P3)
      match cornered p a.r a.convex faces (here.map (·.on)) with
      | some x => return put a x
      | none => return s
    | _ => return s

end LeanKernel.Solid

namespace LeanKernel.Net

/-- `s.outside` is everything not in the body `s`. Its convex edges become the complement's concave edges to fill. -/
def Shape.outside (s : Shape) : Shape := ⟨s.skins, fun p => -(s.side p), false⟩

/-- `roundedCommon l r reach pick` is the intersection of the bodies `l`. Every edge between two of them is filleted by
a ball that stays inside all of them, and each vertex of three is rounded by that ball itself. We get this by filling
the concave edge between two bodies' outsides. Nothing farther than `reach` from the ball's centre is cut. -/
def roundedCommon (l : Array Shape) (r reach : Float) (pick : Pt → Bool := fun _ => true) : Shape :=
  let (ways, balls) := filledAll (l.map Shape.outside) r pick
  let s := (l.extract 1 l.size).foldl (fun a b => a ∩ b) l[0]!
  balls.foldl (init := if ways.isEmpty then s else s.rounded ways reach) fun t k =>
    match k.form with
    | .ball c _ =>
      -- We leave out a ball that touches the three bodies from outside one of them.
      if !(s.side c < 0) then t else
        let to := fun (u v : Float) => (k.at_ u v - c).unit
        t.ballCorner c (to 0 0) (to 1 0) (to 0 1) r reach
    | _ => t

end LeanKernel.Net
