import LeanKernel.Round
import LeanKernel.Mould

/-!
# Cast bodies

In this file we define cast bodies. Such a body has a profile of straight sides with drafted walls, down to a planar
floor that need not be horizontal, and every edge filleted by one ball.

We fill concave vertices first and fillet convex edges afterwards, including the whole edge of the floor, as a mould is
made. The centre of the filleting ball runs along the floor's edge one radius in from each wall, and around a concave
vertex at twice that from the centre of its fill. So every face is drawn exactly as far as it extends: walls, the
fillets at the vertices and along the floor, and a sphere at each convex vertex.

## Main definitions

* `LeanKernel.Net.casting`: a cast body.

## Tags

casting, draft, fillet, mould
-/

namespace LeanKernel.Net
open scoped FloatConst

/-- `fromLine a b p` is the distance from `p` to the line segment between `a` and `b`. -/
def fromLine (a b p : Pt) : Float :=
  let w := b - a; let t := max 0 (min 1 ((p - a).dot w / (w.dot w + 1e-300)))
  (p - (a + w.smul t)).len

/-- `withinPoly l p` holds when `p` is inside the polygon with the vertices `l` in order, seen along z. -/
def withinPoly (l : Array Pt) (p : Pt) : Bool :=
  (Array.range l.size).foldl (init := false) fun (odd : Bool) (i : Nat) =>
    let a := l[i]!; let b := l[(i + 1) % l.size]!
    if (a.y > p.y) != (b.y > p.y) && p.x < a.x + (p.y - a.y) / (b.y - a.y) * (b.x - a.x) then !odd else odd

/-- `casting f l level top foot out angle r` is the body with a profile of straight sides at `level` in the frame `f`,
whose vertices `l` run counterclockwise. Its walls lean inward at `angle` going down and outward going up. They run
from the plane through `foot`, with `out` the body's outward direction there, up to the flat end at `top`. Every edge
except those of that end is filleted by a ball of radius `r`. -/
def casting (f : Frame) (l : Array (Float × Float)) (level top : Float) (foot out : Pt) (angle r : Float) : Res Shape := do
  let n := l.size
  let next := fun (i : Nat) => (i + 1) % n
  let last := fun (i : Nat) => (i + n - 1) % n
  let down : Pt := out.unit; let up : Pt := -down; let sky : Pt := ⟨0, 0, 1⟩
  -- Each plane is given by its normal and its offset along it.
  let along : Array Pt := (Array.range n).map fun (i : Nat) =>
    let a := l[i]!; let b := l[next i]!; (⟨b.1 - a.1, b.2 - a.2, 0⟩ : Pt).unit
  let walls : Array (Pt × Float) := (Array.range n).map fun (i : Nat) =>
    let d := along[i]!; let w : Pt := (⟨d.y, -d.x, -angle.tan⟩ : Pt).unit
    (w, w.dot ⟨l[i]!.1, l[i]!.2, level⟩)
  let ground : Pt × Float := (up, up.dot foot + r); let roof : Pt × Float := (sky, top + r)
  let turns : Array Float := (Array.range n).map fun (i : Nat) => (along[last i]!.cross along[i]!).z
  if n < 3 || turns.any (fun (t : Float) => !(t.abs > 1e-9)) then refuse .invalid "an outline to cast with a corner that is none"
  -- `corner i d c` is where the walls at a vertex, offset outward by `d`, meet the plane `c`.
  let corner := fun (i : Nat) (d : Float) (c : Pt × Float) =>
    let (a, x) := walls[last i]!; let (b, y) := walls[i]!; let (c, z) := c
    (((b.cross c).smul (x + d) + (c.cross a).smul (y + d) + (a.cross b).smul z).smul (1 / a.dot (b.cross c)) : Pt)
  let outward : Array Bool := turns.map fun (t : Float) => decide (t > 0)
  -- These are the centres of each vertex's fillet, at the floor and at the top end.
  let middle : Array (Pt × Pt) := (Array.range n).map fun (i : Nat) =>
    let d := if outward[i]! then -r else r; (corner i d ground, corner i d roof)
  -- `way` is the path of the ball's centre around a vertex, in the plane normal to `level` through the centre of its
  -- fillet.
  let way := fun (i : Nat) (t : Float) => turnTo (-(walls[last i]!.1)) (-(walls[i]!.1)) t
  let spot := fun (i : Nat) (o level : Pt) (t : Float) => ((if outward[i]! then o else
    let w := (way i t).smul (2 * r); let d := middle[i]!.2 - middle[i]!.1
    o + w - d.smul (level.dot w / level.dot d)) : Pt)
  let low := fun (i : Nat) (t : Float) => spot i middle[i]!.1 up t
  let high := fun (i : Nat) (t : Float) => spot i middle[i]!.2 sky t
  for i in [0:n] do
    if !((low (next i) 0 - low i 1).dot along[i]! > 0) || !((high (next i) 0 - high i 1).dot along[i]! > 0) then
      refuse .invalid "a side too short for the rounds at its ends"
  let faces : Array Skin := (Array.range n).flatMap fun (i : Nat) =>
    let a := walls[last i]!.1; let b := walls[i]!.1; let m := b.smul r
    let p := low i 1; let q := low (next i) 0; let s := high i 1; let t := high (next i) 0
    let wall := ruled (line (p + m) (q + m)) (line (s + m) (t + m)) (.plane (p + m) b)
    let rim : Skin := { rolled (line p q) (fun _ => b) (fun _ => down) r with form := .cyl p (q - p).unit r }
    let (x, y) := middle[i]!; let d := (y - x).unit
    let round : Array Skin := if outward[i]! then
        #[{ rolled (line x y) (fun _ => a) (fun _ => b) r with form := .cyl x d r }, ballPatch x a b down r]
      else #[⟨fun u v => (low i u).mix (high i u) v - (way i u).smul r, .cyl x d r⟩,
        rolled (fun u => low i u) (fun u => -(way i u)) (fun _ => down) r]
    #[wall, rim] ++ round
  -- These are the two flat ends. Where no vertex is concave, the floor's end is the polygon itself. Otherwise both ends
  -- are larger than the body.
  let ends := (Array.range n).flatMap fun (i : Nat) => #[low i 0, low i 1, high i 0, high i 1]
  let g : Pt := ⟨r, r, r⟩
  let lo := ends.foldl lower ends[0]! - g; let hi := ends.foldl upper ends[0]! + g
  let m := (lo + hi).smul 0.5; let h := (hi - lo).smul 0.5317
  let on := fun (x y : Float) => (⟨x, y, foot.z - (up.x * (x - foot.x) + up.y * (y - foot.y)) / up.z⟩ : Pt)
  let o := on m.x m.y
  let floor := if outward.all id then facet ((Array.range n).map fun (i : Nat) => low i 0 + down.smul r)
    else #[flat o (on (m.x + h.x) m.y - o) (on m.x (m.y + h.y) - o)]
  let skins := (faces ++ floor).push (flat ⟨m.x, m.y, top⟩ ⟨h.x, 0, 0⟩ ⟨0, h.y, 0⟩)
  -- The inside is everything less than `r` from the sharp body inset that far from walls and floor, plus the filled
  -- vertices.
  let core : Array (Pt × Pt) := (Array.range n).map fun (i : Nat) => (corner i (-r) ground, corner i (-r) roof)
  let base := core.map fun (c : Pt × Pt) => c.1
  let fills : Array Shape := ((Array.range n).filter fun (i : Nat) => !outward[i]!).map fun (i : Nat) =>
    let a : Pt := -(walls[last i]!.1); let b : Pt := -(walls[i]!.1)
    let (x, y) := middle[i]!
    -- This reaches somewhat farther from the centre of the fill than where the walls meet.
    let reach := 1.2 * r * 2 / (a + b).len
    let s : Spine := ⟨line (x - (y - x).unit.smul (2 * reach)) y, fun _ => a, fun _ => b, r⟩
    s.footedAlong #[⟨fun t => low i t, fun t => -(way i t), fun _ => down, r⟩] (fun p => down.dot (p - foot)) r reach
  let far : Pt → Float := fun (p : Pt) => Id.run do
    let away := (p - ⟨max lo.x (min hi.x p.x), max lo.y (min hi.y p.y), max lo.z (min hi.z p.z)⟩).len
    if away > 2 * r then return away
    let h := up.dot p - ground.2
    let here := core.map fun (c : Pt × Pt) => c.1.mix c.2 ((p.z - c.1.z) / (c.2.z - c.1.z))
    if h ≥ 0 && withinPoly here p then return 0.0
    let mut far : Float := if withinPoly base (p - up.smul h) then h.abs else 1e300
    for i in [0:n] do
      let (a, d) := core[i]!; let (b, c) := core[next i]!; let (w, x) := walls[i]!
      let e := w.dot p - (x - r); let q := p - w.smul e
      let l := #[a, b, c, d]
      let turn := (Array.range 4).map fun (k : Nat) => decide (((l[(k + 1) % 4]! - l[k]!).cross (q - l[k]!)).dot w > 0)
      if turn.all id || !(turn.any id) then far := min far e.abs
      far := min far (min (fromLine a b p) (fromLine a d p))
    return far
  return ⟨skins.map (fun (s : Skin) => (⟨fun u v => f.put (s.at_ u v), s.form.map f.put⟩ : Skin)), fun p =>
    let q := f.back p; let end_ := q.z - top
    if end_ > 0 then end_ else
      let d := far q - r
      max end_ (if d < 0 then d else fills.foldl (fun (d : Float) (s : Shape) => min d (s.side q)) d), false⟩

end LeanKernel.Net
