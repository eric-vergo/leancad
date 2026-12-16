import LeanKernel.Around
import LeanKernel.Loft
import LeanKernel.Mould

/-!
# Threads and hobbed gears

In this file we define a thread given by its profile, and the gears that it cuts.

The profile advances along an axis as it rotates about it, and moves farther out as it goes if the thread widens, as on
a cone. Its solid is cut perpendicular to the axis where it starts and ends, with surface patches that meet along their
boundaries, so that any sweep can take its faces and edges from it. Rotating in mesh with a gear, the thread does in
each turn what it did in the previous one, one tooth further on. So one turn is enough, and one sector of the gear.

## Main definitions

* `LeanKernel.Net.Thread`: a thread given by its profile.
* `LeanKernel.Net.Thread.solid`: the thread as a solid.
* `LeanKernel.Net.Thread.hobs`: the gear that a thread cuts from a blank.

## Tags

thread, helix, gear, hob
-/
namespace LeanKernel.Net
open scoped FloatConst

/-- A closed profile in the half-plane bounded by the z axis of a frame, given as radius and height. It advances along
that axis as it rotates right-handed about it, or left-handed where `rise` is negative. At angle 0 it is as given. -/
structure Thread where
  frame : Frame := {}
  outline : Array Turned
  /-- How far the profile advances along the axis per turn. -/
  rise : Float
  /-- How much farther out the profile is per unit length advanced. -/
  widen : Float := 0
  /-- `start` and `stop` bound the range along the axis in which any of the profile lies. -/
  start : Float
  stop : Float

/-- `t.angle q h` is the angle at which the point `q` of the profile passes the height `h`. -/
def Thread.angle (t : Thread) (q : Pt) (h : Float) : Float := (h - q.y) * (2 * pi / t.rise)
/-- `t.spot q h` is where the point `q` of the profile is when it passes the height `h`. -/
def Thread.spot (t : Thread) (q : Pt) (h : Float) : Pt :=
  let a := t.angle q h; let r := q.x + t.widen * (h - q.y)
  t.frame.at_ (r * a.cos) (r * a.sin) h

/-- `Turned.boxed l` is the bounding box of the profile `l`. -/
def Turned.boxed (l : Array Turned) : Pt × Pt :=
  let l : Array (Pt × Pt) := l.map fun (g : Turned) => match g with
    | .line (a, b) (c, d) => (⟨min a c, min b d, 0⟩, ⟨max a c, max b d, 0⟩)
    | .arc (c, d) r _ _ => (⟨c - r, d - r, 0⟩, ⟨c + r, d + r, 0⟩)
  (l.foldl (fun (m : Pt) (b : Pt × Pt) => lower m b.1) l[0]!.1, l.foldl (fun (m : Pt) (b : Pt × Pt) => upper m b.2) l[0]!.2)

/-- The smallest and largest distance of any point of the thread from the axis. -/
def Thread.radii (t : Thread) : Float × Float :=
  let (lo, hi) := Turned.boxed t.outline
  let more := (#[t.start - lo.y, t.start - hi.y, t.stop - lo.y, t.stop - hi.y] : Array Float).map fun (h : Float) => t.widen * h
  (lo.x + more.foldl (fun (a b : Float) => min a b) 1e300, hi.x + more.foldl (fun (a b : Float) => max a b) (-1e300))

/-- `t.solid` is the thread as a solid. What comes before and after it along the axis must be clear of it, so its
profile must be shorter than its rise per turn. -/
def Thread.solid (t : Thread) : Shape :=
  let l := t.outline.flatMap fun (g : Turned) => g.parted
  let pitch := t.rise.abs
  -- No patch spans a whole turn, where it would meet itself.
  let n := max 1 ((t.stop - t.start) / (0.875 * pitch) - 1e-9).ceil.toUInt64.toNat
  let height := fun (i : Nat) (v : Float) => t.start + (t.stop - t.start) * (i.real + v) / n.real
  let walls : Array Skin := (Array.range n).flatMap fun (i : Nat) => l.map fun (g : Turned) =>
    (⟨fun (u v : Float) => t.spot (g.path 0 u) (height i v), .spline⟩ : Skin)
  let corners : Array Pt := l.map fun (g : Turned) => g.path 0 0
  let mid := (corners.foldl (fun (m p : Pt) => m + p) (⟨0, 0, 0⟩ : Pt)).smul (1 / corners.size.real)
  -- These are its ends: a patch across a four-sided profile, and otherwise patches from its centroid to each segment.
  let across : Array (Float → Float → Pt) := if l.size = 4 then
      let side := fun (i : Nat) (x : Float) => (l[i]!).path 0 x
      #[fun (u v : Float) => (side 0 u).mix (side 2 (1 - u)) v + (side 3 (1 - v)).mix (side 1 v) u -
        ((corners[0]!).mix corners[1]! u).mix ((corners[3]!).mix corners[2]! u) v]
    else l.map fun (g : Turned) => fun (u v : Float) => mid.mix (g.path 0 u) v
  let ends : Array Skin := (#[t.start, t.stop] : Array Float).flatMap fun (h : Float) => across.map fun (f : Float → Float → Pt) =>
    (⟨fun (u v : Float) => t.spot (f u v) h, .plane (t.frame.at_ 0 0 h) t.frame.z⟩ : Skin)
  -- `far` is the distance from a point of the half-plane to the profile. If the profile is the region inside all of its
  -- lines, we take the distance from the lines.
  let lines : Array (Pt × Pt) := l.map fun (g : Turned) =>
    let a := g.path 0 0; let w := g.path 0 1 - a; let z := (⟨w.y, -w.x, 0⟩ : Pt).unit
    (a, if (mid - a).dot z > 0 then -z else z)
  let straight : Bool := l.all (fun (g : Turned) => g matches .line ..) &&
    corners.all fun (p : Pt) => lines.all fun ((a, z) : Pt × Pt) => (p - a).dot z < 1e-9
  let far := fun (r z : Float) => if straight then
      lines.foldl (init := -1e300) fun (d : Float) ((a, w) : Pt × Pt) => max d ((r - a.x) * w.x + (z - a.y) * w.y)
    else insideOf l (r, z)
  -- Measured perpendicular to the thread, a point is nearer than in the half-plane, most of all near the axis.
  let (lo, hi) := Turned.boxed l
  let c := pitch / (2 * pi)
  let near := max 1e-9 t.radii.1
  let share := near / (near * near + (1 + t.widen * t.widen) * c * c).sqrt
  let middle := (lo.y + hi.y) / 2
  ⟨walls ++ ends, fun p =>
    let q := t.frame.back p; let r := (q.x * q.x + q.y * q.y).sqrt
    -- These are the profiles that the point would be on, from its height at angle 0: the turn whose profile is
    -- nearest, and the next one.
    let z := q.z - t.rise * (Float.atan2 q.y q.x / (2 * pi))
    let z := z - pitch * ((z - middle) / pitch).round
    let one := fun (z : Float) => far (r - t.widen * (q.z - z)) z
    let d := one z
    let d := if d ≤ 0 then d else min d (one (if z > middle then z - pitch else z + pitch))
    max (share * d) (max (t.start - q.z) (q.z - t.stop)), false⟩

/-- `drum f r z0 z1` is the cylinder of radius `r` about the z axis of the frame `f` from height `z0` to `z1`. Its ends
are given by planar patches perpendicular to that axis, and its wall extends past them. It is for a solid cut at its
axis, where the patches of a revolved solid all end. -/
def drum (f : Frame) (r z0 z1 : Float) : Shape :=
  let more := (z1 - z0) / 12
  let lid := fun (z : Float) => flat (f.at_ (4e-4 * r) (7e-4 * r) z) (f.x.smul (1.25 * r)) (f.y.smul (1.25 * r))
  ⟨(Turned.line (r, z0 - more) (r, z1 + more)).skins f ++ #[lid z0, lid z1], fun p =>
    let q := f.back p; max ((q.x * q.x + q.y * q.y).sqrt - r) (max (z0 - q.z) (q.z - z1)), false⟩

/-- `t.hobs blank n axis` is the gear of `n` teeth that the thread `t` cuts from `blank`, as a hob does. Everything the
thread sweeps is cut away while it rotates `n` times right-handed about its own axis and the gear rotates once that way
about its axis, the z axis of the frame `axis`. The blank is rotationally symmetric about that axis. We compute the
gear around the frame's y axis, where patches revolved about the axis have no boundaries. Where the thread's ends reach
the blank they are not drawn. Then its surfaces are open, and it is refused. -/
def Thread.hobs (t : Thread) (blank : Shape) (n : Nat) (axis : Frame := {}) : Shape := Id.run do
  let l := t.outline.flatMap fun (g : Turned) => g.parted
  let m := (Motion.turning t.frame.o t.frame.z 0 (2 * pi)).andThen (Motion.turning axis.o axis.z 0 (-2 * pi / n.real))
  -- Seen from beside it, the thread slides along. `seen q h a` gives where the point `q` of its profile passes at the
  -- height `h` and the angle `a` around it, and when.
  let seen := fun (q : Pt) (h a : Float) => (t.spot q h, (a - t.angle q h) / (2 * pi))
  -- We find the heights and angles at which the thread reaches the blank, from a grid of points.
  let (lo, hi) := Turned.boxed l
  let k := 96; let deep := 5
  let turn := 2 * pi / k.real; let up := (t.stop - t.start) / k.real; let out := (hi.x - lo.x) / deep.real
  let step := 0.5 * ((turn * t.radii.2).pow 2 + up * up * (1 + t.widen * t.widen) + out * out).sqrt
  let near : Array (Array Bool) := ((Array.range k).map fun (i : Nat) => Task.spawn fun _ => (Array.range k).map fun (j : Nat) =>
    (Array.range deep).any fun (e : Nat) =>
      let (p, s) := seen ⟨lo.x + out * (e.real + 0.5), (lo.y + hi.y) / 2, 0⟩ (t.start + up * (j.real + 0.5)) (turn * (i.real + 0.5))
      (blank.side (m.move s p) < step : Bool)).map Task.get
  let heights := (Array.range k).filter fun (j : Nat) => near.any fun (b : Array Bool) => b[j]!
  if heights.isEmpty then return blank
  -- The angles cover a full turn except for the longest run of angles where the thread doesn't reach the blank.
  let clear := (Array.range k).map fun (i : Nat) =>
    ((Array.range k).find? fun (j : Nat) => (near[(i + j) % k]!).any (fun (b : Bool) => b)).getD k
  let first := (Array.range k).foldl (init := 0) fun (a i : Nat) => if clear[i]! > clear[a]! then i else a
  let h0 := t.start + up * heights[0]!.real; let h1 := t.start + up * (heights.back! + 1).real
  let a0 := turn * (first + clear[first]!).real; let a1 := turn * (first + k).real
  let along := fun (v : Float) => h0 + (h1 - h0) * v; let about := fun (v : Float) => a0 + (a1 - a0) * v
  let faces : Array (Pt → Pt × Float) := l.map fun (g : Turned) => fun (p : Pt) => seen (g.path 0 p.x) (along p.y) (about p.z)
  -- These are the places where the profile has a sharp vertex.
  let edges : Array (Float → Float → Pt × Float) := (Array.range l.size).filterMap fun (i : Nat) =>
    let g := l[i]!; let after := l[(i + 1) % l.size]!
    let a := (g.path 0 1 - g.path 0 0.9999).unit; let b := (after.path 0 1e-4 - after.path 0 0).unit
    let q := after.path 0 0
    if (a.cross b).len < 1e-3 && a.dot b > 0 then none else some fun (u v : Float) => seen q (along u) (about v)
  -- This is how far the blank extends from the axis origin.
  let spots := blank.skins.flatMap fun (s : Skin) => s.places.1
  let far := spots.foldl (init := 0.0) fun (d : Float) (p : Pt) =>
    let w := p - axis.o; let h := w.dot axis.z
    let e := max h.abs (w - axis.z.smul h).len
    if e > d && blank.side p < 1e-6 * e then e else d
  let reach := 1.1 * far
  let cut := (m.goesOver t.solid blank.side faces edges reach).copies n axis
  return (blank.diff cut).around n reach { axis with x := axis.y, y := -axis.x }

end LeanKernel.Net
