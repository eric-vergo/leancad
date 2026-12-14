/-
A thread by its outline, and the gears it cuts.

The outline goes along an axis as it turns round it, and further out as it goes if the thread widens, as on a cone. Its
solid is cut square where it begins and ends, with sheets that meet along their borders, so that any sweep can take its
faces and edges from it. Turning in mesh with a gear it does with each turn what it did with the one before, one tooth on:
so one turn is enough, and one part of the gear.
-/
import LeanKernel.Around
import LeanKernel.Loft
import LeanKernel.Mould
namespace LeanKernel.Net
open scoped FloatConst

/-- A closed outline in the half plane from a frame's third way, by how far out and how high, that goes along that way as it
turns right-handed round it (left-handed where `rise` is below zero): at the angle 0 it is as given. -/
structure Thread where
  frame : Frame := {}
  outline : Array Turned
  /-- how far along it goes in a turn -/
  rise : Float
  /-- how much further out it is for each length it has gone along -/
  widen : Float := 0
  /-- from where to where along the axis there is any of it -/
  start : Float
  stop : Float

/-- The angle at which a place of the outline comes by at a height. -/
def Thread.angle (t : Thread) (q : Pt) (h : Float) : Float := (h - q.y) * (2 * pi / t.rise)
/-- And where it is then. -/
def Thread.spot (t : Thread) (q : Pt) (h : Float) : Pt :=
  let a := t.angle q h; let r := q.x + t.widen * (h - q.y)
  t.frame.at_ (r * a.cos) (r * a.sin) h

/-- What an outline lies in. -/
def Turned.boxed (l : Array Turned) : Pt × Pt :=
  let l : Array (Pt × Pt) := l.map fun (g : Turned) => match g with
    | .line (a, b) (c, d) => (⟨min a c, min b d, 0⟩, ⟨max a c, max b d, 0⟩)
    | .arc (c, d) r _ _ => (⟨c - r, d - r, 0⟩, ⟨c + r, d + r, 0⟩)
  (l.foldl (fun (m : Pt) (b : Pt × Pt) => lower m b.1) l[0]!.1, l.foldl (fun (m : Pt) (b : Pt × Pt) => upper m b.2) l[0]!.2)

/-- The least and the most any of it is from the axis. -/
def Thread.radii (t : Thread) : Float × Float :=
  let (lo, hi) := Turned.boxed t.outline
  let more := (#[t.start - lo.y, t.start - hi.y, t.stop - lo.y, t.stop - hi.y] : Array Float).map fun (h : Float) => t.widen * h
  (lo.x + more.foldl (fun (a b : Float) => min a b) 1e300, hi.x + more.foldl (fun (a b : Float) => max a b) (-1e300))

/-- The thread as a solid. (What goes before it and after it along the axis is to be clear of it: its outline is less high
than it rises in a turn.) -/
def Thread.solid (t : Thread) : Shape :=
  let l := t.outline.flatMap fun (g : Turned) => g.parted
  let pitch := t.rise.abs
  -- (No sheet goes a whole turn, to meet itself.)
  let n := max 1 ((t.stop - t.start) / (0.875 * pitch) - 1e-9).ceil.toUInt64.toNat
  let height := fun (i : Nat) (v : Float) => t.start + (t.stop - t.start) * (i.real + v) / n.real
  let walls : Array Skin := (Array.range n).flatMap fun (i : Nat) => l.map fun (g : Turned) =>
    (⟨fun (u v : Float) => t.spot (g.path 0 u) (height i v), .spline⟩ : Skin)
  let corners : Array Pt := l.map fun (g : Turned) => g.path 0 0
  let mid := (corners.foldl (fun (m p : Pt) => m + p) (⟨0, 0, 0⟩ : Pt)).smul (1 / corners.size.real)
  -- Its ends: from side to side of four, else from the middle of it to each part.
  let across : Array (Float → Float → Pt) := if l.size = 4 then
      let side := fun (i : Nat) (x : Float) => (l[i]!).path 0 x
      #[fun (u v : Float) => (side 0 u).mix (side 2 (1 - u)) v + (side 3 (1 - v)).mix (side 1 v) u -
        ((corners[0]!).mix corners[1]! u).mix ((corners[3]!).mix corners[2]! u) v]
    else l.map fun (g : Turned) => fun (u v : Float) => mid.mix (g.path 0 u) v
  let ends : Array Skin := (#[t.start, t.stop] : Array Float).flatMap fun (h : Float) => across.map fun (f : Float → Float → Pt) =>
    (⟨fun (u v : Float) => t.spot (f u v) h, .plane (t.frame.at_ 0 0 h) t.frame.z⟩ : Skin)
  -- How far a place of the half plane is from the outline: from its lines, if it is their one inside.
  let lines : Array (Pt × Pt) := l.map fun (g : Turned) =>
    let a := g.path 0 0; let w := g.path 0 1 - a; let z := (⟨w.y, -w.x, 0⟩ : Pt).unit
    (a, if (mid - a).dot z > 0 then -z else z)
  let straight : Bool := l.all (fun (g : Turned) => g matches .line ..) &&
    corners.all fun (p : Pt) => lines.all fun ((a, z) : Pt × Pt) => (p - a).dot z < 1e-9
  let far := fun (r z : Float) => if straight then
      lines.foldl (init := -1e300) fun (d : Float) ((a, w) : Pt × Pt) => max d ((r - a.x) * w.x + (z - a.y) * w.y)
    else insideOf l (r, z)
  -- (Square to the thread it is nearer than in the half plane, the most so next to the axis.)
  let (lo, hi) := Turned.boxed l
  let c := pitch / (2 * pi)
  let near := max 1e-9 t.radii.1
  let share := near / (near * near + (1 + t.widen * t.widen) * c * c).sqrt
  let middle := (lo.y + hi.y) / 2
  ⟨walls ++ ends, fun p =>
    let q := t.frame.back p; let r := (q.x * q.x + q.y * q.y).sqrt
    -- The outline it would be on, by its height at the angle 0: the turn whose outline is the nearest, and the next.
    let z := q.z - t.rise * (Float.atan2 q.y q.x / (2 * pi))
    let z := z - pitch * ((z - middle) / pitch).round
    let one := fun (z : Float) => far (r - t.widen * (q.z - z)) z
    let d := one z
    let d := if d ≤ 0 then d else min d (one (if z > middle then z - pitch else z + pitch))
    max (share * d) (max (t.start - q.z) (q.z - t.stop)), false⟩

/-- A cylinder about a frame's third way from one height to another, its ends told by flat sheets right across that way and
its wall going on past them: for a solid that is cut at its axis, where the sheets of one that is turned all end. -/
def drum (f : Frame) (r z0 z1 : Float) : Shape :=
  let more := (z1 - z0) / 12
  let lid := fun (z : Float) => flat (f.at_ (4e-4 * r) (7e-4 * r) z) (f.x.smul (1.25 * r)) (f.y.smul (1.25 * r))
  ⟨(Turned.line (r, z0 - more) (r, z1 + more)).skins f ++ #[lid z0, lid z1], fun p =>
    let q := f.back p; max ((q.x * q.x + q.y * q.y).sqrt - r) (max (z0 - q.z) (q.z - z1)), false⟩

/-- The gear of `n` teeth that a thread cuts from a blank, as a hob does: all it passes through is cut away while it turns
`n` times right-handed about its own axis and the gear once so about its axis, the third way of a frame. The blank is the
same all round that. It is worked out about the frame's second way, where sheets turned about it have no borders. (What of
the thread's ends comes to the blank is not drawn: then its sheets are open, and it is refused.) -/
def Thread.hobs (t : Thread) (blank : Shape) (n : Nat) (axis : Frame := {}) : Shape := Id.run do
  let l := t.outline.flatMap fun (g : Turned) => g.parted
  let m := (Motion.turning t.frame.o t.frame.z 0 (2 * pi)).andThen (Motion.turning axis.o axis.z 0 (-2 * pi / n.real))
  -- Seen from beside it the thread slides along: what of its outline comes by at a height and an angle round it, and when.
  let seen := fun (q : Pt) (h a : Float) => (t.spot q h, (a - t.angle q h) / (2 * pi))
  -- The heights and the angles at which it comes to the blank, by a net of places.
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
  -- (All round but for the longest way on over angles where it does not.)
  let clear := (Array.range k).map fun (i : Nat) =>
    ((Array.range k).find? fun (j : Nat) => (near[(i + j) % k]!).any (fun (b : Bool) => b)).getD k
  let first := (Array.range k).foldl (init := 0) fun (a i : Nat) => if clear[i]! > clear[a]! then i else a
  let h0 := t.start + up * heights[0]!.real; let h1 := t.start + up * (heights.back! + 1).real
  let a0 := turn * (first + clear[first]!).real; let a1 := turn * (first + k).real
  let along := fun (v : Float) => h0 + (h1 - h0) * v; let about := fun (v : Float) => a0 + (a1 - a0) * v
  let faces : Array (Pt → Pt × Float) := l.map fun (g : Turned) => fun (p : Pt) => seen (g.path 0 p.x) (along p.y) (about p.z)
  -- Where the outline turns a corner.
  let edges : Array (Float → Float → Pt × Float) := (Array.range l.size).filterMap fun (i : Nat) =>
    let g := l[i]!; let after := l[(i + 1) % l.size]!
    let a := (g.path 0 1 - g.path 0 0.9999).unit; let b := (after.path 0 1e-4 - after.path 0 0).unit
    let q := after.path 0 0
    if (a.cross b).len < 1e-3 && a.dot b > 0 then none else some fun (u v : Float) => seen q (along u) (about v)
  -- How far the blank goes from where the axis is told.
  let spots := blank.skins.flatMap fun (s : Skin) => s.places.1
  let far := spots.foldl (init := 0.0) fun (d : Float) (p : Pt) =>
    let w := p - axis.o; let h := w.dot axis.z
    let e := max h.abs (w - axis.z.smul h).len
    if e > d && blank.side p < 1e-6 * e then e else d
  let reach := 1.1 * far
  let cut := (m.goesOver t.solid blank.side faces edges reach).copies n axis
  return (blank.diff cut).around n reach { axis with x := axis.y, y := -axis.x }

end LeanKernel.Net
