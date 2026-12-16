import LeanKernel.Carry
import LeanKernel.Bodies
import LeanKernel.Mould
import LeanKernel.Loft

/-!
# Pipes and routed cutters

In this file we compute the volumes that round bodies sweep, given the curve their centers follow. A ball sweeps a pipe
with round ends. A cutter that stays upright over a horizontal curve sweeps, at each of its heights, the two offsets of
that curve.

## Main definitions

* `LeanKernel.Net.Motion.pipe`: the pipe that a ball sweeps.
* `LeanKernel.Net.routed`: the volume that an upright body of revolution sweeps along horizontal curves.

## Tags

pipe, sweep, offset curve, cutter, tool path
-/

namespace LeanKernel.Net
open scoped FloatConst

/-- `m.pipe o r times` is the volume that the ball of radius `r` centered at `o` sweeps as the motion `m` carries it,
computed in `times` parts. The path's radius of curvature must be no less than the ball's radius. Its tangent may not
point in every direction: some line must stay off it the whole way, and we draw the circular cross-section from that
line. -/
def Motion.pipe (m : Motion) (o : Pt) (r : Float) (times : Nat := 2) : Shape :=
  let f : Path := fun t => m.move t o
  let ways := (Array.range 65).map fun (i : Nat) => (f.rate (i.real / 64)).unit
  let along := fun (z : Pt) => ways.foldl (fun (k : Float) (w : Pt) => max k (w.dot z).abs) 0
  let lines := (#[⟨0, 0, 1⟩, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 1, 1⟩, ⟨-1, 1, 1⟩, ⟨1, -1, 1⟩, ⟨1, 1, -1⟩] : Array Pt).map Pt.unit
  let z := lines.foldl (fun (a b : Pt) => if along b < along a then b else a) lines[0]!
  let frame : Float → Frame := fun t => let w := (f.rate t).unit; let x := (z.cross w).unit; ⟨f t, x, w.cross x, w⟩
  -- The circle starts a little off `z`, since `z` may be an axis of symmetry of the body it is combined with.
  let walls := ((Array.range times).flatMap fun (k : Nat) => (Array.range 4).map fun (i : Nat) => Task.spawn fun _ =>
    netted (fun u v => let a := pi * ((i.real + v) / 2 + 0.21); (frame ((k.real + u) / times.real)).at_ (r * a.cos) (r * a.sin) 0) (r * held)).flatMap Task.get
  let end_ := fun (t : Float) => (turned (frame t) #[.arc (0, 0) r (-pi / 2) 0, .arc (0, 0) r 0 (pi / 2)]).skins
  let track := Track.of f (max 64 (times * 32))
  ⟨walls ++ end_ 0 ++ end_ 1, fun p => track.far p - r, false⟩

/-- `routed l tool times` is the volume that a body of revolution about a vertical axis sweeps as that axis runs along
the horizontal curves `l`, each continuing from the last. Its profile `tool`, given as radius and height above the
curves, must give a full disc at each of its heights. Where a curve's radius of curvature is less than the body's
radius, the wall on the curve's inner side folds over itself. We split the curve there, so that what is swept before
intersects what is swept after. -/
def routed (l : Array Path) (tool : Array Turned) (times : Nat := 4) : Shape :=
  let up : Pt := ⟨0, 0, 1⟩
  let wide := tool.foldl (init := 0.0) fun (m : Float) (g : Turned) => match g with
    | .line (a, _) (b, _) => max m (max a b)
    | .arc (c, _) r _ _ => max m (c + r)
  let parts := l.flatMap fun (f : Path) =>
    let bend := fun (t : Float) => let d := f.rate t; let e := Path.rate f.rate t; d.len * d.len * d.len / (d.cross e).len
    let n := 64
    let r := (Array.range (n + 1)).map fun (i : Nat) => bend (i.real / n.real)
    let folds := (Array.range (n - 1)).filterMap fun (i : Nat) =>
      if r[i + 1]! < wide && r[i + 1]! ≤ r[i]! && r[i + 1]! < r[i + 2]! then some (lowest bend (i.real / n.real) ((i + 2).real / n.real)) else none
    let cuts := (((Array.range (times + 1)).map fun (i : Nat) => i.real / times.real) ++ folds).qsort (· < ·)
    let cuts := cuts.foldl (fun (l : Array Float) (t : Float) => if !l.isEmpty && t - l.back! < 1e-6 then l else l.push t) #[]
    (Array.range (cuts.size - 1)).map fun (i : Nat) => f.part cuts[i]! cuts[i + 1]!
  -- These are the body's walls on either side and, for each horizontal segment of the profile, a flat surface covering
  -- all of it.
  let level := fun (g : Turned) => match g with | .line (_, a) (_, b) => a == b | _ => false
  let sides := tool.filter fun (g : Turned) => !level g && !(g.start.1 == 0 && g.stop.1 == 0)
  let walls := parts.flatMap fun (f : Path) => (#[1.0, -1.0] : Array Float).flatMap fun (s : Float) => sides.map fun (g : Turned) =>
    (⟨fun u v => let q := g.path 0 v; f u + (f.out up u).smul (s * q.x) + up.smul q.y, .spline⟩ : Skin)
  let all := l.flatMap fun (f : Path) => (Array.range 65).map fun (i : Nat) => f (i.real / 64)
  let lo := all.foldl lower all[0]!; let hi := all.foldl upper all[0]!; let m := (lo + hi).smul 0.5
  let heights := (tool.filter level).foldl (fun (l : Array Float) (g : Turned) => if l.contains g.start.2 then l else l.push g.start.2) #[]
  let flats := heights.map fun (h : Float) =>
    flat ⟨m.x + 0.0123 * wide, m.y + 0.0217 * wide, m.z + h⟩ ⟨hi.x - m.x + 1.07 * wide, 0, 0⟩ ⟨0, hi.y - m.y + 1.09 * wide, 0⟩
  let stands := fun (o : Pt) => (turned { o } sides).skins
  let tracks := l.map fun (f : Path) => Track.of f (max 64 (times * 16))
  ⟨walls ++ flats ++ stands (l[0]! 0) ++ stands (l.back! 1), fun p =>
    let far := tracks.foldl (init := 1e300) fun (d : Float) (g : Track) => min d (g.far ⟨p.x, p.y, m.z⟩)
    insideOf tool (far, p.z - m.z), false⟩

end LeanKernel.Net
