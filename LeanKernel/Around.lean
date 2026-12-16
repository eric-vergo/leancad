/-
Solids with rotational symmetry about an axis, and what a tool sweeps over such a solid.

One sector of such a solid, between two half-planes through the axis, determines all of it: the sector is computed on
its own, and the rest is that sector rotated (`Net.goneRound`), which is as exact as the sector and costs no more for
more sectors.
-/
import LeanKernel.Carry
namespace LeanKernel.Net
open scoped FloatConst

/-- A shape repeated `n` times, evenly spaced about a frame's z axis. -/
def Shape.copies (s : Shape) (n : Nat) (f : Frame := {}) : Shape :=
  let turns : Array (Float × Float) := (Array.range n).map fun (k : Nat) => let a := 2 * pi * k.real / n.real; (a.cos, a.sin)
  let put := fun ((c, e) : Float × Float) (p : Pt) => let q := f.back p; f.at_ (c * q.x - e * q.y) (e * q.x + c * q.y) q.z
  ⟨turns.flatMap fun (t : Float × Float) => s.skins.map fun (k : Skin) => (⟨fun u v => put t (k.at_ u v), k.form.map (put t)⟩ : Skin),
    fun p => turns.foldl (init := 1e300) fun (d : Float) ((c, e) : Float × Float) => if d < 0 then d else min d (s.side (put (c, -e) p)), false⟩

/-- A solid with `n`-fold symmetry about a frame's z axis, computed from the sector around its x axis, out to `reach`
from the frame's origin. If it is not symmetric, or extends further, it is refused. -/
def Shape.around (s : Shape) (n : Nat) (reach : Float) (f : Frame := {}) : Shape :=
  let a := pi / n.real
  let x := fun (e : Float) => f.x.smul a.cos + f.y.smul (e * a.sin)
  let out := fun (e : Float) => f.y.smul (e * a.cos) - f.x.smul a.sin
  let wall := fun (e : Float) => let w := x e
    (⟨fun u v => f.o + w.smul (reach * u) + f.z.smul (reach * (2 * v - 1)), .plane f.o (out e)⟩ : Skin)
  let (one, two) := (out (-1), out 1)
  let off := fun (p : Pt) => let d := p - f.o; max (d.dot one) (d.dot two)
  let near := (s.skins.map fun (k : Skin) => Task.spawn fun _ =>
    -- (Reaches both at the same point.)
    if k.comesTo off && k.comesTo (fun (p : Pt) => max (off p) (s.side p)) then #[k] else #[]).flatMap Task.get
  ⟨near ++ #[wall (-1), wall 1], s.side, .part n⟩

/-- The volume a body sweeps as it moves over another, `side`: swept from its faces and its protruding edges, each given
as seen from the moving body. A face is a map from three parameters in [0, 1] to a point of the body and a time; together
they cover the face and the time span in whatever way is simplest (a rotating worm is treated as sliding, its faces
stationary around it). The envelope, where the face touches the volume it sweeps, is found here. An edge is the same
with two parameters. Anything that does not reach the other body is left out. The body's positions at the start and end
of the motion are not drawn: this is for a motion that continues as it began, or that begins and ends clear of the other
body, and is refused otherwise, since its surfaces are open. A point is inside the result if it is inside the body at
any time during the motion. -/
def Motion.goesOver (m : Motion) (body : Shape) (side : Pt → Float) (faces : Array (Pt → Pt × Float)) (edges : Array (Float → Float → Pt × Float))
    (size : Float) (times : Nat := 2) : Shape :=
  let skins := body.skins
  let spots := skins.flatMap fun (s : Skin) => s.places.1
  let lo := spots.foldl lower spots[0]!; let hi := spots.foldl upper spots[0]!
  let corners := #[lo.x, hi.x].flatMap fun x => #[lo.y, hi.y].flatMap fun y => #[lo.z, hi.z].map fun z => (⟨x, y, z⟩ : Pt)
  let rate := 1.02 * ((Array.range 65).flatMap fun (i : Nat) => corners.map fun p => (m.way (i.real / 64) p).len).foldl max 1e-300
  let nets := fun (l : Array (Float → Float → Pt)) => (l.map fun (f : Float → Float → Pt) => Task.spawn fun _ =>
    if (⟨f, .spline⟩ : Skin).comesTo side then (netted f (size * held)).filter fun (s : Skin) => s.comesTo side else #[]).flatMap Task.get
  let walls := (faces.map fun (f : Pt → Pt × Float) => Task.spawn fun _ =>
    let at_ := fun (p : Pt) => let (q, t) := f p; m.move t q
    -- (Zero where its three partial derivatives are coplanar.)
    let g := fun (p : Pt) =>
      let h := 1e-3
      let way := fun (d : Pt) => ((at_ (p + d) - at_ (p - d)).smul 8 - (at_ (p + d.smul 2) - at_ (p - d.smul 2))).smul (1 / (12 * h))
      ((way ⟨h, 0, 0⟩).cross (way ⟨0, h, 0⟩)).dot (way ⟨0, 0, h⟩)
    -- Solved along whichever coordinate it has branches along.
    let turned : Array (Pt → Pt) := #[fun p => p, fun p => ⟨p.x, p.z, p.y⟩, fun p => ⟨p.z, p.y, p.x⟩]
    let found := turned.findSome? fun (r : Pt → Pt) =>
      (branches fun (p : Pt) => g (r p)).map fun l => l.map fun (w : Float → Float → Pt) => fun (u v : Float) => r (w u v)
    let parts := match found with | some l => l | none => level3 g 6 6 6
    nets (parts.map fun (w : Float → Float → Pt) => fun (u v : Float) => at_ (w u v))).flatMap Task.get
  -- (Each edge is split into parts, and those far away are dropped before they are refined further. The split is not at
  -- the middle, along which a face may touch. There are few parts, as each is refined only where it reaches the other
  -- body: more parts would reach it in more pieces, each intersected with all the others.)
  let n := 2
  let cut := fun (i : Nat) (u : Float) =>
    let place := fun (i : Nat) => if i = 0 then 0.0 else if i ≥ n then 1.0 else (i.real + 0.17) / n.real
    place i + (place (i + 1) - place i) * u
  let drawn := nets (edges.flatMap fun (e : Float → Float → Pt × Float) => (Array.range (n * n)).map fun (i : Nat) => fun (u v : Float) =>
    let (q, t) := e (cut (i / n) u) (cut (i % n) v); m.move t q)
  ⟨walls ++ drawn, fun p => least (fun t => body.side (m.back t p)) rate (max 256 (times * 128)), false⟩

end LeanKernel.Net
