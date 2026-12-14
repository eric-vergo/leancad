/-
Solids that are the same all round an axis, and what a tool draws on one that is.

One part of such a solid, between two flat walls from the axis, is all of it: it is worked out by itself, and the rest is
that part turned (`Net.goneRound`), which is as exact as the part and takes no longer for more of them.
-/
import LeanKernel.Carry
namespace LeanKernel.Net
open scoped FloatConst

/-- A shape `n` times evenly round a frame's third way. -/
def Shape.copies (s : Shape) (n : Nat) (f : Frame := {}) : Shape :=
  let turns : Array (Float × Float) := (Array.range n).map fun (k : Nat) => let a := 2 * pi * k.real / n.real; (a.cos, a.sin)
  let put := fun ((c, e) : Float × Float) (p : Pt) => let q := f.back p; f.at_ (c * q.x - e * q.y) (e * q.x + c * q.y) q.z
  ⟨turns.flatMap fun (t : Float × Float) => s.skins.map fun (k : Skin) => (⟨fun u v => put t (k.at_ u v), k.form.map (put t)⟩ : Skin),
    fun p => turns.foldl (init := 1e300) fun (d : Float) ((c, e) : Float × Float) => if d < 0 then d else min d (s.side (put (c, -e) p)), false⟩

/-- A solid that is the same `n` times round a frame's third way, worked out by the part about its first, as far as
`reach` from the frame's place. If it is not the same, or goes further, it is refused. -/
def Shape.around (s : Shape) (n : Nat) (reach : Float) (f : Frame := {}) : Shape :=
  let a := pi / n.real
  let x := fun (e : Float) => f.x.smul a.cos + f.y.smul (e * a.sin)
  let out := fun (e : Float) => f.y.smul (e * a.cos) - f.x.smul a.sin
  let wall := fun (e : Float) => let w := x e
    (⟨fun u v => f.o + w.smul (reach * u) + f.z.smul (reach * (2 * v - 1)), .plane f.o (out e)⟩ : Skin)
  let (one, two) := (out (-1), out 1)
  let off := fun (p : Pt) => let d := p - f.o; max (d.dot one) (d.dot two)
  let near := (s.skins.map fun (k : Skin) => Task.spawn fun _ =>
    -- (To both at one place.)
    if k.comesTo off && k.comesTo (fun (p : Pt) => max (off p) (s.side p)) then #[k] else #[]).flatMap Task.get
  ⟨near ++ #[wall (-1), wall 1], s.side, .part n⟩

/-- What a body draws as it goes over another, `side`: its faces and its edges that stand out, each told as it is seen
from there. A face is a place of the body and a moment by three numbers from 0 to 1, which one by one go over the face
and the time in whatever way it is plainest (a worm that turns is seen to slide, its faces standing still round it);
where it touches what it draws is found here. An edge is the same by two. What does not come to the other is left out.
Where the body stands as the motion begins and ends is not drawn: it is for one that goes on as it began, or begins and
ends clear of the other, and is refused elsewhere, its sheets being open. The side of it all is the body's, at any time of
the motion. -/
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
    -- (Zero where its three ways are in one plane.)
    let g := fun (p : Pt) =>
      let h := 1e-3
      let way := fun (d : Pt) => ((at_ (p + d) - at_ (p - d)).smul 8 - (at_ (p + d.smul 2) - at_ (p - d.smul 2))).smul (1 / (12 * h))
      ((way ⟨h, 0, 0⟩).cross (way ⟨0, h, 0⟩)).dot (way ⟨0, 0, h⟩)
    -- Told by whichever of the numbers it has a branch along.
    let turned : Array (Pt → Pt) := #[fun p => p, fun p => ⟨p.x, p.z, p.y⟩, fun p => ⟨p.z, p.y, p.x⟩]
    let found := turned.findSome? fun (r : Pt → Pt) =>
      (branches fun (p : Pt) => g (r p)).map fun l => l.map fun (w : Float → Float → Pt) => fun (u v : Float) => r (w u v)
    let parts := match found with | some l => l | none => level3 g 6 6 6
    nets (parts.map fun (w : Float → Float → Pt) => fun (u v : Float) => at_ (w u v))).flatMap Task.get
  -- (An edge in parts, of which those far off are left out before they are told any closer: not at its middle, along
  -- which a face may touch. Few, as it is told about where it comes to the other alone: more of them come there in more
  -- pieces, each crossed with all.)
  let n := 2
  let cut := fun (i : Nat) (u : Float) =>
    let place := fun (i : Nat) => if i = 0 then 0.0 else if i ≥ n then 1.0 else (i.real + 0.17) / n.real
    place i + (place (i + 1) - place i) * u
  let drawn := nets (edges.flatMap fun (e : Float → Float → Pt × Float) => (Array.range (n * n)).map fun (i : Nat) => fun (u v : Float) =>
    let (q, t) := e (cut (i / n) u) (cut (i % n) v); m.move t q)
  ⟨walls ++ drawn, fun p => least (fun t => body.side (m.back t p)) rate (max 256 (times * 128)), false⟩

end LeanKernel.Net
