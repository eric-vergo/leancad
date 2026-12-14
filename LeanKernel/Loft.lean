/-
Bodies between two sections, with sides that lean, and of an outline turned about a line that may cross it.

What has flat walls and is convex is told exactly, by its planes. Any other is sheets: each wall straight from one end
to the other, and what is within told at each height by the section there.
-/
import LeanKernel.Edit
import LeanKernel.Closed

namespace LeanKernel.Solid

/-- The body between two flat sections, each by its corners in the order they go round. With as many corners they are
joined in step. Else each side goes to what of the other section is furthest out its way: a corner, by a triangle, or a
side along it, by a trapezoid; so joined they are the two's hull. Every wall has to be flat and none to turn in:
`Net.loft` has the others. -/
def loft (a b : List P3) : Res Solid := do
  let body := hull (a ++ b)
  let .prim faces _ := body | throw "a loft of no body"
  -- On how many of the hull's faces some corners are, all of them.
  let on := fun (l : List P3) => (faces.filter fun (s, _) => l.all fun p => s.side p = 0).length
  if on a = 0 || on b = 0 then throw "a section of a loft that is not flat, or not at its end"
  if !(sides a ++ sides b).all fun (p, q) => on [p, q] ≥ 2 then throw "a section of a loft that turns in"
  if a.length = b.length && !((sides a).zip (sides b)).all fun ((p, q), (r, s)) => on [p, q, r, s] ≥ 1 then
    throw "a wall of a loft that is not flat, or turns in"
  return body

end LeanKernel.Solid

namespace LeanKernel.Net
open scoped FloatConst


/-! ### Outlines: here each goes round to the left, its body to the left of it -/

/-- A part of an outline as a curve, at a height. -/
def Turned.path (g : Turned) (z : Float) : Path := match g with
  | .line (a, b) (c, d) => Net.line ⟨a, b, z⟩ ⟨c, d, z⟩
  | .arc (x, y) r a b => fun t => let w := a + (b - a) * t; ⟨x + r * w.cos, y + r * w.sin, z⟩

/-- A part of an outline in parts: no arc over half a turn, and where `axis`, none to both sides of the line `x = 0`. -/
def Turned.parted (g : Turned) (axis : Bool := false) : Array Turned := match g with
  | .line (a, b) (c, d) =>
    if axis && a * c < 0 then let m := (0.0, b + (d - b) * a / (a - c)); #[.line (a, b) m, .line m (c, d)] else #[g]
  | .arc (c, d) r a b =>
    -- (No number where it does not come to that line, and so in no part of it.)
    let w := (-c / r).acos
    let turns : Array Float := if axis then #[-2, -1, 0, 1, 2] else #[]
    let marks := (turns.flatMap fun k => #[2 * pi * k + w, 2 * pi * k - w]).filter fun t => (t - a) * (t - b) < -1e-9
    let l := #[a] ++ marks.qsort (fun s t => if a < b then s < t else t < s) ++ #[b]
    (Array.range (l.size - 1)).flatMap fun i =>
      let s := l[i]!; let e := l[i + 1]!; let far := (e - s).abs
      let n := if far < 1e-9 then 0 else if far > pi + 1e-9 then 2 else 1
      (Array.range n).map fun k => Turned.arc (c, d) r (s + (e - s) * k.real / n.real) (s + (e - s) * (k + 1).real / n.real)

/-- The outline round some circles one after another, straight along both of each two that follow. Each by its middle and
its radius, this below zero where the outline turns to the right round it. -/
def belted (l : Array ((Float × Float) × Float)) : Array Turned :=
  let n := l.size
  -- The way out of the straight part from one to the next.
  let out := fun (i : Nat) =>
    let ((x, y), r) := l[i % n]!; let ((z, w), k) := l[(i + 1) % n]!
    let u := z - x; let v := w - y
    Float.atan2 v u - ((r - k) / (u * u + v * v).sqrt).acos
  let arcs := (Array.range n).map fun i =>
    let (c, r) := l[i]!; let a := out (i + n - 1)
    let t := out i - a; let t := t - 2 * pi * (t / (2 * pi)).floor
    if r > 0 then Turned.arc c r a (a + t) else Turned.arc c (-r) (a + pi) (a + t - pi)
  (Array.range n).flatMap fun i =>
    let g := arcs[i]!; let p := g.path 0 1; let q := arcs[(i + 1) % n]!.path 0 0
    #[g, .line (p.x, p.y) (q.x, q.y)]

/-- The body between two flat ends whose section at each height is what its walls are there: they go by their first
number round it and by their second up it, in the frame's own places. `within` tells a place by its height first. -/
def walled (f : Frame) (walls : Array Skin) (z0 z1 : Float) (within : Float → Float → Float → Bool) : Shape :=
  -- An end is what its plane has within the walls; none where they close in to a tip.
  let end_ := fun (z v : Float) =>
    let l := walls.flatMap fun w => (Array.range 9).map fun i => w.at_ (i.real / 8) v
    let lo := l.foldl lower l[0]!; let hi := l.foldl upper l[0]!
    let m := (lo + hi).smul 0.5; let r := (hi - lo).smul 0.5; let g := (hi - lo).len * 0.0731
    if g < 1e-9 * (z1 - z0).abs then #[] else #[flat (f.at_ m.x m.y z) (f.x.smul (r.x + g)) (f.y.smul (r.y + g * 1.13))]
  ⟨walls.map (fun w => (⟨fun u v => f.put (w.at_ u v), .spline⟩ : Skin)) ++ end_ z0 0 ++ end_ z1 1, fun p =>
    let q := f.back p
    if q.z < min z0 z1 || q.z > max z0 z1 then 1 else if within q.z q.x q.y then -1 else 1, false⟩

/-! ### Lofts -/

/-- The places a convex outline has furthest out each way: from a way to another, a round part or a corner. Where one
ends and the next begins elsewhere, there is a straight side. -/
def furthest (l : Array Turned) : Res (Array (Float × Float × (Float → Pt))) := do
  let mut out : Array (Float × Float × (Float → Pt)) := #[]
  let ways := fun (g : Turned) => match g with
    | .line (a, b) (c, d) => let w := Float.atan2 (d - b) (c - a) - pi / 2; (w, w)
    | .arc _ _ a b => (a, b)
  for i in [0:l.size] do
    let g := l[i]!
    if let .arc (x, y) r a b := g then
      if b < a then throw "a section that turns in, to loft to one of other parts"
      out := out.push (a, b, fun w => ⟨x + r * w.cos, y + r * w.sin, 0⟩)
    let p := g.path 0 1
    let a := (ways g).2; let t := (ways l[(i + 1) % l.size]!).1 - a; let t := t - 2 * pi * (t / (2 * pi)).round
    if t < -1e-9 then throw "a section that turns in, to loft to one of other parts"
    if t > 1e-9 then out := out.push (a, a + t, fun _ => p)
  return out

/-- The body between the outline `a` in a frame's plane and `b` at `h` over it, its walls straight from one to the other.
With as many parts they are joined in step, if wanted so. Else by their ways out, both convex: what either has furthest
out some way goes to what the other has there, a side to a side along it or to a corner, a round to a round or to a
corner, so that each wall can be laid flat. (A circle of no radius is a tip.) -/
def loft (f : Frame) (a b : Array Turned) (h : Float) (inStep : Bool := true) : Res Shape := do
  let mut walls : Array Skin := #[]
  if inStep && a.size == b.size then
    for (g, k) in a.zip b do
      let n := max g.parted.size k.parted.size
      for i in [0:n] do
        let part := fun (p : Path) => p.part (i.real / n.real) ((i + 1).real / n.real)
        walls := walls.push (ruled (part (g.path 0)) (part (k.path h)))
  else
    let p ← furthest (a.flatMap (·.parted)); let q ← furthest (b.flatMap (·.parted))
    if p.isEmpty || q.isEmpty then throw "a section of a loft that is nothing"
    let up := fun (p : Pt) => (⟨p.x, p.y, h⟩ : Pt)
    let wrap := fun (x : Float) => x - 2 * pi * (x / (2 * pi)).floor
    -- The ways where either goes on to another place, from one of them round.
    let o := p[0]!.1
    let cuts := ((p ++ q).map fun s => wrap (s.1 - o + 1e-9) - 1e-9).qsort (· < ·)
    let cuts := cuts.foldl (fun (l : Array Float) x => if l.isEmpty || x - l.back! > 2e-9 then l.push x else l) #[]
    -- What is furthest out from each of them to the next.
    let rows := (Array.range cuts.size).map fun i =>
      let s := o + cuts[i]!; let e := o + (if i + 1 < cuts.size then cuts[i + 1]! else cuts[0]! + 2 * pi)
      let m := (s + e) / 2
      let at_ := fun (l : Array (Float × Float × (Float → Pt))) =>
        let g := ((l.find? fun x => wrap (m - x.1) < x.2.1 - x.1).getD l[0]!).2.2
        ((fun t => g (s + (e - s) * t)) : Path)
      (at_ p, at_ q)
    let tiny := 1e-9 * h.abs
    let wall := fun (g k : Path) => if (g 1 - g 0).len < tiny && (k 1 - k 0).len < tiny then #[] else
      #[ruled g fun t => up (k t)]
    for i in [0:rows.size] do
      let (g, k) := rows[i]!; let (g', k') := rows[(i + 1) % rows.size]!
      walls := walls ++ wall g k ++ wall (line (g 1) (g' 0)) (line (k 1) (k' 0))
  let all := walls
  return walled f all 0 h fun z x y => within2 (outlined (all.map fun w => ((fun u => w.at_ u (z / h)) : Path))) x y

/-! ### Drafts -/

/-- The place nearest `p` that two parts of outlines, each run on, have in common. -/
def Turned.meet (g k : Turned) (p : Pt) : Float × Float :=
  -- A line by a place and a way, and a circle.
  let round := fun (a b u v x y r : Float) =>
    let n := (u * u + v * v).sqrt; let u := u / n; let v := v / n
    let t := (x - a) * u + (y - b) * v; let off := (x - a) * v - (y - b) * u
    let s := (max 0 (r * r - off * off)).sqrt
    let t := if (p.x - a) * u + (p.y - b) * v > t then t + s else t - s
    (a + t * u, b + t * v)
  match g, k with
  | .line (a, b) (c, d), .line (x, y) (z, w) =>
    let t := ((x - a) * (w - y) - (y - b) * (z - x)) / ((c - a) * (w - y) - (d - b) * (z - x))
    (a + t * (c - a), b + t * (d - b))
  | .line (a, b) (c, d), .arc (x, y) r _ _ => round a b (c - a) (d - b) x y r
  | .arc (x, y) r _ _, .line (a, b) (c, d) => round a b (c - a) (d - b) x y r
  | .arc (x, y) r _ _, .arc (z, w) s _ _ =>
    -- (On the line through both places the two have.)
    let u := z - x; let v := w - y; let n := u * u + v * v; let t := (n + r * r - s * s) / (2 * n)
    round (x + t * u) (y + t * v) (-v) u x y r

/-- A part of an outline moved out by `d`, up to where those beside it, moved as far, meet it; `sharp` tells which end at
a corner, the others touch the next all along. -/
def mitred (l : Array Turned) (sharp : Array Bool) (d : Float) (i : Nat) : Turned :=
  let n := l.size
  let moved := fun (i : Nat) => match l[i % n]! with
    | .line (a, b) (c, e) =>
      let k := d / ((c - a) * (c - a) + (e - b) * (e - b)).sqrt; let u := (e - b) * k; let v := (a - c) * k
      Turned.line (a + u, b + v) (c + u, e + v)
    | .arc c r a b => Turned.arc c (if b > a then r + d else r - d) a b
  let g := moved i
  let first := if sharp[(i + n - 1) % n]! then some (g.meet (moved (i + n - 1)) (l[i]!.path 0 0)) else none
  let last := if sharp[i]! then some (g.meet (moved (i + 1)) (l[i]!.path 0 1)) else none
  match g with
  | .line a b => .line (first.getD a) (last.getD b)
  | .arc c r a b =>
    let turn := fun (p : Option (Float × Float)) (t : Float) => match p with
      | none => t
      | some p => let w := Float.atan2 (p.2 - c.2) (p.1 - c.1); w - 2 * pi * ((w - t) / (2 * pi)).round
    .arc c r (turn first a) (turn last b)

/-- The body an outline draws from the height `z0` up to `z1`, its sides leaned by an angle about where they meet the
plane at `level`, in as they rise: a flat side stays flat, a round one is a cone's about its own middle, and corners stay
sharp. -/
def drafted (f : Frame) (l : Array Turned) (z0 z1 level angle : Float) : Res Shape := do
  let l := l.flatMap (·.parted)
  let n := l.size
  let sharp := (Array.range n).map fun i =>
    let a := (l[i]!.path 0).rate 1; let b := (l[(i + 1) % n]!.path 0).rate 0
    decide ((a.unit.cross b.unit).len > 1e-6)
  let side := fun (z : Float) (i : Nat) => mitred l sharp ((level - z) * angle.tan) i
  for z in [z0, z1] do
    for i in [0:n] do
      let gone := match l[i]!, side z i with
        | .line (a, b) (c, d), .line (x, y) (u, v) =>
          decide ((c - a) * (u - x) + (d - b) * (v - y) < -1e-9 * ((c - a) * (c - a) + (d - b) * (d - b)))
        | .arc _ _ a b, .arc _ r c d => decide (r < 0) || decide ((b - a) * (d - c) < -1e-9)
        | _, _ => true
      if gone then throw "a side that its draft leaves nothing of before the end"
  let walls := (Array.range n).map fun i =>
    (⟨fun u v => let z := z0 + (z1 - z0) * v; (side z i).path z u, .spline⟩ : Skin)
  return walled f walls z0 z1 fun z x y => (Array.range n).foldl (fun m i => m + (side z i).met (x, y)) 0 % 2 == 1

/-! ### Turning about a line across -/

/-- All that an outline passes through as it turns by an angle about a frame's third way, from its first way to its
second: drawn by how far out from that line, below zero to its other side, and how far along it. What is to the other
side goes round half a turn ahead: the body is both. -/
def turnedThrough (f : Frame) (l : Array Turned) (angle : Float) : Shape :=
  let whole : Bool := angle ≥ 2 * pi - 1e-9
  let n := max 1 (angle / pi - 1e-9).ceil.toUInt64.toNat
  let across := fun (g : Turned) => match g with
    | .line (a, b) (c, d) => Turned.line (-a, b) (-c, d)
    | .arc (c, d) r a b => Turned.arc (-c, d) r (pi - a) (pi - b)
  let walls := (l.flatMap (·.parted true)).flatMap fun g =>
    let x := (g.path 0 0.5).x
    -- (Along the line itself it draws nothing.)
    if x == 0 then #[] else
      let (g, o) := if x > 0 then (g, 0.0) else (across g, pi)
      (Array.range n).map fun k =>
        let s := g.over f (o + angle * k.real / n.real) (o + angle * (k + 1).real / n.real)
        -- (A ring's tube that comes to the axis is written as it is.)
        match s.form with
        | .ring _ _ R r => if R > r * (1 + 1e-9) then s else ({ s with form := .spline } : Skin)
        | _ => s
  -- Where it starts and where it stops, as flat sheets that have it all; half a turn on, that is one plane.
  let half : Bool := (angle - pi).abs < 1e-9
  let box := l.map fun g => match g with
    | .line (a, b) (c, d) => ((⟨min a c, min b d, 0⟩ : Pt), (⟨max a c, max b d, 0⟩ : Pt))
    | .arc (c, d) r _ _ => ((⟨c - r, d - r, 0⟩ : Pt), (⟨c + r, d + r, 0⟩ : Pt))
  let lo := box.foldl (fun m b => lower m b.1) box[0]!.1; let hi := box.foldl (fun m b => upper m b.2) box[0]!.2
  let (lo, hi) := if half then (lower lo ⟨-hi.x, lo.y, 0⟩, upper hi ⟨-lo.x, hi.y, 0⟩) else (lo, hi)
  let m := (lo + hi).smul 0.5; let r := (hi - lo).smul 0.5
  let stops : Array Float := if whole then #[] else if half then #[0] else #[0, angle]
  let ends := stops.map fun a =>
    let w := f.way ⟨a.cos, a.sin, 0⟩
    flat (f.o + w.smul m.x + f.z.smul m.y) (w.smul (r.x * 1.0531)) (f.z.smul (r.y * 1.0717))
  ⟨walls ++ ends, fun p =>
    let q := f.back p; let d := (q.x * q.x + q.y * q.y).sqrt
    let part := fun (s : Float) =>
      let p := (s * d, q.z)
      let far := l.foldl (fun m g => min m (g.far p)) 1e300
      let far := if l.foldl (fun n g => n + g.met p) 0 % 2 == 1 then -far else far
      -- How far it is out of what is between the first place and the last.
      let a := -(s * q.y); let b := s * (q.y * angle.cos - q.x * angle.sin)
      if whole then far else max far (if angle ≤ pi then max a b else min a b)
    min (part 1) (part (-1)), false⟩

end LeanKernel.Net
