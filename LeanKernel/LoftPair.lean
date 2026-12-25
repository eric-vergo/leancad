import LeanKernel.LoftBuilt
import LeanKernel.PatchCell

/-!
# How two lofts lie to each other

In this file we define `Loft.Built.meeting`, which tells of two lofts whether they are apart, or one of them is inside the
other between the ends of both.

Two lofts whose heights go along the same direction are compared cross-section by cross-section. We take a piece of each skin
over the same heights, and write the difference of a point on the one and a point on the other at the same height as a
polynomial with a bound of its error (`Short`), in the places of the two points along their outlines and in the height.
If its part along some direction is nowhere zero, then the pieces do not meet. Otherwise one of the pieces is cut in two, or
the heights are. Where no two pieces meet, the outlines of the cross-sections do not meet at any height, so by continuity they
lie to each other in the same way at all heights, and one point of each skin tells which way.

That these steps are right is not proved as a theorem.

## Main definitions

* `LeanKernel.Loft.Built.Meeting`: what two lofts have in common.
* `LeanKernel.Loft.Built.meeting`: the same for two lofts, or the reason why it is not told.
* `LeanKernel.Loft.hollow`: a loft with holes in its outlines.

## Tags

loft, boolean operation, enclosure, containment
-/

namespace LeanKernel.Loft

deriving instance BEq for Fix
deriving instance BEq for Span

namespace Built

/-- A part of the box of a cell's coordinates: a middle and half a length. -/
abbrev Side := Rat × Rat

/-- A part of space: what is inside all of these surfaces, or outside those marked `true`. -/
abbrev Part := List (Surf × Bool)

/-- What two lofts have in common. -/
inductive Meeting where
  /-- Nothing, or a set of no volume. -/
  | apart
  /-- What of the first loft is in the part of space, which is between planes across it. -/
  | first (p : Part)
  /-- What of the second loft is in the part of space. -/
  | second (p : Part)
deriving Inhabited

/-- The same for the two lofts in the other order. -/
def Meeting.turned : Meeting → Meeting
  | .apart => .apart
  | .first p => .second p
  | .second p => .first p

/-- In how many stretches the wall `i` is looked at first, so that no arc turns by more than about half a unit in one. -/
def _root_.LeanKernel.Loft.bent (t : Loft) (i : Nat) : Nat :=
  t.spans.foldl (init := 1) fun n l => max n ((2 * Fix.size l[i]!.turn >>> Outline.bits).toNat + 1)

/-- The stretches of all walls of a loft that are looked at first. -/
def _root_.LeanKernel.Loft.stretches (t : Loft) : List (Nat × Side) :=
  (List.range t.spans[0]!.size).flatMap fun wall =>
    let n := t.bent wall
    (List.range n).map fun (i : Nat) => (wall, mkRat (2 * i + 1) (2 * n), mkRat 1 (2 * n))

/-- The axis along which `j` changes most. -/
def _root_.LeanKernel.Short.steepest (j : Short) : Nat := Id.run do
  let mut l : Array Int := #[0, 0, 0]
  for a in [1:j.c.size] do
    let (x, y, z) := Short.powers[a]!
    let v := Tight.size j.c[a]!
    if x > 0 then l := l.modify 0 (· + v)
    if y > 0 then l := l.modify 1 (· + v)
    if z > 0 then l := l.modify 2 (· + v)
  return if l[0]! ≥ l[1]! && l[0]! ≥ l[2]! then 0 else if l[1]! ≥ l[2]! then 1 else 2

/-- Bounds of the function. -/
def _root_.LeanKernel.Short.range (p : Short) : Int × Int :=
  let r := p.norm - Tight.size p.c[0]!
  (p.c[0]! - r, p.c[0]! + r)

/-- The shares `a` of the wall `wall`, on each of the loft's outlines. -/
def _root_.LeanKernel.Loft.stretch (t : Loft) (wall : Nat) (a : Side) : Array Span.Lines :=
  t.spans.map fun l => l[wall]!.lines Outline.bits Short.degree a.1 a.2

/-- The sum of `f w` times `z + a x + b y` over the tilted outlines of a layer (`Loft.lifts`), with their weights `w`. -/
def _root_.LeanKernel.Loft.lifted (t : Loft) (layer : Nat) (f : Cubic → Short) (x y : Short) (whole : Bool := true) : Short :=
  let of := fun (x : Fix) => let k := Outline.bits - Tight.bits; Short.const (x.lo >>> k) (Fix.up x.hi k)
  (t.lifts layer).foldl (init := Short.const 0 0) fun s (w, z, a, b) =>
    let p := ((of a).mul x).add ((of b).mul y)
    s.add ((f w).mul (if whole then (of z).add p else p))

/-- A point of the skin in the layer `layer`, in space, on the stretch of a wall whose outlines are `l`. Its place along the outline
is a polynomial in the variable `axis`, and its height in the third variable, over the shares `h` of the layer. -/
def _root_.LeanKernel.Loft.skinAt (t : Loft) (s : Seat) (axis layer : Nat) (l : Array Span.Lines) (h : Side) : V3 Short := Id.run do
  let up := Tight.bits - Tight.fine
  let line := fun (p : Tight.Two) => Short.along axis (p.c.map fun (x : Int) => x <<< up) (p.off <<< up)
  let one := fun (x : Rat) => (x * Tight.one).floor
  let mut x := Short.const 0 0
  let mut y := Short.const 0 0
  for i in [0:t.spans.size] do
    let w := (Cubic.about t.weights[layer]![i]! h.1 h.2).map one
    if w.any (· != 0) then
      let w := Short.along 2 w 4
      let l := l[i]!
      x := x.add (w.mul (line l.x))
      y := y.add (w.mul (line l.y))
  let (z₀, z₁) := (t.heights[layer]!, t.heights[layer + 1]!)
  let z := Short.along 2 #[one (z₀ + (z₁ - z₀) * h.1), one ((z₁ - z₀) * h.2)] 2
  let z := z.add (t.lifted layer (fun c => Short.along 2 ((Cubic.about c h.1 h.2).map one) 4) x y)
  let p : V3 Short := ⟨x.shifted t.scale, y.shifted t.scale, z⟩
  return if s == {} then p else V3.of s.o + V3.way (V3.of s.i) (V3.of s.j) (V3.of s.k) p

/-- Bounds of `n · p` for the points `p` of a loft, in multiples of `2⁻ᵇ`. Each cross-section reaches as far as its outline. -/
def reaches (t : Loft) (s : Seat) (n : P3) : Int × Int :=
  let half : Side := (1 / 2, 1 / 2)
  let l := (List.range t.weights.size).flatMap fun layer => t.stretches.map fun (wall, a) =>
    ((V3.of n).dot (t.skinAt s 0 layer (t.stretch wall a) half)).range
  l.foldl (fun (x, y) (u, v) => (min x u, max y v)) (l.headD (0, 0))

/-- Whether two lofts are apart, by a plane across a direction of one of their frames or an axis. -/
def areApart (a b : Loft × Seat) : Bool :=
  [vec 1 0 0, vec 0 1 0, vec 0 0 1, a.2.i, a.2.j, a.2.k, b.2.i, b.2.j, b.2.k].any fun n =>
    let (x, y) := reaches a.1 a.2 n; let (u, v) := reaches b.1 b.2 n
    y < u || v < x

/-- Whether two recipes' lofts are the same loft at the same place. -/
def same (a b : Loft × Seat) : Bool :=
  a.2 == b.2 && a.1.scale == b.1.scale && a.1.heights == b.1.heights && a.1.spans == b.1.spans && a.1.weights == b.1.weights

/-- A stretch of the wall of one loft and one of the other, over the same heights, which are shares of a range of heights in one
layer of each. -/
structure Two where
  range : Nat
  wall : Nat
  a : Side
  wall' : Nat
  a' : Side
  h : Side

/-- Whether the part of `q - p` along some direction in the plane is nowhere zero, and the axis along which it changes most
for the direction that comes closest to that. -/
def clearOf (p q : V3 Short) : Bool × Nat := Id.run do
  let x := q.x.sub p.x; let y := q.y.sub p.y
  let (u, v) := (Short.at_ 1 0 0, Short.at_ 0 1 0)
  let mut best : Int × Int × Nat := (0, 1, 0)
  for (a, b) in [shortened x.c[0]! y.c[0]!, shortened (-y.c[u]!) x.c[u]!, shortened (-y.c[v]!) x.c[v]!] do
    let f : Short := ⟨x.c.zipWith (fun x y => a * x + b * y) y.c, x.off * Tight.size a + y.off * Tight.size b⟩
    let mid := Tight.size f.c[0]!
    let rest := f.norm - mid
    if mid > rest then return (true, 0)
    if mid * best.2.1 ≥ best.1 * rest then best := (mid, rest, f.steepest)
  return (false, best.2.2)

/-- A stretch of a wall: whether it is of the second loft, the wall, and the shares. -/
abbrev Along := Bool × Nat × Side

/-- What has been computed so far of the skins, so that nothing is computed twice: stretches of the outlines, and pieces over a part
of a range of heights. -/
structure Seen where
  lines : Std.HashMap UInt64 (List (Along × Array Span.Lines)) := {}
  pieces : Std.HashMap UInt64 (List ((Along × Nat × Side) × V3 Short)) := {}

def keyOf (a : Side) : UInt64 := hash (a.1.num, a.1.den, a.2.den)

/-- A piece of a skin, from what has been computed or by `skin`, which takes the outlines from `line`. -/
def look (line : Along → Array Span.Lines) (skin : Bool → Nat → Side → Array Span.Lines → V3 Short) (p : Along) (range : Nat)
    (h : Side) : StateM Seen (V3 Short) := do
  let (second, wall, a) := p
  let short := hash (second, wall, keyOf a)
  let long := hash (short, range, keyOf h)
  let known := (← get).pieces.getD long []
  if let some (_, x) := known.find? (·.1 == (p, range, h)) then return x
  let lines := (← get).lines.getD short []
  let l ← match lines.find? (·.1 == p) with
    | some (_, l) => pure l
    | none =>
      let l := line p
      modify fun s => { s with lines := s.lines.insert short ((p, l) :: lines) }
      pure l
  let x := skin second range h l
  modify fun s => { s with pieces := s.pieces.insert long (((p, range, h), x) :: known) }
  return x

/-- Whether no two of these pieces meet, by cutting them until that shows. -/
def clear (look : Along → Nat → Side → StateM Seen (V3 Short)) : Nat → List Two → StateM Seen Bool
  | _, [] => return true
  | 0, _ => return false
  | work + 1, c :: rest => do
    let p ← look (false, c.wall, c.a) c.range c.h
    let q ← look (true, c.wall', c.a') c.range c.h
    let (yes, axis) := clearOf p q
    if yes then clear look work rest else
    let halves := fun (s : Side) => ((s.1 - s.2 / 2, s.2 / 2), (s.1 + s.2 / 2, s.2 / 2))
    let (c₁, c₂) := match axis with
      | 0 => let (x, y) := halves c.a; ({ c with a := x }, { c with a := y })
      | 1 => let (x, y) := halves c.a'; ({ c with a' := x }, { c with a' := y })
      | _ => let (x, y) := halves c.h; ({ c with h := x }, { c with h := y })
    clear look work (c₁ :: c₂ :: rest)

/-- How many pairs of pieces are looked at before it is given up to tell how two lofts lie to each other. -/
def effort : Nat := 8000

/-- What the lofts `a` and `b` have in common. It is refused where one is neither shown to be apart from the other nor
inside it between the ends of both. -/
def meeting (a b : Loft × Seat) : Res Meeting := do
  if same a b then return .first []
  if areApart a b then return .apart
  let (t, s) := a; let (r, m) := b
  -- Cross-sections in planes that are tilted are compared only where both lofts have the same planes.
  if t.isTilted || r.isTilted then
    let planes := fun (t : Loft) => (List.range t.weights.size).map t.lifts
    unless s == m && t.heights == r.heights && t.scale == r.scale && planes t == planes r do
      refuse .unsupported "bounds on the volume of two lofts that meet and whose outlines are not in the same planes, one of which is tilted"
  unless (s.k.cross m.k).isZero do
    refuse .unsupported "bounds on the volume of two lofts that meet and whose outlines are not in parallel planes"
  -- The second loft is seen in the frame of the first, where its height `z` is at `e z + shift`.
  let into := fun (v : P3) => (⟨v.dot s.i, v.dot s.j, v.dot s.k⟩ : P3)
  let m' : Seat := { o := into (m.o - s.o), i := into m.i, j := into m.j, k := into m.k }
  let some shift := m'.o.z.rat? | refuse .undecided "how two lofts lie to each other, one of which is higher by a number that is no fraction"
  let e : Rat := if (s.k.dot m.k).sign > 0 then 1 else -1
  let z := t.heights; let z' := r.heights.map fun x => e * x + shift
  let (lo, hi) := (z[0]!, z.back!)
  let (lo', hi') := (min z'[0]! z'.back!, max z'[0]! z'.back!)
  let (from_, to_) := (max lo lo', min hi hi')
  if to_ ≤ from_ then return .apart
  let cuts := ((z ++ z').filter fun x => from_ ≤ x && x ≤ to_).qsort (· < ·)
  let ranges := ((List.range (cuts.size - 1)).filterMap fun i =>
    let (x, y) := (cuts[i]!, cuts[i + 1]!)
    if x < y then some (x, y) else none).toArray
  -- The layer of a loft that holds a range, and the shares of that layer for shares `h` of the range.
  let layer := fun (z : Array Rat) (x y : Rat) => ((List.range (z.size - 1)).find? fun i =>
    min z[i]! z[i + 1]! ≤ x && y ≤ max z[i]! z[i + 1]!).getD 0
  let share := fun (z : Array Rat) (k : Nat) (x y : Rat) (h : Side) =>
    ((x + (y - x) * h.1 - z[k]!) / (z[k + 1]! - z[k]!), (y - x) * h.2 / (z[k + 1]! - z[k]!))
  let line := fun ((second, wall, a) : Along) => (if second then r else t).stretch wall a
  let skin := fun (second : Bool) (range : Nat) (h : Side) (l : Array Span.Lines) =>
    let (x, y) := ranges[range]!
    if second then let k := layer z' x y; r.skinAt m' 1 k l (share z' k x y h)
    else let k := layer z x y; t.skinAt {} 0 k l (share z k x y h)
  let start := (List.range ranges.size).flatMap fun range => t.stretches.flatMap fun (wall, a) =>
    r.stretches.map fun (wall', a') => (⟨range, wall, a, wall', a', (1 / 2, 1 / 2)⟩ : Two)
  -- Points of each skin halfway up each range, and where they are with respect to the other loft.
  let into := fun (t : Loft) (p : Short) =>
    let (lo, hi) := p.range
    let q : Rat := (if t.scale ≥ 0 then mkRat 1 (2 ^ t.scale.toNat) else (2 ^ (-t.scale).toNat : Nat)) / (2 ^ (Tight.bits - Tight.fine) : Nat)
    (⟨(lo * q).floor, (hi * q).ceil⟩ : Fix)
  let halfway : Side := (1 / 2, 0)
  let seconds := ranges.toList.flatMap fun (x, y) => r.stretches.map fun (wall, a) =>
    let k := layer z' x y
    let p := r.skinAt m' 0 k (r.stretch wall (a.1, 0)) (share z' k x y halfway)
    t.placeNear (into t p.x) (into t p.y) (.ofRat ((x + y) / 2))
  -- The first loft in the frame of the second.
  let back := fun (v : P3) => (⟨v.dot m.i, v.dot m.j, v.dot m.k⟩ : P3)
  let s' : Seat := { o := back (s.o - m.o), i := back s.i, j := back s.j, k := back s.k }
  let firsts := ranges.toList.flatMap fun (x, y) => t.stretches.map fun (wall, a) =>
    let k := layer z x y
    let p := t.skinAt s' 0 k (t.stretch wall (a.1, 0)) (share z k x y halfway)
    r.placeNear (into r p.x) (into r p.y) (.ofRat (e * ((x + y) / 2 - shift)))
  let both := fun (l : List Spot) => l.contains .inside && l.contains .outside
  if both firsts || both seconds then refuse .unsupported "bounds on the volume of two lofts whose skins cross each other"
  unless Id.run ((clear (look line skin) effort start).run' {}) do
    refuse .undecided "how two lofts lie to each other: their skins meet between the ends of both, or are too close to tell"
  let slab := fun (s : Seat) (lo hi : Option Rat) =>
    let at_ := fun (z : Rat) => s.k.dot s.o + Surd.ofRat z
    ((hi.map fun z => (Surf.plane s.k (at_ z), false)).toList ++ (lo.map fun z => (Surf.plane s.k (at_ z), true)).toList : Part)
  if seconds.contains .inside then return .second (slab s (if lo' < lo then some lo else none) (if hi < hi' then some hi else none))
  if firsts.contains .inside then return .first (slab s (if lo < lo' then some lo' else none) (if hi' < hi then some hi' else none))
  if firsts.contains .outside && seconds.contains .outside then return .apart
  refuse .undecided "how two lofts lie to each other"

end Built

/-- `hollow l holes` is the loft through the outlines `l`, less a loft for each of `holes`, which are lists of outlines, too. So each
outline has the outlines of the holes at its height as holes in it. Each hole has to be inside the loft, between the ends of
both, and apart from the others. All are of the same kind (`Loft.through`), but that the points of the holes' outlines are
matched by `within`. Where a skin leans at an end, that of a hole leans the same way as the outer one, so that the wall keeps
about its thickness there. A hole may go on beyond the ends, or end between them. -/
def hollow (l : List Outline) (holes : List (List Outline)) (skin : Skin := .smooth) (matching : Matching := .leastTwist)
    (within : Matching := matching) (below above : End := .free) : Built :=
  match made with
  | .ok b => b
  | .error why => .refused why
where made : Res Built := Res.during "Loft.hollow" do
  let outer ← through l skin matching below above
  let inner ← holes.mapM fun h => through h skin within below above
  for (t, i) in inner.zipIdx do
    match ← Built.meeting (t, {}) (outer, {}) with
    | .first _ => pure ()
    | _ => refuse .invalid s!"a loft whose hole {i + 1} is not inside it"
    for (r, j) in (inner.take i).zipIdx do
      match ← Built.meeting (r, {}) (t, {}) with
      | .apart => pure ()
      | _ => refuse .invalid s!"a loft with the holes {j + 1} and {i + 1} inside one another"
  return inner.foldl (fun b t => b \ t.built) outer.built

end LeanKernel.Loft
