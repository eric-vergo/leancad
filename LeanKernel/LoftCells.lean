import LeanKernel.GearVolume
import LeanKernel.LoftPair

/-!
# Bounds on the volume of a loft joined to solids, cut by them or intersected with them

In this file we define bounds on the volume of a recipe with smooth lofts in it (`Loft.Built`), as close together as is
asked for.

## The volume

Let `T` be such a recipe, and `T₀` the same with nothing in place of the lofts. The function that is 1 in `T` and 0 elsewhere
is a polynomial in the functions of the lofts and of the solids' parts. Two lofts in it are apart, or one is inside the other
between the ends of both (`Built.meeting`), and any other two are refused. So a product of the functions of two lofts is zero, or
that of one loft and of the space between two planes. The function of `T` is then that of `T₀`, plus for each loft its own times a
sum over parts of space (`Built.shares`). The volume of `T₀` is a solid's (`Solid.volumeWithin`), and for each loft we integrate
the sum over it.

For the integral we give a point of the loft by three numbers: its height, the place of a point `γ` on the outline of
the cross-section there, and the share `r` of the way from a centre `c` to `γ`. The map from these to space has the
Jacobian determinant `r (γ - c) × γ'` times the height of the layer. A point of the cross-section is covered as often in
the positive sense as in the negative and once more, and a point outside equally often in both, as the outline goes round
the one once and round the other not at all. So the centre need not see all of the outline.
The numbers' box is cut into cells. In each, the coordinates are polynomials (`Short`), and the surfaces of the solids
are followed over it as `Solid.volumeWithin` follows them. No cell holds an edge between two walls of the loft.

## Gears

For a gear in the recipe (`Built.toothed`) the volume is that of the recipe with the gear's core in its place, the cylinder within its teeth, and what
the teeth add. Let `V₀` and `V₁` be the volumes with the core and with the cylinder about the tips in its place. Where the ring between the two
cylinders is untouched by the rest of the recipe, `V₁ - V₀` is its volume, and the teeth add all of theirs. What is missing from it is an upper bound on
what is missing from the teeth.

That these steps are right is not proved as a theorem.

## Main definitions

* `LeanKernel.Loft.Built.volumeWithin`: bounds on the volume, and `LeanKernel.Loft.Built.told` the same in words.

## Tags

loft, boolean operation, volume, enclosure, change of variables
-/

namespace LeanKernel.Loft
namespace Built

open Tight (Tree)

/-! ### Cells of a loft -/

/-- A part of the boundary of a loft: its skin, or its lowest or highest outline's inside. -/
inductive Skirt where
  | skin
  | below
  | above
deriving BEq, Inhabited

/-- What has the same cross-section all along the direction `a`, and ends at planes across it. With `t` the number for which a
point is `t a` and something perpendicular to `a`, it is there for `t` from `lo` to `hi`. -/
structure Prism where
  a : P3
  around : List (Surf × Bool)
  lo : Option Surd
  hi : Option Surd
deriving Inhabited

/-- A cell of a loft: on the wall `wall` in the layer `layer`, the shares along the outline, from the centre to the
outline, and of the layer's height that it covers. `sum` is what is counted in it: recipes over the solids' surfaces, each
with 1 or -1. The counted part of the cell is from `lo` to `hi`, in multiples of `2⁻ᵇ`. It is cut next across the axis
`axis`, at `cut` of the way from its middle to its end. -/
structure Cell where
  /-- The number of the frame that the cell belongs to. -/
  of : Nat := 0
  wall : Nat
  layer : Nat
  a : Side
  r : Side
  h : Side
  sum : List (Int × Tree)
  lo : Int := 0
  hi : Int := 0
  axis : Nat := 0
  cut : Rat := 0
  /-- What the cell is a part of, and the number of the prism it is counted for, unless it is a part of the inside. -/
  on : Option (Skirt × Nat) := none
deriving Inhabited

/-- What the cells of one loft have in common. -/
structure Frame where
  t : Loft
  seat : Seat
  surfs : Array Surf
  /-- A point in each outline, from which it is measured. -/
  centres : Array (Int × Int)
  /-- Prisms, each as its direction in the loft's own coordinates and the two ends. -/
  prisms : Array (P3 × P3 × Short × Option Short) := #[]
  /-- What a cell's bounds are multiplied by, so that those of all lofts are in one unit. -/
  unit : Rat := 1

/-- The frame of a loft among surfaces. The centre of an outline is the mean of the ends of its pieces. -/
def Frame.of (t : Loft) (seat : Seat) (surfs : Array Surf) : Frame :=
  { t, seat, surfs, centres := t.spans.map fun l =>
      let p := l.map (·.start Outline.bits)
      let mean := fun (f : Fix × Fix → Fix) =>
        Int.shiftRight (p.foldl (fun s x => s + (f x).mid) 0 / (max 1 p.size : Nat)) (Outline.bits - Tight.bits)
      (mean (·.1), mean (·.2)) }

/-- The coordinates of the point in space, and what the Jacobian determinant is but for a factor that is constant in the
cell (`Frame.factor`). -/
def Frame.local_ (f : Frame) (c : Cell) : V3 Short × Short := Id.run do
  let t := f.t
  let up := Tight.bits - Tight.fine
  let line := fun (p : Tight.Two) => Short.along 0 (p.c.map fun (x : Int) => x <<< up) (p.off <<< up)
  let zero := Short.const 0 0
  -- The outline from its centre, and how it changes along itself; and the centre.
  let mut x := zero; let mut y := zero; let mut dx := zero; let mut dy := zero
  let mut cx := zero; let mut cy := zero
  for i in [0:t.spans.size] do
    let w := (Cubic.about t.weights[c.layer]![i]! c.h.1 c.h.2).map fun (x : Rat) => (x * Tight.one).floor
    if w.any (· != 0) then
      let w := Short.along 2 w 4
      let l := t.spans[i]![c.wall]!.lines Outline.bits Short.degree c.a.1 c.a.2
      let (p, q) := f.centres[i]!
      x := x.add (w.mul ((line l.x).sub (.const p p)))
      y := y.add (w.mul ((line l.y).sub (.const q q)))
      dx := dx.add (w.mul (line l.dx))
      dy := dy.add (w.mul (line l.dy))
      cx := cx.add ((Short.const p p).mul w)
      cy := cy.add ((Short.const q q).mul w)
  let one := fun (x : Rat) => (x * Tight.one).floor
  let r := Short.along 1 #[one c.r.1, one c.r.2] 2
  let px := (cx.add (r.mul x)).shifted t.scale
  let py := (cy.add (r.mul y)).shifted t.scale
  let (z₀, z₁) := (t.heights[c.layer]!, t.heights[c.layer + 1]!)
  let pz := Short.along 2 #[one (z₀ + (z₁ - z₀) * c.h.1), one ((z₁ - z₀) * c.h.2)] 2
  let j := r.mul ((x.mul dy).sub (y.mul dx))
  -- Where outlines are tilted, the height is more by what `Loft.lifts` gives, and changes with that.
  let (pz, j) := if !t.isTilted then (pz, j) else
    let (qx, qy) := (cx.add (r.mul x), cy.add (r.mul y))
    let dz := one ((z₁ - z₀) * c.h.2)
    (pz.add (t.lifted c.layer (fun w => Short.along 2 ((Cubic.about w c.h.1 c.h.2).map one) 4) qx qy),
      j.mul ((Short.const dz (dz + 1)).add (t.lifted c.layer (fun w => Short.along 2 ((Cubic.about w c.h.1 c.h.2).rate.map one) 4) qx qy)))
  let s := f.seat
  let p := if s == {} then ⟨px, py, pz⟩ else V3.of s.o + V3.way (V3.of s.i) (V3.of s.j) (V3.of s.k) ⟨px, py, pz⟩
  return (p, j)

/-- `t`, counted from the lower end of a prism, no less than zero and no more than the prism's length; and how far the point is past
each end that goes through the cell. -/
def clamped (t : Short) (long : Option Short) : Short × List Short :=
  let size := Tight.size
  let range := fun (t : Short) => let r := t.norm - size t.c[0]!; (t.c[0]! - r, t.c[0]! + r)
  let (lo, hi) := range t
  if hi ≤ 0 then (.const 0 0, []) else
  let past : Bool := match long with | some l => let (x, _) := range (t.sub l); decide (x ≥ 0) | none => false
  let short : Bool := match long with | some l => let (_, y) := range (t.sub l); decide (y ≤ 0) | none => true
  if past then (long.getD t, []) else if lo ≥ 0 && short then (t, []) else
  -- An end goes through the cell.
  let top := match long with | some l => min hi (range l).2 | none => hi
  let low := max 0 (match long with | some l => min lo (range l).1 | none => lo)
  ({ Short.const ((low + top) / 2) ((low + top) / 2) with off := (top - low) / 2 + 1 },
    (if lo < 0 then [t] else []) ++ match long with | some l => if short then [] else [t.sub l] | none => [])

/-- The coordinates of a point of the boundary, as polynomials of the first number of a cell and, on the skin, of the third or, on
an end, of the second; and what is integrated there: how far the point is past the start of the prism, but no further than
its length, times the part along the prism of the outward normal, whose length is that of the area; and how far the point is
past each end of the prism that goes through the cell. -/
def Frame.face (f : Frame) (c : Cell) (side : Skirt) (k : Nat) : V3 Short × Short × List Short := Id.run do
  let t := f.t
  let up := Tight.bits - Tight.fine
  let line := fun (p : Tight.Two) => Short.along 0 (p.c.map fun (x : Int) => x <<< up) (p.off <<< up)
  let zero := Short.const 0 0
  let one := fun (x : Rat) => (x * Tight.one).floor
  let (z₀, z₁) := (t.heights[c.layer]!, t.heights[c.layer + 1]!)
  let s := f.seat
  let put := fun (p : V3 Short) => if s == {} then p else V3.of s.o + V3.way (V3.of s.i) (V3.of s.j) (V3.of s.k) p
  let (a, over, lo, long) := f.prisms[k]!
  let a : V3 Short := V3.of a
  let mut x := zero; let mut y := zero; let mut dx := zero; let mut dy := zero
  let mut ex := zero; let mut ey := zero; let mut cx := zero; let mut cy := zero
  for i in [0:t.spans.size] do
    let w := (Cubic.about t.weights[c.layer]![i]! c.h.1 c.h.2).map fun (x : Rat) => (x * Tight.one).floor
    if w.all (· == 0) then continue
    let l := t.spans[i]![c.wall]!.lines Outline.bits Short.degree c.a.1 c.a.2
    if side == .skin then
      let rate := Short.along 2 ((Array.range (w.size - 1)).map fun i => w[i + 1]! * ((i + 1 : Nat) : Int)) (4 * w.size)
      let w := Short.along 2 w 4
      x := x.add (w.mul (line l.x)); y := y.add (w.mul (line l.y))
      dx := dx.add (w.mul (line l.dx)); dy := dy.add (w.mul (line l.dy))
      ex := ex.add (rate.mul (line l.x)); ey := ey.add (rate.mul (line l.y))
    else
      -- An end has a height of its own, which is where the cell's third number would be -1 or 1.
      let w := one ((Cubic.about t.weights[c.layer]![i]! (if side == .below then 0 else 1) 0)[0]!)
      let w := Short.const w (w + 1)
      let (p, q) := f.centres[i]!
      x := x.add (w.mul ((line l.x).sub (.const p p))); y := y.add (w.mul ((line l.y).sub (.const q q)))
      dx := dx.add (w.mul (line l.dx)); dy := dy.add (w.mul (line l.dy))
      cx := cx.add ((Short.const p p).mul w); cy := cy.add ((Short.const q q).mul w)
  let real := fun (p : Short) => p.shifted t.scale
  let (p, n) : V3 Short × Short := if side == .skin then
      let h := one ((z₁ - z₀) * c.h.2)
      let z := Short.along 2 #[one (z₀ + (z₁ - z₀) * c.h.1), h] 2
      let dz := Short.const h (h + 1)
      let (dx', dy', ex', ey') := (dx, dy, ex, ey)
      let (dx, dy, ex, ey) := (real dx, real dy, real ex, real ey)
      let flat := a.z.mul ((dx.mul ey).sub (dy.mul ex))
      -- The product of the changes along the outline and with the height.
      if !t.isTilted then (⟨real x, real y, z⟩, ((a.x.mul (dy.mul dz)).sub (a.y.mul (dx.mul dz))).add flat) else
      let at_ := fun (w : Cubic) => Short.along 2 ((Cubic.about w c.h.1 c.h.2).map one) 4
      let rate := fun (w : Cubic) => Short.along 2 ((Cubic.about w c.h.1 c.h.2).rate.map one) 4
      let z := z.add (t.lifted c.layer at_ x y)
      let along := t.lifted c.layer at_ dx' dy' false
      let up := (dz.add (t.lifted c.layer rate x y)).add (t.lifted c.layer at_ ex' ey' false)
      (⟨real x, real y, z⟩, ((a.x.mul ((dy.mul up).sub (along.mul ey))).add (a.y.mul ((along.mul ex).sub (dx.mul up)))).add flat)
    else
      let r := Short.along 1 #[one c.r.1, one c.r.2] 2
      let part := Short.along 1 #[one (c.r.1 * c.r.2), one (c.r.2 * c.r.2)] 2
      let n := part.mul (((real x).mul (real dy)).sub ((real y).mul (real dx)))
      let n := if side == .below then zero.sub n else n
      let z := one (if side == .below then z₀ else z₁)
      let z := Short.const z (z + 1)
      let (qx, qy) := (cx.add (r.mul x), cy.add (r.mul y))
      if !t.isTilted then (⟨real qx, real qy, z⟩, a.z.mul n) else
      -- The end is the plane at the height `z + s x + t y`, and the upward normal goes as `(-s, -t, 1)`.
      let at_ := fun (w : Cubic) => let w := one ((Cubic.about w (if side == .below then 0 else 1) 0)[0]!); Short.const w (w + 1)
      let unit := Short.const (one 1) (one 1)
      let slope := fun (x y : Short) => (t.lifted c.layer at_ x y false).shifted (-t.scale)
      let a' := (a.z.sub (a.x.mul (slope unit zero))).sub (a.y.mul (slope zero unit))
      (⟨real qx, real qy, z.add (t.lifted c.layer at_ qx qy)⟩, a'.mul n)
  let p := put p
  let along := ((V3.of over).dot p).sub lo
  let (w, ends) := clamped along long
  return (p, w.mul n, ends)

/-- The constant factor of the Jacobian determinant in the cell, in the loft's units. The outline's change is already that
over the cell's own variable. -/
def Frame.factor (f : Frame) (c : Cell) : Rat :=
  -- A part of the boundary has no third number, which would run over a length of two; and it is in the unit of what was given.
  if c.on.isSome then (if f.t.scale ≥ 0 then mkRat 1 (2 * 4 ^ f.t.scale.toNat) else mkRat (4 ^ (-f.t.scale).toNat) 2) else
  if f.t.isTilted then c.r.2 else
  c.r.2 * c.h.2 * (f.t.heights[c.layer + 1]! - f.t.heights[c.layer]!)

/-- Bounds of the integral of `j` over the part of the cell in the recipe `tree` over `sheets`, the axis and the place to
cut the cell at, and whether that place is where a plane goes. -/
def part (j : Short) (tree : Tree) (sheets : Array (Option Tight.Sheet)) : (Int × Int) × Nat × Rat := Id.run do
  let one := Tight.one
  match tree with
  | .all false => return ((0, 0), 0, 0)
  | .all true => return (j.integral, 3, 0)
  | .lit i flip =>
    if let some s := sheets[i]! then
      if s.kind == .plain then
        if let some ((x, y), axis) := (s.polys.head?).bind j.below? then
          let (u, v) := j.integral
          return (if flip then (u - y, v - x) else (x, y), axis, 0)
  | _ => pure ()
  let ((lo, hi), axis, cut) := Tight.measured tree tree.used sheets
  let mid := j.c[0]!
  let rest := j.norm - Tight.size mid
  -- What `mid` gives over the part, and no more than `rest` for each unit of volume beside it; or all but what the
  -- same gives over what is left of the cell.
  let times := fun (a b : Int) => if mid ≥ 0 then (mid * a, mid * b) else (mid * b, mid * a)
  let (x, y) := times lo hi
  let (all, all') := j.integral
  let (u, v) := times (8 * one - hi) (8 * one - lo)
  let least := max (x - rest * hi) (all * one - v - rest * (8 * one - lo))
  let most := min (y + rest * hi) (all' * one - u + rest * (8 * one - lo))
  let bounds := (least >>> Tight.bits, Tight.over2 most Tight.bits)
  -- Where the determinant changes more than what the surfaces leave open, the cell is cut across what changes it.
  if rest * min hi (8 * one - lo) > Tight.size mid * (hi - lo) then return (bounds, 3, 0)
  return (bounds, axis, mkRat cut 4)

/-- The part of a side of a cell from `x` to `y`, given as shares from -1 to 1. -/
def piece (s : Side) (x y : Rat) : Side := (s.1 + s.2 * (x + y) / 2, s.2 * (y - x) / 2)

/-- The part of the cell `c` from `x` to `y` along the axis `a`. -/
def Cell.between (c : Cell) (a : Nat) (x y : Rat) : Cell :=
  if a == 0 then { c with a := piece c.a x y } else if a == 1 then { c with r := piece c.r x y } else { c with h := piece c.h x y }

/-- What is counted in a cell, with the surfaces left out that do not matter there: the determinant, and each recipe with
the polynomials of its surfaces. -/
def Frame.look (f : Frame) (c : Cell) : (Short × List Short) × List (Int × Tree × Array (Option Tight.Sheet)) :=
  let (p, j, open_) := match c.on with
    | some (side, k) => f.face c side k
    | none => let (p, j) := f.local_ c; (p, j, [])
  let used := (c.sum.flatMap fun (_, t) => t.used).eraseDups
  let sheets := (Array.range f.surfs.size).map fun i => if used.contains i then some (Short.sheet f.surfs[i]! p) else none
  ((j, open_), c.sum.map fun (n, t) => (n, Tight.told t sheets))

/-- The axis along which what a short polynomial leaves out falls the most: along an arc, or else with the height. -/
def Frame.roughest (f : Frame) (c : Cell) : Nat :=
  let bow := f.t.spans.foldl (init := (0 : Int)) fun m l => max m (Fix.size l[c.wall]!.turn)
  let along := mkRat bow (2 ^ Outline.bits) * c.a.2
  match c.on with
  | some (.below, _) | some (.above, _) => 0
  | _ => if along * 2 ≥ c.h.2 then 0 else 2

/-- The cell with its bounds, and where to cut it. -/
def Frame.measure (f : Frame) (c : Cell) (seen : (Short × List Short) × List (Int × Tree × Array (Option Tight.Sheet))) : Cell := Id.run do
  let ((j, open_), told) := seen
  -- The axes that the cell can be cut across: a part of the boundary has only two of them.
  let some_ := fun (a : Nat) => match c.on with
    | some (side, _) => if a == 0 || a == (if side == .skin then 2 else 1) then a else Short.steepest (open_.headD j)
    | none => a
  let mut lo : Int := 0; let mut hi : Int := 0
  let mut best : Int × Nat × Rat := (-1, 0, 0)
  for (n, t, l) in told do
    let ((x, y), axis, cut) := part j t l
    if y - x > best.1 then best := match open_ with
      | t :: _ => (y - x, t.steepest, 0)
      | [] => if axis == 3 || some_ axis != axis then (y - x, j.steepest, 0) else (y - x, axis, cut)
    if n > 0 then lo := lo + n * x; hi := hi + n * y else lo := lo + n * y; hi := hi + n * x
  let k := f.factor c * f.unit
  -- What is open may come from the cut off terms alone, and not from a surface.
  if open_.isEmpty && best.1 ≤ 40 * j.off then best := (best.1, f.roughest c, 0)
  return { c with
    sum := told.map fun (n, t, _) => (n, t), lo := (lo * k).floor, hi := (hi * k).ceil, axis := best.2.1, cut := best.2.2 }

/-- For a surface that goes straight across the cell, the axis it is perpendicular to and where it meets it. -/
def across? (s : Tight.Sheet) : Option (Nat × Int) := do
  let p ← s.polys.head?
  -- A polynomial of the first degree in each variable may still have products of them.
  if s.kind != .plain || p.n != 1 || (List.range 8).any (fun x => [3, 5, 6, 7].contains x && p.c[x]! != 0) then none else p.flat?

/-- The cells that `c` is cut into at the planes that go straight across it, those at the ends of a prism among them, each
measured. -/
def Frame.settle (f : Frame) : Nat → Cell → List Cell
  | 0, c => [f.measure c (f.look c)]
  | fuel + 1, c =>
    let seen := f.look c
    let ends := seen.1.2.findSome? fun t => across? ⟨.plain, [t.poly]⟩
    let flat := ends <|> seen.2.findSome? fun (_, t, l) => t.used.findSome? fun i => match l[i]! with
      | some s => across? s
      | none => none
    match flat with
    | none => [f.measure c seen]
    | some (a, x) =>
      -- A sliver that holds the plane is a cell of its own, so that the others are to one side of it.
      let grain : Nat := 2 ^ 50
      let x := mkRat (x >>> (Tight.bits - 50)) grain
      let e := mkRat 1 grain
      let (x, y) := (max (-1) (min 1 (x - e)), max (-1) (min 1 (x + 2 * e)))
      let c := { c with sum := seen.2.map fun (x : Int × Tree × Array (Option Tight.Sheet)) => (x.1, x.2.1) }
      let part := fun (x y : Rat) => c.between a x y
      (if -1 < x then f.settle fuel (part (-1) x) else []) ++ (if x < y then let c := part x y; [f.measure c (f.look c)] else []) ++
        if y < 1 then f.settle fuel (part y 1) else []

/-- The cells that `c` is cut into at the place to cut it. -/
def Frame.next (f : Frame) (c : Cell) : List Cell :=
  f.settle 4 (c.between c.axis (-1) c.cut) ++ f.settle 4 (c.between c.axis c.cut 1)

/-- Cells by how much each leaves open, in powers of two, and the bounds of all together. -/
structure Queue where
  rows : Array (List Cell) := Array.replicate (Tight.bits + 32) []
  lo : Int := 0
  hi : Int := 0
deriving Inhabited

def Queue.put (q : Queue) (c : Cell) : Queue :=
  let w := (c.hi - c.lo).toNat
  let q := { q with lo := q.lo + c.lo, hi := q.hi + c.hi }
  if w ≤ 2 then q else { q with rows := q.rows.modify (min w.log2 (q.rows.size - 1)) (c :: ·) }

/-- A cell that leaves the most open, up to the power `k`, and the queue without it. -/
def Queue.pop (q : Queue) : Nat → Option (Cell × Queue)
  | 0 => none
  | k + 1 => match q.rows[k]! with
    | c :: rest => some (c, { q with rows := q.rows.set! k rest, lo := q.lo - c.lo, hi := q.hi - c.hi })
    | [] => q.pop k

/-- Cuts cells until the bounds of `q` are no further apart than `enough` says for them, or the work is done. -/
def search (next : Cell → List Cell) (enough : Int → Int → Bool) : Nat → Nat → Queue → Queue × Nat
  | 0, n, q => (q, n)
  | work + 1, n, q =>
    if enough q.lo q.hi then (q, n) else match q.pop q.rows.size with
    | none => (q, n)
    | some (c, q) => let l := next c; search next enough (work + 1 - max 1 l.length) (n + l.length) (l.foldl Queue.put q)
termination_by work => work
decreasing_by simp_wf; omega

/-! ### Sums of prisms and other parts -/

/-- What is in both parts. -/
def _root_.LeanKernel.Loft.Built.Part.and (a b : Part) : Part := a ++ b.filter fun x => !a.contains x

/-- A function that is a sum of whole multiples of the function that is 1 in a part and 0 elsewhere. -/
abbrev Sum := List (Int × Part)

def Sum.put (l : Sum) (n : Int) (p : Part) : Sum := match l with
  | [] => if n = 0 then [] else [(n, p)]
  | (m, q) :: rest =>
    if p.length == q.length && p.all q.contains then (if m + n = 0 then rest else (m + n, q) :: rest) else (m, q) :: Sum.put rest n p

def Sum.plus (a b : Sum) (k : Int := 1) : Sum := b.foldl (fun l (n, p) => l.put (k * n) p) a

/-- The product, without the products of parts that are known to be apart. -/
def Sum.times (apart : Part → Part → Bool) (a b : Sum) : Sum :=
  a.foldl (fun l (n, p) => b.foldl (fun l (m, q) => if apart p q then l else l.put (n * m) (p.and q)) l) []

/-- The function that is 1 in a solid and 0 elsewhere, but for a set of no volume. It is `none` where it has too many terms. -/
def sumOf (apart : Part → Part → Bool) : Solid → Option Sum
  | .prim l _ => some [(1, l)]
  | .union a b => do few ((((← sumOf apart a).plus (← sumOf apart b))).plus ((← sumOf apart a).times apart (← sumOf apart b)) (-1))
  | .inter a b => do few ((← sumOf apart a).times apart (← sumOf apart b))
  | .diff a b => do few ((← sumOf apart a).plus ((← sumOf apart a).times apart (← sumOf apart b)) (-1))
  | .refused _ => none
  | .note _ s => sumOf apart s
where few (l : Sum) : Option Sum := if l.length ≤ 64 then some l else none

/-- There are no bounds with a shape in the recipe that is computed in floating point. -/
def noBounds {α : Type} (t : Approx) : Res α :=
  refuse .unsupported s!"bounds on the volume of a part with {t.told} in it, which is approximate"

/-- For each of the lofts `l`, the sum that its function is multiplied by in that of the recipe, and before these the sum
without a loft. `meet` tells what a loft has in common with each up to itself. -/
def shares (apart : Part → Part → Bool) (l : Array (Loft × Seat)) (meet : Array (Array (Res Meeting))) : Built → Res (Array Sum)
  | .solid s => do
    let some x := sumOf apart s | much
    return (none_).set! 0 x
  | .loft t s => return (none_).set! (l.findIdx (same (t, s)) + 1) [(1, [])]
  | .union a b => do
    let a ← shares apart l meet a; let b ← shares apart l meet b
    few (plus (plus a b 1) (← times a b) (-1))
  | .inter a b => do few (← times (← shares apart l meet a) (← shares apart l meet b))
  | .diff a b => do let a ← shares apart l meet a; few (plus a (← times a (← shares apart l meet b)) (-1))
  | .approx t .. => noBounds t
  | .refused why => throwThe Refusal why
where
  none_ : Array Sum := Array.replicate (l.size + 1) []
  much {α : Type} : Res α := refuse .unsupported "bounds on the volume of a loft with so many solids that overlap"
  few (a : Array Sum) : Res (Array Sum) := if a.all fun x => x.length ≤ 64 then return a else much
  plus (a b : Array Sum) (k : Int) : Array Sum := a.zipWith (fun x y => x.plus y k) b
  times (a b : Array Sum) : Res (Array Sum) := do
    let mut out := none_
    for i in [0:a.size] do
      for j in [0:b.size] do
        let x := a[i]!.times apart b[j]!
        if x.isEmpty then continue
        if i == 0 || j == 0 then out := out.modify (max i j) (·.plus x) else
        match ← if j ≤ i then meet[i - 1]![j - 1]! else (meet[j - 1]![i - 1]!).map (·.turned) with
        | .apart => pure ()
        | .first p => out := out.modify i (·.plus (x.times apart [(1, p)]))
        | .second p => out := out.modify j (·.plus (x.times apart [(1, p)]))
    return out

/-- The parts that the solids are made of, each with the box that its recipe gives. -/
def _root_.LeanKernel.Solid.boxedParts : Solid → List (Part × Option Box)
  | .prim l b => [(l, b)]
  | .union a b | .inter a b | .diff a b => a.boxedParts ++ b.boxedParts
  | .refused _ => []
  | .note _ s => s.boxedParts

def boxedParts : Built → List (Part × Option Box)
  | .solid s => s.boxedParts
  | .loft .. | .approx .. | .refused _ => []
  | .union a b | .inter a b | .diff a b => a.boxedParts ++ b.boxedParts

/-- The part as a prism along `a`, if it is one. -/
def Part.along (p : Part) (a : P3) : Option Prism := do
  let two := a.dot a
  let mut out : Prism := { a, around := [], lo := none, hi := none }
  for (s, flip) in p do
    match s with
    | .plane n d =>
      let k := n.dot a
      if k.isZero then out := { out with around := (s, flip) :: out.around }
      else if (n.cross a).isZero then
        let at_ := d / k
        -- `t ≤ d / (n · a)` inside, where `n` goes the way of `a`.
        if (k.sign > 0) != flip then out := { out with hi := some (match out.hi with | some x => if (at_ - x).sign < 0 then at_ else x | none => at_) }
        else out := { out with lo := some (match out.lo with | some x => if (x - at_).sign < 0 then at_ else x | none => at_) }
      else none
    | .cyl _ b _ => if (a.cross b).isZero then out := { out with around := (s, flip) :: out.around } else none
    | _ => none
  if two.sign ≤ 0 then none else return out

/-- The part as a prism along one of its cylinders, or else along the height of the loft or what one of its planes is
perpendicular to. A part between planes across the loft's height is left to the cells of its inside, which are cut
there, unless the cross-sections are tilted, for which `flat` is `false`. -/
def Part.prism (p : Part) (up : P3) (flat : Bool) : Option Prism :=
  if flat && p.all fun (s, _) => match s with | .plane n _ => (n.cross up).isZero | _ => false then none else
  let ways := (p.filterMap fun (s, _) => match s with | .cyl _ a _ => some a | _ => none).take 1
  let ways := if ways.isEmpty then up :: (p.filterMap fun (s, _) => match s with | .plane n _ => some n | _ => none) else ways
  ways.findSome? fun a => Part.along p a

/-! ### The volume -/

/-- For the loft of a frame, the integral over it of a sum of functions, without its parts that have to be followed, in the loft's own
unit; and for these the frame and the cells to start with, each with the number `of`. -/
def Frame.start (base : Frame) (of : Nat) (parts : Sum) : Iv × Frame × List Cell := Id.run do
  let t := base.t
  let seat := base.seat
  let layers := List.range t.weights.size
  let half : Side := (1 / 2, 1 / 2)
  let inner := fun (sum : List (Int × Tree)) => layers.flatMap fun layer => t.stretches.map fun (wall, a) =>
    ({ of, wall, layer, a, r := half, h := half, sum } : Cell)
  -- A surface that all of the loft is on one side of is left out, and so is a part that none of the loft is in.
  let places := (inner []).map fun c => (base.local_ c).1
  -- An end that is not tilted is in a plane across the height, and all of the loft is on one side of that (`Loft.rising`).
  let past := fun (s : Surf) => match s with
    | .plane n d =>
      let k := n.dot seat.k
      if k.isZero || !(n.cross seat.k).isZero then none else
      let h := d / k - seat.k.dot seat.o
      if t.planes[0]!.isNone && (h - Surd.ofRat t.heights[0]!).sign ≤ 0 then some (decide (k.sign < 0))
      else if t.planes[t.last]!.isNone && (h - Surd.ofRat t.heights.back!).sign ≥ 0 then some (decide (k.sign > 0)) else none
    | _ => none
  let side := fun (s : Surf) => (past s).or <|
    let l := places.map fun p => match (Tight.told (.lit 0 false) #[some (Short.sheet s p)]).1 with
      | .all x => some x
      | _ => none
    if l.all (· == some true) then some true else if l.all (· == some false) then some false else none
  let sides := (parts.flatMap fun (_, p) => p.map (·.1)).foldl (fun (l : List Surf) s => if l.contains s then l else s :: l) []
  let sides := sides.map fun s => (s, side s)
  let told := fun (s : Surf) => ((sides.find? fun x => x.1 == s).map (·.2)).join
  let parts := parts.foldl (init := ([] : Sum)) fun l (n, p) =>
    if p.any fun (s, flip) => told s == some flip then l else Sum.put l n (p.filter fun (s, _) => (told s).isNone)
  -- A part that is a prism is integrated over the loft's boundary, and another one over its inside.
  let mut own := Iv.ofRat 0
  let mut surfs : Array Surf := #[]
  let mut prisms := #[]
  let mut start : List Cell := []
  let cells := fun (sides : List (Skirt × Nat)) (on : Skirt → Skirt × Nat) (sum : List (Int × Tree)) =>
    sides.flatMap fun (side, layer) => t.stretches.map fun (wall, a) =>
      ({ of, wall, layer, a, r := half, h := half, sum, on := some (on side) } : Cell)
  let ends := [(Skirt.below, 0), (.above, t.weights.size - 1)] ++ layers.map fun k => (Skirt.skin, k)
  for (n, p) in parts do
    if p.isEmpty then own := own + t.weighedVolume * Iv.ofRat n else
    let ids := p.map fun (s, _) => s
    let (from_, all) := (surfs.size, surfs ++ ids.toArray)
    let tree := fun (l : Part) => l.foldl (fun (x : Tree) y => x.both' (.lit (from_ + (ids.idxOf y.1)) y.2)) (.all true)
    surfs := all
    match Part.prism p seat.k (!t.isTilted) with
    | none => start := start ++ inner [(n, tree p)]
    | some x =>
      let over := V3.smul (1 / x.a.dot x.a) x.a
      let a : P3 := ⟨x.a.dot seat.i, x.a.dot seat.j, x.a.dot seat.k⟩
      let short := fun (x : Surd) => (Arith.of x : Short)
      let on := fun (side : Skirt) => (side, prisms.size)
      -- Without a lower end, any number does that no point of the loft is below.
      let lo := match x.lo with
        | some x => short x
        | none =>
          let f := { base with prisms := prisms.push (a, over, Short.const 0 0, none) }
          let least := (cells ends on []).foldl (init := (0 : Int)) fun m c =>
            let (p, _) := f.face c ((c.on.map (·.1)).getD .skin) prisms.size
            let t := (V3.of over).dot p
            min m (t.c[0]! - (t.norm - Tight.size t.c[0]!))
          Short.const (least - 1) (least - 1)
      if let (some a, some b) := (x.lo, x.hi) then if (a - b).sign ≥ 0 then continue
      prisms := prisms.push (a, over, lo, x.hi.map fun x => (short x).sub lo)
      start := start ++ cells (if a.z.isZero && !t.isTilted then ends.drop 2 else ends) on [(n, tree x.around)]
  return (own, { base with surfs, prisms }, start)

/-- `volumeWithin` for a recipe with no shape in floating point. -/
def plainWithin (b : Built) (ask : Tight.Ask) : Res Tight.Answer := do
  if let some why := b.no then throwThe Refusal why
  if let (t, _) :: _ := b.approximations then noBounds t
  let l := b.lofts.foldl (fun (l : Array (Loft × Seat)) x => if l.any (same x) then l else l.push x) #[]
  let some (first, _) := l[0]? |
    match b.without with
    | some s => s.volumeWithin ask
    | none => refuse .invalid "a recipe of nothing"
  let rest : Tight.Answer ← match b.without with
    | some s => s.volumeWithin { ask with share := ask.share / 4, width := ask.width / 4 }
    | none => pure { lo := 0, hi := 0, reached := true, cells := 0 }
  -- Parts are apart where boxes that are shown to hold them are.
  let boxes := (b.boxedParts.filterMap fun (p, x) => do
    let x ← x
    if Solid.heldBy 2000 (.prim p (some x)) x then some (p, x.widened) else none)
  let within := fun (p : Part) => boxes.filterMap fun (q, x) => if q.all p.contains then some x else none
  let apart := fun (p q : Part) => (within p).any fun x => (within q).any fun y =>
    x.hi.1 < y.lo.1 || y.hi.1 < x.lo.1 || x.hi.2.1 < y.lo.2.1 || y.hi.2.1 < x.lo.2.1 || x.hi.2.2 < y.lo.2.2 || y.hi.2.2 < x.lo.2.2
  let parts ← shares apart l (l.mapIdx fun i x => (l.extract 0 (i + 1)).map (meeting x)) b
  -- All cells are in the unit of the first loft.
  let mut own := Iv.ofRat 0
  let mut frames := #[]
  let mut start : List Cell := []
  for ((t, seat), i) in l.toList.zipIdx do
    let k := t.scale - first.scale
    let unit : Rat := if k ≥ 0 then (4 ^ k.toNat : Nat) else mkRat 1 (4 ^ (-k).toNat)
    let (x, f, cells) := ({ Frame.of t seat #[] with unit } : Frame).start i parts[i + 1]!
    own := own + t.unscaled 2 x
    frames := frames.push f
    start := start ++ cells.flatMap (f.settle 4)
  let unit := first.unscaled 2 (Iv.ofRat (mkRat 1 (2 ^ Tight.bits)))
  let base := own + ⟨rest.lo, rest.hi⟩
  let of := fun (lo hi : Int) => ((base.lo + lo * unit.lo, base.hi + hi * unit.lo) : Rat × Rat)
  let enough := fun (lo hi : Int) => let (x, y) := of lo hi; decide (y - x ≤ max ask.width (ask.share * x))
  let (q, cells) := search (fun c => match frames[c.of]? with | some f => f.next c | none => [c]) enough ask.cells start.length (start.foldl Queue.put {})
  let (lo, hi) := of q.lo q.hi
  return { lo := max 0 lo, hi, reached := enough q.lo q.hi, cells := cells + rest.cells }

/-- The first shape in floating point, where it stands, whether `b` has more in it where that shape does, or else less, and `b` with another recipe in its place. -/
def first : Built → Option (Approx × Seat × Bool × (Built → Built))
  | .solid _ | .loft .. | .refused _ => none
  | .approx t seat _ => some (t, seat, true, id)
  | .union a b => (a.first.map fun (t, s, more, put) => (t, s, more, fun x => .union (put x) b)) <|>
      b.first.map fun (t, s, more, put) => (t, s, more, fun x => .union a (put x))
  | .inter a b => (a.first.map fun (t, s, more, put) => (t, s, more, fun x => .inter (put x) b)) <|>
      b.first.map fun (t, s, more, put) => (t, s, more, fun x => .inter a (put x))
  | .diff a b => (a.first.map fun (t, s, more, put) => (t, s, more, fun x => .diff (put x) b)) <|>
      b.first.map fun (t, s, more, put) => (t, s, !more, fun x => .diff a (put x))

/-- Bounds on the volume of a recipe with the gear `g` in the place that `put` fills, where `within` gives them for a recipe with one shape in floating point less. -/
def toothed (g : Gear.Spec) (seat : Seat) (more : Bool) (put : Built → Built) (ask : Tight.Ask)
    (within : Built → Tight.Ask → Res Tight.Answer) : Res Tight.Answer := do
  let (some (core, r), some (full, r'), some teeth) := (g.drum false, g.drum true, g.teethVolume) | noBounds (.gearOf g)
  let ask' := { ask with share := ask.share / 8, width := ask.width / 8 }
  let set := fun (s : Solid) => return put (.solid (← s.placed seat.o seat.i seat.j seat.k))
  let x ← within (← set core) ask'
  let y ← within (← set full) ask'
  let ring := Iv.pi * Iv.ofSurd ((r' * r' - r * r) * g.width)
  let missing := max 0 (min teeth.hi (ring.hi - if more then y.lo - x.hi else x.lo - y.hi))
  let adds : Iv := ⟨teeth.lo - missing, teeth.hi⟩
  let sum := (⟨x.lo, x.hi⟩ : Iv) + if more then adds else -adds
  let lo := max 0 sum.lo
  return { lo, hi := sum.hi, reached := sum.hi - lo ≤ max ask.width (ask.share * lo), cells := x.cells + y.cells }

/-- `b.volumeWithin ask` is bounds on the volume of `b`. A recipe is refused in which two lofts are neither shown to be apart nor one
of them inside the other, and one with a shape in floating point in it, but for gears (`approximateVolume`). -/
def volumeWithin (b : Built) (ask : Tight.Ask := {}) : Res Tight.Answer := go b.approximations.length b ask
where
  go : Nat → Built → Tight.Ask → Res Tight.Answer
    | 0, b, ask => b.plainWithin ask
    | n + 1, b, ask => do
      if let some why := b.no then throwThe Refusal why
      match b.first with
      | some (.gearOf g, seat, more, put) => toothed g seat more put ask (go n)
      | some (t, _) => noBounds t
      | none => b.plainWithin ask

/-- The volume in words, and what its bounds rest on, or why there are none. -/
def told (b : Built) (ask : Tight.Ask := {}) : String := match b.volumeWithin ask with
  | .ok a => a.line
  | .error why => s!"no volume: {why}"

end Built
end LeanKernel.Loft
