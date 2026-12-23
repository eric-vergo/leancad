import LeanKernel.LoftOutline
import LeanKernel.Tight
import Std.Data.HashMap

/-!
# Smooth lofts

In this file we define the solid with a smooth skin through two or more outlines in parallel planes, and its simple
case with a straight-line skin between two. At each height the cross-section is a sum of the outlines, piece by piece,
with weights that depend on the height alone: weights of the cubic spline through the outlines' heights, so that the
skin has no crease at an outline. With two outlines and free ends the weights are linear, and the skin is ruled.

## What is computed, and how sure it is

`Loft.through` makes a loft only where it has shown that the skin does not meet itself: that at every height the
cross-section is one closed curve that does not touch or cross itself. The curve is cut into stretches, and the
heights into layers. Two stretches that are not neighbours lie on two sides of a line, in every cross-section of the
layer. Two neighbours, together, run forward along one direction, so they meet only where they join. Both are shown
with enclosures, and a loft for which this is not reached is refused.

The solid's volume is then the integral of the cross-section's area over the height. The area is a quadratic form in
the weights, whose numbers are integrals along the outlines, computed with enclosures; the products of the weights are
polynomials with rational coefficients, integrated exactly. So `Loft.volume` is an interval that holds the volume.
That these steps are right is not proved as a theorem.

## Main definitions

* `LeanKernel.Loft`: a loft.
* `LeanKernel.Loft.through`: the loft through outlines, with a smooth skin.
* `LeanKernel.Loft.straight`: the loft whose skin is straight between each outline and the next.
* `LeanKernel.Loft.volume`: bounds on the volume, and `LeanKernel.Loft.told` the same in words.
* `LeanKernel.Loft.area`: bounds on the area of the cross-section at a height.
* `LeanKernel.Loft.place`: whether a point is inside.

## Tags

loft, spline, ruled surface, volume, enclosure, self-intersection
-/

namespace LeanKernel

/-- How the skin of a loft starts at its lowest outline, or ends at its highest. -/
inductive Loft.End where
  /-- As the spline runs with no bend there. Between two outlines the skin is then straight. -/
  | free
  /-- Square to the plane of the outline. -/
  | square
deriving BEq, Repr, Inhabited

/-- A polynomial of degree three, from its constant term up. -/
abbrev Loft.Cubic := Array Rat

/-- A solid with a skin through outlines in parallel planes. It is made by `Loft.through` and `Loft.straight`, which
show that its skin does not meet itself. -/
structure Loft where
  private mk ::
  /-- The coordinates are held divided by two to this power. -/
  scale : Int
  /-- The heights of the outlines, from the lowest up. -/
  heights : Array Rat
  /-- The pieces of each outline. Those with the same number belong together. -/
  spans : Array (Array Span)
  /-- For each layer between an outline and the next, the weight of each outline, in the share of the layer's height. -/
  weights : Array (Array Loft.Cubic)
  /-- For each two outlines, twice what they add together to the area of a cross-section, each with the weight one. -/
  forms : Array (Array Fix)

namespace Loft

local notation "B" => Outline.bits

/-! ### Weights -/

/-- `bends z bottom top y` is the second derivative at each of the heights `z` of the cubic spline through the values
`y` there. The equations have one unknown more on each side of the diagonal, which outweighs both, so that no divisor
is zero. -/
def bends (z : Array Rat) (bottom top : End) (y : Array Rat) : Array Rat := Id.run do
  let n := z.size
  let rise := fun (i : Nat) => (y[i + 1]! - y[i]!) / (z[i + 1]! - z[i]!)
  let row := fun (i : Nat) =>
    if i == 0 then
      if bottom == .free then ((0 : Rat), (1 : Rat), (0 : Rat), (0 : Rat)) else let h := z[1]! - z[0]!; (0, h / 3, h / 6, rise 0)
    else if i + 1 == n then
      if top == .free then (0, 1, 0, 0) else let h := z[i]! - z[i - 1]!; (h / 6, h / 3, 0, -rise (i - 1))
    else
      let h := z[i]! - z[i - 1]!; let k := z[i + 1]! - z[i]!
      (h / 6, (h + k) / 3, k / 6, rise i - rise (i - 1))
  let mut up : Array (Rat × Rat) := #[]
  for i in [0:n] do
    let (a, b, c, d) := row i
    let (c', d') := up.back?.getD (0, 0)
    let m := b - a * c'
    up := up.push (c / m, (d - a * d') / m)
  let mut out : Array Rat := Array.replicate n 0
  let mut last : Rat := 0
  for j in [0:n] do
    let i := n - 1 - j
    last := up[i]!.2 - up[i]!.1 * last
    out := out.set! i last
  return out

/-- The weights of a smooth skin: `weights[k][i]` is the weight of the outline `i` in the layer `k`. It is one at its
own height, and zero at those of the others. -/
def smooth (z : Array Rat) (bottom top : End) : Array (Array Cubic) :=
  let n := z.size
  let each := (Array.range n).map fun i =>
    let y := (Array.range n).map fun j => if i == j then (1 : Rat) else 0
    (y, bends z bottom top y)
  (Array.range (n - 1)).map fun k => each.map fun (y, m) =>
    let h := z[k + 1]! - z[k]!
    let (u, v) := (h * h * m[k]! / 6, h * h * m[k + 1]! / 6)
    -- With `t` the share of the height: `y₀ (1 - t) + y₁ t + u ((1 - t)³ - (1 - t)) + v (t³ - t)`.
    #[y[k]!, y[k + 1]! - y[k]! - 2 * u - v, 3 * u, v - u]

/-- The weights of a skin that is straight between each outline and the next. -/
def linear (z : Array Rat) : Array (Array Cubic) :=
  (Array.range (z.size - 1)).map fun k => (Array.range z.size).map fun i =>
    if i == k then #[1, -1, 0, 0] else if i == k + 1 then #[0, 1, 0, 0] else #[0, 0, 0, 0]

/-- `c` in the variable `s` from -1 to 1 where its own is `m + h s`. -/
def Cubic.about (c : Cubic) (m h : Rat) : Cubic :=
  let (a, b, d, e) := (c[0]!, c[1]!, c[2]!, c[3]!)
  #[a + m * (b + m * (d + m * e)), h * (b + m * (2 * d + 3 * m * e)), h * h * (d + 3 * m * e), h * h * h * e]

/-! ### The skin over a stretch of the outline and a layer of heights -/

/-- The degree, in the place along the outline and in the height together, to which the skin is followed there. The
weights are of degree three in the height, so it is no less. -/
def order : Nat := 4

/-- A stretch of the outline: the piece `span`, from the share `n / 2ᵈ` of its length to `(n + 1) / 2ᵈ`. -/
structure Stretch where
  span : Nat
  d : Nat
  n : Nat
deriving BEq, Hashable, Repr, Inhabited

/-- A layer of heights: in the layer `k` between two outlines, the shares of its height from `n / 2ᵈ` to `(n + 1) /
2ᵈ`. -/
structure Layer where
  k : Nat
  d : Nat
  n : Nat
deriving BEq, Hashable, Repr, Inhabited

def Stretch.halves (s : Stretch) : Stretch × Stretch := (⟨s.span, s.d + 1, 2 * s.n⟩, ⟨s.span, s.d + 1, 2 * s.n + 1⟩)
def Layer.halves (s : Layer) : Layer × Layer := (⟨s.k, s.d + 1, 2 * s.n⟩, ⟨s.k, s.d + 1, 2 * s.n + 1⟩)
def middle (n d : Nat) : Rat := mkRat (2 * n + 1) (2 ^ (d + 1))
def reach (d : Nat) : Rat := mkRat 1 (2 ^ (d + 1))

open Tight (Two Line)

/-- A polynomial in the first variable of `Two`, the place along a stretch. -/
def alongOf (p : Line) : Two :=
  ⟨(List.range (order + 1)).foldl (fun c t => c.set! (t * (t + 1) / 2) (p.c.getD t 0)) (Array.replicate (Tight.count order) 0), p.off⟩

/-- A weight as a polynomial in the second variable of `Two`, the height in a layer. Each number is rounded by less
than a unit. -/
def upOf (c : Cubic) : Two :=
  ⟨(List.range 4).foldl (fun l t => l.set! (t * (t + 1) / 2 + t) (c[t]! * Tight.unit).floor) (Array.replicate (Tight.count order) 0), 4⟩

/-- The sum of the outlines' polynomials with the weights. -/
def grid (weights : Array Two) (l : Array Line) : Two :=
  (l.zip weights).foldl (init := Two.const order 0) fun s (p, w) => s.add (Two.mul order (alongOf p) w)

/-- The four polynomials of a stretch in a layer: x and y, and their rates along the outline. -/
structure Sheet where
  x : Two
  y : Two
  dx : Two
  dy : Two
deriving Inhabited

/-- The number of the coefficient of the power `t` of the height alone. -/
def upAt (t : Nat) : Nat := t * (t + 1) / 2 + t
/-- How much the terms that depend on the height alone can add. -/
def up (p : Two) : Int := (List.range order).foldl (fun s t => s + Tight.size p.c[upAt (t + 1)]!) 0
/-- How much the other terms can add, and the error, all of which a shorter stretch makes less. -/
def along (p : Two) : Int := p.norm - Tight.size p.c[0]! - up p

/-- `u p + v q` for whole numbers `u` and `v`. -/
def mix (p q : Two) (u v : Int) : Two := ⟨p.c.zipWith (fun a b => a * u + b * v) q.c, p.off * Tight.size u + q.off * Tight.size v⟩

/-- The direction `(x, y)` in short whole numbers, its longer side about 2¹⁶. -/
def shortened (x y : Int) : Int × Int :=
  let m := max x.natAbs y.natAbs
  let k := m.log2 - 16
  (x >>> k, y >>> k)

/-- Whether `p` is to one side of `q`, in every cross-section of their layer, across a line square to the direction
`(u, v)`. The terms of the height alone are common to both, and are subtracted first. -/
def Sheet.apart (p q : Sheet) (u v : Int) : Bool :=
  let a := mix p.x p.y u v; let b := mix q.x q.y u v
  Tight.size (a.c[0]! - b.c[0]!) > up (a.sub b) + along a + along b

/-- Whether `p` and `q` do not meet in any cross-section, by the directions that are likely to tell. -/
def Sheet.clear (p q : Sheet) : Bool :=
  let ways := #[shortened (p.x.c[0]! - q.x.c[0]!) (p.y.c[0]! - q.y.c[0]!),
    shortened (-p.dy.c[0]!) p.dx.c[0]!, shortened (-q.dy.c[0]!) q.dx.c[0]!]
  ways.any fun (u, v) => p.apart q u v

/-- Whether all of the sheets run forward along the direction `(u, v)`. -/
def forward (l : List Sheet) (u v : Int) : Bool := l.all fun p => ((mix p.dx p.dy u v).range order).1 > 0

/-- The direction halfway between those in which two sheets run at their middles, or that of one. -/
def between (p q : Sheet) : Int × Int :=
  let one := fun (p : Sheet) =>
    let (x, y) := shortened p.dx.c[0]! p.dy.c[0]!
    let l : Int := Nat.sqrt (x * x + y * y).toNat
    if l == 0 then (0, 0) else (x * 2 ^ 16 / l, y * 2 ^ 16 / l)
  let (a, b) := one p; let (c, d) := one q
  shortened (a + c) (b + d)

/-! ### Showing that the skin does not meet itself -/

/-- What has been computed so far, so that nothing is computed twice, and how many pairs have been looked at. -/
structure Known where
  series : Std.HashMap Stretch (Array Span.Lines) := {}
  weights : Std.HashMap Layer (Array Two) := {}
  sheets : Std.HashMap (Stretch × Layer) Sheet := {}
  looked : Nat := 0

/-- Where it was not shown that the skin does not meet itself: a layer, and one or two stretches. -/
structure Doubt where
  layer : Layer
  one : Stretch
  two : Stretch
  /-- Whether the work was at its limit, and not the size of the stretches. -/
  spent : Bool

abbrev Search := ExceptT Doubt (StateM Known)

def seriesOf (spans : Array (Array Span)) (s : Stretch) : Array Span.Lines :=
  spans.map fun l => l[s.span]!.lines B order (middle s.n s.d) (reach s.d)

def sheetOf (w : Array Two) (l : Array Span.Lines) : Sheet :=
  ⟨grid w (l.map (·.x)), grid w (l.map (·.y)), grid w (l.map (·.dx)), grid w (l.map (·.dy))⟩

def sheet (t : Loft) (s : Stretch) (l : Layer) : Search Sheet := do
  if let some x := (← get).sheets[(s, l)]? then return x
  let w ← match (← get).weights[l]? with
    | some w => pure w
    | none =>
      let w := t.weights[l.k]!.map fun c => upOf (Cubic.about c (middle l.n l.d) (reach l.d))
      modify fun k => { k with weights := k.weights.insert l w }
      pure w
  let p ← match (← get).series[s]? with
    | some p => pure p
    | none =>
      let p := seriesOf t.spans s
      modify fun k => { k with series := k.series.insert s p }
      pure p
  let x := sheetOf w p
  modify fun k => { k with sheets := k.sheets.insert (s, l) x }
  return x

/-- Where the stretch `s` ends is where `r` starts, `pieces` being how many pieces go round. -/
def Stretch.meets (pieces : Nat) (s r : Stretch) : Bool :=
  if s.n + 1 == 2 ^ s.d then r.span == (s.span + 1) % pieces && r.n == 0
  else s.span == r.span && (s.n + 1) * 2 ^ r.d == r.n * 2 ^ s.d

/-- The size below which a stretch or a layer is not halved again: what is left to be told apart there is about the
size of the errors of the numbers. -/
def deepest : Nat := Tight.half

/-- How many pairs of stretches are looked at before a loft is given up as not decided. -/
def patience : Nat := 400000

/-- Shows that the stretches `p` and `q`, which may be one, meet nowhere in the layer `l` but where one ends and the
other starts. Halves what adds the most until that shows, and throws the place where it does not. -/
partial def simple (t : Loft) (p q : Stretch) (l : Layer) : Search Unit := do
  let pieces := t.spans[0]!.size
  let k ← modifyGet fun k => (k.looked, { k with looked := k.looked + 1 })
  if k ≥ patience then throw ⟨l, p, q, true⟩
  let a ← sheet t p l
  let b ← if p == q then pure a else sheet t q l
  let joins := (if p.meets pieces q then 1 else 0) + (if q.meets pieces p then 1 else 0)
  let done :=
    if p == q then joins == 0 && (let (u, v) := shortened a.dx.c[0]! a.dy.c[0]!; forward [a] u v)
    else if joins == 0 then a.clear b
    else joins == 1 && (let (u, v) := between a b; forward [a, b] u v)
  if done then return
  -- For one stretch or neighbours the directions matter, and for others the places.
  let near := p == q || joins > 0
  let grids := fun (s : Sheet) => if near then #[s.dx, s.dy] else #[s.x, s.y]
  let sum := fun (f : Two → Int) (s : Sheet) => (grids s).foldl (fun m g => m + f g) 0
  let (x, y, z) := (sum along a, sum along b, sum up a + sum up b)
  -- A curve that joins itself at both ends, or a corner, is only told apart when it is cut.
  if z > x + y && l.d < deepest && joins < 2 then
    simple t p q l.halves.1
    simple t p q l.halves.2
  else if p == q then
    if p.d ≥ deepest then throw ⟨l, p, q, false⟩
    let (p₁, p₂) := p.halves
    simple t p₁ p₁ l
    simple t p₂ p₂ l
    simple t p₁ p₂ l
  else
    if min p.d q.d ≥ deepest then throw ⟨l, p, q, false⟩
    if joins == 1 || p.d < q.d || p.d == q.d && x ≥ y then
      -- Of neighbours both are halved, as their directions differ where they join.
      let (p₁, p₂) := p.halves
      if joins == 1 then
        let (q₁, q₂) := q.halves
        for p in [p₁, p₂] do for q in [q₁, q₂] do simple t p q l
      else
        simple t p₁ q l
        simple t p₂ q l
    else
      let (q₁, q₂) := q.halves
      simple t p q₁ l
      simple t p q₂ l

/-- Shows that no cross-section of the loft meets itself. -/
def shown (t : Loft) : Search Unit := do
  let n := t.spans[0]!.size
  for k in [0:t.weights.size] do
    let l : Layer := ⟨k, 0, 0⟩
    for i in [0:n] do
      for j in [i:n] do simple t ⟨i, 0, 0⟩ ⟨j, 0, 0⟩ l
    modify fun k => { k with sheets := {} }

/-! ### Making a loft -/

/-- The share of the layer's height, and the height, where the layer `l` is. -/
def heightOf (t : Loft) (l : Layer) : Rat := t.heights[l.k]! + (t.heights[l.k + 1]! - t.heights[l.k]!) * middle l.n l.d

/-- For each two outlines, twice what they add together to the area of a cross-section, each with the weight one. -/
def formsOf (spans : Array (Array Span)) : Array (Array Fix) :=
  let whole := spans.map (·.flatMap (·.halves B))
  whole.map fun p => whole.map fun q => Outline.twiceArea p q

/-- A loft of outlines with the weights that `weigh` gives for their heights. -/
def made (l : List Outline) (how : Matching) (weigh : Array Rat → Array (Array Cubic)) : Res Loft := do
  if l.length < 2 then refuse .invalid "a loft through fewer than two outlines"
  let l := l.toArray
  let heights := l.map (·.height)
  for i in [1:l.size] do
    if heights[i]! ≤ heights[i - 1]! then
      refuse .invalid s!"a loft whose outlines do not come from the lowest up: {heights[i]!} after {heights[i - 1]!}"
  -- The unit is a power of two no less than any coordinate, or distance from a centre.
  let mut most : Rat := 0
  for s in l do
    let points := s.start :: s.legs.flatMap fun | .arc c _ p => [c, p, (p.1 - c.1, p.2 - c.2)] | leg => [leg.stop]
    for p in points do for x in [p.1, p.2] do
      let x := Iv.ofSurd x
      most := max most (max x.hi (-x.lo))
  if most ≤ 0 then refuse .invalid "a loft through an outline that is one point"
  let k : Int := (most.num.natAbs.log2 : Int) - most.den.log2 + 2
  let traced ← l.mapM (Outline.traced k)
  let spans ← Outline.matched traced how
  let t : Loft := ⟨k, heights, spans, weigh heights, formsOf spans⟩
  match (shown t).run.run {} |>.1 with
  | .ok () => return t
  | .error d =>
    let z := Iv.decimalOf (heightOf t d.layer) 3
    let at_ := if d.one.span == d.two.span then s!"in its wall {d.one.span + 1}"
      else s!"between its walls {d.one.span + 1} and {d.two.span + 1}"
    if d.spent then refuse .undecided ("a loft whose skin is not shown to be clear of itself within the work allowed, " ++
      s!"last at height {z}, {at_}")
    refuse .invalid (s!"a loft whose skin meets itself, or comes too close to that to tell, near height {z}, {at_}; " ++
      "match the outlines another way, or add one between")

/-- `through l` is the solid with a smooth skin through the outlines `l`, given from the lowest up. `bottom` and `top`
say how the skin starts and ends, and `matching` how the outlines' points are matched. It is refused where the skin is
not shown to be clear of itself. -/
def through (l : List Outline) (bottom : End := .free) (top : End := .free) (matching : Matching := .auto) : Res Loft :=
  (made l matching fun z => smooth z bottom top).during "Loft.through"

/-- `straight l` is the solid whose skin runs straight from each of the outlines `l` to the next, with a crease at each
between the first and the last. -/
def straight (l : List Outline) (matching : Matching := .auto) : Res Loft :=
  (made l matching linear).during "Loft.straight"

/-! ### Area and volume -/

/-- An enclosure in the loft's units, times those to the power `n`. -/
def unscaled (t : Loft) (n : Nat) (x : Iv) : Iv :=
  let k := t.scale * n
  let q : Rat := if k ≥ 0 then (2 ^ k.toNat : Nat) else mkRat 1 (2 ^ (-k).toNat)
  ⟨x.lo * q, x.hi * q⟩

/-- The sum over each two outlines of what `weight` gives for them, times their part in the area. -/
def weighed (t : Loft) (weight : Nat → Nat → Rat) : Iv := Id.run do
  let m := t.forms
  let mut s := Iv.ofRat 0
  for i in [0:m.size] do for j in [0:m.size] do
    s := s + Iv.ofRat (weight i j / 2) * (m[i]![j]!).toIv Tight.fine
  return t.unscaled 2 s

/-- The layer in which the height `z` is, and the share of the layer's height there. -/
def layerAt? (t : Loft) (z : Rat) : Option (Nat × Rat) := do
  let k ← (List.range t.weights.size).find? fun k => t.heights[k]! ≤ z && z ≤ t.heights[k + 1]!
  return (k, (z - t.heights[k]!) / (t.heights[k + 1]! - t.heights[k]!))

/-- `t.area z` holds the area of the cross-section at the height `z`. Above and below the loft it is zero. -/
def area (t : Loft) (z : Rat) : Iv := match t.layerAt? z with
  | none => Iv.ofRat 0
  | some (k, u) =>
    let w := t.weights[k]!.map fun c => (Cubic.about c u 0)[0]!
    t.weighed fun i j => w[i]! * w[j]!

/-- `t.volume` holds the volume of the loft: the integral of `t.area` over the height. The products of weights are
integrated exactly, layer by layer. -/
def volume (t : Loft) : Iv :=
  let integral := fun (p q : Cubic) => (List.range 4).foldl (init := (0 : Rat)) fun s a =>
    (List.range 4).foldl (init := s) fun s b => s + p[a]! * q[b]! / (a + b + 1 : Nat)
  t.weighed fun i j => (List.range t.weights.size).foldl (init := 0) fun s k =>
    s + (t.heights[k + 1]! - t.heights[k]!) * integral t.weights[k]![i]! t.weights[k]![j]!

/-- `t.bounds` is `t.volume` as the bounds that `Solid.volumeWithin` gives for a recipe. No cells are looked at. -/
def bounds (t : Loft) : Tight.Answer := { lo := t.volume.lo, hi := t.volume.hi, reached := true, cells := 0 }

/-! ### Whether a point is inside -/

/-- Where a point is. -/
inductive Spot where
  | inside
  | outside
  /-- On the skin or on an end, or too close to tell. -/
  | near
deriving BEq, Repr, Inhabited

/-- `t.place x y z` is where the point `(x, y, z)` is. The cross-section at its height is cut until each stretch is to
one side of the point, and those to its right tell how often the outline goes round it. -/
def place (t : Loft) (x y : Surd) (z : Rat) : Spot := Id.run do
  if z < t.heights[0]! || z > t.heights.back! then return .outside
  if z == t.heights[0]! || z == t.heights.back! then
    -- On the plane of an end it is on the end or outside, which is told no further.
    return .near
  let some (k, u) := t.layerAt? z | return .outside
  let w := t.weights[k]!.map fun c => upOf (Cubic.about c u 0)
  let one := fun (x : Surd) =>
    let i := Iv.ofSurd x (B + t.scale.natAbs)
    let q : Rat := if t.scale ≥ 0 then mkRat 1 (2 ^ t.scale.toNat) else (2 ^ (-t.scale).toNat : Nat)
    Fix.ofIv Tight.fine ⟨i.lo * q, i.hi * q⟩
  let (px, py) := (one x, one y)
  -- Each stretch, in order: whether it is above the point, below it, or to the right or the left of it, and the
  -- height at which it starts.
  let mut l : Array (Int × Bool) := #[]
  let mut todo := (List.range t.spans[0]!.size).map fun i => (⟨i, 0, 0⟩ : Stretch)
  repeat
    let s :: rest := todo | break
    let p := sheetOf w (seriesOf t.spans s)
    let of := fun (p : Two) => let (lo, hi) := p.range order; (⟨lo, hi⟩ : Fix)
    let (a, b) := (of p.x - px, of p.y - py)
    if b.lo > 0 then l := l.push (1, false); todo := rest
    else if b.hi < 0 then l := l.push (-1, false); todo := rest
    else if a.lo > 0 then l := l.push (0, true); todo := rest
    else if a.hi < 0 then l := l.push (0, false); todo := rest
    else if s.d ≥ deepest then return .near
    else todo := s.halves.1 :: s.halves.2 :: rest
  -- Between two stretches is a point that is above or below as one of them is. Where neither tells, both are on the
  -- same side of the point, right or left, and it may be taken to be above without changing how often the outline
  -- goes round.
  let n := l.size
  let mut ends : Array Bool := #[]
  for i in [0:n] do
    let (a, b) := (l[(i + n - 1) % n]!.1, l[i]!.1)
    if a * b < 0 then return .near
    ends := ends.push (a + b ≥ 0)
  let mut turns : Int := 0
  for i in [0:n] do
    if l[i]!.2 then turns := turns + (if ends[(i + 1) % n]! then 1 else 0) - (if ends[i]! then 1 else 0)
  return if turns == 0 then .outside else .inside

/-- `t.told` says the volume of `t` in words. It is guaranteed: what is written holds all that the enclosures leave
open. -/
def told (t : Loft) : String := s!"volume {t.bounds.told}, guaranteed"

end Loft
end LeanKernel
