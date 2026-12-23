import LeanKernel.LoftBody
import LeanKernel.Upon

/-!
# Whether what is written of a loft is on its skin

The skin of a loft is a sum: at the share `s` of a piece of the outlines and the share `t` of a layer's height, its point is the sum of
the points of `Loft.spans` at `s`, each times its weight at `t`. A point of the skin is told by two numbers, its *place* around the
outline, which is the number of the piece and the share of it, and its height. In this file we compare curves and surfaces that are
written as Bézier pieces with the skin.

Which part of the skin a piece follows is found in floating point, and it does not matter how. It is a rectangle of places and heights
(`Cell`), and the piece runs through it at an even pace. Over it the skin is a polynomial in both, but for an error that is known, and
so is its difference from the piece. The sizes of that one's coefficients bound it (`Loft.follows`).

A surface that has an equation or that a curve sweeps out is compared the other way: the skin is put into what tells its distance from
the surface (`Loft.isOn`). That it runs over each point of the surface at most once is told by the direction in which it goes
round (`Loft.goesRound`).

## Main definitions

* `Loft.Cell`: a rectangle of places and heights.
* `Loft.follows`: whether a Bézier piece is near the skin, point for point.
* `Loft.Ground`: a surface that is not given by control points.
* `Loft.isOn`, `Loft.goesRound`: whether a part of the skin is near such a surface, and goes round it one way.
* `Loft.seen`: the part of the skin that a curve runs along.

## Tags

loft, Bézier patch, Bernstein polynomial, enclosure, STEP
-/

namespace LeanKernel.Loft
open scoped FloatConst

local notation "B" => Outline.bits

/-- An enclosure of a coordinate or a length in the unit of `spans`. -/
def inUnits (t : Loft) (x : Iv) : Fix :=
  let q : Rat := if t.scale ≥ 0 then mkRat 1 (2 ^ t.scale.toNat) else (2 ^ (-t.scale).toNat : Nat)
  Fix.ofIv B ⟨x.lo * q, x.hi * q⟩

/-! ### Polynomials in two variables -/

/-- A polynomial in two variables that run from -1 to 1, the first along the outline and the second with the height. The rows hold the
coefficients of the powers of the second, one row for each power of the first, with the bits of `Outline.bits`. -/
structure Poly where
  rows : Array (Array Fix)
deriving Inhabited

namespace Poly

def at_ (p : Poly) (i j : Nat) : Fix := (p.rows.getD i #[]).getD j Fix.zero
def long (p : Poly) : Nat := p.rows.size
def wide (p : Poly) : Nat := p.rows.foldl (fun m r => max m r.size) 0
def make (n m : Nat) (f : Nat → Nat → Fix) : Poly := ⟨Array.ofFn (n := n) fun i => Array.ofFn (n := m) fun j => f i j⟩
def zip (f : Fix → Fix → Fix) (p q : Poly) : Poly := make (max p.long q.long) (max p.wide q.wide) fun i j => f (p.at_ i j) (q.at_ i j)
instance : Add Poly := ⟨zip (· + ·)⟩
instance : Sub Poly := ⟨zip (· - ·)⟩
def const (x : Fix) : Poly := ⟨#[#[x]]⟩
/-- The polynomial that goes from `x` to `y` with the height. -/
def rising (x y : Fix) : Poly := ⟨#[#[(x + y).parts 2, (y - x).parts 2]]⟩
def scale (x : Fix) (p : Poly) : Poly := ⟨p.rows.map (·.map (Fix.mul B x ·))⟩
def neg (p : Poly) : Poly := ⟨p.rows.map (·.map Fix.neg)⟩

def mul (p q : Poly) : Poly :=
  let (a, b, c, d) := (p.long, p.wide, q.long, q.wide)
  make (a + c - 1) (b + d - 1) fun i j => (List.range' (i + 1 - c) (min a (i + 1) - (i + 1 - c))).foldl (init := Fix.zero) fun s k =>
    (List.range' (j + 1 - d) (min b (j + 1) - (j + 1 - d))).foldl (init := s) fun s l => s + Fix.mul B (p.at_ k l) (q.at_ (i - k) (j - l))
instance : Mul Poly := ⟨mul⟩

/-- A bound of the size of the polynomial. -/
def size (p : Poly) : Int := p.rows.foldl (fun s r => r.foldl (fun s x => s + x.size) s) 0

/-- The coefficients of `(1 + x)ᵃ (1 - x)ᵇ`. -/
def ups (a b : Nat) : Array Int :=
  ((List.replicate a [1, 1] ++ List.replicate b [1, -1]).foldl (fun l f => Bez.times f l) [(1 : Int)]).toArray

/-- A lower bound of the polynomial: along the second variable by its Bernstein coefficients, from which the sizes of those of the other
powers of the first are taken. -/
def least (p : Poly) : Int :=
  let m := p.wide - 1
  let ways := (Array.range (m + 1)).map fun j => (ups (m - j) j).map fun (x : Int) => if j % 2 = 0 then x else -x
  let binomials := (Bez.binomials m).toArray
  let q := make p.long (m + 1) fun k i =>
    ((List.range (m + 1)).foldl (fun (s : Fix) j => s + (p.at_ k j).times (ways[j]!)[i]!) Fix.zero).parts binomials[i]!
  let l := (List.range (m + 1)).map fun i => (List.range (p.long - 1)).foldl (fun s k => s - (q.at_ (k + 1) i).size) (q.at_ 0 i).lo
  l.foldl min (l.headD 0)

/-- The coordinate `f` of a Bézier piece whose weights are one, as such a polynomial. -/
def ofPiece (p : Patch) (f : Pole → Fix) : Poly :=
  -- With the parameter `(1 + x) / 2`.
  let turn := fun (n : Nat) (get : Nat → Fix) =>
    let binomials := (Bez.binomials n).toArray
    let ways := (Array.range (n + 1)).map fun i => (ups i (n - i)).map (· * (binomials[i]! : Int))
    Array.ofFn (n := n + 1) fun k => ((List.range (n + 1)).foldl (fun (s : Fix) i => s + (get i).times (ways[i]!)[k.val]!) Fix.zero).parts (2 ^ n)
  let half : Poly := ⟨(p.net.map fun r => let r := (r.map f).toArray; turn (r.size - 1) (r[·]!)).toArray⟩
  let columns : Poly := ⟨(Array.range half.wide).map fun j => turn (half.long - 1) (half.at_ · j)⟩
  make half.long half.wide fun i j => columns.at_ j i

/-- The same of a piece of a curve along the height. -/
def ofCurve (p : Patch) (f : Pole → Fix) : Poly := ofPiece ⟨[p.net.map (·.headD default)]⟩ f

end Poly

/-! ### The skin over a rectangle -/

/-- A part of the skin: from the place `s.1` to `s.2`, and from the height `z.1` to `z.2`. Either may go down, or stay. -/
structure Cell where
  s : Rat × Rat
  z : Rat × Rat
deriving Repr, Inhabited

/-- The number of the pieces of each outline. -/
def around (t : Loft) : Nat := (t.spans.getD 0 #[]).size

/-- The lowest height and the highest. -/
def ends (t : Loft) : Rat × Rat := (t.heights.getD 0 0, t.heights.back?.getD 0)

/-- The layer that a height is in, the upper one for a height between two. -/
def layerOf (t : Loft) (z : Rat) : Nat := ((List.range (t.weights.size - 1)).find? fun k => z < t.heights[k + 1]!).getD (t.weights.size - 1)

/-- Where a cell is within one piece and one layer: their numbers, and the middle and the half of the shares of each. -/
def within? (t : Loft) (c : Cell) : Option (Nat × Nat × (Rat × Rat) × (Rat × Rat)) := do
  let j := (min c.s.1 c.s.2).floor
  let k := t.layerOf (min c.z.1 c.z.2)
  let (a, b) := (t.heights[k]!, t.heights[k + 1]!)
  guard (0 < t.around && max c.s.1 c.s.2 ≤ j + 1 && a < b && a ≤ min c.z.1 c.z.2 && max c.z.1 c.z.2 ≤ b)
  let part := fun (x y : Rat) => ((x + y) / 2, (y - x) / 2)
  return ((j % t.around).toNat, k, part (c.s.1 - j) (c.s.2 - j), part ((c.z.1 - a) / (b - a)) ((c.z.2 - a) / (b - a)))

/-- To which degree a piece is followed over the half `h` of a stretch of it, so that what is left out is less than `e`, if the float
arithmetic is right. The enclosures hold it in any case. -/
private def orderOf (h : Rat) (e : Int) : Span → Nat
  | .line .. => 1
  | .arc _ r a b => go r.size (b - a)
  | .oval _ u v a b => go (u.1.size + u.2.size + v.1.size + v.2.size) (b - a)
where
  go (r : Int) (turn : Fix) : Nat :=
    let near := fun (x : Int) => Float.ofInt x / Float.ofInt (2 ^ B)
    let b := (near turn.mid * Rat.float h).abs
    let most : Nat := 48
    ((List.range most).foldl (init := (near r, none)) fun (w, n) k =>
      let w := w * b / (k + 1).real
      (w, n.or (if w ≤ near e then some (max k 1) else none))).2.getD most

/-- What the skin is over a part of the piece `j`, with the weights `w`, to an error that counts for less than `e`: its two coordinates
in the unit of `spans`, and their rates along the outline. -/
def sheetOn (t : Loft) (j : Nat) (s : Rat × Rat) (w : Array (Array Fix)) (e : Int) : (Poly × Poly) × (Poly × Poly) :=
  let l := t.spans.map fun l => let p := l[j]!; p.series B (orderOf s.2 e p) s.1 s.2
  let sum := fun (f : Span.Local → Series) =>
    let l := l.map f
    let n := l.foldl (fun m x => max m x.size) 0
    Poly.make n 4 fun i j => (List.range l.size).foldl (init := Fix.zero) fun a k =>
      match (l[k]!)[i]? with | some x => a + Fix.mul B x ((w[k]!).getD j Fix.zero) | none => a
  ((sum (·.x), sum (·.y)), (sum (·.dx), sum (·.dy)))

/-- The weights of the layer `k` over a stretch of its height. -/
def weightsOver (t : Loft) (k : Nat) (u : Rat × Rat) (f : Cubic → Cubic := id) : Array (Array Fix) :=
  t.weights[k]!.map fun c => ((f c).about u.1 u.2).map (Fix.ofRat B)

/-- A distance in the unit of `spans`, rounded down. -/
def unitsOf (t : Loft) (d : Rat) : Int := (t.inUnits (.ofRat d)).lo

/-! ### Pieces that follow the skin -/

/-- About how many products of numbers it takes to compare a piece with the skin. -/
private def costOf (t : Loft) (p : Patch) : Nat :=
  let (n, m) := (p.net.length, (p.net.headD []).length)
  3 * n * m * (n + m) + 160 * t.spans.size

/-- The same piece with its two parameters exchanged. -/
private def flipped (p : Patch) : Patch :=
  ⟨(List.range (p.net.headD []).length).map fun k => p.net.map (·.getD k default)⟩

/-- `t.follows e work c p` tells whether each point of the Bézier piece `p`, whose weights are one, is within `e`, in each coordinate and in
the unit of `spans`, of the point of the skin at the same share of the cell `c`. The rows of `p` go along the outline. The piece is
cut where the skin changes from one polynomial to the next, and halved where the bound is too wide. The result is `some false` where the
middle of a part is further off, and `none` where the work, of which it gives back what is left, does not do. -/
def follows (t : Loft) (e : Int) (work : Nat) (c : Cell) (p : Patch) : Option Bool × Nat :=
  go work [(c, p)] work
where
  go : Nat → List (Cell × Patch) → Nat → Option Bool × Nat
    | _, [], w => (some true, w)
    | 0, _, _ => (none, 0)
    | n + 1, (c, p) :: rest, w =>
      let cost := costOf t p
      if w < cost then (none, 0) else
      let w := w - cost
      let inside := fun (x : Rat) (a : Rat × Rat) => min a.1 a.2 < x && x < max a.1 a.2
      let cutS := fun (x : Rat) =>
        let (a, b) := Upon.cutAt ((x - c.s.1) / (c.s.2 - c.s.1)) p
        [({ c with s := (c.s.1, x) }, a), ({ c with s := (x, c.s.2) }, b)]
      let cutZ := fun (x : Rat) =>
        let (a, b) := Upon.cutAt ((x - c.z.1) / (c.z.2 - c.z.1)) (flipped p)
        [({ c with z := (c.z.1, x) }, flipped a), ({ c with z := (x, c.z.2) }, flipped b)]
      let whole : Rat := (min c.s.1 c.s.2).floor + 1
      if inside whole c.s then go n (cutS whole ++ rest) w else
      match t.heights.find? (inside · c.z) with
      | some z => go n (cutZ z ++ rest) w
      | none =>
        match t.within? c with
        | none => (none, w)
        | some (j, k, s, u) =>
          let ((x, y), _) := t.sheetOn j s (t.weightsOver k u) (e / 16)
          let of := fun (f : Pole → Fine) => Poly.ofPiece p fun q => t.inUnits (f q).iv
          let z := Poly.rising (t.inUnits (.ofRat c.z.1)) (t.inUnits (.ofRat c.z.2))
          let apart := [of (·.x) - x, of (·.y) - y, of (·.z) - z]
          if apart.all (Poly.size · ≤ e) then go n rest w
          else if apart.any fun q => let m := q.at_ 0 0; m.lo > e || m.hi < -e then (some false, w)
          else
            -- We halve along the parameter on which more depends.
            let along := apart.foldl (fun m q => m + (List.range q.long).foldl (fun m i => m + (q.at_ (i + 1) 0).size) 0) 0
            let up := apart.foldl (fun m q => m + (List.range q.wide).foldl (fun m j => m + (q.at_ 0 (j + 1)).size) 0) 0
            if c.s.1 != c.s.2 && (along ≥ up || c.z.1 = c.z.2) then go n (cutS ((c.s.1 + c.s.2) / 2) ++ rest) w
            else if c.z.1 != c.z.2 then go n (cutZ ((c.z.1 + c.z.2) / 2) ++ rest) w
            else (none, w)

/-- Whether the arc `o + a cos θ + b sin θ`, from the angle `θ.1` to `θ.2`, is within `e` of the skin along the cell `c`, point for point, as in
`follows`. -/
def followsArc (t : Loft) (e : Int) (c : Cell) (o a b : V3 Iv) (θ : Rat × Rat) : Bool :=
  match t.within? c with
  | none => false
  | some (j, k, s, u) =>
    let ((x, y), _) := t.sheetOn j s (t.weightsOver k u) (e / 16)
    let one := t.inUnits
    let (from_, to) := (Fix.ofRat B θ.1, Fix.ofRat B θ.2)
    let of := fun (c a b : Fix × Fix) => let p : Span := .oval c a b from_ to; p.series B (orderOf 1 (e / 16) p) (1 / 2) (1 / 2)
    let p := of (one o.x, one o.y) (one a.x, one a.y) (one b.x, one b.y)
    let q := of (one o.z, Fix.zero) (one a.z, Fix.zero) (one b.z, Fix.zero)
    let row := fun (l : Series) => (⟨l.map (#[·])⟩ : Poly)
    let z : Poly := .const (one (.ofRat c.z.1))
    c.z.1 = c.z.2 && [row p.x - x, row p.y - y, row q.x - z].all (Poly.size · ≤ e)

/-! ### Surfaces that are not given by control points -/

/-- A surface that the skin may lie on. -/
inductive Ground where
  /-- The plane through `o` across `n`. -/
  | plane (o n : V3 Iv)
  /-- What a curve sweeps out about the vertical line through `o`. It is given as pieces over heights, whose weights are one and which rise
  or fall at an even pace, and by a horizontal direction no longer than one in which the curve is seen from there. -/
  | turned (o : V3 Iv) (l : List ((Rat × Rat) × Patch)) (out : Rat × Rat)
  /-- What a curve sweeps out along the horizontal direction `v`, given in the same way. -/
  | drawn (v : V3 Iv) (l : List ((Rat × Rat) × Patch))
deriving Inhabited

/-- The heights between which a surface is given by one piece. -/
def Ground.levels : Ground → List Rat
  | .plane .. => []
  | .turned _ l _ | .drawn _ l => l.flatMap fun (z, _) => [z.1, z.2]

/-- The piece of the curve over the heights of a cell, as coordinates along the height of the cell. -/
private def pieceOver (l : List ((Rat × Rat) × Patch)) (z : Rat × Rat) : Option Patch := do
  let ((a, b), p) ← l.find? fun ((a, b), _) => min a b ≤ min z.1 z.2 && max z.1 z.2 ≤ max a b
  guard (a != b)
  let (u, v) := ((z.1 - a) / (b - a), (z.2 - a) / (b - a))
  guard (u < v)
  let p := if v < 1 then (Upon.cutAt v p).1 else p
  return if 0 < u then (Upon.cutAt (u / v) p).2 else p

/-- The skin over a cell as polynomials: its coordinates. -/
private def coordinates (t : Loft) (c : Cell) (e : Int) : Option (Poly × Poly × Poly) := do
  let (j, k, s, u) ← t.within? c
  let ((x, y), _) := t.sheetOn j s (t.weightsOver k u) e
  return (x, y, Poly.rising (t.inUnits (.ofRat c.z.1)) (t.inUnits (.ofRat c.z.2)))

/-- Whether the skin over the cell `c`, within one piece and one layer and upward, is within `4 e` of the surface `g`, for `e` in the unit of
`spans`. -/
def isOn (t : Loft) (e : Int) (g : Ground) (c : Cell) : Bool :=
  let told : Option Bool := do
    -- The squares of distances from an axis are compared to `e²`.
    let (x, y, z) ← t.coordinates c (if g matches .turned .. then e * e / 2 ^ (B + 4) else e / 16)
    let one := t.inUnits
    let pure_ := fun (x : Iv) => Fix.ofIv B x
    let e' : Fix := ⟨e, e⟩
    match g with
    | .plane o n =>
      let f := x.scale (pure_ n.x) + y.scale (pure_ n.y) + z.scale (pure_ n.z) - Poly.const (one (n.dot o))
      return decide (f.size ≤ (Fix.mul B e' (pure_ n.long)).lo)
    | .turned o l out =>
      let p ← pieceOver l c.z
      let of := fun (f : Pole → Fine) => Poly.ofCurve p fun q => t.inUnits (f q).iv
      guard ((of (·.z) - z).size ≤ e)
      let (cx, cy) := (Poly.const (one o.x), Poly.const (one o.y))
      let (u, v) := (x - cx, y - cy)
      let (u', v') := (of (·.x) - cx, of (·.y) - cy)
      -- With `r` and `r'` the distances of the skin and the curve from the axis, and `q ≤ r'`, `|r² - r'²| ≤ e q + e²` gives `|r - r'| ≤ 2 e`.
      let q := u'.scale (Fix.ofRat B out.1) + v'.scale (Fix.ofRat B out.2)
      let apart := u * u + v * v - u' * u' - v' * v'
      let most := q.scale e' + Poly.const (Fix.mul B e' e')
      guard (out.1 * out.1 + out.2 * out.2 ≤ 1)
      return decide (0 ≤ (most - apart).least) && decide (0 ≤ (most + apart).least)
    | .drawn d l =>
      let p ← pieceOver l c.z
      let of := fun (f : Pole → Fine) => Poly.ofCurve p fun q => t.inUnits (f q).iv
      guard ((of (·.z) - z).size ≤ e)
      -- What is left of the difference when the direction is taken out of it.
      let f := (x - of (·.x)).scale (pure_ d.y) - (y - of (·.y)).scale (pure_ d.x)
      return decide (f.size ≤ (Fix.mul B e' (pure_ d.long)).lo)
  told.getD false

/-- The weights of a layer without the point that the skin comes to at the lower end of the layer, or at its `upper` one, divided by the share
of the height from there: what is left of the skin after a motion that takes that point to zero, and a scaling. -/
private def opened (upper : Bool) (c : Cubic) : Cubic :=
  let (b, d, e) := (c[1]!, c[2]!, c[3]!)
  if upper then let a := -(b + d + e); #[a, a + b, a + b + d, 0] else #[b, d, e, 0]

/-- `t.goesRound g c` is 1 or -1 where the skin goes that way along the surface `g`, over the whole cell `c`, as the place grows: along the
horizontal direction in a plane or in which a curve is drawn, or counterclockwise about an axis. It is zero where that is not shown. With an
end that is a point, and that is on the axis, the cell may reach up to it. -/
def goesRound (t : Loft) (g : Ground) (c : Cell) : Int := (do
  let (j, k, s, u) ← t.within? c
  let low := t.tips.1 && k = 0; let high := t.tips.2 && k + 1 = t.weights.size
  let w := t.weightsOver k u (if low then opened false else if high then opened true else id)
  -- The way along the outline does not depend on more than the sign and the size of the rates.
  let ((x, y), (dx, dy)) := t.sheetOn j s w (2 ^ (B / 2))
  let f ← match g with
    | .plane _ n => some (dy.scale (Fix.ofIv B n.x) - dx.scale (Fix.ofIv B n.y))
    | .drawn d _ => some (dx.scale (Fix.ofIv B d.x) + dy.scale (Fix.ofIv B d.y))
    | .turned o _ _ =>
      let (a, b) := if low || high then (Poly.const Fix.zero, Poly.const Fix.zero) else
        (Poly.const (t.inUnits o.x), Poly.const (t.inUnits o.y))
      some ((x - a) * dy - (y - b) * dx)
  let turn : Int := if c.s.1 < c.s.2 then 1 else -1
  if f.least > 0 then return turn
  if f.neg.least > 0 then return -turn
  none : Option Int).getD 0

/-- The points that the skin comes to at its ends. -/
def tipPoints (t : Loft) : List (V3 Iv) :=
  let one := fun (i : Nat) (z : Rat) => match (t.spans.getD i #[])[0]? with
    | some (Span.line p _) =>
      let up : Rat := if t.scale ≥ 0 then (2 ^ t.scale.toNat : Nat) else mkRat 1 (2 ^ (-t.scale).toNat)
      [(⟨p.1.toIv B * .ofRat up, p.2.toIv B * .ofRat up, .ofRat z⟩ : V3 Iv)]
    | _ => []
  (if t.tips.1 then one 0 t.ends.1 else []) ++ if t.tips.2 then one t.last t.ends.2 else []

/-! ### The skin in floating point -/

/-- The weights of the outlines at the share `u` of the layer `k`, and how fast they change with the height. -/
def weightsAt (t : Loft) (k : Nat) (u : Float) : Array (Float × Float) :=
  let h := Rat.float (t.heights[k + 1]! - t.heights[k]!)
  t.weights[k]!.map fun c =>
    let c : FloatArray := ⟨c.map Rat.float⟩
    (c.get! 0 + u * (c.get! 1 + u * (c.get! 2 + u * c.get! 3)), (c.get! 1 + u * (2 * c.get! 2 + 3 * u * c.get! 3)) / h)

/-- A piece of an outline in floating point: a line from a point with its way to the other end, or an arc with its
centre, its radius, the angle where it starts and how far it turns, or a part of an ellipse about a centre, as `Span.oval`. -/
inductive Run where
  | line (x y u v : Float)
  | arc (x y r a turn : Float)
  | oval (x y u u' v v' a turn : Float)
deriving Inhabited

/-- The pieces of the outlines in floating point, in the unit of what was given. -/
def runs (t : Loft) : Array (Array Run) :=
  let unit := (Float.ofInt t.scale).exp2
  let near := fun (x : Fix) => Float.ofInt x.mid / Float.ofInt (2 ^ B)
  let one := fun (x : Fix) => near x * unit
  t.spans.map (·.map fun
    | .line p q => .line (one p.1) (one p.2) (one (q.1 - p.1)) (one (q.2 - p.2))
    | .arc c r a e => .arc (one c.1) (one c.2) (one r) (near a) (near (e - a))
    | .oval c u v a e => .oval (one c.1) (one c.2) (one u.1) (one u.2) (one v.1) (one v.2) (near a) (near (e - a)))

/-- `across l w i s` gives, at the share `s` of the length of the piece `i`, the point of the cross-section of the
outlines `l` with the weights `w`, and the rates at which it changes along the outline and with the height. -/
def across (l : Array (Array Run)) (w : Array (Float × Float)) (i : Nat) (s : Float) : (Float × Float) × (Float × Float) × (Float × Float) := Id.run do
  let mut p := (0.0, 0.0); let mut a := (0.0, 0.0); let mut b := (0.0, 0.0)
  for (l, v, v') in l.zip w do
    let (x, y, dx, dy) := match l[i]! with
      | .line x y u v => (x + u * s, y + v * s, u, v)
      | .arc x y r a turn => let (c, k) := (r * (a + turn * s).cos, r * (a + turn * s).sin); (x + c, y + k, -k * turn, c * turn)
      | .oval x y u u' v v' a turn =>
        let (c, k) := ((a + turn * s).cos, (a + turn * s).sin)
        (x + u * c + v * k, y + u' * c + v' * k, (v * c - u * k) * turn, (v' * c - u' * k) * turn)
    p := (p.1 + v * x, p.2 + v * y)
    a := (a.1 + v * dx, a.2 + v * dy)
    b := (b.1 + v' * x, b.2 + v' * y)
  return (p, a, b)

/-- A loft to look for points on: its pieces in floating point, and how near points are that count as one. -/
structure Sought where
  loft : Loft
  runs : Array (Array Run)
  near : Float

def sought (t : Loft) (d : Rat) : Sought := ⟨t, t.runs, Rat.float d⟩

/-- A height, or that of an outline where it is near one. -/
def Sought.level (f : Sought) (z : Rat) : Rat := (f.loft.heights.find? fun h => (Rat.float (z - h)).abs ≤ f.near).getD z

/-- The place, from 0 and before the number of the pieces, of the point of the skin at the height `z` that is nearest to `p`. It is a whole
number where the start of a piece is near. Three points are tried, each from those with the least distance of nine on each piece, and
followed as long as they come nearer. -/
def Sought.place (f : Sought) (z : Rat) (p : Float × Float) : Rat := Id.run do
  let t := f.loft
  let k := t.layerOf z
  let w := t.weightsAt k (Rat.float ((z - t.heights[k]!) / (t.heights[k + 1]! - t.heights[k]!)))
  let far := fun (q : Float × Float) => let (x, y) := (q.1 - p.1, q.2 - p.2); (x * x + y * y).sqrt
  let starts := (Array.range t.around).flatMap fun i => (Array.range 9).map fun j =>
    let s := j.real / 8; (far (across f.runs w i s).1, i, s)
  let mut best := (starts.getD 0 default)
  for (r, i, s) in (starts.qsort fun a b => a.1 < b.1).extract 0 3 do
    let mut (r, s) := (r, s)
    for _ in [0:53] do
      let (q, a, _) := across f.runs w i s
      let next := max 0 (min 1 (s + ((p.1 - q.1) * a.1 + (p.2 - q.2) * a.2) / (a.1 * a.1 + a.2 * a.2)))
      if next.isNaN then break
      let r' := far (across f.runs w i next).1
      if !(r' < r) then break
      (r, s) := (r', next)
    if r < best.1 then best := (r, i, s)
  let (_, i, s) := best
  if far (across f.runs w i 0).1 ≤ f.near then return i
  if far (across f.runs w i 1).1 ≤ f.near then return ((i + 1) % t.around : Nat)
  return i + floatRat s

/-- The point of the skin at the height `z`, at the share `s` of the piece `j`, which is counted round and round. -/
def Sought.point (f : Sought) (z : Rat) (j : Int) (s : Rat) : Float × Float :=
  let t := f.loft
  let k := t.layerOf z
  let w := t.weightsAt k (Rat.float ((z - t.heights[k]!) / (t.heights[k + 1]! - t.heights[k]!)))
  (across f.runs w (j % t.around).toNat (Rat.float s)).1

/-- How far the place `b` is on from the place `a`, going up, from 0 and before a whole round. -/
def onFrom (t : Loft) (a b : Rat) : Rat := let n : Rat := t.around; let x := (b - a) / n; n * (x - x.floor)

/-- From the place `a` to `b`, or a whole round where they are one, the way that `q` comes before `r`. -/
def Sought.between (f : Sought) (a b q r : Rat) : Rat × Rat :=
  let t := f.loft
  let whole := fun (x : Rat) => if x = 0 then (t.around : Rat) else x
  if t.onFrom a q < t.onFrom a r then (a, a + whole (t.onFrom a b)) else (a, a - whole (t.onFrom b a))

/-- The whole numbers between two places, in the order in which one comes to them from the first. -/
def turnsIn (s : Rat × Rat) : List Rat :=
  let (a, b) := s
  if a < b then (List.range (b.ceil - a.floor - 1).toNat).map fun (k : Nat) => (a.floor + 1 + k : Rat)
  else (List.range (a.ceil - b.floor - 1).toNat).map fun (k : Nat) => (a.ceil - 1 - k : Rat)

/-- The piece `p`, whose first parameter goes from the place `s.1` to `s.2`, cut where the pieces of the outlines end: at the points of the curve
`side` that are nearest to these at the height `z`. The curve is `p` or a line of it at that height. -/
def Sought.split (f : Sought) (z : Rat) (side : Patch) (s : Rat × Rat) (p : Patch) : List ((Rat × Rat) × Patch) :=
  let side := Upon.Piece.of side
  let cuts := (turnsIn s).map fun k =>
    let (x, y) := f.point z k.floor 0
    (k, floatRat (side.foot ⟨x, y, Rat.float z⟩ (Rat.float ((k - s.1) / (s.2 - s.1))) 0).1)
  let (l, last) := cuts.foldl (init := (([] : List ((Rat × Rat) × Patch)), ((s.1, (0 : Rat)), p))) fun (l, (a, u), p) (k, v) =>
    -- A parameter that is out of order leaves the pieces as they are, which then are not shown to be on the skin.
    if u < v && v < 1 then let (p, q) := Upon.cutAt ((v - u) / (1 - u)) p; (l ++ [((a, k), p)], ((k, v), q)) else (l, ((a, u), p))
  l ++ [((last.1.1, s.2), last.2)]

/-- The part of the skin, a line at one height or at one place, that a curve from `p` to `q` runs along if it is on one, with `at_` its points
for a parameter from 0 to 1. -/
def Sought.seen (f : Sought) (p q : V3 Rat) (at_ : Float → F3) : Cell :=
  let (z, z') := (f.level p.z, f.level q.z)
  let flat := fun (p : V3 Rat) => (Rat.float p.x, Rat.float p.y)
  if z = z' then
    let on := fun (x : Float) => let p := at_ x; f.place z (p.x, p.y)
    ⟨f.between (f.place z (flat p)) (f.place z (flat q)) (on (1 / 3)) (on (2 / 3)), (z, z)⟩
  else
    -- An end may be a point that all places come to.
    let m := at_ (1 / 2)
    let s := f.place (floatRat m.z) (m.x, m.y)
    ⟨(s, s), (z, z')⟩

/-- Where a net of Bézier pieces is on the skin if it goes over one rectangle of it: the pieces with their cells, the whole cell, and
whether the net runs round as the skin seen from outside, with the first parameter to the right and the second one up. -/
def Sought.spread (f : Sought) (net : List (List Patch)) : Option (List (Cell × Patch) × Cell × Bool) := do
  let t := f.loft
  let a ← net.head?; let first ← a.head?; let last := a.getLastD default
  let z := fun (q : Pole) => q.place.z.mid
  let far := fun (x y : Rat) => (x - y).abs
  let up := (net.getLastD []).headD default
  -- Whether the height goes with the first parameter.
  let turned := far (z first.first) (z (Patch.last ⟨[(up.net.getLastD []).take 1]⟩)) > far (z first.first) (z (Patch.last ⟨last.net.take 1⟩))
  let net := if turned then (List.range a.length).map fun k => net.map fun r => flipped (r.getD k default) else net
  let a ← net.head?
  -- Now the rows go up, and the first parameter goes round.
  let heights := (a.map fun p => f.level (z p.first)) ++ [f.level (z (Patch.last ⟨(a.getLastD default).net.take 1⟩))]
  let isTip := fun (z : Rat) => t.tips.1 && z = t.ends.1 || t.tips.2 && z = t.ends.2
  let row ← (List.range heights.length).find? fun k => !isTip (heights.getD k 0)
  let level := heights.getD row 0
  let place := fun (q : V3 Rat) => f.place level (Rat.float q.x, Rat.float q.y)
  -- The side of a piece at that height.
  let sides := net.map fun r =>
    let p := r.getD (min row (r.length - 1)) default
    Patch.curve (p.net.map fun l => (if row < r.length then l.head? else l.getLast?).getD default)
  let along := sides.map fun p =>
    let q := Upon.Piece.of p
    let at_ := fun (x : Float) => let p := q.point x; f.place level (p.x, p.y)
    f.between (place p.first.place.mid) (place p.last.place.mid) (at_ (1 / 3)) (at_ (2 / 3))
  let places := along.foldl (init := [(along.headD (0, 0)).1]) fun l (a, b) => l ++ [l.getLastD 0 + (b - a)]
  let one := fun (l : List Rat) => (l.zip (l.drop 1)).all (fun (a, b) => a < b) || (l.zip (l.drop 1)).all fun (a, b) => b < a
  guard (one places && one heights)
  let cells := ((places.zip (places.drop 1)).zip (sides.zip net)).flatMap fun (s, side, r) =>
    ((heights.zip (heights.drop 1)).zip r).flatMap fun (z, p) => (f.split level side s p).map fun (s, p) => ((⟨s, z⟩ : Cell), p)
  let whole : Cell := ⟨(places.headD 0, places.getLastD 0), (heights.headD 0, heights.getLastD 0)⟩
  return (cells, whole, (whole.s.1 < whole.s.2) == ((whole.z.1 < whole.z.2) != turned))

/-! ### Faces as rectangles of the skin -/

/-- The cell `c` with both its numbers going up, and its place counted from the first round. -/
def upright (t : Loft) (c : Cell) : Cell :=
  let (a, b) := (min c.s.1 c.s.2, max c.s.1 c.s.2)
  let a' := t.onFrom 0 a
  ⟨(a', a' + (b - a)), (min c.z.1 c.z.2, max c.z.1 c.z.2)⟩

/-- Where the lines `l` follow each other, each from where the last one ended, the same with their places counted on. At an end that is a
point, where all places are one, the next line is the one that is to the left of what is between them, seen from outside. -/
private def chained (t : Loft) : List Cell → Option (List Cell)
  | [] => none
  | a :: l => (l.foldlM (init := [a]) fun (acc : List Cell) (c : Cell) => do
      let last ← acc.head?
      guard (last.z.2 = c.z.1)
      let whole := fun (x : Rat) => if x = 0 then (t.around : Rat) else x
      let from_ ← if t.tips.2 && c.z.1 = t.ends.2 then some (last.s.2 - whole (t.onFrom c.s.1 last.s.2))
        else if t.tips.1 && c.z.1 = t.ends.1 then some (last.s.2 + whole (t.onFrom last.s.2 c.s.1))
        else if t.onFrom last.s.2 c.s.1 = 0 then some last.s.2 else none
      return ⟨(from_, from_ + (c.s.2 - c.s.1)), c.z⟩ :: acc).map List.reverse

/-- The rectangle to the left of a loop of lines on the skin, seen from outside, that goes round it once, or round the whole skin at one height.
At an end that is a point, the side there may be missing. The result is the rectangle, of which one height is missing in the second case. -/
private def boundedBy (t : Loft) (l : List Cell) : Option (Sum Cell (Bool × Rat)) :=
  (List.range l.length).findSome? fun i => do
    let l : List Cell ← t.chained (l.drop i ++ l.take i)
    let first ← l.head?; let last ← l.getLast?
    guard (last.z.2 = first.z.1)
    let n : Rat := t.around
    let level := l.all fun (c : Cell) => c.z = first.z && c.z.1 = c.z.2
    if level && last.s.2 - first.s.1 = n && l.all (fun (c : Cell) => c.s.1 < c.s.2) then return .inr (true, first.z.1)
    if level && last.s.2 - first.s.1 = -n && l.all (fun (c : Cell) => c.s.2 < c.s.1) then return .inr (false, first.z.1)
    let least := fun (f : Cell → Rat) => l.foldl (fun (m : Rat) (c : Cell) => min m (f c)) (f first)
    let (a, b) := (least fun (c : Cell) => min c.s.1 c.s.2, -least fun (c : Cell) => -max c.s.1 c.s.2)
    let (c, d) := (least fun (c : Cell) => min c.z.1 c.z.2, -least fun (c : Cell) => -max c.z.1 c.z.2)
    guard (a < b && c < d && b - a ≤ n)
    let tip := t.tips.1 && c = t.ends.1 || t.tips.2 && d = t.ends.2
    guard (last.s.2 = first.s.1 || tip && (t.tips.1 && first.z.1 = t.ends.1 || t.tips.2 && first.z.1 = t.ends.2))
    let sum := fun (on : Cell → Bool) (f : Cell → Rat) => (l.filter on).foldl (fun (s : Rat) (c : Cell) => s + f c) 0
    let low := fun (e : Cell) => e.z = (c, c) && e.s.1 < e.s.2
    let high := fun (e : Cell) => e.z = (d, d) && e.s.2 < e.s.1
    let right := fun (e : Cell) => e.s = (b, b) && e.z.1 < e.z.2
    let left := fun (e : Cell) => e.s = (a, a) && e.z.2 < e.z.1
    guard (l.all fun e => low e || high e || right e || left e)
    guard (sum low (fun e => e.s.2 - e.s.1) = b - a || t.tips.1 && c = t.ends.1 && !l.any low)
    guard (sum high (fun e => e.s.1 - e.s.2) = b - a || t.tips.2 && d = t.ends.2 && !l.any high)
    guard (sum right (fun e => e.z.2 - e.z.1) = d - c && sum left (fun e => e.z.1 - e.z.2) = d - c)
    return .inl ⟨(a, b), (c, d)⟩

/-- What a face is of the loft. -/
inductive Role where
  /-- A rectangle of the skin. -/
  | wall (c : Cell)
  /-- The flat end at the lowest height, or at the highest. -/
  | flat (upper : Bool)

/-- What a face is of the loft by its loops, which are lines on the skin and have the face to their left seen from outside. -/
def role (t : Loft) (loops : List (List Cell)) : Option Role := do
  let n : Rat := t.around
  match ← loops.mapM t.boundedBy with
  | [.inl c] => return .wall (t.upright c)
  | [.inr (true, a), .inr (false, b)] | [.inr (false, b), .inr (true, a)] => guard (a < b); return .wall ⟨(0, n), (a, b)⟩
  | [.inr (true, a)] =>
    if a = t.ends.2 then return .flat true
    guard t.tips.2; return .wall ⟨(0, n), (a, t.ends.2)⟩
  | [.inr (false, b)] =>
    if b = t.ends.1 then return .flat false
    guard t.tips.1; return .wall ⟨(0, n), (t.ends.1, b)⟩
  | _ => none

/-- Whether faces are the whole boundary of the loft, each part of it once: the rectangles do not overlap, and together have as much of the skin as
there is, and there is one flat end at each height where the loft does not end in a point. -/
def whole (t : Loft) (l : List Role) : Bool :=
  let n : Rat := t.around
  let walls := l.filterMap fun | .wall c => some c | _ => none
  let flats := l.filterMap fun | .flat u => some u | _ => none
  let apart := fun (a b : Cell) => a.z.2 ≤ b.z.1 || b.z.2 ≤ a.z.1 || [-n, 0, n].all fun k => a.s.2 + k ≤ b.s.1 || b.s.2 ≤ a.s.1 + k
  let area := walls.foldl (fun s c => s + (c.s.2 - c.s.1) * (c.z.2 - c.z.1)) 0
  flats.count true = (if t.tips.2 then 0 else 1) && flats.count false = (if t.tips.1 then 0 else 1) &&
    walls.all (fun c => 0 ≤ c.s.1 && c.s.1 < n && c.s.1 < c.s.2 && c.s.2 - c.s.1 ≤ n && t.ends.1 ≤ c.z.1 && c.z.1 < c.z.2 && c.z.2 ≤ t.ends.2) &&
    walls.zipIdx.all (fun (a, i) => (walls.drop (i + 1)).all (apart a)) && area = n * (t.ends.2 - t.ends.1)

/-- The rectangle `c`, whose numbers go up, cut where the skin changes from one polynomial to the next, and at the heights `l`. -/
def tiles (t : Loft) (c : Cell) (l : List Rat) : List Cell :=
  let cut := fun (a b : Rat) (l : List Rat) =>
    let l := a :: ((l.filter fun x => a < x && x < b).mergeSort (· ≤ ·)).eraseDups ++ [b]
    l.zip (l.drop 1)
  let places := cut c.s.1 c.s.2 ((List.range (2 * t.around + 1)).map fun (k : Nat) => (k : Rat))
  let heights := cut c.z.1 c.z.2 (t.heights.toList ++ l)
  places.flatMap fun s => heights.map fun z => ⟨s, z⟩

/-- Whether `f` holds of the cells `l`, each halved both ways up to `n` times where it does not hold of the whole. -/
def halved (f : Cell → Bool) : Nat → List Cell → Bool
  | 0, l => l.all f
  | n + 1, l => l.all fun c => f c ||
    let (s, z) := ((c.s.1 + c.s.2) / 2, (c.z.1 + c.z.2) / 2)
    halved f n [⟨(c.s.1, s), (c.z.1, z)⟩, ⟨(s, c.s.2), (c.z.1, z)⟩, ⟨(c.s.1, s), (z, c.z.2)⟩, ⟨(s, c.s.2), (z, c.z.2)⟩]

end LeanKernel.Loft
