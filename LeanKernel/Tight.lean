import LeanKernel.Bounds
import LeanKernel.Held
import LeanKernel.TightGraph

/-!
# Tight bounds on the volume of a solid

In this file we compute two numbers that a solid's volume lies between, from the recipe alone, as `Solid.volumeBetween`
does, and much closer together for the same work.

First the recipe is shown to lie in its extent made a sixteenth larger on each side (`Held.Plan`), as only this larger box is
looked at. Then the box is cut into cells. The polynomial of each surface is computed once, with enclosures as coefficients, in
coordinates that run from -1 to 1 across the box, and then only moved from a cell to its parts.

* A surface that a cell lies on one side of is decided there, as in `Solid.allOver`.
* Where each surface left in a cell is a graph `w = g u v` over the same face of the cell (`Tight.graph`), the volume is that of
  the recipe with each surface replaced by a polynomial `w = q u v` near it, but for a bounded error. That volume is a sum of
  integrals of least values of polynomials.
* In any other cell each surface is a half-space but for a bounded remainder, whose share of the cell is exact, and the shares
  give bounds on the recipe's, as in `Solid.shares`.

Floating point only proposes graphs and the places to cut. The numbers of the bounds are whole multiples of a power of two. The
cell that leaves the most undecided is cut next, so the work goes where it is needed.

**That the volume lies between the two numbers is not proved.** It rests on tests: on solids whose volume is known, and on exact
comparisons of the single steps. The recipe is taken as it stands: where an operation has put a surface in the place of
another that is only near it (`Solid.approx`), the bounds are those of the recipe with the new surface.

The work is counted in cells, so the same recipe gives the same numbers on any run. A caller that has a time limit instead steps
the search itself (`Tight.Search.step`) or uses `Solid.volumeWithinUntil`, and has the bounds found so far at any time.

## Main definitions

* `LeanKernel.Solid.volumeWithin`: bounds on the volume of a solid to a wanted width, or why there are none.
* `LeanKernel.Solid.volumeWithinUntil`: the same, until a given action says to stop.
* `LeanKernel.Tight.Search`: the state of such a computation between two steps.
* `LeanKernel.Tight.Answer.told`: bounds as one decimal number with a ±, which covers them.

## Tags

volume, bounds, enclosure, Taylor polynomial, implicit surface, adaptive quadrature
-/

namespace LeanKernel
namespace Tight

/-! ### What a polynomial tells of a cell -/

namespace Poly

/-- For a plane perpendicular to the axis `a`, that axis and where it meets it. -/
def flat? (p : Poly) : Option (Nat × Int) :=
  if p.n != 1 then none else
    let (x, y, z) := (p.at_ 1 0 0, p.at_ 0 1 0, p.at_ 0 0 1)
    let at_ := fun (c : Int) => -(p.at_ 0 0 0) * one / c
    if y == 0 && z == 0 && x != 0 then some (0, at_ x) else if x == 0 && z == 0 && y != 0 then some (1, at_ y)
    else if x == 0 && y == 0 && z != 0 then some (2, at_ z) else none

/-- The slope along the axis `a`: its value at the middle, and for each axis how much it changes along that. -/
def slope (p : Poly) (a : Nat) : Int × (Int × Int × Int) := Id.run do
  let mut mid : Int := 0
  let mut u : Int := 0; let mut v : Int := 0; let mut w : Int := 0
  let mut at_ := 0
  for i in [0:p.n + 1] do for j in [0:p.n + 1] do for k in [0:p.n + 1] do
    let x := p.c[at_]!
    at_ := at_ + 1
    let e := if a == 0 then i else if a == 1 then j else k
    if x != 0 && e != 0 then
      let y := size x * e
      let (i, j, k) := if a == 0 then (i - 1, j, k) else if a == 1 then (i, j - 1, k) else (i, j, k - 1)
      if i + j + k == 0 then mid := x else
        if i != 0 then u := u + y
        if j != 0 then v := v + y
        if k != 0 then w := w + y
  return (mid, u, v, w)

/-- For each axis, the sizes of the coefficients of the terms of degree two and more that change along it, relative to
those of all terms that are not constant. -/
def bend (p : Poly) : Float × Float × Float := Id.run do
  let mut u : Int := 0; let mut v : Int := 0; let mut w : Int := 0; let mut all : Int := 0
  for i in [0:p.n + 1] do for j in [0:p.n + 1] do for k in [0:p.n + 1] do
    let x := size (p.at_ i j k)
    if i + j + k > 0 then all := all + x
    if i + j + k > 1 then
      if i != 0 then u := u + x
      if j != 0 then v := v + x
      if k != 0 then w := w + x
  let f := fun (x : Int) => Float.ofInt x / (if all == 0 then 1 else Float.ofInt all)
  return (f u, f v, f w)

/-- Bounds of the volume of the part of the cell where the function is not positive. It is linear up to a bounded
remainder, and the part of a cube in a half-space is exact, as in `Box.share`. -/
def share (p : Poly) : Int × Int := Id.run do
  let mut mid := 2 * p.c[0]!
  let mut off := 2 * p.off
  for i in [0:p.n + 1] do for j in [0:p.n + 1] do for k in [0:p.n + 1] do
    if i + j + k > 1 then
      let x := p.at_ i j k
      -- An even power runs from 0 to 1 only.
      let even := i % 2 == 0 && j % 2 == 0 && k % 2 == 0
      if even then mid := mid + x
      off := off + (if even then size x else 2 * size x)
  -- Everything is in halves of a unit. A slope of zero becomes a slope of one, which changes the function by one.
  let slope := fun (x : Int) => if x == 0 then ((1 : Int), (1 : Int)) else (2 * x, 0)
  if p.n == 0 then return (0, 8 * one)
  let (a, i) := slope (p.at_ 1 0 0); let (b, j) := slope (p.at_ 0 1 0); let (c, k) := slope (p.at_ 0 0 1)
  let part := fun (t : Int) =>
    let cube := fun (x : Int) => if x ≤ 0 then 0 else x * x * x
    let top := cube (t + a + b + c) - cube (t + a + b - c) - cube (t + a - b + c) - cube (t - a + b + c) +
      cube (t + a - b - c) + cube (t - a + b - c) + cube (t - a - b + c) - cube (t - a - b - c)
    let k := 6 * a * b * c
    -- The divisor is made positive, since `/` rounds down only then.
    if k < 0 then -(top * one) / -k else top * one / k
  return (max 0 (part (-mid - off - i - j - k)), min (8 * one) (part (-mid + off + i + j + k) + 1))

/-- In which direction, up to where and along which axis the cell can be cut so that the function has one sign on one side
of the cut, as far as floating point tells: the axis, the place, in quarters from -4 to 4, and how many quarters are cut
off. -/
def trim (p : Poly) (a : Nat) : Int × Nat := Id.run do
  let k := 1.0 / Float.ofInt one
  let mut rest : Float := Float.ofInt p.off * k
  let mut line : FloatArray := ⟨Array.replicate (p.n + 1) 0⟩
  for i in [0:p.n + 1] do for j in [0:p.n + 1] do for l in [0:p.n + 1] do
    let x := p.at_ i j l
    if x != 0 then
      let (w, u, v) := if a == 0 then (i, j, l) else if a == 1 then (j, i, l) else (l, i, j)
      let x := Float.ofInt x * k
      if u + v == 0 then line := line.set! w x else rest := rest + x.abs
  -- The sign in each of eight slices, where there is one.
  let mut signs : Array Int := #[]
  for s in [0:8] do
    let m := (2 * s.toFloat - 7) / 8
    -- The polynomial about the middle of the slice, by Horner's rule on a value and a bound of how far it is off.
    let mut y : Float := 0; let mut e : Float := 0
    for t in [0:p.n + 1] do
      e := e * (m.abs + 0.125) + y.abs * 0.125
      y := y * m + line.get! (p.n - t)
    signs := signs.push (if y - e > rest then 1 else if y + e < -rest then -1 else 0)
  let low := (signs.toList.takeWhile fun x => x != 0 && x == signs[0]!).length
  let high := (signs.toList.reverse.takeWhile fun x => x != 0 && x == signs[7]!).length
  return if low ≥ high then ((low : Int) - 4, low) else (4 - (high : Int), high)
end Poly

/-! ### Cells -/

/-- A cell. Its volume is `part / 2 ^ deep` of the whole box's, and the part of the solid in it is from `lo` to `hi`, in
multiples of `2⁻ᵇ` of an eighth of the box. It is cut next across the axis `axis`, at `cut` quarters from its middle.
With 3 for `axis` it is not cut, and with 4 it has not been looked at yet. -/
structure Cell where
  part : Int
  deep : Nat
  tree : Tree
  sheets : Array (Option Sheet)
  lo : Int
  hi : Int
  axis : Nat
  cut : Int := 0
deriving Inhabited
/-- Bounds of the volume of the part of a cell of side 2 inside a recipe of graphs along one axis. -/
def under (tree : Tree) (ids : List Nat) (gs : List Graph) : (Int × Int) × (Float × Float) := Id.run do
  let k := ids.length
  -- The recipe as a sum of products of the parts below each graph.
  let mut c : Array Int := Array.ofFn (n := 2 ^ k) fun x =>
    let inside := fun (i : Nat) => match ids.findIdx? (· == i) with
      | some j => (x.val.testBit j) != (gs[j]!).above
      | none => false
    if tree.eval inside then 1 else 0
  for j in [0:k] do
    for x in [0:2 ^ k] do
      if x.testBit j then c := c.set! x (c[x]! - c[x - 2 ^ j]!)
  let mut lo := 0; let mut hi := 0
  let mut eu : Float := 0; let mut ev : Float := 0
  for x in [0:2 ^ k] do
    let n := c[x]!
    if n != 0 then
      let l := (gs.zipIdx.filter fun (_, j) => x.testBit j).map (·.1.q)
      let (a, (u, v)) := least order (Two.const order unit :: l)
      let (b, (u', v')) := least order (Two.const order (-unit) :: l)
      let (x, y) := (a.1 - b.2, a.2 - b.1)
      if n > 0 then lo := lo + n * x; hi := hi + n * y else lo := lo + n * y; hi := hi + n * x
      let m := Float.ofInt (size n)
      eu := eu + m * (u + u'); ev := ev + m * (v + v')
  -- Between a surface and its graph there is at most `off` of the height, over a face of area 4.
  for g in gs do
    lo := lo - 4 * g.off; hi := hi + 4 * g.off
    eu := eu + g.by_.1; ev := ev + g.by_.2
  return ((max 0 lo <<< (bits - fine), min (8 * unit) hi <<< (bits - fine)), (eu, ev))

/-- At most this many surfaces are treated as graphs at once. -/
def many : Nat := 4

/-- Bounds of the volume of the part of a cell of side 2 in a recipe, from those for each surface (`Solid.shares`). -/
def shared (shares : Nat → Int × Int) : Tree → Int × Int
  | .all x => if x then (8 * one, 8 * one) else (0, 0)
  | .lit i flip => let (lo, hi) := shares i; if flip then (8 * one - hi, 8 * one - lo) else (lo, hi)
  | .both a b => meet (shared shares a) (shared shares b)
  | .either a b => rest (meet (rest (shared shares a)) (rest (shared shares b)))
  | .but a b => meet (shared shares a) (rest (shared shares b))
where
  meet (a b : Int × Int) : Int × Int := (max 0 (a.1 + b.1 - 8 * one), min a.2 b.2)
  rest (a : Int × Int) : Int × Int := (8 * one - a.2, 8 * one - a.1)

/-- The bounds of a cell whose recipe `tree` over `sheets` has nothing decided left in it, and the axis and the place to cut it
at. -/
def measured (tree : Tree) (ids : List Nat) (sheets : Array (Option Sheet)) : (Int × Int) × Nat × Int := Id.run do
  let l := ids.map fun i => (sheets[i]!.getD default)
  let sure := l.all fun s => s.kind == .plain
  -- For each axis, how steep the surfaces are along it, for the surface where that is least: the slope at the middle, and
  -- the most it comes to, each as a share of the most that all three slopes add up to.
  let slopes := l.map fun s => let p := s.polys.headD default; (p.slope 0, p.slope 1, p.slope 2)
  -- The steepest axis along which no slope comes below a third of what it is in the middle, and the axis along which the
  -- slopes come to the most, with how they change there.
  let mut sheer : Float × Nat := (0, 0)
  let mut could : Float × (Int × Int × Int) := (-1, (0, 0, 0))
  let mut wide : Float × Nat := (-1, 0)
  for a in [0:3] do
    let mut mids : Float := 2
    let mut tops : Float × (Int × Int × Int) := (2, (0, 0, 0))
    let mut sum : Float := 0
    for (x, y, z) in slopes do
      let most := fun ((mid, u, v, w) : Int × (Int × Int × Int)) => size mid + u + v + w
      let (mid, by_) := if a == 0 then x else if a == 1 then y else z
      let r := by_.1 + by_.2.1 + by_.2.2
      let all := Float.ofInt (max 1 (most x + most y + most z))
      mids := min mids (if size mid ≤ 2 * r then 0 else Float.ofInt (size mid) / all)
      let share := Float.ofInt (size mid + r) / all
      sum := sum + share
      if share < tops.1 then tops := (share, by_)
    if mids > sheer.1 then sheer := (mids, a)
    if tops.1 > could.1 then could := tops
    if sum > wide.1 then wide := (sum, a)
  let a := sheer.2
  let steep := sheer.1 > 0 && 2 * sheer.1 ≥ could.1
  let by_ := could.2
  let widest := fun ((u, v, w) : Float × Float × Float) => if u ≥ v && u ≥ w then 0 else if v ≥ w then 1 else 2
  let mut bounds := shared (fun i => match sheets[i]! with
    | some s => if s.kind == .plain then (s.polys.headD default).share else (0, 8 * one)
    | none => (0, 8 * one)) tree
  -- We cut across the axis along which that slope changes most, or the surfaces bend most. Where no axis is promising, the
  -- surfaces have no common axis to be graphs along, and we cut where they change most, which makes the cell even.
  let (u, v, w) := by_
  let mut axis := if could.1 < 0.25 then wide.2 else if u + v + w > 0 then widest (Float.ofInt u, Float.ofInt v, Float.ofInt w) else
    widest <| (l.map fun s => (s.polys.headD default).bend).foldl (fun (a, b, c) (x, y, z) => (max a x, max b y, max c z)) (0, 0, 0)
  if sure && steep && l.length ≤ many then
    if let some gs := l.mapM fun s => graph order (s.polys.headD default) a then
      let ((lo, hi), (u, v)) := under tree ids gs
      bounds := (max lo bounds.1, min hi bounds.2)
      let (i, j) := if a == 0 then (1, 2) else if a == 1 then (0, 2) else (0, 1)
      axis := if u ≥ v then i else j
  -- Where much is left undecided, a cut that leaves one of the surfaces out of the larger side comes first.
  if bounds.2 - bounds.1 > one then
    let mut best : Nat × Int × Nat := (axis, 0, 1)
    for s in l do for a in [0:3] do
      if s.kind == .plain then
        let (at_, n) := (s.polys.headD default).trim a
        if n > best.2.2 && n < 8 then best := (a, at_, n)
    return (bounds, best.1, best.2.1)
  return (bounds, axis, 0)

/-- Half the thickness of what is left between the two sides of a plane, as a share of the cell. -/
def sliver : Int := 2 ^ (bits - 50)

/-- The cells that a cell is cut into at the planes perpendicular to an axis, each measured, or left for later where there
are more planes than the first number. -/
def settle : Nat → Int → Nat → Tree → Array (Option Sheet) → List Cell
  | 0, part, deep, tree, sheets => [⟨part, deep, tree, sheets, 0, over2 (8 * one * part) deep, 4, 0⟩]
  | fuel + 1, part, deep, tree, sheets => Id.run do
    let (tree, now) := told tree sheets
    let whole := 8 * one * part
    match tree with
    | .all x => let v := if x then whole else 0; return [⟨part, deep, tree, #[], under2 v deep, over2 v deep, 3, 0⟩]
    | _ => pure ()
    let ids := tree.used
    -- A plane perpendicular to an axis cuts the cell in two, but for a sliver that holds it.
    let flat := ids.findSome? fun i => (now[i]!.getD default).polys.head?.bind fun p =>
      if (now[i]!.getD default).kind == .plain then p.flat? else none
    if let some (a, t) := flat then
      let t := t >>> (bits - 52) <<< (bits - 52)
      let ends := [-one, max (-one) (min one (t - sliver)), max (-one) (min one (t + sliver)), one]
      let mut out : List Cell := []
      for ((x, y), k) in (ends.zip (ends.drop 1)).zipIdx do
        if x < y then
          -- The ends are multiples of `2⁻⁵²`, so the middle and half the length are of `2⁻⁵³`.
          let (m, r) := ((x + y) / 2, (y - x) / 2)
          let part' := part * (r >>> (bits - 53))
          if k == 1 then out := ⟨part', deep + 53, .all false, #[], 0, over2 (8 * one * part') (deep + 53), 3, 0⟩ :: out
          else out := settle fuel part' (deep + 53) tree (now.map (·.map (·.moved a m r))) ++ out
      return out
    let ((lo, hi), axis, cut) := measured tree ids now
    return [⟨part, deep, tree, now, under2 (lo * part) deep, over2 (hi * part) deep, axis, cut⟩]

/-- How many planes perpendicular to an axis one step cuts a cell at, which makes at most eight cells of it. -/
def atOnce : Nat := 4

/-- The cells that a cell is cut into at its place to cut, or those of a cell that has not been looked at. -/
def Cell.next (c : Cell) : List Cell :=
  if c.axis == 4 then settle atOnce c.part c.deep c.tree c.sheets else
    let eighth := one / 8
    -- The sides reach from -1 to `cut / 4` and from there to 1, so their halves are `4 + cut` and `4 - cut` eighths long.
    let go := fun (m r : Int) =>
      settle atOnce (c.part * r) (c.deep + 3) c.tree (c.sheets.map (·.map (·.moved c.axis (m * eighth) (r * eighth))))
    go (c.cut - 4) (4 + c.cut) ++ go (c.cut + 4) (4 - c.cut)

/-- Cells by how much each leaves undecided, in powers of two. -/
structure Queue where
  rows : Array (List Cell) := Array.replicate (bits + 8) []
  top : Nat := 0
  /-- The bounds of all cells together, in the multiples that a cell's bounds are counted in. -/
  lo : Int := 0
  hi : Int := 0
  /-- How many numbers the polynomials of the cells hold. -/
  numbers : Nat := 0
deriving Inhabited

/-- The queue with one cell more. -/
def Queue.put (q : Queue) (c : Cell) : Queue :=
  let w := (c.hi - c.lo).toNat
  let q := { q with lo := q.lo + c.lo, hi := q.hi + c.hi }
  -- A sliver or a decided cell isn't cut again.
  if w ≤ 2 || c.axis == 3 then q else
    let k := min w.log2 (q.rows.size - 1)
    { q with rows := q.rows.modify k (c :: ·), top := max q.top k, numbers := q.numbers + Held.numbers c.sheets }

/-- The first cell of the row `k`, or of the highest row under it that has one, and the queue without it. -/
def Queue.pop (q : Queue) (k : Nat) : Option (Cell × Queue) :=
  match q.rows[k]! with
  | c :: rest => some (c, { q with
      rows := q.rows.set! k rest, top := k, lo := q.lo - c.lo, hi := q.hi - c.hi, numbers := q.numbers - Held.numbers c.sheets })
  | [] => if _ : k = 0 then none else q.pop (k - 1)

/-! ### The search -/

/-- How close together the bounds are wanted, and how much may be spent on them. -/
structure Ask where
  /-- The bounds are close enough when they are no further apart than this share of the lower one, -/
  share : Rat := 1 / 100000
  /-- or no further apart than this. -/
  width : Rat := 0
  /-- At most about so many cells are looked at. -/
  cells : Nat := 3000
  /-- The search ends when the cells it keeps hold more numbers than this. A number takes about 50 bytes, so the default is
  about 200 megabytes. -/
  numbers : Nat := 2 ^ 22
deriving Repr, Inhabited

/-- Bounds on the volume of a solid. -/
structure Answer where
  lo : Rat
  hi : Rat
  /-- Whether they are as close together as was asked. -/
  reached : Bool
  /-- How many cells were looked at. -/
  cells : Nat
deriving Repr, Inhabited, BEq

/-- Where the search is. -/
inductive Stage where
  /-- It is being shown that the recipe lies in its extent made larger. -/
  | holding (p : Held.Plan)
  /-- The volume is being measured. -/
  | measuring (q : Queue)
  /-- There are no bounds, for this reason. -/
  | none (why : Refusal)
deriving Inhabited

/-- The state of the computation of bounds on the volume of `s`, whose recipe gives the box `b`. -/
structure Search where
  s : Solid
  b : Box
  ask : Ask
  stage : Stage
  /-- How many cells were looked at. -/
  cells : Nat := 0
deriving Inhabited

namespace Search

/-- The start of the search for bounds on the volume of `s`. -/
def start (s : Solid) (ask : Ask := {}) : Res Search :=
  match s.no, s.extent with
  | some r, _ => .error r
  | none, none => refuse .undecided "the recipe gives no box that the solid lies in, so there are no bounds on its volume"
  | none, some b =>
    if b.solid then .ok { s, b, ask, stage := .holding (.of ask.cells s b) }
    else refuse .undecided "the box that the recipe gives is flat, so there are no bounds on the volume"

/-- The volume of one unit of what cells count. -/
def grain (t : Search) : Rat := t.b.widened.volume / (8 * one)

/-- Whether the bounds are as close together as was asked. -/
def reached (t : Search) : Bool := match t.stage with
  | .measuring q => ((q.hi - q.lo : Int) : Rat) * t.grain ≤ max t.ask.width (t.ask.share * (q.lo * t.grain))
  | _ => false

/-- Whether another step would do nothing, or go beyond what may be spent. -/
def over (t : Search) : Bool := t.cells ≥ t.ask.cells || match t.stage with
  | .holding p => p.held > t.ask.numbers
  | .measuring q => q.numbers > t.ask.numbers || t.reached || q.rows.all (·.isEmpty)
  | .none _ => true

/-- One step of the search, which looks at one cell, or at the few that it is cut into. -/
def step (t : Search) : Search := match t.stage with
  | .holding .yes =>
    let (tree, surfs) := treeOf t.s #[]
    let p := across t.b.widened
    { t with stage := .measuring (Queue.put {} ⟨1, 0, tree, surfs.map fun s => some (Surf.sheet s p), 0, 8 * one, 4, 0⟩) }
  | .holding (.no true) => { t with stage := .none { kind := .contradicted, why := "the solid goes on outside the box that its recipe gives, so there are no bounds on its volume" } }
  | .holding (.no false) => { t with stage := .none { kind := .undecided, why := "it is not shown that the solid ends inside its box, so there are no bounds on its volume" } }
  | .holding p => { t with stage := .holding p.step, cells := t.cells + 1 }
  | .measuring q => match q.pop q.top with
    | none => t
    | some (c, q) => let l := c.next; { t with stage := .measuring (l.foldl Queue.put q), cells := t.cells + l.length }
  | .none _ => t

/-- As many steps, or fewer if the search is over before. -/
def advance : Nat → Search → Search
  | 0, t => t
  | n + 1, t => if t.over then t else t.step.advance n

/-- What the search has found so far. -/
def result (t : Search) : Res Answer := match t.stage with
  | .measuring q => .ok ⟨q.lo * t.grain, q.hi * t.grain, t.reached, t.cells⟩
  | .none why => .error why
  | .holding _ => refuse .undecided
    "the work allowed did not suffice to show that the solid ends inside its box, so there are no bounds on its volume"

/-- Steps the search until it is over or `stop` says so, which is asked before each step. -/
def runUntil {m : Type → Type} [Monad m] (stop : m Bool) : Nat → Search → m Search
  | 0, t => pure t
  | n + 1, t => do if t.over || (← stop) then pure t else t.step.runUntil stop n

/-- Enough steps for the search to be over: each counts at least one cell, but for the two between its stages. -/
def steps (t : Search) : Nat := t.ask.cells + 2

end Search

namespace Answer

/-- A number with `d` decimals, or with `-d` zeros before the point, from how many times it holds the last place. -/
def decimal (n : Int) (d : Int) : String :=
  let sign := if n < 0 then "-" else ""
  if d ≤ 0 then s!"{sign}{n.natAbs * 10 ^ (-d).toNat}" else
    let d := d.toNat
    let digits := toString (n.natAbs % 10 ^ d)
    s!"{sign}{n.natAbs / 10 ^ d}.{"".pushn '0' (d - digits.length)}{digits}"

/-- The bounds as a decimal number and how far the volume can be from it, `12.5664 ± 0.0005`. No point between the bounds is
further from the number as it is written. The last place written is the first place of what follows the ±, so no digit is written
that says nothing, and bounds that are equal, or nearly, are written with twelve digits. -/
def told (a : Answer) : String :=
  let mid := (a.lo + a.hi) / 2
  let most := max a.hi (-a.lo)
  let half := max ((a.hi - a.lo) / 2) (most / 10 ^ 12)
  if half ≤ 0 then "0 ± 0" else
    -- The largest power of ten that is at most `half`, from a number of bits that is never too small.
    let place := fun (d : Int) => if d ≥ 0 then mkRat 1 (10 ^ d.toNat) else ((10 ^ (-d).toNat : Nat) : Rat)
    let start : Int := -((half.num.natAbs.log2 : Int) - half.den.log2 + 1) * 3 / 10 - 1
    let d := (List.range 4).foldl (fun (d : Int) _ => if place d > half then d + 1 else d) start
    let n := (mid / place d + 1 / 2).floor
    let e := ((max (a.hi - n * place d) (n * place d - a.lo)) / place d).ceil
    s!"{decimal n d} ± {decimal e d}"

end Answer
end Tight

/-- `s.volumeWithin ask` gives lower and upper bounds on the volume of `s`, and whether they are as close together as was asked,
or the reason why there are none: a part that is refused or not a solid (`Solid.no`), a recipe that gives no box, or gives one
that is flat or that the solid is not shown to lie in. That the volume lies between them is tested, and not proved. -/
def Solid.volumeWithin (s : Solid) (ask : Tight.Ask := {}) : Res Tight.Answer := do
  let t ← Tight.Search.start s ask
  (t.advance t.steps).result

/-- As `s.volumeWithin ask`, but only until `stop` says so, which is asked before each step. The bounds found by then are given. -/
def Solid.volumeWithinUntil {m : Type → Type} [Monad m] (s : Solid) (stop : m Bool) (ask : Tight.Ask := {}) : m (Res Tight.Answer) :=
  match Tight.Search.start s ask with
  | .error r => pure (.error r)
  | .ok t => do return (← t.runUntil stop t.steps).result

end LeanKernel
