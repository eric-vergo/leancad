import LeanKernel.Bounds
import LeanKernel.Held
import LeanKernel.TightGraph
import LeanKernel.TightOpen
import LeanKernel.TightRound
import LeanKernel.TightSeek

/-!
# Tight bounds on the volume of a solid

In this file we compute two numbers that a solid's volume lies between, from the recipe alone, as `Solid.volumeBetween`
does, and much closer together for the same work.

First the recipe is shown to lie in a box somewhat larger than its extent (`Held.Plan`), as only that box is looked at. Where the
recipe gives no extent, or one that it is not shown to lie in, a box is looked for (`Tight.Seek`). Then the box is cut into cells.
The polynomial of each surface is computed once, with enclosures as coefficients, in coordinates that run from -1 to 1 across the box, and then only moved from a cell to its parts. Where all surfaces are of
revolution about one line, the box that is cut is one over the plane of squared distances from it and places along it (`Tight.Axle`).

* A surface that a cell lies on one side of is decided there, as in `Solid.allOver`.
* Where each surface left in a cell is a graph `w = g u v` over the same face of the cell (`Tight.graph`), the volume is that of
  the recipe with each surface replaced by a polynomial `w = q u v` near it, but for a bounded error. That volume is a sum of
  integrals of least values of polynomials.
* In any other cell each surface is a half-space but for a bounded remainder, whose share of the cell is exact, and the shares
  give bounds on the recipe's, as in `Solid.shares`.

Floating point only proposes graphs and the places to cut. The numbers of the bounds are whole multiples of a power of two. The
cell that leaves the most undecided is cut next, so the work goes where it is needed.

That the volume lies between the two numbers is proved (`Solid.volumeWithin_spec`), and also where the search is stopped early
(`Solid.volumeWithinUntil_spec`). The recipe is taken as it stands: where an operation has put a surface in the place of another
that is only near it (`Solid.approx`), the bounds are those of the recipe with the new surface.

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
  -- With degree one along each axis there can be terms such as `x y`, which are not of a plane.
  if p.n != 1 || p.at_ 1 1 0 != 0 || p.at_ 1 0 1 != 0 || p.at_ 0 1 1 != 0 || p.at_ 1 1 1 != 0 then none else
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
  let f := fun (x : Int) => rough bits x / (if all == 0 then 1 else rough bits all)
  return (f u, f v, f w)

/-- The volume of the part of the cell where `a u + b v + c w` is at most `t`, rounded down. None of the three is zero. It is a sum
of cubes, as in `halfShare`. -/
def halved (a b c t : Int) : Int :=
  let cube := fun (x : Int) => let x := max x 0; x * x * x
  let top := cube (t + a + b + c) - cube (t + a + b - c) - cube (t + a - b + c) - cube (t - a + b + c) +
    cube (t + a - b - c) + cube (t - a + b - c) + cube (t - a - b + c) - cube (t - a - b - c)
  let k := 6 * a * b * c
  -- The divisor is made positive, since `/` rounds down only then.
  if k < 0 then -(top * one) / -k else top * one / k

/-- Bounds of the volume of the part of the cell where the function is not positive. It is linear up to a bounded
remainder, and the part of a cube in a half-space is exact, as in `Box.share`. -/
def share (p : Poly) : Int × Int :=
  if p.n = 0 then (0, 8 * one) else
    -- Everything is in halves of a unit. An even power runs from 0 to 1 only.
    let mid := 2 * p.at_ 0 0 0 + p.total fun i j k x => if i + j + k > 1 && even i j k then x else 0
    let off := 2 * p.off + p.total fun i j k x => if i + j + k > 1 then if even i j k then size x else 2 * size x else 0
    -- A slope of zero becomes a slope of one, which changes the function by one.
    let slope := fun (x : Int) => if x = 0 then ((1 : Int), (1 : Int)) else (2 * x, 0)
    let (a, i) := slope (p.at_ 1 0 0); let (b, j) := slope (p.at_ 0 1 0); let (c, k) := slope (p.at_ 0 0 1)
    let off := off + i + j + k
    -- One unit less on the lower side leaves out the points where the function is zero.
    (max 0 (halved a b c (-mid - off - 1)), min (8 * one) (halved a b c (-mid + off) + 1))

/-- In which direction, up to where and along which axis the cell can be cut so that the function has one sign on one side
of the cut, as far as floating point tells: the axis, the place, in quarters from -4 to 4, and how many quarters are cut
off. -/
def trim (p : Poly) (a : Nat) : Int × Nat := Id.run do
  let mut rest : Float := rough bits p.off
  let mut line : FloatArray := ⟨Array.replicate (p.n + 1) 0⟩
  for i in [0:p.n + 1] do for j in [0:p.n + 1] do for l in [0:p.n + 1] do
    let x := p.at_ i j l
    if x != 0 then
      let (w, u, v) := if a == 0 then (i, j, l) else if a == 1 then (j, i, l) else (l, i, j)
      let x := rough bits x
      if u + v == 0 then line := line.set! w x else rest := rest + x.abs
  -- The sign in each of eight slices, where there is one.
  let mut signs : Array Int := #[]
  for s in [0:8] do
    let m := (2 * few s - 7) / 8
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
/-- The graphs below which a point is, for each choice of some of them. -/
def choices : List Graph → List (List Two)
  | [] => [[]]
  | g :: gs => let l := choices gs; l ++ l.map (g.q :: ·)

/-- The recipe as a sum of products: for each choice of graphs, in the order of `choices`, how often a point below all of them
counts. The surface with the number `ids[i]` is the graph `gs[i]`, and any other surface has the side `inside`. -/
def weights (tree : Tree) : List Nat → List Graph → (Nat → Bool) → List Int
  | i :: ids, g :: gs, inside =>
    let out := weights tree ids gs fun k => if k = i then g.above else inside k
    out ++ List.zipWith (· - ·) (weights tree ids gs fun k => if k = i then !g.above else inside k) out
  | _, _, inside => [if tree.eval inside then 1 else 0]

/-- Bounds of the volume of the part of a cell of side 2 below all graphs of `l`, with what causes the gap. -/
def below (l : List Two) : (Int × Int) × Blame :=
  let (a, (u, v)) := least order (.const (order + 1) (order + 1) unit :: l)
  let (b, (u', v')) := least order (.const (order + 1) (order + 1) (-unit) :: l)
  ((a.1 - b.2, a.2 - b.1), (u + u', v + v'))

/-- Bounds of the volume of the part of a cell of side 2 inside a recipe of graphs along one axis. -/
def under (tree : Tree) (ids : List Nat) (gs : List Graph) : (Int × Int) × Blame :=
  let ((lo, hi), by_) := (List.zip (weights tree ids gs fun _ => false) (choices gs)).foldl (fun (((lo, hi), (eu, ev)) : (Int × Int) × Blame) (n, l) =>
    if n = 0 then ((lo, hi), (eu, ev)) else
      let ((x, y), (u, v)) := below l
      let m := few n.natAbs
      ((if n > 0 then (lo + n * x, hi + n * y) else (lo + n * y, hi + n * x)), (eu + m * u, ev + m * v))) ((0, 0), (0, 0))
  -- Between a surface and its graph there is at most `off` of the height, over a face of area 4.
  let off := 4 * (gs.map Graph.off).sum
  (((max 0 (lo - off)) <<< (bits - fine), (min (8 * unit) (hi + off)) <<< (bits - fine)),
    gs.foldl (fun (eu, ev) g => (eu + g.by_.1, ev + g.by_.2)) by_)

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

/-- The axis to cut a cell across that has the polynomials `l` left in it, the axis along which they change most, and that along which
their surfaces may be graphs, if there is one. Nothing rests on it. -/
def aims (l : List Poly) : Nat × Nat × Option Nat := Id.run do
  -- For each axis, how steep the surfaces are along it, for the surface where that is least: the slope at the middle, and
  -- the most it comes to, each as a share of the most that all three slopes add up to.
  let slopes := l.map fun p => (p.slope 0, p.slope 1, p.slope 2)
  -- The steepest axis along which no slope comes below a third of what it is in the middle, and the axis along which the
  -- slopes come to the most, with how the slope changes there of the surface where they are least, among those that are no graphs along it if there are any.
  let mut sheer : Float × Nat := (0, 0)
  let mut could : Float × (Int × Int × Int) := (-1, (0, 0, 0))
  let mut wide : Float × Nat := (-1, 0)
  for a in [0:3] do
    let mut mids : Float := 2
    let mut tops : Float := 2
    let mut worst : Float × (Int × Int × Int) := (8, (0, 0, 0))
    let mut sum : Float := 0
    for (x, y, z) in slopes do
      let most := fun ((mid, u, v, w) : Int × (Int × Int × Int)) => size mid + u + v + w
      let (mid, by_) := if a == 0 then x else if a == 1 then y else z
      let r := by_.1 + by_.2.1 + by_.2.2
      let all := rough bits (max 1 (most x + most y + most z))
      let (mid, r) := (rough bits (size mid) / all, rough bits r / all)
      mids := min mids (if mid ≤ 2 * r then 0 else mid)
      sum := sum + (mid + r)
      tops := min tops (mid + r)
      let rank := if mid ≤ 2 * r then mid - r else 4 + mid + r
      if rank < worst.1 then worst := (rank, by_)
    if mids > sheer.1 then sheer := (mids, a)
    if tops > could.1 then could := (tops, worst.2)
    if sum > wide.1 then wide := (sum, a)
  let steep := sheer.1 > 0 && 2 * sheer.1 ≥ could.1
  let widest := fun ((u, v, w) : Float × Float × Float) => if u ≥ v && u ≥ w then 0 else if v ≥ w then 1 else 2
  -- We cut across the axis along which that slope changes most, or the surfaces bend most. Where no axis is promising, the
  -- surfaces have no common axis to be graphs along, and we cut where they change most, which makes the cell even.
  let (u, v, w) := could.2
  let axis := if could.1 < 0.25 then wide.2 else if u + v + w > 0 then widest (rough bits u, rough bits v, rough bits w) else
    let (a, b, c) := (l.map Poly.bend).foldl (fun (a, b, c) (x, y, z) => (max a x, max b y, max c z)) (0, 0, 0)
    if a + b + c > 0 then widest (a, b, c) else wide.2
  return (axis, wide.2, if steep then some sheer.2 else none)

/-- The bounds of the volume of the part of a cell in the recipe `tree` over the surfaces `ids`, with the polynomials `l`, where these
are graphs along the axis `a`, and which of the other two axes most of the gap comes from. -/
def drawn (tree : Tree) (ids : List Nat) (l : List Poly) (a : Nat) : Option ((Int × Int) × Nat) :=
  if l.length ≤ many then (l.mapM (graph order · a)).map fun gs =>
    let (b, (u, v)) := under tree ids gs
    (b, if u ≥ v then (if a = 0 then 1 else 0) else if a = 2 then 1 else 2)
  else none

/-- The polynomial of the surface with the number `i`, if a single one is left of it. -/
def single (sheets : Array (Option Sheet)) (i : Nat) : Option Poly := match sheets[i]? with
  | some (some s) => if s.kind == .plain then s.polys.head? else none
  | _ => none

/-- The bounds of a cell whose recipe `tree` over `sheets` has nothing decided left in it, and the axis and the place to cut it
at. -/
def measured (tree : Tree) (ids : List Nat) (sheets : Array (Option Sheet)) : (Int × Int) × Nat × Int :=
  let whole := shared (fun i => ((single sheets i).map Poly.share).getD (0, 8 * one)) tree
  let polys := ids.flatMap fun i => (sheets[i]?.join.map Sheet.polys).getD []
  let (axis, widest, steep) := aims polys
  let found := steep.bind fun a => (ids.mapM (single sheets)).bind (drawn tree ids · a)
  let (bounds, axis) := match found with
    | some (b, axis) => ((max b.1 whole.1, min b.2 whole.2), axis)
    -- Graphs that are too many, or cross, are told apart by cuts across the axis along which they change most.
    | none => (whole, if steep.isSome then widest else axis)
  -- A cut across an axis that nothing changes along is of no use.
  let idle := fun a => polys.all fun p => p.slope a == (0, 0, 0, 0)
  let others := [0, 1, 2].filter (!idle ·)
  let axis := if idle axis then (others.find? (some · != steep)).getD (others.headD axis) else axis
  -- Where much is left undecided, a cut that leaves one of the surfaces out of the larger side comes first.
  let best := if bounds.2 - bounds.1 > one then (ids.filterMap (single sheets)).foldl (fun best p => [0, 1, 2].foldl (fun best a =>
      let (at_, n) := p.trim a
      if n > best.2.2 && n < 8 then (a, at_, n) else best) best) (axis, (0 : Int), 1) else (axis, 0, 1)
  (bounds, best.1, best.2.1)

/-- Half the thickness of what is left between the two sides of a plane, as a share of the cell. -/
def sliver : Int := 2 ^ (bits - 50)

/-- The polynomials over the part of a cell between the places `x` and `y` along the axis `a`. -/
def between (a : Nat) (x y : Int) (sheets : Array (Option Sheet)) : Array (Option Sheet) :=
  sheets.map (·.map (·.moved a ((x + y) / 2) ((y - x) / 2)))

/-- The cells that a cell is cut into at the planes perpendicular to an axis, each measured, or left for later where there
are more planes than the first number. -/
def settle : Nat → Int → Nat → Tree → Array (Option Sheet) → List Cell
  | 0, part, deep, tree, sheets => [⟨part, deep, tree, sheets, 0, over2 (8 * one * part) deep, 4, 0⟩]
  | fuel + 1, part, deep, tree, sheets =>
    let (tree, now) := told tree sheets
    let whole := 8 * one * part
    match tree with
    | .all x => let v := if x then whole else 0; [⟨part, deep, tree, #[], under2 v deep, over2 v deep, 3, 0⟩]
    | _ =>
      let ids := tree.used
      -- A plane perpendicular to an axis cuts the cell in two, but for a sliver that holds it.
      match ids.findSome? fun i => (single now i).bind Poly.flat? with
      | some (a, t) =>
        -- The places are multiples of `2⁻⁵²`, so that the middle and half the length of a part are of `2⁻⁵³`.
        let near := t >>> (bits - 52) <<< (bits - 52)
        let x := max (-one) (min one (near - sliver))
        let y := max (-one) (min one (near + sliver))
        let share := fun (x y : Int) => part * (((y - x) / 2) >>> (bits - 53))
        let side := fun (x y : Int) => if x < y then settle fuel (share x y) (deep + 53) tree (between a x y now) else []
        side y one ++ (if x < y then [⟨share x y, deep + 53, .all false, #[], 0, over2 (8 * one * share x y) (deep + 53), 3, 0⟩] else []) ++
          side (-one) x
      | none =>
        let ((lo, hi), axis, cut) := measured tree ids now
        [⟨part, deep, tree, now, under2 (lo * part) deep, over2 (hi * part) deep, axis, cut⟩]

/-- How many planes perpendicular to an axis one step cuts a cell at, which makes at most eight cells of it. -/
def atOnce : Nat := 4

/-- The cells that a cell is cut into at its place to cut, or those of a cell that has not been looked at. -/
def Cell.next (c : Cell) : List Cell :=
  if c.axis = 4 then settle atOnce c.part c.deep c.tree c.sheets else
    -- The sides reach from -1 to `cut / 4` and from there to 1, so their halves are `4 + cut` and `4 - cut` eighths long.
    let cut := max (-3) (min 3 c.cut)
    let place := cut * (one / 4)
    settle atOnce (c.part * (4 + cut)) (c.deep + 3) c.tree (between c.axis (-one) place c.sheets) ++
      settle atOnce (c.part * (4 - cut)) (c.deep + 3) c.tree (between c.axis place one c.sheets)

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
  /-- At most about so many cells are measured. Before that, others are looked at to show that the solid lies in its box
  (`Ask.work`); such a cell takes a small part of the time. -/
  cells : Nat := 3000
  /-- The search ends when the cells it keeps hold more numbers than this. A number takes about 50 bytes, so the default is
  about 200 megabytes. -/
  numbers : Nat := 2 ^ 22
deriving Repr, Inhabited

/-- How many cells may be looked at for each way to show that the solid lies in a box, and a quarter of how many for all of them. More
than these seldom help. -/
def Ask.work (a : Ask) : Nat := min a.cells 3000

/-- Bounds on the volume of a solid. -/
structure Answer where
  lo : Rat
  hi : Rat
  /-- Whether they are as close together as was asked. -/
  reached : Bool
  /-- How many cells were measured. -/
  cells : Nat
deriving Repr, Inhabited, BEq

/-- Where the search is. -/
inductive Stage where
  /-- It is being shown that the recipe lies in the box made larger. -/
  | holding (p : Held.Plan)
  /-- A box is being looked for. -/
  | seeking (p : Seek)
  /-- The volume is being measured. The numbers `g` are bounds of the volume of one unit of what cells count. -/
  | measuring (q : Queue) (g : Rat × Rat)
  /-- There are no bounds, for this reason. -/
  | none (why : Refusal)
deriving Inhabited

/-- The state of the computation of bounds on the volume of `s` from the box `b`, which is the one that the recipe gives, or one that
was found. -/
structure Search where
  s : Solid
  b : Box
  ask : Ask
  stage : Stage
  /-- How many cells were looked at in this stage. -/
  cells : Nat := 0
  /-- Whether a box was looked for, which is done once. -/
  sought : Bool := false
  /-- The boxes to try if this one does not do. -/
  others : List Box := []
deriving Inhabited

namespace Search

/-- The start of the search for bounds on the volume of `s`. -/
def start (s : Solid) (ask : Ask := {}) : Res Search :=
  match s.no with
  | some r => .error r
  | none =>
    let none : Search := { s, b := cube 0, ask, stage := .seeking (Seek.start s), sought := true }
    .ok <| match s.extent with
    | some b => let b := Held.roomy b; if b.solid then { s, b, ask, stage := .holding (.of ask.work s b) } else none
    | _ => none

/-- The bounds of the volume that the cells of `q` give, where that of one unit of what they count is between the numbers of `g`. -/
def spread (q : Queue) (g : Rat × Rat) : Rat × Rat := (min (q.lo * g.1) (q.lo * g.2), max (q.hi * g.1) (q.hi * g.2))

/-- Whether the bounds are as close together as was asked. -/
def reached (t : Search) : Bool := match t.stage with
  | .measuring q g => let (lo, hi) := spread q g; hi - lo ≤ max t.ask.width (t.ask.share * lo)
  | _ => false

/-- Whether another step would do nothing, or go beyond what may be spent. -/
def over (t : Search) : Bool := match t.stage with
  | .holding _ => false
  | .seeking _ => t.cells ≥ Seek.limit
  | .measuring q _ => t.cells ≥ t.ask.cells || q.numbers > t.ask.numbers || t.reached || q.rows.all (·.isEmpty)
  | .none _ => true

/-- Why there are no bounds where the solid is not shown to lie in a box. -/
def notHeld : Refusal where
  kind := .undecided
  why := "no box was found that the solid is shown to lie in, so there are no bounds on its volume"

/-- The search with the next box to try, where one does not do. If there is none left a box is looked for, once. -/
def another (t : Search) : Search :=
  match t.others with
  | b :: others => if b.solid then { t with b, others, cells := 0, stage := .holding (.of t.ask.work t.s b) } else { t with stage := .none notHeld }
  | [] => if t.sought then { t with stage := .none notHeld } else { t with stage := .seeking (Seek.start t.s), cells := 0, sought := true }

/-- One step of the search, which looks at one cell, or at the few that it is cut into. -/
def step (t : Search) : Search := match t.stage with
  | .holding .yes =>
    let (tree, surfs) := treeOf t.s #[]
    let all := fun (sheets : Array Sheet) => let (tree, sheets) := opened tree sheets; Queue.put {} ⟨1, 0, tree, sheets, 0, 8 * one, 4, 0⟩
    let b := t.b.widened
    match axleOf surfs.toList b with
    | some x =>
      let g := x.room.volume / 2 / (8 * one)
      { t with cells := 0, stage := .measuring (all (surfs.map x.sheet)) (x.unit.lo * g, x.unit.hi * g) }
    | none =>
      let p := across b
      let g := b.volume / (8 * one)
      { t with cells := 0, stage := .measuring (all (surfs.map (Surf.sheet · p))) (g, g) }
  | .holding (.no _) => t.another
  | .holding p =>
    if t.cells < 4 * t.ask.work && p.held ≤ t.ask.numbers then { t with stage := .holding p.step, cells := t.cells + 1 } else t.another
  | .seeking p => match p.step with
    | .inl p => { t with stage := .seeking p, cells := t.cells + 1 }
    | .inr others => { t with others }.another
  | .measuring q g => match q.pop q.top with
    | none => t
    | some (c, q) => let l := c.next; { t with stage := .measuring (l.foldl Queue.put q) g, cells := t.cells + l.length }
  | .none _ => t

/-- As many steps, or fewer if the search is over before. -/
def advance : Nat → Search → Search
  | 0, t => t
  | n + 1, t => if t.over then t else t.step.advance n

/-- What the search has found so far. -/
def result (t : Search) : Res Answer := match t.stage with
  | .measuring q g => let (lo, hi) := spread q g; .ok ⟨lo, hi, t.reached, t.cells⟩
  | .none why => .error why
  | .holding _ | .seeking _ => refuse .undecided
    "the work allowed did not suffice to show that the solid lies in a box, so there are no bounds on its volume"

/-- Steps the search until it is over or `stop` says so, which is asked before each step. -/
def runUntil {m : Type → Type} [Monad m] (stop : m Bool) : Nat → Search → m Search
  | 0, t => pure t
  | n + 1, t => do if t.over || (← stop) then pure t else t.step.runUntil stop n

/-- Enough steps for the search to be over: each counts at least one cell, but for those between its stages. -/
def steps (t : Search) : Nat := t.ask.cells + 12 * t.ask.work + Seek.limit + 8

end Search

namespace Answer

/-- A number with `d` decimals, or with `-d` zeros before the point, from how many times it holds the last place. -/
def decimal (n : Int) (d : Int) : String :=
  let sign := if n < 0 then "-" else ""
  if d ≤ 0 then s!"{sign}{n.natAbs * 10 ^ (-d).toNat}" else
    let d := d.toNat
    let digits := toString (n.natAbs % 10 ^ d)
    s!"{sign}{n.natAbs / 10 ^ d}.{"".pushn '0' (d - digits.length)}{digits}"

/-- The unit of the `d`th decimal, or of the place with `-d` zeros before the point. -/
def place (d : Int) : Rat := if d ≥ 0 then mkRat 1 (10 ^ d.toNat) else ((10 ^ (-d).toNat : Nat) : Rat)

/-- The numbers `n`, `e` and `d` for which the bounds are written as `n ± e` units of the `d`th decimal. No point between the bounds
is further from `n` units than `e` units. The last place written is the first place of `e`, so no digit is written that says
nothing, and bounds that are equal, or nearly, are written with twelve digits. -/
def shown (a : Answer) : Int × Int × Int :=
  let mid := (a.lo + a.hi) / 2
  let most := max a.hi (-a.lo)
  let half := max ((a.hi - a.lo) / 2) (most / 10 ^ 12)
  if half ≤ 0 then (0, 0, 0) else
    -- The largest power of ten that is at most `half`, from a number of bits that is never too small.
    let start : Int := -((half.num.natAbs.log2 : Int) - half.den.log2 + 1) * 3 / 10 - 1
    let d := (List.range 4).foldl (fun (d : Int) _ => if place d > half then d + 1 else d) start
    let n := (mid / place d + 1 / 2).floor
    (n, ((max (a.hi - n * place d) (n * place d - a.lo)) / place d).ceil, d)

/-- The bounds as a decimal number and how far the volume can be from it, `12.5664 ± 0.0005`: the numbers of `shown`. -/
def told (a : Answer) : String :=
  let (n, e, d) := a.shown
  s!"{decimal n d} ± {decimal e d}"

end Answer
end Tight

/-- `s.volumeWithin ask` gives lower and upper bounds on the volume of `s`, and whether they are as close together as was asked,
or the reason why there are none: a part that is refused or not a solid (`Solid.no`), or a recipe for which no box is found
that it is shown to lie in. The volume lies between them (`Solid.volumeWithin_spec`). -/
def Solid.volumeWithin (s : Solid) (ask : Tight.Ask := {}) : Res Tight.Answer := do
  let t ← Tight.Search.start s ask
  (t.advance t.steps).result

/-- As `s.volumeWithin ask`, but only until `stop` says so, which is asked before each step. The bounds found by then are given. -/
def Solid.volumeWithinUntil {m : Type → Type} [Monad m] (s : Solid) (stop : m Bool) (ask : Tight.Ask := {}) : m (Res Tight.Answer) :=
  match Tight.Search.start s ask with
  | .error r => pure (.error r)
  | .ok t => do return (← t.runUntil stop t.steps).result

end LeanKernel
