import LeanKernel.Solid

/-!
# Polynomials over a cell, and recipes over them

In this file we define what the tight bounds on a volume and the test that a solid lies in a box have in common. A box, or a
part of space, is taken as a cell whose three coordinates run from -1 to 1. The polynomial of a surface over it has whole
numbers as coefficients, with a bound of how far it is off, and is moved from a cell to a part of the cell without looking at
the surface again. The recipe is a tree over the numbers of its surfaces, from which the surfaces that a cell lies on one side
of are cut out.

Everything here is computed in whole and rational numbers.

## Main definitions

* `LeanKernel.Tight.Cube`: a polynomial in three variables.
* `LeanKernel.Tight.Poly`: such a polynomial with whole numbers as coefficients, and a bound of its error.
* `LeanKernel.Tight.Sheet`: the polynomials that tell the side of a surface.
* `LeanKernel.Tight.Sheet.known`: what these tell of the side throughout a cell.
* `LeanKernel.Tight.Tree`: a recipe over numbered surfaces.

## Tags

polynomial, enclosure, recipe, implicit surface, cell
-/

namespace LeanKernel
namespace Tight

/-- Numbers of a cell are integer multiples of `2⁻ᵇ`, with this `b`. -/
def bits : Nat := 100

/-- The number one, in these multiples. -/
def one : Int := 2 ^ bits

/-- A product of two such numbers as one, rounded down. -/
@[inline] def scaled (x : Int) : Int := x >>> bits

/-- `x / 2ᵏ`, rounded down. -/
@[inline] def under2 (x : Int) (k : Nat) : Int := x >>> k

/-- `x / 2ᵏ`, rounded up. -/
@[inline] def over2 (x : Int) (k : Nat) : Int := -((-x) >>> k)

/-- `x / y` rounded up, for `y` above zero. -/
@[inline] def over (x y : Int) : Int := -((-x) / y)

/-- The absolute value of `x`. -/
@[inline] def size (x : Int) : Int := if x < 0 then -x else x

/-- `plus f n s` is `s` and the sum of `f k` for `k` below `n`. -/
@[specialize] def plus (f : Nat → Int) : Nat → Int → Int
  | 0, s => s
  | n + 1, s => plus f n (s + f n)

/-! ### Polynomials in three variables -/

/-- A polynomial in three variables of degree at most `n` in each, with the coefficient of `xⁱ yʲ zᵏ` at
`(i (n + 1) + j) (n + 1) + k`. -/
structure Cube (α : Type) where
  n : Nat
  c : Array α
deriving Inhabited

namespace Cube

/-- The coefficient of `xⁱ yʲ zᵏ`, for `i`, `j` and `k` at most `n`. -/
@[inline] def at_ {α : Type} [Inhabited α] (p : Cube α) (i j k : Nat) : α := p.c[(i * (p.n + 1) + j) * (p.n + 1) + k]!

/-- The polynomial with the coefficients `f i j k`. -/
@[inline] def build {α : Type} (n : Nat) (f : Nat → Nat → Nat → α) : Cube α :=
  ⟨n, Array.ofFn (n := (n + 1) * (n + 1) * (n + 1)) fun x =>
    f (x.val / ((n + 1) * (n + 1))) (x.val / (n + 1) % (n + 1)) (x.val % (n + 1))⟩

/-- The sum of `f i j k x` over all coefficients `x`. -/
@[inline] def total (p : Cube Int) (f : Nat → Nat → Nat → Int → Int) : Int :=
  plus (fun i => plus (fun j => plus (fun k => f i j k (p.at_ i j k)) (p.n + 1) 0) (p.n + 1) 0) (p.n + 1) 0

/-- Precision of the coefficients while a surface's polynomial is computed. -/
def fine : Nat := 200

/-- The enclosure of zero alone. -/
def zero : Iv := ⟨0, 0⟩

/-- Whether an enclosure is that of zero alone. -/
def isZero (x : Iv) : Bool := x.lo == 0 && x.hi == 0

/-- The coefficient of `xⁱ yʲ zᵏ`, which is zero beyond the degree. -/
def got (p : Cube Iv) (i j k : Nat) : Iv := if i ≤ p.n && j ≤ p.n && k ≤ p.n then p.at_ i j k else zero

/-- The polynomial whose coefficients are those of two others, combined. -/
def zipped (f : Iv → Iv → Iv) (p q : Cube Iv) : Cube Iv := build (max p.n q.n) fun i j k => f (p.got i j k) (q.got i j k)

/-- The coefficients that are not zero, with the powers they belong to. -/
def terms (p : Cube Iv) : List (Nat × Nat × Nat × Iv) :=
  (List.range (p.n + 1)).flatMap fun i => (List.range (p.n + 1)).flatMap fun j => (List.range (p.n + 1)).filterMap fun k =>
    let x := p.at_ i j k
    if isZero x then none else some (i, j, k, x)

/-- The product of two polynomials. -/
def times (p q : Cube Iv) : Cube Iv :=
  let l := p.terms
  build (p.n + q.n) fun i j k => l.foldl (fun s (i', j', k', x) =>
    if i' ≤ i && j' ≤ j && k' ≤ k then
      let y := q.got (i - i') (j - j') (k - k')
      if isZero y then s else s + Iv.mul x y fine
    else s) zero

instance : Arith (Cube Iv) where
  add := zipped (· + ·)
  sub := zipped (· - ·)
  mul := times
  of x := build 0 fun _ _ _ => Iv.ofSurd x fine

/-- The coordinate along the axis `a` of a point `mid + half t`, for `t` from -1 to 1. -/
def coord (a : Nat) (mid half : Rat) : Cube Iv :=
  build 1 fun i j k => if i + j + k = 0 then Iv.ofRat mid else
    if i + j + k = 1 && (if a = 0 then i else if a = 1 then j else k) = 1 then Iv.ofRat half else zero

/-- The largest power of a variable in a term that is not zero. -/
def degree (p : Cube Iv) : Nat := p.terms.foldl (fun n (i, j, k, _) => max n (max i (max j k))) 0

end Cube

/-- A polynomial in three variables with coefficients in multiples of `2⁻ᵇ`, which is within `off` of a function everywhere
in a cell. -/
structure Poly extends Cube Int where
  off : Int
deriving Inhabited

namespace Poly

/-- A power of two near `2ᵇ / top`, for `top` above zero. -/
def scale (top : Rat) : Rat :=
  let e : Int := (top.den.log2 : Int) - top.num.natAbs.log2
  if e ≥ 0 then ((2 ^ (bits + e.toNat) : Nat) : Rat) else mkRat (2 ^ bits) (2 ^ (-e).toNat)

/-- A polynomial with enclosures as coefficients, times a number above zero that makes its largest coefficient about one. It is
lowered to the largest degree that it has in a variable. -/
def ofCube (p : Cube Iv) : Poly :=
  let r := scale (p.terms.foldl (fun s (_, _, _, x) => max s (max x.hi (-x.lo))) 0)
  let n := p.degree
  let off := Cube.total (Cube.build n fun i j k => let x := p.got i j k; (x.hi * r).ceil - (x.lo * r).floor) fun _ _ _ x => x
  ⟨Cube.build n fun i j k => ((p.got i j k).lo * r).floor, off⟩

/-- The polynomial with its sign changed. -/
def neg (p : Poly) : Poly := { p with c := p.c.map (- ·) }

/-- Whether `xⁱ yʲ zᵏ` is nowhere below zero. -/
@[inline] def even (i j k : Nat) : Bool := i % 2 == 0 && j % 2 == 0 && k % 2 == 0

/-- Bounds of the function over the cell. -/
def range (p : Poly) : Int × Int :=
  let c := p.at_ 0 0 0
  (c - p.off + p.total fun i j k x => if i + j + k = 0 then 0 else if x < 0 then x else if even i j k then 0 else -x,
   c + p.off + p.total fun i j k x => if i + j + k = 0 then 0 else if x > 0 then x else if even i j k then 0 else -x)

/-- `m x` rounded down, for a coefficient `x`. Most are zero, and for these there is no product. -/
@[inline] def scaledBy (m x : Int) : Int := if x = 0 then 0 else scaled (m * x)

/-- One step of Horner's rule for `Poly.moved`. The places from `t + 1` on along the axis hold a polynomial in the new coordinate, and
those up to `t` the first coefficients in the old one. Then the places from `t` on hold that polynomial times the old coordinate,
which is `m + r` times the new one, and the coefficient at `t`. -/
def shifted (a : Nat) (m r : Int) (t : Nat) (p : Cube Int) : Cube Int :=
  .build p.n fun i j k =>
    let x := p.at_ i j k
    let e := if a = 0 then i else if a = 1 then j else k
    if e < t then x else
      let up := if e = p.n then 0 else if a = 0 then p.at_ (i + 1) j k else if a = 1 then p.at_ i (j + 1) k else p.at_ i j (k + 1)
      (if e = t then x else scaledBy r x) + scaledBy m up

/-- `p.moved a m r` is `p` in the coordinates of a part of the cell, where the coordinate along the axis `a` is `m + r t`
with `t` from -1 to 1. Here `|m| + r` is at most one, so each of the two roundings that a step makes for a coefficient adds at
most one unit to the error. -/
def moved (p : Poly) (a : Nat) (m r : Int) : Poly :=
  ⟨go a m r p.n p.toCube, p.off + (2 * p.n * ((p.n + 1) * (p.n + 1) * (p.n + 1)) : Nat)⟩
where
  /-- The steps for the places below the number, from the highest down. -/
  go (a : Nat) (m r : Int) : Nat → Cube Int → Cube Int
    | 0, p => p
    | t + 1, p => go a m r t (shifted a m r t p)
end Poly

/-! ### Surfaces and recipes -/

/-- How the side of a surface follows from the signs of some polynomials (`Surf.sideIv`). -/
inductive Kind where
  | plain | cone | torus | lemon | wall | spun | lathe
  | husk (inner : Bool) | eave | plate | bead (outer : Bool)
deriving BEq, Inhabited, Repr

/-- What is known of a surface throughout a cell. -/
inductive Known where
  | decided (inside : Bool)
  /-- The inside is where the polynomial with this number is not positive, or not negative if `flip`, up to a set of no volume. -/
  | sheet (i : Nat) (flip : Bool)
  | unknown
deriving Inhabited

/-- The polynomials that tell the side of a surface, over a cell. -/
structure Sheet where
  kind : Kind
  polys : List Poly
deriving Inhabited

/-- The same polynomials in the coordinates of a part of the cell (`Poly.moved`). -/
def Sheet.moved (s : Sheet) (a : Nat) (m r : Int) : Sheet := { s with polys := s.polys.map (·.moved a m r) }

/-- How many numbers the polynomials hold. -/
def Sheet.numbers (s : Sheet) : Nat := (s.polys.map (·.c.size)).sum

/-- The values that tell the side of the surface `s` at the point `p`, over any kind of number. The first is that of its
polynomial. -/
def Surf.parts {α : Type} [Arith α] (s : Surf) (p : V3 α) : Kind × List α :=
  let v := s.poly p
  match s with
  | .cone c a _ => (.cone, [v, (V3.of a).dot (p - V3.of c)])
  | .torus c _ R r => (if R.sign > 0 then .torus else .lemon, [v, Surf.twice c R r p])
  | .wall c x y _ => (.wall, [v, (Surf.flat x y (p - V3.of c)).1])
  | .spun c a q => let (x, y, _) := Surf.turning a q (p - V3.of c); (.spun, [v, x, y])
  | .lathe c a o g k b =>
    let (x, y, r2, xr, x0) := Surf.lathed a o g k b (p - V3.of c)
    (.lathe, [v, x, y, x0 * x0 - xr * xr * r2, xr, x0])
  | .husk c u w x long s => let (v, o, c2, c1, _) := Surf.husked u w x long s (p - V3.of c); (.husk (s.sign < 0), [v, o, c2, c1])
  | .eave c u w a => let ((v, o, c2, c1, _), z) := Surf.eaved u w a (p - V3.of c); (.eave, [v, o, c2, c1, z])
  | .plate c u w s => let ((v, o, c2, c1, _), e) := Surf.plated u w s (p - V3.of c); (.plate, [v, o, c2, c1, e])
  | .bead c u w a outer =>
    let ((v, o, c2, c1, _), n, x, m, _) := Surf.beaded u w a (p - V3.of c); (.bead outer, [v, o, c2, c1, n, x, m])
  | _ => (.plain, [v])

/-- The polynomials that tell the side of a surface, at a point whose coordinates are polynomials in those of a cell. -/
def Surf.sheet (s : Surf) (p : V3 (Cube Iv)) : Sheet := let (k, l) := Surf.parts s p; ⟨k, l.map .ofCube⟩

/-- What is known of the side of a surface where the values `i` with `neg i` are negative throughout and those with `pos i` are
positive (`Surf.sideIv`). -/
def Kind.known (k : Kind) (neg pos : Nat → Bool) : Known :=
  let side := fun (i : Nat) (flip : Bool) => if neg i then .decided (!flip) else if pos i then .decided flip else .sheet i flip
  match k with
  | .plain => side 0 false
  | .cone => if neg 1 || pos 0 then .decided false else if pos 1 then side 0 false else .unknown
  | .torus => if neg 1 || neg 0 then .decided true else if pos 1 then side 0 false else .unknown
  | .lemon => if pos 1 || neg 0 then .decided false else if neg 1 then side 0 true else .unknown
  | .wall => if neg 1 || pos 0 then .decided false else if pos 1 then side 0 false else .unknown
  | .spun => ruled neg pos 1 2 0
  | .lathe =>
    match ruled neg pos 4 5 3, ruled neg pos 1 2 0 with
    | .decided true, _ | _, .decided false => .decided false
    | .decided false, x => x
    | _, _ => .unknown
  | .husk inner =>
    let far := pos 2 || pos 3
    let near := neg 0 || (neg 2 && neg 3)
    if inner then if pos 1 || near then .decided false else if neg 1 && far then side 0 true else .unknown
    else if neg 1 || near then .decided true else if pos 1 && far then side 0 false else .unknown
  | .eave =>
    let far := pos 2 || pos 3
    let near := neg 0 || (neg 2 && neg 3)
    if pos 4 then if pos 1 || near then .decided false else if neg 1 && far then side 0 true else .unknown
    else if neg 4 then if neg 1 || near then .decided true else if pos 1 && far then side 0 false else .unknown
    else .unknown
  | .plate =>
    if neg 1 then side 4 true
    else if pos 1 then if neg 0 || (neg 2 && neg 3) then .decided true else if pos 2 || pos 3 then side 0 false else .unknown
    else .unknown
  | .bead outer =>
    let across := if outer then neg 1 else pos 1
    let beside := if outer then pos 1 else neg 1
    if neg 6 || across then .decided false
    else if !(pos 6 && beside) then .unknown
    else if (pos 0 && (pos 2 || pos 3)) || neg 4 || (pos 5 && pos 4) then .decided true
    else if (neg 0 || (neg 2 && neg 3)) && neg 5 then side 4 false else .unknown
where
  /-- The side of `p ρ + q`, not positive inside, where `v` is `q² - p² ρ²`. -/
  ruled (neg pos : Nat → Bool) (p q v : Nat) : Known :=
    if neg p && (neg v || neg q) || pos v && neg q then .decided true
    else if pos p && (neg v || pos q) || pos v && pos q then .decided false
    else if neg p && pos q then .sheet v false else if pos p && neg q then .sheet v true else .unknown

/-- What the polynomials tell of the side throughout the cell. Only strict signs decide. -/
def Sheet.known (s : Sheet) : Known :=
  let l := (s.polys.map Poly.range).toArray
  s.kind.known (fun i => (l[i]?.getD (0, 0)).2 < 0) fun i => 0 < (l[i]?.getD (0, 0)).1

/-- A recipe over numbered surfaces, some of it decided. -/
inductive Tree where
  | all (inside : Bool)
  | lit (i : Nat) (flip : Bool)
  | both (a b : Tree)
  | either (a b : Tree)
  | but (a b : Tree)
deriving Inhabited, DecidableEq

namespace Tree
def both' : Tree → Tree → Tree
  | all false, _ | _, all false => all false
  | all true, x | x, all true => x
  | x, y => both x y
def either' : Tree → Tree → Tree
  | all true, _ | _, all true => all true
  | all false, x | x, all false => x
  | x, y => either x y
def but' : Tree → Tree → Tree
  | all false, _ | _, all true => all false
  | x, all false => x
  | x, y => but x y

/-- The recipe with the surfaces that are decided left out. -/
def cut (known : Nat → Option Bool) : Tree → Tree
  | all x => all x
  | lit i flip => match known i with | some x => all (x != flip) | none => lit i flip
  | both a b => match a.cut known with | all false => all false | x => both' x (b.cut known)
  | either a b => match a.cut known with | all true => all true | x => either' x (b.cut known)
  | but a b => match a.cut known with | all false => all false | x => but' x (b.cut known)

def eval (inside : Nat → Bool) : Tree → Bool
  | all x => x
  | lit i flip => inside i != flip
  | both a b => a.eval inside && b.eval inside
  | either a b => a.eval inside || b.eval inside
  | but a b => a.eval inside && !b.eval inside

/-- The numbers of the surfaces in it, each once. -/
def used (t : Tree) : List Nat := go t []
where
  go : Tree → List Nat → List Nat
    | all _, l => l
    | lit i _, l => if l.contains i then l else i :: l
    | both a b, l | either a b, l | but a b, l => go b (go a l)

/-- The recipe without the surfaces whose side makes no difference to it, whatever the sides of the others are. It is left
alone if it has more than `most` surfaces, as every choice of their sides is tried. -/
def lean (t : Tree) (most : Nat := 6) : Tree :=
  let l := t.used
  if l.length > most then t else
    l.foldl (fun t i =>
      let l := t.used
      let same := (List.range (2 ^ l.length)).all fun x =>
        let side := fun (y : Bool) (j : Nat) => if j == i then y else match l.findIdx? (· == j) with
          | some k => x.testBit k
          | none => false
        t.eval (side true) == t.eval (side false)
      if same then t.cut fun j => if j == i then some true else none else t) t
end Tree

/-- The recipe `s` over its surfaces, which are added to `l`. -/
def treeOf : Solid → Array Surf → Tree × Array Surf
  | .prim sides _, l => sides.foldl (fun (t, l) (s, flip) => match l.findIdx? (decide <| · = s) with
      | some i => (t.both' (.lit i flip), l)
      | none => (t.both' (.lit l.size flip), l.push s)) (.all true, l)
  | .union a b, l => let (x, l) := treeOf a l; let (y, l) := treeOf b l; (x.either' y, l)
  | .inter a b, l => let (x, l) := treeOf a l; let (y, l) := treeOf b l; (x.both' y, l)
  | .diff a b, l => let (x, l) := treeOf a l; let (y, l) := treeOf b l; (x.but' y, l)
  | .refused _, l => (.all false, l)
  | .note _ s, l => treeOf s l

/-- The surfaces that are decided throughout a cell left out of the recipe, and of the others the polynomials that still
matter. -/
def told (tree : Tree) (sheets : Array (Option Sheet)) : Tree × Array (Option Sheet) :=
  let k : Array Known := sheets.map fun s => (s.map Sheet.known).getD .unknown
  let tree := (tree.cut fun i => match k[i]? with | some (.decided x) => some x | _ => none).lean
  let l := tree.used
  (tree, sheets.mapIdx fun i s => if !l.contains i then none else match k[i]?, s with
    | some (.sheet j flip), some s => match s.polys[j]? with
      | some p => some ⟨.plain, [if flip then p.neg else p]⟩
      | none => some s
    | _, _ => s)

/-- The two parts of a cell halved across its longest side, where `size` is its sizes along the axes, with the polynomials in the
coordinates of each. -/
def halves (size : Rat × Rat × Rat) (sheets : Array (Option Sheet)) : List ((Rat × Rat × Rat) × Array (Option Sheet)) :=
  let (x, y, z) := size
  let a := if x ≥ y && x ≥ z then 0 else if y ≥ z then 1 else 2
  let size := if a = 0 then (x / 2, y, z) else if a = 1 then (x, y / 2, z) else (x, y, z / 2)
  let half := one / 2
  [half, -half].map fun m => (size, sheets.map fun s => s.map (·.moved a m half))

/-- The point at the coordinates of the cell that is the box `b`. -/
def across (b : Box) : V3 (Cube Iv) :=
  let axis := fun (a : Nat) (lo hi : Rat) => Cube.coord a ((lo + hi) / 2) ((hi - lo) / 2)
  ⟨axis 0 b.lo.1 b.hi.1, axis 1 b.lo.2.1 b.hi.2.1, axis 2 b.lo.2.2 b.hi.2.2⟩

end Tight

/-- The box made larger by a sixteenth of its size on each side. A surface that only touches a side of a box can be told
apart from one that crosses it only in a larger box. -/
def Box.widened (b : Box) : Box :=
  let less := fun (lo hi : Rat) => lo - (hi - lo) / 16
  let more := fun (lo hi : Rat) => hi + (hi - lo) / 16
  ⟨(less b.lo.1 b.hi.1, less b.lo.2.1 b.hi.2.1, less b.lo.2.2 b.hi.2.2), (more b.lo.1 b.hi.1, more b.lo.2.1 b.hi.2.1, more b.lo.2.2 b.hi.2.2)⟩

/-- Whether the box has a size along each axis. -/
def Box.solid (b : Box) : Bool := b.lo.1 < b.hi.1 && b.lo.2.1 < b.hi.2.1 && b.lo.2.2 < b.hi.2.2

end LeanKernel
