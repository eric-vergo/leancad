import LeanKernel.Tight
import LeanKernel.Patch

/-!
# Short polynomials in three variables

In this file we define polynomials in three variables, each from -1 to 1, that are cut off at a total degree, with a
bound of what was cut off and rounded. They are the coordinates of a point in a cell whose sides are curved, and what
the surfaces of a recipe are worked out over there (`Tight.Surf.parts`). A cell cut in two is worked out anew, so the
bound falls quickly with the size of a cell.

## Main definitions

* `LeanKernel.Short`: such a polynomial.
* `LeanKernel.Short.poly`: the same as a polynomial of `Tight`.
* `LeanKernel.Short.sheet`: the polynomials that tell the side of a surface.
* `LeanKernel.Short.integral`: bounds on the integral over the cell, and `LeanKernel.Short.below?` over the part of it
  to one side of a surface.

## Tags

polynomial, Taylor model, enclosure, cell
-/

namespace LeanKernel

/-- A polynomial in three variables with whole coefficients, in multiples of `2⁻ᵇ` for `b` of `Tight.bits`, in the order
of `Short.powers`. It is within `off` of a function everywhere in a cell. -/
structure Short where
  c : Array Int
  off : Int
deriving Inhabited

namespace Short
open Tight (size bits over2)

/-- Terms of a greater total degree are cut off. -/
def degree : Nat := 4

/-- The powers of the three variables in each term, by total degree. -/
def powers : Array (Nat × Nat × Nat) :=
  (Array.range (degree + 1)).flatMap fun t => (Array.range (t + 1)).flatMap fun i =>
    (Array.range (t - i + 1)).map fun j => (i, j, t - i - j)

/-- The place of the term `xⁱ yʲ zᵏ`. -/
def at_ (i j k : Nat) : Nat := (powers.findIdx? (· == (i, j, k))).getD 0

/-- For each term, the terms that it can be multiplied by, and where the product goes. -/
def rows : Array (Array (Nat × Nat)) := powers.map fun (i, j, k) =>
  (Array.range powers.size).filterMap fun b =>
    let (i', j', k') := powers[b]!
    if i + j + k + i' + j' + k' ≤ degree then some (b, at_ (i + i') (j + j') (k + k')) else none

/-- The sum of the sizes of the coefficients of each total degree. -/
def norms (p : Short) : Array Int := Id.run do
  let mut out := Array.replicate (degree + 1) 0
  for a in [0:p.c.size] do
    let (i, j, k) := powers[a]!
    out := out.modify (i + j + k) (· + size p.c[a]!)
  return out

/-- The most that the function is in size. -/
def norm (p : Short) : Int := p.c.foldl (fun s x => s + size x) p.off

def add (p q : Short) : Short := ⟨p.c.zipWith (· + ·) q.c, p.off + q.off⟩
def sub (p q : Short) : Short := ⟨p.c.zipWith (· - ·) q.c, p.off + q.off⟩

/-- The product. What is cut off goes into the bound, with a unit for each coefficient that is rounded. -/
def mul (p q : Short) : Short := Id.run do
  let mut c : Array Int := Array.replicate powers.size 0
  for a in [0:p.c.size] do
    let x := p.c[a]!
    if x != 0 then
      for (b, to) in rows[a]! do
        let y := q.c[b]!
        if y != 0 then c := c.modify to (· + x * y)
  let ps := p.norms; let qs := q.norms
  let mut off := ps.foldl (· + ·) 0 * q.off + qs.foldl (· + ·) 0 * p.off + p.off * q.off
  for d in [1:degree + 1] do
    for e in [degree + 1 - d:degree + 1] do off := off + ps[d]! * qs[e]!
  return ⟨c.map fun (x : Int) => x >>> bits, over2 off bits + powers.size⟩

/-- The constant between two multiples. -/
def const (lo hi : Int) : Short := ⟨(Array.replicate powers.size 0).set! 0 lo, hi - lo⟩

/-- The constant in an enclosure. -/
def ofIv (x : Iv) : Short := const (x.lo * Tight.one).floor (x.hi * Tight.one).ceil

instance : Arith Short where
  add := add
  sub := sub
  mul := mul
  of x := ofIv (Iv.ofSurd x (2 * bits))

/-- A polynomial in the variable `a` alone, from its coefficients. Those of a degree that is cut off go into the bound. -/
def along (a : Nat) (l : Array Int) (off : Int) : Short := Id.run do
  let mut c : Array Int := Array.replicate powers.size 0
  let mut off := off
  for t in [0:l.size] do
    if t ≤ degree then
      c := c.set! (if a == 0 then at_ t 0 0 else if a == 1 then at_ 0 t 0 else at_ 0 0 t) l[t]!
    else off := off + size l[t]!
  return ⟨c, off⟩

/-- `p` times `2ᵏ`. -/
def shifted (p : Short) (k : Int) : Short :=
  if k ≥ 0 then ⟨p.c.map fun (x : Int) => x <<< k.toNat, p.off <<< k.toNat⟩
  else ⟨p.c.map fun (x : Int) => x >>> (-k).toNat, over2 p.off (-k).toNat + powers.size⟩

/-- Bounds of the integral over the cell, whose volume is 8. -/
def integral (p : Short) : Int × Int := Id.run do
  let mut lo := -8 * p.off
  let mut hi := 8 * p.off
  for a in [0:p.c.size] do
    let (i, j, k) := powers[a]!
    if i % 2 == 0 && j % 2 == 0 && k % 2 == 0 then
      let x := 8 * p.c[a]!
      let d : Int := ((i + 1) * (j + 1) * (k + 1) : Nat)
      lo := lo + x / d
      hi := hi - -x / d
  return (lo, hi)

/-- The same as a polynomial of `Tight`. -/
def whole (p : Short) : Tight.Poly := Id.run do
  let mut n := 0
  for a in [0:p.c.size] do
    let (i, j, k) := powers[a]!
    if p.c[a]! != 0 then n := max n (max i (max j k))
  let mut out : Array Int := Array.replicate ((n + 1) * (n + 1) * (n + 1)) 0
  for a in [0:p.c.size] do
    let x := p.c[a]!
    if x != 0 then
      let (i, j, k) := powers[a]!
      out := out.set! ((i * (n + 1) + j) * (n + 1) + k) x
  return ⟨⟨n, out⟩, p.off⟩

/-- The function times a power of two that makes its largest coefficient about one, as a polynomial of `Tight`. -/
def poly (p : Short) : Tight.Poly :=
  let top := p.c.foldl (fun s x => max s (size x)) 0
  (if top == 0 then p else p.shifted ((bits : Int) - top.toNat.log2)).whole

/-- The polynomials that tell the side of the surface `s`, at a point `p` whose coordinates are polynomials in those of a
cell. -/
def sheet (s : Surf) (p : V3 Short) : Tight.Sheet := let (k, l) := Tight.Surf.parts s p; ⟨k, l.map poly⟩

open Tight (Two) in
/-- Bounds of the integral of `j` over the part of the cell where `p` is not positive, where that part is all below, or all
above, a graph along one axis that stays in the cell; and the axis along which the graph is followed worst. -/
def below? (j : Short) (p : Tight.Poly) : Option ((Int × Int) × Nat) := do
  let d := Tight.order
  let n := d + 1
  -- The axis along which the function changes most evenly.
  let even : Nat → Int := fun a => let (mid, u, v, w) := p.slope a; size mid - (u + v + w)
  let a := if even 0 ≥ even 1 && even 0 ≥ even 2 then 0 else if even 1 ≥ even 2 then 1 else 2
  if even a ≤ 0 then none else
  let g ← Tight.graph d p a
  let (lo, hi) := g.q.range n n
  if lo - g.off < -Tight.unit || hi + g.off > Tight.unit then none else
  -- The integral along the axis from -1 to the graph is a sum of powers of the graph's height, less the same at -1.
  let w := j.whole
  let shares := (Array.range (w.n + 1)).map fun k => let q := w.along n a k; (⟨q.c.map fun (x : Int) => x / (k + 1 : Nat), q.off + q.c.size⟩ : Two)
  let zero := Two.const n n 0
  let least := shares.zipIdx.foldl (fun s (q, k) => if k % 2 == 0 then .sub n n s q else .add n n s q) zero
  let sum := Two.mul n n (shares.foldr (fun q s => .add n n (.mul n n s g.q) q) zero) g.q
  let (x, y) := (Two.sub n n sum least).integral n
  -- Between the surface and the graph there is at most `off` of the height, over a face of area 4.
  let off := 4 * (Tight.over (g.off * (Tight.over2 j.norm (bits - Tight.fine) + 1)) Tight.unit)
  let up := bits - Tight.fine
  let (x, y) := ((x - off) <<< up, (y + off) <<< up)
  let (u, v) := j.integral
  let (b, c) := if a == 0 then (1, 2) else if a == 1 then (0, 2) else (0, 1)
  return (if g.above then (u - y, v - x) else (x, y), if g.by_.1 ≥ g.by_.2 then b else c)

end Short
end LeanKernel
