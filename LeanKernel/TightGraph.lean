import LeanKernel.TightPoly

/-!
# Surfaces as graphs over a face of a cell

In this file we compute the volume below several graphs `w = q u v` over a square, and the graph that a surface is in a cell.
A graph is a polynomial with whole numbers as coefficients and a bound of how far the surface is from it.

Floating point proposes the graph, by Newton's method on power series, and nothing rests on it. With `P` the surface's
polynomial, `ρ` a bound of `|P (u, v, q u v)|` over the cell and `m` a lower bound of the slope of `P` along `w`, the surface is
within `ρ / m` of `q`; both bounds are computed in whole numbers. Long sums of products are taken in machine integers that
hold them exactly.

## Main definitions

* `LeanKernel.Tight.Two`: a polynomial in two variables, or in one.
* `LeanKernel.Tight.Two.positive`: bounds of the integral of the positive part of a polynomial over a square.
* `LeanKernel.Tight.least`: bounds of the integral of the least of several polynomials over a square.
* `LeanKernel.Tight.graph`: a surface in a cell as a graph over a face, with a bound of its error.

## Tags

volume, Taylor polynomial, implicit function, enclosure
-/

namespace LeanKernel
namespace Tight

/-- Half as many bits as a number of a graph has, so that such a number is two short ones, of which products are summed in one
register. -/
def half : Nat := 27

/-- Numbers of a graph over a face of a cell are integer multiples of `2⁻ᵇ`, with this `b`. -/
def fine : Nat := 2 * half

/-- The number one, in these multiples. -/
def unit : Int := 2 ^ fine

/-- A product of two such numbers as one, rounded down. -/
@[inline] def shrunk (x : Int) : Int := x >>> fine

/-- `x / 2ᵇ` in floating point, for a number below 512 and to 54 binary places. It goes by way of a machine integer, which is
much quicker than `Float.ofInt`. Nothing rests on it. -/
@[inline] def rough (b : Nat) (x : Int) : Float := (x >>> (b - 54)).toInt64.toFloat * place
where
  /-- One unit of the last place. -/
  place : Float := 1 / 18014398509481984

/-- A number that a machine word holds, in floating point. -/
@[inline] def few (n : Nat) : Float := n.toUInt64.toFloat

/-- How much of the gap between two bounds comes from changes along each of two variables. It only says where to cut. -/
abbrev Blame := Float × Float

/-! ### Polynomials in two variables -/

/-- The degree to which a graph is approximated. The sums of machine integers in `Two.conv` need it to be below 22. -/
def order : Nat := 8

/-- A polynomial in two variables that run from -1 to 1. With the numbers `n` and `w`, which are given to each function, it has the
coefficients of `uⁱ vʲ` for `i + j < n` and `j < w`, at `i w + j`. So it is one of total degree below `n` for `w = n`, and one of `u`
alone for `w = 1`. It stands for any function that it is within `off` of. -/
structure Two where
  c : Array Int
  off : Int
deriving Inhabited, Repr

namespace Two

/-- The coefficient of `uⁱ vʲ`. -/
@[inline] def at_ (w : Nat) (p : Two) (i j : Nat) : Int := p.c[i * w + j]!

/-- The coefficients `f i j`. -/
@[inline] def build (n w : Nat) (f : Nat → Nat → Int) : Array Int :=
  Array.ofFn (n := n * w) fun x => if x.val / w + x.val % w < n then f (x.val / w) (x.val % w) else 0

/-- The sum of `f i j` over the places of all coefficients. -/
@[inline] def total (n w : Nat) (f : Nat → Nat → Int) : Int :=
  plus (fun i => plus (fun j => if i + j < n then f i j else 0) w 0) n 0

/-- A bound of the size of the function. -/
def norm (n w : Nat) (p : Two) : Int := p.off + total n w fun i j => size (p.at_ w i j)

def add (n w : Nat) (p q : Two) : Two := ⟨build n w fun i j => p.at_ w i j + q.at_ w i j, p.off + q.off⟩
def sub (n w : Nat) (p q : Two) : Two := ⟨build n w fun i j => p.at_ w i j - q.at_ w i j, p.off + q.off⟩
def const (n w : Nat) (x : Int) : Two := ⟨build n w fun i j => if i + j = 0 then x else 0, 0⟩

/-- `(a 4ʰ + b 2ʰ + c) / 4ʰ` rounded down, for `h = half`. -/
@[inline] def joined (a b c : Int64) : Int := (a + (b + c >>> half.toInt64) >>> half.toInt64).toInt

/-- The coefficient of `uⁱ vʲ` in a product, rounded down, from the high and the low halves `a` and `a'` of the coefficients of one
polynomial and those of the other. What is added are the products for `uʳ vˢ` with `r` from the first number down and `s` below the
second, and after these with `s` up to `j`, to `x`, `y` and `z`. The sums are of machine integers. They hold the sums if the sizes of the
coefficients of each polynomial add up to at most `2ᶠ⁺³`, for `f = fine`, and if there are at most 512 products, as each product of two
low halves can be nearly `2ᶠ`. -/
def conv (a a' b b' : Array Int) (w i j : Nat) : Nat → Nat → Int64 → Int64 → Int64 → Int
  | 0, 0, x, y, z => joined x y z
  | r + 1, 0, x, y, z => conv a a' b b' w i j r (j + 1) x y z
  | r, s + 1, x, y, z =>
    let k := r * w + s; let l := (i - r) * w + (j - s)
    let h := (a[k]!).toInt64; let h' := (a'[k]!).toInt64; let m := (b[l]!).toInt64; let m' := (b'[l]!).toInt64
    conv a a' b b' w i j r s (x + h * m) (y + (h * m' + h' * m)) (z + h' * m')

/-- The coefficients of the product. -/
def products (n w : Nat) (p q : Array Int) : Array Int :=
  -- Each half is short enough to be kept without an allocation.
  let a := p.map fun (x : Int) => (x >>> half : Int); let a' := p.map fun (x : Int) => (x % 2 ^ half : Int)
  let b := q.map fun (x : Int) => (x >>> half : Int); let b' := q.map fun (x : Int) => (x % 2 ^ half : Int)
  build n w fun i j => conv a a' b b' w i j i (j + 1) 0 0 0

/-- The sizes of the coefficients of each degree, added up. -/
def norms (n w : Nat) (p : Two) : Array Int := Array.ofFn (n := n) fun t => plus (fun j => size (p.at_ w (t.val - j) j)) (min w (t.val + 1)) 0

/-- The sum of `f t` times the sum of `g s` for `s` below `t`, for `t` below the number, and the sum of `g t`. -/
@[specialize] def spill (f g : Nat → Int) : Nat → Int × Int
  | 0 => (0, 0)
  | t + 1 => let (a, b) := spill f g t; (a + f t * b, b + g t)

/-- The product, with its terms of too high a degree counted into the error. -/
def mul (n w : Nat) (p q : Two) : Two :=
  let ps := norms n w p; let qs := norms n w q
  let pn := plus (fun t => ps[t]!) n 0; let qn := plus (fun t => qs[t]!) n 0
  -- Coefficients too large for machine integers don't come up where a graph is of use, and are only bounded.
  if max pn qn > 8 * unit then ⟨build n w fun _ _ => 0, over2 ((pn + p.off) * (qn + q.off)) fine⟩ else
    -- A term of degree `t` in `p` goes above the highest degree with those of degree `n - t` and more in `q`.
    let rest := (spill (fun t => ps[t]!) (fun t => qs[n - 1 - t]!) n).1
    ⟨products n w p.c q.c, over2 (rest + pn * q.off + qn * p.off + p.off * q.off) fine + (n * w : Nat)⟩

/-- `y qᵐ + c (m - 1) qᵐ⁻¹ + … + c 0`, by Horner's rule. -/
def horner (n w : Nat) (q : Two) (c : Nat → Two) : Nat → Two → Two
  | 0, y => y
  | m + 1, y => horner n w q c m (add n w (mul n w y q) (c m))

@[inline] def even (i j : Nat) : Bool := i % 2 == 0 && j % 2 == 0

/-- Bounds of the function. -/
def range (n w : Nat) (p : Two) : Int × Int :=
  let c := p.at_ w 0 0
  (c - p.off + total n w fun i j => let x := p.at_ w i j; if i + j = 0 then 0 else if x < 0 then x else if even i j then 0 else -x,
   c + p.off + total n w fun i j => let x := p.at_ w i j; if i + j = 0 then 0 else if x > 0 then x else if even i j then 0 else -x)

/-- Bounds of the integral over the square, for `w = n`. -/
def integral (n : Nat) (p : Two) : Int × Int :=
  (-4 * p.off + total n n fun i j => if even i j then 4 * p.at_ n i j / (((i + 1) * (j + 1) : Nat) : Int) else 0,
   4 * p.off + total n n fun i j => if even i j then 4 * p.at_ n i j / (((i + 1) * (j + 1) : Nat) : Int) + 1 else 0)

/-- The polynomial with its two variables exchanged, for `w = n`. -/
def turned (n : Nat) (p : Two) : Two := ⟨build n n fun i j => p.at_ n j i, p.off⟩

end Two

/-! ### The same in floating point, to propose a graph -/

namespace Guess
/-- How many coefficients a polynomial of total degree at most `d` has. They are in the order of the degree here: that of `uⁱ vʲ` is at
`(i + j) (i + j + 1) / 2 + j`. -/
@[inline] def count (d : Nat) : Nat := (d + 1) * (d + 2) / 2

/-- The polynomial zero. -/
def zero (d : Nat) : FloatArray := ⟨Array.replicate (count d) 0⟩

def mul (d : Nat) (p q : FloatArray) : FloatArray := Id.run do
  let mut c := zero d
  let mut x := 0
  for t in [0:d + 1] do
    for j in [0:t + 1] do
      let a := p.get! x
      x := x + 1
      if a != 0 then
        for t' in [0:d + 1 - t] do
          let from_ := t' * (t' + 1) / 2
          let to := (t + t') * (t + t' + 1) / 2 + j
          for j' in [0:t' + 1] do
            c := c.set! (to + j') (c.get! (to + j') + a * q.get! (from_ + j'))
  return c

def addTo (k : Float) (p q : FloatArray) : FloatArray := Id.run do
  let mut q := q
  for i in [0:q.size] do q := q.set! i (q.get! i + k * p.get! i)
  return q

/-- The quotient of two power series. -/
def div (d : Nat) (p q : FloatArray) : FloatArray := Id.run do
  let mut r := p
  let k := 1 / q.get! 0
  let mut x := 0
  for t in [0:d + 1] do
    for j in [0:t + 1] do
      let a := r.get! x * k
      r := r.set! x a
      x := x + 1
      if a != 0 then
        for t' in [1:d + 1 - t] do
          let from_ := t' * (t' + 1) / 2
          let to := (t + t') * (t + t' + 1) / 2 + j
          for j' in [0:t' + 1] do
            r := r.set! (to + j') (r.get! (to + j') - a * q.get! (from_ + j'))
  return r

/-- A number of the cell in floating point. -/
def ofInt (x : Int) : Float := rough fine x

/-- The number one, in the multiples of the bounds. -/
def unitary : Float := 18014398509481984

/-- The nearest multiple of the unit, for a number that is not large. -/
def toInt (x : Float) : Int := (x * unitary).round.toInt64.toInt

/-- The power series in `u` and `v` of the root of `Σ Pₖ wᵏ` near 0, by Newton's method. -/
def root (d : Nat) (ps : Array FloatArray) : Option FloatArray := Id.run do
  let n := ps.size - 1
  let mut w : Float := 0
  for _ in [0:12] do
    let mut f : Float := 0
    let mut g : Float := 0
    for k' in [0:n + 1] do
      g := g * w + f
      f := f * w + (ps[n - k']!).get! 0
    if g == 0 then return none
    w := w - f / g
  if !(w.abs < 8) then return none
  let mut q := (zero d).set! 0 w
  let mut good := 1
  while good ≤ d do
    good := 2 * good
    let mut f := ps[n]!
    let mut g := zero d
    for k' in [1:n + 1] do
      g := addTo 1 f (mul d g q)
      f := addTo 1 ps[n - k']! (mul d f q)
    q := addTo (-1) (div d f g) q
  return some q

/-- A polynomial for floating point, times two to the power `-fine`. -/
def ofTwo (d : Nat) (p : Two) : FloatArray := Id.run do
  let mut out : FloatArray := .emptyWithCapacity (count d)
  for t in [0:d + 1] do for j in [0:t + 1] do out := out.push (ofInt (p.at_ (d + 1) (t - j) j))
  return out

/-- The nearest polynomial with whole coefficients. -/
def toTwo (d : Nat) (r : FloatArray) : Two :=
  ⟨Two.build (d + 1) (d + 1) fun i j => toInt (r.get! ((i + j) * (i + j + 1) / 2 + j)), 0⟩
end Guess

/-! ### Polynomials in one variable -/

namespace Line

/-- `y xᵐ + c (m - 1) xᵐ⁻¹ + … + c 0`, by Horner's rule, with each product rounded down. -/
def value (x : Int) (c : Nat → Int) : Nat → Int → Int
  | 0, y => y
  | m + 1, y => value x c m (shrunk (y * x) + c m)

/-- Bounds of the integral over the numbers from `s` to `t`, which lie from -1 to 1. -/
def between (n : Nat) (p : Two) (s t : Int) : Int × Int :=
  let at_ := fun (x : Int) => shrunk (value x (fun i => p.at_ 1 i 0 / ((i + 1 : Nat) : Int)) n 0 * x)
  let y := at_ t - at_ s
  -- Each step rounds twice, by at most a unit each time.
  let off := 4 * (n : Int) + 4 + 2 * p.off
  (y - off, y + off)

/-- Synthetic division by `u - x`: the coefficients of the quotient, from the powers of `u` from the `m`th down to the first, in front
of those in the list, and the last number `y`. -/
def divided (x : Int) (c : Nat → Int) : Nat → Int → List Int → Int × List Int
  | 0, y, l => (y, l)
  | m + 1, y, l => let y := shrunk (y * x) + c (m + 1); divided x c m y (y :: l)

/-- The numbers from -1 to 1 where the polynomial is at least `level`, from the first of the two to the second, up to an
amount by which the polynomial may be on the other side of `level` where this says otherwise. It is `none` where that isn't
clear. The guess `x` is where it may cross `level`. -/
def atLeast (n : Nat) (p : Two) (level : Int) (x : Option Int) : Option ((Int × Int) × Int) :=
  let (lo, hi) := p.range n 1
  if lo ≥ level then some ((-unit, unit), 0) else if hi ≤ level then some ((unit, unit), 0) else x.bind fun x =>
    let x := max (-unit) (min unit x)
    -- The polynomial less `level` is `(u - x) g u` and a remainder.
    let (y, l) := divided x (p.at_ 1 · 0) (n - 1) 0 [0]
    let (a, b) := (⟨l.toArray, 0⟩ : Two).range n 1
    let off := size (p.at_ 1 0 0 - level + shrunk (y * x)) + p.off + n
    if a ≥ 0 then some ((x, unit), off) else if b ≤ 0 then some ((-unit, x), off) else none
end Line

namespace Guess
/-- The power series in `u` of the root `v` of `Σ aᵢⱼ uⁱ vʲ` near 0. -/
def curve (d : Nat) (p : FloatArray) : Option FloatArray := Id.run do
  let coeff := fun (i j : Nat) => let t := i + j; if t ≤ d then p.get! (t * (t + 1) / 2 + j) else 0
  let mut v : Float := 0
  for _ in [0:12] do
    let mut f : Float := 0
    let mut g : Float := 0
    for k in [0:d + 1] do
      g := g * v + f
      f := f * v + coeff 0 (d - k)
    if g == 0 then return none
    v := v - f / g
  if !(v.abs < 8) then return none
  let mul := fun (p q : FloatArray) => Id.run do
    let mut c : FloatArray := ⟨Array.replicate (d + 1) 0⟩
    for i in [0:d + 1] do
      let a := p.get! i
      if a != 0 then for j in [0:d + 1 - i] do c := c.set! (i + j) (c.get! (i + j) + a * q.get! j)
    return c
  let mut r : FloatArray := (⟨Array.replicate (d + 1) 0⟩ : FloatArray).set! 0 v
  let mut good := 1
  while good ≤ d do
    good := 2 * good
    let mut f : FloatArray := ⟨Array.replicate (d + 1) 0⟩
    let mut g := f
    for k in [0:d + 1] do
      let f' := mul f r
      g := addTo 1 f (mul g r)
      f := f'
      for i in [0:k + 1] do f := f.set! i (f.get! i + coeff i (d - k))
    -- The quotient of the two power series.
    let mut q := f
    for i in [0:d + 1] do
      let a := q.get! i / g.get! 0
      q := q.set! i a
      for j in [1:d + 1 - i] do q := q.set! (i + j) (q.get! (i + j) - a * g.get! j)
    r := addTo (-1) q r
  if r.data.all fun x => x.abs < 16 then return some r else return none

/-- A number from -1 to 1 where the polynomial is `level`, by bisection between two of sixteen places. -/
def cross (p : FloatArray) (level : Float) : Option Int := Id.run do
  let at_ := fun (x : Float) => p.data.foldr (fun a y => y * x + a) 0 - level
  for i in [0:16] do
    let mut a := few i / 8 - 1
    let mut b := a + 0.125
    let up := at_ a < 0
    if up != (at_ b < 0) then
      for _ in [0:52] do
        let m := (a + b) / 2
        if (at_ m < 0) == up then a := m else b := m
      return some (toInt ((a + b) / 2))
  return none
end Guess

namespace Two

/-! ### The positive part of a polynomial in two variables -/

/-- The factor of `vʲ` in `p`, as a polynomial in `u` with room for a degree below `m`. -/
def row (n m : Nat) (p : Two) (j : Nat) : Two := ⟨build m 1 fun i _ => if i + j < n then p.at_ n i j else 0, 0⟩

/-- That of `vʲ⁺¹` in the integral of `p` along `v` from 0. Each division leaves out less than a unit. -/
def raised (n m : Nat) (p : Two) (j : Nat) : Two :=
  ⟨build m 1 fun i _ => if i + j < n then p.at_ n i j / ((j + 1 : Nat) : Int) else 0, (n : Int)⟩

/-- Bounds of the integral of `p` over the points of the square with `v` above the curve `r`, and a bound of how wrong
the curve may be there: `slope` bounds the slope of `p` along `v` and `rest` the size of `p` on the curve. We integrate
along `v` first, from `r u` to 1, or from -1 where `r u` is less, and then the function of `u` that this gives. -/
def above (n m : Nat) (p r : Two) (guess : FloatArray) (rest slope : Int) : Option (Int × Int) :=
  (Line.atLeast m r (-unit) (Guess.cross guess (-1))).bind fun ((x, y), e) =>
  (Line.atLeast m r unit (Guess.cross guess 1)).map fun ((x', y'), e') =>
    -- The integral along `v` from the curve to 1, and along the whole of the square.
    let top : Two := ⟨build m 1 fun i _ => plus (fun j => if i + j < n then p.at_ n i j / ((j + 1 : Nat) : Int) else 0) n 0, (n * n : Nat)⟩
    let part := top.sub m 1 ((horner m 1 r (p.raised n m) n (const m 1 0)).mul m 1 r)
    let all : Two :=
      ⟨build m 1 fun i _ => plus (fun j => if i + j < n && j % 2 == 0 then 2 * (p.at_ n i j / ((j + 1 : Nat) : Int)) else 0) n 0, (2 * n * n : Nat)⟩
    -- All of the square's height counts where the curve is below it, and none where the curve is above it.
    let (s, t) := if x ≥ y then (unit, unit) else (x, y)
    let (s', t') := if x' ≥ y' then (s, t) else if x' ≤ -unit && y' ≥ unit then (s, s) else if y' ≥ unit then (s, max s (min t x'))
      else (min t (max s y'), t)
    let (lo, hi) := Line.between m part s' t'
    let (lo', hi') := Line.between m all (-unit) s
    let (lo'', hi'') := Line.between m all t unit
    let wrong := max e e'
    let ends := over (4 * wrong * (rest + over (slope * wrong) unit)) unit
    (lo + lo' + lo'' - ends, hi + hi' + hi'' + ends)

/-- A bound of the slope of `p` along `v` for `v` up to `reach` in size, without its term in `v`, by Horner's rule from the power `m` of
`v` down, on what the higher ones give. -/
def bends (n : Nat) (p : Two) (reach : Int) : Nat → Int → Int
  | 0, s => s
  | m + 1, s => bends n p reach m (over (s * reach) unit +
      ((m + 1 : Nat) : Int) * plus (fun i => if i + (m + 1) < n && !(i == 0 && m == 0) then size (p.at_ n i (m + 1)) else 0) n 0)

/-- Bounds of the integral of the positive part of `p`, from a guess of the curve where it is zero and bounds `x` and `y` of the
integral of `p`. Where `p` has a slope of one sign along `v`, at least `m` and at most `M` in size, and is at most `ρ` in size
on a curve `v = r u`, its sign is that of `v - r u`, or the opposite, but within `ρ / m` of the curve, and there it is at
most `ρ + M ρ / m` in size. If there are none, the answer is whether the slope is of one sign. -/
def beside (n : Nat) (p : Two) (x y : Int) (guess : FloatArray) : Except Bool (Int × Int) :=
  let m := 2 * n - 1
  let r : Two := ⟨build m 1 fun i _ => if i < n then Guess.toInt (guess.get! i) else 0, 0⟩
  let c := p.at_ n 0 1
  let less := bends n p (max unit (r.norm m 1)) (n - 1) 0
  let slope := size c - less
  if slope ≤ 0 then .error false else
    -- What is left on the curve.
    let rest := (horner m 1 r (p.row n m) n (const m 1 0)).norm m 1
    let steepest := size c + less
    match p.above n m r guess rest steepest with
    | none => .error true
    | some (a, b) =>
      let (a, b) := if c > 0 then (a, b) else (x - b, y - a)
      let e := over (4 * rest * (rest + over (steepest * rest) slope)) slope + 4 * p.off
      .ok (a - e, b + e)

/-- Bounds of the integral of the positive part, by the first guesses that make a difference, and how the gap is shared out between
the variables. -/
def nearer (n : Nat) (p : Two) (x y : Int) : List FloatArray → (Int × Int) × Blame → (Int × Int) × Blame
  | [], a => a
  | g :: l, ((lo, hi), by_) =>
    match beside n p x y g with
    | .error fair => nearer n p x y l ((lo, hi), if fair then by_ else (1, 1))
    | .ok (a, b) =>
      let (lo', hi') := (max lo a, min hi b)
      let by_ := if hi' - lo' < (hi - lo) / 2 then (1, 0) else by_
      if hi' - lo' ≤ 2 ^ (fine / 3) then ((lo', hi'), by_) else nearer n p x y l ((lo', hi'), by_)

/-- Guesses of the curve where `p` is zero: by a power series, and the line that its linear terms give. -/
def curves (d : Nat) (p : Two) : List FloatArray :=
  let c := p.at_ (d + 1) 0 1
  if c = 0 then [] else
    let line : FloatArray := (⟨Array.replicate (d + 1) 0⟩ : FloatArray).set! 0 (Guess.ofInt (-(p.at_ (d + 1) 0 0) * unit / c))
      |>.set! 1 (Guess.ofInt (-(p.at_ (d + 1) 1 0) * unit / c))
    ((Guess.curve d (Guess.ofTwo d p)).toList ++ [line]).filter fun g => (g.get! 0).abs < 8

/-- Bounds of the integral of the positive part of `p`, of total degree at most `d`, and how much of the gap between them comes from
changes along each variable. -/
def positive (d : Nat) (p : Two) : (Int × Int) × Blame :=
  let n := d + 1
  let (lo, hi) := p.range n n
  if hi ≤ 0 then ((0, 0), (0, 0)) else if lo ≥ 0 then (p.integral n, (0, 0)) else
    let turn := size (p.at_ n 1 0) > size (p.at_ n 0 1)
    let p := if turn then p.turned n else p
    let (x, y) := p.integral n
    let ((lo, hi), (eu, ev)) := nearer n p x y (curves d p) ((max 0 x, 4 * hi), (1, 0))
    let gap := rough fine (hi - lo) / (eu + ev)
    ((lo, hi), if turn then (gap * ev, gap * eu) else (gap * eu, gap * ev))
end Two

/-! ### A surface as a graph -/

/-- The factor of the `k`th power of the coordinate along the axis `a` in `p`, as a polynomial in the other two in their order. Terms
of degree `n` and more are counted into the error. -/
def Poly.along (n : Nat) (p : Poly) (a k : Nat) : Two :=
  let c := fun (i j : Nat) => if a = 0 then p.at_ k i j else if a = 1 then p.at_ i k j else p.at_ i j k
  ⟨Two.build n n fun i j => if i ≤ p.n && j ≤ p.n && k ≤ p.n then c i j >>> (bits - fine) else 0,
   if k ≤ p.n then plus (fun i => plus (fun j =>
      if c i j = 0 then 0 else if i + j < n then 1 else over2 (size (c i j)) (bits - fine)) (p.n + 1) 0) (p.n + 1) 0 else 0⟩

/-- A surface in a cell: it is within `off` of the graph of `q`, and the inside of it is below the graph, or above it if
`above`. -/
structure Graph where
  q : Two
  off : Int
  above : Bool
  /-- How much of the error comes from changes along each variable. -/
  by_ : Blame
deriving Inhabited

/-- Bounds of `1 + x + … + xᵐ` for `x` up to `reach`, and of the sum of `norm k` times `1 + x + … + xᵏ⁻¹` for `k` from 2 to `m + 1`. -/
def powers (norm : Nat → Int) (reach : Int) : Nat → Int × Int
  | 0 => (unit, 0)
  | m + 1 =>
    let (x, s) := powers norm reach m
    let x := unit + over (x * reach) unit
    (x, s + over (norm (m + 2) * x) unit)

/-- How much of the error of a graph comes from changes along each variable, by what is left of the surface's polynomial on it. What
was cut off is counted with the direction in which the graph's highest terms are larger. Nothing rests on it. -/
def blamed (d : Nat) (f : Two) (r : FloatArray) (slope : Int) : Blame := Id.run do
  let mut eu : Float := 0
  let mut ev : Float := 0
  for t in [1:d + 1] do
    for j in [0:t + 1] do
      let x := rough fine (size (f.at_ (d + 1) (t - j) j)) / few t
      eu := eu + x * few (t - j)
      ev := ev + x * few j
  let mut hu : Float := 0
  let mut hv : Float := 0
  let mut at_ := (d - 1) * d / 2
  for t in [d - 1:d + 1] do
    for j in [0:t + 1] do
      let x := (r.get! at_).abs
      at_ := at_ + 1
      hu := hu + x * few (t - j)
      hv := hv + x * few j
  let tail := rough fine f.off / (if hu + hv > 0 then hu + hv else 1)
  let k := 4 / rough fine slope
  return (k * (eu + tail * hu), k * (ev + tail * hv))

/-- The surface of `p` as the graph of `q` along the axis `a`, if its slope along that axis has one sign, with what is left of `p` on
the graph and a lower bound of the slope. -/
def graphed (n : Nat) (p : Poly) (a : Nat) (q : Two) : Option (Int × Bool × Two × Int) :=
  let f := Two.horner n n q (p.along n a) (p.n + 1) (.const n n 0)
  -- The slope of `p` between a height `w` in the cell and the graph's height `q`, for all of them: the sum of the coefficient
  -- of the `k`th power times `wᵏ⁻¹ + wᵏ⁻² q + … + qᵏ⁻¹`.
  let (low, high) := q.range n n
  let p1 := p.along n a 1
  let mid := p1.at_ n 0 0
  let less := p1.norm n n - size mid + (powers (fun k => (p.along n a k).norm n n) (max (size low) (size high)) (p.n - 1)).2
  let slope := size mid - less
  if slope ≤ 0 then none else
    -- On each side of the graph the sign can be wrong as far as what is left and what `p` is off may go.
    some (over ((f.norm n n + 2 * over2 p.off (bits - fine)) * unit) slope, mid < 0, f, slope)

/-- The function that `p` stands for, as a graph along the axis `a`, where its slope along that axis has one sign. -/
def graph (d : Nat) (p : Poly) (a : Nat) : Option Graph :=
  (Guess.root d ((Array.range (p.n + 1)).map fun k => Guess.ofTwo d (p.along (d + 1) a k))).bind fun r =>
    if r.data.all fun x => x.abs < 16 then
      let q := Guess.toTwo d r
      (graphed (d + 1) p a q).map fun (off, above, f, slope) => ⟨q, off, above, blamed d f r slope⟩
    else none

/-- Bounds of the integral of the least of the polynomials of `l`, with what causes the gap. -/
def least (d : Nat) (l : List Two) : (Int × Int) × Blame :=
  match l with
  | [] => ((0, 0), (0, 0))
  | first :: _ =>
    let n := d + 1
    -- We take the one that is least in the middle, and leave out those it is nowhere above.
    let p := l.foldl (fun p q => if q.at_ n 0 0 < p.at_ n 0 0 then q else p) first
    let (lo, hi) := p.integral n
    let parts := l.map fun q => let r := p.sub n n q; (r, r.positive d)
    let sum := (parts.map (·.2.1.2)).sum
    let most := (parts.map (·.2.1.1)).foldl max 0
    -- How much the differences change along each variable, to first order, for those that matter. Where several are least in turn, the
    -- sum of the positive parts is more than the largest of them.
    let (hu, hv) := parts.foldl (fun (hu, hv) (r, ((_, y), _)) =>
      if y > 0 then (hu + rough fine (size (r.at_ n 1 0)), hv + rough fine (size (r.at_ n 0 1))) else (hu, hv)) ((0 : Float), (0 : Float))
    let gap := rough fine ((parts.map (·.2.1.1)).sum - most) / (if hu + hv > 0 then hu + hv else 1)
    let (eu, ev) := parts.foldl (fun (eu, ev) (_, (_, (u, v))) => (eu + u, ev + v)) (gap * hu, gap * hv)
    ((lo - sum, hi - most), (eu, ev))

end Tight
end LeanKernel
