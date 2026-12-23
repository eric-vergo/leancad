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

* `LeanKernel.Tight.Two`: a polynomial in two variables, `LeanKernel.Tight.Line` one in one variable.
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

/-! ### Polynomials in two variables -/

/-- The degree to which a graph is approximated. The sums of machine integers in `Two.products` need it to be at most 43. -/
def order : Nat := 8

/-- How many coefficients a polynomial in two variables of total degree at most `d` has. -/
@[inline] def count (d : Nat) : Nat := (d + 1) * (d + 2) / 2

/-- A polynomial in two variables of total degree at most `d`, with the coefficient of `uⁱ vʲ` at `(i + j) (i + j + 1) / 2 + j`,
which is within `off` of a function where the variables run from -1 to 1. -/
structure Two where
  c : Array Int
  off : Int
deriving Inhabited

namespace Two

/-- The sizes of the coefficients of each degree, added up. -/
def norms (d : Nat) (p : Two) : Array Int := Id.run do
  let mut out : Array Int := Array.replicate (d + 1) 0
  let mut at_ := 0
  for t in [0:d + 1] do
    let mut s : Int := 0
    for _ in [0:t + 1] do
      s := s + size p.c[at_]!
      at_ := at_ + 1
    out := out.set! t s
  return out

def norm (p : Two) : Int := p.c.foldl (fun s x => s + size x) p.off

def add (p q : Two) : Two := ⟨p.c.zipWith (· + ·) q.c, p.off + q.off⟩
def sub (p q : Two) : Two := ⟨p.c.zipWith (· - ·) q.c, p.off + q.off⟩
def const (d : Nat) (x : Int) : Two := ⟨(Array.replicate (count d) 0).set! 0 x, 0⟩

/-- The high and the low halves of numbers, each short enough to be kept without an allocation. -/
def halves (a : Array Int) : Array Int × Array Int :=
  let high := a.map fun (x : Int) => (x >>> half : Int)
  (high, a.zipWith (fun (x h : Int) => (x - h <<< half : Int)) high)

/-- `(a 4ʰ + b 2ʰ + c) / 4ʰ` rounded down, for `h = half`. -/
@[inline] def joined (a b c : Int64) : Int := (a + (b + c >>> half.toInt64) >>> half.toInt64).toInt

/-- The coefficients of the product, in the order of those of the polynomials, up to degree `d`. The sums are of machine
integers. They hold the sums if the sizes of the coefficients of each polynomial add up to at most `2ᶠ⁺³`, for `f = fine`, and if
no coefficient is a sum of 512 products or more, as each product of two low halves can be nearly `2ᶠ`. The coefficient of `uⁱ vʲ`
is a sum of `(i + 1) (j + 1)` products, so this holds for `d ≤ 43`. -/
def products (d : Nat) (p q : Array Int) : Array Int :=
  let (a, a') := halves p; let (b, b') := halves q
  go a a' b b' 0 0 (Array.mkEmpty (count d)) (2 * count d)
where
  go (a a' b b' : Array Int) (t j : Nat) (c : Array Int) : Nat → Array Int
    | 0 => c
    | n + 1 =>
      if t > d then c else if j > t then go a a' b b' (t + 1) 0 c n
      else go a a' b b' t (j + 1) (c.push (sum a a' b b' t j 0 0 0 0 0 (2 * count d))) n
  /-- The products of the coefficients of degree `t'` and more in the first polynomial that count for `uⁱ vʲ` with `i + j = t`. -/
  sum (a a' b b' : Array Int) (t j t' j' : Nat) (x y z : Int64) : Nat → Int
    | 0 => joined x y z
    | n + 1 =>
      if t' > t then joined x y z
      else if j' > j || j' > t' then sum a a' b b' t j (t' + 1) (j - (t - (t' + 1))) x y z n
      else
        let k := t' * (t' + 1) / 2 + j'; let l := (t - t') * (t - t' + 1) / 2 + (j - j')
        let (h, h') := ((a[k]!).toInt64, (a'[k]!).toInt64); let (m, m') := ((b[l]!).toInt64, (b'[l]!).toInt64)
        sum a a' b b' t j t' (j' + 1) (x + h * m) (y + h * m' + h' * m) (z + h' * m') n

/-- The product, with its terms of degree above `d` counted into the error. -/
def mul (d : Nat) (p q : Two) : Two := Id.run do
  let ps := norms d p; let qs := norms d q
  let pn := ps.foldl (· + ·) 0; let qn := qs.foldl (· + ·) 0
  -- Coefficients too large for machine integers don't come up where a graph is of use, and are only bounded.
  if max pn qn > 8 * unit then return ⟨Array.replicate (count d) 0, over2 ((pn + p.off) * (qn + q.off)) fine⟩
  let mut rest : Int := 0
  let mut tail : Int := 0
  -- `tail` is the sizes of `q` in the degrees above `d - t`.
  for t in [0:d + 1] do
    rest := rest + ps[t]! * tail
    tail := tail + qs[d - t]!
  let off := over2 (rest + pn * q.off + qn * p.off + p.off * q.off) fine
  return ⟨products d p.c q.c, off + count d⟩

/-- Bounds of the function where the variables run from -1 to 1. -/
def range (d : Nat) (p : Two) : Int × Int := Id.run do
  let mut lo := p.c[0]! - p.off
  let mut hi := p.c[0]! + p.off
  let mut at_ := 1
  for t in [1:d + 1] do
    for j in [0:t + 1] do
      let x := p.c[at_]!
      at_ := at_ + 1
      if x != 0 then
        if x < 0 || !(t % 2 == 0 && j % 2 == 0) then lo := lo - size x
        if x > 0 || !(t % 2 == 0 && j % 2 == 0) then hi := hi + size x
  return (lo, hi)

/-- Bounds of the integral where the variables run from -1 to 1. -/
def integral (d : Nat) (p : Two) : Int × Int := Id.run do
  let mut lo := -4 * p.off
  let mut hi := 4 * p.off
  let mut at_ := 0
  for t in [0:d + 1] do
    for j in [0:t + 1] do
      let x := p.c[at_]!
      at_ := at_ + 1
      if x != 0 && t % 2 == 0 && j % 2 == 0 then
        let y := 4 * x / (((t - j + 1) * (j + 1) : Nat) : Int)
        lo := lo + y
        hi := hi + y + 1
  return (lo, hi)

/-- The polynomial with its two variables exchanged. -/
def turned (d : Nat) (p : Two) : Two := Id.run do
  let mut c := p.c
  for t in [1:d + 1] do
    for j in [0:t + 1] do c := c.set! (t * (t + 1) / 2 + j) p.c[t * (t + 1) / 2 + t - j]!
  return { p with c }

end Two

/-! ### The same in floating point, to propose a graph -/

namespace Guess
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
def ofInt (x : Int) : Float := Float.ofInt x / unitary
where unitary : Float := Float.ofInt unit

/-- The nearest multiple of the unit, for a number that is not large. -/
def toInt (x : Float) : Int := (x * ofInt.unitary).round.toInt64.toInt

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
end Guess

/-! ### Polynomials in one variable, and the positive part of a polynomial in two -/

/-- A polynomial in one variable of degree at most `2 d`, which is within `off` of a function from -1 to 1. -/
structure Line where
  c : Array Int
  off : Int
deriving Inhabited

namespace Line
def norm (p : Line) : Int := p.c.foldl (fun s x => s + size x) p.off
def add (p q : Line) : Line := ⟨p.c.zipWith (· + ·) q.c, p.off + q.off⟩

/-- The coefficients of the product up to that of `uⁿ⁻¹`, as `Two.products`, for `n` below 512. -/
def products (n : Nat) (p q : Array Int) : Array Int :=
  let (a, a') := Two.halves p; let (b, b') := Two.halves q
  go a a' b b' 0 (Array.mkEmpty n) n
where
  go (a a' b b' : Array Int) (i : Nat) (c : Array Int) : Nat → Array Int
    | 0 => c
    | m + 1 => go a a' b b' (i + 1) (c.push (sum a a' b b' i 0 0 0 0 (i + 1))) m
  sum (a a' b b' : Array Int) (i j : Nat) (x y z : Int64) : Nat → Int
    | 0 => Two.joined x y z
    | m + 1 =>
      let (h, h') := ((a[j]!).toInt64, (a'[j]!).toInt64); let (k, k') := ((b[i - j]!).toInt64, (b'[i - j]!).toInt64)
      sum a a' b b' i (j + 1) (x + h * k) (y + h * k' + h' * k) (z + h' * k') m

/-- The product, with its terms of degree above that of `p` counted into the error. -/
def mul (p q : Line) : Line := Id.run do
  let n := p.c.size
  let pn := p.norm; let qn := q.norm
  if max pn qn > 8 * unit then return ⟨Array.replicate n 0, over2 (pn * qn) fine⟩
  let mut rest : Int := 0
  let mut tail : Int := 0
  -- `tail` is the sizes of the coefficients of `q` that take that of `uᵗ` in `p` above the degree kept.
  for t in [0:n] do
    rest := rest + size p.c[t]! * tail
    tail := tail + size q.c[n - 1 - t]!
  return ⟨products n p.c q.c, over2 (rest + pn * q.off + qn * p.off) fine + n⟩

def range (p : Line) : Int × Int := Id.run do
  let mut lo := p.c[0]! - p.off
  let mut hi := p.c[0]! + p.off
  for i in [1:p.c.size] do
    let x := p.c[i]!
    if x < 0 || i % 2 == 1 then lo := lo - size x
    if x > 0 || i % 2 == 1 then hi := hi + size x
  return (lo, hi)

/-- Bounds of the integral over the numbers from `s` to `t`, which lie from -1 to 1. -/
def between (p : Line) (s t : Int) : Int × Int := Id.run do
  let n := p.c.size
  let at_ := fun (x : Int) =>
    shrunk ((List.range n).foldl (fun (y : Int) k => shrunk (y * x) + p.c[n - 1 - k]! / ((n - k : Nat) : Int)) 0 * x)
  let y := at_ t - at_ s
  -- Each step rounds twice, by at most a unit each time.
  let off := 4 * (n : Int) + 4 + 2 * p.off
  return (y - off, y + off)

/-- The numbers from -1 to 1 where the polynomial is at least `level`, from the first of the two to the second, up to an
amount by which the polynomial may be on the other side of `level` where this says otherwise. It is `none` where that isn't
clear. The guess `x` is where it may cross `level`. -/
def atLeast (p : Line) (level : Int) (x : Option Int) : Option ((Int × Int) × Int) :=
  let (lo, hi) := p.range
  if lo ≥ level then some ((-unit, unit), 0) else if hi ≤ level then some ((unit, unit), 0) else do
    let x ← x
    -- The polynomial less `level` is `(u - x) g u` and a remainder, by synthetic division.
    let n := p.c.size
    let (g, left) := Id.run do
      let mut g : Array Int := Array.replicate n 0
      let mut y : Int := 0
      for k in [0:n - 1] do
        y := p.c[n - 1 - k]! + shrunk (y * x)
        g := g.set! (n - 2 - k) y
      return (g, p.c[0]! - level + shrunk (y * x))
    let (a, b) := range ⟨g, n⟩
    let off := size left + p.off + 2 * (n : Int)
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
    let mut a := i.toFloat / 8 - 1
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

/-- Bounds of the integral of `p` over the points of the square with `v` above the curve `r`, and a bound of how wrong
the curve may be there: `slope` bounds the slope of `p` along `v` and `rest` the size of `p` on the curve. We integrate
along `v` first, from `r u` to 1, or from -1 where `r u` is less, and then the function of `u` that this gives. -/
def above (d : Nat) (p : Two) (r : Line) (guess : FloatArray) (rest slope : Int) : Option (Int × Int) := do
  let ((x, y), e) ← r.atLeast (-unit) (Guess.cross guess (-1))
  let ((x', y'), e') ← r.atLeast unit (Guess.cross guess 1)
  -- The integral along `v` from 0 to the curve, by Horner's rule in `v`, and along the whole of the square.
  let n := r.c.size
  let (part, all) := Id.run do
    let mut part : Line := ⟨Array.replicate n 0, 0⟩
    let mut top : Array Int := Array.replicate n 0
    let mut all : Array Int := Array.replicate n 0
    for k in [0:d + 1] do
      let j := d - k
      let mut row : Array Int := Array.replicate n 0
      for i in [0:d + 1 - j] do
        let t := i + j
        let a := p.c[t * (t + 1) / 2 + j]! / (j + 1 : Nat)
        row := row.set! i a
        top := top.modify i (· + a)
        if j % 2 == 0 then all := all.modify i (· + 2 * a)
      -- Each division leaves out less than a unit.
      part := (part.mul r).add ⟨row, d + 1⟩
    part := part.mul r
    let few : Int := 2 * (count d : Int)
    return ((⟨top.zipWith (· - ·) part.c, part.off + few⟩ : Line), (⟨all, few⟩ : Line))
  -- All of the square's height counts where the curve is below it, and none where the curve is above it.
  let (s, t) := if x ≥ y then (unit, unit) else (x, y)
  let (s', t') := if x' ≥ y' then (s, t) else if x' ≤ -unit && y' ≥ unit then (s, s) else if y' ≥ unit then (s, max s (min t x'))
    else (min t (max s y'), t)
  let (lo, hi) := part.between s' t'
  let (lo', hi') := all.between (-unit) s
  let (lo'', hi'') := all.between t unit
  let wrong := max e e'
  let ends := over (4 * wrong * (rest + over (slope * wrong) unit)) unit + 4 * p.off
  return (lo + lo' + lo'' - ends, hi + hi' + hi'' + ends)

/-- Bounds of the integral of the positive part of `p`, and how much of the gap between them comes from changes along
each variable. Where `p` has a slope of one sign along `v`, at least `m` and at most `M` in size, and is at most `ρ` in size
on a curve `v = r u`, its sign is that of `v - r u`, or the opposite, but within `ρ / m` of the curve, and there it is at
most `ρ + M ρ / m` in size. -/
def positive (d : Nat) (p : Two) : (Int × Int) × (Float × Float) := Id.run do
  let (lo, hi) := p.range d
  if hi ≤ 0 then return ((0, 0), (0, 0))
  if lo ≥ 0 then return (p.integral d, (0, 0))
  let turn := size p.c[1]! > size p.c[2]!
  let p := if turn then p.turned d else p
  let (x, y) := p.integral d
  let mut least := max 0 x
  let mut most := 4 * hi
  -- How the gap is shared out between the variables: what bends the curve, along `u`.
  let mut eu : Float := 1
  let mut ev : Float := 0
  let c := p.c[2]!
  if c != 0 then
    let line : FloatArray := (⟨Array.replicate (d + 1) 0⟩ : FloatArray).set! 0 (Guess.ofInt (-p.c[0]! * unit / c)) |>.set! 1 (Guess.ofInt (-p.c[1]! * unit / c))
    let curved := Guess.curve d ⟨p.c.map Guess.ofInt⟩
    for guess in curved.toList ++ [line] do
      if guess.get! 0 |>.abs |> (· < 8) then
        let r : Line := ⟨(guess.data.map Guess.toInt) ++ Array.replicate d 0, 0⟩
        let reach := max unit r.norm
        -- What is left on the curve, and bounds of the slope along `v` between any two places on it or in the square.
        let mut f : Line := ⟨Array.replicate (2 * d + 1) 0, 0⟩
        let mut less : Int := 0
        let mut sum : Int := 0
        for k in [0:d + 1] do
          let j := d - k
          let mut row : Array Int := Array.replicate (2 * d + 1) 0
          let mut large : Int := 0
          for i in [0:d + 1 - j] do
            let t := i + j
            let a := p.c[t * (t + 1) / 2 + j]!
            row := row.set! i a
            if !(i == 0 && j == 1) then large := large + size a
          f := (f.mul r).add ⟨row, 0⟩
          if j > 0 then sum := over (sum * reach) unit + j * large
        less := sum
        let slope := size c - less
        if slope > 0 then
          let rest := f.norm + p.off
          let steepest := size c + less
          if let some (a, b) := p.above d r guess rest steepest then
            let (a, b) := if c > 0 then (a, b) else (x - b, y - a)
            let e := over (4 * rest * (rest + over (steepest * rest) slope)) slope
            if min most (b + e) - max least (a - e) < (most - least) / 2 then
              -- The highest terms in each variable show along which the approximation gains more.
              eu := 1; ev := 0
            least := max least (a - e)
            most := min most (b + e)
            if most - least ≤ 2 ^ (fine / 3) then break
        else
          -- The slope along `v` isn't of one sign.
          eu := 1; ev := 1
  let gap := Float.ofInt (most - least) / (eu + ev)
  return ((least, most), if turn then (gap * ev, gap * eu) else (gap * eu, gap * ev))
end Two

/-! ### A surface as a graph -/

/-- `p.along d a` is the coefficients of the powers of the coordinate along the axis `a`, each a polynomial in the other two
in their order. Terms of degree above `d` are counted into the error. -/
def Poly.along (d : Nat) (p : Poly) (a : Nat) : Array Two := Id.run do
  let mut out : Array Two := Array.replicate (p.n + 1) (Two.const d 0)
  for i in [0:p.n + 1] do for j in [0:p.n + 1] do for k in [0:p.n + 1] do
    let x := p.at_ i j k
    if x != 0 then
      let (w, u, v) := if a == 0 then (i, j, k) else if a == 1 then (j, i, k) else (k, i, j)
      let t := u + v
      out := out.modify w fun q => if t ≤ d then ⟨q.c.set! (t * (t + 1) / 2 + v) (x >>> (bits - fine)), q.off + 1⟩
        else { q with off := q.off + over2 (size x) (bits - fine) }
  return out

/-- A surface in a cell: it is within `off` of the graph of `q`, and the inside of it is below the graph, or above it if
`above`. -/
structure Graph where
  q : Two
  off : Int
  above : Bool
  /-- How much of the error comes from changes along each variable. -/
  by_ : Float × Float
deriving Inhabited

/-- The function that `p` stands for, as a graph along the axis `a`, where its slope along that axis has one sign. -/
def graph (d : Nat) (p : Poly) (a : Nat) : Option Graph := Id.run do
  let ps := p.along d a
  let some r := Guess.root d (ps.map fun q => ⟨q.c.map Guess.ofInt⟩) | return none
  if !(r.data.all fun x => x.abs < 16) then return none
  let q : Two := ⟨r.data.map Guess.toInt, 0⟩
  -- What is left of `p` on the graph.
  let mut f := ps[p.n]!
  for k' in [1:p.n + 1] do f := (f.mul d q).add ps[p.n - k']!
  let rest := f.norm
  -- The slope of `p` between a height `w` in the cell and the graph's height `q`, for all of them: the sum of the coefficient
  -- of the `k`th power times `wᵏ⁻¹ + wᵏ⁻² q + … + qᵏ⁻¹`.
  let (low, high) := q.range d
  let reach := max (size low) (size high)
  let p1 := ps[1]!
  let mid := p1.c[0]!
  let mut less := p1.norm - size mid
  let mut powers := unit
  for k in [2:p.n + 1] do
    powers := unit + over (powers * reach) unit
    less := less + over ((ps[k]!).norm * powers) unit
  let slope := size mid - less
  if slope ≤ 0 then return none
  let off := over ((rest + over2 p.off (bits - fine)) * unit) slope
  let mut eu : Float := 0
  let mut ev : Float := 0
  let mut at_ := 1
  for t in [1:d + 1] do
    for j in [0:t + 1] do
      let x := Float.ofInt (size f.c[at_]!) / t.toFloat
      at_ := at_ + 1
      eu := eu + x * (t - j).toFloat
      ev := ev + x * j.toFloat
  -- What was cut off is counted with the direction in which the graph's highest terms are larger.
  let mut hu : Float := 0
  let mut hv : Float := 0
  at_ := (d - 1) * d / 2
  for t in [d - 1:d + 1] do
    for j in [0:t + 1] do
      let x := (r.get! at_).abs
      at_ := at_ + 1
      hu := hu + x * (t - j).toFloat
      hv := hv + x * j.toFloat
  let tail := Float.ofInt f.off / (if hu + hv > 0 then hu + hv else 1)
  let k := 4 * Float.ofInt unit / Float.ofInt slope
  return some ⟨q, off, mid < 0, k * (eu + tail * hu), k * (ev + tail * hv)⟩

/-- Bounds of the integral of the least of the polynomials of `l`, with what causes the gap. -/
def least (d : Nat) (l : List Two) : (Int × Int) × (Float × Float) := Id.run do
  -- We take the one that is least in the middle, and leave out those it is nowhere above.
  let some first := l.head? | return ((0, 0), (0, 0))
  let p := l.foldl (fun p q => if q.c[0]! < p.c[0]! then q else p) first
  let (lo, hi) := p.integral d
  let mut lo := lo
  let mut most := 0
  let mut sum := 0
  let mut eu : Float := 0
  let mut ev : Float := 0
  -- How much the differences change along each variable, to first order.
  let mut hu : Float := 0
  let mut hv : Float := 0
  for q in l do
    let p := p.sub q
    let ((x, y), (u, v)) := p.positive d
    lo := lo - y
    most := max most x
    sum := sum + x
    eu := eu + u
    ev := ev + v
    if y > 0 then
      hu := hu + Float.ofInt (size p.c[1]!)
      hv := hv + Float.ofInt (size p.c[2]!)
  -- Where several are least in turn, the sum of the positive parts is more than the largest of them.
  let gap := Float.ofInt (sum - most) / (if hu + hv > 0 then hu + hv else 1)
  return ((lo, hi - most), (eu + gap * hu, ev + gap * hv))

end Tight
end LeanKernel
