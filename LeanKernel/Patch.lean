import LeanKernel.Ops
import LeanKernel.Integral
import LeanKernel.TightGraph

/-!
# Pieces of curves with enclosures

In this file we define the pieces that the outlines of a loft are made of, lines and arcs, each as a curve with a
parameter from 0 to 1, and the power series of such a piece about any place, with enclosures as coefficients. A series
holds the curve over the whole stretch that it is made for: what it leaves out is bounded and counted into its first
coefficient. So a sum or a product of such series encloses the same sum or product of the curves.

The numbers of a series are `Fix`, whole multiples of a power of two with a lower and an upper end, rounded outward. For
products and integrals it is made into a polynomial `Tight.Two` of one variable, whose error is one number.

## Main definitions

* `LeanKernel.Fix.sinCos`, `LeanKernel.Fix.angle`: enclosures of a sine and a cosine, and of a direction's angle.
* `LeanKernel.Span`: a line or an arc, run through at an even pace.
* `LeanKernel.Span.series`: the power series of a piece and of its derivative over a stretch of it.
* `LeanKernel.Span.lines`: the same as polynomials with a bound of the error.

## Tags

enclosure, Taylor polynomial, arc, outline, patch
-/

namespace LeanKernel

namespace Fix

def neg (x : Fix) : Fix := ⟨-x.hi, -x.lo⟩
def zero : Fix := ⟨0, 0⟩
def one (b : Nat) : Fix := ⟨2 ^ b, 2 ^ b⟩
def mid (x : Fix) : Int := (x.lo + x.hi) / 2
/-- The largest size of a number of the enclosure. -/
def size (x : Fix) : Int := max x.hi (-x.lo)
/-- `x.wider r` is `x` with `r` units more at each end. -/
def wider (x : Fix) (r : Int) : Fix := ⟨x.lo - r, x.hi + r⟩
/-- `x.times n` is `n x`, for a whole number `n`. -/
def times (x : Fix) (n : Int) : Fix := if n ≥ 0 then ⟨x.lo * n, x.hi * n⟩ else ⟨x.hi * n, x.lo * n⟩
/-- `x.parts n` is `x / n`, for a whole number `n` above zero. -/
def parts (x : Fix) (n : Nat) : Fix := ⟨x.lo / n, -(-x.hi / n)⟩
def hasZero (x : Fix) : Bool := x.lo ≤ 0 && 0 ≤ x.hi

/-- `x.over? b y` is the quotient `x / y`. It is `none` where `y` may be zero. -/
def over? (b : Nat) (x y : Fix) : Option Fix :=
  let go := fun (x y : Fix) =>
    let least := x.lo * 2 ^ b; let most := x.hi * 2 ^ b
    some (⟨least / (if least ≥ 0 then y.hi else y.lo), -(-most / (if most ≥ 0 then y.lo else y.hi))⟩ : Fix)
  if y.lo > 0 then go x y else if y.hi < 0 then go x.neg y.neg else none

def pi (b : Nat) : Fix := ofIv b (Iv.piTo b)

/-- `x.sinCos b` encloses the sine and the cosine of `x`. The series is summed at the middle of `x`, and neither
function changes by more than its argument does. The sum ends where a term is less than a unit and each further one is
less than half the one before it, so that all of them together are less than a unit. -/
def sinCos (b : Nat) (x : Fix) : Fix × Fix := Id.run do
  let m := x.mid
  let away := max (x.hi - m) (m - x.lo)
  let at_ : Fix := ⟨m, m⟩
  let mut term := one b
  let mut s := zero
  let mut c := zero
  -- The size of `x` in whole numbers, and the number of bits, tell how many terms are ever needed.
  let whole := (Fix.size at_ >>> b).toNat + 1
  for k in [0:8 * whole + b + 8] do
    match k % 4 with
    | 0 => c := c + term
    | 1 => s := s + term
    | 2 => c := c - term
    | _ => s := s - term
    if term.size ≤ 1 && k ≥ 2 * whole then return (s.wider (away + 2), c.wider (away + 2))
    term := (mul b term at_).parts (k + 1)
  return (⟨-2 ^ b, 2 ^ b⟩, ⟨-2 ^ b, 2 ^ b⟩)

/-- `angle b x y` encloses an angle whose direction is `(x, y)`, or is `none` where that may have no length. Which of
the angles a whole number of turns apart it is, is not told, but it is one for all of the enclosure. -/
def angle (b : Nat) (x y : Fix) : Option Fix := do
  let arc := fun (t : Fix) =>
    let one_ := fun (q : Rat) => if q < 0 then -(Iv.atan (-q) b) else Iv.atan q b
    let t := t.toIv b
    ofIv b ⟨(one_ t.lo).lo, (one_ t.hi).hi⟩
  let size := fun (a : Int) => if a < 0 then -a else a
  if size y.mid ≤ size x.mid then
    let a := arc (← y.over? b x)
    return if x.lo > 0 then a else if y.mid ≥ 0 then a + pi b else a - pi b
  else
    let a := arc (← x.over? b y)
    let q := (pi b).parts 2
    return (if y.lo > 0 then q else q.neg) - a

end Fix

/-! ### Lines and arcs -/

/-- A line from `p` to `q`, or the arc of radius `r` about `c` from the angle `a` to the angle `e`, clockwise if `e` is
less, or the part of an ellipse with the points `c + u cos t + v sin t` for the angles `t` from `a` to `e`. Its parameter runs from 0 to
1, along a line and an arc at an even pace. -/
inductive Span where
  | line (p q : Fix × Fix)
  | arc (c : Fix × Fix) (r a e : Fix)
  | oval (c u v : Fix × Fix) (a e : Fix)
deriving Inhabited

namespace Span

/-- A curve and its derivative over a stretch of it, in a variable that runs from -1 to 1 there. -/
structure Local where
  x : Series
  y : Series
  dx : Series
  dy : Series
deriving Inhabited

/-- The sum of the series `p` times `x` and `q` times `y`. -/
def blend (b : Nat) (p q : Series) (x y : Fix) : Series := p.zipWith (fun p q => Fix.mul b p x + Fix.mul b q y) q

/-- `s.series` for an arc of radius `r` about `c` from the angle `a` to the angle `e`. The terms beyond the degree `n` are together no
more than the size of the first of them at the end of the stretch, by Taylor's theorem, since no derivative of a sine or a cosine is
more than one in size. -/
def arcSeries (b n : Nat) (m h : Rat) (c : Fix × Fix) (r a e : Fix) : Local :=
  let turn := e - a
  let β := Fix.mul b turn (Fix.ofRat b h)
  let (s, c') := Fix.sinCos b (a + Fix.mul b turn (Fix.ofRat b m))
  -- `w k` is `r βᵏ / k!`.
  let w := (List.range (n + 1)).foldl (init := (#[r] : Series)) fun w k => w.push ((Fix.mul b w[k]! β).parts (k + 1))
  let left := (w[n + 1]!).size
  let slope := (Fix.mul b w[n + 1]! β).size
  let ways : Array (Fix × Fix) := #[(c', s), (s.neg, c'), (c'.neg, s.neg), (s, c'.neg)]
  let made := fun (pick : Fix × Fix → Fix) =>
    let p : Series := Array.ofFn (n := n + 1) fun k => Fix.mul b w[k.val]! (pick ways[k.val % 4]!)
    -- The derivative of the term of degree `k + 1` is of degree `k`.
    let d : Series := Array.ofFn (n := n + 1) fun k => (Fix.mul b (w[k.val + 1]!) (pick ways[(k.val + 1) % 4]!)).times (k.val + 1 : Nat)
    (p.modify 0 (·.wider left), d.modify 0 (·.wider slope))
  let (x, dx) := made (·.1)
  let (y, dy) := made (·.2)
  ⟨x.modify 0 (· + c.1), y.modify 0 (· + c.2), dx, dy⟩

/-- `s.series b n m h` is the piece `s` over the parameters from `m - h` to `m + h`, to degree `n`. -/
def series (b n : Nat) (m h : Rat) : Span → Local
  | line p q =>
    let one := fun (p q : Fix) =>
      let d := q - p
      let e := Fix.mul b d (Fix.ofRat b h)
      ((#[p + Fix.mul b d (Fix.ofRat b m), e] : Series), (#[e] : Series))
    let (x, dx) := one p.1 q.1
    let (y, dy) := one p.2 q.2
    ⟨x, y, dx, dy⟩
  | arc c r a e => arcSeries b n m h c r a e
  | oval c u v a e =>
    -- It is the image of an arc of the circle of radius one.
    let s := arcSeries b n m h (Fix.zero, Fix.zero) (Fix.ofRat b 1) a e
    ⟨(blend b s.x s.y u.1 v.1).modify 0 (· + c.1), (blend b s.x s.y u.2 v.2).modify 0 (· + c.2), blend b s.dx s.dy u.1 v.1, blend b s.dx s.dy u.2 v.2⟩

/-- A curve and its derivative over a stretch of it, as polynomials with a bound of the error (`Tight.Two`). -/
structure Lines where
  x : Tight.Two
  y : Tight.Two
  dx : Tight.Two
  dy : Tight.Two
deriving Inhabited

/-- `rounded b n p` is the series `p`, with numbers of `b` bits, as a polynomial of `n` coefficients. The error holds
half the width of each enclosure, and what rounding to the bits of `Tight` leaves out, less than a unit for each. -/
def rounded (b n : Nat) (p : Series) : Tight.Two :=
  let k := b - Tight.fine
  let l := (Array.range n).map fun i => p.getD i Fix.zero
  ⟨l.map fun x => Int.shiftRight x.mid k, l.foldl (init := 0) fun s x => s + Fix.up (x.hi - x.lo) k + 2⟩

/-- `s.lines b n m h` is `s.series` to degree `n` as such polynomials. -/
def lines (b n : Nat) (m h : Rat) (s : Span) : Lines :=
  let l := s.series b n m h
  ⟨rounded b (n + 1) l.x, rounded b (n + 1) l.y, rounded b (n + 1) l.dx, rounded b (n + 1) l.dy⟩

/-- The degree to which a half of a piece is followed for an integral. A half turns by no more than half a turn, so it
is a series in no more than `π / 2`, and a product of two one in `π`. What the product leaves out is then about `π⁴¹ /
41!`, less than a unit. -/
def degree : Nat := 40

/-- The two halves of the piece `s`, for integrals along it. -/
def halves (b : Nat) (s : Span) : Array Lines := #[s.lines b degree (1 / 4) (1 / 4), s.lines b degree (3 / 4) (1 / 4)]

/-- The product of two such polynomials along a stretch. -/
def times (p q : Tight.Two) : Tight.Two := .mul p.c.size 1 p q

/-- An enclosure of the integral of the product of `p` and `q` along a stretch, with the bits of `Tight`. -/
def integral (p q : Tight.Two) : Fix :=
  let (lo, hi) := Tight.Line.between p.c.size (times p q) (-Tight.unit) Tight.unit
  ⟨lo, hi⟩

/-- The same piece from its end to its start. -/
def back : Span → Span
  | line p q => line q p
  | arc c r a e => arc c r e a
  | oval c u v a e => oval c u v e a

/-- The part of the piece `s` from the share `u` of its length to the share `v`. -/
def sub (b : Nat) (s : Span) (u v : Rat) : Span :=
  let at_ := fun (p q : Fix) (u : Rat) => if u = 0 then p else if u = 1 then q else p + Fix.mul b (q - p) (Fix.ofRat b u)
  match s with
  | line p q => line (at_ p.1 q.1 u, at_ p.2 q.2 u) (at_ p.1 q.1 v, at_ p.2 q.2 v)
  | arc c r a e => arc c r (at_ a e u) (at_ a e v)
  | oval c f g a e => oval c f g (at_ a e u) (at_ a e v)

def start (b : Nat) : Span → Fix × Fix
  | line p _ => p
  | arc c r a _ => let (s, k) := Fix.sinCos b a; (c.1 + Fix.mul b r k, c.2 + Fix.mul b r s)
  | oval c u v a _ => let (s, k) := Fix.sinCos b a; (c.1 + Fix.mul b u.1 k + Fix.mul b v.1 s, c.2 + Fix.mul b u.2 k + Fix.mul b v.2 s)

/-- By how much the angle grows along the piece, which is zero for a line. -/
def turn : Span → Fix
  | line .. => Fix.zero
  | arc _ _ a e | oval _ _ _ a e => e - a

/-- The image of the piece under the map that takes `(x, y)` to `o + x i + y j`. -/
def mapped (b : Nat) (o i j : Fix × Fix) : Span → Span :=
  let way := fun (p : Fix × Fix) => (Fix.mul b p.1 i.1 + Fix.mul b p.2 j.1, Fix.mul b p.1 i.2 + Fix.mul b p.2 j.2)
  let put := fun (p : Fix × Fix) => let q := way p; (q.1 + o.1, q.2 + o.2)
  fun
  | line p q => line (put p) (put q)
  | arc c r a e => oval (put c) (way (r, Fix.zero)) (way (Fix.zero, r)) a e
  | oval c u v a e => oval (put c) (way u) (way v) a e

end Span

end LeanKernel
