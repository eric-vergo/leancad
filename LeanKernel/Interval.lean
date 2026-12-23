import LeanKernel.Surd

/-!
# Enclosures

In this file we define enclosures: a lower and an upper rational with the number between them, rounded outward. We use
them to choose a whole number of turns, to show that two surfaces' bounding boxes are disjoint, and to print results as
decimals. No side of a surface is decided by an enclosure.

## Main definitions

* `LeanKernel.Iv`: an enclosure.
* `LeanKernel.Iv.ofSurd`: an enclosure of a number with square roots.
* `LeanKernel.Iv.piTo`: an enclosure of `π`.
* `LeanKernel.Iv.decimal?`: an enclosed number as a decimal.

## Tags

interval arithmetic, enclosure, outward rounding, arc tangent, inverse hyperbolic function
-/

namespace LeanKernel

open Quick

structure Iv where
  lo : Rat
  hi : Rat
deriving Repr, Inhabited

namespace Iv

/-- Enclosures are kept to this many bits after the binary point, unless another precision is requested. -/
def bits : Nat := 100

def down (q : Rat) (n : Nat := bits) : Rat := mkRat (q * (2 ^ n : Nat)).floor (2 ^ n)
def up (q : Rat) (n : Nat := bits) : Rat := mkRat (q * (2 ^ n : Nat)).ceil (2 ^ n)

def ofRat (q : Rat) : Iv := ⟨q, q⟩
def add (a b : Iv) : Iv := ⟨radd a.lo b.lo, radd a.hi b.hi⟩
def neg (a : Iv) : Iv := ⟨-a.hi, -a.lo⟩
/-- `corners a b` runs from the least to the greatest of the four products of an end of `a` and an end of `b`. -/
def corners (a b : Iv) : Iv :=
  let p := a.lo * b.lo; let q := a.lo * b.hi; let r := a.hi * b.lo; let s := a.hi * b.hi
  ⟨min (min p q) (min r s), max (max p q) (max r s)⟩
/-- `times a b` is the exact product of `a` and `b`, unrounded: `corners a b` (`times_eq`). Where the signs of the ends tell which of the
four products are the least and the greatest, it computes only those two. -/
def times (a b : Iv) : Iv :=
  bif ratLe a.lo a.hi && ratLe b.lo b.hi then
    bif ratLe 0 a.lo then
      bif ratLe 0 b.lo then ⟨rmul a.lo b.lo, rmul a.hi b.hi⟩
      else bif ratLe b.hi 0 then ⟨rmul a.hi b.lo, rmul a.lo b.hi⟩
      else ⟨rmul a.hi b.lo, rmul a.hi b.hi⟩
    else bif ratLe a.hi 0 then
      bif ratLe 0 b.lo then ⟨rmul a.lo b.hi, rmul a.hi b.lo⟩
      else bif ratLe b.hi 0 then ⟨rmul a.hi b.hi, rmul a.lo b.lo⟩
      else ⟨rmul a.lo b.hi, rmul a.lo b.lo⟩
    else
      bif ratLe 0 b.lo then ⟨rmul a.lo b.hi, rmul a.hi b.hi⟩
      else bif ratLe b.hi 0 then ⟨rmul a.hi b.lo, rmul a.lo b.lo⟩
      else corners a b
  else corners a b

/-- `mul a b n` is the product of `a` and `b` rounded outward to `n` bits, which the caller chooses. -/
def mul (a b : Iv) (n : Nat) : Iv := let x := times a b; ⟨down x.lo n, up x.hi n⟩

instance : Add Iv := ⟨add⟩
instance : Neg Iv := ⟨neg⟩
instance : Sub Iv := ⟨fun a b => a + -b⟩
/-- `*` doesn't round, so it loses no precision that the code doesn't explicitly give up. Where shorter numbers are
wanted, use `mul` to a given number of bits. -/
instance : Mul Iv := ⟨times⟩

/-- `a.hasZero` holds when zero is in `a`. -/
def hasZero (a : Iv) : Bool := a.lo ≤ 0 && 0 ≤ a.hi

/-- `a.signOf` is the sign of every number in `a`, if they all have one (`signOf_spec`). -/
def signOf (a : Iv) : Option Int := if a.lo > 0 then some 1 else if a.hi < 0 then some (-1) else none

/-- Lower and upper bounds on the square root of a nonnegative number. A negative number is taken as zero. Callers
that hold an enclosure use `sqrt?` or `sqrtOfSquare`, which document what they do with a negative one. -/
def sqrtLo (q : Rat) (n : Nat := bits) : Rat := mkRat (Flat.isqrt (q * (4 ^ n : Nat)).floor.toNat) (2 ^ n)
def sqrtHi (q : Rat) (n : Nat := bits) : Rat := mkRat (Flat.isqrt (q * (4 ^ n : Nat)).ceil.toNat + 1) (2 ^ n)

/-- The square root of an enclosure. It is `none` where all of the enclosure is negative, since that is no number's
root and comes from a mistake further up. A negative lower end alone belongs to a number that may be zero, and is
taken as zero. -/
def sqrt? (x : Iv) (n : Nat := bits) : Option Iv :=
  if x.hi < 0 then none else some ⟨sqrtLo (max x.lo 0) n, sqrtHi x.hi n⟩

/-- The square root of an enclosure of a number known to be nonnegative, such as a sum of squares. Either end below
zero comes from rounding, and is taken as zero. -/
def sqrtOfSquare (x : Iv) (n : Nat := bits) : Iv := ⟨sqrtLo (max x.lo 0) n, sqrtHi (max x.hi 0) n⟩

/-- `lg q` is a number of bits with `|q| < 2 ^ lg q`. -/
def lg (q : Rat) : Nat := q.num.natAbs.log2 + 1 - q.den.log2

/-- `mag x` is at least the size of `x` and of each of its terms. -/
def mag : Surd → Rat
  | .flat x => x.terms.foldl (fun s (m, q) => s + q.abs * (Flat.isqrt m + 1 : Nat)) 0
  | .ext a b r => mag a + mag b * (Flat.isqrt (mag r).ceil.toNat + 1 : Nat)

/-- An enclosure of `x`, a few times `2^-n` wide however large its terms are. A root multiplied by `q` is taken to
`lg q` more bits, so that large terms which cancel leave no more than that. A root of an enclosure `2^-2k` wide is at
most `2^-k` wide, so a radicand is taken to twice the bits its root needs. -/
def ofSurd (x : Surd) (n : Nat := bits) : Iv :=
  match x with
  | .flat x => x.terms.foldl (fun acc (m, q) =>
    acc + if m = 1 then ofRat q else mul (ofRat q) ⟨sqrtLo m (n + lg q), sqrtHi m (n + lg q)⟩ n) (ofRat 0)
  | .ext a b r => ofSurd a n + mul (ofSurd b (n + lg (mag r) / 2 + 1))
      (sqrtOfSquare (ofSurd r (2 * (n + lg (mag b)))) (n + lg (mag b))) n

/-- `atanTerms` sums `x - x³/3 + x⁵/5 - …` for `x` from 0 to 1, to `n` terms after the first, with each power and each
sum an enclosure rounded outward to `b` bits. The terms decrease in size and alternate in sign, so the full sum lies
between any two consecutive partial sums. The result encloses the last two. -/
def atanTerms (b : Nat) (x2 : Iv) : Nat → Nat → Iv → Iv → Iv → Iv
  | 0, _, _, s, last => ⟨min s.lo last.lo, max s.hi last.hi⟩
  | n + 1, k, p, s, _ =>
    let p := neg (mul p x2 b)
    let term : Iv := ⟨down (p.lo / (k + 2 : Nat)) b, up (p.hi / (k + 2 : Nat)) b⟩
    atanTerms b x2 n (k + 2) p (s + term) s

/-- `atanSmall x n` is the arc tangent of `x`, a number from 0 to 1/4. There each term is less than a sixteenth of the
one before, so it gives four more bits. A quarter as many terms as bits, plus one, leave the last two partial sums less
than a bit apart. The number of terms only sets how close the two ends are, not whether the value lies between
them. -/
def atanSmall (x : Rat) (n : Nat := bits) : Iv :=
  atanTerms n (ofRat (x * x)) (n / 4 + 1) 1 (ofRat x) (ofRat x) (ofRat 0)

/-- `piTo n` encloses `π` to `n` bits, from `π = 16 atan(1/5) - 4 atan(1/239)`. -/
def piTo (n : Nat) : Iv := mul (ofRat 16) (atanSmall (1 / 5) n) n - mul (ofRat 4) (atanSmall (1 / 239) n) n
def pi : Iv := piTo bits

/-- `atan x n` is the arc tangent of `x`, a number from 0 to 1. We halve the angle twice before summing the series. -/
def atan (x : Rat) (n : Nat := bits) : Iv :=
  let halfLo := fun (x : Rat) => down (x / (1 + sqrtHi (1 + x * x) n)) n
  let halfHi := fun (x : Rat) => up (x / (1 + sqrtLo (1 + x * x) n)) n
  ⟨4 * (atanSmall (halfLo (halfLo x)) n).lo, 4 * (atanSmall (halfHi (halfHi x)) n).hi⟩

/-- `acos x n` is the arc cosine of a number strictly between 0 and 1. -/
def acos (x : Iv) (n : Nat := bits) : Iv :=
  -- The arc cosine is decreasing, so its lower end comes from the upper end of `x`.
  let of := fun (x : Rat) (low : Bool) =>
    let t2 := (1 - x) / (1 + x)
    let t := if low then sqrtLo t2 n else sqrtHi t2 n
    let a := atan (min t 1) n
    2 * (if low then a.lo else a.hi)
  ⟨of (min x.hi 1) true, of (max x.lo 0) false⟩

/-- `atanhTerms` sums `x + x³/3 + x⁵/5 + …` for `x` below 1, with each power and each sum rounded outward to `b`
bits. The remainder is no more than the next power over `1 - x²`. -/
def atanhTerms (b : Nat) (x2 : Iv) : Nat → Nat → Iv → Iv → Iv
  | 0, _, p, s => ⟨s.lo, s.hi + p.hi / (1 - x2.hi)⟩
  | n + 1, k, p, s => atanhTerms b x2 n (k + 2) (mul p x2 b) (s + ⟨down (p.lo / k) b, up (p.hi / k) b⟩)

def atanhSmall (x : Rat) (n : Nat := bits) : Iv := atanhTerms n (ofRat (x * x)) (n / 4 + 1) 1 (ofRat x) (ofRat 0)

/-- `atanh n k lo hi` encloses the inverse hyperbolic tangent of every number from `lo` to `hi`, which lie in 0 to
below 1. We halve the argument, as `tanh (t / 2)` is `x / (1 + √(1 - x²))`, until the series gives four bits per
term. -/
def atanh (n : Nat) : Nat → Rat → Rat → Iv
  | 0, lo, hi => ⟨(atanhSmall lo n).lo, (atanhSmall hi n).hi⟩
  | k + 1, lo, hi =>
    if hi ≤ 1 / 4 then ⟨(atanhSmall lo n).lo, (atanhSmall hi n).hi⟩ else
      let half := atanh n k (down (lo / (1 + sqrtHi (1 - lo * lo) n)) n) (min hi (up (hi / (1 + sqrtLo (1 - hi * hi) n)) n))
      ⟨2 * half.lo, 2 * half.hi⟩

/-- `acosh x n` is the inverse hyperbolic cosine of a number from 1 up, `ln (x + √(x² - 1))`. It is never more than
the number itself, and that bound is returned where the precision has fewer bits than the number has digits. -/
def acosh (x : Iv) (n : Nat := bits) : Iv :=
  let t2 := fun (x : Rat) => (max x 1 - 1) / (max x 1 + 1)
  let lo := sqrtLo (t2 x.lo) n; let hi := sqrtHi (t2 x.hi) n
  if hi ≥ 1 then ⟨0, max x.hi 1⟩ else let a := atanh n n lo hi; ⟨2 * a.lo, 2 * a.hi⟩

/-- `decimalOf m n` is the rational `m` as a decimal with `n` places, rounded to nearest, so within half a unit in the
last place. -/
def decimalOf (m : Rat) (n : Nat) : String :=
  let s := if m < 0 then "-" else ""
  let m := if m < 0 then -m else m
  let k := (m * (10 ^ n : Nat) + 1 / 2).floor.toNat
  let frac := toString (k % 10 ^ n)
  s!"{s}{k / 10 ^ n}.{"".pushn '0' (n - frac.length)}{frac}"

/-- `a.decimal? n` is the enclosed number as a decimal with `n` places, from the midpoint of `a`. It is within one unit
in the last place of the enclosed number: half from the midpoint to the number and half from rounding. It is `none`
where the two ends are farther apart than that unit, since the digits are then undetermined. The caller then retries
with more bits, or refuses. -/
def decimal? (a : Iv) (n : Nat) : Option String :=
  if a.hi - a.lo > mkRat 1 (10 ^ n) then none else some (decimalOf ((a.lo + a.hi) / 2) n)

end Iv
end LeanKernel
