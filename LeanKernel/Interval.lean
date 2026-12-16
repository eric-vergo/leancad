/-
Enclosures: a lower and an upper rational with the number between them, rounded outward. They
choose a whole number of turns, show that two surfaces' bounding boxes are disjoint, and print
answers as decimals. No side of a surface is decided by one.
-/
import LeanKernel.Surd
namespace LeanKernel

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
def add (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Iv) : Iv := ⟨-a.hi, -a.lo⟩
/-- The exact product, unrounded. -/
def times (a b : Iv) : Iv :=
  let p := a.lo * b.lo; let q := a.lo * b.hi; let r := a.hi * b.lo; let s := a.hi * b.hi
  ⟨min (min p q) (min r s), max (max p q) (max r s)⟩
/-- The product rounded outward to `n` bits, chosen by the caller. -/
def mul (a b : Iv) (n : Nat) : Iv := let x := times a b; ⟨down x.lo n, up x.hi n⟩

instance : Add Iv := ⟨add⟩
instance : Neg Iv := ⟨neg⟩
instance : Sub Iv := ⟨fun a b => a + -b⟩
/-- `*` doesn't round, so it loses no precision the code doesn't explicitly give up: where shorter numbers are
wanted, use `mul` to a given number of bits. -/
instance : Mul Iv := ⟨times⟩

/-- Whether zero is in it. -/
def hasZero (a : Iv) : Bool := a.lo ≤ 0 && 0 ≤ a.hi

/-- Lower and upper bounds on the square root of a nonnegative number. (A negative one is taken as zero: callers that
hold an enclosure use `sqrt?` or `sqrtOfSquare`, which say what they do with one.) -/
def sqrtLo (q : Rat) (n : Nat := bits) : Rat := mkRat (Flat.isqrt (q * (4 ^ n : Nat)).floor.toNat) (2 ^ n)
def sqrtHi (q : Rat) (n : Nat := bits) : Rat := mkRat (Flat.isqrt (q * (4 ^ n : Nat)).ceil.toNat + 1) (2 ^ n)

/-- The square root of an enclosure. `none` where all of it is negative: that is no number's root, and a
mistake further up. A negative lower end alone belongs to a number that may be zero, and is taken as zero. -/
def sqrt? (x : Iv) (n : Nat := bits) : Option Iv :=
  if x.hi < 0 then none else some ⟨sqrtLo (max x.lo 0) n, sqrtHi x.hi n⟩

/-- The square root of an enclosure of a number known to be nonnegative, such as a sum of squares: either end
below zero comes from rounding, and is taken as zero. -/
def sqrtOfSquare (x : Iv) (n : Nat := bits) : Iv := ⟨sqrtLo (max x.lo 0) n, sqrtHi (max x.hi 0) n⟩

def ofSurd (x : Surd) (n : Nat := bits) : Iv :=
  match x with
  | .flat x => x.terms.foldl (fun acc (m, q) =>
    acc + if m = 1 then ofRat q else mul (ofRat q) ⟨sqrtLo m n, sqrtHi m n⟩ n) (ofRat 0)
  | .ext a b r => ofSurd a n + mul (ofSurd b n) (sqrtOfSquare (ofSurd r n) n) n

/-- `x - x³/3 + x⁵/5 - …` for `x` from 0 to 1, `n` terms after the first, each power and each sum an enclosure
rounded outward to `b` bits. The terms decrease in size and alternate in sign, so the full sum lies between any two
consecutive partial sums: the result encloses the last two. -/
def atanTerms (b : Nat) (x2 : Iv) : Nat → Nat → Iv → Iv → Iv → Iv
  | 0, _, _, s, last => ⟨min s.lo last.lo, max s.hi last.hi⟩
  | n + 1, k, p, s, _ =>
    let p := neg (mul p x2 b)
    let term : Iv := ⟨down (p.lo / (k + 2 : Nat)) b, up (p.hi / (k + 2 : Nat)) b⟩
    atanTerms b x2 n (k + 2) p (s + term) s

/-- The arc tangent of a number from 0 to 1/4. Each term there is less than a sixteenth of the one before, so
it gives four more bits: a quarter as many terms as bits, plus one, leave the last two partial sums less than a bit
apart. (The number of terms only sets how close the two ends are, not whether the value lies between them.) -/
def atanSmall (x : Rat) (n : Nat := bits) : Iv :=
  atanTerms n (ofRat (x * x)) (n / 4 + 1) 1 (ofRat x) (ofRat x) (ofRat 0)

/-- `π = 16 atan(1/5) - 4 atan(1/239)`. -/
def piTo (n : Nat) : Iv := mul (ofRat 16) (atanSmall (1 / 5) n) n - mul (ofRat 4) (atanSmall (1 / 239) n) n
def pi : Iv := piTo bits

/-- The arc tangent of a number from 0 to 1, with the angle halved twice before the series. -/
def atan (x : Rat) (n : Nat := bits) : Iv :=
  let halfLo := fun (x : Rat) => down (x / (1 + sqrtHi (1 + x * x) n)) n
  let halfHi := fun (x : Rat) => up (x / (1 + sqrtLo (1 + x * x) n)) n
  ⟨4 * (atanSmall (halfLo (halfLo x)) n).lo, 4 * (atanSmall (halfHi (halfHi x)) n).hi⟩

/-- The arc cosine of a number strictly between 0 and 1. -/
def acos (x : Iv) (n : Nat := bits) : Iv :=
  -- (acos is decreasing: its lower end comes from the upper end of x.)
  let of := fun (x : Rat) (low : Bool) =>
    let t2 := (1 - x) / (1 + x)
    let t := if low then sqrtLo t2 n else sqrtHi t2 n
    let a := atan (min t 1) n
    2 * (if low then a.lo else a.hi)
  ⟨of (min x.hi 1) true, of (max x.lo 0) false⟩

/-- `x + x³/3 + x⁵/5 + …` for `x` below 1, each power and each sum rounded outward to `b` bits: the remainder is no
more than the next power over `1 - x²`. -/
def atanhTerms (b : Nat) (x2 : Iv) : Nat → Nat → Iv → Iv → Iv
  | 0, _, p, s => ⟨s.lo, s.hi + p.hi / (1 - x2.hi)⟩
  | n + 1, k, p, s => atanhTerms b x2 n (k + 2) (mul p x2 b) (s + ⟨down (p.lo / k) b, up (p.hi / k) b⟩)

def atanhSmall (x : Rat) (n : Nat := bits) : Iv := atanhTerms n (ofRat (x * x)) (n / 4 + 1) 1 (ofRat x) (ofRat 0)

/-- The inverse hyperbolic tangent of every number from `lo` to `hi`, in 0 to below 1: halved, as `tanh (t / 2)` is
`x / (1 + √(1 - x²))`, until the series gives four bits per term. -/
def atanh (n : Nat) : Nat → Rat → Rat → Iv
  | 0, lo, hi => ⟨(atanhSmall lo n).lo, (atanhSmall hi n).hi⟩
  | k + 1, lo, hi =>
    if hi ≤ 1 / 4 then ⟨(atanhSmall lo n).lo, (atanhSmall hi n).hi⟩ else
      let half := atanh n k (down (lo / (1 + sqrtHi (1 - lo * lo) n)) n) (min hi (up (hi / (1 + sqrtLo (1 - hi * hi) n)) n))
      ⟨2 * half.lo, 2 * half.hi⟩

/-- The inverse hyperbolic cosine of a number from 1 up, `ln (x + √(x² - 1))`. (It is never more than the number itself,
which is the bound returned where the precision has fewer bits than the number has digits.) -/
def acosh (x : Iv) (n : Nat := bits) : Iv :=
  let t2 := fun (x : Rat) => (max x 1 - 1) / (max x 1 + 1)
  let lo := sqrtLo (t2 x.lo) n; let hi := sqrtHi (t2 x.hi) n
  if hi ≥ 1 then ⟨0, max x.hi 1⟩ else let a := atanh n n lo hi; ⟨2 * a.lo, 2 * a.hi⟩

/-- A rational as a decimal with `n` places, rounded to nearest: within half a unit in the last place. -/
def decimalOf (m : Rat) (n : Nat) : String :=
  let s := if m < 0 then "-" else ""
  let m := if m < 0 then -m else m
  let k := (m * (10 ^ n : Nat) + 1 / 2).floor.toNat
  let frac := toString (k % 10 ^ n)
  s!"{s}{k / 10 ^ n}.{"".pushn '0' (n - frac.length)}{frac}"

/-- As a decimal with `n` places, from the midpoint: within one unit in the last place of the enclosed number, half
from the midpoint to the number and half from rounding. `none` where the two ends are farther apart than that
unit, since the digits are then undetermined: the caller retries with more bits, or refuses. -/
def decimal? (a : Iv) (n : Nat) : Option String :=
  if a.hi - a.lo > mkRat 1 (10 ^ n) then none else some (decimalOf ((a.lo + a.hi) / 2) n)

end Iv
end LeanKernel
