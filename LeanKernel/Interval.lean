/-
Enclosures: a low and a high rational with the number between them, rounded outward. They
choose a whole number of turns, show that two surfaces' boxes are clear of one another, and
write answers as decimals. No side of a surface is told by one.
-/
import LeanKernel.Surd
namespace LeanKernel

structure Iv where
  lo : Rat
  hi : Rat
deriving Repr, Inhabited

namespace Iv

/-- Enclosures are kept to so many bits after the point. -/
def bits : Nat := 100

def down (q : Rat) : Rat := mkRat (q * (2 ^ bits : Nat)).floor (2 ^ bits)
def up (q : Rat) : Rat := mkRat (q * (2 ^ bits : Nat)).ceil (2 ^ bits)

def ofRat (q : Rat) : Iv := ⟨q, q⟩
def add (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Iv) : Iv := ⟨-a.hi, -a.lo⟩
def mul (a b : Iv) : Iv :=
  let p := a.lo * b.lo; let q := a.lo * b.hi; let r := a.hi * b.lo; let s := a.hi * b.hi
  ⟨down (min (min p q) (min r s)), up (max (max p q) (max r s))⟩

instance : Add Iv := ⟨add⟩
instance : Neg Iv := ⟨neg⟩
instance : Sub Iv := ⟨fun a b => a + -b⟩
instance : Mul Iv := ⟨mul⟩

/-- Whether zero is in it. -/
def hasZero (a : Iv) : Bool := a.lo ≤ 0 && 0 ≤ a.hi

def sqrtLo (q : Rat) : Rat := mkRat (Surd.isqrt (q * (4 ^ bits : Nat)).floor.toNat) (2 ^ bits)
def sqrtHi (q : Rat) : Rat := mkRat (Surd.isqrt (q * (4 ^ bits : Nat)).ceil.toNat + 1) (2 ^ bits)

def ofSurd (x : Surd) : Iv :=
  x.terms.foldl (fun acc (n, q) =>
    acc + if n = 1 then ofRat q else ofRat q * ⟨sqrtLo n, sqrtHi n⟩) (ofRat 0)

/-- `x - x³/3 + x⁵/5 - …` for `x` from 0 to 1/2, `n` terms after the first: between its last
two sums. -/
def atanTerms (x2 : Rat) : Nat → Nat → Rat → Rat → Rat → Iv
  | 0, _, _, s, last => ⟨min s last, max s last⟩
  | n + 1, k, p, s, _ =>
    let p := -(down (p * x2))
    atanTerms x2 n (k + 2) p (s + p / (k + 2 : Nat)) s

def atanSmall (x : Rat) : Iv :=
  let a := atanTerms (x * x) 60 1 x x 0
  -- (Each of the 60 powers was rounded by less than 2^-bits.)
  let e := mkRat 64 (2 ^ bits)
  ⟨down (a.lo - e), up (a.hi + e)⟩

/-- `π = 16 atan(1/5) - 4 atan(1/239)`. -/
def pi : Iv := ofRat 16 * atanSmall (1 / 5) - ofRat 4 * atanSmall (1 / 239)

/-- The arc tangent of a number from 0 to 1, halved twice before its series. -/
def atan (x : Rat) : Iv :=
  let halfLo := fun (x : Rat) => down (x / (1 + sqrtHi (1 + x * x)))
  let halfHi := fun (x : Rat) => up (x / (1 + sqrtLo (1 + x * x)))
  ⟨4 * (atanSmall (halfLo (halfLo x))).lo, 4 * (atanSmall (halfHi (halfHi x))).hi⟩

/-- The arc cosine of a number above 0 and below 1. -/
def acos (x : Iv) : Iv :=
  -- (acos falls: its low end is that of the high end of x.)
  let of := fun (x : Rat) (low : Bool) =>
    let t2 := (1 - x) / (1 + x)
    let t := if low then sqrtLo t2 else sqrtHi t2
    let a := atan (min t 1)
    2 * (if low then a.lo else a.hi)
  ⟨of (min x.hi 1) true, of (max x.lo 0) false⟩

/-- As a decimal of `n` places, from the middle. -/
def decimal (a : Iv) (n : Nat) : String :=
  let m := (a.lo + a.hi) / 2
  let s := if m < 0 then "-" else ""
  let m := if m < 0 then -m else m
  let k := (m * (10 ^ n : Nat) + 1 / 2).floor.toNat
  let frac := toString (k % 10 ^ n)
  s!"{s}{k / 10 ^ n}.{"".pushn '0' (n - frac.length)}{frac}"

end Iv
end LeanKernel
