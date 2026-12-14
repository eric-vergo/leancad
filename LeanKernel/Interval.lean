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

/-- Enclosures are kept to so many bits after the point, where no other number of them is asked for. -/
def bits : Nat := 100

def down (q : Rat) (n : Nat := bits) : Rat := mkRat (q * (2 ^ n : Nat)).floor (2 ^ n)
def up (q : Rat) (n : Nat := bits) : Rat := mkRat (q * (2 ^ n : Nat)).ceil (2 ^ n)

def ofRat (q : Rat) : Iv := ⟨q, q⟩
def add (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Iv) : Iv := ⟨-a.hi, -a.lo⟩
def mul (a b : Iv) (n : Nat := bits) : Iv :=
  let p := a.lo * b.lo; let q := a.lo * b.hi; let r := a.hi * b.lo; let s := a.hi * b.hi
  ⟨down (min (min p q) (min r s)) n, up (max (max p q) (max r s)) n⟩

instance : Add Iv := ⟨add⟩
instance : Neg Iv := ⟨neg⟩
instance : Sub Iv := ⟨fun a b => a + -b⟩
instance : Mul Iv := ⟨fun a b => mul a b⟩

/-- Whether zero is in it. -/
def hasZero (a : Iv) : Bool := a.lo ≤ 0 && 0 ≤ a.hi

def sqrtLo (q : Rat) (n : Nat := bits) : Rat := mkRat (Surd.isqrt (q * (4 ^ n : Nat)).floor.toNat) (2 ^ n)
def sqrtHi (q : Rat) (n : Nat := bits) : Rat := mkRat (Surd.isqrt (q * (4 ^ n : Nat)).ceil.toNat + 1) (2 ^ n)

def ofSurd (x : Surd) (n : Nat := bits) : Iv :=
  x.terms.foldl (fun acc (m, q) =>
    acc + if m = 1 then ofRat q else mul (ofRat q) ⟨sqrtLo m n, sqrtHi m n⟩ n) (ofRat 0)

/-- `x - x³/3 + x⁵/5 - …` for `x` from 0 to 1/2, `n` terms after the first: between its last
two sums, its powers to `b` bits. -/
def atanTerms (b : Nat) (x2 : Rat) : Nat → Nat → Rat → Rat → Rat → Iv
  | 0, _, _, s, last => ⟨min s last, max s last⟩
  | n + 1, k, p, s, _ =>
    let p := -(down (p * x2) b)
    atanTerms b x2 n (k + 2) p (s + p / (k + 2 : Nat)) s

def atanSmall (x : Rat) (n : Nat := bits) : Iv :=
  -- (Terms enough for a number up to 1/4: each tells four bits or more.)
  let terms := n * 3 / 5
  let a := atanTerms n (x * x) terms 1 x x 0
  -- (Each of the powers was rounded by less than 2^-n.)
  let e := mkRat ((terms + 4 : Nat) : Int) (2 ^ n)
  ⟨down (a.lo - e) n, up (a.hi + e) n⟩

/-- `π = 16 atan(1/5) - 4 atan(1/239)`. -/
def piTo (n : Nat) : Iv := mul (ofRat 16) (atanSmall (1 / 5) n) n - mul (ofRat 4) (atanSmall (1 / 239) n) n
def pi : Iv := piTo bits

/-- The arc tangent of a number from 0 to 1, halved twice before its series. -/
def atan (x : Rat) (n : Nat := bits) : Iv :=
  let halfLo := fun (x : Rat) => down (x / (1 + sqrtHi (1 + x * x) n)) n
  let halfHi := fun (x : Rat) => up (x / (1 + sqrtLo (1 + x * x) n)) n
  ⟨4 * (atanSmall (halfLo (halfLo x)) n).lo, 4 * (atanSmall (halfHi (halfHi x)) n).hi⟩

/-- The arc cosine of a number above 0 and below 1. -/
def acos (x : Iv) (n : Nat := bits) : Iv :=
  -- (acos falls: its low end is that of the high end of x.)
  let of := fun (x : Rat) (low : Bool) =>
    let t2 := (1 - x) / (1 + x)
    let t := if low then sqrtLo t2 n else sqrtHi t2 n
    let a := atan (min t 1) n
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
