/-!
# Bounds written as decimals

## Main definitions

* `LeanKernel.places`: a rational number as a decimal, rounded to the side asked for.

## Tags

decimal, rounding, bounds
-/

namespace LeanKernel

/-- `places q up` is the rational `q` written to 6 decimal places. It is rounded down, so that it is never more than
`q`, or, when `up` holds, rounded up, so that it is never less. -/
def places (q : Rat) (up : Bool) : String :=
  let n : Nat := 10 ^ 6
  let k := if up then (q * (n : Rat)).ceil else (q * (n : Rat)).floor
  (if k < 0 then "-" else "") ++ toString (k.natAbs / n) ++ "." ++ ("000000" ++ toString (k.natAbs % n)).takeEnd 6

end LeanKernel
