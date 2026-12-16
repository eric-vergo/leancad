import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.frustum_bottom_rounded_shelled_open_past_its_round

/-- A cone frustum with its bottom rim filleted, shelled open at its top past the fillet's radius. -/
def solid (_ : Unit) : Res Solid := do (← roundedFrustum 1.5 0).hollowed 2 top

def volume (_ : Unit) : Val :=
  let r : Surd := 3 / 2
  let k : Surd := r * (1 + √5) / 2
  let c : Surd := 6 - k
  let α : Val := acos (-(1 / √5))
  let M : Val := r * k * (6 + 2 * c) / 6 + r * k * (12 + c - k / √5) / 6 - c * r ^ 2 * α / 2 - r ^ 3 * (1 + 1 / √5) / 3
  let h : Surd := 4
  let a : Surd := 5 - √5
  let b : Surd := 3 - √5
  126 * π - 2 * π * M - π * h * (a ^ 2 + a * b + b ^ 2) / 3

def area (_ : Unit) : Val :=
  let r : Surd := 3 / 2
  let k : Surd := r * (1 + √5) / 2
  let c : Surd := 6 - k
  let α : Val := acos (-(1 / √5))
  let b : Surd := 3 - √5
  let a : Surd := 5 - √5
  let h : Surd := 4
  2 * π * r * (c * α + r * (1 + 1 / √5)) + π * c ^ 2 + π * (9 - k / √5) * (3 * √5 - k) + π * 3 ^ 2 - π * b ^ 2 + π * a ^ 2 + π * (a + b) * √(h ^ 2 + 2 ^ 2)

end BrepBench.shell.frustum_bottom_rounded_shelled_open_past_its_round
