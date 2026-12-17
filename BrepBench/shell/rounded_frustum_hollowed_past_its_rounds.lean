import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.rounded_frustum_hollowed_past_its_rounds

/-- A filleted cone frustum shelled closed, with walls thicker than its fillets. -/
def solid (_ : Unit) : Res Solid := do (← roundedFrustum 1.5 1.5).hollowed 2 fun _ => false

def volume (_ : Unit) : Val :=
  let r : Surd := 3 / 2
  let k : Surd := r * (1 + √5) / 2
  let c : Surd := 6 - k
  let α : Val := acos (-(1 / √5))
  let M : Val := r * k * (6 + 2 * c) / 6 + r * k * (12 + c - k / √5) / 6 - c * r ^ 2 * α / 2 - r ^ 3 * (1 + 1 / √5) / 3
  let q : Surd := r * (√5 - 1) / 2
  let e : Surd := 3 - q
  let β : Val := acos (1 / √5)
  let N : Val := r * q * (3 + 2 * e) / 6 + r * q * (6 + e + q / √5) / 6 - e * r ^ 2 * β / 2 - r ^ 3 * (1 - 1 / √5) / 3
  let h : Surd := 2
  let a : Surd := 5 - √5
  let b : Surd := 4 - √5
  126 * π - 2 * π * M - 2 * π * N - π * h * (a ^ 2 + a * b + b ^ 2) / 3

def area (_ : Unit) : Val :=
  let r : Surd := 3 / 2
  let k : Surd := r * (1 + √5) / 2
  let c : Surd := 6 - k
  let α : Val := acos (-(1 / √5))
  let q : Surd := r * (√5 - 1) / 2
  let e : Surd := 3 - q
  let β : Val := acos (1 / √5)
  let a : Surd := 5 - √5
  let b : Surd := 4 - √5
  let h : Surd := 2
  2 * π * r * (c * α + r * (1 + 1 / √5)) + π * c ^ 2 + 2 * π * r * (e * β + r * (1 - 1 / √5)) + π * e ^ 2 + π * (9 - k / √5 + q / √5) * (3 * √5 - k - q) + π * a ^ 2 + π * b ^ 2 + π * (a + b) * √(h ^ 2 + 1)

end BrepBench.shell.rounded_frustum_hollowed_past_its_rounds
