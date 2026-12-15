import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.rounded_frustum_top_round_deleted

/-- A cone frustum's rounded top rim deleted, its rounded base kept. -/
def solid (_ : Unit) : Res Solid := do
(← roundedFrustum 1.5 1.5).edited (without fun s => match s with | .torus c .. => (c.z - 3).sign > 0 | _ => false)

def volume (_ : Unit) : Val :=
  let r : Surd := 3 / 2
  let k : Surd := r * (1 + √5) / 2
  let c : Surd := 6 - k
  let α : Val := acos (-(1 / √5))
  let M : Val := r * k * (6 + 2 * c) / 6 + r * k * (12 + c - k / √5) / 6 - c * r ^ 2 * α / 2 - r ^ 3 * (1 + 1 / √5) / 3
  126 * π - 2 * π * M

def area (_ : Unit) : Val :=
  let r : Surd := 3 / 2
  let k : Surd := r * (1 + √5) / 2
  let c : Surd := 6 - k
  let α : Val := acos (-(1 / √5))
  2 * π * r * (c * α + r * (1 + 1 / √5)) + π * c ^ 2 + π * (9 - k / √5) * (3 * √5 - k) + π * 3 ^ 2

end BrepBench.edit.rounded_frustum_top_round_deleted
