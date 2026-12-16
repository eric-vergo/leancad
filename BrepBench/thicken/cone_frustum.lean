import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.cone_frustum

/-- A conical sheet thickened along its normal, with conical rim faces. -/
def solid (_ : Unit) : Res Solid := Sheet.thickened ⟨revolve [(0, 0), (6, 0), (3, 4), (0, 4)], slice 0 4⟩ 1 0

def volume (_ : Unit) : Val :=
  let r₀ : Surd := 6
  let r₁ : Surd := 3
  let t : Surd := 1
  let x_ : Surd := (r₀ + r₁) / 2 + 4 / 5 * t / 2
  let L : Surd := 5
  2 * π * x_ * (L * t)

def area (_ : Unit) : Val :=
  let L : Surd := 5
  let t : Surd := 1
  2 * π * (9 / 2 * L + 53 / 10 * L + 32 / 5 * t + 17 / 5 * t)

end BrepBench.thicken.cone_frustum
