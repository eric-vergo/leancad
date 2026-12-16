import BrepBench.util
import LeanKernel.Plainer
open LeanKernel Solid BrepBench

namespace BrepBench.nurbs.groin_vault

-- We take a block under its arch, using the given spline, and the same block rotated a quarter turn.
/-- A groin vault: the intersection of two weighted barrel vaults. -/
def solid (_ : Unit) : Res Solid := do
  let arch : Spline := ⟨1, 2, #[0, 0, 1, 1], #[0, 0, 0, 1, 1, 1],
    (#[-12, 12] : Array Surd).map fun x => #[(vec x (-12) 10, 1), (vec x 0 26, 3 / 5), (vec x 12 10, 1)]⟩
  let barrel := block (vec (-12) (-12) 0) (vec 12 12 26) ∩ (← arch.side o)
  return barrel ∩ (← barrel.turned 0 1)

def volume (_ : Unit) : Val := 5760 + 8 * (882 - 648)

def area (_ : Unit) : Val := 576 + 960 + 8 * 90

end BrepBench.nurbs.groin_vault
