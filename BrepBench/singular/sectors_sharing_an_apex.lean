import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.singular.sectors_sharing_an_apex

/-- Two spherical sectors sharing an apex. -/
def solid (_ : Unit) : Res Solid :=
  let cone := fun (a : P3) => prim [(.cone o a 1, false)] none
  .ok (ball o 10 ∩ cone zAxis ∩ cone (vec (root 3) 0 1))

def volume (_ : Unit) : Val :=
  let R : Surd := 10
  let ψ : Val := acos (1 / √3)
  let Ω : Val := π - 2 * √2 * ψ
  R ^ 3 * Ω / 3

def area (_ : Unit) : Val :=
  let R : Surd := 10
  let ψ : Val := acos (1 / √3)
  R ^ 2 * (π - √2 * ψ)

end BrepBench.singular.sectors_sharing_an_apex
