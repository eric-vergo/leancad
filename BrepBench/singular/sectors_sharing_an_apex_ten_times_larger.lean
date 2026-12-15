import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.singular.sectors_sharing_an_apex_ten_times_larger

/-- Two spherical sectors ten times larger sharing an apex. -/
def solid (_ : Unit) : Res Solid :=
  let cone := fun (a : P3) => prim [(.cone o a 1, false)] none
  .ok (ball o 100 ∩ cone zAxis ∩ cone (vec (root 3) 0 1))

def volume (_ : Unit) : Val :=
  let R : Surd := 100
  let ψ : Val := acos (1 / √3)
  let Ω : Val := π - 2 * √2 * ψ
  R ^ 3 * Ω / 3

def area (_ : Unit) : Val :=
  let R : Surd := 100
  let ψ : Val := acos (1 / √3)
  R ^ 2 * (π - √2 * ψ)

end BrepBench.singular.sectors_sharing_an_apex_ten_times_larger
