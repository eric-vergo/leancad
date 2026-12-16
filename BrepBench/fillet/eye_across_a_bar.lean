import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.eye_across_a_bar

/-- An eye across a bar, its roots filleted flush with the bar's sides. -/
def solid (_ : Unit) : Res Solid :=
  (block (vec (-40) (-8) (-5)) (vec 40 8 5) ∪ Solid.cylinder (vec 0 (-8) 0) (vec 0 8 0) 14).filleted
    (fun p => p.x * p.x = 171 && p.z * p.z = 25) 3

def volume (_ : Unit) : Val :=
  let w : Surd := 16
  let ℓ : Surd := 40
  let h : Surd := 5
  let R : Surd := 14
  let r : Surd := 3
  let c : Surd := √((R + r) ^ 2 - (h + r) ^ 2)
  let φ : Val := acos (1 / √(1 + (c / (h + r)) ^ 2))
  let A : Val := 4 * ℓ * h + 2 * c * (r - h) + 2 * (R ^ 2 - r ^ 2) * φ
  w * A

def area (_ : Unit) : Val :=
  let ℓ : Surd := 40
  let h : Surd := 5
  let R : Surd := 14
  let r : Surd := 3
  let c : Surd := √((R + r) ^ 2 - (h + r) ^ 2)
  let φ : Val := acos (1 / √(1 + (c / (h + r)) ^ 2))
  let A : Val := 4 * ℓ * h + 2 * c * (r - h) + 2 * (R ^ 2 - r ^ 2) * φ
  let w : Surd := 16
  let P : Val := 4 * h + 4 * (ℓ - c) + 4 * (R + r) * φ
  2 * A + w * P

end BrepBench.fillet.eye_across_a_bar
