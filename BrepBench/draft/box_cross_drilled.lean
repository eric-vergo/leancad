import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.draft.box_cross_drilled

/-- A box drilled across, then drafted where the hole comes out. -/
def solid (_ : Unit) : Res Solid :=
  (block o (vec 30 20 20) \ Solid.cylinder (vec (-10) 10 10) (vec 40 10 10) 4) |> lean (fun s => facing (vec 1 0 0) 30 s || facing (vec (-1) 0 0) 0 s) 0 8

def volume (_ : Unit) : Val :=
  let b : Surd := 20
  let a : Surd := 30
  let H : Surd := 20
  let t : Surd := tand 8
  let r : Surd := 4
  let z₀ : Surd := 10
  b * (a * H - t * H ^ 2) - π * r ^ 2 * (a - 2 * t * z₀)

def area (_ : Unit) : Val :=
  let a : Surd := 30
  let b : Surd := 20
  let t : Surd := tand 8
  let H : Surd := 20
  let r : Surd := 4
  let z₀ : Surd := 10
  a * b + b * (a - 2 * (t * H)) + 2 * (a * H - t * H ^ 2) + 2 * (b * H) / cosd 8 - 2 * π * r ^ 2 / cosd 8 + 2 * π * r * (a - 2 * t * z₀)

end BrepBench.draft.box_cross_drilled
