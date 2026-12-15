import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.draft.l_block_sides_drafted_until_its_arms_close

/-- An L-block with its sides drafted until they close over its arms. -/
def solid (_ : Unit) : Res Solid :=
  let corner := halfSpace (vec (-1) 0 0) (-5) ∩ halfSpace (vec 0 (-1) 0) (-5)
  (block o (vec 20 15 8)).diff corner |> lean upright 0 30

def volume (_ : Unit) : Val := 2125 * √3 / 12

def area (_ : Unit) : Val :=
  let A₀ : Surd := 150
  A₀ + A₀ / sind 30

end BrepBench.draft.l_block_sides_drafted_until_its_arms_close
