import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.draft.t_block_sides_drafted_until_its_bar_and_stem_close

/-- A T-block with its sides drafted until they close over its bar and its stem. -/
def solid (_ : Unit) : Res Solid :=
  let left := halfSpace (vec 1 0 0) 7 ∩ halfSpace (vec 0 (-1) 0) (-4)
  let right := halfSpace (vec (-1) 0 0) (-13) ∩ halfSpace (vec 0 (-1) 0) (-4)
  ((block o (vec 20 16 8)).diff left |>.diff right) |> lean upright 0 45

def volume (_ : Unit) : Val := 512 / 3 + 34 / 3

def area (_ : Unit) : Val :=
  let A₀ : Surd := 152
  A₀ + A₀ / sind 45

end BrepBench.draft.t_block_sides_drafted_until_its_bar_and_stem_close
