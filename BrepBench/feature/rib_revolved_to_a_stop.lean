import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.feature.rib_revolved_to_a_stop

/-- A rib revolved about a hub until it meets a stop. -/
def solid (_ : Unit) : Res Solid :=
  let hub := drill 0 0 10 0 10
  let (c, s) := degrees 120
  let (c', s') := degrees 135
  let from_ := fun (c s : Surd) => halfSpace (vec s (-c) 0) 0
  let to := fun (c s : Surd) => halfSpace (vec (-s) c 0) 0
  let rib := revolve [(5, 0), (20, 0), (20, 4), (5, 4)] ∩ from_ 1 0 ∩ to c s
  .ok (hub ∪ (drill 0 0 25 0 10 ∩ from_ c s ∩ to c' s') ∪ rib)

def volume (_ : Unit) : Val :=
  let r : Surd := 10
  let H : Surd := 10
  let s : Surd := 25
  let c : Surd := 20
  let h : Surd := 4
  π * r ^ 2 * H + 15 / 360 * π * (s ^ 2 - r ^ 2) * H + 120 / 360 * π * (c ^ 2 - r ^ 2) * h

def area (_ : Unit) : Val := 8195 * π / 12 + 300

end BrepBench.feature.rib_revolved_to_a_stop
