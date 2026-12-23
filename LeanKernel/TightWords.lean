import LeanKernel.Tight

/-!
# How sure a computed volume is, in words

The functions that bound a volume, for a recipe (`Solid.volumeWithin`) and for a loft (`Loft.volume`), have no theorem that
says that the volume lies between their bounds. What a user reads says so, and it is said here alone.

## Main definitions

* `LeanKernel.Tight.standing`: what the bounds rest on.
* `LeanKernel.Tight.Answer.line`: a volume with its bounds and what they rest on.

## Tags

volume, bounds, label
-/

namespace LeanKernel.Tight

/-- What the bounds on a volume rest on, in words. -/
def standing : String := "computed bounds, not proved"

/-- The volume with its bounds and what they rest on: `volume 12.5664 ± 0.0005 (computed bounds, not proved)`. -/
def Answer.line (a : Answer) : String := s!"volume {a.told} ({standing})"

end LeanKernel.Tight
