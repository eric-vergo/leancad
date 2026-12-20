import LeanKernel.Brep

/-!
# A memo of curves changes no boundary

`Brep.makeWith` builds a boundary as `Brep.make` does, but reads the curves of a pair of surfaces from a memo where the
memo holds them. In this file we state that, from a sound memo, it gives what `make` gives, and that the memo it
returns is sound again, so that a caller can keep it from one boundary to the next.

## Main statements

* `LeanKernel.Spec.makeWithMake`: from a sound memo, `makeWith` gives the boundary, or the refusal, that `make` gives.
* `LeanKernel.Spec.makeWithSound`: the memo that `makeWith` returns with a boundary is sound.

## Tags

memo, cache, boundary
-/

namespace LeanKernel

namespace Spec

/-- From a sound memo `m`, `Brep.makeWith m s` gives the boundary of `s`, or the refusal, that `Brep.make s` gives. -/
def makeWithMake : Prop := ∀ (m : Brep.Memo) (s : Solid), m.Sound → (Brep.makeWith m s).map Prod.fst = Brep.make s

/-- From a sound memo `m`, the memo that `Brep.makeWith m s` returns with a boundary is sound. -/
def makeWithSound : Prop := ∀ (m m' : Brep.Memo) (s : Solid) (b : Brep), m.Sound →
  Brep.makeWith m s = .ok (b, m') → m'.Sound

end Spec

/-- The hypothesis of both statements can be met: an empty memo is sound. -/
example : ({ limit := 64 } : Brep.Memo).Sound := fun _ _ _ h => by simp at h

end LeanKernel
