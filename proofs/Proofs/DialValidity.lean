import Proofs.DialTurn
import Proofs.Kinds
import Proofs.WellFormed

/-!
# Acceptance of dial marks

A plane needs a nonzero normal. A wall made by extruding a curve needs two independent
directions. The turn preserves both conditions. The result concerns the executable check
`Solid.no` on the recipe after placement.
-/

namespace LeanKernel.Dial

/-- The surfaces admitted on the relief. -/
def wallFace : Surf → Bool
  | .plane .. | .trough .. | .wall .. | .tube .. => true
  | _ => false

/-- Every constraint uses a plane or an extruded curve. -/
def PlanesWalls (s : Solid) : Prop := s.surfsOf.all wallFace

/-- Any pitch the kernel can write in roots gives valid frames at every position. -/
def Frames : Prop :=
  ∀ {n : ℕ}, (rooted (360 / (n : ℚ))).isSome →
    ∀ k : Fin n, (place k (.prim [] none)).toOption.isSome

/-- Acceptance of the mark passes to its placement. -/
def Valid : Prop :=
  ∀ {n : ℕ} {k : Fin n} {s t : Solid}, PlanesWalls s → s.no = none →
    place k s = .ok t → t.no = none

end LeanKernel.Dial
