import LeanKernel.Lettering
import Proofs.LetterShapes
import Proofs.Similar
import Proofs.WellFormed
import Proofs.Stroke

/-!
# Reading raised and cut text at half depth

The observation uses only the face coordinates, the depth and the two solids.
The predicted shapes come from the contour regions of the characters, in
string order. Each component loses its own holes before the union is taken.

## Main statements

* `half_depth` gives the exact change at half depth for any successful mark.
* `on_face` gives the whole outline when the face has material to cut or room
  for the relief at the observed depth.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Lettering

/-- The planar region of one character, with its holes and islands. -/
def ink (s : Stamp) : Set (ℝ × ℝ) := {q | ∃ o ∈ s.parts, q ∈ shape o}

/-- The placed regions of the characters. -/
def row (ss : List Stamp) : Set (ℝ × ℝ) := {q | ∃ s ∈ ss, q ∈ ink s}

/-- The observation height is negative inside the part and positive above it. -/
def level (style : Style) : ℚ :=
  match style.role with
  | .cut => -style.depth / 2
  | .raised => style.depth / 2

/-- The coordinates of the point being read at half depth in the given frame. -/
noncomputable def sample (patch : Patch) (style : Style) (q : ℝ × ℝ) : Space :=
  let f := patch.frame
  f.o.toSpace + q.1 • f.i.toSpace + q.2 • f.j.toSpace + (level style : ℝ) • f.k.toSpace

/-- The points at the chosen level where the host has material to remove
or room to add material. -/
def available (host : Solid) (patch : Patch) (style : Style) : Set (ℝ × ℝ) :=
  {q | match style.role with
    | .cut => sample patch style q ∈ host.points
    | .raised => sample patch style q ∉ host.points}

/-- The actual points removed or added, in the coordinates of the face. -/
def changed (host result : Solid) (patch : Patch) (style : Style) : Set (ℝ × ℝ) :=
  {q | match style.role with
    | .cut => sample patch style q ∈ host.points \ result.points
    | .raised => sample patch style q ∈ result.points \ host.points}

/-- The stamps record the characters and their positions. Each uses the
checked contours from the table and obeys the physical width bound. -/
def Printed (patch : Patch) (style : Style) (table : Table) (word : String)
    (ss : List Stamp) : Prop :=
  layout patch style table word = .ok ss ∧
  Ordered patch style table style.x word.toList ss ∧ ss.map Stamp.char = word.toList ∧
  (∀ s ∈ ss, Spacing s.loops style.least ∧ Solid.outlines (convert s.loops) = .ok s.parts) ∧
  row ss ⊆ window patch.width patch.height

/-- What changes at half depth, even without any assumption about the host. -/
def HalfDepth : Prop :=
  ∀ (host : Solid) (patch : Patch) (style : Style) (table : Table)
    (word : String) (result : Solid), mark host patch style table word = .ok result →
    ∃ ss, Printed patch style table word ss ∧
      changed host result patch style = row ss ∩ available host patch style

/-- Every character appears in the section on a patch with material to
remove or room to add material throughout the rectangle at the chosen level. -/
def OnFace : Prop :=
  ∀ (host : Solid) (patch : Patch) (style : Style) (table : Table)
    (word : String) (result : Solid), mark host patch style table word = .ok result →
    window patch.width patch.height ⊆ available host patch style →
    ∃ ss, Printed patch style table word ss ∧ changed host result patch style = row ss

end LeanKernel.Lettering
