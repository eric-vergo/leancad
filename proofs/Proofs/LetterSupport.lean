import Proofs.LetterPrism
import Proofs.Reported
import Proofs.Points
import Examples.FaceText

/-!
# Material behind a lettering patch

The host check follows the original solid recipe. For a recess it shows that
there is material to cut throughout the rectangle at half depth. For a raised
word it shows that the space at that height is clear. The section theorem
therefore needs only the successful result of the operation.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Lettering

/-- A successful mark establishes the material or clearance needed at half depth. -/
def SupportedFace : Prop :=
  ∀ (host : Solid) (patch : Patch) (style : Style) (table : Table)
    (word : String) (result : Solid), mark host patch style table word = .ok result →
    window patch.width patch.height ⊆ available host patch style

/-- The section of the change is precisely the placed outline, including the
holes of each character. The stamps retain the string order and width checks. -/
def MarkSection : Prop :=
  ∀ (host : Solid) (patch : Patch) (style : Style) (table : Table)
    (word : String) (result : Solid), mark host patch style table word = .ok result →
    ∃ ss, Printed patch style table word ss ∧ changed host result patch style = row ss

/-- The rim of the O and the stroke of the I are cut. The centre of the O survives. -/
def CutWord : Prop :=
  ∃ result ss, mark Sample.plate Sample.top Sample.recess Sample.glyphs "OI" = .ok result ∧
    Printed Sample.top Sample.recess Sample.glyphs "OI" ss ∧
    changed Sample.plate result Sample.top Sample.recess = row ss ∧
    (3 / 2, 4) ∈ row ss ∧ (3, 4) ∉ row ss ∧ (13 / 2, 4) ∈ row ss

end LeanKernel.Lettering
