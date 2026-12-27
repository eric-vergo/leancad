import LeanKernel.Lettering

/-!
# Two letters for a rectangular face

The O has a square opening. A space advances the next letter without adding
an outline. Each coordinate in the table is a fraction of the text height.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Lettering.Sample

private def rectangle (l b r t : Rat) : List (Rat × Rat) :=
  [(l, b), (r, b), (r, t), (l, t)]

/-- Two straight-sided letters and a space. -/
def glyphs : Table
  | 'O' => some ⟨1, [rectangle 0 0 1 1, (rectangle (1 / 4) (1 / 4) (3 / 4) (3 / 4)).reverse]⟩
  | 'I' => some ⟨1 / 4, [rectangle 0 0 (1 / 4) 1]⟩
  | ' ' => some ⟨1 / 2, []⟩
  | _ => none

/-- A plate two units thick with its top face in the xy plane. -/
def plate : Solid := Solid.block (vec 0 0 (-2)) (vec 16 8 0)

/-- The full upper face. -/
def top : Patch := ⟨FaceFrame.xy, 16, 8, 2⟩

/-- Four units tall, one unit above the face, one unit between letters. -/
def relief : Style := ⟨4, 1, 1, 1, 2, 1, .raised⟩

/-- The same layout cut into the top half of the plate. -/
def recess : Style := { relief with role := .cut }

end LeanKernel.Lettering.Sample
