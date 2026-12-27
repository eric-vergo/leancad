import Examples.Dial

/-!
# Engraving a dial with a raised tool

The tool cuts through the half-unit cap. The backing disc remains whole.
The tool extends beyond the top of the cap, so the recess opens at the face.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Dial

/-- The upper half-unit of the dial blank, at the same radius as the backing disc. -/
def cap (n : Nat) : Solid :=
  Solid.cylinder (vec 0 0 0) (vec 0 0 (.ofRat (1 / 2))) (.ofRat (n + 2 : Nat))

/-- Cut the lettering of the raised tool through the cap and back it with the disc. -/
def engrave (n : Nat) (tool : Solid) : Solid :=
  disc n ∪ (cap n \ tool)

end LeanKernel.Dial
