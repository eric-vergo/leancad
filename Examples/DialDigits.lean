import LeanKernel.Ops

/-!
# A seven-segment font in the dial window

Three horizontal and four vertical bars fit inside the unit-by-two window. A digit is
a union of raised rectangular prisms, with a small gap between neighbouring bars.

Authors: Eric Vergo and GPT-6.3 Astra
-/

namespace LeanKernel.Dial.DialDigits

/-- The lower left and upper right corners of a bar, in the coordinates of one window. -/
structure Rect where
  left : Rat
  bottom : Rat
  right : Rat
  top : Rat

/-- Clockwise from the top, with the middle bar last. -/
def rect : Fin 7 → Rect
  | 0 => ⟨2/10, 8/10, 8/10, 9/10⟩
  | 1 => ⟨8/10, 1/10, 9/10, 7/10⟩
  | 2 => ⟨8/10, -7/10, 9/10, -1/10⟩
  | 3 => ⟨2/10, -9/10, 8/10, -8/10⟩
  | 4 => ⟨1/10, -7/10, 2/10, -1/10⟩
  | 5 => ⟨1/10, 1/10, 2/10, 7/10⟩
  | 6 => ⟨2/10, -1/20, 8/10, 1/20⟩

/-- The rectangular prism standing on one bar, one unit high. -/
def bar (i : Fin 7) : Solid :=
  let r := rect i
  Solid.block (vec (.ofRat r.left) (.ofRat r.bottom) 0) (vec (.ofRat r.right) (.ofRat r.top) 1)

/-- The bars for each decimal character. Other characters are blank. -/
def segments : Char → List (Fin 7)
  | '0' => [0, 1, 2, 3, 4, 5]
  | '1' => [1, 2]
  | '2' => [0, 1, 3, 4, 6]
  | '3' => [0, 1, 2, 3, 6]
  | '4' => [1, 2, 5, 6]
  | '5' => [0, 2, 3, 5, 6]
  | '6' => [0, 2, 3, 4, 5, 6]
  | '7' => [0, 1, 2]
  | '8' => [0, 1, 2, 3, 4, 5, 6]
  | '9' => [0, 1, 2, 3, 5, 6]
  | _ => []

/-- The raised numeral for character `c`, ready for placement on the disc. -/
def glyph (c : Char) : Solid := Solid.unions ((segments c).map bar)

end LeanKernel.Dial.DialDigits
