import Examples.FaceText

/-!
# Lettering on two faces of a block

The O has a square opening. A space advances the second letter without making
a tool. All dimensions below are in the units of the block.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LetteringTests

open LeanKernel Lettering Lettering.Sample

/-- Test the rim, counter, blank and vertical bar at half depth. -/
private def printed (style : Style) (z : Surd) (ink : Bool) : Bool :=
  match mark plate top style glyphs "O I" with
  | .error _ => false
  | .ok s =>
    let has := fun x => s.holds (vec x 4 z)
    s.no.isNone && has (3 / 2) == ink && has 3 != ink && has 7 != ink &&
      has (19 / 2) == ink && s.holds (vec (19 / 2) 4 (-3 / 2))

/-- The front face reads to the right and up, with the tool projecting towards negative y. -/
private def front : Bool :=
  let host := Solid.block (vec 0 0 0) (vec 16 2 8)
  match mark host ⟨FaceFrame.xz, 16, 8, 2⟩ relief glyphs "I" with
  | .error _ => false
  | .ok s => s.holds (vec (3 / 2) (-1 / 2) 4) && !s.holds (vec 4 (-1 / 2) 4)

/-- Distinguish refusals by their cause. -/
private def refuses (host : Solid) (p : Lettering.Patch) (style : Style) (s reason : String) : Bool :=
  match mark host p style glyphs s with
  | .ok _ => false
  | .error why => why.why.contains reason

example : printed relief (1 / 2) true = true := by decide +kernel
example : printed recess (-1 / 2) false = true := by decide +kernel
example : front = true := by decide +kernel

#guard refuses plate top relief "OX" "no outline"
#guard refuses plate top relief "    " "visible character"
#guard refuses plate top { relief with x := 12 } "OI" "beyond the face"
#guard refuses plate top { relief with y := 5 } "I" "outside the face"
#guard refuses plate top { relief with least := 3 / 2, gap := 2 } "I" "stroke"
#guard refuses plate top { relief with least := 3 / 2, gap := 2 } "O" "stroke"
#guard refuses plate top { recess with depth := 2 } "I" "reach the back"
#guard refuses plate { top with frame := FaceFrame.xy.offset 1 } relief "I" "clearance"
#guard refuses plate { top with frame := FaceFrame.xy.offset (-1), back := 1 } relief "I" "clearance"
#guard refuses plate { top with frame := { top.frame with k := -top.frame.k } } relief "I" "right-handed"

-- A void lying strictly between the four corners breaks the backing.
private def hole := Solid.block (vec 1 3 (-1)) (vec 2 5 1)
#guard refuses (plate \ hole) top recess "I" "clearance"

-- A flipped side keeps only points strictly beyond its plane. It cannot
-- supply the upper surface of the backing even if all lower points pass.
private def missingTop : Solid := .prim [(.plane (vec 0 0 (-1)) 0, true)] none
#guard refuses (plate ∩ missingTop) top recess "I" "clearance"

end LetteringTests
