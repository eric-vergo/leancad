import Examples.DialCell
import Examples.DialTurn

/-!
# A dial with raised characters

Each relief is placed by one exact turn and united with the disc. The dial has radius
two more than the number of positions. A mark occupies a window one unit wide and two
high, one unit above the face of the disc.

## Main definitions

* `LeanKernel.Dial.make` builds a dial from any collection of raised shapes.
* `LeanKernel.Dial.numerals` looks up the digit characters used by Lean.
* `LeanKernel.Dial.fromOutlines` extrudes the polygons before placing them.

Authors: Eric Vergo and GPT-6.3 Astra
-/

namespace LeanKernel.Dial

variable {n : Nat}

/-- A disc one unit thick. Its top face lies in the plane z = 0. -/
def disc (n : Nat) : Solid :=
  Solid.cylinder (vec 0 0 (-1)) (vec 0 0 0) (.ofRat (n + 2 : Nat))

/-- Add the reliefs one by one. A failed placement refuses the dial. -/
def lay (g : Fin n → Solid) : List (Fin n) → Res Solid
  | [] => .ok (disc n)
  | i :: is => do
    let s ← place i (g i)
    let rest ← lay g is
    return s ∪ rest

/-- One seat for each element of `Fin n`. -/
def make (g : Fin n → Solid) : Res Solid :=
  match (disc n).no with
  | some why => .error why
  | none => lay g (List.finRange n)

/-- One polygon per seat, given by its first point and remaining vertices. -/
def fromOutlines (g : Fin n → Solid.P2 × List Solid.P2) : Res Solid :=
  make fun k => polygon (g k).1 (g k).2

/-- Use the typeface's outline for the character that Lean uses at this position. -/
def numerals (n : Nat) (font : Char → Solid) : Res Solid :=
  make fun k : Fin n => font k.val.digitChar

/-- A recipe returned by `checked` has passed the surface checks on all the
unplaced letters and on the assembled dial. -/
def checked (g : Fin n → Solid) : Res Solid :=
  match (List.finRange n).findSome? (fun k => (g k).no) with
  | some why => .error why
  | none =>
    match make g with
    | .error why => .error why
    | .ok d => match d.no with
      | some why => .error why
      | none => .ok d

end LeanKernel.Dial
