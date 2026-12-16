import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.bar_plunged_aslant_into_plate

/-- A square bar, standing on one edge, pushed obliquely up into a plate and stopped inside it. -/
def solid (_ : Unit) : Res Solid :=
  do
    let bar : List P3 := [6, 14].flatMap fun x => [vec x 0 (-7), vec x 1 (-6), vec x 0 (-5), vec x (-1) (-6)]
    return block (vec 0 (-5) 0) (vec 20 5 4) \ slidHull bar (vec 2.4 0 (8 * √(0.91 : Surd)))

def volume (_ : Unit) : Val :=
  -- How high the bar's centre reaches, how far it moves up, and how far across per unit up.
  let h : Surd := 8 * √0.91
  let top := h - 6
  let s := 2.4 / h
  -- At offset `y`, the bar extends `w = 1 - |y|` up and down, and the region it sweeps there has area
  -- `8 (top + w) + 2 w s top`.
  800 - (16 * top + 8 + 2 * s * top)

def area (_ : Unit) : Val :=
  -- How high the bar's centre reaches, how far it moves up, and how far across per unit up.
  let h : Surd := 8 * √0.91
  let top := h - 6
  let s := 2.4 / h
  -- The opening, then the bar's upper sides, its end, and the walls traced by its side edges and by the edges of its ends.
  640 - (16 + 2 * s) + 16 * √2 + 2 + 16 * top + 4 * top / h * √(h ^ 2 + 2 * 2.4 ^ 2)

end BrepBench.swept.bar_plunged_aslant_into_plate
