import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.parts.enclosure_with_corner_posts

/-- The lower half of an enclosure: a block with rounded vertical edges, hollowed to a wall 2 thick open at its top,
with a post in each corner round, on the round's axis and of its radius, and a blind hole in each post. -/
def solid (_ : Unit) : Res Solid := do
  let box ← drawnRound [((-40, -25), 6), ((40, -25), 6), ((40, 25), 6), ((-40, 25), 6)] 0 25
  let hollow ← box.hollowed 2 top
  let corners : List (Surd × Surd) := [(34, 19), (-34, 19), (-34, -19), (34, -19)]
  return cuts (corners.foldl (fun s (x, y) => s ∪ drill x y 4 2 20) hollow) (corners.map fun (x, y) => drill x y 1.5 10 21)

def volume (_ : Unit) : Val :=
  25 * (4000 - 36 * (4 - π)) - 23 * (3496 - 16 * (4 - π)) + 4 * 16 * π * 18 - 4 * (9 / 4) * π * 10

def area (_ : Unit) : Val :=
  2 * (4000 - 36 * (4 - π)) + 25 * (212 + 12 * π) + 23 * (212 + 8 * π) + 18 * 4 * (6 * π - 2 * π) + 4 * 3 * π * 10

end BrepBench.parts.enclosure_with_corner_posts
