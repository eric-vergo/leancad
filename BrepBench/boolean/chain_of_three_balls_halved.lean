import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.chain_of_three_balls_halved

/-- A chain of three spheres halved through their centers. -/
def solid (_ : Unit) : Res Solid := .ok (chainOfThreeBalls ∩ halfSpace (vec 0 0 (-1)) 0)

def volume (_ : Unit) : Val := (4 * π * (5 ^ 3 + 4 ^ 3 + 3 ^ 3) / 3 - π * (6 / 7) ^ 2 * (3 * 5 - 6 / 7) / 3 - π * (8 / 7) ^ 2 * (3 * 4 - 8 / 7) / 3 - π * (4 / 5) ^ 2 * (3 * 4 - 4 / 5) / 3 - π * (6 / 5) ^ 2 * (3 * 3 - 6 / 5) / 3) / 2

def area (_ : Unit) : Val :=
  let S : Val := 4 * π * (5 ^ 2 + 4 ^ 2 + 3 ^ 2) - 2 * π * 5 * 6 / 7 - 2 * π * 4 * 8 / 7 - 2 * π * 4 * 4 / 5 - 2 * π * 3 * 6 / 5
  let a : Surd := 29 / 7
  let b : Surd := 20 / 7
  let L₁ : Val := 5 ^ 2 * acos (a / 5) - a * √(5 ^ 2 - a ^ 2) + 4 ^ 2 * acos (b / 4) - b * √(4 ^ 2 - b ^ 2)
  let c : Surd := 16 / 5
  let d : Surd := 9 / 5
  let L₂ : Val := 4 ^ 2 * acos (c / 4) - c * √(4 ^ 2 - c ^ 2) + 3 ^ 2 * acos (d / 3) - d * √(3 ^ 2 - d ^ 2)
  S / 2 + π * (5 ^ 2 + 4 ^ 2 + 3 ^ 2) - L₁ - L₂

end BrepBench.boolean.chain_of_three_balls_halved
