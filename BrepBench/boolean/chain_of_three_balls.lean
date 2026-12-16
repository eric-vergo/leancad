import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.chain_of_three_balls

/-- A chain of three spheres. -/
def solid (_ : Unit) : Res Solid := .ok chainOfThreeBalls

def volume (_ : Unit) : Val := 4 * π * (5 ^ 3 + 4 ^ 3 + 3 ^ 3) / 3 - π * (6 / 7) ^ 2 * (3 * 5 - 6 / 7) / 3 - π * (8 / 7) ^ 2 * (3 * 4 - 8 / 7) / 3 - π * (4 / 5) ^ 2 * (3 * 4 - 4 / 5) / 3 - π * (6 / 5) ^ 2 * (3 * 3 - 6 / 5) / 3

def area (_ : Unit) : Val := 4 * π * (5 ^ 2 + 4 ^ 2 + 3 ^ 2) - 2 * π * 5 * 6 / 7 - 2 * π * 4 * 8 / 7 - 2 * π * 4 * 4 / 5 - 2 * π * 3 * 6 / 5

end BrepBench.boolean.chain_of_three_balls
