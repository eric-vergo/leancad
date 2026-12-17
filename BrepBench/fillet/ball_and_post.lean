import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.ball_and_post

/-- A post sticking out of a ball, filleted where it meets the ball. -/
def solid (_ : Unit) : Res Solid := (ball o 10 ∪ drill 0 0 4 0 15).filleted (fun p => p.z = root 84) 2

def volume (_ : Unit) : Val := 2000 * π / 3 + 240 * π + 312 * √3 * π - 8 * π ^ 2

def area (_ : Unit) : Val := 336 * π + 48 * √3 * π + 8 * π ^ 2

end BrepBench.fillet.ball_and_post
