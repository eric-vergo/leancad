import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.pocket_floor_round_as_tight_as_its_corners

/-- A pocket's floor filleted as tightly as its corners. -/
def solid (_ : Unit) : Res Solid := do
  let pocket ← drawnRound [((-25, -15), 4), ((25, -15), 4), ((25, 15), 4), ((-25, 15), 4)] 6 17
  (block (vec (-40) (-30) 0) (vec 40 30 16) \ pocket).filleted (atHeight 6) 4

def volume (_ : Unit) : Val :=
  let X : Surd := 80
  let Y : Surd := 60
  let Z : Surd := 16
  let a : Surd := 50
  let b : Surd := 30
  let ρ : Surd := 4
  let S : Val := a * b - (4 - π) * ρ ^ 2
  let h : Surd := 10
  let r : Surd := 4
  let L : Surd := 2 * (a - 2 * ρ) + 2 * (b - 2 * ρ)
  X * Y * Z - S * h + (1 - π / 4) * r ^ 2 * L + 4 * π * r ^ 3 / 12

def area (_ : Unit) : Val :=
  let X : Surd := 80
  let Y : Surd := 60
  let a : Surd := 50
  let b : Surd := 30
  let ρ : Surd := 4
  let S : Val := a * b - (4 - π) * ρ ^ 2
  let Z : Surd := 16
  let L : Surd := 2 * (a - 2 * ρ) + 2 * (b - 2 * ρ)
  let h : Surd := 10
  let r : Surd := 4
  2 * (X * Y) - S + 2 * (X + Y) * Z + (L + 2 * π * ρ) * (h - r) + (a - 2 * r) * (b - 2 * r) + π * r / 2 * L + 2 * π * r ^ 2

end BrepBench.fillet.pocket_floor_round_as_tight_as_its_corners
