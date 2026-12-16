import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.boss_on_a_lobe_of_the_same_radius

/-- A boss on a lobe of the same radius. -/
def solid (_ : Unit) : Res Solid := .ok <|
  let m : Surd := 30 - 2 * root 39                 -- The blend arcs' centres.
  let t : P2 := (m + ratio 3 8 * (30 - m), ratio 25 4)   -- The point where a blend is tangent to a lobe.
  let waist := extrude [(-t.1, -t.2), (t.1, -t.2), (30, 0), (t.1, t.2), (-t.1, t.2), (-30, 0)] 0 10
  -- On each long side, only the corners beyond the blends' centres belong to the waist.
  let gap := fun (s : Surd) => extrude [(-m, 4 * s), (m, 4 * s), (m, 7 * s), (-m, 7 * s)] 0 10
  let blend := fun (x y : Surd) => drill x y 6 0 10
  let plate := unions [cuts waist [gap 1, gap (-1), blend m 10, blend (-m) 10, blend m (-10), blend (-m) (-10)],
    drill 30 0 10 0 10, drill (-30) 0 10 0 10]
  plate ∪ drill 30 0 10 0 30

def volume (_ : Unit) : Val :=
  let w : Surd := 4
  let m : Surd := 30
  let R : Surd := 10
  let ρ : Surd := 6
  let b : Surd := m - (R + ρ) * √(1 - (5 / 8) ^ 2)
  let β : Val := acos √(1 - (5 / 8) ^ 2)
  let A : Val := 4 * (w * b) + 4 * ρ * (w + ρ) * √(1 - (5 / 8) ^ 2) - ρ ^ 2 * (π - 2 * β) - 2 * ρ ^ 2 * √(1 - √(1 - (5 / 8) ^ 2) ^ 2) * √(1 - (5 / 8) ^ 2) + 2 * π * R ^ 2 - 2 * R ^ 2 * β + 2 * R ^ 2 * √(1 - √(1 - (5 / 8) ^ 2) ^ 2) * √(1 - (5 / 8) ^ 2)
  let t : Surd := 10
  let H : Surd := 30
  A * t + π * R ^ 2 * (H - t)

def area (_ : Unit) : Val :=
  let w : Surd := 4
  let m : Surd := 30
  let R : Surd := 10
  let ρ : Surd := 6
  let b : Surd := m - (R + ρ) * √(1 - (5 / 8) ^ 2)
  let β : Val := acos √(1 - (5 / 8) ^ 2)
  let A : Val := 4 * (w * b) + 4 * ρ * (w + ρ) * √(1 - (5 / 8) ^ 2) - ρ ^ 2 * (π - 2 * β) - 2 * ρ ^ 2 * √(1 - √(1 - (5 / 8) ^ 2) ^ 2) * √(1 - (5 / 8) ^ 2) + 2 * π * R ^ 2 - 2 * R ^ 2 * β + 2 * R ^ 2 * √(1 - √(1 - (5 / 8) ^ 2) ^ 2) * √(1 - (5 / 8) ^ 2)
  let P : Val := 4 * (b + ρ * (π / 2 - β) + R * (π - β))
  let t : Surd := 10
  let H : Surd := 30
  2 * A + P * t + 2 * π * R * (H - t)

end BrepBench.boolean.boss_on_a_lobe_of_the_same_radius
