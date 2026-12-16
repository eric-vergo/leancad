import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.sector_rim_distance_angle

/-- A spherical sector's rim chamfered 2 along the cone, at 45° to it. -/
def solid (_ : Unit) : Res Solid :=
  (ball o 5 ∩ prim [(.cone o zAxis (9 / 16), false)] none).bevelled (fun _ => true) cones (bevel 2 45)

def volume (_ : Unit) : Val :=
  -- The cone's side runs `b` from the apex at angle `α`. Then the chamfer runs `s` at 45° to it, and `γ` is the
  -- angle it spans.
  let R : Surd := 5
  let b : Surd := 3
  let (cα, sα) : Surd × Surd := (4 / 5, 3 / 5)
  let θ := √2 / 2
  let t := b * θ / R
  let (cγ, sγ) := (θ * √(1 - t ^ 2) + θ * t, θ * √(1 - t ^ 2) - θ * t)
  let s := R * sγ / θ
  let ρ0 := b * sα
  let ρ1 := R * (sα * cγ - cα * sγ)
  let h := R * (1 - (cα * cγ + sα * sγ))
  π * ρ0 ^ 2 * (b * cα) / 3 + π * s * (cα * θ + sα * θ) * (ρ0 ^ 2 + ρ0 * ρ1 + ρ1 ^ 2) / 3 + π * h ^ 2 * (3 * R - h) / 3

def area (_ : Unit) : Val :=
  -- The cone's side runs `b` from the apex at angle `α`. Then the chamfer runs `s` at 45° to it, and `γ` is the
  -- angle it spans.
  let R : Surd := 5
  let b : Surd := 3
  let (cα, sα) : Surd × Surd := (4 / 5, 3 / 5)
  let θ := √2 / 2
  let t := b * θ / R
  let (cγ, sγ) := (θ * √(1 - t ^ 2) + θ * t, θ * √(1 - t ^ 2) - θ * t)
  let s := R * sγ / θ
  let ρ0 := b * sα
  let ρ1 := R * (sα * cγ - cα * sγ)
  let h := R * (1 - (cα * cγ + sα * sγ))
  π * ρ0 * b + π * (ρ0 + ρ1) * s + 2 * π * R * h

end BrepBench.chamfer.sector_rim_distance_angle
