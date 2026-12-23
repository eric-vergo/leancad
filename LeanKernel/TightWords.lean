import LeanKernel.Tight

/-!
# How sure a computed volume is, in words

What a user reads of a volume says what its bounds rest on. Where nothing else is known it is `standing`. For the lofts for which a
theorem says that the volume lies between the bounds, `Loft.stated` gives another word.

## Main definitions

* `LeanKernel.Tight.standing`: what the bounds rest on.
* `LeanKernel.Tight.Answer.line`: a volume with its bounds and what they rest on.

## Tags

volume, bounds, label
-/

namespace LeanKernel.Tight

/-- What the bounds on a volume rest on, in words. -/
def standing : String := "computed bounds, not proved"

/-- The volume with its bounds and what they rest on, which is `standing` unless it is given:
`volume 12.5664 ± 0.0005 (computed bounds, not proved)`. Bounds further
apart than a hundredth of the volume are not written as a result but as what they are: `volume between 79000 and 139000 (the
bounds are wide; computed bounds, not proved)`. -/
def Answer.line (a : Answer) (standing : String := standing) : String :=
  let wide := a.hi - a.lo
  if wide * 100 ≤ a.lo then s!"volume {a.told} ({standing})" else
    -- The last place written is worth between a hundredth and a tenth of what is open.
    let place := fun (d : Int) => if d ≥ 0 then mkRat 1 (10 ^ d.toNat) else ((10 ^ (-d).toNat : Nat) : Rat)
    let start : Int := -((wide.num.natAbs.log2 : Int) - wide.den.log2 + 1) * 3 / 10
    let d := (List.range 5).foldl (fun (d : Int) _ => if place d * 10 > wide then d + 1 else d) start
    let lo := (a.lo / place d).floor
    let hi := (a.hi / place d).ceil
    if wide ≤ 0 then s!"volume {a.told} ({standing})"
    else s!"volume between {decimal lo d} and {decimal hi d} (the bounds are wide; {standing})"

end LeanKernel.Tight
