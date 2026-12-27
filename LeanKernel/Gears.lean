import LeanKernel.GearRack

/-!
# Gears of every type

In this file we define the functions by which a part asks for a gear. Each puts its numbers into a `Gear.Spec`, which is refused with the reason
where there is no such gear. Where a gear stands and what its numbers mean is told in `LeanKernel/GearSpec.lean`. Beside these there is
`Gear.spur`, whose flanks are arcs, so that its edges can be rounded.

A second gear is brought to its place by `Gear.Spec.meets`.

Racks are ordinary solids. Where surfaces are not made yet, numbers that fit are refused as `unsupported`.

## Main definitions

* `LeanKernel.Gear.toothed`, `LeanKernel.Gear.ring`, `LeanKernel.Gear.rack`, `LeanKernel.Gear.bevel`, `LeanKernel.Gear.worm`,
  `LeanKernel.Gear.wormWheel`: the gears.
* `LeanKernel.Gear.toothedSpec` and the others with this ending: their numbers alone.

## Tags

gear, helical, herringbone, ring gear, rack, bevel gear, worm
-/

namespace LeanKernel.Gear

/-- A gear whose numbers fit, before there are surfaces for its type. -/
private def notMade {α : Type} (g : Spec) : Res α := do
  let g ← g.checked
  refuse .unsupported s!"{g.told}: its numbers fit, but its surfaces are not made yet"

/-- The numbers of `toothed`. -/
def toothedSpec (module : Surd) (teeth : Nat) (width : Surd) (bore : Surd := 0) (pressure : Rat := 20) (backlash : Surd := 0) (helix : Rat := 0)
    (hand : Approx.Hand := .right) (double : Bool := false) (shift : Option Rat := none) (mate : Option Mate := none) : Spec :=
  { kind := .external, teeth, module, width, bore, pressure, backlash, angle := helix, hand, double, mate,
    shift := shift.getD (shiftFor teeth pressure helix) }

/-- `toothed module teeth width` is a gear with involute teeth on its outside: a spur gear, with the angle `helix` a helical one, and with `double`
a herringbone one. With 6 teeth or more it is given the profile shift that it needs (`shiftFor`), unless `shift` tells another one. `mate` tells the
teeth and the shift of the gear that it runs with. It matters where one of the two has a shift: then the tips are cut to suit. -/
def toothed (module : Surd) (teeth : Nat) (width : Surd) (bore : Surd := 0) (pressure : Rat := 20) (backlash : Surd := 0) (helix : Rat := 0)
    (hand : Approx.Hand := .right) (double : Bool := false) (shift : Option Rat := none) (mate : Option Mate := none) : Res Loft.Built :=
  Res.during "Gear.toothed" <| notMade (toothedSpec module teeth width bore pressure backlash helix hand double shift mate)

/-- The numbers of `ring`. -/
def ringSpec (module : Surd) (teeth pinion : Nat) (width outer : Surd) (pressure : Rat := 20) (backlash : Surd := 0) (helix : Rat := 0)
    (hand : Approx.Hand := .right) (double : Bool := false) (shift : Option Rat := none) (pinionShift : Option Rat := none) : Spec :=
  let given := pinionShift.getD (shiftFor pinion pressure helix)
  { kind := .ring outer, teeth, module, width, pressure, backlash, angle := helix, hand, double, shift := shift.getD given,
    mate := some { teeth := pinion, shift := given } }

/-- `ring module teeth pinion width outer` is a ring of the outer diameter `outer` with `teeth` teeth on its inside, for a gear of `pinion` teeth, or
more, that runs in it. Unless told, the ring has the same profile shift as that gear, so that their axes are `module * (teeth - pinion) / 2` apart. -/
def ring (module : Surd) (teeth pinion : Nat) (width outer : Surd) (pressure : Rat := 20) (backlash : Surd := 0) (helix : Rat := 0)
    (hand : Approx.Hand := .right) (double : Bool := false) (shift : Option Rat := none) (pinionShift : Option Rat := none) : Res Loft.Built :=
  Res.during "Gear.ring" <| notMade (ringSpec module teeth pinion width outer pressure backlash helix hand double shift pinionShift)

/-- The numbers of `rack`. -/
def rackSpec (module : Surd) (teeth : Nat) (width under : Surd) (pressure : Rat := 20) (backlash : Surd := 0) (helix : Rat := 0)
    (hand : Approx.Hand := .right) (double : Bool := false) : Spec :=
  { kind := .rack under, teeth, module, width, pressure, backlash, angle := helix, hand, double }

/-- `rack module teeth width under` is a straight rack with the height `under` below the spaces of its teeth. Its sides are planes, so it is an
ordinary solid. The first tooth is at the end with the least x, and the pitch line is
on y = 0 at the bottom. A right-handed rack leans towards decreasing x as z increases.
For a double the upper half retraces the lower. The pitch involves π so the solid is
marked as rounded, with exact planes for the chosen dimensions. -/
def rack (module : Surd) (teeth : Nat) (width under : Surd) (pressure : Rat := 20) (backlash : Surd := 0) (helix : Rat := 0)
    (hand : Approx.Hand := .right) (double : Bool := false) (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid :=
  Res.during "Gear.rack" <|
    (rackSpec module teeth width under pressure backlash helix hand double).rackSolid name

/-- The numbers of `bevel`. -/
def bevelSpec (module : Surd) (teeth other : Nat) (width : Surd) (bore : Surd := 0) (shaft : Rat := 90) (spiral : Rat := 0)
    (hand : Approx.Hand := .right) (pressure : Rat := 20) (backlash : Surd := 0) : Spec :=
  { kind := .bevel shaft, teeth, module, width, bore, pressure, backlash, angle := spiral, hand, mate := some { teeth := other } }

/-- `bevel module teeth other width` is a bevel gear for one of `other` teeth, where the axes meet at the angle `shaft`. Its flanks are spherical
involutes. With the angle `spiral` its teeth are at this angle to the lines through the apex everywhere. Such a gear fits only one made here. -/
def bevel (module : Surd) (teeth other : Nat) (width : Surd) (bore : Surd := 0) (shaft : Rat := 90) (spiral : Rat := 0)
    (hand : Approx.Hand := .right) (pressure : Rat := 20) (backlash : Surd := 0) : Res Loft.Built :=
  Res.during "Gear.bevel" <| notMade (bevelSpec module teeth other width bore shaft spiral hand pressure backlash)

/-- The numbers of `worm`. -/
def wormSpec (module : Surd) (starts : Nat) (across length : Surd) (bore : Surd := 0) (hand : Approx.Hand := .right) (pressure : Rat := 20)
    (backlash : Surd := 0) : Spec :=
  { kind := .worm across, teeth := starts, module, width := length, bore, pressure, backlash, hand }

/-- `worm module starts across length` is a worm with `starts` threads and the pitch diameter `across`. The sides of its threads are straight in the
plane of its axis. -/
def worm (module : Surd) (starts : Nat) (across length : Surd) (bore : Surd := 0) (hand : Approx.Hand := .right) (pressure : Rat := 20)
    (backlash : Surd := 0) : Res Loft.Built :=
  Res.during "Gear.worm" <| notMade (wormSpec module starts across length bore hand pressure backlash)

/-- The numbers of `wormWheel`. -/
def wormWheelSpec (module : Surd) (teeth starts : Nat) (across width : Surd) (bore : Surd := 0) (hand : Approx.Hand := .right) (pressure : Rat := 20)
    (backlash : Surd := 0) : Spec :=
  { kind := .wheel starts across, teeth, module, width, bore, pressure, backlash, hand }

/-- `wormWheel module teeth starts across width` is the wheel that a worm of `starts` threads and the pitch diameter `across` cuts. -/
def wormWheel (module : Surd) (teeth starts : Nat) (across width : Surd) (bore : Surd := 0) (hand : Approx.Hand := .right) (pressure : Rat := 20)
    (backlash : Surd := 0) : Res Loft.Built :=
  Res.during "Gear.wormWheel" <| notMade (wormWheelSpec module teeth starts across width bore hand pressure backlash)

end LeanKernel.Gear
