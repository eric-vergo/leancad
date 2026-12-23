import LeanKernel
import Examples.Parts.BearingBlock
import Examples.Parts.BlindFlange
import Examples.Parts.CableGland
import Examples.Parts.Cam
import Examples.Parts.CapScrew
import Examples.Parts.CasterWheel
import Examples.Parts.Clevis
import Examples.Parts.ConnectingRod
import Examples.Parts.CounterboredPlate
import Examples.Parts.CountersunkPlate
import Examples.Parts.Cup
import Examples.Parts.DovetailSlide
import Examples.Parts.DrivePin
import Examples.Parts.EccentricReducer
import Examples.Parts.Enclosure
import Examples.Parts.EnclosureLid
import Examples.Parts.GussetBracket
import Examples.Parts.Handwheel
import Examples.Parts.HeatSink
import Examples.Parts.HexBolt
import Examples.Parts.HexNut
import Examples.Parts.HexSocketWrench
import Examples.Parts.HexStandoff
import Examples.Parts.HingeLeaf
import Examples.Parts.Hopper
import Examples.Parts.HoseBarb
import Examples.Parts.JointYoke
import Examples.Parts.Knob
import Examples.Parts.LBracket
import Examples.Parts.LeverArm
import Examples.Parts.Manifold
import Examples.Parts.MotorPlate
import Examples.Parts.PipeClamp
import Examples.Parts.PipeElbow
import Examples.Parts.PipeFlange
import Examples.Parts.PipeTee
import Examples.Parts.PocketedPlate
import Examples.Parts.Reducer
import Examples.Parts.SectorPlate
import Examples.Parts.ShaftCollar
import Examples.Parts.ShelledBox
import Examples.Parts.SlottedExtrusion
import Examples.Parts.SnapRing
import Examples.Parts.SquareToRound
import Examples.Parts.SteppedShaft
import Examples.Parts.UChannel
import Examples.Parts.VPulley

/-!
# Ordinary parts as a benchmark

    lake build LeanKernel:shared Examples
    lake env lean --load-dynlib=.lake/build/lib/libleancad_LeanKernel.dylib --run Examples/PartsBench.lean [NAME …]

Runs the parts in `Examples/Parts`, with the edits that people make to them, or those with one of the words `NAME` in their
name. For each it gives what is known of its volume, the mark, and the time to the first number, and compares them with
the table `cases`. A volume, a mark or a refusal that differs is a failure. A time is told where it is of a slower class
than the table's, and is no failure, as it depends on the machine and what else runs on it.

The parts are run by Lean's interpreter and the kernel as compiled code, so that a part is made when it is asked for: a
program that has the parts compiled in would make all of them before it starts.

## Main definitions

* `Examples.PartsBench.Told`: what is expected of a part.
* `Examples.PartsBench.Pace`: how soon the first number comes.
* `Examples.PartsBench.cases`: the parts.

## Tags

benchmark, example, mechanical part
-/

open LeanKernel Examples.Parts

namespace Examples.PartsBench

/-- A part, made when it is asked for: a solid, or a loft, of which only bounds are known. -/
inductive Part where
  | solid (make : Unit → Res Solid)
  | loft (make : Unit → Loft.Built)

/-- What is expected of a part. -/
inductive Told where
  /-- A closed form for its volume, in cubic millimetres to four places, and its mark. -/
  | closed (volume : String) (mark : Exactness)
  /-- No closed form, but bounds that hold `volume` to a thousandth and are no further apart than `share` of it. -/
  | within (volume share : Rat)
  /-- A refusal that says these words. -/
  | refused (words : String)

/-- How soon the first number comes: the closed form, or bounds a hundredth apart, whichever is sooner. -/
inductive Pace where
  /-- Within a second. -/
  | quick
  /-- Within five. -/
  | short
  /-- Within thirty. -/
  | long
  /-- Later. -/
  | slow
deriving DecidableEq, Repr

/-- The longest time of a class, in milliseconds. -/
def Pace.limit : Pace → Option Nat
  | .quick => some 1000
  | .short => some 5000
  | .long => some 30000
  | .slow => none

/-- The parts, what is expected of each, and how soon. The volumes agree with those of models made by hand in another
program, or with a formula. -/
def cases : List (String × Part × Told × Pace) :=
  [("BearingBlock.part", .solid fun _ => BearingBlock.part, .closed "153065.6083" .exact, .quick),
   ("BearingBlock.oiled", .solid fun _ => BearingBlock.oiled, .closed "152796.6107" .exact, .quick),
   ("BearingBlock.rounded", .solid fun _ => BearingBlock.rounded, .closed "153494.8120" .exact, .quick),
   ("BlindFlange.part", .solid fun _ => BlindFlange.part, .closed "642066.1402" .exact, .quick),
   ("BlindFlange.rounded", .solid fun _ => BlindFlange.rounded, .closed "640992.2527" .exact, .long),
   ("CableGland.part", .solid fun _ => CableGland.part, .closed "102827.1468" .exact, .quick),
   ("CableGland.rounded", .solid fun _ => CableGland.rounded, .closed "102878.0981" .exact, .quick),
   ("Cam.part", .solid fun _ => Cam.part, .closed "25317.8461" .exact, .quick),
   ("Cam.chamfered", .solid fun _ => Cam.chamfered, .closed "25142.3153" .exact, .long),
   ("CapScrew.part", .solid fun _ => CapScrew.part, .closed "4785.6793" .exact, .quick),
   ("CapScrew.underheadRounded", .solid fun _ => CapScrew.underheadRounded, .closed "4787.4025" .exact, .short),
   ("CasterWheel.part", .solid fun _ => CasterWheel.part, .closed "74947.0596" .exact, .short),
   ("CasterWheel.rounded", .solid fun _ => CasterWheel.rounded, .closed "75378.5422" .exact, .long),
   ("Clevis.part", .solid fun _ => Clevis.part, .closed "70253.0083" .exact, .quick),
   ("Clevis.widerGap", .solid fun _ => Clevis.widerGap, .closed "59769.4687" .exact, .quick),
   ("Clevis.chamfered", .solid fun _ => Clevis.chamfered, .closed "68493.0083" .exact, .quick),
   ("Clevis.gapRounded", .solid fun _ => Clevis.gapRounded, .refused "it would cover part of the mouth of a hole beside its edge", .quick),
   ("ConnectingRod.part", .solid fun _ => ConnectingRod.part, .closed "63937.4475" .exact, .quick),
   ("ConnectingRod.pocketed", .solid fun _ => ConnectingRod.pocketed, .closed "57864.0713" .exact, .quick),
   ("ConnectingRod.rounded", .solid fun _ => ConnectingRod.rounded, .closed "63955.3581" .exact, .short),
   ("CounterboredPlate.part", .solid fun _ => CounterboredPlate.part, .closed "88037.9476" .exact, .quick),
   ("CounterboredPlate.eased", .solid fun _ => CounterboredPlate.eased, .closed "87006.8529" .exact, .short),
   ("CounterboredPlate.chamfered", .solid fun _ => CounterboredPlate.chamfered, .closed "87691.2809" .exact, .quick),
   ("CountersunkPlate.part", .solid fun _ => CountersunkPlate.part, .closed "11114.7637" .exact, .quick),
   ("CountersunkPlate.rounded", .solid fun _ => CountersunkPlate.rounded, .closed "11057.4357" .exact, .short),
   ("Cup.part", .solid fun _ => Cup.part, .closed "31088.4591" .exact, .quick),
   ("Cup.thinnerWall", .solid fun _ => Cup.thinnerWall, .closed "14994.9143" .exact, .quick),
   ("Cup.handled", .solid fun _ => Cup.handled, .within 32043.77 1, .short),
   ("DovetailSlide.part", .solid fun _ => DovetailSlide.part, .closed "95238.7201" .exact, .quick),
   ("DovetailSlide.relieved", .solid fun _ => DovetailSlide.relieved, .closed "94819.8410" .exact, .quick),
   ("DovetailSlide.chamfered", .solid fun _ => DovetailSlide.chamfered, .closed "94598.7201" .exact, .quick),
   ("DrivePin.part", .solid fun _ => DrivePin.part, .closed "3004.5052" .exact, .short),
   ("DrivePin.holeChamfered", .solid fun _ => DrivePin.holeChamfered, .refused "is neither straight nor a circle nor an ellipse", .quick),
   ("EccentricReducer.part", .loft fun _ => EccentricReducer.part, .within 74408.151 (1 / 1000000), .quick),
   ("EccentricReducer.smooth", .loft fun _ => EccentricReducer.smooth, .within 74299.012 (1 / 1000000), .quick),
   ("Enclosure.part", .solid fun _ => Enclosure.part, .closed "61978.8988" .exact, .quick),
   ("Enclosure.thinnerWall", .solid fun _ => Enclosure.thinnerWall, .closed "43353.8890" .exact, .short),
   ("Enclosure.windowed", .solid fun _ => Enclosure.windowed, .closed "61118.8988" .exact, .quick),
   ("Enclosure.floorRounded", .solid fun _ => Enclosure.floorRounded, .closed "61645.3139" .exact, .long),
   ("EnclosureLid.part", .solid fun _ => EnclosureLid.part, .closed "30753.3598" .exact, .quick),
   ("EnclosureLid.rounded", .solid fun _ => EnclosureLid.rounded, .closed "30565.3795" .exact, .long),
   ("EnclosureLid.chamfered", .solid fun _ => EnclosureLid.chamfered, .closed "30558.6990" .exact, .long),
   ("GussetBracket.part", .solid fun _ => GussetBracket.part, .closed "35565.7611" .exact, .quick),
   ("GussetBracket.ribRounded", .solid fun _ => GussetBracket.ribRounded, .closed "35756.3143" .exact, .quick),
   ("GussetBracket.cast", .solid fun _ => GussetBracket.cast, .closed "36022.8099" .exact, .quick),
   ("Handwheel.part", .solid fun _ => Handwheel.part, .within 174093.824 2, .short),
   ("Handwheel.fiveSpokes", .solid fun _ => Handwheel.fiveSpokes, .within 180761.305 2, .long),
   ("Handwheel.handled", .solid fun _ => Handwheel.handled, .within 175477.506 2, .short),
   ("HeatSink.part", .solid fun _ => HeatSink.part, .closed "93886.9805" .exact, .quick),
   ("HeatSink.thinnerFins", .solid fun _ => HeatSink.thinnerFins, .closed "75454.9805" .exact, .quick),
   ("HeatSink.feetRounded", .solid fun _ => HeatSink.feetRounded, .closed "94150.6833" .exact, .long),
   ("HexBolt.part", .solid fun _ => HexBolt.part, .closed "7723.6287" .exact, .quick),
   ("HexBolt.underheadRounded", .solid fun _ => HexBolt.underheadRounded, .closed "7726.6063" .exact, .short),
   ("HexNut.part", .solid fun _ => HexNut.part, .closed "2479.0700" .exact, .quick),
   ("HexNut.boreChamfered", .solid fun _ => HexNut.boreChamfered, .closed "2444.9314" .exact, .short),
   ("HexSocketWrench.part", .solid fun _ => HexSocketWrench.part, .closed "3808.6394" .exact, .quick),
   ("HexStandoff.part", .solid fun _ => HexStandoff.part, .closed "1226.2700" .exact, .quick),
   ("HexStandoff.chamfered", .solid fun _ => HexStandoff.chamfered, .closed "1219.6305" .exact, .long),
   ("HingeLeaf.part", .solid fun _ => HingeLeaf.part, .closed "7463.1423" .exact, .quick),
   ("HingeLeaf.rounded", .solid fun _ => HingeLeaf.rounded, .closed "7416.7883" .exact, .short),
   ("Hopper.part", .solid fun _ => Hopper.part, .closed "118988.1165" .exact, .short),
   ("Hopper.flanged", .solid fun _ => Hopper.flanged, .closed "142501.9313" .exact, .short),
   ("HoseBarb.part", .solid fun _ => HoseBarb.part, .closed "6441.3103" .exact, .quick),
   ("HoseBarb.cornersTurned", .solid fun _ => HoseBarb.cornersTurned, .closed "6429.7515" .exact, .short),
   ("JointYoke.part", .solid fun _ => JointYoke.part, .closed "22471.5186" .approximate, .quick),
   ("Knob.part", .solid fun _ => Knob.part, .closed "21414.1539" .approximate, .quick),
   ("Knob.groovesDrafted", .solid fun _ => Knob.groovesDrafted, .closed "20750.6134" .exact, .short),
   ("Knob.plainRounded", .solid fun _ => Knob.plainRounded, .closed "23038.4800" .exact, .long),
   ("Knob.topRounded", .solid fun _ => Knob.topRounded, .refused "too many square roots nested in their numbers", .long),
   ("LBracket.part", .solid fun _ => LBracket.part, .closed "30942.2126" .exact, .quick),
   ("LBracket.thinnerWall", .solid fun _ => LBracket.thinnerWall, .closed "26876.6816" .exact, .quick),
   ("LBracket.chamfered", .solid fun _ => LBracket.chamfered, .closed "30667.5976" .exact, .short),
   ("LeverArm.part", .solid fun _ => LeverArm.part, .closed "27506.2034" .exact, .quick),
   ("LeverArm.cornersRounded", .solid fun _ => LeverArm.cornersRounded, .closed "27523.0330" .exact, .short),
   ("LeverArm.bossesRounded", .solid fun _ => LeverArm.bossesRounded, .within 27567.18 (1 / 100), .long),
   ("Manifold.part", .solid fun _ => Manifold.part, .closed "160279.3951" .exact, .quick),
   ("Manifold.widerPorts", .solid fun _ => Manifold.widerPorts, .closed "161192.6744" .exact, .quick),
   ("Manifold.slantedPort", .solid fun _ => Manifold.slantedPort, .closed "159682.3689" .exact, .quick),
   ("MotorPlate.part", .solid fun _ => MotorPlate.part, .closed "6617.6189" .exact, .quick),
   ("MotorPlate.slotted", .solid fun _ => MotorPlate.slotted, .closed "7798.1689" .exact, .quick),
   ("PipeClamp.part", .solid fun _ => PipeClamp.part, .closed "5690.9268" .exact, .quick),
   ("PipeClamp.rounded", .solid fun _ => PipeClamp.rounded, .closed "5765.3306" .exact, .quick),
   ("PipeElbow.part", .solid fun _ => PipeElbow.part, .closed "110135.8798" .exact, .quick),
   ("PipeElbow.flanged", .solid fun _ => PipeElbow.flanged, .closed "170114.3185" .exact, .quick),
   ("PipeElbow.drained", .solid fun _ => PipeElbow.drained, .within 112679.44 (1 / 2), .short),
   ("PipeFlange.part", .solid fun _ => PipeFlange.part, .closed "430339.0269" .exact, .quick),
   ("PipeFlange.eightHoles", .solid fun _ => PipeFlange.eightHoles, .closed "412017.2585" .exact, .quick),
   ("PipeFlange.chamfered", .solid fun _ => PipeFlange.chamfered, .closed "427947.2277" .exact, .short),
   ("PipeFlange.hubRounded", .solid fun _ => PipeFlange.hubRounded, .closed "431009.8875" .exact, .quick),
   ("PipeTee.part", .solid fun _ => PipeTee.part, .closed "67211.3440" .exact, .quick),
   ("PipeTee.smallerBranch", .solid fun _ => PipeTee.smallerBranch, .closed "63321.9741" .exact, .quick),
   ("PipeTee.rounded", .solid fun _ => PipeTee.rounded, .refused "is neither straight nor a circle nor an ellipse", .quick),
   ("PocketedPlate.part", .solid fun _ => PocketedPlate.part, .closed "120100.2693" .exact, .quick),
   ("PocketedPlate.thinnerFloor", .solid fun _ => PocketedPlate.thinnerFloor, .closed "101894.7826" .exact, .quick),
   ("PocketedPlate.floorsRounded", .solid fun _ => PocketedPlate.floorsRounded, .closed "120986.7460" .approximate, .short),
   ("PocketedPlate.chamfered", .solid fun _ => PocketedPlate.chamfered, .closed "119851.6027" .exact, .short),
   ("Reducer.part", .solid fun _ => Reducer.part, .closed "74248.9898" .exact, .quick),
   ("Reducer.rounded", .solid fun _ => Reducer.rounded, .closed "74229.9994" .exact, .short),
   ("SectorPlate.part", .solid fun _ => SectorPlate.part, .closed "36350.7350" .exact, .quick),
   ("ShaftCollar.part", .solid fun _ => ShaftCollar.part, .closed "10488.1188" .exact, .quick),
   ("ShaftCollar.chamfered", .solid fun _ => ShaftCollar.chamfered, .closed "10366.5504" .exact, .short),
   ("ShelledBox.part", .solid fun _ => ShelledBox.part, .closed "35934.0000" .exact, .quick),
   ("ShelledBox.rounded", .solid fun _ => ShelledBox.rounded, .closed "40531.4327" .exact, .short),
   ("ShelledBox.oneWallThinner", .solid fun _ => ShelledBox.oneWallThinner, .closed "32770.5000" .exact, .quick),
   ("SlottedExtrusion.part", .solid fun _ => SlottedExtrusion.part, .closed "97624.9560" .exact, .quick),
   ("SlottedExtrusion.mitred", .solid fun _ => SlottedExtrusion.mitred, .closed "78099.9648" .exact, .quick),
   ("SlottedExtrusion.crossDrilled", .solid fun _ => SlottedExtrusion.crossDrilled, .closed "97266.3410" .exact, .quick),
   ("SnapRing.part", .solid fun _ => SnapRing.part, .closed "530.1503" .exact, .quick),
   ("SquareToRound.part", .loft fun _ => SquareToRound.part, .within 666872.363 (1 / 1000000), .quick),
   ("SquareToRound.hollow", .loft fun _ => SquareToRound.hollow, .within 57237.334 (1 / 1000000), .quick),
   ("SquareToRound.roundedEnd", .loft fun _ => SquareToRound.roundedEnd, .within 659038.848 (1 / 1000000), .quick),
   ("SteppedShaft.part", .solid fun _ => SteppedShaft.part, .closed "73644.0727" .exact, .quick),
   ("SteppedShaft.shouldersRounded", .solid fun _ => SteppedShaft.shouldersRounded, .closed "73705.9547" .exact, .short),
   ("SteppedShaft.undercut", .solid fun _ => SteppedShaft.undercut, .closed "73547.8614" .exact, .quick),
   ("UChannel.part", .solid fun _ => UChannel.part, .closed "29569.9112" .exact, .quick),
   ("UChannel.thinnerSheet", .solid fun _ => UChannel.thinnerSheet, .closed "20199.1149" .exact, .quick),
   ("UChannel.cornersRounded", .solid fun _ => UChannel.cornersRounded, .closed "29405.0970" .exact, .short),
   ("VPulley.part", .solid fun _ => VPulley.part, .closed "92802.2660" .exact, .short),
   ("VPulley.thinnerRim", .solid fun _ => VPulley.thinnerRim, .closed "87524.3904" .exact, .short),
   ("VPulley.rounded", .solid fun _ => VPulley.rounded, .closed "92668.0301" .exact, .long)]

/-- What is found of a part, whether it is as expected, and how long the first number took. -/
def look (part : Part) (told : Told) : IO (String × Bool × Nat) := do
  let start ← IO.monoMsNow
  let since := do return (← IO.monoMsNow) - start
  let bounds := fun (r : Unit → Res Tight.Answer) => (do
    match r () with
    | .error why => return (s!"no bounds: {why}", false, ← since)
    | .ok w =>
      let ok := match told with
        | .within v share => w.lo ≤ v + 1 / 1000 && v - 1 / 1000 ≤ w.hi && w.hi - w.lo ≤ share * v
        | _ => false
      return (s!"{places w.lo false} to {places w.hi true}", ok, ← since) : IO (String × Bool × Nat))
  match part with
  | .loft make => bounds fun _ => (make ()).volumeWithin
  | .solid make =>
    match make () with
    | .error why =>
      let ok := match told with
        | .refused words => (why.why.splitOn words).length > 1
        | _ => false
      return (s!"refused: {why}", ok, ← since)
    | .ok s =>
      -- A closed form can come after the bounds, so what is timed is the sooner of the two.
      let near := Task.spawn fun _ => s.volumeWithin { share := 1 / 100 }
      let first ← IO.mapTask (t := near) fun r => return (r.toOption.isSome, ← since)
      match s.report with
      | .ok r =>
        let v := (r.volume.decimal? 4).getD "?"
        let done ← since
        let sooner := match ← IO.ofExcept first.get with | (true, ms) => min ms done | _ => done
        let ok := match told with
          | .closed w mark => w == v && mark == r.exactness
          | _ => false
        return (s!"{v} {r.exactness}", ok, sooner)
      | .error _ => bounds fun _ => s.volumeWithin

/-- Runs the parts with one of the words `args` in their name, or all. -/
def run (args : List String) : IO UInt32 := do
  let mut failed := 0
  for (name, part, told, pace) in cases do
    if !args.isEmpty && !args.any fun a => (name.splitOn a).length > 1 then continue
    let (found, ok, ms) ← look part told
    let late := pace.limit.any (· < ms)
    if !ok then failed := failed + 1
    IO.println s!"{if ok then "" else "FAILED "}{name}: {found}, {ms} ms{if late then ", slower than its class" else ""}"
    (← IO.getStdout).flush
  IO.println s!"{failed} failed"
  return if failed = 0 then 0 else 1

end Examples.PartsBench

def main (args : List String) : IO UInt32 := Examples.PartsBench.run args
