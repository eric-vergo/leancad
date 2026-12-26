import LeanKernel.Gear
import LeanKernel.Owners
import LeanKernel.Bounds

/-!
# Tests of the spur gears

The involute here is computed anew, from the unwinding of a string off its base circle: at the angle `a` the string's end is `a` radii of the
circle from it. The volumes are compared with those of a computation outside the kernel, in which a rack is rolled along the gear and all that
it covers is taken away. The whole width is told from the recipe alone; a boundary is built for three of the gears.

## Tags

gear, involute, test
-/

namespace GearTests
open LeanKernel Solid

/-- A gear of the width 5: its module, its teeth, its bore and its backlash. -/
structure Made where
  module : Rat
  teeth : Nat
  bore : Rat := 0
  backlash : Rat := 0

def Made.solid (g : Made) (beside : Nat := 0) : Res Solid :=
  Gear.spur (Surd.ofRat g.module) g.teeth 5 (Surd.ofRat g.bore) (backlash := Surd.ofRat g.backlash) (beside := beside) (name := "gear")

/-- Points beside the flanks of the tooth `k`, `off` outside them, where the axis is at `x₀` and the middle of the first tooth at the angle `first`.
Below the points taken the rack may have cut into the flank. -/
def Made.flank (g : Made) (k : Nat) (off : Float) (x₀ first : Float := 0) : List P3 := Id.run do
  let float := fun (x : Rat) => x.num.toFloat / x.den.toFloat
  let pi : Float := 3.141592653589793
  let (m, z) := (float g.module, g.teeth.toFloat)
  let angle := pi / 9
  let base := m * z / 2 * angle.cos
  -- Half the angle of the tooth at the base circle.
  let half := (pi * m / 2 - float g.backlash / 2) / (m * z) + angle.tan - angle
  let string := fun (r : Float) => if r > base then ((r / base) ^ 2 - 1).sqrt else 0
  let (foot, tip) := (string (m * z / 2 - 2 / 5 * m), string (m * z / 2 + m))
  let mut l := []
  for i in [1:12] do
    let a := foot + (tip - foot) * i.toFloat / 12
    -- The string is a normal of the involute, and goes on out of the tooth.
    let string := a + off / base
    for way in [(-1 : Float), 1] do
      let (x, y) := (base * (a.cos + string * a.sin), way * base * (string * a.cos - a.sin))
      let at_ := first + 2 * pi * k.toFloat / z + way * half
      let short := fun (v : Float) => Surd.ofRat (mkRat (v * 1000000).round.toInt64.toInt 1000000)
      l := vec (short (x₀ + x * at_.cos - y * at_.sin)) (short (x * at_.sin + y * at_.cos)) 2 :: l
  return l

/-- Whether the flanks of all the teeth lie within 0.0055 of the involute. -/
def Made.runs (g : Made) (s : Solid) (x₀ first : Float := 0) : Bool := (List.range g.teeth).all fun k =>
  (g.flank k 0.0055 x₀ first).all (!s.holds ·) && (g.flank k (-0.0055) x₀ first).all s.holds

/-- Whether `s` has the tip and the root of `g`, to within 1/1000. -/
def Made.reaches (g : Made) (s : Solid) : Bool :=
  let turned := fun (r : Rat) (half : Nat) =>
    let a := 3.141592653589793 * half.toFloat / g.teeth.toFloat
    let short := fun (v : Float) => mkRat (v * 100000000).round.toInt64.toInt 100000000
    vec (.ofRat (r * short a.cos)) (.ofRat (r * short a.sin)) 1
  let (tip, foot) := (g.module * (g.teeth + 2) / 2, g.module * (g.teeth - 5 / 2) / 2)
  (List.range g.teeth).all fun k =>
    s.holds (turned (tip - 1 / 1000) (2 * k)) && !s.holds (turned (tip + 1 / 1000) (2 * k)) &&
      s.holds (turned (foot - 1 / 1000) (2 * k + 1)) && !s.holds (turned (foot + 1 / 1000) (2 * k + 1))

def shapes : List Made := [⟨1, 12, 4, 0⟩, ⟨5 / 2, 17, 0, 0⟩, ⟨2, 20, 8, 0⟩, ⟨2, 20, 0, 1 / 10⟩, ⟨5 / 2, 40, 8, 0⟩, ⟨1, 100, 0, 0⟩]

/-- Gears with the area that the rolled rack leaves of them, without the bore, and the share by which theirs may differ: the arc in the root is not
the rack's own curve. -/
def areas : List (Made × Rat × Rat) :=
  [(⟨1, 12, 4, 0⟩, 1096879 / 10000, 6 / 1000), (⟨5 / 2, 17, 0, 0⟩, 13919775 / 10000, 2 / 1000), (⟨2, 20, 0, 1 / 10⟩, 12331464 / 10000, 1 / 1000)]

/-- Two gears, the second in its place beside the first. -/
def pairs : List (Made × Made) := [(⟨2, 20, 0, 0⟩, ⟨2, 20, 0, 0⟩), (⟨2, 17, 0, 0⟩, ⟨2, 40, 0, 0⟩), (⟨1, 12, 0, 0⟩, ⟨1, 13, 0, 0⟩)]

def refusals : List (String × Res Solid × String) := [
  ("11 teeth", Gear.spur 1 11 5 (name := "gear"), "12 fits"),
  ("no teeth", Gear.spur 1 0 5 (name := "gear"), "12 fits"),
  ("19 teeth at 14 degrees", Gear.spur 1 19 5 (pressure := 14) (name := "gear"), "20 fits"),
  ("beside a gear of 8 teeth", Gear.spur 1 20 5 (beside := 8) (name := "gear"), "12 fits"),
  ("very many teeth", Gear.spur 1 201 5 (name := "gear"), "up to 200"),
  ("no module", Gear.spur 0 20 5 (name := "gear"), "above 0"),
  ("no width", Gear.spur 1 20 0 (name := "gear"), "above 0"),
  ("a bore as wide as the root", Gear.spur 2 20 5 (bore := 35) (name := "gear"), "root circle, 35"),
  ("a bore below 0", Gear.spur 2 20 5 (bore := -1) (name := "gear"), "bore"),
  ("a backlash below 0", Gear.spur 2 20 5 (backlash := -1) (name := "gear"), "jam"),
  ("a backlash of a tooth", Gear.spur 1 20 5 (backlash := 2) (name := "gear"), "pointed"),
  ("a pressure angle of 40 degrees", Gear.spur 1 20 5 (pressure := 40) (name := "gear"), "14 to 30"),
  ("arcs nearer than can be", Gear.spur 1 20 5 (within := 1 / 10000000) (name := "gear"), "farther off"),
  ("no distance", Gear.spur 1 20 5 (within := 0) (name := "gear"), "farther off")]

/-- Runs the tests and gives how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for g in shapes do
    let what := s!"a gear of {g.teeth} teeth, module {g.module}"
    match g.solid with
    | .error e => failed := failed + 1; say s!"FAIL {what}: {e.why}"
    | .ok s =>
      unless g.runs s do failed := failed + 1; say s!"FAIL {what}: its flanks"
      unless g.reaches s do failed := failed + 1; say s!"FAIL {what}: its tip or root circle"
      unless s.exactness == .rounded && s.remarks.any fun r => (r.splitOn "of the involute").length > 1 do
        failed := failed + 1; say s!"FAIL {what}: its mark {s.exactness}, {s.remarks}"
      if g.bore > 0 && (s.holds (vec (.ofRat (g.bore / 2 - 1 / 1000)) 0 1) || !s.holds (vec (.ofRat (g.bore / 2 + 1 / 1000)) 0 1)) then
        failed := failed + 1; say s!"FAIL {what}: its bore"
  for (a, b) in pairs do
    let what := s!"gears of {a.teeth} and {b.teeth} teeth"
    let pi : Float := 3.141592653589793
    let module := a.module.num.toFloat / a.module.den.toFloat
    let far := module * (a.teeth + b.teeth).toFloat / 2
    match a.solid, b.solid (beside := a.teeth) with
    | .ok s, .ok t =>
      unless b.runs t far (pi + pi / b.teeth.toFloat) do failed := failed + 1; say s!"FAIL {what}: not in its place"
      unless (List.range a.teeth).all fun k => (a.flank k (-0.011)).all fun p => s.holds p && !t.holds p do
        failed := failed + 1; say s!"FAIL {what}: they overlap"
      unless (List.range b.teeth).all fun k => (b.flank k (-0.011) far (pi + pi / b.teeth.toFloat)).all fun p => !s.holds p do
        failed := failed + 1; say s!"FAIL {what}: they overlap"
    | _, _ => failed := failed + 1; say s!"FAIL {what}: refused"
  let built := areas.map fun (g, area, share) => (g, area, share, Task.spawn fun _ => show Res (List (List String) × Val) from do
    let s ← g.solid
    let b ← Brep.make s
    return ((b.faceNaming s (b.edgeNaming s)).map Naming.sure, (← b.measure).volume))
  for (g, area, share, b) in built do
    let what := s!"a gear of {g.teeth} teeth, module {g.module}"
    match b.get with
    | .error e => failed := failed + 1; say s!"FAIL {what}: {e.why}"
    | .ok (l, v) =>
      let bore := Val.pi * Val.ofSurd (.ofRat (g.bore * g.bore / 4))
      let least := Val.ofSurd (.ofRat (5 * area * (1 - share))) - Val.ofSurd 5 * bore
      let most := Val.ofSurd (.ofRat (5 * area * (1 + share))) - Val.ofSurd 5 * bore
      unless (v - least).sign? == some 1 && (most - v).sign? == some 1 do failed := failed + 1; say s!"FAIL {what}: its volume {v}"
      let sides := ["left", "right"].flatMap fun way => (List.range g.teeth).map fun k => s!"gear.flank.{k + 1}.{way}.1"
      let all := ["gear.top", "gear.bottom", "gear.tip"] ++ (if g.bore > 0 then ["gear.bore"] else []) ++
        (List.range g.teeth).map (s!"gear.root.{· + 1}") ++ sides
      for name in all do
        unless l.any (·.contains name) do failed := failed + 1; say s!"FAIL {what}: no face {name}"
  for (what, s, word) in refusals do
    match s with
    | .ok _ => failed := failed + 1; say s!"FAIL {what}: not refused"
    | .error e => unless (e.why.splitOn word).length > 1 do failed := failed + 1; say s!"FAIL {what}: {e.why}"
  say s!"gears: {failed} failed"
  return failed

end GearTests
