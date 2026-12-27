import LeanKernel.Gears

/-!
# Tests of the numbers of gears

The expected sizes were computed outside the kernel, by a program with its own series and the textbook formulas, to fifty places. The place of a second
gear is tested by where the middles of the teeth of both are, and against the place that `Gear.spur` has for a gear beside another.

## Tags

gear, profile shift, bevel gear, worm, test
-/

namespace GearSpecTests
open LeanKernel Gear

/-- Whether an enclosure is narrow and holds a number known to fourteen places. -/
def near (x : Iv) (v : Rat) : Bool := x.lo ≤ x.hi && x.hi - x.lo < mkRat 1 (10 ^ 20) && x.lo - mkRat 1 (10 ^ 14) ≤ v && v ≤ x.hi + mkRat 1 (10 ^ 14)

/-- The same for a number that the rack gives, to about eighteen places. -/
def about (x v : Rat) : Bool := near (.ofRat x) v

def helical : Spec := toothedSpec 2 31 20 (backlash := 0.1) (helix := 25)
def few : Spec := toothedSpec 2 8 10 (shift := some 0.533) (mate := some { teeth := 20 })
def many : Spec := toothedSpec 2 20 10 (mate := some { teeth := 8, shift := 0.533 })
def ringed : Spec := ringSpec 2 42 15 10 100
def bevels (z z' : Nat) (shaft : Rat) : Spec := bevelSpec 2 z z' 10 (shaft := shaft) (spiral := 35) (backlash := 0.1)

/-- Sizes with their right values. -/
def sizes : List (String × Option Iv × Rat) :=
  let bevel := fun (z z' : Nat) (shaft pitch back base tip root spiral half : Rat) =>
    let c := (bevels z z' shaft).cone
    let straight := (bevelSpec 2 z z' 10 (shaft := shaft)).cone
    [("pitch cone", c.map (·.pitch), pitch), ("back", c.map (·.back), back), ("base cone", straight.map (·.base), base), ("tip cone", c.map (·.tip), tip),
      ("root cone", c.map (·.root), root), ("spiral", c.map (·.spiral), spiral), ("half a tooth", c.map (·.half), half)].map
        fun (n, x, v) => (s!"bevel gear {z}/{z'} at {shaft}: {n}", x, v)
  [("helical pitch", helical.round.map (·.pitch), 34.204715487837244), ("helical base", helical.round.map (·.base), 31.740774747862683),
    ("helical tip", helical.round.map (·.tip), 36.204715487837244), ("helical root", helical.round.map (·.root), 31.704715487837244),
    ("helical twist", helical.round.map (·.twist), 0.013632847152926), ("helical half a tooth", helical.round.map (·.half), 0.049939955874806),
    ("left-handed twist", ({ helical with hand := .left } : Spec).round.map (·.twist), -0.013632847152926),
    ("tip of 20 beside 8", many.round.map (·.tip), 21.889362160223110),
    ("tip of 20 alone", (toothedSpec 2 20 10).round.map (·.tip), 22), ("root of 8", few.round.map (·.root), 6.566),
    ("tip of a ring", ringed.round.map (·.tip), 40.533048236150105), ("root of a ring", ringed.round.map (·.root), 44.5),
    ("tip of a shifted ring", (ringSpec 2 42 15 10 100 (shift := some 0.5) (pinionShift := some 0.2)).round.map (·.tip), 41),
    ("lead of a worm", (wormSpec 2 2 20 40).screw.map (·.lead), 12.566370614359173),
    ("root of a worm", (wormSpec 2 2 20 40).screw.map (·.root), 7.5),
    ("pitch of a rack", (rackSpec 2 9 10 5 (helix := 15)).flat.map (·.pitch), 6.504832085625637),
    ("slope of a rack", (rackSpec 2 9 10 5 (helix := 15)).flat.map (·.slope), 0.376809713914077)] ++
  bevel 20 30 90 0.588002603547568 36.055512754639893 0.548312301823927 0.643415835643974 0.518775877411617 1.262317091240760 0.077289816339745 ++
  bevel 30 20 90 0.982793723247329 36.055512754639893 0.897662121572870 1.038206955343735 0.913566997111378 0.841544727493840 0.051526544226497 ++
  bevel 20 30 60 0.408637855097592 50.332229568471665 0.382667095588963 0.448352931931379 0.359008678359044 1.762150327937275 0.077289816339745 ++
  bevel 20 30 120 0.713724378944766 30.550504633038933 0.662605665199017 0.779096463813894 0.632074599760785 1.069584682008226 0.077289816339745

/-- Pairs that fit, with the distance of their axes and, where it was computed, the contact ratio. -/
def pairs : List (String × Spec × Spec × Rat × Option Rat) :=
  let spur := fun (z : Nat) => toothedSpec 2 z 10
  let shifted := fun (z : Nat) (s : Rat) (hand : Approx.Hand) (z' : Nat) (s' : Rat) =>
    toothedSpec 3 z 10 (helix := 15) (hand := hand) (shift := some s) (mate := some { teeth := z', shift := s' })
  [("20 and 20", spur 20, spur 20, 40, some 1.556838303375159),
    ("40 and 60 at 25", toothedSpec 1 40 5 (pressure := 25), toothedSpec 1 60 5 (pressure := 25), 50, some 1.532742437392459),
    ("12 and 13", spur 12, spur 13, 25, none), ("8 and 20", few, many, 28.955362160223110, none), ("20 and 8", many, few, 28.955362160223110, none),
    ("6 and 20", toothedSpec 2 6 10 (shift := some 0.65) (mate := some { teeth := 20 }),
      toothedSpec 2 20 10 (mate := some { teeth := 6, shift := 0.65 }), 27.135882510414951, none),
    ("shifted helical", shifted 13 0.3 .right 25 (-0.1), shifted 25 (-0.1) .left 13 0.3, 59.591260075773947, none),
    ("herringbone", toothedSpec 2 20 20 (helix := 25) (double := true), toothedSpec 2 31 16 (helix := 25) (double := true) (hand := .left),
      34.204715487837244 * 51 / 31, none),
    ("15 in 42", spur 15, ringed, 27, none), ("42 about 15", ringed, spur 15, 27, none),
    ("shifted in a ring", toothedSpec 2 15 10 (shift := some 0.2), ringSpec 2 42 15 10 100 (shift := some 0.5) (pinionShift := some 0.2),
      27.559141789165828, none),
    ("40 on a rack", spur 40, rackSpec 2 9 10 5, 40, some 1.847171360406579), ("rack under 8", rackSpec 2 8 10 5, few, 9.066, none),
    ("bevel", bevels 20 30 90, { bevels 30 20 90 with hand := .left }, 0, none),
    ("bevel at 120", bevelSpec 2 20 30 10 (shaft := 120), bevelSpec 2 30 20 10 (shaft := 120), 0, none),
    ("worm and wheel", wormSpec 2 2 20 40, wormWheelSpec 2 30 2 20 12, 40, none), ("wheel and worm", wormWheelSpec 2 30 2 20 12, wormSpec 2 2 20 40, 40, none)]

/-- Numbers that make no gear, with a word of the reason. -/
def refusals : List (String × Spec × String) :=
  [("5 teeth", toothedSpec 2 5 10, "6 fits"), ("no teeth", toothedSpec 2 0 10, "6 fits"),
    ("8 teeth without a shift", toothedSpec 2 8 10 (shift := some 0), "a shift of 0.533"), ("201 teeth", toothedSpec 2 201 10, "up to 200"),
    ("no module", toothedSpec 0 20 10, "above 0"), ("no width", toothedSpec 2 20 0, "above 0"), ("an angle of 50", toothedSpec 2 20 10 (helix := 50), "0 to 45"),
    ("a pressure angle of 40", toothedSpec 2 20 10 (pressure := 40), "14 to 30"), ("halves of straight teeth", toothedSpec 2 20 10 (double := true), "mirrored"),
    ("a wide bore", toothedSpec 2 20 10 (bore := 35), "about 35.000"), ("a backlash below 0", toothedSpec 2 20 10 (backlash := -1), "jam"),
    ("a large backlash", rackSpec 2 20 10 5 (backlash := 3), "above about 2.571"), ("a backlash that points few teeth", toothedSpec 2 12 10 (backlash := 2), "pointed"),
    ("9 teeth at 30 degrees", toothedSpec 2 9 10 (pressure := 30), "11 teeth fit"),
    ("a large shift", toothedSpec 2 20 10 (shift := some 2), "-1 to 1"),
    ("a narrow ring", ringSpec 2 42 15 10 88, "about 89.001"), ("a ring as small as its gear", ringSpec 2 15 15 10 100, "more than that"),
    ("a ring for no gear", { ringed with mate := none }, "needs the number of teeth"), ("a ring with a bore", { ringed with bore := 5 }, "give 0"),
    ("a rack of no teeth", rackSpec 2 0 10 5, "at least 1"), ("a rack without height", rackSpec 2 9 10 0, "above 0"),
    ("a shifted rack", { rackSpec 2 9 10 5 with shift := 0.5 }, "give 0"),
    ("a bevel gear alone", { bevels 20 30 90 with mate := none }, "needs the number of teeth"), ("axes in one line", bevelSpec 2 20 30 10 (shaft := 180), "below 180"),
    ("an inner bevel gear", bevelSpec 2 20 60 10 (shaft := 120), "teeth inside"), ("a bevel gear to the apex", bevelSpec 2 20 30 37 (shaft := 90), "36.056"),
    ("a bevel gear of 7 teeth", bevelSpec 2 7 30 5, "teeth: with"), ("a wide bore in a bevel gear", bevelSpec 2 20 30 10 (bore := 30), "small end"),
    ("a thin worm", wormSpec 2 1 5 40, "above 5"), ("a worm of no starts", wormSpec 2 0 20 40, "at least 1"),
    ("a wheel of 9 teeth", wormWheelSpec 2 9 1 20 10, "12 fits"), ("a wheel with an angle", { wormWheelSpec 2 30 1 20 10 with angle := 5 }, "give 0")]

/-- Pairs that do not fit, with a word of the reason. -/
def misfits : List (String × Spec × Spec × String) :=
  let spur := fun (z : Nat) => toothedSpec 2 z 10
  let turned := fun (hand : Approx.Hand) (angle : Rat) => toothedSpec 2 20 10 (helix := angle) (hand := hand)
  [("two modules", spur 20, toothedSpec 1 20 10, "one module"), ("two pressure angles", spur 20, toothedSpec 2 20 10 (pressure := 25), "pressure"),
    ("one hand", turned .right 20, turned .right 20, "left-handed"), ("two angles", turned .right 20, turned .left 25, "same angle"),
    ("tips not cut", toothedSpec 2 8 10, spur 20, "make it for a mate of 8 teeth with the profile shift 0.533"), ("two of 6 teeth", toothedSpec 2 6 10 (mate := some { teeth := 6, shift := 0.65 }),
      toothedSpec 2 6 10 (mate := some { teeth := 6, shift := 0.65 }), "on average"),
    ("a ring for another gear", ringSpec 2 42 30 10 100, spur 15, "mate of 15"), ("a ring too near", spur 38, ringSpec 2 42 38 10 100, "run into each other"),
    ("ring and ring", ringed, ringed, "do not run"), ("bevel and spur", bevels 20 30 90, spur 30, "do not run"),
    ("two shaft angles", bevels 20 30 90, bevels 30 20 80, "one angle"), ("another cone", bevels 20 30 90, bevels 20 30 90, "cones differ"),
    ("two worms", wormSpec 2 1 20 40, wormWheelSpec 2 30 2 20 12, "both have to have"),
    ("worm and wheel of two hands", wormSpec 2 2 20 40, wormWheelSpec 2 30 2 20 12 (hand := .left), "hands")]

/-- Whether the gear `h`, in the place `p`, has the middle of a space in the direction `back`, which goes from its axis to the place of contact, at the height of the
first gear's lower end. Its teeth are taken to go on as far as that. -/
def faces (h : Spec) (p : Spec.Place) (back : P3) : Bool :=
  -- In the gear's own frame that is half a step from a tooth.
  let mid := fun (x : Surd) => (Iv.ofSurd x).mid
  let (x, y) := (mid (back.dot p.seat.i), mid (back.dot p.seat.j))
  let step := 4 * quarterTurn / h.teeth
  let ahead := if h.double then (h.round.map (·.twist.mid)).getD 0 * -(mid p.seat.o.z) else 0
  match (Fix.angle 80 (.ofRat 80 x) (.ofRat 80 y)).map fun a => ((a.toIv 80).mid - ahead) / step - 1 / 2 with
  | some turns => (turns - (turns + 1 / 2).floor).abs < mkRat 1 (10 ^ 9)
  | none => false

/-- Runs the tests and gives how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (what, x, v) in sizes do
    unless x.any (near · v) do failed := failed + 1; say s!"FAILED {what}: {x.map (Iv.decimalOf ·.mid 15)}, not {Iv.decimalOf v 15}"
  for (what, g, h, far, contact) in pairs do
    match g.meets h with
    | .error e => failed := failed + 1; say s!"FAILED {what}: {e.why}"
    | .ok p =>
      unless near p.distance far do failed := failed + 1; say s!"FAILED {what}: {Iv.decimalOf p.distance.mid 15} apart, not {Iv.decimalOf far 15}"
      if let some c := contact then
        unless about p.contact c do failed := failed + 1; say s!"FAILED {what}: {Iv.decimalOf p.contact 15} teeth in contact, not {Iv.decimalOf c 15}"
      unless 1 ≤ p.contact do failed := failed + 1; say s!"FAILED {what}: {Iv.decimalOf p.contact 5} teeth in contact"
      let s := p.seat
      unless s.i.dot s.i == 1 && (s.i.dot s.j).isZero && (s.i.cross s.j - s.k).isZero do failed := failed + 1; say s!"FAILED {what}: its frame"
      -- The first gear has a tooth on `+x`, and so on the side of contact for a pair of external gears.
      let back : Option P3 := match g.kind, h.kind with
        | .external, .external | .worm _, .wheel .. | .wheel .., .worm _ => some (vec (-1) 0 0)
        | .external, .ring _ | .ring _, .external => some (vec 1 0 0)
        | .bevel _, .bevel _ => some (vec 0 0 1 - V3.smul (s.k.dot (vec 0 0 1)) s.k)
        | _, _ => none
      if let some back := back then
        unless faces h p back do failed := failed + 1; say s!"FAILED {what}: no space of the second gear faces the first tooth"
  -- A herringbone rack that begins 2 above its gear stands `2 tan 25°` farther along, where its teeth have gone by then.
  match (toothedSpec 2 20 20 (helix := 25) (double := true)).meets (rackSpec 2 8 16 5 (helix := 25) (double := true) (hand := .left)) with
  | .ok p => unless about (Iv.ofSurd p.seat.o.y).mid 0.932615316309990 do
      failed := failed + 1; say s!"FAILED a herringbone rack: at {Iv.decimalOf (Iv.ofSurd p.seat.o.y).mid 15}"
  | .error e => failed := failed + 1; say s!"FAILED a herringbone rack: {e.why}"
  -- The place of a spur gear beside another is that of `Gear.spur`, which has its own tests.
  for z in [12, 13] do
    match Gear.spur 2 z 10, Gear.spur 2 z 10 (beside := 20), (toothedSpec 2 20 10).meets (toothedSpec 2 z 10) with
    | .ok s, .ok t, .ok p => match s.placed p.seat.o p.seat.i p.seat.j p.seat.k with
      | .ok s =>
        -- Points on a circle a little outside the pitch circle, where a gear has as much tooth as space.
        let same := (List.range 97).all fun k =>
          let (c, si) := degrees (360 * k / 97 + 1 / 7)
          let q := vec (Surd.ofRat (20 + z) + Surd.ofRat z * c) (Surd.ofRat z * si) 5
          s.holds q == t.holds q
        unless same do failed := failed + 1; say s!"FAILED {z} teeth beside 20: not where Gear.spur puts them"
      | .error e => failed := failed + 1; say s!"FAILED {z} teeth beside 20: {e.why}"
    | _, _, _ => failed := failed + 1; say s!"FAILED {z} teeth beside 20: refused"
  for (what, g, word) in refusals do
    match g.checked with
    | .ok _ => failed := failed + 1; say s!"FAILED {what}: not refused"
    | .error e => unless (e.why.splitOn word).length > 1 do failed := failed + 1; say s!"FAILED {what}: {e.why}"
  for (what, g, h, word) in misfits do
    match g.meets h with
    | .ok _ => failed := failed + 1; say s!"FAILED {what}: not refused"
    | .error e => unless (e.why.splitOn word).length > 1 do failed := failed + 1; say s!"FAILED {what}: {e.why}"
  -- The shift that few teeth are given, and the least number that needs none.
  for (z, s) in ([(6, 0.650), (8, 0.533), (11, 0.357), (12, 0), (20, 0)] : List (Nat × Rat)) do
    unless shiftFor z = s do failed := failed + 1; say s!"FAILED {z} teeth: the shift {shiftFor z}, not {s}"
  unless (Across.of 20 0).least = leastTeeth 20 && (Across.of 25 0).least = leastTeeth 25 do
    failed := failed + 1; say "FAILED the least number of teeth: not that of Gear.spur"
  -- Every type is refused as not made only after its numbers were found to fit.
  let made : List (String × Option Refusal) :=
    let no := fun {α : Type} (r : Res α) => match r with | .error e => some e | .ok _ => none
    [("toothed", no (toothed 2 20 10)), ("ring", no (ring 2 42 15 10 100)), ("rack", no (rack 2 9 10 5 (name := "rack"))), ("bevel", no (bevel 2 20 30 10)),
      ("worm", no (worm 2 1 20 40)), ("wormWheel", no (wormWheel 2 30 1 20 12))]
  for (what, e) in made do
    unless e.any fun e => e.operation == some s!"Gear.{what}" && (e.why.splitOn "not made yet").length > 1 do
      failed := failed + 1; say s!"FAILED {what}: {e.map (·.why)}"
  -- Names of faces are told once each.
  for g in [helical, { helical with double := true }, ringed, bevels 20 30 90, rackSpec 2 9 10 5, wormSpec 2 2 20 40 (bore := 5)] do
    unless g.faceNames.eraseDups.length = g.faceNames.length do failed := failed + 1; say s!"FAILED {g.told}: a name of a face is there twice"
  say s!"numbers of gears: {sizes.length} sizes, {pairs.length} pairs, {refusals.length + misfits.length} refusals"
  return failed

end GearSpecTests
