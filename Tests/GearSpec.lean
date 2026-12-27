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
/-- A gear of module 1 with the shift `s`, for a mate of `z'` teeth with the shift `s'`. -/
def low (z z' : Nat) (s s' : Rat) : Spec := toothedSpec 1 z 5 (shift := some s) (mate := some { teeth := z', shift := s' })
def bevels (z z' : Nat) (shaft : Rat) : Spec := bevelSpec 2 z z' 10 (shaft := shaft) (spiral := 35) (backlash := 0.1)

/-- Sizes with their right values. -/
def sizes : List (String × Option Iv × Rat) :=
  let bevel := fun (z z' : Nat) (shaft pitch back base tip root spiral half : Rat) =>
    let c := (bevels z z' shaft).cone
    let straight := (bevelSpec 2 z z' 10 (shaft := shaft)).cone
    [("pitch cone", c.map (·.pitch), pitch), ("cone distance", c.map (·.distance), back), ("base cone", straight.map (·.base), base), ("tip cone", c.map (·.tip), tip),
      ("root cone", c.map (·.root), root), ("spiral", c.map (·.spiral), spiral), ("half a tooth", c.map (·.half), half)].map
        fun (n, x, v) => (s!"bevel gear {z}/{z'} at {shaft}: {n}", x, v)
  [("helical pitch", helical.round.map (·.pitch), 34.204715487837244), ("helical base", helical.round.map (·.base), 31.740774747862683),
    ("helical tip", helical.round.map (·.tip), 36.204715487837244), ("helical root", helical.round.map (·.root), 31.704715487837244),
    ("helical twist", helical.round.map (·.twist), 0.013632847152926), ("helical half a tooth", helical.round.map (·.half), 0.049939955874806),
    ("left-handed twist", ({ helical with hand := .left } : Spec).round.map (·.twist), -0.013632847152926),
    ("tip of 20 beside 8", many.round.map (·.tip), 21.889362160223110),
    ("tip of 20 alone", (toothedSpec 2 20 10).round.map (·.tip), 22), ("root of 8", few.round.map (·.root), 6.566),
    ("tip of a ring", (ringSpec 2 42 18 10 100).round.map (·.tip), 40.37566753233501800), ("root of a ring", ringed.round.map (·.root), 44.5),
    ("tip of 30 with shifts below 0", (low 30 30 (-0.5) (-0.5)).round.map (·.tip), 14.960594958407229),
    ("tip of 40 with shifts below 0", (low 40 100 (-1) (-0.8)).round.map (·.tip), 19.492957333578256),
    ("tip of 100 with shifts below 0", (low 100 40 (-0.8) (-1)).round.map (·.tip), 49.640345628020969),
    ("tip of a shifted ring", (ringSpec 2 42 15 10 100 (shift := some 0.5) (pinionShift := some 0.2)).round.map (·.tip), 41.02890071816119617),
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
    ("herringbone, the wider one second", toothedSpec 2 31 16 (helix := 25) (double := true) (hand := .left), toothedSpec 2 20 20 (helix := 25) (double := true),
      34.204715487837244 * 51 / 31, none),
    ("helical of two widths", toothedSpec 2 20 20 (helix := 25), toothedSpec 2 31 12 (helix := 25) (hand := .left), 34.204715487837244 * 51 / 31, none),
    ("helical in a ring", toothedSpec 2 20 20 (helix := 25), ringSpec 2 51 20 12 160 (helix := 25), 34.204715487837244, none),
    ("herringbone in a ring", toothedSpec 2 20 20 (helix := 25) (double := true), ringSpec 2 51 20 12 160 (helix := 25) (double := true),
      34.204715487837244, none),
    ("a ring about a herringbone gear", ringSpec 2 51 20 12 160 (helix := 25) (double := true), toothedSpec 2 20 20 (helix := 25) (double := true),
      34.204715487837244, none),
    ("herringbone on a rack", toothedSpec 2 31 20 (helix := 25) (double := true), rackSpec 2 9 12 5 (helix := 25) (double := true) (hand := .left),
      34.204715487837244, none),
    ("a rack under a herringbone gear", rackSpec 2 8 12 5 (helix := 25) (double := true) (hand := .left), toothedSpec 2 31 20 (helix := 25) (double := true),
      34.204715487837244, none),
    ("a rack of 9 under a helical gear", rackSpec 2 9 12 5 (helix := 25), toothedSpec 2 31 20 (helix := 25) (hand := .left), 34.204715487837244, none),
    ("15 in 42", spur 15, ringed, 27, none), ("42 about 15", ringed, spur 15, 27, none),
    ("shifted in a ring", toothedSpec 2 15 10 (shift := some 0.2), ringSpec 2 42 15 10 100 (shift := some 0.5) (pinionShift := some 0.2),
      27.559141789165828, none),
    ("40 on a rack", spur 40, rackSpec 2 9 10 5, 40, some 1.847171360406579), ("rack under 8", rackSpec 2 8 10 5, few, 9.066, none),
    ("shifts below 0", low 30 30 (-0.5) (-0.5), low 30 30 (-0.5) (-0.5), 28.772912779266313, none),
    ("shifts far below 0", low 40 100 (-1) (-0.8), low 100 40 (-0.8) (-1), 67.942696606118872, none),
    ("bevel without a spiral", bevelSpec 1 20 30 5, bevelSpec 1 30 20 5, 0, some 1.684823643731134905),
    ("bevel with a spiral of 35", bevelSpec 1 20 30 5 (spiral := 35), bevelSpec 1 30 20 5 (spiral := 35) (hand := .left), 0, some 2.831434332659625463),
    ("bevel with a spiral of 45", bevelSpec 1 20 30 5 (spiral := 45), bevelSpec 1 30 20 5 (spiral := 45) (hand := .left), 0, some 3.292369472422028266),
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
    ("a ring whose spaces close", ringSpec 1 37 15 5 50 (pressure := 30), "close at their roots"),
    ("a bevel gear whose spaces close", bevelSpec 1 200 200 20 (pressure := 30) (spiral := 30), "close at their roots"),
    ("pointed bevel teeth", bevelSpec 1 14 14 3 (backlash := 1.25), "pointed"),
    ("12 teeth with a shift below 0", toothedSpec 1 12 5 (shift := some (-0.5)), "nearer to 0"),
    ("20 teeth with a shift below 0", toothedSpec 1 20 5 (shift := some (-1)), "nearer to 0"),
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
  -- The tips of these two overlap by less than the enclosures of the sizes are wide.
  let edge : Rat := 0.4067057108483663867284889456
  [("a ring too near by less than the enclosures tell", toothedSpec 2 30 10 (shift := some edge),
      ringSpec 2 37 30 10 100 (shift := some edge) (pinionShift := some edge), "run into each other"),
    ("two modules", spur 20, toothedSpec 1 20 10, "one module"), ("two pressure angles", spur 20, toothedSpec 2 20 10 (pressure := 25), "pressure"),
    ("one hand", turned .right 20, turned .right 20, "left-handed"), ("two angles", turned .right 20, turned .left 25, "same angle"),
    ("tips not cut", toothedSpec 2 8 10, spur 20, "make it for a mate of 8 teeth with the profile shift 0.533"), ("two of 6 teeth", toothedSpec 2 6 10 (mate := some { teeth := 6, shift := 0.65 }),
      toothedSpec 2 6 10 (mate := some { teeth := 6, shift := 0.65 }), "on average"),
    ("a ring for another gear", ringSpec 2 42 30 10 100, spur 15, "mate of 15"), ("a ring too near", spur 38, ringSpec 2 42 38 10 100, "run into each other"),
    ("ring and ring", ringed, ringed, "do not run"), ("bevel and spur", bevels 20 30 90, spur 30, "do not run"),
    ("shifts below 0 without a mate", toothedSpec 1 30 5 (shift := some (-0.5)), toothedSpec 1 30 5 (shift := some (-0.5)), "make it for a mate"),
    -- The gear's flank ends at 5.955 on the line of contact and the ring's begins at 9.600.
    ("a helical gear that does not reach its ring", toothedSpec 1 11 20 (helix := 30) (shift := some 1),
      ringSpec 1 76 11 20 200 (helix := 30) (shift := some (-1)) (pinionShift := some 1), "do not reach each other"),
    ("a herringbone gear that does not reach its ring", toothedSpec 1 14 40 (helix := 30) (double := true) (shift := some 1),
      ringSpec 1 79 14 40 200 (helix := 30) (double := true) (shift := some (-1)) (pinionShift := some 1), "do not reach each other"),
    ("two shaft angles", bevels 20 30 90, bevels 30 20 80, "one angle"), ("another cone", bevels 20 30 90, bevels 20 30 90, "cones differ"),
    ("two worms", wormSpec 2 1 20 40, wormWheelSpec 2 30 2 20 12, "both have to have"),
    ("worm and wheel of two hands", wormSpec 2 2 20 40, wormWheelSpec 2 30 2 20 12 (hand := .left), "hands")]

/-- Whether the gear `h`, in the place `p`, has the middle of a space in the direction `back`, which goes from its axis to the place of contact. -/
def faces (h : Spec) (p : Spec.Place) (back : P3) : Bool :=
  -- In the gear's own frame that is half a step from a tooth.
  let mid := fun (x : Surd) => (Iv.ofSurd x).mid
  let (x, y) := (mid (back.dot p.seat.i), mid (back.dot p.seat.j))
  let step := 4 * quarterTurn / h.teeth
  match (Fix.angle 80 (.ofRat 80 x) (.ofRat 80 y)).map fun a => (a.toIv 80).mid / step - 1 / 2 with
  | some turns => (turns - (turns + 1 / 2).floor).abs < mkRat 1 (10 ^ 9)
  | none => false

/-- The middle of an enclosure as a floating-point number. -/
def float (x : Iv) : Float := x.mid.num.toFloat / x.mid.den.toFloat

/-- The turn of the teeth of `g` at the height `z` over its foot, as a share of `full`, which is that of the lower half for each unit of height. -/
def turned (g : Spec) (full z : Float) : Float := if g.double then full * min z (float (.ofSurd g.width) - z) else full * z

/-- How far from each other the middle of a tooth of the first gear and that of a space of the second are at the place of contact, in teeth, at the
height `z` over the foot of the first. It is told from the twist of each gear and the frame of the second. -/
def stray (g h : Spec) (p : Spec.Place) (z : Float) : Option Float := do
  let of := fun (x : Surd) => float (.ofSurd x)
  let up := z - of p.seat.o.z
  let turn := Float.atan2 (of p.seat.i.y) (of p.seat.i.x)
  let pi : Float := 3.141592653589793
  -- For a gear, how far a tooth is from the direction `way`, counterclockwise. For a rack, how far one is from the pitch point, along `y`.
  let gear := fun (g : Spec) (s : Gear.Round) (turn way z : Float) => (turn + turned g (float s.twist) z - way) * g.teeth.toFloat / (2 * pi)
  let rack := fun (g : Spec) (s : Gear.Flat) (z : Float) => turned g (float s.lean) z / float s.pitch + (if g.teeth % 2 = 0 then 0.5 else 0)
  let off ← match g.kind, h.kind with
    -- Teeth that pass outside of each other turn opposite ways, and inside of each other one way.
    | .external, .external => pure (gear g (← g.round) 0 0 z + gear h (← h.round) turn pi up)
    | .external, .ring _ => pure (gear g (← g.round) 0 0 z - gear h (← h.round) turn 0 up)
    | .ring _, .external => pure (gear g (← g.round) 0 0 z - gear h (← h.round) turn 0 up)
    | .external, .rack _ => do
      let t ← h.flat
      pure (gear g (← g.round) 0 0 z - (rack h t up + of p.seat.o.y / float t.pitch))
    | .rack _, .external => do
      -- Seen from the gear, whose tooth points to `-y`, a turn counterclockwise is a way along `+x`.
      let t ← g.flat
      pure (rack g t z - of p.seat.o.x / float t.pitch - gear h (← h.round) turn (-pi / 2) up)
    | _, _ => none
  let off := off - 0.5
  return (off - off.round).abs

/-- How deep the corner at the tip of a ring's tooth gets into the root of the gear that runs in it, for a module of 1 and without play or shift, over all
places of the two. The root is the curve that the round corner of a rack leaves, whose teeth are straight as far as 1 below the pitch line and
reach 5/4 below it. Depths are along the circle about the gear's axis. Only teeth without undercut are meant. -/
def bitten (teeth pinion : Nat) (tip : Float) : Float := Id.run do
  let pi : Float := 3.141592653589793
  let a := pi / 9
  let (z, y) := (teeth.toFloat, pinion.toFloat)
  let (r, c) := (y / 2, (z - y) / 2)
  -- The corner of the ring's tooth, whose middle is on `+x` at the start, as is that of a space of the gear.
  let at_ := (z / 2 * a.cos / tip).acos
  let half := pi / (2 * z) - (a.tan - a) + (at_.tan - at_)
  let round := 0.25 / (1 - a.sin)
  let (cx, cy) := (pi / 4 - 1.25 * a.tan - round * a.cos / (1 + a.sin), round - 1.25)
  -- The point of the root for the angle `b` of the normal: its distance from the axis, and its angle from the middle of the space.
  let root := fun (b : Float) =>
    let (x, h) := (cx + round * b.cos, cy - round * b.sin)
    let across := -(h / b.tan)
    let f := (x - across) / r
    let (u, v) := (across * f.cos + (r + h) * f.sin, (r + h) * f.cos - across * f.sin)
    ((u * u + v * v).sqrt, Float.atan2 u v)
  let mut worst : Float := 0
  for i in [0:4001] do
    let f := (i.toFloat / 2000 - 1) * 2 * pi / y
    let g := half + f * y / z
    -- The corner in the gear's frame, which has turned by `f`.
    let (u, v) := (tip * g.cos - c, tip * g.sin)
    let (d, t) := ((u * u + v * v).sqrt, Float.atan2 v u - f)
    let (top, low) := ((root a).1, (root (pi / 2)).1)
    if d < top && d > low then
      let mut lo := a
      let mut hi := pi / 2
      for _ in [0:50] do
        let m := (lo + hi) / 2
        if (root m).1 > d then lo := m else hi := m
      worst := max worst (d * (t.abs - (root lo).2))
  return worst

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
      -- For worms and bevel gears one section is compared: the first gear has a tooth on `+x`.
      let back : Option P3 := match g.kind, h.kind with
        | .worm _, .wheel .. | .wheel .., .worm _ => some (vec (-1) 0 0)
        | .bevel _, .bevel _ => some (vec 0 0 1 - V3.smul (s.k.dot (vec 0 0 1)) s.k)
        | _, _ => none
      if let some back := back then
        unless faces h p back do failed := failed + 1; say s!"FAILED {what}: no space of the second gear faces the first tooth"
      -- Teeth on cylinders and racks are compared at both ends of the width that they share, in its middle and between.
      let of := fun (x : Surd) => float (.ofSurd x)
      if g.kind matches .external | .ring _ | .rack _ then
        let (low, high) := (max 0 (of s.o.z), min (of g.width) (of s.o.z + of h.width))
        for part in [0, 0.25, 0.5, 0.8, 1] do
          match stray g h p (low + (high - low) * part) with
          | some e => unless e < 1e-9 do failed := failed + 1; say s!"FAILED {what}: {e} teeth out of step at {part} of the common width"
          | none => failed := failed + 1; say s!"FAILED {what}: not compared"
  for (z, y) in ([(60, 20), (60, 30), (60, 40), (80, 40), (42, 18)] : List (Nat × Nat)) do
    match (ringSpec 1 z y 5 (.ofRat (z + 10))).round with
    | some s =>
      let e := bitten z y (float s.tip)
      unless e < 1e-9 do failed := failed + 1; say s!"FAILED {y} teeth in a ring of {z}: its tips cut {e} into the roots"
    | none => failed := failed + 1; say s!"FAILED {y} teeth in a ring of {z}: no sizes"
  -- Where a flank begins is enclosed to the bits that are asked for: 15 teeth have an undercut, and 15 with a shift have none.
  for (z, s, v) in ([(15, 0, 0.171352534039505192), (15, 0.2, 0.226107554812045696), (18, 0, 0.154376889767931345)] : List (Nat × Rat × Rat)) do
    let (a, b) := ((Across.of 20 0).start z (.ofRat 0) s, (Across.of 20 0).start z (.ofRat 0) s 256)
    unless near a v && b.hi - b.lo < mkRat 1 (2 ^ 240) && a.lo ≤ b.hi && b.lo ≤ a.hi do
      failed := failed + 1; say s!"FAILED the flank of {z} teeth begins at {Iv.decimalOf a.mid 18}"
  -- The play is not rounded: 1/30 of the module has no end as a number in twos. Where the flank of a gear and that of its mate begin with a rounded play is
  -- outside of what encloses it for the true one, at any number of bits.
  let loose := ringSpec 3 42 15 30 200 (pressure := 25) (backlash := 0.1) (shift := some 0) (pinionShift := some 0)
  for n in [Iv.bits, 200] do
    let true_ := (loose.across 300).start 15 (Iv.quot (.ofRat 1) (.ofRat 30) 400) 0 300
    let own := { loose with kind := .external, teeth := 15, mate := none }
    for (what, a) in [("its mate", (loose.known n).mateStart.get), ("the gear", (own.known n).start.get)] do
      unless a.lo ≤ true_.lo && true_.hi ≤ a.hi do failed := failed + 1; say s!"FAILED where the flank of {what} begins at {n} bits: not with the true play"
  -- Teeth that are cut short for their mate end at one height at any number of bits.
  let cut6 := toothedSpec 1 6 5 (mate := some { teeth := 20 })
  unless (cut6.round 128).any fun a => (cut6.round 256).any fun b => a.tip.lo == b.tip.lo && a.tip.hi == b.tip.hi do
    failed := failed + 1; say "FAILED the tip of 6 teeth depends on the bits"
  -- The spaces of a ring for few teeth: the tips of the gear have 1/4 of the module below them, and the space does not close.
  for (z, y, p) in ([(12, 6, 20), (16, 6, 20), (18, 6, 20), (20, 6, 25)] : List (Nat × Nat × Rat)) do
    let g := ringSpec 1 z y 5 (.ofRat (z + 10)) (pressure := p)
    let mate := toothedSpec 1 y 5 (pressure := p) (mate := some { teeth := z, shift := g.shift, ring := true })
    let some s := g.round | failed := failed + 1; say s!"FAILED a ring of {z}: no sizes"
    let some t := mate.round | failed := failed + 1; say s!"FAILED {y} teeth: no sizes"
    let space := (g.ringSpace s.across s.root).mid
    unless leastSpace ≤ space && near (s.root - t.tip - Iv.ofRat ((z - y : Nat) / 2)) (1 / 4) && s.root.hi < z / 2 + 5 / 4 + g.shift do
      failed := failed + 1; say s!"FAILED a ring of {z} for {y}: a space of {Iv.decimalOf space 5} at its root"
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
  -- A backlash of just as much as is told to be the limit is taken for every type, whatever the module, and a little more is refused.
  let most : Rat := 2 * quarterTurn - 4 * (Across.of 20 0).tan.mid - 2 / 5
  for (what, m) in [("2", (2 : Surd)), ("√2", (Surd.sqrtRat? 2).getD 0), ("√3 / 7", (Surd.sqrtRat? 3).getD 0 / 7)] do
    for g in [toothedSpec m 20 m, toothedSpec m 20 m (helix := 45), ringSpec m 60 20 m (m * 80), rackSpec m 20 m m, bevelSpec m 20 30 m,
        wormSpec m 2 (m * 10) (m * 20), wormWheelSpec m 30 2 (m * 10) m] do
      let limited := fun (x : Rat) => match ({ g with backlash := m * Surd.ofRat x } : Spec).checked with
        | .ok _ => false
        | .error e => (e.why.splitOn "above about").length > 1 || (e.why.splitOn "is not told").length > 1
      if limited most then failed := failed + 1; say s!"FAILED {g.told} of the module {what}: the largest backlash is refused"
      unless limited (most + 1 / 1000) do failed := failed + 1; say s!"FAILED {g.told} of the module {what}: more than the largest backlash is not refused"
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
