import LeanKernel.Gears
import LeanKernel.Cutting
import LeanKernel.Holes

/-!
# Tests of racks

Integrating across the teeth gives a rectangle and one trapezoid per tooth. The shear
changes neither area nor height. For a rolling pair the backlash leaves a gap. Load both
sides in turn. The samples bracket the transition from clearance to interference.
They do not locate the exact point of contact of a fitted arc.

## Tags

rack, gear, volume, test
-/

namespace GearRackTests
open LeanKernel Gear Solid

/-- Use the same entry point as a part that asks for a rack. -/
private def made (g : Spec) : Res Solid :=
  match g.kind with
  | .rack under => rack g.module g.teeth g.width under g.pressure g.backlash g.angle
      g.hand g.double "bar"
  | _ => refuse .invalid "a rack was expected"

/-- Volume from the two parallel sides of a tooth and the length under all of them. -/
private def expected (g : Spec) (under : Surd) (p : RackProfile) : Surd :=
  let small := (p.pitch - g.backlash) / 2 - 2 * g.module * p.slope
  let large := (p.pitch - g.backlash) / 2 + 5 * g.module * p.slope / 2
  let length := Surd.ofRat (g.teeth - 1 : Nat) * p.pitch + large
  let area := (small + large) * 9 * g.module / 8
  g.width * (length * under + Surd.ofRat g.teeth * area)

/-- Check the chosen plane dimensions against the record, including its sense of hand. -/
private def dimensions (p : RackProfile) (f : Gear.Flat) : Bool :=
  let has := fun (i : Iv) (x : Surd) => (Surd.ofRat i.lo).le x && x.le (Surd.ofRat i.hi)
  has f.pitch p.pitch && has f.half p.half && has f.root p.root && has f.tip p.tip &&
    has f.lean p.lean && has f.slope p.slope

/-- The first tooth has the least x. At the fold the shift reverses. -/
private def centre (g : Spec) (p : RackProfile) (k : Nat) (z : Surd) : Surd :=
  let height := if g.double && (g.width / 2).lt z then g.width - z else z
  p.lean * height + (Surd.ofRat k - Surd.ofRat (g.teeth - 1 : Nat) / 2) * p.pitch

/-- Probe each flank, each land and both ends of the backing at five heights. -/
private def sections (s : Solid) (g : Spec) (p : RackProfile) (under : Surd) : Bool :=
  let m := g.module
  let dy := (if under.lt m then under else m) / 4
  let back := p.root - under
  let endHalf := p.halfAt p.root
  -- Stay inside the tip and the adjacent space.
  let dx := p.halfAt p.tip * (p.pitch / 2 - endHalf) / p.pitch
  ([0, g.width / 4, g.width / 2, 3 * g.width / 4, g.width] : List Surd).all fun z =>
    let at_ := fun (x y : Surd) => s.holds (vec x y z)
    let left := centre g p 0 z - endHalf
    let right := centre g p (g.teeth - 1) z + endHalf
    let mid := (back + p.root) / 2
    at_ (left + dx) mid && !at_ (left - dx) mid &&
      at_ (right - dx) mid && !at_ (right + dx) mid &&
      at_ ((left + right) / 2) (back + dy) && !at_ ((left + right) / 2) (back - dy) &&
      (List.range g.teeth).all fun k =>
        let c := centre g p k z
        let gap := c + p.pitch / 2
        at_ c (p.tip - dy) && !at_ c (p.tip + dy) &&
          (k + 1 == g.teeth || (at_ gap (p.root - dy) && !at_ gap (p.root + dy))) &&
          ([0, m / 2, -m] : List Surd).all fun y =>
            [(-1 : Surd), 1].all fun side =>
              let x := c + side * ((p.pitch - g.backlash) / 4 - p.slope * y)
              at_ (x - side * dx) y && !at_ (x + side * dx) y

/-- Pick both edges of each flank where there is a root and the tip edge otherwise.
A wrong neighbour or a wrong half must give a definite refusal. -/
private def edges (s : Solid) (g : Spec) (p : RackProfile) (b : Brep)
    (names : List (List Naming)) : Res Unit := do
  for part in (if g.double then [".lower", ".upper"] else [""]) do
    let pick := fun (land f : String) => b.pickNamed s names [.edge land ("bar.flank." ++ f)]
    let check (land f : String) (k : Nat) (y sign : Surd) : Res Unit := do
      let [i] ← pick land (f ++ part) | throw s!"missing edge at {land}, flank {f}{part}"
      let some e := b.edges[i]? | throw "missing flank edge"
      let q := e.mark
      unless q.z.sign > 0 && q.z.lt g.width do throw s!"edge ends at {q}"
      if part == ".lower" && !(q.z.lt (g.width / 2)) then throw s!"{f}{part} above the bend"
      if part == ".upper" && !((g.width / 2).lt q.z) then throw s!"{f}{part} below the bend"
      unless q.y == y && q.x == centre g p k q.z + sign * p.halfAt y do
        throw s!"wrong edge at {land}, flank {f}{part}"
    for k in [0:g.teeth] do
      check "bar.tip" s!"{k + 1}.right" k p.tip (-1)
      check "bar.tip" s!"{k + 1}.left" k p.tip 1
    for j in [1:g.teeth] do
      let root := s!"bar.root.{j}{part}"
      check root s!"{j}.left" (j - 1) p.root 1
      check root s!"{j + 1}.right" j p.root (-1)
      let other := if part == ".lower" then ".upper" else ".lower"
      let wrong := [s!"{j}.right{part}"] ++ if g.double then [s!"{j}.left{other}"] else []
      for f in wrong do
        match pick root f with
        | .error e => unless e.kind == .invalid do throwThe Refusal e
        | .ok _ => throw s!"{root} on the wrong edge {f}"

private def examples : List (String × Spec) := [
  ("one tooth", rackSpec 1 1 2 1),
  ("straight", rackSpec 2 4 5 3),
  ("left", rackSpec 2 3 5 3 (pressure := 14) (helix := 25) (hand := .left)),
  ("right", rackSpec 2 4 5 3 (pressure := 30) (helix := 45)),
  ("double", rackSpec 2 3 6 3 (backlash := 1 / 10) (helix := 20) (double := true)),
  ("root lengths", rackSpec (LeanKernel.root 2) 2 (LeanKernel.root 3) 1)]

private def check (g : Spec) : Res Unit := do
  let s ← made g
  let .rack under := g.kind | throw "no rack"
  let some f := g.flat | throw "no dimensions"
  let some unit := ({ g with module := 1, backlash := 0 } : Spec).flat | throw "no profile"
  let p := g.rackProfile unit
  unless dimensions p f do throw "dimensions outside the record"
  unless sections s g p under do throw "rack section"
  let b ← Brep.make s
  let r ← b.measure
  unless r.exactness == .rounded && s.remarks.any (·.contains "pitch") do
    throw s!"mark {r.exactness}, {s.remarks}"
  let v := expected g under p
  unless (r.volume - Val.ofSurd v).isZero do throw s!"volume {r.volume}, expected {v}"
  let names := b.edgeNaming s
  let got := ((b.faceNaming s names).flatMap (·.sure)).eraseDups
  let want := g.faceNames.map ("bar." ++ ·)
  unless got.length == want.length && want.all got.contains do
    throw s!"faces {got}, expected {want}"
  edges s g p b names
  let (_, verdict) ← Step.fileChecked "rack" [b]
  unless verdict.left.isEmpty do throw s!"STEP: {verdict.left}"

/-- All three cuts take a known length through the back, parallel to z. -/
private def machining (s : Solid) : Res Unit := do
  let v := (← s.report).volume
  let bevel ← s.chamferedOn [.edge "bar.back" "bar.start"] (.two 1 1)
  let round ← s.filletedOn [.edge "bar.back" "bar.end"] 1
  let hole ← s.drilledOn (.face "bar.top") [(0, -4)] (.through 2)
  for (what, cut, loss) in [("chamfer", bevel, (5 : Val) * Val.ofSurd (1 / 2)),
      ("round", round, 5 * (1 - Val.pi * Val.ofSurd (1 / 4))), ("hole", hole, 5 * Val.pi)] do
    let r ← cut.report
    unless (v - r.volume - loss).isZero do throw s!"{what} took {v - r.volume}, expected {loss}"
  let halves ← s.split (.plane (vec 0 0 (5 / 2)) (vec 0 0 1)) (name := "halves")
  unless halves.list.length == 2 do throw "split"
  for h in halves.list do
    unless (2 * (← h.solid.report).volume - v).isZero do throw s!"volume of {h.name}"

/-- A boundary that cannot be resolved does not count as clearance or as interference. -/
private def intersects (s t : Solid) : Res Bool := do
  let b ← Brep.make (s ∩ t)
  unless b.closed && b.exactness != .approximate do throw "uncertain intersection"
  return !(b.edges.isEmpty && b.whole.isEmpty)

/-- On the ideal working flank the line normal to it through the pitch point has
`X - 20 = sign * tan(20°) * Y`. Choose the tooth nearest to the pitch point.
At overload require an interior point on the material side of that named wall
and an open gap just beyond it. Strict signs on all the planes and cylinders
exclude a boundary-only intersection. -/
private def expectedFlank (pinion bar : Solid) (g : Spec) (advance sign off : Rat) :
    Res Unit := do
  let some f := g.flat | throw "no rack pitch"
  let p := f.pitch.mid
  let slope := f.slope.mid
  let a := advance + sign * f.half.mid
  let turns := (a / p + 1 / 2).floor
  let y := (a - p * turns) / (1 + slope * slope)
  let x := 20 + sign * slope * y
  let gap := (Int.ofNat (g.teeth / 2) - turns).toNat
  unless 0 < gap && gap < g.teeth do throw "no internal gap"
  let label := if sign > 0 then s!"bar.flank.{gap + 1}.right" else s!"bar.flank.{gap}.left"
  let [wall] := bar.facesCalled label | throw s!"expected one wall for {label}"
  let site := fun (d : Rat) => vec (Surd.ofRat x) (Surd.ofRat (y - sign * d)) (5 / 2)
  let free := site (3 * off)
  let pair := pinion ∩ bar
  if bar.holds free then throw s!"expected a gap at {free}, by {label}"
  let found := ([3 * off / 2, 7 * off / 4] : List Rat).any fun d =>
    let q := site d
    pair.holds q && wall.side q * wall.side free == -1 &&
      pair.surfsOf.all (fun surf => surf.side q != 0)
  unless found do throw s!"no interior witness by {label}, near {site 0}"

/-- Move one whole pitch in quarters. Load each flank independently.
The two offsets straddle the ideal load, with a margin of twice the requested
fit distance. The fitted arcs themselves are checked at samples only. -/
private def roll (k : Nat) : Res Unit := do
  let play : Rat := 1 / 10
  let off : Rat := 1 / 200
  let g := toothedSpec 2 20 5 (backlash := Surd.ofRat play)
  let h := rackSpec 2 8 5 3 (backlash := Surd.ofRat play)
  let frame := (← g.meets h).seat
  let s ← Gear.spur 2 20 5 (backlash := g.backlash) (within := off) (name := "pinion")
  let step := (k / 4 : Rat)
  let (c, sn) := Gear.turning (18 * step) (mkRat 1 (2 ^ 60))
  let pinion ← s.turned (Surd.ofRat c) (Surd.ofRat sn)
  let t ← made h
  let advance := 2 * Iv.pi.mid * step
  let atLoad := fun (load : Rat) =>
    t.placed (frame.o + vec 0 (Surd.ofRat (advance - load)) 0) frame.i frame.j frame.k
  let centred ← atLoad 0
  if ← intersects pinion centred then throw "centred pair interferes"
  for sign in [(1 : Rat), -1] do
    for (d, overlap) in [(play / 2 - 2 * off, false), (play / 2 + 2 * off, true)] do
      let load := sign * d
      let bar ← atLoad load
      unless (← intersects pinion bar) == overlap do
        throw s!"at load {load} expected overlap {overlap}"
      if overlap then expectedFlank pinion bar h advance sign off

/-- When the helical surface is available, supply its inside test. At the pitch
radius a tooth faces a gap. Check both centres and positions a thirty-second
of the pitch to each side of both flanks. Here R = 40/√3 and tan(30°) = 1/√3,
so each unit of rise gives 1/40 radian of turn. A double retraces its path. -/
def helicalHand (inside : Loft.Built → P3 → Res Bool) (hand : Approx.Hand) (double : Bool) :
    Res Unit := do
  let other := if hand == .right then Approx.Hand.left else .right
  let g := toothedSpec 2 20 6 (helix := 30) (hand := hand) (double := double)
  let h := rackSpec 2 8 6 3 (helix := 30) (hand := other) (double := double)
  let f := (← g.meets h).seat
  let s ← toothed 2 20 6 (helix := 30) (hand := hand) (double := double)
  let t ← (← made h).placed f.o f.i f.j f.k
  let some r := g.round | throw "no radius"
  let some p := h.flat | throw "no pitch"
  for z in [(1 : Rat), 2, 4, 5] do
    let rise := if double then min z (6 - z) else z
    let a := (if hand == .right then rise else -rise) / 40
    for (k, gap) in [((0 : Rat), false), (7, false), (-7, false), (9, true), (-9, true),
        (16, true)] do
      let b := a + Iv.pi.mid * k / 320
      let (sn, c) := sinCos b
      let q := vec (.ofRat (r.pitch.mid * c)) (.ofRat (r.pitch.mid * sn)) (.ofRat z)
      let x := vec f.o.x (.ofRat (r.pitch.mid * a + p.pitch.mid * k / 32)) (.ofRat z)
      unless (← inside s q) == !gap && t.holds x == gap do
        throw s!"pitch section at z={z}, {k}/32 from centre"

/-- A unit of height advances the teeth by one unit at 45°. In either order,
the pinion's pitch point faces a rack gap, whose half width π√2/2 lies
between 2 and 5/2. Probe just inside and just outside each side of that gap.
Allow either a turn of the pinion or a translation to set its phase. -/
private def rackPhase (pinion bar : Surd) (teeth : Nat) (hand : Approx.Hand) : Res Unit := do
  let other := if hand == .right then Approx.Hand.left else .right
  let g := toothedSpec 2 20 pinion (helix := 45) (hand := hand) (double := true)
  let h := rackSpec 2 teeth bar 3 (helix := 45) (hand := other) (double := true)
  let a := (← g.meets h).seat
  let b := (← h.meets g).seat
  let rack ← made h
  let placed ← rack.placed a.o a.i a.j a.k
  let height := (pinion - bar) / 2
  unless a.o.z == height && b.o.z == -height do throw "different middle planes"
  -- With the rack first the pinion's pitch radius points along −y at zero phase.
  let fixed := fun (x : Surd) => Fix.ofRat 80 (Iv.ofSurd x).mid
  let some angle := Fix.angle 80 (fixed (-b.i.y)) (fixed b.i.x) | throw "pinion direction"
  let radius := 20 * LeanKernel.root 2
  let close := fun (x : Surd) => x.abs.lt (Surd.ofRat (mkRat 1 (2 ^ 40)))
  unless close (a.o.x - radius) && close (b.o.y - radius) do throw "wrong pitch radius"
  unless (a.i - vec 0 1 0).isZero do throw "rack axis"
  for f in [a, b] do
    unless (f.k - vec 0 0 1).isZero && f.i.z.isZero && f.i.dot f.i == 1 &&
        (f.k.cross f.i - f.j).isZero do throw "seat axes"
  let offset := b.o.x + radius * Surd.ofRat (angle.toIv 80).mid
  for z in [pinion / 2 - 1, pinion / 2, pinion / 2 + 1] do
    let dz := if z.lt (pinion / 2) then z else pinion - z
    let centre := if hand == .right then dz else -dz
    for side in [(-1 : Surd), 1] do
      for (d, inside) in [((2 : Surd), false), (5 / 2, true)] do
        let x := centre + side * d
        unless placed.holds (vec radius x z) == inside do
          throw s!"rack second at {z}, offset {side * d}"
        unless rack.holds (vec (x + offset) 0 (z + b.o.z)) == inside do
          throw s!"rack first at {z}, offset {side * d}"

private def bad : List Spec := [
  rackSpec 0 4 5 2, rackSpec 2 0 5 2, rackSpec 2 201 5 2, rackSpec 2 4 0 2, rackSpec 2 4 5 0,
  rackSpec 2 4 5 2 (pressure := 31), rackSpec 2 4 5 2 (backlash := -1),
  rackSpec 2 4 5 2 (backlash := 3), rackSpec 2 4 5 2 (helix := 46),
  rackSpec 2 4 5 2 (double := true)]

private def refusals (bad : List Spec) : Res Unit := do
  for g in bad do
    match g.checked, made g with
    | .error e, .error e' =>
      unless e'.kind == e.kind && e'.why == e.why && e'.operation == some "Gear.rack" do
        throw e'.why
    | _, _ => throw "a bad rack was accepted"
  let h := rackSpec 2 4 5 2
  for g in [{ h with shift := 1 / 2 }, { h with bore := 1 }] do
    match g.checked, g.rackSolid "bar" with
    | .error e, .error e' =>
      unless e'.why == e.why && e'.kind == e.kind do throw e'.why
    | _, _ => throw "a rack with shift or bore was accepted"

/-- The rack cases and the number of failures. -/
def run (say : String → IO Unit) : IO Nat := do
  let widths : List (Surd × Surd) := [(6, 4), (4, 6), (6, 6)]
  let phases : List (String × (Unit → Res Unit)) := widths.flatMap fun (g, h) =>
    [Approx.Hand.right, .left].map fun hand =>
      (s!"phase {g}, {h}, {repr hand}", fun (_ : Unit) => do
        for n in [8, 9] do rackPhase g h n hand)
  let cases : List (String × (Unit → Res Unit)) := (examples.map fun (label, g) => (label, fun (_ : Unit) => check g)) ++
    [("machining", fun (_ : Unit) => do machining (← rack 2 3 5 4 (name := "bar"))),
      ("refusals", fun (_ : Unit) => refusals bad)] ++ phases ++
    ((List.range 5).map fun k => (s!"roll {k}/4", fun (_ : Unit) => roll k))
  let mut failed := 0
  for (what, test) in cases do
    let start ← IO.monoMsNow
    let result ← IO.lazyPure fun _ => test ()
    match result with
    | .ok _ => say s!"rack {what} {((← IO.monoMsNow) - start)} ms"
    | .error e =>
      failed := failed + 1
      say s!"FAILED rack {what}: {e.why}"
  return failed

end GearRackTests
