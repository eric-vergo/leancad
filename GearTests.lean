import LeanKernel.ApproxFeature
import LeanKernel.Gears
import LeanKernel.LoftCells
import LeanKernel.LoftShown
import Tests.GearRack

/-!
# Tests of gears with involute teeth

In this file gears with straight, helical and herringbone teeth are drawn, measured and written, alone and joined to solids. The corners of the triangles
have to lie where a rack cutter that rolls along the gear leaves them (`clear`). That is computed here from the cutter alone, without the curves that the
kernel draws. The same goes for a gear and a rack that slides along it. Pairs are turned through one tooth in the places that `Gear.Spec.meets` gives them, and no corner of one gear may come into the other. The bounds
on the volume have to hold numbers that were found by integrating round the outlines elsewhere. All of it is in floating point, so it is no part of
`lake exe tests`.

## Tags

gear, helical, herringbone, rack, test, mesh, STEP, volume
-/

open LeanKernel Solid Loft Gear

namespace GearTests

/-- The gear with the numbers `g`, by the function that makes it. -/
def made (g : Spec) : Res Built :=
  toothed g.module g.teeth g.width g.bore g.pressure g.backlash g.angle g.hand g.double (some g.shift) g.mate

def spur : Spec := toothedSpec 2 20 10 (bore := 8) (backlash := .ofRat (1 / 10))
/-- Fewer teeth than run without undercut, and no shift. -/
def undercut : Spec := toothedSpec 2 15 10 (bore := 6)
def few : Spec := toothedSpec 2 6 10 (mate := some { teeth := 20 })
def helical : Spec := toothedSpec 2 20 20 (bore := 8) (backlash := .ofRat (1 / 10)) (helix := 20)
def steep : Spec := toothedSpec (.ofRat (3 / 2)) 9 24 (helix := 30) (hand := .left) (mate := some { teeth := 17 })
def herringbone : Spec := toothedSpec 2 31 20 (bore := 8) (backlash := .ofRat (1 / 10)) (helix := 25) (hand := .left) (double := true)

/-- Gears, each with the volume that an integral round its outline gives, where there is one. -/
def gears : List (String × Spec × Option Float) := [
  ("20 teeth", spur, some 11824.867300454), ("15 teeth with undercut", undercut, some 6625.793634361), ("6 teeth", few, none),
  ("helical teeth", helical, some 26995.517330263), ("9 steep teeth", steep, none), ("herringbone teeth", herringbone, some 71838.876530311),
  ("a pressure angle of 30 degrees", toothedSpec 1 25 3 (pressure := 30), none), ("small teeth", toothedSpec (.ofRat (1 / 10)) 20 (.ofRat (1 / 2)), none)]

/-- How far a point is outside the gear `g`, where it has the distance `r` from the axis and the angle `a` from the middle of a tooth of the section at its
height: the least distance from it to a tooth of the cutter over all places that the cutter rolls to. Only for points between the root and the tip circle. -/
def clear (g : Spec) (r a : Float) : Float := Id.run do
  let rad := fun (x : Rat) => Rat.float x * Net.pi / 180
  let m := g.module.float; let x := Rat.float g.shift
  let lean := (rad g.angle).cos
  let slope := (rad g.pressure).tan / lean
  let (c, s) := (1 / (1 + slope * slope).sqrt, slope / (1 + slope * slope).sqrt)
  let pitch := m / lean * g.teeth.toFloat / 2
  let half := Net.pi * m / lean / 4 + g.backlash.float / 4 - x * m * slope
  let low := (x - 1.25) * m
  -- The round corner of the cutter reaches a quarter of the module up its side, as far as there is room.
  let flat := half + low * slope
  let round := min (0.25 * m / (1 - s)) (0.95 * flat * (1 + s) / c)
  let corner := (flat - round * c / (1 + s), low + round)
  let step := 2 * Net.pi / g.teeth.toFloat
  let a := a - step / 2; let a := a - step * (a / step).round
  let far : Float → Float := fun roll =>
    let u := (r * (a - roll).sin + pitch * roll).abs; let v := r * (a - roll).cos - pitch
    let (p, q) := (u - corner.1, v - corner.2)
    if p > 0 && p * s + q * c < 0 then (p * p + q * q).sqrt - round else max ((u - half) * c - v * s) (low - v)
  let mut best := 0.0; let mut wide := 2.6 / 200
  for i in [0:401] do
    let t := (i.toFloat - 200) * wide; if far t < far best then best := t
  for _ in [0:12] do
    let old := best
    for i in [0:21] do
      let t := old + (i.toFloat - 10) * wide / 10; if far t < far best then best := t
    wide := wide / 8
  return far best

/-- What is wrong with a gear, if anything. -/
def fault (g : Spec) (volume : Option Float) : Option String :=
  let tried : Except String Unit := do
    let b ← (made g).mapError (·.why)
    if b.mark != .approximate then throw "it is not marked approximate"
    let (m, names) ← (b.faces).mapError (·.why)
    for t in g.faceNames do if !names.any (·.any fun s => s == t || s.endsWith ("." ++ t)) then throw s!"no face has the name {t}"
    let v ← b.approximateVolume.mapError (·.why)
    let w ← b.volumeWithin.mapError (·.why)
    let v := volume.getD v.value
    -- What is computed elsewhere has 13 figures, and the sum over the surfaces 4.
    let off := v * (if volume.isSome then 1e-12 else 1e-4)
    if !(Rat.float w.lo - off ≤ v && v ≤ Rat.float w.hi + off && w.reached) then throw s!"{w.line}, not {v}"
    let some s := g.round | throw "no sizes"
    let (inner, outer, bore) := (Rat.float s.root.mid, Rat.float s.tip.mid, g.bore.float / 2)
    let near := 1e-8 * g.module.float
    let mut seen := 0
    for p in m.points do
      let r := (p.x * p.x + p.y * p.y).sqrt
      if p.z > near && p.z < g.width.float - near && (r - bore).abs > near then
        if r < inner - near || r > outer + near then throw s!"a corner at the distance {r} from the axis"
        let z := if g.double then min p.z (g.width.float - p.z) else p.z
        let turned := (if g.hand == .right then 1 else -1) * z * (Rat.float g.angle * Net.pi / 180).tan / Rat.float s.pitch.mid
        let away := clear g r (Float.atan2 p.y p.x - turned)
        if (outer - r).abs > near && away.abs > near || away < -near then throw s!"a corner at the distance {r} and the height {p.z} is {away} off"
        seen := seen + 1
    if seen = 0 && g.angle ≠ 0 then throw "no corner is on the teeth"
  match tried with
  | .ok _ => none
  | .error why => some why

/-- Pairs that run together: the second has the other hand. -/
def pairs : List (String × Spec × Spec) :=
  let turned := fun (z : Nat) (hand : Approx.Hand) (b : Surd) => toothedSpec 2 z b (helix := 25) (hand := hand) (double := true)
  [("two spur gears", toothedSpec 2 20 10, toothedSpec 2 31 10),
    ("6 and 20 teeth", few, toothedSpec 2 20 10 (mate := some { teeth := 6, shift := few.shift })),
    ("helical gears", steep, toothedSpec (.ofRat (3 / 2)) 17 24 (helix := 30) (mate := some { teeth := 9, shift := steep.shift })),
    ("herringbone gears of two widths", turned 20 .right 20, turned 31 .left 16),
    ("a herringbone gear with a wider one", turned 20 .left 16, turned 31 .right 20)]

/-- The least distance of a corner of one gear from the other, while they turn through one tooth, with the second gear drawn as `h'` in the place for `h`. -/
def gap (g h h' : Spec) : Except String Float := do
  let place ← (g.meets h).mapError (·.why)
  let drawn := fun (g : Spec) => do
    let b ← (made g).mapError (·.why)
    return ((← (b.mesh).mapError (·.why)).points, (← (b.shape).mapError (·.why)).side)
  let (p, inside) ← drawn g
  let (q, inside') ← drawn h'
  let f := place.seat.frame
  let turn := fun (a : Float) (p : Net.Pt) => (⟨p.x * a.cos - p.y * a.sin, p.x * a.sin + p.y * a.cos, p.z⟩ : Net.Pt)
  let mut least := 1e9
  for i in [0:8] do
    let a := 2 * Net.pi * i.toFloat / 8 / g.teeth.toFloat; let b := -2 * Net.pi * i.toFloat / 8 / h.teeth.toFloat
    for x in p do least := min least (inside' (turn (-b) (f.back (turn a x))))
    for x in q do
      let x := turn b x; least := min least (inside (turn (-a) (f.at_ x.x x.y x.z)))
  return least

/-- What is wrong with a pair, if anything. -/
def clash (g h : Spec) : Option String := match gap g h h, gap g h { h with hand := if h.hand == .right then .left else .right } with
  | .ok a, .ok b =>
    if a < -1e-8 then some s!"they overlap by {-a}"
    -- Without play they touch, and corners of triangles are that near to where they do.
    else if a > 0.01 then some s!"they are {a} apart"
    else if g.angle ≠ 0 && b > -0.1 then some s!"with one hand they overlap only by {-b}" else none
  | .error why, _ | _, .error why => some why

/-- Gears that run with a rack, whose teeth lean the other way. -/
def racks : List (String × Spec × Spec) :=
  let pair := fun (hand : Approx.Hand) (double : Bool) (angle : Rat) =>
    (toothedSpec 2 20 10 (helix := angle) (hand := hand) (double := double),
      rackSpec 2 8 10 4 (helix := angle) (hand := if hand == .right then .left else .right) (double := double))
  [("a rack with a spur gear", pair .right false 0), ("a rack with a right-handed gear", pair .right false 30),
    ("a rack with a left-handed gear", pair .left false 30), ("a double rack with a herringbone gear", pair .right true 30)]

/-- How far a point is outside a long rack with the numbers `h`, in the frame of the rack. It is computed from the straight sides of its teeth alone. -/
def rackSide (h : Spec) (f : Gear.Flat) (p : Net.Pt) : Float :=
  let mid := fun (i : Iv) => Rat.float i.mid
  let up := if h.double then min p.z (h.width.float - p.z) else p.z
  let pitch := mid f.pitch
  let u := p.x - mid f.lean * up - (if h.teeth % 2 = 0 then pitch / 2 else 0)
  let u := (u - pitch * (u / pitch).round).abs
  let slope := mid f.slope
  min (p.y - mid f.root) (max ((u - mid f.half + p.y * slope) / (1 + slope * slope).sqrt) (p.y - mid f.tip))

/-- The least distance of a point of the gear `g` or the rack from the other, while the gear turns through one tooth and the rack slides along. The rack
is drawn as `h'` in the place for `h`. -/
def rackGap (g h h' : Spec) : Except String Float := do
  let place ← (g.meets h).mapError (·.why)
  let some size := g.round | throw "no sizes"
  let some flat := h'.flat | throw "no sizes of the rack"
  let b ← (made g).mapError (·.why)
  let corners := (← (b.mesh).mapError (·.why)).points
  let side := (← (b.shape).mapError (·.why)).side
  let f := place.seat.frame
  let mid := fun (i : Iv) => Rat.float i.mid
  let turn := fun (a : Float) (p : Net.Pt) => (⟨p.x * a.cos - p.y * a.sin, p.x * a.sin + p.y * a.cos, p.z⟩ : Net.Pt)
  let mut least := 1e9
  for i in [0:8] do
    let a := 2 * Net.pi * i.toFloat / 8 / g.teeth.toFloat
    let slide := mid size.pitch * a
    for p in corners do
      let p := turn a p; least := min least (rackSide h' flat (f.back ⟨p.x, p.y - slide, p.z⟩))
    -- Points on both sides of each tooth, from the root to the tip, at some heights.
    for k in [0:h'.teeth] do
      for j in [0:9] do
        for n in [1:8] do
          let z := h'.width.float * n.toFloat / 8
          let y := mid flat.root + (mid flat.tip - mid flat.root) * j.toFloat / 8
          let up := if h'.double then min z (h'.width.float - z) else z
          let x := mid flat.lean * up + (k.toFloat - (h'.teeth.toFloat - 1) / 2) * mid flat.pitch
          for s in [-1.0, 1.0] do
            let p := f.at_ (x + s * (mid flat.half - y * mid flat.slope)) y z
            least := min least (side (turn (-a) ⟨p.x, p.y + slide, p.z⟩))
  return least

/-- What is wrong with a gear and a rack, if anything. -/
def rackClash (g h : Spec) : Option String := match rackGap g h h, rackGap g h { h with hand := if h.hand == .right then .left else .right } with
  | .ok a, .ok b =>
    if a < -1e-8 then some s!"they overlap by {-a}" else if a > 0.01 then some s!"they are {a} apart"
    else if g.angle ≠ 0 && b > -0.1 then some s!"with one hand they overlap only by {-b}" else none
  | .error why, _ | _, .error why => some why

/-- What is wrong with where a rack has its teeth and gaps beside a helical gear with the hand `hand`, if anything. -/
def handFault (hand : Approx.Hand) (double : Bool) : Option String :=
  match GearRackTests.helicalHand (fun b p => return (← b.shape).side ⟨p.x.float, p.y.float, p.z.float⟩ < 0) hand double with
  | .ok _ => none
  | .error e => some e.why

/-- What is wrong with the part of two bodies that are a pair in mesh, if anything. -/
def bodiesFault (g h : Spec) : Option String :=
  let tried : Except String Unit := do
    let p ← (do (← (← made g).bodies "one").beside "two" (← beside g h (← made h)) : Res Bodies).mapError (·.why)
    if p.names != ["one", "two"] then throw s!"the names {p.names}"
    let [some a, some b] := p.list.map (·.shown) | throw "a body is not told to be approximate"
    let (m, n) := (← a.mesh.mapError (·.why), ← b.mesh.mapError (·.why))
    let side := (← a.shape.mapError (·.why)).side
    let least := n.points.foldl (fun (d : Float) x => min d (side x)) 1e9
    if !(m.closed && n.closed) then throw "triangles that do not close up"
    if !(-1e-8 < least && least < 0.01) then throw s!"the second is {least} from the first"
  match tried with
  | .ok _ => none
  | .error why => some why

def q (a : Int) (b : Nat := 1) : Surd := .ofRat (mkRat a b)
def pin (x y r lo hi : Surd) : Solid := cylinder ⟨x, y, lo⟩ ⟨x, y, hi⟩ r
def holes (hi : Surd) (b : Built) : Built :=
  [(11, 0), (0, 11), (-11, 0), (0, -11)].foldl (fun (b : Built) ((x, y) : Int × Int) => b \ pin (q x) (q y) 2 (-1) hi) b

def disc (w : Surd) : Res Solid := feature (name := "blank") do return cylinder (vec 0 0 0) ⟨0, 0, w⟩ 22
/-- A blank with its upper rim rounded. -/
def blank (w : Surd) : Res Solid := do (← disc w).filletedOn [.edge "blank.top" "blank.wall"] 1

/-- What a keyway to `x = 5`, where `|y| ≤ 1`, takes from outside the bore of the radius 4, for each unit of height. -/
def key : Float := 10 - (15.0.sqrt + 16 * (0.25 : Float).asin)

/-- Parts of a gear and solids, each with what the solids add to the volume of the gear, where they leave its teeth alone. -/
def parts : List (String × Spec × (Built → Res Built) × Option Float) := [
  ("a keyway", spur, fun b => return b \ block (vec 0 (-1) (-1)) (vec 5 1 11), some (-10 * key)),
  ("holes", helical, fun b => return holes 21 b, some (-320 * Net.pi)),
  ("a hub", herringbone, fun b => return b ∪ (pin 0 0 8 20 26 \ pin 0 0 4 0 30), some (288 * Net.pi)),
  ("a hub, a keyway and holes", spur, fun b => return holes 12 (((b ∪ pin 0 0 8 10 16) \ pin 0 0 4 (-1) 17) \ block (vec 0 (-1) (-1)) (vec 5 1 17)),
    some (288 * Net.pi - 16 * key - 160 * Net.pi)),
  -- The rectangle that the plane under this hub is drawn on overlaps some of the pieces of the gear's top only in strips narrower than 1/5.
  ("a hub on 31 teeth", { helical with teeth := 31, angle := 25, mate := none }, fun b => return (b ∪ pin 0 0 (q 1368 100) 20 25) \ pin 0 0 4 (-1) 26,
    some (5 * (13.68 * 13.68 - 16) * Net.pi)),
  ("a flat across the teeth", spur, fun b => return b \ block ⟨q 63 4, -30, -1⟩ (vec 30 30 11), none),
  ("a hole across", helical, fun b => return b \ cylinder (vec (-30) 0 10) (vec 30 0 10) 2, none),
  ("a rounded blank", spur, fun b => return b ∩ (← blank 10), none),
  ("a rounded helical blank", helical, fun b => return b ∩ (← blank 20), none),
  ("a pocket", spur, fun b => return (block (vec (-30) (-30) (-2)) (vec 30 30 5) : Built) \ b, none)]

/-- The parts whose files are written and read back. The others are left out for the work that it is. -/
def filed : List String := ["a keyway", "a hub on 31 teeth"]

/-- What is wrong with a part, if anything. -/
def partFault (name : String) (g : Spec) (f : Built → Res Built) (adds : Option Float) : Option String :=
  let tried : Except String Unit := do
    let b ← (made g >>= f).mapError (·.why)
    let a ← b.approximateVolume.mapError (·.why)
    let w ← b.volumeWithin.mapError (·.why)
    let alone ← (made g >>= (·.volumeWithin)).mapError (·.why)
    let v := match adds with
      | none => a.value
      | some x => Rat.float ((alone.lo + alone.hi) / 2) + x
    let off := v * (if adds.isSome then 1e-12 else 1e-4)
    if !(Rat.float w.lo - off ≤ v && v ≤ Rat.float w.hi + off) then throw s!"{w.line}, not {v}"
    if adds.isSome && !w.reached then throw s!"the bounds are far apart: {w.line}"
    if filed.contains name then
      let s ← (b.step "part").mapError (·.why)
      if (s.splitOn "MANIFOLD_SOLID_BREP").length != 2 then throw "its file has not one solid"
  match tried with
  | .ok _ => none
  | .error why => some why

/-- Refusals, each with words that have to be in its sentence. -/
def refusals : List (String × Res Built × List String) := [
  ("a round on a tooth", do (← made spur).filletedOn [.edge "spur.tip" "spur.top"] 1, ["approximate", "on the blank before the teeth", "gear ∩ blank", "Gear.spur"]),
  ("a shell", do (← made spur).shelledOn [.face "spur.top"] 1, ["exact solids", "blank"]),
  ("a split", do let _ ← (← made spur).split (block (vec 0 0 0) (vec 9 9 9)); made spur, ["exact solids", "blank"]),
  ("5 teeth", toothed 2 5 10, ["6"]),
  ("too little shift", toothed 2 6 10 (shift := some 0) (mate := some { teeth := 20 }), ["a shift of", "fits"]),
  ("a gear beside one of another module", do beside spur (toothedSpec 3 20 10) (← made spur), ["module"]),
  ("a bore into the teeth", toothed 2 20 10 (bore := 36), ["bore"])]

def contains (s t : String) : Bool := (s.splitOn t).length > 1

def run (out : String → IO Unit) : IO Nat := do
  let mut failed := 0
  let hands := [Approx.Hand.right, .left].flatMap fun hand => [false, true].map fun double =>
    (s!"teeth and gaps beside a rack, {repr hand}, double {double}", Task.spawn fun _ => handFault hand double)
  let tried := hands ++ (racks.map fun (name, g, h) => (name, Task.spawn fun _ => rackClash g h)) ++ (gears.map fun (name, g, v) => (name, Task.spawn fun _ => fault g v)) ++ (pairs.map fun (name, g, h) => (name, Task.spawn fun _ => clash g h)) ++
    (pairs.map fun (name, g, h) => (name ++ " as two bodies", Task.spawn fun _ => bodiesFault g h)) ++
    parts.map fun (name, g, f, v) => (name, Task.spawn fun _ => partFault name g f v)
  for (name, t) in tried do
    if let some why := t.get then failed := failed + 1; out s!"FAILED {name}: {why}"
  for (name, r, words) in refusals do
    match r with
    | .ok _ => failed := failed + 1; out s!"FAILED {name}: it is not refused"
    | .error why => for w in words do
      if !contains why.why w then failed := failed + 1; out s!"FAILED {name}: no \"{w}\" in: {why.why}"
  -- The gear with straight teeth is no way out for one whose teeth are not.
  let told := match do (← made helical).shelledOn [.face "helical.top"] 1 with | .error e => e.why | .ok _ => "Gear.spur"
  if contains told "Gear.spur" then failed := failed + 1; out s!"FAILED a shell of a helical gear: {told}"
  out s!"{hands.length + racks.length + gears.length + 2 * pairs.length + parts.length + refusals.length + 1} tests of gears, {failed} failed"
  return failed

end GearTests
