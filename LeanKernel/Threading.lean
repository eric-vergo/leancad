import LeanKernel.ApproxFeature
import LeanKernel.Copies
import LeanKernel.Planes

/-!
# Threads from a circular edge

A thread on a rod replaces the cylindrical blank. The thread already includes the core.
In a through hole the cutter extends a pitch beyond each end so that its caps clear the part.
The selected end, the size of the blank and the space for the cut are checked on every use.

    (← rod).threaded (.edge "rod.bottom" "rod.wall") 10 (3 / 2) 10 (chamfer := 1)
    (← plate).tapped (.edge "plate.bottom" "plate.piece2.wall") 10 (3 / 2) 10

Both recipes are approximate. Zero clearance gives the nominal dimensions. For parts that
must turn together, add radial clearance on one of them. The fit also depends on how they are made.

## Main definitions

* `LeanKernel.Solid.threaded` cuts a full-length outside thread.
* `LeanKernel.Solid.tapped` widens a through pilot and cuts the inside thread.

## Tags

thread, tap, chamfer, hole, cylinder
-/

namespace LeanKernel

namespace Threading

private def lesser (a b : Surd) : Surd := if a.lt b then a else b

/-- Full radial depth of the 60° profile with its crest and root flats. -/
def height (pitch : Surd) : Surd := 5 * Surd.sqrtRat 3 * pitch / 16

/-- The radial tooth depth available in a pilot or on a rod, away from the chamfer.
All dimensions are in millimetres. This compares profiles, without predicting the fit. -/
structure Depth where
  /-- Inside for the pilot and outside for the rod. -/
  side : Approx.Side
  /-- The measured diameter of the pilot or rod. -/
  stockDiameter : Surd
  /-- The diameter at which the whole tooth height becomes available. -/
  fullDiameter : Surd
  /-- The height of the full tooth. -/
  full : Surd
  /-- The height left by the drill or the size of the rod. -/
  remaining : Surd

/-- Tooth height as a fraction of the full profile. -/
def Depth.ratio (d : Depth) : Surd := if d.full.sign ≤ 0 then 0 else d.remaining / d.full

/-- The warning is decided before rounding the displayed percentage. -/
def Depth.shallow (d : Depth) : Bool := d.ratio.lt (1 / 2)

/-- The tooth depth for a thread of positive pitch, using the actual stock diameter
and the radial clearance on this part. The result describes the profile only. Use
`prepareRod` or `prepareHole` to check the part and obtain its radius first. -/
def depth (diameter pitch stockDiameter clearance : Surd) (side : Approx.Side) : Depth :=
  let full := height pitch
  let major := diameter / 2 + (if side == .inside then clearance else -clearance)
  let root := major - full
  let radius := stockDiameter / 2
  let gap := if side == .inside then major - radius else radius - root
  { side, stockDiameter
    fullDiameter := 2 * (if side == .inside then root else major)
    full
    remaining := if gap.sign > 0 then lesser full gap else 0 }

/-- Round a fraction between zero and one to a whole percent by exact comparison. -/
private def rounded (x : Surd) : Nat → Nat
  | 0 => 0
  | n + 1 => if (200 * x).lt (Surd.ofRat (2 * n + 1)) then rounded x n else n + 1

/-- Decimal millimetres without trailing zeroes. -/
private def decimal (x : Surd) (digits : Nat) : String :=
  match (Iv.ofSurd x).decimal? digits with
  | none => toString x
  | some s => ((s.dropEndWhile '0').dropEndWhile '.').toString

/-- Add digits where rounding would hide the difference from zero or from a limit.
Use the exact number if even the longer decimals coincide. -/
private def mm (x : Surd) (digits : Nat) (limits : List Surd) : String :=
  let distinct := (0 :: limits).filter (· != x)
  let showAt := fun n =>
    let text := decimal x n
    if distinct.any (fun y => decimal y n == text) then none else some text
  match [digits, digits + 3, digits + 6].findSome? showAt with
  | some text => text
  | none => toString x

/-- Percentage of the full modelled tooth depth and the stock size which gives full depth. -/
def Depth.told (d : Depth) : String :=
  let part := if d.side == .inside then "pilot" else "rod"
  let percent := match rounded d.ratio 100 with
    | 0 => if d.ratio.isZero then "0" else "<1"
    | 50 => if d.shallow then "<50" else if d.ratio == 1 / 2 then "50" else ">50"
    | 100 => if d.ratio.lt 1 then ">99" else "100"
    | n => toString n
  let change := if d.side == .inside then d.full else -d.full
  let stock := mm d.stockDiameter 3
    [d.fullDiameter, d.fullDiameter + change, d.fullDiameter + 2 * change]
  let sizes := s!"{part} {stock}; full at {mm d.fullDiameter 3 [d.stockDiameter]}"
  s!"Thread depth {percent} % of full ({sizes})"

/-- The radial dimensions behind the percentage, with a warning below half depth. -/
def Depth.hint (d : Depth) : String :=
  let warning := if d.shallow then " Below 50 % of full depth." else ""
  let left := mm d.remaining 4 [d.full, d.full / 2]
  s!"Radial depth {left} mm of {mm d.full 4 [d.remaining]} mm.{warning}"

/-- The inward frame and radius of a whole circular edge at a flat end. -/
private def rim (s : Solid) (pick : EdgePick) (inside : Bool) : Res (FaceFrame × Surd) := do
  let .edge .. := pick | refuse .invalid "Choose the edge between the flat end and the wall"
  let b ← Brep.make s
  if b.exactness != .exact then
    refuse .unsupported "Choose a part whose edges are known exactly"
  let [i] ← b.pickEdges s [pick] | refuse .invalid "Choose one circular edge"
  let some e := b.edges[i]? | refuse .invalid "Choose one circular edge"
  let .circle c a _ _ r2 := e.curve | refuse .invalid "Choose a circular edge"
  if e.ends.isSome || e.uses.length != 2 then
    refuse .invalid "Choose a whole circle between two faces"
  let flat : Option P3 := e.uses.findSome? fun (u : Use) => match b.surfs[u.surf]? with
    | some (Surf.plane n _) => some (if u.out then n else -n)
    | _ => none
  let some n := flat | refuse .invalid "Choose a circle on a flat end"
  unless a.along n do refuse .invalid "The end must be square to the axis"
  let wall := e.uses.any fun (u : Use) => match b.surfs[u.surf]? with
    | some (Surf.cyl p v r) => u.out != inside && v.along a && (p - c).parallel a && r == r2
    | _ => false
  unless wall do
    if inside then refuse .invalid "Choose the rim of a straight hole"
    else refuse .invalid "Choose the outside rim of a cylindrical rod"
  let f ← Axis.frame ⟨c, if (a.dot n).sign < 0 then -a else a⟩
  return (f.over, ← rootOf "the radius of the rim" r2)

/-- The depth is five eighths of the altitude of an equilateral triangle of side `pitch`.
Compare the squares so the limit is exact. -/
private def deeperThanThread (gap pitch : Surd) : Bool :=
  gap.sign > 0 && (75 * pitch * pitch).lt (256 * gap * gap)

private def sizes (diameter pitch length chamfer clearance : Surd) (inside : Bool) : Res Unit := do
  if diameter.sign ≤ 0 || pitch.sign ≤ 0 || length.sign ≤ 0 then
    refuse .invalid "Diameter, pitch and length must be positive"
  if chamfer.sign < 0 || clearance.sign < 0 then
    refuse .invalid "Chamfer and clearance must be zero or more"
  let span := if inside then length + 2 * pitch else length
  if (Surd.ofRat Approx.mostTurns * pitch).lt span then
    let extra := if inside then " including one extra turn at each end" else ""
    refuse .unsupported s!"Use at most {Approx.mostTurns} turns{extra}"
  let major := diameter / 2 + (if inside then clearance else -clearance)
  unless deeperThanThread major pitch do
    refuse .invalid "The thread reaches the axis. Reduce the pitch or increase the diameter"

/-- Check the two parallel end planes and the length measured from the chosen end. -/
private def ends (sides : List (Surf × Bool)) (f : FaceFrame) (length : Surd) : Res Unit := do
  let levels := sides.filterMap fun
    | (.plane n d, false) =>
      if n.along f.k then some ((n.dot f.k).sign, (d - n.dot f.o) / n.dot f.k) else none
    | _ => none
  unless levels.any (fun (sign, t) => sign < 0 && t.isZero) do
    refuse .unsupported "Choose a circle on the outside end of the part"
  let [span] := levels.filterMap (fun (sign, t) => if sign > 0 then some t else none)
    | refuse .unsupported "The part needs one parallel end opposite the selected circle"
  if span.lt length then refuse .invalid s!"Only {span} mm is available from this end"
  if length.lt span then
    refuse .unsupported s!"Use the full length of {span} mm. A shorter thread needs a runout"

/-- Whether `s`, stripped of notes, is the primitive with exactly the given sides. -/
def hasSides (s expected : Solid) : Bool :=
  match s.bare, expected with
  | .prim sides _, .prim want _ => decide (sides = want)
  | _, _ => false

/-- The two ways a cylinder can run between the ends of the blank. -/
def blank (s : Solid) (f : FaceFrame) (diameter length : Surd) : Bool :=
  hasSides s (Solid.cylinder f.o (f.offset length).o (diameter / 2)) ||
    hasSides s (Solid.cylinder (f.offset length).o f.o (diameter / 2))

private def rodEnd (s : Solid) (edge : EdgePick)
    (diameter pitch length chamfer clearance : Surd) : Res (FaceFrame × Surd) :=
    Res.during "threaded" do
  sizes diameter pitch length chamfer clearance false
  let .prim sides _ := s.bare | refuse .unsupported "Choose a single cylindrical blank"
  let (f, radius) ← rim s edge false
  let major := diameter / 2 - clearance
  if (diameter / 2).lt radius then
    refuse .invalid s!"The rod has diameter {2 * radius} mm. Turn it down to {diameter} mm"
  unless (major - height pitch).lt radius do
    refuse .invalid s!"The rod has diameter {2 * radius} mm. It leaves no thread above the root"
  ends sides f length
  unless chamfer.lt (lesser radius major) && chamfer.lt length do
    refuse .invalid "Reduce the chamfer so it clears the axis and the other end"
  return (f, radius)

/-- The inward frame and measured radius of the cylindrical blank. -/
def prepareRod (s : Solid) (edge : EdgePick)
    (diameter pitch length chamfer clearance : Surd) : Res (FaceFrame × Surd) :=
  match rodEnd s edge diameter pitch length chamfer clearance with
  | .error e => .error e
  | .ok (f, radius) =>
    if blank s f (2 * radius) length then .ok (f, radius) else
      .error {
        kind := .unsupported
        operation := some "threaded"
        why := "Choose an unmodified cylinder of the full length" }

/-- Preparing an outside thread checks every primitive side of the blank. -/
theorem prepareRod_blank {s : Solid} {edge : EdgePick}
    {diameter pitch length chamfer clearance radius : Surd} {f : FaceFrame}
    (h : prepareRod s edge diameter pitch length chamfer clearance = .ok (f, radius)) :
    blank s f (2 * radius) length = true := by
  unfold prepareRod at h
  split at h
  · contradiction
  · split at h
    · cases h
      assumption
    · contradiction

/-- The squared distance to the line through the selected edge's centre. -/
private def distanceSq (f : FaceFrame) (p : P3) : Surd :=
  let v := (p - f.o).cross f.k
  v.dot v

/-- Both end discs must clear each side plane. Between them the gap is linear.
For a plane with normal `n` the disc extends by its radius times the length of
the projection of `n` onto the disc. -/
private def clearsPlane (f : FaceFrame) (length radius : Surd) (n : P3) (d : Surd) : Bool :=
  let start := d - n.dot f.o
  let rise := n.dot f.k
  let stop := start - length * rise
  if n.along f.k then start.sign ≥ 0 && stop.sign ≥ 0 else
    let gap := if start.lt stop then start else stop
    gap.sign > 0 && (radius * radius * (n.dot n - rise * rise)).lt (gap * gap)

/-- Check that the full circular cut is inside a single convex blank. -/
private def room (sides : List (Surf × Bool)) (f : FaceFrame) (length radius : Surd) :
    Res Unit := do
  ends sides f length
  for side in sides do
    let fits ← match side with
      | (.plane n d, false) => pure (clearsPlane f length radius n d)
      | (.cyl p v r2, false) => do
        let gap := (← rootOf "the outer radius" r2) - radius
        pure (v.along f.k && gap.sign > 0 && (distanceSq f p).lt (gap * gap))
      | _ => refuse .unsupported "Choose a blank with flat sides or a straight cylindrical wall"
    unless fits do refuse .invalid "The thread or its entry reaches the outer wall"

/-- Identify the matching through pilot among the cuts. Even a second hole with an
unbroken circular rim may leave too little material for the wider tap. -/
def pilotCut (tool : Solid) (f : FaceFrame) (length pilot radius : Surd) : Res Bool := do
  let .prim ((.cyl p v r2, false) :: caps) _ := tool
    | refuse .unsupported "Choose a part drilled with plain cylindrical holes"
  unless v.along f.k do refuse .unsupported "Choose holes with parallel axes"
  let r ← rootOf "the radius of a hole" r2
  let dist := distanceSq f p
  if dist.isZero && r == pilot then
    for cap in caps do
      let (.plane n d, false) := cap | refuse .unsupported "Choose a plain through hole"
      unless n.along f.k && clearsPlane f length radius n d do
        refuse .invalid "Choose a pilot that goes through the whole part"
    return true
  unless ((r + radius) * (r + radius)).lt dist do
    refuse .invalid "The thread or its entry reaches another hole"
  return false

/-- Traverse a chain of cuts down to the stock. The result records whether the pilot was found. -/
def drilled (f : FaceFrame) (length pilot radius : Surd) : Solid → Res Bool
  | .diff body tool => do
    let found ← drilled f length pilot radius body
    let here ← pilotCut tool f length pilot radius
    if found && here then refuse .invalid "Choose a single pilot"
    return found || here
  | .prim sides _ => do
    room sides f length radius
    return false
  | _ => refuse .unsupported "Choose a single blank with plain cylindrical holes"

/-- The inward frame and pilot radius of a through hole with room for the thread and entry. -/
def prepareHole (s : Solid) (edge : EdgePick)
    (diameter pitch length chamfer clearance : Surd) : Res (FaceFrame × Surd) :=
    Res.during "tapped" do
  sizes diameter pitch length chamfer clearance true
  let (f, pilot) ← rim s edge true
  let major := diameter / 2 + clearance
  unless pilot.lt major do
    refuse .invalid "The pilot is too wide to leave a thread"
  if pilot == major - height pitch then
    refuse .unsupported "The pilot wall and the thread crest coincide. Use a different drill size"
  let radius := major + chamfer
  if !chamfer.isZero && length.le (radius - pilot) then
    refuse .invalid "Reduce the entry so it ends inside the pilot before the far face"
  unless (← drilled f length pilot radius s.bare) do
    refuse .invalid "Choose the rim of a through pilot"
  return (f, pilot)

/-- The 45° envelope, extending a millimetre past both ends, or less to keep its
small radius positive. Its radius at the first end is the crest radius less the chamfer. -/
def nose (f : FaceFrame) (diameter length chamfer clearance : Surd) : Solid :=
  let r := diameter / 2 - clearance - chamfer
  let pad := lesser 1 (r / 2)
  Solid.frustum (f.offset (-pad)).o (f.offset (length + pad)).o (r - pad) (r + length + pad)

/-- The 45° entry cutter starts a millimetre before the part. After meeting the pilot
extend it by up to half a pitch, leaving space before the far end and before the axis. -/
def mouth (f : FaceFrame) (pilot diameter pitch length chamfer clearance : Surd) : Solid :=
  let r := diameter / 2 + clearance + chamfer
  let reach := r - pilot
  let extra := lesser (pitch / 2) (lesser (pilot / 2) ((length - reach) / 2))
  let d := reach + extra
  Solid.frustum (f.offset (-1)).o (f.offset d).o (r + 1) (r - d)

/-- Clip the crests of an outside thread to the stock radius. The extra pitch beyond
both ends keeps the two circular caps away from the thread. -/
def limit (f : FaceFrame) (radius pitch length : Surd) : Solid :=
  Solid.cylinder (f.offset (-pitch)).o (f.offset (length + pitch)).o radius

/-- The chamfer starts from the smaller of the rod radius and the cleared crest radius. -/
def shoulder (f : FaceFrame) (radius diameter length chamfer clearance : Surd) : Solid :=
  nose f (2 * lesser radius (diameter / 2 - clearance)) length chamfer 0

end Threading

namespace Solid

/-- Replace one exact cylinder by an approximate thread starting at the named edge.
The rod must have the full length. A smaller blank trims the crests down to its radius.
Radial clearance is measured from the nominal radius.
The optional 45° chamfer is part of the length. -/
def threaded (s : Solid) (edge : EdgePick) (diameter pitch length : Surd)
    (chamfer : Surd := 0) (clearance : Surd := 0) (hand : Approx.Hand := .right) : Res Loft.Built := do
  let (f, r) ← Threading.prepareRod s edge diameter pitch length chamfer clearance
  let t ← Approx.thread diameter pitch length hand .outside clearance 0 f
  let body := if r.lt (diameter / 2 - clearance) then
      t ∩ Loft.Built.solid (Threading.limit f r pitch length)
    else t
  if chamfer.isZero then return body
  return body ∩ Loft.Built.solid (Threading.shoulder f r diameter length chamfer clearance)

/-- Widen a straight through pilot to an approximate internal thread starting at the named
edge. A wide pilot can trim the crests. A wall exactly on the crest is refused. The 45° entry widens
the opening by `chamfer` beyond the thread radius including radial clearance. -/
def tapped (s : Solid) (edge : EdgePick) (diameter pitch length : Surd)
    (chamfer : Surd := 0) (clearance : Surd := 0) (hand : Approx.Hand := .right) : Res Loft.Built := do
  let (f, pilot) ← Threading.prepareHole s edge diameter pitch length chamfer clearance
  let t ← Approx.thread diameter pitch (length + 2 * pitch) hand .inside clearance 0
    (f.offset (-pitch))
  let stock := if chamfer.isZero then s else
    s \ Threading.mouth f pilot diameter pitch length chamfer clearance
  return Loft.Built.solid stock \ t

end Solid

end LeanKernel
