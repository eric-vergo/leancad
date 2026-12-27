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
    (diameter pitch length chamfer clearance : Surd) : Res FaceFrame := Res.during "threaded" do
  sizes diameter pitch length chamfer clearance false
  let .prim sides _ := s.bare | refuse .unsupported "Choose a single cylindrical blank"
  let (f, radius) ← rim s edge false
  if 2 * radius != diameter then
    refuse .invalid s!"The rod has diameter {2 * radius} mm. Use that diameter for the thread"
  ends sides f length
  unless chamfer.lt (radius - clearance) && chamfer.lt length do
    refuse .invalid "Reduce the chamfer so it clears the axis and the other end"
  return f

/-- The frame of a full-length outside thread, pointing into the selected rod. -/
def prepareRod (s : Solid) (edge : EdgePick)
    (diameter pitch length chamfer clearance : Surd) : Res FaceFrame :=
  match rodEnd s edge diameter pitch length chamfer clearance with
  | .error e => .error e
  | .ok f =>
    if blank s f diameter length then .ok f else
      .error {
        kind := .unsupported
        operation := some "threaded"
        why := "Choose an unmodified cylinder of the thread diameter and length" }

/-- Preparing an outside thread checks every primitive side of the blank. -/
theorem prepareRod_blank {s : Solid} {edge : EdgePick}
    {diameter pitch length chamfer clearance : Surd} {f : FaceFrame}
    (h : prepareRod s edge diameter pitch length chamfer clearance = .ok f) :
    blank s f diameter length = true := by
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
private def pilotCut (tool : Solid) (f : FaceFrame) (length pilot radius : Surd) : Res Bool := do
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
private def drilled (f : FaceFrame) (length pilot radius : Surd) : Solid → Res Bool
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
  unless deeperThanThread (major - pilot) pitch do
    refuse .invalid "The pilot is too wide for a full thread"
  let radius := major + chamfer
  if !chamfer.isZero && length.le (radius - pilot) then
    refuse .invalid "Reduce the entry so it ends inside the pilot before the far face"
  unless (← drilled f length pilot radius s.bare) do
    refuse .invalid "Choose the rim of a through pilot"
  return (f, pilot)

private def lesser (a b : Surd) : Surd := if a.lt b then a else b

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

end Threading

namespace Solid

/-- Replace one exact cylinder by an approximate thread starting at the named edge.
The diameter and length must match the rod. Radial clearance shrinks the crest radius.
The optional 45° chamfer is part of the length. -/
def threaded (s : Solid) (edge : EdgePick) (diameter pitch length : Surd)
    (chamfer : Surd := 0) (clearance : Surd := 0) (hand : Approx.Hand := .right) : Res Loft.Built := do
  let f ← Threading.prepareRod s edge diameter pitch length chamfer clearance
  let t ← Approx.thread diameter pitch length hand .outside clearance 0 f
  if chamfer.isZero then return t
  return t ∩ Loft.Built.solid (Threading.nose f diameter length chamfer clearance)

/-- Widen a straight through pilot to an approximate internal thread starting at the named
edge. The pilot must be inside the narrowest part of the cutter. The 45° entry widens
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
