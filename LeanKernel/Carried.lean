import LeanKernel.Ops

/-!
# Tools of revolution carried along lines and arcs

In this file we compute the exact volume that a tool of revolution sweeps as it is carried along lines and arcs
perpendicular to its axis, and along its axis.

At each height such a tool is a disc, and the volume that a disc sweeps is everything no farther from its path than its
radius. The point of the path nearest to a given point lies in one of two places. It may be on a segment, with the
given point perpendicular to it. Then the given point is in the tool's vertical cross-section, extruded along the line
or revolved about the arc's centre. Otherwise the nearest point is where one segment continues into the next, with the
given point ahead of one and behind the other, or past an end. In that case the given point is in that wedge of the
tool itself. So these pieces make up the whole volume, however short the segments are.

## Main definitions

* `LeanKernel.Solid.Go`: one move of the tool.
* `LeanKernel.Solid.carried`: the volume that a tool of revolution sweeps along its moves.

## Tags

sweep, tool path, extrude, revolve, exact volume
-/

namespace LeanKernel.Solid

/-- One move of the tool from where it is, with its axis vertical. It goes either straight to a point, or around a
centre at its current height. A move around a centre that ends where it begins is a full circle. -/
inductive Go where
  | to (p : P3)
  | round (centre : P2) (ccw : Bool) (p : P2)

/-- `section_ off start legs` is the vertical cross-section of a tool whose axis is `off` from the line `ρ = 0`, given
the profile `(ρ, z)` up one side. -/
def section_ (off : Surd) (start : P2) (legs : List Leg) : P2 × List Leg :=
  let at_ := fun (s : Surd) (p : P2) => ((off + s * p.1, p.2) : P2)
  let leg := fun (s : Surd) (stop : P2) (l : Leg) => match l with
    | .to _ => Leg.to (at_ s stop)
    | .arc c ccw _ => .arc (at_ s c) ccw (at_ s stop)
    | .bend p w2 _ => .bend (at_ s p) w2 (at_ s stop)
  let froms := start :: legs.map Leg.stop
  (at_ 1 start, legs.map (fun l => leg 1 l.stop l) ++ ((froms.zip legs).reverse.map fun (p, l) => leg (-1) p l))

/-- A move seen from above. It is given by its start and end points, and by its centre and direction where it is an
arc. -/
def Go.plan : P3 × Go → List Surd × Option Bool
  | (p, .to q) => ([p.x, p.y, q.x, q.y], none)
  | (p, .round c ccw q) => ([p.x, p.y, q.1, q.2, c.1, c.2], some ccw)

/-- `stacked room l` merges the entries of `l` with the same plan, each spanning one height to another, where the next
starts no more than `room` above the last. -/
def stacked {α κ : Type} [BEq κ] (room : Surd) (l : List (κ × α × Surd × Surd)) : List (α × Surd × Surd) :=
  let l := sortBy (fun a b => Surd.lt a.2.2.1 b.2.2.1 || a.2.2.1 == b.2.2.1) l
  (l.foldl (init := ([] : List (κ × α × Surd × Surd))) fun acc (k, a, lo, hi) =>
    match acc.partition fun (j, _, _, top) => j == k && (lo - top - room).sign ≤ 0 with
    | ((_, b, low, top) :: more, rest) => (k, b, low, if Surd.lt top hi then hi else top) :: more ++ rest
    | ([], rest) => (k, a, lo, hi) :: rest).map (·.2)

/-- `addTo l b` adds the item `b` to the first row of `l`. -/
def addTo {α β : Type} : List (α × List β) → β → List (α × List β)
  | (a, l) :: rest, b => (a, b :: l) :: rest
  | [], _ => []

/-- `carried start legs here course` is the volume that a tool of revolution sweeps as it is carried. The tool's profile
`(ρ, z)` is given up one side by `start` and `legs`, from its axis at the bottom to its axis at the top. The profile
never descends, so that at each height the tool is one disc. The tool's origin starts at `here`, and `course` lists its
moves. -/
def carried (start : P2) (legs : List Leg) (here : P3) (course : List Go) : Res Solid := Res.during "carried" do
  let sides := ((start :: legs.map Leg.stop).zip legs)
  let up := sides.all fun (a, l) => match l with
    | .to b => (b.2 - a.2).sign ≥ 0
    | .arc c ccw b => (b.2 - a.2).sign > 0 && [a, b].all fun p => let d := (p.1 - c.1).sign; if ccw then d ≥ 0 else d ≤ 0
    | .bend .. => false
  let head := (legs.getLast?.map Leg.stop).getD start
  if !(up && start.1.isZero && head.1.isZero) then refuse .invalid "a tool whose outline does not go up from its axis to its axis by lines and arcs"
  -- We find the tool's largest radius, and whether it only widens going up. An arc reaches its largest radius at the
  -- height of its centre, if it passes that height on its outer side.
  let reach ← sides.mapM fun (a, l) => match l with
    | .arc c true b => if (c.2 - a.2).sign > 0 && (b.2 - c.2).sign > 0 then
        return c.1 + (← rootOf "an arc's radius" ((b.1 - c.1) * (b.1 - c.1) + (b.2 - c.2) * (b.2 - c.2)))
      else return b.1
    | _ => return l.stop.1
  let widest := reach.foldl (fun (w : Surd) x => if (x - w).sign > 0 then x else w) 0
  let widens := sides.all fun (a, l) => (a.2 - head.2).isZero || (l.stop.1 - a.1).sign ≥ 0 && match l with
    | .arc c ccw b => if ccw then (c.2 - b.2).sign ≥ 0 else (a.2 - c.2).sign ≥ 0
    | _ => true
  -- `leg` gives the volume swept between two points, with the directions it leaves and arrives in.
  let leg := fun (legs : List Leg) (here : P3) (go : Go) => do
    match go with
    | .to stop =>
      let d := stop - here
      let len ← rootOf "how far a tool is carried" (d.dot d)
      let (s, l) := section_ 0 start legs
      let way := d.smul len.inv
      return (← (extrudePath s l 0 len).placed here (vec (-way.y) way.x 0) (vec 0 0 1) way, way, way, (none : Option Solid))
    | .round c ccw p =>
      let a : P2 := (here.x - c.1, here.y - c.2); let b : P2 := (p.1 - c.1, p.2 - c.2)
      let r2 := a.1 * a.1 + a.2 * a.2
      if !(r2 - (b.1 * b.1 + b.2 * b.2)).isZero then refuse .invalid "an arc whose ends are not as far from its centre"
      let r ← rootOf "an arc's radius" r2
      -- Around an arc tighter than the tool, its cross-section reaches past the centre and is cut there. Where the arc is
      -- wide enough, each end's tool is cut at the line perpendicular to its direction. Otherwise it is cut at the wedge
      -- the arc turns through, since whatever lies within a tool's width of the arc's end and inside that wedge lies
      -- within that width of the arc.
      let tight := (r - widest).sign < 0
      let (s, l) := section_ r start legs
      let (s, l) ← if tight then Leg.clipped s l else pure (s, l)
      let way := fun (a : P2) => let k := if ccw then r.inv else -r.inv; vec (-(a.2 * k)) (a.1 * k) 0
      let (x, y) := if ccw then (a, b) else (b, a)
      let part := (← revolvePath s l).sector ((x.1 * y.1 + x.2 * y.2) / r2) ((x.1 * y.2 - x.2 * y.1) / r2)
      let side := fun (u : P2) (k : Surd) => let n := vec (k * u.2) (-(k * u.1)) 0; prim [(.plane n (n.dot (vec c.1 c.2 0)), false)] none
      let wedge := if (x.1 * y.2 - x.2 * y.1).sign ≥ 0 then side x 1 ∩ side y (-1) else side x 1 ∪ side y (-1)
      return (← part.placed (vec c.1 c.2 here.z) (vec (x.1 / r) (x.2 / r) 0) (vec (-(x.2 / r)) (x.1 / r) 0) (vec 0 0 1), way a, way b,
        if tight then some wedge else none)
  -- We split the course into horizontal runs, with a vertical move between one and the next.
  let stop := fun (here : P3) (go : Go) => match go with | .to p => p | .round _ _ p => vec p.1 p.2 here.z
  let (_, runs, falls) := course.foldl (init := (here, [(here, ([] : List (P3 × Go)))], ([] : List (P3 × P3))))
    fun (here, runs, falls) go =>
      let p := stop here go
      if !(p.z - here.z).isZero then (p, (p, []) :: runs, (here, p) :: falls) else
        match go, runs with
        | .to p, _ => if p == here then (here, runs, falls) else (p, addTo runs (here, go), falls)
        | _, _ => (p, addTo runs (here, go), falls)
  -- Moving vertically, a tool that only widens sweeps no more than itself at its lowest position plus what its top
  -- sweeps.
  if !falls.isEmpty && !widens then refuse .invalid "a tool carried along its axis that narrows on the way up"
  let falls ← falls.mapM fun (a, b) => do
    if !((a.x - b.x).isZero && (a.y - b.y).isZero) then refuse .unsupported "a tool carried aslant"
    return if Surd.lt a.z b.z then ([a.x, a.y], a, a.z, b.z) else ([a.x, a.y], a, b.z, a.z)
  let shafts := (stacked 0 falls).map fun (p, lo, hi) => cylinder (vec p.x p.y (lo + head.2)) (vec p.x p.y (hi + head.2)) widest
  -- Carried along one plan at several heights, the tool sweeps the same as at the lowest of them with its top raised to
  -- the highest. This holds provided that at each height its widest part starts no higher than the previous one's top.
  let wide := (legs.map Leg.stop).foldl (fun (h : Surd) p => if (p.1 - widest).isZero && Surd.lt p.2 h then p.2 else h) head.2
  let runs := runs.map fun (first, gos) => ((([first.x, first.y], none) :: gos.map Go.plan), (first, gos), first.z, first.z)
  let runs := if widens then stacked (head.2 - wide) runs else runs.map (·.2)
  -- These are the segments, and the parts of the tool itself ahead of the move arriving at a point and behind the move
  -- leaving it.
  let runs ← runs.mapM fun ((first, gos), lo, hi) => do
    let raised := fun (p : P2) => if (p.2 - head.2).isZero then (p.1, p.2 + (hi - lo)) else p
    let legs := legs.map fun l => match l with | .to p => .to (raised p) | _ => l
    let tool ← revolvePath start legs
    let here ← tool.moved first
    let parts ← gos.reverse.mapM fun (p, go) => do return (p, stop p go, ← leg legs p go)
    let some (_, last, _, _, out, after) := parts.getLast? | return [here]
    let (into, before) := (parts.head?.map fun x => (x.2.2.2.1, x.2.2.2.2.2)).getD (out, after)
    let part := fun (p : P3) (ahead behind : Option P3) (came went : Option Solid) => do
      let ahead := if came.isSome then none else ahead
      let behind := if went.isSome then none else behind
      if came.isNone && went.isNone && ahead.isSome && ahead == behind then return [] else
        let half := fun (n : P3) => ((.plane n (n.dot p), false) : Surf × Bool)
        return [((← tool.moved p) ∩ prim (ahead.toList.map (fun w => half (-w)) ++ behind.toList.map half) none).cuts
          (came.toList ++ went.toList)]
    let joints ← (parts.zip (parts.drop 1)).mapM fun ((_, p, _, _, w, t), (_, _, _, w', _, t')) => part p (some w) (some w') t t'
    let ends ← if last == first then part first (some out) (some into) after before else
      pure ((← part first none (some into) none before) ++ (← part last (some out) none after none))
    return parts.map (·.2.2.1) ++ joints.flatten ++ ends
  return unions (runs.flatten ++ shafts)

end LeanKernel.Solid
