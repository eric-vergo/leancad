/-
What a turned tool passes through as it is carried along lines and arcs square to its axis, and up and down it: exactly.

At each height such a tool is a disc, and what a disc passes through is what is no further from its path than it is wide. The
place of the path nearest to a point is on a leg, and the point then square to it: in the upright section of the tool, drawn out
along the line or turned about the arc's centre. Or it is where one leg goes on into the next, and the point ahead of the one and
behind the other, or past an end: in that wedge of the tool itself. So these are all of it, however short the legs are.
-/
import LeanKernel.Ops
namespace LeanKernel.Solid

/-- On from where a tool has come to, its axis up: straight to a place, or round a centre at the height it is at, all the way
round where it ends where it begins. -/
inductive Go where
  | to (p : P3)
  | round (centre : P2) (ccw : Bool) (p : P2)

/-- The upright section of a tool, its axis `off` from the line `ρ = 0`, given the outline `(ρ, z)` up its one side. -/
def section_ (off : Surd) (start : P2) (legs : List Leg) : P2 × List Leg :=
  let at_ := fun (s : Surd) (p : P2) => ((off + s * p.1, p.2) : P2)
  let leg := fun (s : Surd) (stop : P2) (l : Leg) => match l with
    | .to _ => Leg.to (at_ s stop)
    | .arc c ccw _ => .arc (at_ s c) ccw (at_ s stop)
  let froms := start :: legs.map Leg.stop
  (at_ 1 start, legs.map (fun l => leg 1 l.stop l) ++ ((froms.zip legs).reverse.map fun (p, l) => leg (-1) p l))

/-- One more to the first row. -/
def addTo {α β : Type} : List (α × List β) → β → List (α × List β)
  | (a, l) :: rest, b => (a, b :: l) :: rest
  | [], _ => []

/-- What a turned tool passes through as it is carried: the outline `(ρ, z)` up its one side, from its axis at the foot to its axis
at the head, never down on the way, so that at each height it is one disc; where its origin starts, and where that goes. -/
def carried (start : P2) (legs : List Leg) (here : P3) (course : List Go) : Res Solid := do
  let sides := ((start :: legs.map Leg.stop).zip legs)
  let up := sides.all fun (a, l) => match l with
    | .to b => (b.2 - a.2).sign ≥ 0
    | .arc c ccw b => (b.2 - a.2).sign > 0 && [a, b].all fun p => let d := (p.1 - c.1).sign; if ccw then d ≥ 0 else d ≤ 0
  let head := (legs.getLast?.map Leg.stop).getD start
  if !(up && start.1.isZero && head.1.isZero) then throw "a tool whose outline does not go up from its axis to its axis"
  let tool ← revolvePath start legs
  -- How wide it gets (an arc at the height of its centre, where it goes by that on its far side), and whether it only widens.
  let reach ← sides.mapM fun (a, l) => match l with
    | .arc c true b => if (c.2 - a.2).sign > 0 && (b.2 - c.2).sign > 0 then
        return c.1 + (← rootOf "an arc's radius" ((b.1 - c.1) * (b.1 - c.1) + (b.2 - c.2) * (b.2 - c.2)))
      else return b.1
    | _ => return l.stop.1
  let widest := reach.foldl (fun (w : Surd) x => if (x - w).sign > 0 then x else w) 0
  let widens := sides.all fun (a, l) => (a.2 - head.2).isZero || (l.stop.1 - a.1).sign ≥ 0 && match l with
    | .arc c ccw b => if ccw then (c.2 - b.2).sign ≥ 0 else (a.2 - c.2).sign ≥ 0
    | _ => true
  -- What it passes through between two places, with the ways it sets out and comes in.
  let leg := fun (here : P3) (go : Go) => do
    match go with
    | .to stop =>
      let d := stop - here
      let len ← rootOf "how far a tool is carried" (d.dot d)
      let (s, l) := section_ 0 start legs
      let way := d.smul len.inv
      return (← (extrudePath s l 0 len).placed here (vec (-way.y) way.x 0) (vec 0 0 1) way, way, way)
    | .round c ccw p =>
      let a : P2 := (here.x - c.1, here.y - c.2); let b : P2 := (p.1 - c.1, p.2 - c.2)
      let r2 := a.1 * a.1 + a.2 * a.2
      if !(r2 - (b.1 * b.1 + b.2 * b.2)).isZero then throw "an arc whose ends are not as far from its centre"
      let r ← rootOf "an arc's radius" r2
      if (r - widest).sign < 0 then throw "a tool carried round an arc tighter than it is wide"
      let (s, l) := section_ r start legs
      let way := fun (a : P2) => let k := if ccw then r.inv else -r.inv; vec (-(a.2 * k)) (a.1 * k) 0
      let (x, y) := if ccw then (a, b) else (b, a)
      let part := (← revolvePath s l).sector ((x.1 * y.1 + x.2 * y.2) / r2) ((x.1 * y.2 - x.2 * y.1) / r2)
      return (← part.placed (vec c.1 c.2 here.z) (vec (x.1 / r) (x.2 / r) 0) (vec (-(x.2 / r)) (x.1 / r) 0) (vec 0 0 1), way a, way b)
  -- Level runs, with a move up or down between one and the next.
  let stop := fun (here : P3) (go : Go) => match go with | .to p => p | .round _ _ p => vec p.1 p.2 here.z
  let (_, runs, falls) := course.foldl (init := (here, [(here, ([] : List (P3 × Go)))], ([] : List (P3 × P3))))
    fun (here, runs, falls) go =>
      let p := stop here go
      if !(p.z - here.z).isZero then (p, (p, []) :: runs, (here, p) :: falls) else
        match go, runs with
        | .to p, _ => if p == here then (here, runs, falls) else (p, addTo runs (here, go), falls)
        | _, _ => (p, addTo runs (here, go), falls)
  -- (Up and down, a tool that only widens passes through no more than where it is at its lowest and what its head does.)
  if !falls.isEmpty && !widens then throw "a tool carried along its axis that narrows on the way up"
  let shafts ← falls.mapM fun (a, b) => do
    if !((a.x - b.x).isZero && (a.y - b.y).isZero) then throw "a tool carried aslant"
    let (lo, hi) := if (b.z - a.z).sign > 0 then (a, b) else (b, a)
    let top := vec 0 0 head.2
    return cylinder (lo + top) (hi + top) widest
  -- The legs, and of the tool itself what is ahead of the one that comes to a place and behind the one that leaves it.
  let runs ← runs.mapM fun (first, gos) => do
    let here ← tool.moved first
    let parts ← gos.reverse.mapM fun (p, go) => do return (p, stop p go, ← leg p go)
    let some (_, last, _, _, out) := parts.getLast? | return [here]
    let into := (parts.head?.map (·.2.2.2.1)).getD out
    let part := fun (p : P3) (ahead behind : Option P3) => do
      if ahead.isSome && ahead == behind then return [] else
        let half := fun (n : P3) => ((.plane n (n.dot p), false) : Surf × Bool)
        return [(← tool.moved p) ∩ prim (ahead.toList.map (fun w => half (-w)) ++ behind.toList.map half) none]
    let joints ← (parts.zip (parts.drop 1)).mapM fun ((_, p, _, _, w), (_, _, _, w', _)) => part p (some w) (some w')
    let ends ← if last == first then part first (some out) (some into) else
      pure ((← part first none (some into)) ++ (← part last (some out) none))
    return parts.map (·.2.2.1) ++ joints.flatten ++ ends
  return unions (runs.flatten ++ shafts)

end LeanKernel.Solid
