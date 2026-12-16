/-
What a convex solid of flat sides passes through as it turns a whole turn about a line: exactly.

At each height along the line the solid is a convex polygon, and the circles about the line that meet it are those from its
nearest point to its furthest. The furthest is a corner of the polygon, which is on an edge of the solid: a place on an edge
is as far from the line as the root of a quadratic in its height, so within that edge's turn is within a quadric turned about
the line. The nearest is on the line itself, or a corner, or the foot of the line square from the axis to one side, where
that foot is in the side: a side's line at a height is as far from the axis as a linear number of the height, so out of that
is out of a cone about the line. So it is what is within some edge's turn, and out of some edge's turn or some side's, or
where the line passes through the solid.
-/
import LeanKernel.Ops
namespace LeanKernel.Solid

/-- The sides `n · x ≤ d` of a solid of flat sides alone, if it is one. -/
def flatSides : Solid → Option (List (P3 × Surd))
  | .prim l _ => l.mapM fun (s, out) => match s with
    | .plane n d => some (if out then (-n, -d) else (n, d))
    | _ => none
  | .inter a b => do return (← flatSides a) ++ (← flatSides b)
  | _ => none

/-- The heights `h` with `α + β h ≤ 0` for each, from `lo` to `hi`: none if there are none, or but one. -/
def span (lo hi : Surd) (l : List (Surd × Surd)) : Option (Surd × Surd) := do
  let (lo, hi) ← l.foldlM (init := (lo, hi)) fun (lo, hi) (α, β) =>
    if β.isZero then (if α.sign ≤ 0 then some (lo, hi) else none)
    else let h := -α / β; if β.sign > 0 then some (lo, if Surd.lt h hi then h else hi) else some (if Surd.lt lo h then h else lo, hi)
  if Surd.lt lo hi then some (lo, hi) else none

/-- The corners of the solid within the sides `n · x ≤ d`: where three of them meet that is within all. -/
def cornersOf (sides : List (P3 × Surd)) : List P3 :=
  let n := sides.length
  let inside := fun (p : P3) => sides.all fun (m, e) => (m.dot p - e).sign ≤ 0
  ((List.range n).flatMap fun i => (List.range n).flatMap fun j => (List.range n).filterMap fun k => do
    if !(i < j && j < k) then none
    let (u, du) ← sides[i]?; let (v, dv) ← sides[j]?; let (w, dw) ← sides[k]?
    let det := u.dot (v.cross w)
    if det.isZero then none
    let p := ((v.cross w).smul du + (w.cross u).smul dv + (u.cross v).smul dw).smul (1 / det)
    if inside p then some p else none).foldl (fun acc p => if acc.contains p then acc else acc ++ [p]) []

/-- Whether some four of the points are not in one plane. -/
def solidly : List P3 → Bool
  | [] => false
  | p :: l => match l.find? (· != p) with
    | none => false
    | some q => match l.find? fun r => !((q - p).cross (r - p) == vec 0 0 0) with
      | none => false
      | some r => l.any fun s => !((q - p).dot ((r - p).cross (s - p))).isZero

/-- What a convex solid of flat sides passes through as it turns a whole turn about the line through `c` along `a`. -/
def spinSides (sides : List (P3 × Surd)) (c a : P3) : Res Solid := do
  let aa := a.dot a
  if aa.isZero then throw "a line with no way"
  -- (How far along the line a place is, in lengths of `a`, and the square of how far from it.)
  let at_ := fun (p : P3) => a.dot (p - c) / aa
  let n := sides.length
  let corners := cornersOf sides
  let first :: _ := corners | throw "a solid turned whole that has no corners"
  let least := fun (f : P3 → Surd) => corners.foldl (fun m p => if Surd.lt (f p) m then f p else m) (f first)
  let (lo, hi) := (least at_, -least fun p => -(at_ p))
  let far := -least fun p => let w := p - c; -(w.dot w - aa * at_ p * at_ p)
  -- (Within `ρ² ≤ p + q h + s h²`, from `lo` to `hi`: all of it within the cylinder that holds the solid's turn.)
  let reach := Iv.sqrtHi (max 0 (Iv.ofSurd far).hi) + Iv.sqrtHi (Iv.ofSurd aa).hi * max (Iv.ofSurd lo).hi.abs (Iv.ofSurd hi).hi.abs
  let o := Box.point c
  let box : Box := ⟨(o.lo.1 - reach, o.lo.2.1 - reach, o.lo.2.2 - reach), (o.hi.1 + reach, o.hi.2.1 + reach, o.hi.2.2 + reach)⟩
  let one := fun (f : Surf) (lo hi : Surd) => prim [(f, false), (.plane a (a.dot c + hi * aa), false),
    (.plane (-a) (-(a.dot c + lo * aa)), false)] (some box)
  -- (Where `ρ²` stays, a cylinder; where it is a square in `h`, a cone, to each side of its tip that the heights are.)
  let piece := fun (p q s lo hi : Surd) =>
    if s.isZero && q.isZero then one (.cyl c a p) lo hi
    else if (q * q - 4 * p * s).isZero && s.sign > 0 then
      let tip := -(q / (2 * s))
      let cone := fun (up : Bool) => Surf.cone (c + a.smul tip) (if up then a else -a) (s / aa)
      if !Surd.lt lo tip then one (cone true) lo hi
      else if !Surd.lt tip hi then one (cone false) lo hi
      else one (cone false) lo tip ∪ one (cone true) tip hi
    else one (.quad c a p q s) lo hi
  let slab := fun (lo hi : Surd) => piece far 0 0 lo hi
  -- The edges: of each two sides, the corners on both furthest apart along them.
  let edges := (List.range n).flatMap fun i => (List.range n).filterMap fun j => do
    if i ≥ j then none
    let (u, du) ← sides[i]?; let (v, dv) ← sides[j]?
    let way := u.cross v
    let on := corners.filter fun p => (u.dot p - du).isZero && (v.dot p - dv).isZero
    let x :: rest := on | none
    let pick := fun (f : P3 → P3 → Bool) => rest.foldl (fun m p => if f p m then p else m) x
    let (p, q) := (pick fun p m => Surd.lt (way.dot p) (way.dot m), pick fun p m => Surd.lt (way.dot m) (way.dot p))
    if p == q then none else some (p, q)
  -- Each edge's turn: its places `b + e h` square `|b + e h - c|² - aa h²` away.
  let turns := edges.filterMap fun (u, v) =>
    let (hu, hv) := (at_ u, at_ v)
    if (hu - hv).isZero then none else
      let e := (v - u).smul (1 / (hv - hu))
      let b := u - e.smul hu - c
      some (b.dot b, 2 * b.dot e, e.dot e - aa, if Surd.lt hu hv then hu else hv, if Surd.lt hu hv then hv else hu)
  -- Each side's: the foot `f + g h` square from the axis to its line at each height, as far as `(d - n · c - h n · a)² / |n'|²`,
  -- `n'` what of `n` is square to `a`, at the heights where that foot is in the side.
  let cones := sides.filterMap fun (m, d) =>
    let np := m - a.smul (m.dot a / aa)
    let np2 := np.dot np
    if np2.isZero then none else
      let k := d - m.dot c
      let (f, g) := (c + np.smul (k / np2), a - np.smul (m.dot a / np2))
      (span lo hi (sides.map fun (m', e) => (m'.dot f - e, m'.dot g))).map fun (l, h) =>
        (k * k / np2, -(2 * k * m.dot a / np2), m.dot a * m.dot a / np2, l, h)
  let axis := (span lo hi (sides.map fun (m, e) => (m.dot c - e, m.dot a))).toList.map fun (l, h) => slab l h
  let outer := turns.map fun (p, q, s, l, h) => piece p q s l h
  let inner := axis ++ (turns ++ cones).map fun (p, q, s, l, h) => slab l h \ piece p q s l h
  return unions outer ∩ unions inner

/-- What a solid of convex parts of flat sides passes through as it turns a whole turn about the line through `c` along `a`. -/
def spin : Solid → P3 → P3 → Res Solid
  | .union s t, c, a => do return (← spin s c a) ∪ (← spin t c a)
  | s, c, a => do
    let some sides := flatSides s | throw "a solid turned whole that is not of convex parts of flat sides"
    spinSides sides c a

/-
What it passes through as it turns part of a turn. Cut by the planes through the line that hold the way each side faces
squarely to the line, a convex solid's parts each lie to one side of every such plane of their own sides, so the way round
each circle about the line passes into each part, through a side it faces away from going round, and out of it, through one
it faces, at most once: as it goes round from one of these planes to the next and further, its slice of a circle is an arc,
which the turn makes longer by as much. So between the two planes, what is ahead of where it comes in is within the sides it
faces away from, and what is behind where it leaves within those it faces; and from the later plane to the earlier one
turned, it is all of the whole turn of that part.
-/

/-- A way square to `a`, turned about it by the turn of cosine `co` and sine `si`: `|a|` long `l`. -/
def turnWay (a : P3) (l co si : Surd) (v : P3) : P3 :=
  v.smul co + (a.cross v).smul (si / l) + a.smul ((1 - co) * a.dot v / a.dot a)

/-- What a solid of convex parts of flat sides passes through as it turns about the line through `c` along `a`, right-handed,
from as it is turned by the turn of cosine and sine `start` to as it is by `stop`: a whole turn where they are one. -/
def turn (s : Solid) (c a : P3) (start stop : Surd × Surd) : Res Solid := do
  let aa := a.dot a
  if aa.isZero then throw "a line with no way"
  let l ← rootOf "the length of a line turned about" aa
  for (co, si) in [start, stop] do
    if !(co * co + si * si - 1).isZero then throw "a turn whose cosine and sine are not of one"
  let rot := fun (co si : Surd) (v : P3) => turnWay a l co si v
  let placed := fun (s : Solid) (co si : Surd) =>
    s.placed (c - rot co si c) (rot co si (vec 1 0 0)) (rot co si (vec 0 1 0)) (rot co si (vec 0 0 1))
  let s ← placed s start.1 start.2
  let (co, si) := (stop.1 * start.1 + stop.2 * start.2, stop.2 * start.1 - stop.1 * start.2)
  if (co - 1).isZero && si.isZero then return ← spin s c a
  -- (`x` comes before `y` going round, the less than half a turn from one to the other.)
  let ahead := fun (x y : P3) => decide (((x.cross y).dot a).sign > 0)
  -- The half-spaces through the line from `p` round to `q`.
  let past := fun (p : P3) => (-(a.cross p), -(a.cross p).dot c)
  let before := fun (q : P3) => (a.cross q, (a.cross q).dot c)
  let wedge := fun (p q : P3) =>
    let side := fun ((n, d) : P3 × Surd) => prim [(.plane n d, false)] none
    if ((p.cross q).dot a).sign ≥ 0 then side (past p) ∩ side (before q) else side (past p) ∪ side (before q)
  -- Four quarters about the line, and the planes of each side.
  let some d := [vec 1 0 0, vec 0 1 0, vec 0 0 1].map (a.cross ·) |>.find? (· != vec 0 0 0) | throw "a line with no way"
  let quarter := [d, a.cross d, -d, -(a.cross d)]
  let steps := (Iv.ofSurd si).lo
  let pieces := fun (sides : List (P3 × Surd)) =>
    let faces := sides.filterMap fun (n, _) => let m := a.cross (n.cross a); if m == vec 0 0 0 then none else some m
    (List.range 4).flatMap fun i =>
      let (p, q) := (quarter[i]!, quarter[(i + 1) % 4]!)
      let within := (faces ++ faces.map (-·)).filter fun r => ahead p r && ahead r q
      let rays := sortBy ahead within |>.foldl (fun acc r => if acc.any (fun x => x.cross r == vec 0 0 0) then acc else acc ++ [r]) []
      let rays := p :: rays ++ [q]
      (rays.zip rays.tail).flatMap fun (p, q) =>
        -- (Where it turns less than a quarter, each part no wider than the turn: as many as its sine goes into 2.)
        let more := if co.sign > 0 && steps > 0 then (List.range ((2 / steps).ceil.toNat)).foldl
          (fun (acc : List P3) _ => match acc.getLast? with
            | some x => let y := rot co si x; if ahead y q && ahead x y then acc ++ [y] else acc
            | none => acc) [p] else [p]
        let rays := more ++ [q]
        rays.zip rays.tail
  let one := fun (sides : List (P3 × Surd)) => do
    let parts ← (pieces sides).filterMapM fun (p, q) => do
      let piece := sides ++ [past p, before q]
      if !solidly (cornersOf piece) then return none
      let whole ← spinSides piece c a
      let mid := p + q
      let facing := fun ((n, _) : P3 × Surd) => (((n.cross a).dot mid).sign : Int)
      let within := fun (l : List (P3 × Surd)) => l.map fun (n, d) => (Surf.plane n d, false)
      let into := prim (within (piece.filter (facing · ≤ (0 : Int)) ++ [before q])) none
      let outOf := prim (within (piece.filter (facing · ≥ (0 : Int)) ++ [past p])) none
      let p' := rot co si p
      let between := if (p' - q).isZero || ((q.cross p').dot a).isZero && (q.dot p').sign > 0 then [] else [whole ∩ wedge q p']
      return some (unions ([whole ∩ into] ++ between ++ [← placed (whole ∩ outOf) co si]))
    return unions parts
  let rec go : Solid → Res Solid
    | .union s t => do return (← go s) ∪ (← go t)
    | s => do
      let some sides := flatSides s | throw "a solid turned that is not of convex parts of flat sides"
      one sides
  go s

end LeanKernel.Solid
