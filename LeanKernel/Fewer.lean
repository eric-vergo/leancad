import LeanKernel.TightPoly
import LeanKernel.Ops

/-!
# A recipe over few surfaces

The recipe of a revolved or extruded outline is put together from convex parts and caps (`Solid.within`). The parts meet in surfaces
that bound nothing, and every later step carries these along. In this file we write such a recipe anew, over its own surfaces that
bound the solid, and as few others as are needed.

All surfaces of such a recipe are swept by lines and circles of one plane, in which the solid is a region. We cut that plane into strips, at
every place where two of the curves cross or one turns back. Within a strip the curves lie above each other in one order, so
each region between the curves shows up between two neighbours of some strip. So we know of every region on which side of each surface it
lies and whether the solid holds it. A new recipe is taken only where it says the same of every one of them, and then the two hold the
same points, but for the surfaces themselves. Where the crossings are not found exactly, there is no new recipe.

So a disc with a step up to a ball in its middle, closed far out and far above, is what is within the wall and below the top, and also
above the disc or inside the ball.

## Main definitions

* `LeanKernel.Solid.fewer`: the recipe over few surfaces.

## Tags

recipe, outline, revolve, extrude, arrangement, formula
-/

namespace LeanKernel.Solid

/-- A curve of the plane with its inside: where `α x + β y ≤ γ`, or the disc of the radius `√r2` about `(c, k)`. -/
private inductive Track where
  | line (α β γ : Surd)
  | circle (c k r2 : Surd)

namespace Track

/-- The curve that the surface `s` about the z axis is swept by, in points `(ρ, z)` with `ρ > 0`. It is none for other surfaces. A
circle that reaches over the axis sweeps an apple or a lemon, which hold the part of its disc on this side of the axis (`Surf.torus`). -/
private def turned : Surf → Option Track
  | .plane n d => if n.x.isZero && n.y.isZero && !n.z.isZero then some (.line 0 n.z d) else none
  | .sphere c r2 => if c.x.isZero && c.y.isZero then some (.circle 0 c.z r2) else none
  | .cyl c a r2 => if c.x.isZero && c.y.isZero && a.x.isZero && a.y.isZero then r2.root?.map fun r => .line 1 0 r else none
  | .cone c a k2 =>
    -- With the squared tangent `a.z²` the radius at the height `z` is `a.z (z - c.z)`.
    if c.x.isZero && c.y.isZero && a.x.isZero && a.y.isZero && (a.z * a.z - k2).isZero then some (.line 1 (-a.z) (-(a.z * c.z))) else none
  | .torus c a R r => if c.x.isZero && c.y.isZero && a.x.isZero && a.y.isZero then some (.circle R c.z (r * r)) else none
  | _ => none

/-- The curve that the surface `s` is swept by along the z axis, in points `(x, y)`. -/
private def drawn : Surf → Option Track
  | .plane n d => if n.z.isZero then some (.line n.x n.y d) else none
  | .cyl c a r2 => if a.x.isZero && a.y.isZero then some (.circle c.x c.y r2) else none
  | _ => none

/-- Whether `s` and `t` are one curve, and then whether their insides are on different sides. -/
private def same : Track → Track → Option Bool
  | line a b c, line a' b' c' =>
    if (a * b' - a' * b).isZero && (a * c' - a' * c).isZero && (b * c' - b' * c).isZero then some ((a * a' + b * b').sign < 0) else none
  | circle c k r, circle c' k' r' => if (c - c').isZero && (k - k').isZero && (r - r').isZero then some false else none
  | _, _ => none

/-- The first coordinates of the points that two different curves share, or none where a root is not found. -/
private def meets : Track → Track → Option (List Surd)
  | line a b c, line a' b' c' =>
    let d := a * b' - a' * b
    some (if d.isZero then [] else [(c * b' - c' * b) / d])
  | line a b c, circle x y r2 | circle x y r2, line a b c =>
    let n := a * a + b * b
    let e := c - a * x - b * y
    let d := n * r2 - e * e
    if d.sign < 0 then some [] else d.root?.map fun d => [x + (a * e + b * d) / n, x + (a * e - b * d) / n]
  | circle x y r2, circle x' y' r2' =>
    let (a, b) := ((x' - x) * 2, (y' - y) * 2)
    let n := a * a + b * b
    if n.isZero then some [] else
      let e := r2 - r2' + x' * x' - x * x + y' * y' - y * y - a * x - b * y
      let d := n * r2 - e * e
      if d.sign < 0 then some [] else d.root?.map fun d => [x + (a * e + b * d) / n, x + (a * e - b * d) / n]

/-- The first coordinates where the curve runs straight up. -/
private def ends : Track → Option (List Surd)
  | line a b c => some (if b.isZero then [c / a] else [])
  | circle c _ r2 => r2.root?.map fun r => [c - r, c + r]

/-- Whether the curve has the points far below on the line at `x` inside, and enclosures with `n` bits of the heights where it crosses
that line. -/
private def above (x : Rat) (n : Nat) : Track → Bool × List Iv
  | line a b c =>
    let e := c - a * Surd.ofRat x
    if b.isZero then (e.sign ≥ 0, []) else (b.sign > 0, [Iv.ofSurd (e / b) n])
  | circle c k r2 =>
    let d := r2 - (Surd.ofRat x - c) * (Surd.ofRat x - c)
    if d.sign ≤ 0 then (false, []) else
      let d := Iv.ofSurd d n
      let h : Iv := ⟨Iv.sqrtLo (max d.lo 0) n, Iv.sqrtHi d.hi n⟩
      (false, [Iv.ofSurd k n - h, Iv.ofSurd k n + h])

end Track

/-- The number `x` put into the list `l`, which goes up, unless it is there. -/
private def ordered (x : Surd) : List Surd → List Surd
  | [] => [x]
  | y :: l => match (x - y).sign with | 0 => y :: l | 1 => y :: ordered x l | _ => x :: y :: l

/-- The enclosure `x` with its number put into the list `l`, which goes up, or none where two are not apart. -/
private def ranked (x : Iv × Nat) : List (Iv × Nat) → Option (List (Iv × Nat))
  | [] => some [x]
  | y :: l => if x.1.hi < y.1.lo then some (x :: y :: l) else if y.1.hi < x.1.lo then (ranked x l).map (y :: ·) else none

/-- A fraction with few digits between `a` and `b`, for `a < b`. -/
private def amid (a b : Surd) : Option Rat :=
  [64, 256, 1024].findSome? fun n =>
    let (lo, hi) := ((Iv.ofSurd a n).hi, (Iv.ofSurd b n).lo)
    if lo < hi then (List.range (n + 1)).findSome? fun k =>
      let x := mkRat (((lo + hi) / 2 * (2 ^ k : Nat)).floor) (2 ^ k)
      if lo < x && x < hi then some x else none
    else none

/-- One place in each strip between the numbers `l`, which go up, and one on either side. Where `half`, all numbers are above zero, and so
is each place. -/
private def strips (half : Bool) (l : List Surd) : Option (List Rat) := do
  let some first := l.head? | return [1]
  let some last := l.getLast? | return [1]
  let before ← if half then amid 0 first else pure ((Iv.ofSurd first).lo - 1)
  let mid ← (l.zip (l.drop 1)).mapM fun (a, b) => amid a b
  return before :: mid ++ [(Iv.ofSurd last).hi + 1]

/-- The regions between the curves on the line at `x`, from below. Each is a number whose bit `i` tells whether the region is inside of the
curve with the place `i`. -/
private def regionsAt (l : List Track) (x : Rat) : Option (List Nat) := do
  let at_ := fun (n : Nat) => l.zipIdx.map fun (t, i) => (t.above x n, i)
  let start := (at_ 64).foldl (fun m ((inside, _), i) => if inside then m ||| 1 <<< i else m) 0
  let order ← [64, 256, 1024].findSome? fun n =>
    ((at_ n).flatMap fun ((_, hs), i) => hs.map (·, i)).foldlM (fun l x => ranked x l) []
  return (order.foldl (fun (m, found) (_, i) => let m := m ^^^ (1 <<< i); (m, m :: found)) (start, [start])).2

/-- The regions into which the curves `l` cut the plane, or its half with the first coordinate above zero. -/
private def regions (half : Bool) (l : List Track) : Option (List Nat) := do
  let own ← l.mapM Track.ends
  let met ← l.zipIdx.mapM fun (t, i) => (l.drop (i + 1)).mapM (Track.meets t)
  let at_ := (own.flatten ++ met.flatten.flatten).foldl (fun l x => if half && x.sign ≤ 0 then l else ordered x l) []
  return (← (← strips half at_).mapM (regionsAt l)).flatten.eraseDups

/-! ### A formula for a set of regions -/

/-- A formula over numbered curves. A pair is a curve and whether its outside is meant. -/
private inductive Form where
  | all (inside : Bool)
  /-- What all of `l` hold, and the rest too. -/
  | both (l : List (Nat × Bool)) (rest : Form)
  /-- What all of `l` hold, or the rest does. -/
  | either (l : List (Nat × Bool)) (rest : Form)
  /-- What one of `l` holds, and the rest too. -/
  | some (l : List (Nat × Bool)) (rest : Form)

namespace Form

private def holds (m : Nat) : Form → Bool
  | all b => b
  | both l f => (l.all fun (i, out) => m.testBit i != out) && f.holds m
  | either l f => (l.all fun (i, out) => m.testBit i != out) || f.holds m
  | some l f => (l.any fun (i, out) => m.testBit i != out) && f.holds m

/-- The curves of `l`, by bits, that are enough to tell the region `m` from all of `others`. None can be spared. -/
private def telling (l : List Nat) (m : Nat) (others : List Nat) : Nat :=
  let apart := others.map (· ^^^ m)
  l.foldl (fun care i =>
    let less := care ^^^ (1 <<< i)
    if apart.all fun d => d &&& less ≠ 0 then less else care) (l.foldl (fun c i => c ||| 1 <<< i) 0)

/-- The pick of `l` with the largest number above zero. -/
private def most {α : Type} (l : List (Nat × α)) : Option α :=
  (l.foldl (fun (best : Option (Nat × α)) x => if x.1 = 0 then best else match best with
    | Option.some b => if x.1 > b.1 then Option.some x else best
    | none => Option.some x) none).map (·.2)

/-- A formula over the curves `l` that holds for the regions `yes` and not for the regions `no`. A curve that settles some of the regions by
itself is split off first. Where there is none, a few curves together are. -/
private def tell (l : List Nat) : Nat → List Nat → List Nat → Form
  | 0, _, _ => all false
  | n + 1, yes, no =>
    if no.isEmpty then all true else if yes.isEmpty then all false else
    let sides := l.flatMap fun i => [(i, false), (i, true)]
    let one := sides.flatMap fun (i, out) =>
      let on := fun (m : Nat) => m.testBit i != out
      let (y, k) := (yes.countP on, no.countP on)
      -- All of its regions belong, or all regions that belong are its own.
      [(if k = 0 then y else 0, (i, out), false), (if y = yes.length then no.length - k else 0, (i, out), true)]
    match most one with
    | Option.some ((i, out), true) =>
      match tell l n yes (no.filter fun m => m.testBit i != out) with
      | both more f => both ((i, out) :: more) f
      | either more (all false) => both ((i, out) :: more) (all true)
      | f => both [(i, out)] f
    | Option.some ((i, out), false) => either [(i, out)] (tell l n (yes.filter fun m => m.testBit i == out) no)
    | none =>
      let group := fun (from_ others : List Nat) => from_.map fun m =>
        let care := telling l m others
        ((from_.countP fun k => (k ^^^ m) &&& care = 0), m, care)
      let sidesOf := fun (m care : Nat) (turned : Bool) => (l.filter care.testBit).map fun i => (i, m.testBit i == turned)
      match most ((group yes no).map fun (k, x) => (k, x, false)), most ((group no yes).map fun (k, x) => (k, x, true)) with
      | Option.some ((m, care), _), Option.some ((m', care'), _) =>
        let on := fun (m care k : Nat) => (k ^^^ m) &&& care = 0
        if yes.countP (on m care) * no.length ≥ no.countP (on m' care') * yes.length then
          either (sidesOf m care false) (tell l n (yes.filter fun k => !on m care k) no)
        else some (sidesOf m' care' true) (tell l n yes (no.filter fun k => !on m' care' k))
      | _, _ => all false

/-- The recipe of the formula, with `side` for each set of sides. -/
private def solid (side : List (Nat × Bool) → Solid) : Form → Solid
  | all true => prim [] none
  | all false => unions []
  | both l (all true) => side l
  | both l f => side l ∩ f.solid side
  | either l (all false) => side l
  | either l f => side l ∪ f.solid side
  | some l (all true) => unions (l.map fun x => side [x])
  | some l f => unions (l.map fun x => side [x]) ∩ f.solid side

/-- The sides that hold together just where the formula does, if it is one such list. -/
private def sides? : Form → Option (List (Nat × Bool))
  | both l (all true) | either l (all false) => l
  | _ => none

end Form

/-- The names of the single surfaces that the notes of the recipe `s` give, or none where a note says anything else. -/
private def sideNotes : Solid → Option (List (Surf × List String))
  | prim .. => some []
  | union a b | inter a b | diff a b => do return (← a.sideNotes) ++ (← b.sideNotes)
  | refused _ => none
  | note n s => do
    if n.mark != .exact || !n.tags.isEmpty || !n.remarks.isEmpty || n.named then none
    return n.sides ++ (← s.sideNotes)

/-- Whether a note says that the parts of the recipe are one shape (`Note.whole`). -/
private def isWhole : Solid → Bool
  | note n s => n.whole || s.isWhole
  | _ => false

/-- The recipe of `Solid.fewer?`, before its surfaces are compared with those of `s`. -/
private def rewritten (s : Solid) (half : Bool) (cut : String) : Option Solid := do
  let noted ← s.sideNotes
  let (tree, surfs) := Tight.treeOf s #[]
  let surfs := surfs.toList
  -- What stands across the axis of an extrusion are its ends.
  let isEnd := fun (f : Surf) => !half && match f with | .plane n _ => n.x.isZero && n.y.isZero | _ => false
  let sides := surfs.filter (!isEnd ·)
  let tracks ← sides.mapM (if half then Track.turned else Track.drawn)
  -- Each curve once, with the surfaces that it sweeps.
  let curves := (tracks.zip sides).foldl (init := ([] : List (Track × Surf))) fun l x =>
    if l.any fun y => (y.1.same x.1).isSome then l else l ++ [x]
  let find := fun (t : Track) => curves.zipIdx.findSome? fun ((u, _), i) => (u.same t).map (i, ·)
  let places := (tracks.zip sides).filterMap fun (t, f) => (find t).map (f, ·)
  let ends := surfs.filter isEnd
  -- What the recipe says of a region beyond the ends whose bits `beyond` has.
  let holds := fun (beyond m : Nat) => tree.eval fun i => match surfs[i]? with
    | some f => if isEnd f then !(ends.zipIdx.any fun (e, j) => e = f && beyond.testBit j) else match places.lookup f with
      | some (j, turned) => m.testBit j != turned
      | none => false
    | none => false
  let found ← regions half (curves.map (·.1))
  -- Beyond any of the ends there is nothing.
  if ends.length > 2 || (List.range (2 ^ ends.length)).any fun beyond => beyond != 0 && found.any (holds beyond) then none
  let (yes, no) := (found.filter (holds 0), found.filter (!holds 0 ·))
  -- The names of each curve, and whether it bounds something.
  let names ← curves.mapM fun (t, _) =>
    let l := (noted.filterMap fun (f, l) => do
      let u ← if half then Track.turned f else Track.drawn f
      if (u.same t).isSome && l != [cut] then some l else none).eraseDups
    if l.length ≤ 1 then some (l.headD [cut]) else none
  -- A curve is left out where the regions of the solid stay apart from the others without it.
  let full := (1 <<< curves.length) - 1
  let (used, y, n) := (List.range curves.length).reverse.foldl (fun (used, y, n) i =>
    let less := used ^^^ (1 <<< i)
    let (y', n') := ((y.map (· &&& less)).eraseDups, (n.map (· &&& less)).eraseDups)
    if y'.any n'.contains then (used, y, n) else (less, y', n')) (full, yes, no)
  let form := Form.tell ((List.range curves.length).filter used.testBit) (y.length + n.length + 1) y n
  if !(yes.all form.holds && no.all fun m => !form.holds m) then none
  let labelled := fun (l : List (Surf × Bool × List String)) (box : Option Box) =>
    note { sides := l.map fun (f, _, t) => (f, t) } (prim (l.map fun (f, flip, _) => (f, flip)) box)
  let sided := fun (l : List (Nat × Bool)) => l.filterMap fun (i, out) => do return ((← curves[i]?).2, out, ← names[i]?)
  let caps := ends.map fun f => (f, false, ((noted.find? (·.1 = f)).map (·.2)).getD [cut])
  let made := match form.sides? with
    -- A part that is all of the solid has its box.
    | some l => labelled (caps ++ sided l) s.extent
    | none =>
      let made := form.solid fun l => labelled (sided l) none
      if caps.isEmpty then made else labelled caps none ∩ made
  return note { whole := s.isWhole } made

/-- `s.fewer? half cut` is a recipe that holds the points of `s`, but for the surfaces themselves, over those surfaces of `s` that bound it
and as few others as are needed. Where `half`, the recipe `s` is swept about the z axis, and else along it, between two planes. A surface
keeps its names, where those with the name `cut` alone bound nothing in `s`, and what is one shape stays one (`Note.whole`). It is none
where such a recipe is not found, or is not shown to be the same, or where faces with different names lie on one surface, which it could
not tell apart. -/
def fewer? (s : Solid) (half : Bool) (cut : String := "cut") : Option Solid :=
  (s.rewritten half cut).filter fun t => t.surfsOf.all fun f => s.surfsOf.any (decide <| · = f)

theorem surfsOf_fewer? {s t : Solid} {half : Bool} {cut : String} (h : s.fewer? half cut = some t) :
    ∀ f ∈ t.surfsOf, f ∈ s.surfsOf := by
  intro f hf
  have k := List.all_eq_true.1 (Option.filter_eq_some_iff.1 h).2 f hf
  obtain ⟨g, hg, e⟩ := List.any_eq_true.1 k
  exact of_decide_eq_true e ▸ hg

/-- `s.fewer half` is `s.fewer? half`, or `s` itself where that is none. -/
protected def fewer (s : Solid) (half : Bool) : Solid := (s.fewer? half).getD s

end LeanKernel.Solid
