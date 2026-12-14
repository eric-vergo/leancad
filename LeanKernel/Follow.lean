/-
What a body passes through along a path of pieces, as a mill's program gives them.

Each piece is a motion the body sees as the same all the time, and draws sheets of its own; and the body stands where
one begins and ends. Most of those sheets bound nothing: where one piece goes on smoothly from another what stands between
them is within what both draw, which is told from how the body goes there; and a path that comes back over itself draws the
same walls again, which lie on those. Of the others only those are kept that have a face somewhere, looked for in squares
as fine as a part of the body, by the pieces that come near each; and of those that lie on one surface only as many as cover
it. What is narrower than an eighth of such a square may be missed.
-/
import LeanKernel.Carry
namespace LeanKernel.Net
open scoped FloatConst

/-- A piece of a path: straight on to a place, or round an axis by an angle, right-handed. -/
inductive Go where
  | to (p : Pt)
  | round (o z : Pt) (a : Float)

/-- The motions of a path, each from where the last one stopped, of a body that is drawn at the origin and stands at
`start` first. Round an axis the body turns with the path: for one that is round about that way itself, the same as if it
kept its direction. -/
def course (start : Pt) (l : Array Go) : Array Motion := Id.run do
  let mut f : Frame := { o := start }
  let mut out := #[]
  for g in l do
    let from_ := f
    let m : Motion := match g with
      | .to p =>
        let d := p - from_.o
        ⟨fun t q => from_.put q + d.smul t, fun t q => from_.back (q - d.smul t)⟩
      | .round o z a =>
        let z := z.unit
        ⟨fun t q => Motion.turn o z (a * t) (from_.put q), fun t q => from_.back (Motion.turn o z (-(a * t)) q)⟩
    let o := m.move 1 ⟨0, 0, 0⟩
    f := ⟨o, m.move 1 ⟨1, 0, 0⟩ - o, m.move 1 ⟨0, 1, 0⟩ - o, m.move 1 ⟨0, 0, 1⟩ - o⟩
    out := out.push m
  return out

/-- The box of rows of places, each along a curve, with what the curves bulge between them. -/
def boxed (rows : Array (Array Pt)) : Pt × Pt :=
  let big : Pt := ⟨1e300, 1e300, 1e300⟩; let none_ : Pt := ⟨0, 0, 0⟩
  let (lo, hi, g) := rows.foldl (init := (big, -big, none_)) fun m l =>
    (Array.range l.size).foldl (init := m) fun (lo, hi, g) i =>
      let p := l[i]!
      let d := if i < 2 then none_ else p + l[i - 2]! - (l[i - 1]!).smul 2
      (lower lo p, upper hi p, upper g (upper d (-d)))
  (lo - g, hi + g)

/-- Places of a sheet in rows both ways. -/
def Skin.rows (s : Skin) : Array (Array Pt) :=
  let l := (Array.range 17).map fun i => i.real / 16
  l.flatMap fun a => #[l.map fun b => s.at_ a b, l.map fun b => s.at_ b a]

/-- How far a place is out of a box. -/
def outOf (box : Pt × Pt) (p : Pt) : Float := (p - upper box.1 (lower box.2 p)).len

instance : Inhabited Motion := ⟨⟨fun _ p => p, fun _ p => p⟩⟩

/-- The least a body's side comes to at a place, and `r` more, along a motion the body sees as the same all the time; or
some value below zero there. It changes no faster than the place goes as the body sees it, so from far above zero much is
passed over; near it, it is looked at in steps of `step`. If `keen` the least between those is found too. -/
def Motion.lowest (m : Motion) (side : Pt → Float) (p : Pt) (r step : Float) (keen : Bool) : Float := Id.run do
  let f := fun (t : Float) => side (m.back t p) + r
  let rate := 501 * (m.back 0.501 p - m.back 0.499 p).len + 1e-300
  let h := min 0.25 (step / rate)
  let tiny := 1e-11 * step
  let mut a := 0.0; let mut b := 0.0          -- the last two places
  let mut fa := 1e300; let mut fb := f 0
  if fb < 0 then return fb
  let mut best := fb
  for _ in [0:(1 / h).ceil.toUInt64.toNat + 3] do
    let last := b ≥ 1
    let c := if last then 1 else min 1 (b + max (fb / rate * 0.999) h)
    let fc := if last then 1e300 else f c
    if fc < 0 then return fc
    if keen && fb ≤ fa && fb ≤ fc && fb < rate * (c - a) then
      -- (Where it is level there is nothing to find, as all along a flat end that goes along itself.)
      let mid := b; let low := fb
      let level := fun (x fx : Float) => fx - low ≤ tiny && f ((mid + x) / 2) ≥ low - tiny
      if !(level a fa || level c fc) then
        let y := dip f a b c fb
        if y < 0 then return y
        best := min best y
    if last then break
    best := min best fc
    a := b; fa := fb; b := c; fb := fc
  return best

/-- A piece of a path, and the box the body keeps to along it. -/
structure Pass where
  m : Motion
  box : Pt × Pt
deriving Inhabited

/-- The least of that along any of some pieces; of one whose box a place is out of, how far that is. -/
def lowestOf (l : Array Pass) (side : Pt → Float) (r step : Float) (keen : Bool) (p : Pt) : Float := Id.run do
  let mut best := 1e300
  for x in l do
    let e := outOf x.box p
    best := min best (if e > 0 && e + r ≥ 0 then e + r else x.m.lowest side p r step keen)
    if best < 0 then break
  return best

/-- What there is of something on a sheet within a box, of the square of its numbers about `(u, v)` with half sides `h`: of
each square no larger than `fine` that `has` it, its corners and its middle, until there are `most`. One that has none is
halved, down to `stop`. `about` is what is to be known within so far of a place, from what was about more: nothing, if
the square has none for sure. -/
def Skin.bare {α : Type} (s : Skin) (box : Pt × Pt) (fine stop : Float) (most : Nat) (about : α → Pt → Float → Option α)
    (has : α → Float → Float → Float → Bool) : Nat → α → Float → Float → Float → Array Pt → Array Pt
  | 0, _, _, _, _, out => out
  | n + 1, a, u, v, h, out =>
    if out.size ≥ most then out else
    let p := s.at_ u v
    let rim := #[(-1.0, -1.0), (1.0, -1.0), (1.0, 1.0), (-1.0, 1.0), (0.0, -1.0), (1.0, 0.0), (0.0, 1.0), (-1.0, 0.0)].map
      fun ((a, b) : Float × Float) => s.at_ (u + a * h) (v + b * h)
    let r := 1.2 * rim.foldl (fun m q => max m (q - p).len) 0
    if outOf box p > r then out else
    match about a p r with
    | none => out
    | some a =>
      if r ≤ fine && outOf box p == 0 && has a u v h then out ++ ((rim.extract 0 4).push p).filter fun q => outOf box q == 0
      else if r ≤ stop then out else
        #[(-0.5, -0.5), (0.5, -0.5), (0.5, 0.5), (-0.5, 0.5)].foldl (init := out) fun out ((i, j) : Float × Float) =>
          bare s box fine stop most about has n a (u + i * h) (v + j * h) (h / 2) out

/-- Whether a place is on a sheet, looked for from the nearest of its patches. -/
def Skin.bears (s : Skin) (g : Grid) (tol : Float) (p : Pt) : Bool :=
  if outOf (g.lo, g.hi) p > tol then false else
    let c := g.cells.foldl (fun c d => if (d.p - p).len < (c.p - p).len then d else c) g.cells[0]!
    let (u, v) := s.foot p c.u c.v
    (s.at_ u v - p).len < tol

/-- Whether a sheet of a body may have a face where one piece of a path ends and the next begins: by how fast the sheet goes
out at 9 by 9 places of it, along the one and along the other. Where it comes in at the end of the first, or goes out at
the beginning of the second, the body passes through what is outside it. If it goes on as it went, only what goes along
itself is left. -/
def stands (a b : Array Float) : Bool :=
  let l := a.zip b
  let c := l.foldl (init := 0.0) (fun s (x, y) => s + x * y) / (l.foldl (init := 0.0) (fun s (_, y) => s + y * y) + 1e-300)
  let on : Bool := c > 0 && l.all fun (x, y) => (x - c * y).abs < 1e-7
  (Array.range 64).any fun i =>
    let k := i / 8 * 9 + i % 8
    let four := fun (l : Array Float) => #[l[k]!, l[k + 1]!, l[k + 9]!, l[k + 10]!]
    -- (With some more for what bulges between the places.)
    let most := fun (l : Array Float) => let hi := l.foldl max l[0]!; hi + 0.25 * (hi - l.foldl min l[0]!)
    if on then (four a ++ four b).all fun x => x.abs < 1e-7
    else !(most (four a) < -1e-7) && !(most ((four b).map fun x => -x) < -1e-7)

/-- What a body passes through along a path, each piece of it a motion the body sees as the same all the time. If it is to
be put to something, only as much as there is in the box the sheets of that are in. -/
def Shape.along (body : Shape) (path : Array Motion) (other : Array Skin := #[]) : Shape :=
  let (lo, hi) := boxed (body.skins.flatMap Skin.rows)
  let size := (hi - lo).len; let fine := size / 16; let near := size * 1e-7
  let corners := #[lo.x, hi.x].flatMap fun x => #[lo.y, hi.y].flatMap fun y => #[lo.z, hi.z].map fun z => (⟨x, y, z⟩ : Pt)
  let big : Pt := ⟨1e300, 1e300, 1e300⟩; let pad : Pt := ⟨near, near, near⟩
  let room := if other.isEmpty then (-big, big) else boxed (other.flatMap Skin.rows)
  let all := (path.map fun m => (⟨m, boxed (corners.map fun p => (Array.range 33).map fun i => m.move (i.real / 32) p)⟩ : Pass)).filter
    fun x => meets x.box.1 x.box.2 room.1 room.2
  let count := Array.range all.size
  -- A piece that is another moved as a whole draws what that does, so moved: the first of those for each.
  let carry := fun (a b : Motion) (p : Pt) => b.move 0 (a.back 0 p)
  let like := fun (a b : Motion) => #[0.37, 1.0].all fun t => corners.all fun p => (b.move t p - carry a b (a.move t p)).len < 1e-3 * near
  let first := count.map fun i => ((Array.range i).find? fun j => like (all[j]!).m (all[i]!).m).getD i
  -- Places of the body's sheets, with the way out there.
  let spots := body.skins.map fun s =>
    let sign : Float := if s.looksOut body.side (size * 1e-5) then 1 else -1
    let at_ := fun (k : Nat) => max 1e-3 (min (1 - 1e-3) (k.real / 8))
    (Array.range 81).map fun i => let (u, v) := (at_ (i / 9), at_ (i % 9)); (s.at_ u v, (s.normal u v).unit.smul sign)
  -- What each draws, and how fast the body goes out at those places, as a share of its speed.
  let drawn := (count.map fun i => Task.spawn fun _ =>
    if first[i]! != i then ((#[], #[]) : Array Skin × Array (Array Float)) else
      let m := (all[i]!).m
      let ways := spots.map fun l => l.map fun (q, n) => let w := m.own 0.5 q; (w.dot n, w.len)
      let speed := ways.foldl (fun k l => l.foldl (fun k x => max k x.2) k) 0.0
      let still : Bool := speed < 1e-9 * size
      (if still then #[] else (m.steady body true).skins, ways.map fun l => l.map fun x => if still then 0.0 else x.1 / speed)).map Task.get
  let ways := count.map fun i => (drawn[first[i]!]!).2
  let walls := count.flatMap fun i =>
    let j := first[i]!; let x := all[i]!; let put := carry (all[j]!).m x.m
    (drawn[j]!).1.map fun s => (if j = i then s else (⟨fun u v => put (s.at_ u v), s.form.map put⟩ : Skin), x.box)
  -- The body where pieces begin and end; where one goes on from another it stands once.
  let none_ := spots.map fun l => l.map fun _ => 0.0
  let joints := (Array.range (all.size + 1)).flatMap fun i =>
    let one := if i = 0 then none else some ((all[i - 1]!).m.move 1, ways[i - 1]!)
    let two := if i = all.size then none else some ((all[i]!).m.move 0, ways[i]!)
    match one, two with
    | some (f, a), some (g, b) =>
      if corners.all fun p => (f p - g p).len < 1e-3 * near then #[(f, a, b)] else #[(f, a, none_), (g, none_, b)]
    | some (f, a), none => #[(f, a, none_)]
    | none, some (g, b) => #[(g, none_, b)]
    | none, none => #[]
  let ends := joints.flatMap fun (put, a, b) => (Array.range body.skins.size).filterMap fun k =>
    if !stands a[k]! b[k]! then none else
      let s := body.skins[k]!; some ((⟨fun u v => put (s.at_ u v), s.form.map put⟩ : Skin), room)
  -- Each with the box it can have a face in, the largest first.
  let found : Array (Skin × Grid × (Pt × Pt)) := (((walls ++ ends).map fun (s, box) => Task.spawn fun _ =>
    let g := s.grid (4 * fine)
    (s, g, (upper g.lo (upper box.1 room.1) - pad, lower g.hi (lower box.2 room.2) + pad))).map Task.get).filter
      fun (_, _, box) => meets box.1 box.2 box.1 box.2
  let found := found.qsort fun (_, _, a) (_, _, b) => (a.2 - a.1).len > (b.2 - b.1).len
  let kept := ((Array.range found.size).map fun i => Task.spawn fun _ =>
    let (s, g, box) := found[i]!
    -- One that lies on one before it, all there is of it in its box, is that one's.
    let whole := s.bare box (4 * fine) (fine / 8) 1000000 (fun _ _ _ => some ()) (fun _ _ _ _ => true) 16 () 0.5 0.5 0.5 #[]
    let twice := !whole.isEmpty && (Array.range i).any fun j =>
      let (t, h, b) := found[j]!; whole.all fun p => outOf b p ≤ near && t.bears h near p
    if twice then (s, g, box, (#[] : Array Pt)) else
      -- Of a square only the pieces count that come near it. It has no face if one has it all within, or none comes to it.
      let about := fun (l : Array Pass) (p : Pt) (r : Float) =>
        let l := l.filter fun (x : Pass) => outOf x.box p ≤ r
        let step := max (r / 4) (fine / 32)
        if lowestOf l body.side (-r) step false p ≥ 0 || lowestOf l body.side r step false p < 0 then none else some l
      -- (At three places not in one line: one that only touches the rest along a curve has none.)
      let has := fun (l : Array Pass) (u v h : Float) => #[(0.0, 0.0), (0.31, 0.0), (0.0, 0.31)].all fun ((a, b) : Float × Float) =>
        (lookAt s (lowestOf l body.side 0 (fine / 4) true) (u + a * h) (v + b * h) near).isSome
      let most := match s.form with | .plane _ _ => 1 | _ => 1000000
      (s, g, box, s.bare box fine (fine / 8) most about has 16 all 0.5 0.5 0.5 #[])).map Task.get
  let kept := kept.filter fun (_, _, _, l) => !l.isEmpty
  -- One flat sheet for each plane, over all that has a face on it.
  let planes := kept.foldl (init := (#[] : Array (Pt × Pt × Pt × Pt))) fun acc (s, _, (lo, hi), _) => match s.form with
    | .plane o z =>
      (match acc.findIdx? fun (o', z', _, _) => (z.cross z').len < 1e-9 && ((o - o').dot z).abs < near with
        | some i => acc.modify i fun (o', z', a, b) => (o', z', lower a lo, upper b hi)
        | none => acc.push (o, z, lo, hi))
    | _ => acc
  let flats := planes.map fun (o, z, lo, hi) =>
    let c := (lo + hi).smul 0.5; let c := c - z.smul ((c - o).dot z)
    let x := z.across.smul 0.8 + (z.cross z.across).smul 0.6
    let wide := 0.53 * (hi - lo).len + 2 * fine
    flat (c + x.smul (0.0123 * fine)) (x.smul wide) ((z.cross x).smul wide)
  -- Of the others none whose faces all lie on those that stay, the smallest asked first.
  let rest := kept.filter fun (s, _) => match s.form with | .plane _ _ => false | _ => true
  let on := ((Array.range rest.size).map fun i => Task.spawn fun _ =>
    let (_, _, _, l) := rest[i]!
    l.map fun p => (Array.range rest.size).filter fun j => let (t, h, _) := rest[j]!; j != i && t.bears h near p).map Task.get
  let stays := (Array.range rest.size).foldr (init := Array.replicate rest.size true) fun i stays =>
    if (on[i]!).all fun l => l.any fun j => stays[j]! then stays.set! i false else stays
  let sheets := (Array.range rest.size).filterMap fun i => if stays[i]! then some (rest[i]!).1 else none
  ⟨flats ++ sheets, lowestOf all body.side 0 (fine / 4) true, false⟩

end LeanKernel.Net
