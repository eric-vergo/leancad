import LeanKernel.ApproxPath

/-!
# Whether a pipe crosses itself, in floating point

A pipe is the discs of one radius square to its path. It does not cross itself where the path bends less tightly than that radius and
no two of its discs meet. In this file we look for two discs that do, and for the largest radius at which there are none.

We look at pairs of short spans of the path and set those aside whose discs lie on two sides of a plane. The others are halved. So a
pair is only set aside with a reason, and spans that are very short and still not told apart count as meeting: a pipe that comes closer
to itself than about a hundred-thousandth of its radius is refused.

Discs that are near to each other along the path need another reason, since they come as close as one likes. Let `ρ` be the smallest
radius of the bends between two of them and `r < ρ` that of the discs. If the discs meet in `x`, the distance from `x` to the path is
at most `r` and stationary at both. Next to `x` it is largest where the path has bent back, and for that the path needs a length of more than
`πρ`, whatever it does. If the direction of the path turns by at most the angle `a` between the discs, they are no further apart
along it than `r tan a`, which is less than `πρ` for `a ≤ 6 / 5`. So discs that are nearer than either do not meet.

## Main definitions

* `LeanKernel.Approx.crossing`: two places of a path at which a pipe of a radius meets itself.
* `LeanKernel.Approx.roomFor`: the largest radius for which there are none.
* `LeanKernel.Approx.checkRoom`: refuses a pipe that crosses itself, with the radius that would not.

## Tags

pipe, thickness, self-crossing, floating point
-/

namespace LeanKernel.Approx

open Net (Pt pi)
open scoped FloatConst

/-- The part of the stretch `g` between the parameters `lo` and `hi`. -/
structure Span where
  i : Nat
  g : Stretch
  lo : Float
  hi : Float
  mid : Pt
  way : Pt
  /-- At most this far along the path its ends are from its middle. -/
  half : Float
instance : Inhabited Span := ⟨⟨0, default, 0, 0, ⟨0, 0, 0⟩, ⟨0, 0, 1⟩, 0⟩⟩

def Span.make (i : Nat) (g : Stretch) (lo hi : Float) : Span :=
  let t := (lo + hi) / 2
  ⟨i, g, lo, hi, g.at_ t, g.way t, g.speed * (hi - lo) / 2⟩

def Span.halves (x : Span) : List Span := let t := (x.lo + x.hi) / 2; [.make x.i x.g x.lo t, .make x.i x.g t x.hi]

/-- How far the disc of the radius `r` about `c`, square to `w`, goes along `n`, from the origin. -/
@[inline] def discReach (c w : Pt) (r : Float) (n : Pt) : Float := let k := n.dot w; c.dot n + r * (max 0 (1 - k * k)).sqrt

/-- At least how far the discs of a span go along `n`, a direction of length one. -/
def Span.reach (x : Span) (r : Float) (n : Pt) : Float := match x.g.kind with
  | .straight => discReach x.mid x.way r n + x.half * (n.dot x.way).abs
  | .round _ _ R =>
    -- Between the ends the reach is no more than what a second derivative of `(1 + r / R) / R` adds.
    max (discReach (x.g.at_ x.lo) (x.g.way x.lo) r n) (discReach (x.g.at_ x.hi) (x.g.way x.hi) r n) + (1 + r / R) / R * x.half * x.half / 2
  | .free _ =>
    let bend := match x.g.tightest with | some (R, _) => 1 / R | none => 0
    let k := (n.dot x.way).abs
    x.mid.dot n + (x.half + r * min 1 (bend * x.half)) * k + (r + bend * x.half * x.half / 2) * (max 0 (1 - k * k)).sqrt

/-- The point nearest to `p` of the cylinder of the radius `r` about the middle of a span, as long as a straight one and else a disc. -/
def Span.near (x : Span) (r : Float) (p : Pt) : Pt :=
  let half := if x.g.kind matches .straight then x.half else 0
  let d := p - x.mid; let z := d.dot x.way; let q := d - x.way.smul z; let l := q.len
  x.mid + x.way.smul (max (-half) (min half z)) + (if l > r then q.smul (r / l) else q)

/-- Whether a plane is found with all the discs of `x` on one side and those of `y` on the other. -/
def Span.clear (x y : Span) (r : Float) : Bool := Id.run do
  let parts := fun (n : Pt) => x.reach r n + y.reach r (-n) < 0
  let v := y.mid - x.mid; let l := v.len
  if l > 0 && parts (v.smul (1 / l)) then return true
  if parts (if v.dot x.way < 0 then -x.way else x.way) || parts (if v.dot y.way < 0 then -y.way else y.way) then return true
  -- Square to the plane that parts two such sets most widely is the way between their nearest points.
  let mut p := y.near r x.mid
  for _ in [0:12] do
    let q := x.near r p
    p := y.near r q
    let d := p - q; let l := d.len
    if l == 0 then return false
    if parts (d.smul (1 / l)) then return true
  return false

/-- The radius at which the discs about `a` and `b`, square to `v` and `w`, begin to meet. Discs in two planes do so on the line that the
planes have in common. -/
def meeting (a v b w : Pt) : Float :=
  let u := v.cross w; let s := u.dot u; let d := b - a
  if s ≤ Tol.way * Tol.way then
    if max (d.dot v).abs (d.dot w).abs ≤ Tol.corner * d.len then d.len / 2 else 1 / 0
  else
    -- The place on the line nearest to each middle, and how far that is.
    let p := a + (u.cross v).smul (d.dot w / s); let q := b + (u.cross w).smul (d.dot v / s)
    let (h, k) := ((p - a).len, (q - b).len); let e := (q - p).len
    if h * h ≥ k * k + e * e then h else if k * k ≥ h * h + e * e then k else
      let t := (e * e + k * k - h * h) / (2 * e); (h * h + t * t).sqrt

/-- A path in stretches that each turn by no more than half a unit and go along the path with about one speed, so that what is said of a whole
stretch is not far off anywhere on it. -/
def evened (l : Array Stretch) : Array Stretch := Id.run do
  let mut out := #[]
  for g in l do
    match g.kind with
    | .free b =>
      let mut left := [(b, 24)]
      -- That is far more steps than the halves of one piece take.
      for _ in [0:4000] do
        match left with
        | [] => break
        | (b, n) :: rest =>
          let g := free b
          if n = 0 || g.turns ≤ 1 / 2 && g.speed ≤ 3 / 2 * g.length then out := out.push g; left := rest
          else left := (b.part 0 (1 / 2), n - 1) :: (b.part (1 / 2) 1, n - 1) :: rest
      for (b, _) in left do out := out.push (free b)
    | _ => out := out.push g
  return out

/-- Two stretches of a path that can have discs that meet, with what lies between them. -/
structure Between where
  i : Nat
  j : Nat
  /-- The length of the stretches between them, and the smallest radius of a bend from the one to the other. -/
  length : Float
  bend : Float
  /-- The same the other way round a closed path. -/
  around : Option (Float × Float)

/-- The pairs of stretches of a path that can have discs that meet: neither stretches that turn too little from the first to the last, nor
parts of one circle. -/
def pairsOf (l : Array Stretch) (closed : Bool) : Array Between :=
  let bend := fun (g : Stretch) => match g.tightest with | some (r, _) => r | none => 1 / 0
  let least := fun (g h : Stretch) => match g.kind, h.kind with
    | .round o z r, .round p y s => (o - p).len == 0 && (z - y).len == 0 && r == s
    | _, _ => false
  let rows := (Array.range l.size).map fun i => Task.spawn fun _ => Id.run do
    let mut out : Array Between := #[]
    -- Of the stretches from `i` to before `j`: how far they turn, how long they are, the tightest bend, and whether they are on one circle.
    let mut turns := 0.0; let mut long := 0.0; let mut tight : Float := 1 / 0; let mut one := true
    -- The same of those before `i` and after `j`.
    let mut back : Array (Float × Float × Float) := #[]
    if closed then
      back := Array.replicate l.size (0, 0, 1 / 0)
      let mut (t, s, b) := (0.0, 0.0, (1 / 0 : Float))
      for k in [0:i] do (t, s, b) := (t + l[k]!.turns, s + l[k]!.length, min b (bend l[k]!))
      for k in [0:l.size - i] do
        let j := l.size - 1 - k
        back := back.set! j (t, s, b)
        (t, s, b) := (t + l[j]!.turns, s + l[j]!.length, min b (bend l[j]!))
    for j in [i:l.size] do
      let g := l[j]!
      one := one && least l[i]! g; turns := turns + g.turns; tight := min tight (bend g)
      let small := turns ≤ 6 / 5 || one && turns ≤ 2 * pi * (1 + Tol.way)
      let (small, around) := match back[j]? with
        | some (t, s, b) => if i == j then (small, none) else
          (small || t + l[i]!.turns + g.turns ≤ 6 / 5, some (s, min b (min (bend l[i]!) (bend g))))
        | none => (small, none)
      if !small then out := out.push ⟨i, j, if i == j then 0 else long, tight, around⟩
      if i < j then long := long + g.length
    return out
  rows.flatMap Task.get

/-- Whether all the discs of two spans are too near along the path to meet, as the description above has it. -/
def Between.near (b : Between) (x y : Span) : Bool :=
  let far := if b.i == b.j then x.g.speed * max (y.hi - x.lo) (x.hi - y.lo) else x.g.speed * (1 - x.lo) + b.length + y.g.speed * y.hi
  far ≤ 3.14 * b.bend || match b.around with
    | some (s, r) => x.g.speed * x.hi + s + y.g.speed * (1 - y.lo) ≤ 3.14 * r
    | none => false

/-- The shortest span that is looked at, as a share of the radius, and how close a radius is known. -/
def finest : Float := 1 / 100000

/-- The most pairs of spans that are looked at for two stretches. -/
def mostSpans : Nat := 200000

/-- Two places at which discs of the radius `r` about two stretches meet, or come too close to tell, and a radius at which they do, if there are any. -/
def Between.crossing (b : Between) (l : Array Stretch) (r : Float) : Option (Pt × Pt × Float) := Id.run do
  let mut left : List (Span × Span) := [(.make b.i l[b.i]! 0 1, .make b.j l[b.j]! 0 1)]
  for _ in [0:mostSpans] do
    match left with
    | [] => return none
    | (x, y) :: rest =>
      left := rest
      if (y.mid - x.mid).len > x.half + y.half + 2 * r || b.near x y || x.clear y r then continue
      let at_ := meeting x.mid x.way y.mid y.way
      if x.half ≤ finest * r && y.half ≤ finest * r then return some (x.mid, y.mid, min r at_)
      if at_ ≤ r && !b.near { x with lo := (x.lo + x.hi) / 2, hi := (x.lo + x.hi) / 2 } { y with lo := (y.lo + y.hi) / 2, hi := (y.lo + y.hi) / 2 } then
        return some (x.mid, y.mid, at_)
      let parts := if x.half ≥ y.half then x.halves.map (·, y) else y.halves.map (x, ·)
      -- The nearer half comes first.
      left := (match parts with
        | [p, q] => if (p.1.mid - p.2.mid).len ≤ (q.1.mid - q.2.mid).len then [p, q] else [q, p]
        | l => l) ++ left
  match left with
  | (x, y) :: _ => return some (x.mid, y.mid, r)
  | [] => return none

/-- The pairs of stretches with discs of the radius `r` that meet, each with two places and a radius at which they do. -/
def crossings (l : Array Stretch) (pairs : Array Between) (r : Float) : Array (Between × Pt × Pt × Float) :=
  let each := 1 + pairs.size / 64
  let found := (Array.range 64).map fun k => Task.spawn fun _ =>
    (pairs.extract (k * each) ((k + 1) * each)).filterMap fun b => (b.crossing l r).map (b, ·)
  found.flatMap Task.get

/-- The tightest bend of a path and where it is. -/
def tightest (l : Array Stretch) : Float × Pt :=
  (l.filterMap (·.tightest)).foldl (fun (m : Float × Pt) x => if x.1 < m.1 then x else m) (1 / 0, ⟨0, 0, 0⟩)

/-- Two places at which a pipe of the radius `r` meets itself, though its path bends less tightly than that. -/
def crossing (l : Array Stretch) (closed : Bool) (r : Float) : Option (Pt × Pt) :=
  let l := evened l
  (crossings l (pairsOf l closed) r)[0]?.map fun (_, p, q, _) => (p, q)

/-- Whether a pipe of the radius `r` can be made about a path. -/
def hasRoom (l : Array Stretch) (closed : Bool) (r : Float) : Bool := r < (tightest l).1 && (crossing l closed r).isNone

/-- About the largest radius up to `r` for which a pipe does not cross itself, by halving. It is 0 where there is none. -/
def roomFor (l : Array Stretch) (closed : Bool) (r : Float) : Float := Id.run do
  let l := evened l
  let mut pairs := pairsOf l closed
  let mut hi := min r (tightest l).1; let mut lo := 0.0
  let mut next := hi * (1 - finest)
  for _ in [0:60] do
    let found := crossings l pairs next
    if found.isEmpty then lo := next else
      -- Two stretches whose discs do not meet at one radius do not at a smaller one.
      pairs := found.map (·.1)
      hi := found.foldl (fun m x => min m x.2.2.2) next
    if hi - lo ≤ finest * hi || hi ≤ finest * finest * r then return lo
    next := if lo == 0 then hi / 2 else (lo + hi) / 2
  return lo

/-- Refuses a pipe of the radius `radius` that crosses itself: where the path bends more tightly than that, or where two of the discs that it is
made of meet. The sentence names a radius only where a pipe just below it was found not to. -/
def checkRoom (path : Path) (l : Array Stretch) (closed : Bool) (radius wall : Surd) : Res Unit := do
  let r := radius.float
  let (least, where_) := tightest l
  let found := if least ≤ r then none else crossing l closed r
  if least > r && found.isNone then return
  let room := roomFor l closed r
  -- The number told is rounded up where that is within what the radius is known to, so that a limit of 5 is told as 5.
  let named := [rounded room true, rounded room].find? fun (q : Rat) =>
    let q := Rat.float q; q > 0 && q ≤ room * (1 + 4 * finest) && hasRoom l closed (q * (1 - 10 * finest))
  let fits := match named with
    | some q => s!"A pipe of a radius below {Iv.decimalOf q (digits (Rat.float q))} fits" ++
      if q ≤ floatRat wall.float then ", with a thinner wall" else ""
    | none => "The path comes so close to itself that a pipe of no radius fits"
  let bigger := match path with
    | .bent points _ =>
      let b := rounded r true
      match (Path.bent points (Surd.ofRat (b * 1001 / 1000))).stretches with
      | .ok (l, closed) => if hasRoom l closed r then s!", or bends of a radius above {Iv.decimalOf b (digits r)}" else ""
      | .error _ => ""
    | _ => ""
  match found with
  | some (p, q) => refuse .invalid s!"a pipe of radius {said r} on a path that comes too close to itself at {saidAt p} and {saidAt q}: \
      it would cross itself there. {fits}" [.number radius]
  | none => refuse .invalid s!"a pipe of radius {said r} on a path that bends with the radius {said least} at {saidAt where_}: it would cross \
      itself there. {fits}{bigger}" [.number radius]

end LeanKernel.Approx
