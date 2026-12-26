import LeanKernel.Measure
import LeanKernel.Extent
import LeanKernel.Upon
import LeanKernel.LoftUpon

/-!
# Checking a STEP file against its solid

In this file we read the text of a STEP file back and compare what it says with the solid that it was written for. The
reader shares nothing with the writer but the format. It takes every entity of the text, or says that it does not. The
writer hands over a `Ledger`, which says which edge of the solid each `EDGE_CURVE` stands for, and which surface each
`ADVANCED_FACE`.

Every number is taken as written, and every distance is bounded by enclosures over pieces of a curve or a surface from end to end
(`Patch.lies`), not at sample points. For a file in which nothing is left open,

* every edge is used by the faces that the solid's edge bounds, and in the same directions, every loop closes, and every
  shell uses each of its edges once each way;
* every edge's curve, from its start to its end, is within the file's accuracy of the surfaces of the solid that it lies between,
  and goes from its one vertex to its other once, without turning back by more than that, through the middle of the solid's edge;
* every surface, as far as it is written or as the solid reaches, is within that accuracy of the solid's surface, and faces
  out of the solid. Of a surface that is turned from a curve across its axis, this is so for the sheet of the one side;
* every surface that is written only so far reaches past the loops of its face, and covers it once (`LeanKernel.Extent`);
* a seam, which is an edge of the file that the solid does not have, is where the surface as written is cut open;
* the loops of each face are the whole boundary of one region of its surface, each shell is in one piece, and each hollow is in
  the innermost body around it;
* the header, the units and the stated accuracy are the text that `Reread.wrapped` has for them.

What contradicts this for certain is refused, as a file of another solid. What is neither shown nor contradicted is listed.

## Main definitions

* `Reread.Text`: the entities of a file.
* `Reread.Track`, `Reread.Skin`: a curve and a surface as they are written.
* `Reread.Ledger`: what each edge and face of a file stands for.
* `Reread.check`: the check of a file's entities.
* `Reread.fits`: the check that a file fits together, for a body whose surfaces have no equations.
* `Reread.lofted`: the check that a file is that of a loft.
* `Reread.wrapped`: the check of the lines before and after them.

## Tags

STEP, ISO 10303-21, parser, verification, export
-/

namespace LeanKernel.Reread
open LeanKernel Extent

/-! ### The text -/

/-- An argument of an entity. -/
inductive Arg where
  | ref (n : Nat)
  | int (n : Int)
  | real (q : Rat)
  | word (s : String)
  | text (s : String)
  | none
  | derived
  | list (l : List Arg)
  | made (name : String) (l : List Arg)
deriving Inhabited

/-- An entity: its name and its arguments, or several of them for one that is of several types at once. -/
abbrev Entity := List (String × List Arg)

private def nat (l : List Char) : Option (Nat × List Char) :=
  let d := l.takeWhile Char.isDigit
  if d.isEmpty then none else some (d.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0, l.dropWhile Char.isDigit)

/-- A number has a point if it is real, and digits before it. An exponent is one of the numbers that `Step.digits` writes, well
within four digits, so a longer one is no number, and none makes one of a size that would stop the check. -/
private def number (l : List Char) : Option (Arg × List Char) := do
  let (neg, l) := match l with | '-' :: l => (true, l) | l => (false, l)
  let sign : Int := if neg then -1 else 1
  let (n, l) ← nat l
  let '.' :: l := l | return (.int (sign * n), l)
  let (k, places, l) := match nat l with
    | some (k, r) => (k, l.length - r.length, r)
    | none => (0, 0, l)
  let q := mkRat (sign * (n * 10 ^ places + k)) (10 ^ places)
  let 'E' :: l := l | return (.real q, l)
  let (down, l) := match l with | '-' :: l => (true, l) | l => (false, l)
  let (e, r) ← nat l
  guard (l.length - r.length < 4)
  return (.real (if down then q / (10 ^ e : Nat) else q * (10 ^ e : Nat)), r)

private def quoted : List Char → List Char → Option (String × List Char)
  | '\'' :: '\'' :: l, s => quoted l ('\'' :: s)
  | '\'' :: l, s => some (String.ofList s.reverse, l)
  | c :: l, s => quoted l (c :: s)
  | [], _ => none

private def isName (c : Char) : Bool := c.isUpper || c.isDigit || c = '_'

mutual
/-- One argument, for a text of at most `n` characters. -/
private def arg : Nat → List Char → Option (Arg × List Char)
  | 0, _ => none
  | n + 1, l => match l with
    | '#' :: l => (nat l).map fun (n, l) => (.ref n, l)
    | '\'' :: l => (quoted l []).map fun (s, l) => (.text s, l)
    | '$' :: l => some (.none, l)
    | '*' :: l => some (.derived, l)
    | '.' :: l =>
      match l.dropWhile isName with
      | '.' :: r => some (.word (String.ofList (l.takeWhile isName)), r)
      | _ => none
    | '(' :: l => (args n l).map fun (a, l) => (.list a, l)
    | c :: _ =>
      if c.isUpper then match l.dropWhile isName with
        | '(' :: r => (args n r).map fun (a, r) => (.made (String.ofList (l.takeWhile isName)) a, r)
        | _ => none
      else number l
    | [] => none
/-- The arguments up to the closing bracket. -/
private def args : Nat → List Char → Option (List Arg × List Char)
  | 0, _ => none
  | n + 1, l => match l with
    | ')' :: l => some ([], l)
    | l => do
      let (a, l) ← arg n l
      match l with
      | ')' :: l => return ([a], l)
      | ',' :: l =>
        -- After a comma comes another argument.
        guard (l.head? != some ')')
        let (b, l) ← args n l
        return (a :: b, l)
      | _ => none
end

/-- The types of an entity that is of several at once, up to the closing bracket. -/
private def types : Nat → List Char → Option (Entity × List Char)
  | 0, _ => none
  | n + 1, l => match l with
    | ')' :: l => some ([], l)
    | l => do
      let (.made name a, l) ← arg l.length l | none
      let (more, l) ← types n l
      return ((name, a) :: more, l)

/-- The entity numbered `n`, as a line of the file has it. -/
private def entity (n : Nat) (line : String) : Option Entity := do
  let '#' :: l := line.toList | none
  let (m, l) ← nat l
  guard (m = n)
  let '=' :: l := l | none
  match l with
  | '(' :: l =>
    let (e, [';']) ← types l.length l | none
    return e
  | l =>
    let (.made name a, [';']) ← arg (l.length + 1) l | none
    return [(name, a)]

private partial def refsIn : Arg → List Nat
  | .ref n => [n]
  | .list l | .made _ l => l.flatMap refsIn
  | _ => []

/-- The entities of a file, of which the first has the number `first`. -/
structure Text where
  first : Nat
  all : Array Entity
  /-- Whether its numbers are written to 17 places, and not to 13 decimals (`Net.dec`). -/
  exact : Bool := true

/-- `Text.read first s` reads the lines of `s`, one entity on each, numbered from `first`, or gives the number of the first one that
is not read. An entity refers only to those before it, as the writer has it, so that no reference is left open or goes round. -/
def Text.read (first : Nat) (s : String) : Except Nat Text := do
  let lines := s.splitOn "\n"
  let lines := if lines.getLast? == some "" then lines.dropLast else lines
  let all ← lines.zipIdx.mapM fun (l, i) => match entity (first + i) l with
    | some e => if e.all fun (_, a) => a.all fun x => (refsIn x).all fun k => 0 < k && k < first + i then .ok e else .error (first + i)
    | none => .error (first + i)
  return { first, all := all.toArray }

def Text.get (t : Text) (n : Nat) : Option Entity := if n < t.first then none else t.all[n - t.first]?
/-- The arguments of the entity `n`, if it has the one type `name`, after its label. -/
def Text.of (t : Text) (name : String) (n : Nat) : Option (List Arg) := do
  let [(m, .text _ :: l)] ← t.get n | none
  if m = name then some l else none
/-- The numbers of the entities of the type `name`. -/
def Text.named (t : Text) (name : String) : List Nat :=
  (List.range t.all.size).filterMap fun i => match t.all[i]? with | some [(m, _)] => if m = name then some (t.first + i) else none | _ => none

/-! ### Points, curves and surfaces as they are written -/

private def reals (l : List Arg) : Option (List Rat) := l.mapM fun | .real q => some q | _ => none
private def nats (l : List Arg) : Option (List Nat) := l.mapM fun | .int n => if n < 0 then none else some n.toNat | _ => none
private def refsOf (l : List Arg) : Option (List Nat) := l.mapM fun | .ref n => some n | _ => none
private def lists (l : List Arg) : Option (List (List Arg)) := l.mapM fun | .list l => some l | _ => none

def Text.point (t : Text) (n : Nat) : Option (V3 Rat) := do
  let [.list l] ← t.of "CARTESIAN_POINT" n | none
  let [x, y, z] ← reals l | none
  return ⟨x, y, z⟩

/-- How far from 1 the squared length of a direction may be that is written to 17 places, and how far from 0 the product of
two that are perpendicular. -/
private def rounded : Rat := mkRat 1 (10 ^ 16)

/-- How far from 1 the squared length of a direction may be that is written to 13 decimals. Each is off by up to half of the last one, so
that the length is by `√3 / 2` of it, and the square by twice that. -/
private def coarse : Rat := mkRat 2 (10 ^ 13)

def Text.direction (t : Text) (n : Nat) : Option (V3 Rat) := do
  let [.list l] ← t.of "DIRECTION" n | none
  let [x, y, z] ← reals l | none
  guard ((x * x + y * y + z * z - 1).abs ≤ if t.exact then rounded else coarse)
  return ⟨x, y, z⟩

/-- An axis placement: its origin and its three axes. -/
def Text.frame (t : Text) (n : Nat) : Option (V3 Iv × V3 Iv × V3 Iv × V3 Iv) := do
  let [.ref o, .ref z, .ref x] ← t.of "AXIS2_PLACEMENT_3D" n | none
  let (o, z, x) := (V3.iv (← t.point o), V3.iv (← t.direction z), V3.iv (← t.direction x))
  let square := fun (d : Rat) => decide ((z.dot x).hi ≤ d) && decide (-d ≤ (z.dot x).lo)
  if t.exact then
    guard (square rounded)
    return (o, x, z.cross x, z)
  -- Who reads them makes them of length one and square to each other, as long as they are not nearly parallel.
  guard (square (1 / 2))
  let one := fun (v : V3 Iv) => v.smul (Iv.over v.long)
  let z := one z
  let x := one (x - z.smul (z.dot x))
  return (o, x, z.cross x, z)

/-- `turned q` encloses the cosine and the sine of an angle `q` between 0 and 7, more than a full turn. We halve it six times, sum
the series, which then gains more than six bits with each term, and double it again. -/
private def turned (q : Rat) : Option (Iv × Iv) := do
  guard (0 ≤ q && q ≤ 7)
  let b := Fine.bits
  let x := q / 64
  let terms := b / 6
  let (c, s, p) := (List.range terms).foldl (init := ((⟨0, 0⟩ : Iv), (⟨0, 0⟩ : Iv), Iv.ofRat 1)) fun (c, s, p) i =>
    let next : Iv := let y := p.mul (.ofRat x) b; ⟨Iv.down (y.lo / (i + 1 : Nat)) b, Iv.up (y.hi / (i + 1 : Nat)) b⟩
    let p' := if i % 4 < 2 then p else -p
    if i % 2 = 0 then (c + p', s, next) else (c, s + p', next)
  -- The terms fall by more than half each, so the rest is less than twice the next one.
  let rest : Iv := ⟨-2 * p.hi, 2 * p.hi⟩
  return (List.range 6).foldl (init := (c + rest, s + rest)) fun (c, s) _ => (.ofRat 1 - (s.mul s b) * .ofRat 2, (c.mul s b) * .ofRat 2)

/-- A curve as it is written. -/
inductive Track where
  /-- The line `p + t v`, for `t` from `lo` on if that is given. -/
  | line (p v : V3 Iv) (lo : Option Rat)
  /-- `o + cos θ a + sin θ b`, once round, or from 0 to the angle with the cosine and sine `to`. -/
  | round (o a b : V3 Iv) (to : Option (Iv × Iv))
  /-- `o + t² a + 2 t b`. -/
  | bowl (o a b : V3 Iv)
  /-- `o + cosh t a + sinh t b`. -/
  | branch (o a b : V3 Iv)
  | pieces (l : List Patch)

/-- The quarter of a turn in which the direction `(c, s)` is, and the tangent of half the angle from its start. -/
private def quarter (c s : Rat) : Nat × Rat :=
  let (k, c, s) : Nat × Rat × Rat :=
    if c > 0 && s ≥ 0 then (0, c, s) else if c ≤ 0 && s > 0 then (1, s, -c) else if c < 0 && s ≤ 0 then (2, -c, -s) else (3, -s, c)
  let r := Iv.sqrtHi (c * c + s * s) Fine.bits
  (k, if c + r ≤ 0 then 0 else min 1 (Iv.down (s / (c + r)) Fine.bits))

/-- The arc `o + cos θ a + sin θ b` from one place to another, each a quarter and the tangent of half an angle in it. It goes once
round where they are the same. In a quarter the arc is `((1 - t²) a + 2 t b) / (1 + t²)` for the axes of that quarter. -/
private def arc (o a b : V3 Iv) (from_ to : Nat × Rat) : List Patch :=
  let one := fun ((k, x, y) : Nat × Rat × Rat) =>
    let neg := fun (v : V3 Iv) => (⟨-v.x, -v.y, -v.z⟩ : V3 Iv)
    let (a, b) := match k % 4 with | 0 => (a, b) | 1 => (b, neg a) | 2 => (neg a, neg b) | _ => (neg b, a)
    Patch.curve <| [(x, x), (x, y), (y, y)].map fun (x, y) =>
      let w := 1 + x * y
      let p := o.smul (.ofRat w) + a.smul (.ofRat (1 - x * y)) + b.smul (.ofRat (x + y))
      ⟨.ofIv p.x, .ofIv p.y, .ofIv p.z, .ofRat w⟩
  let l := if from_.1 = to.1 && from_.2 < to.2 then [(from_.1, from_.2, to.2)] else
    (from_.1, from_.2, 1) :: (List.range ((to.1 + 3 - from_.1) % 4)).map (fun i => (from_.1 + 1 + i, 0, 1)) ++ [(to.1, 0, to.2)]
  (l.filter fun (_, x, y) => x < y).map one

/-- A Bézier piece with polynomials for coordinates. -/
private def plainPiece (l : List (V3 Iv)) : Patch := .curve (l.map (Pole.of ·))

/-- The pieces of a curve, as far as `far` from its origin at least. -/
def Track.patches (far : Rat) : Track → List Patch
  | .line p v lo => [plainPiece [p + v.smul (.ofRat (lo.getD (-far))), p + v.smul (.ofRat far)]]
  | .round o a b none => arc o a b (0, 0) (0, 0)
  | .round o a b (some (c, s)) => arc o a b (0, 0) (quarter c.mid s.mid)
  | .bowl o a b =>
    -- It is this far off along its axis or across it, whichever is first.
    let t := min (far / b.long.lo) (Iv.sqrtHi (far / a.long.lo))
    [plainPiece [o + a.smul (.ofRat (t * t)) - b.smul (.ofRat (2 * t)), o - a.smul (.ofRat (t * t)), o + a.smul (.ofRat (t * t)) + b.smul (.ofRat (2 * t))]]
  | .branch o a b =>
    let c := max 2 (min (far / a.long.lo) (1 + far / b.long.lo))
    -- `cosh` is `(1 + t²) / (1 - t²)` and `sinh` is `2 t / (1 - t²)`.
    let t := Iv.up (Iv.sqrtHi ((c - 1) / (c + 1)))
    let one := fun (x y : Rat) =>
      let w := 1 - x * y
      let p := o.smul (.ofRat w) + a.smul (.ofRat (1 + x * y)) + b.smul (.ofRat (x + y))
      (⟨.ofIv p.x, .ofIv p.y, .ofIv p.z, .ofRat w⟩ : Pole)
    [.curve [one (-t) (-t), one (-t) t, one t t]]
  | .pieces l => l

/-- What control points are made of: numbers, and rows of them. -/
private class Mix (α : Type) where
  mix : Rat → α → α → α
private instance : Mix (V3 Rat × Rat) where
  mix t a b := if t = 0 then a else if t = 1 then b else
    let on := fun (x y : Rat) => x + t * (y - x)
    (⟨on a.1.x b.1.x, on a.1.y b.1.y, on a.1.z b.1.z⟩, on a.2 b.2)
private instance {α : Type} [Mix α] : Mix (List α) := ⟨fun t => List.zipWith (Mix.mix t)⟩

/-- The Bézier control points of the pieces of a spline, by **blossoming**: the `i`th of a piece is the value of its polar form with
the piece's end in `i` of its arguments and the start in the others, which **de Boor's algorithm** computes. It is `none` for
knots that do not go up, or are not as many as the degree and the control points ask for. -/
private def pieces {α : Type} [Inhabited α] [Mix α] (d : Nat) (l : List α) (times : List Nat) (knots : List Rat) : Option (List (List α)) := do
  guard (d > 0 && times.length = knots.length && knots.length ≥ 2 && times.all fun m => 0 < m && m ≤ d + 1)
  guard ((knots.zip (knots.drop 1)).all fun (x, y) => x < y)
  guard (times.head? = some (d + 1) && times.getLast? = some (d + 1) && times.sum = l.length + d + 1)
  let u := ((times.zip knots).flatMap fun (m, x) => List.replicate m x).toArray
  let p := l.toArray
  return (List.range (u.size - 1)).filterMap fun j =>
    let (a, b) := (u[j]!, u[j + 1]!)
    if !(a < b) then none else some <| (List.range (d + 1)).map fun i =>
      let start := (List.range (d + 1)).map fun k => p[j - d + k]!
      ((List.range d).foldl (init := start) fun (row : List α) r =>
        let x := if r < i then b else a
        -- After `r` steps the row has the points `r` to `d`.
        ((row.zip (row.drop 1)).zipIdx).map fun ((s, t), k) =>
          let i := r + 1 + k
          let lo := u[j - d + i]!; let hi := u[j + i - r]!
          Mix.mix ((x - lo) / (hi - lo)) s t).headD default

private def weighed (p : V3 Rat) (w : Rat) : V3 Rat × Rat := (⟨p.x * w, p.y * w, p.z * w⟩, w)
private def pole (p : V3 Rat × Rat) : Pole := ⟨.ofRat p.1.x, .ofRat p.1.y, .ofRat p.1.z, .ofRat p.2⟩
private def sound (l : List Patch) : Option (List Patch) := if !l.isEmpty && l.all Patch.sound then some l else none

private def curveOf (t : Text) (d : Nat) (points : List Arg) (weights : Option (List Arg)) (times knots : List Arg) : Option Track := do
  let points ← (← refsOf points).mapM t.point
  let weights ← match weights with | some w => reals w | none => some (points.map fun _ => 1)
  guard (weights.length = points.length)
  let l ← pieces d (List.zipWith weighed points weights) (← nats times) (← reals knots)
  return .pieces (← sound (l.map fun l => .curve (l.map pole)))

private def scale (a : V3 Iv) (r : Rat) : V3 Iv := a.smul (.ofRat r)

/-- The curve that is written as the entity `n`. -/
def Text.curve (t : Text) (n : Nat) : Option Track := do
  match ← t.get n with
  | [("LINE", [.text _, .ref p, .ref v])] =>
    let [.ref d, .real 1] ← t.of "VECTOR" v | none
    return .line (.iv (← t.point p)) (.iv (← t.direction d)) none
  | [("CIRCLE", [.text _, .ref f, .real r])] => do
    let (o, x, y, _) ← t.frame f
    guard (r > 0)
    return .round o (scale x r) (scale y r) none
  | [("ELLIPSE", [.text _, .ref f, .real r, .real s])] => do
    let (o, x, y, _) ← t.frame f
    guard (r > 0 && s > 0)
    return .round o (scale x r) (scale y s) none
  | [("HYPERBOLA", [.text _, .ref f, .real r, .real s])] => do
    let (o, x, y, _) ← t.frame f
    guard (r > 0 && s > 0)
    return .branch o (scale x r) (scale y s)
  | [("PARABOLA", [.text _, .ref f, .real r])] => do
    let (o, x, y, _) ← t.frame f
    guard (r > 0)
    return .bowl o (scale x r) (scale y r)
  | [("TRIMMED_CURVE", [.text _, .ref c, .list [.made "PARAMETER_VALUE" [.real 0]], .list [.made "PARAMETER_VALUE" [.real q]], .word "T", .word "PARAMETER"])] => do
    let [.ref f, .real r] ← t.of "CIRCLE" c | none
    let (o, x, y, _) ← t.frame f
    -- Less than once round, which the place where it ends does not tell.
    guard (r > 0 && q < (Iv.pi * .ofRat 2).lo)
    return .round o (scale x r) (scale y r) (some (← turned q))
  | [("B_SPLINE_CURVE_WITH_KNOTS", [.text _, .int d, .list l, .word "UNSPECIFIED", .word "F", .word "F", .list m, .list k, .word "UNSPECIFIED"])] =>
    curveOf t d.toNat l none m k
  | [("BOUNDED_CURVE", []), ("B_SPLINE_CURVE", [.int d, .list l, .word "UNSPECIFIED", .word "F", .word "F"]),
      ("B_SPLINE_CURVE_WITH_KNOTS", [.list m, .list k, .word "UNSPECIFIED"]), ("CURVE", []), ("GEOMETRIC_REPRESENTATION_ITEM", []),
      ("RATIONAL_B_SPLINE_CURVE", [.list w]), ("REPRESENTATION_ITEM", [.text _])] =>
    curveOf t d.toNat l (some w) m k
  | _ => none

/-- A surface as it is written. -/
inductive Skin where
  /-- A curve moved along the direction `v`. -/
  | drawn (g : Track) (v : V3 Iv)
  /-- A curve revolved about the line through `o` along `z`. -/
  | turned (g : Track) (o z : V3 Iv)
  | net (l : Extent.Net)

private def netOf (t : Text) (du dv : Nat) (points : List Arg) (weights : Option (List Arg)) (mu mv ku kv : List Arg) : Option Skin := do
  let points ← (← lists points).mapM fun r => do (← refsOf r).mapM t.point
  let weights ← match weights with
    | some w => do (← lists w).mapM reals
    | none => some (points.map (·.map fun _ => 1))
  guard (weights.map (·.length) = points.map (·.length))
  let net := List.zipWith (List.zipWith weighed) points weights
  guard (net.all fun r => r.length = (net.headD []).length)
  let rows ← pieces du net (← nats mu) (← reals ku)
  let all ← rows.mapM fun piece => do
    -- Each row of the piece falls into the same pieces along the other parameter.
    let cut ← piece.mapM fun r => do pieces dv r (← nats mv) (← reals kv)
    return (List.range ((cut.headD []).length)).map fun k => (⟨cut.map fun r => (r.getD k []).map pole⟩ : Patch)
  let _ ← sound all.flatten
  return .net all

/-- The surface that is written as the entity `n`, and whether it is a plane. -/
def Text.skin (t : Text) (n : Nat) : Option Skin := do
  match ← t.get n with
  | [("PLANE", [.text _, .ref f])] => do let (o, x, y, _) ← t.frame f; return .drawn (.line o x none) y
  | [("SPHERICAL_SURFACE", [.text _, .ref f, .real r])] => do
    let (o, x, _, z) ← t.frame f
    guard (r > 0)
    return .turned (.round o (scale x r) (scale z r) none) o z
  | [("CYLINDRICAL_SURFACE", [.text _, .ref f, .real r])] => do
    let (o, x, _, z) ← t.frame f
    guard (r > 0)
    return .turned (.line (o + scale x r) z none) o z
  | [("CONICAL_SURFACE", [.text _, .ref f, .real r, .real a])] => do
    let (o, x, _, z) ← t.frame f
    let (c, s) ← turned a
    guard (r ≥ 0 && c.lo > 0 && s.lo > 0)
    -- A line from its apex on.
    let k := s.mul (Iv.over c) Fine.bits
    return .turned (.line (o + scale x r) (z + x.smul k) (some (-(r / k.mid)))) o z
  | [("TOROIDAL_SURFACE", [.text _, .ref f, .real R, .real r])] => do
    let (o, x, _, z) ← t.frame f
    guard (0 < r && r < R)
    return .turned (.round (o + scale x R) (scale x r) (scale z r) none) o z
  | [("DEGENERATE_TOROIDAL_SURFACE", [.text _, .ref f, .real R, .real r, .word "T"])] => do
    let (o, x, _, z) ← t.frame f
    guard (0 < r && r = R)
    return .turned (.round (o + scale x R) (scale x r) (scale z r) none) o z
  | [("SURFACE_OF_REVOLUTION", [.text _, .ref c, .ref a])] => do
    let [.ref o, .ref z] ← t.of "AXIS1_PLACEMENT" a | none
    return .turned (← t.curve c) (.iv (← t.point o)) (.iv (← t.direction z))
  | [("SURFACE_OF_LINEAR_EXTRUSION", [.text _, .ref c, .ref v])] => do
    let [.ref d, .real 1] ← t.of "VECTOR" v | none
    return .drawn (← t.curve c) (.iv (← t.direction d))
  | [("B_SPLINE_SURFACE_WITH_KNOTS", [.text _, .int du, .int dv, .list l, .word "UNSPECIFIED", .word "F", .word "F", .word "F",
      .list mu, .list mv, .list ku, .list kv, .word "UNSPECIFIED"])] => netOf t du.toNat dv.toNat l none mu mv ku kv
  | [("BOUNDED_SURFACE", []), ("B_SPLINE_SURFACE", [.int du, .int dv, .list l, .word "UNSPECIFIED", .word "F", .word "F", .word "F"]),
      ("B_SPLINE_SURFACE_WITH_KNOTS", [.list mu, .list mv, .list ku, .list kv, .word "UNSPECIFIED"]), ("GEOMETRIC_REPRESENTATION_ITEM", []),
      ("RATIONAL_B_SPLINE_SURFACE", [.list w]), ("REPRESENTATION_ITEM", [.text _]), ("SURFACE", [])] =>
    netOf t du.toNat dv.toNat l (some w) mu mv ku kv
  | _ => none

/-! ### Against the solid -/

/-- What the edges and faces of a file stand for, where they are written for a body whose surfaces have no equations (`Net`). -/
structure Sewn where
  /-- The faces of the file, each with the numbers of the body's faces that it stands for. -/
  faces : List (Nat × List Nat) := []
  /-- The edges of the file, each with the pieces that it stands for, one after the other: the number of each, whether it runs the
  other way, and a point near its middle. -/
  edges : List (Nat × List (Nat × Bool × V3 Rat)) := []
  /-- The faces of the body along each piece, and whether it runs forward round them. -/
  uses : List (Nat × Nat × Bool) := []

/-- What the edges and faces of a file stand for. -/
structure Ledger where
  /-- The edges, each with the surfaces of the faces it bounds, whether each face points out of that surface, and whether the edge
  runs forward round it. -/
  edges : List (Nat × Edge × List (Surf × Bool × Bool)) := []
  /-- The faces, each with its surface and whether it points out of it. A face that is written as several has none. -/
  faces : List (Nat × Option (Surf × Bool)) := []
  /-- The faces of each solid. -/
  solids : List (List Nat) := []
  /-- What they stand for in a body whose surfaces have no equations. -/
  sewn : Option Sewn := none
  /-- The loft that they stand for, where the body is one. -/
  loft : Option Loft := none

/-- What a check that contradicts nothing leaves: the accuracy it was made to, as the power of ten that it is the reciprocal of, and
what it did not show. -/
structure Verdict where
  places : Int
  left : List String
  /-- Whether `Reread.fits` has shown all that it is for. The surfaces are in `left` then, as it does not compare them. -/
  fitted : Bool := false
  /-- The work that was done to compare the curves and surfaces, in the units of `Patch.work`. -/
  work : Nat := 0

/-- What a check has left open so far, and the work that it may still do. -/
private structure Open where
  left : List String := []
  work : Nat

private abbrev C := StateT Open Res

/-- The work that a check may do. It takes some seconds, and what is not decided then is left open rather than have one wait. -/
def patience : Nat := 1000000

/-- With no work left, nothing is told but by the ends of the pieces, and that is all there is to say. -/
private def leave (why : String) : C Unit := modify fun s =>
  let why := if s.work = 0 then "what the limit of its work left" else why
  if s.left.contains why then s else { s with left := s.left ++ [why] }
private def differs {α : Type} (why : String) : C α := refuse .contradicted s!"the file written is not one of this solid: {why}"
/-- Takes what was decided: a contradiction is refused, and what is open is noted. -/
private def shown (told : Option Bool) (why : String) (left : String) : C Unit := match told with
  | some true => pure ()
  | some false => differs why
  | none => leave left

/-- Takes the work `k` from what is left, or all of it and `false` where that is less. -/
private def spend (k : Nat) : C Bool := do
  let work := (← get).work
  modify ({ · with work := work - k })
  return k ≤ work

/-- Whether pieces lie within `d` of a surface (`Patch.lies`). -/
private def lies (s : Surf) (d : Rat) (l : List Patch) : C (Option Bool) := do
  let (told, work) := Patch.lies s d (steps l) l (← get).work
  modify ({ · with work })
  return told

/-- `within x d` is whether a number in the enclosure `x` is at most `d`, where that is told. -/
private def within (x : Iv) (d : Rat) : Option Bool := if x.hi ≤ d then some true else if x.lo > d then some false else none

private def both (a b : Option Bool) : Option Bool := match a, b with
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- The surfaces across each other that an edge's curve lies on, for a line, a conic or another curve in a plane. What is within a
distance of both is within one and a half times that of the curve. -/
private def framed : Curve → List Surf
  | .line p v =>
    let e := vec 1 0 0; let f := vec 0 1 0
    let n := if v.parallel e then v.cross f else v.cross e
    [n, v.cross n].map fun n => .plane n (n.dot p)
  | .circle c a _ _ r2 => [.plane a (a.dot c), .sphere c r2]
  | .ellipse c u w => [flat c u w, .tube c u w]
  | .bow c u w false => [flat c u w, .trough c u w]
  | .cube c v w b => [flat c v w, .wall c v w b]
  | .beside c u w s => [flat c u w, .husk c u (vec 0 0 0) w false s]
  | _ => []
where flat (c u w : P3) : Surf := let n := u.cross w; .plane n (n.dot c)

/-- The part of a curve from the point `p` to the point `q`, once round where they are the same, and whether it goes that way. -/
private def Track.between (g : Track) (p q : V3 Rat) : Option (List Patch × Bool) :=
  let (p, q) := (V3.iv p, V3.iv q)
  match g with
  | .line o v none =>
    let at_ := fun (p : V3 Iv) => (v.dot (p - o)).mid / (v.dot v).mid
    let (x, y) := (at_ p, at_ q)
    some ([plainPiece [o + v.smul (.ofRat x), o + v.smul (.ofRat y)]], x < y)
  | .round o a b none =>
    let at_ := fun (p : V3 Iv) => quarter ((a.dot (p - o)).mid / (a.dot a).mid) ((b.dot (p - o)).mid / (b.dot b).mid)
    some (arc o a b (at_ p) (at_ q), true)
  | .pieces l => some (l, true)
  | _ => none

private def ends (l : List Patch) : V3 Iv × V3 Iv := ((l.headD default).first.place, (l.getLastD default).last.place)

/-- The axis about which a surface is round: a point of it and its direction, for the axis `(o, z)` that is asked about. -/
private def axisOf (o z : V3 Iv) : Surf → Option (V3 Iv × V3 Iv)
  | .plane n _ => some (o, V3.of n)
  | .sphere c _ => some (V3.of c, z)
  | .cyl c a _ | .cone c a _ | .torus c a .. | .quad c a .. | .spun c a _ | .lathe c a .. => some (V3.of c, V3.of a)
  | .husk c _ v w .. => if v.isZero then none else some (V3.of c, V3.of w)
  | _ => none

/-- An enclosure of the absolute value of a number in `x`. -/
private def size (x : Iv) : Iv := ⟨max 0 (max x.lo (-x.hi)), max x.hi (-x.lo)⟩

/-- How far the direction `v` is from one along which the surface `s` runs straight, as the sine of an angle. -/
private def tilt (v : V3 Iv) : Surf → Option Iv
  | .plane n _ => let n : V3 Iv := V3.of n; some (size (n.dot v) * Iv.over (n.long * v.long))
  | .cyl _ a _ => some (askew a)
  | .tube _ u w | .trough _ u w | .wall _ u w _ => some (askew (u.cross w))
  | .husk _ u o w .. => if o.isZero then some (askew (u.cross w)) else none
  | _ => none
where askew (a : P3) : Iv := let a : V3 Iv := V3.of a; (a.cross v).long * Iv.over (a.long * v.long)

/-- A point of the surface as written with a normal of it, on the side to which its parameters turn. -/
private def normals (g : Skin) (far : Rat) : List (V3 Rat × V3 Iv) :=
  let along := fun (l : List Patch) (across : V3 Iv → V3 Iv → V3 Iv) => l.flatMap fun p =>
    let q := p.halves.1
    let l := q.net.map fun r => (r.headD default).place
    match l.reverse with | y :: x :: _ => [(y.mid, across y (y - x))] | _ => []
  match g with
  | .drawn g v => along (g.patches far) fun _ d => d.cross v
  | .turned g o z => along (g.patches far) fun p d => (z.cross (p - o)).cross d
  | .net l => l.flatten.filterMap fun p =>
    -- We go to the middle along each parameter.
    let u := (Patch.cut (List.zipWith Pole.half) p.net).1
    let l := (u.map fun r => (Patch.cut Pole.half r).1.map Pole.place).reverse.map List.reverse
    match l with
    | (y :: x :: _) :: (w :: _) :: _ => some (y.mid, (y - w).cross (y - x))
    | _ => none

/-- Whether a surface as written, as far as `far` from its origin, is within `d` of `s`. -/
private def Skin.on (g : Skin) (s : Surf) (d far : Rat) : C (Option Bool) :=
  -- What a curve, its axis and that one's direction are each off adds up.
  let part := d / 8
  let lies := lies s part
  let reach := fun (l : List Patch) (o : V3 Iv) => l.foldl (fun m p => max m (p.box - o).long.hi) 0
  match g with
  | .net l => lies l.flatten
  | .drawn g v =>
    let l := g.patches far
    match tilt v s with
    | none => return none
    | some x => return both (within (x * .ofRat far) part) (← lies l)
  | .turned g o z =>
    let l := g.patches far
    match axisOf o z s with
    | none => return none
    | some (c, a) => do
      let sine := fun (v : V3 Iv) => (a.cross v).long * Iv.over a.long
      -- A curve that crosses the axis sweeps out two sheets. The solid's surface is one of them, and the face is on that one, since
      -- its edges are.
      let curve ← match ← lies l with
        | some true => pure (some true)
        | told => do
          let out := fun (p : V3 Iv) => let w := p - o; w - z.smul (z.dot w)
          let far := l.foldl (fun m p => let v := out p.first.place; if v.long.lo > m.long.lo then v else m) ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
          let on := fun (e : V3 Iv) => match Patch.beyond o e part (steps l) l with | [] => pure told | l => lies l
          let one ← on far
          if one = some true then pure one else
            let other ← on (⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ - far)
            pure (if other = some true then other else if one = some false && other = some false then some false else none)
      return both (both (within (sine (o - c)) part) (within (sine z * .ofRat (reach l o)) part)) curve

/-- The kind of a surface with its article. -/
private def named (s : Surf) : String := (if "aeiou".toList.contains (s.kind.toList.headD ' ') then "an " else "a ") ++ s.kind

/-- Whether a curve ends before it is off everything, and does not close either. -/
private def Track.ends : Track → Bool
  | .round _ _ _ to => to.isSome
  | .pieces _ => true
  | _ => false

/-- Whether a surface as written covers a face of `s` on the side `out` with these loops, as far as that is shown. -/
private def Skin.covers (g : Skin) (s : Surf) (out : Bool) (loops : List (List Patch)) (d far : Rat) : Bool :=
  match g with
  | .net l => l.covers s out loops
  | .drawn g v => (Sweep.along v).covers s (g.patches far) g.ends loops d far
  | .turned g o z => (Sweep.about o z).covers s (g.patches far) g.ends loops d far

/-- Whether the surface `s`, on the side `out`, has the normals `l`, of which the first that is told counts. -/
private def facing (s : Surf) (out : Bool) (l : List (V3 Rat × V3 Iv)) : Option Bool :=
  l.findSome? fun (p, n) =>
    let g : V3 Iv := V3.of (s.grad ⟨.ofRat p.x, .ofRat p.y, .ofRat p.z⟩)
    ((g.dot n).signOf).map fun k => (k > 0) == out

/-- The first power of ten, by its number of places, that is no smaller than `x`, and no smaller than what a file always states. -/
private def places (x : Rat) : Int :=
  let up := (List.range 400).find? fun k => x ≤ mkRat (10 ^ k) (10 ^ 7)
  7 - (up.getD 400 : Nat)

/-- The accuracy of a file is a hundred times what its splines are fitted to (`Step.fitTol`), and not less than 10⁻⁷, for a solid
that reaches `size` from the origin. -/
def accuracy (size : Rat) : Int := places (size * mkRat 1 (10 ^ 9))

private def bool : Arg → Option Bool | .word "T" => some true | .word "F" => some false | _ => none

/-- A face as it is written: its surface's entity, whether its surface faces out, its loops, and the points that are loops. Each of these is an
empty one of the loops, too. -/
private structure Read where
  number : Nat
  skin : Nat
  sense : Bool
  loops : List (List (Nat × Bool))
  points : List (V3 Rat)

private def face (t : Text) (n : Nat) : Option Read := do
  let [.list bounds, .ref s, sense] ← t.of "ADVANCED_FACE" n | none
  let bound := fun (b : Nat) => (do
    let [.ref l, .word "T"] ← (t.of "FACE_OUTER_BOUND" b).or (t.of "FACE_BOUND" b) | none
    return l : Option Nat)
  let all ← (← refsOf bounds).mapM bound
  let loops ← all.mapM fun l => do
    if (t.of "VERTEX_LOOP" l).isSome then return []
    let [.list l] ← t.of "EDGE_LOOP" l | none
    (← refsOf l).mapM fun e => do
      let [.derived, .derived, .ref e, fwd] ← t.of "ORIENTED_EDGE" e | none
      return (e, ← bool fwd)
  let points ← (all.filterMap (t.of "VERTEX_LOOP")).mapM fun l => do
    let [.ref v] := l | none
    let [.ref p] ← t.of "VERTEX_POINT" v | none
    t.point p
  return ⟨n, s, ← bool sense, loops, points⟩

/-- The ends of an edge, as vertices, and its curve. -/
private def edge (t : Text) (n : Nat) : Option (Nat × Nat × Nat) := do
  let [.ref a, .ref b, .ref c, .word "T"] ← t.of "EDGE_CURVE" n | none
  return (a, b, c)

private def vertex (t : Text) (n : Nat) : Option (V3 Rat) := do
  let [.ref p] ← t.of "VERTEX_POINT" n | none
  t.point p

/-- Whether no direction has another length than one, no two axes of a placement are aslant, and no spline's knots go back. Such an
entity means nothing. -/
private def meant (t : Text) : C Unit := do
  for (e, i) in t.all.toList.zipIdx do
    let n := t.first + i
    match e with
    | [("DIRECTION", _)] => if (t.direction n).isNone then differs "a direction whose length is not one"
    | [("AXIS2_PLACEMENT_3D", _)] => if (t.frame n).isNone then differs "axes that are not square to each other"
    | _ =>
      for (name, l) in e do
        if ["B_SPLINE_CURVE_WITH_KNOTS", "B_SPLINE_SURFACE_WITH_KNOTS"].contains name then
          for a in l do
            if let .list l := a then if let some k := reals l then
              if (k.zip (k.drop 1)).any fun (x, y) => y ≤ x then differs "the knots of a spline that go back"

/-- The names of the entities that name the part, in their order, after those of its solids. -/
private def frameNames : List String := ["ADVANCED_BREP_SHAPE_REPRESENTATION", "PRODUCT", "PRODUCT_RELATED_PRODUCT_CATEGORY",
  "PRODUCT_DEFINITION_FORMATION", "PRODUCT_DEFINITION", "PRODUCT_DEFINITION_SHAPE", "SHAPE_DEFINITION_REPRESENTATION"]

/-- Whether the last entities make the solids one part, in the axes of space. Entities before the first of the file are its
header's, of which #3 is the context of a product, #4 that of a definition and #9 the one with the units. -/
private def onePart (t : Text) : Bool :=
  let n := t.first + t.all.size
  n ≥ t.first + 7 && (frameNames.zipIdx.all fun (name, i) => t.named name = [n - 7 + i]) &&
  let args := fun (i : Nat) => (((t.get (n - 7 + i)).bind List.head?).map (·.2) : Option (List Arg))
  match args 0, args 1, args 2, args 3, args 4, args 5, args 6 with
  | some [.text _, .list (.ref axes :: _), .ref 9], some [.text _, .text _, .text _, .list [.ref 3]], some [.text _, .none, .list [.ref a]],
      some [.text _, .text _, .ref b], some [.text _, .text _, .ref c, .ref 4], some [.text _, .text _, .ref d], some [.ref e, .ref f] =>
    [a, b, c, d, e, f] = [n - 6, n - 6, n - 4, n - 3, n - 2, n - 7] &&
    match t.of "AXIS2_PLACEMENT_3D" axes with
    | some [.ref o, .ref z, .ref x] => (do
        let (o, z, x) := (← t.point o, ← t.direction z, ← t.direction x)
        return (o.x, o.y, o.z) = (0, 0, 0) && (z.x, z.y, z.z) = (0, 0, 1) && (x.x, x.y, x.z) = (1, 0, 0)).getD false
    | _ => false
  | _, _, _, _, _, _, _ => false

/-- Whether the faces `l` hang together by their edges. -/
private def onePiece (l : List Read) : Bool :=
  let edges := l.map fun f => f.loops.flatten.map (·.1)
  let at_ : Std.HashMap Nat (List Nat) := edges.zipIdx.foldl (fun m (l, i) => l.foldl (fun m e => m.insert e (i :: m.getD e [])) m) {}
  let edges := edges.toArray
  let rec go : Nat → List Nat → Std.HashSet Nat → Std.HashSet Nat
    | n + 1, i :: todo, seen =>
      let next := ((edges.getD i []).flatMap fun e => at_.getD e []).eraseDups.filter (!seen.contains ·)
      go n (next ++ todo) (next.foldl (·.insert ·) seen)
    | _, _, seen => seen
  (go l.length [0] (({} : Std.HashSet Nat).insert 0)).size = l.length

/-- The bodies of a file, each as its shells, the outer one first, where their faces are as those of the solids, and together
closed. A face may have a point for a loop, as one that is a surface all round or comes to a point on its axis has, where `whole` says so. -/
private def shape (t : Text) (book : Ledger) (whole : Bool := false) : C (List (List (List Read))) := do
  let some solids := (t.named "ADVANCED_BREP_SHAPE_REPRESENTATION").head?.bind t.get | differs "it has no solids"
  let [("ADVANCED_BREP_SHAPE_REPRESENTATION", [.text _, .list (_ :: solids), .ref _])] := solids | differs "it has no solids"
  let some bodies := (do (← refsOf solids).mapM fun s => match t.of "MANIFOLD_SOLID_BREP" s, t.of "BREP_WITH_VOIDS" s with
      | some [.ref o], _ => some [o]
      | _, some [.ref o, .list l] => do
        return o :: (← (← refsOf l).mapM fun h => do
          let [.derived, .ref h, .word "T"] ← t.of "ORIENTED_CLOSED_SHELL" h | none
          return h)
      | _, _ => none) | differs "a body that is not read"
  let some bodies := (bodies.mapM (·.mapM fun s => do
      let [.list l] ← t.of "CLOSED_SHELL" s | none
      (← refsOf l).mapM (face t)) : Option (List (List (List Read))))
    | differs "a face that is not read"
  let shells := bodies.flatten
  let faces := shells.flatten
  let sorted := fun (l : List Nat) => l.mergeSort
  if sorted (faces.map (·.number)) != sorted (book.faces.map (·.1)) || sorted (t.named "ADVANCED_FACE") != sorted (book.faces.map (·.1)) then
    differs "it has other faces"
  let used := faces.flatMap fun f => f.loops.flatten.map (·.1)
  if book.edges.any (fun e => !used.contains e.1) || (t.named "EDGE_CURVE").any (!used.contains ·) then differs "an edge of no face"
  for shell in shells do
    let mut uses : Std.HashMap (Nat × Bool) Nat := {}
    for f in shell do
      for l in f.loops do
        let some path := l.mapM fun (e, fwd) => do let (a, b, _) ← edge t e; return if fwd then (a, b) else (b, a)
          | differs "an edge that is not read"
        if (path.isEmpty && !whole) || !(path.zip (path.drop 1 ++ path.take 1)).all fun (x, y) => x.2 == y.1 then differs "a loop that does not close"
        for u in l do uses := uses.insert u (uses.getD u 0 + 1)
    if uses.toList.any fun ((e, fwd), n) => n != 1 || uses.getD (e, !fwd) 0 != 1 then differs "a shell that does not close"
    if !onePiece shell then differs "a shell in several pieces"
  return bodies

/-- The loops of a face without its seams, which are the edges that it passes both ways. What is left of the loops with seams is closed
again at the vertices, and the result is `none` where that fails. -/
private def seamless (t : Text) (f : Read) : Option (List (List (Nat × Bool))) := do
  let all := f.loops.flatten
  let seam := fun ((e, fwd) : Nat × Bool) => all.contains (e, !fwd)
  let (whole, cut) := f.loops.partition fun l => !l.any seam
  let left ← (cut.flatten.filter (!seam ·)).mapM fun (e, fwd) => do let (a, b, _) ← edge t e; return ((e, fwd), if fwd then (a, b) else (b, a))
  let rec chain : Nat → List ((Nat × Bool) × (Nat × Nat)) → List (Nat × Bool) → Nat → Nat → Option (List (List (Nat × Bool)))
    | 0, _, _, _, _ => none
    | n + 1, left, l, from_, to =>
      if from_ = to then match left with
        | [] => some [l.reverse]
        | (e, a, b) :: left => (chain n left [e] a b).map (l.reverse :: ·)
      else do
        let i ← left.findIdx? fun (_, a, _) => a = to
        let (e, _, b) ← left[i]?
        chain n (left.eraseIdx i) (e :: l) from_ b
  match left with
  | [] => return whole
  | (e, a, b) :: rest => return whole ++ (← chain (2 * left.length + 1) rest [e] a b)

/-- Whether the seams of a face are where its surface as written is cut open, as far as that is shown: along the curve that is turned
about the axis, or along the side of a net that is one with the other. An end of a seam that no other edge has is on the axis, and what
is between a seam's ends is in the face. A face without other edges has one such seam from end to end of that curve, or, on a surface
that closes both ways, another one round the axis, where the curve starts, and its loop turns to the left from each to the other. -/
private def seamsFit (t : Text) (f : Read) (g : Skin) (s : Surf) (out : Bool) (seams : List Nat) (path : Nat × Bool → Option (List Patch))
    (loops : List (List Patch)) (d far : Rat) : Bool := (do
  let (o, z, w) ← match g with
    | .turned c o z => some (Sweep.exact o, Sweep.exact z, c.patches far)
    | .net l => do
      let ((a, b), (c, e)) := l.sides
      guard (Net.one a b && Net.point c && Net.point e)
      let o := (c.headD default).first.place
      pure (Sweep.exact o, Sweep.exact ((e.headD default).first.place - o), a)
    | .drawn .. => none
  let k := Sweep.turned o z
  let e := Sweep.aside o z w
  let place := fun (q : Pole) => k.at_ (.dot q)
  let along := fun (l : List Patch) => Sweep.meridian o z e true d l && l.all fun p => (place p.halves.1.last).any fun q => k.meets q d (steps w) w
  let start ← place (← w.head?).first
  let around := fun (l : List Patch) => l.all fun p => (k.at_ p).any fun q =>
    Sweep.within (q.1 - start.1) d && Sweep.within (q.2 - start.2) d
  let closed := ((ends w).1 - (ends w).2).long.hi ≤ d
  let all := f.loops.flatten
  let others := all.filter fun (e, _) => !seams.contains e
  let ofEdges ← (others.map (·.1)).mapM fun e => (edge t e).map fun (a, b, _) => [a, b]
  let onAxis := fun (n : Nat) => (vertex t n).any fun p => (place (.of (.iv p))).any fun q => q.1.hi ≤ d
  let drawn ← seams.mapM fun n => do return ((← edge t n), (← path (n, true)))
  if !others.isEmpty then
    let inside ← (Region.Side.of s out loops).within
    return drawn.all fun ((a, b, _), l) => along l && [a, b].all (fun n => ofEdges.flatten.contains n || onAxis n) &&
      ((l[l.length / 2]?).any fun p => inside p.halves.1.last.place == some true)
  match drawn, f.loops with
  | [((a, b, _), l)], [_] => return along l && onAxis a && onAxis b && (closed || ((← vertex t a) |> V3.iv |> (· - V3.iv (← vertex t b))).long.lo > d)
  | [((a, b, _), l), ((a', b', _), l')], [[u, v, u', v']] =>
    guard (closed && !onAxis a && a = b && a' = b' && u.1 = u'.1 && v.1 = v'.1 && (along l && around l' || around l && along l'))
    let (x, y) := (← path u, ← path v)
    let n : V3 Iv := V3.of (s.grad (Sweep.exact (x.headD default).first.place))
    return (((← outset d x).cross (← outset d y)).dot n).signOf.any fun k => (k > 0) == out
  | _, _ => none : Option Bool).getD false

/-- Whether two faces are of one surface and on one side of it. -/
private def together (a b : Surf × Bool) : Bool := a == b || match a, b with
  | (.plane n d, o), (.plane m e, q) => n.parallel m && (d * n.dot m - e * n.dot n).isZero && ((n.dot m).sign > 0) == (o == q)
  | _, _ => false

/-- A point near the middle of a piece of a curve. -/
private def middle (p : Patch) : V3 Rat := (p.halves.1.last.place).mid

/-- The points halfway between the middles of pieces that follow each other. -/
private def amid (l : List Patch) : List (V3 Rat) :=
  let l := l.map middle
  (l.zip (l.drop 1)).map fun (p, q) => ⟨(p.x + q.x) / 2, (p.y + q.y) / 2, (p.z + q.z) / 2⟩

/-- Compares which loops bound one face, and which shells one body, with what can be: `drawn` are the edges as pieces, `loops` the
loops of each face, and `bodies` is as from `shape`. -/
private def nested (book : Ledger) (surfs : Std.HashMap Nat (Option (Surf × Bool))) (drawn : Std.HashMap Nat (List Patch))
    (loops : Std.HashMap Nat (Option (List (List Patch)))) (bodies : List (List (List Read))) : C Unit := do
  let numbers := fun (l : List (List Read)) => l.flatten.map (·.number)
  for solid in book.solids do
    let own := Std.HashSet.ofList solid
    let mine := bodies.filter fun b => (numbers b).any own.contains
    if mine.any fun b => !(numbers b).all own.contains then differs "a body of two solids"
    let faces := (mine.flatMap numbers).filterMap fun n => (surfs.getD n none).map fun s => (s, (loops.getD n none).map (n, ·))
    let kinds := faces.foldl (init := ([] : List ((Surf × Bool) × List (Option (Nat × List (List Patch)))))) fun acc (s, f) =>
      if acc.any fun (k, _) => together k s then acc.map fun (k, l) => if together k s then (k, f :: l) else (k, l) else (s, [f]) :: acc
    for ((s, out), l) in kinds do
      let left := s!"which holes are of one {s.kind}"
      let some l := l.mapM id | leave left
      -- One loop bounds what is to the left of it, and there is nothing else that it could.
      if l.length = 1 && l.all (·.2.length ≤ 1) then continue
      let near := fun (l : List Patch) => l.map (·.first.place)
      -- Each loop is compared with each piece of the others.
      unless ← spend ((l.map (·.2.length)).sum * (l.map fun (_, f) => (f.map (·.length)).sum).sum) do leave left; continue
      let all := l.flatMap (·.2)
      -- Of a surface in two sheets, each has faces of its own.
      let ends := all.map fun l => (Unrolled.of s (near l)).map (·.2)
      let told : Option Bool := (ends.eraseDups.mapM id).bind fun ends => ends.foldlM (init := true) fun ok e => do
        let on := fun (x : List Patch) => (Unrolled.of s (near x)).any (·.2 == e)
        let some x := all.find? on | none
        let (k, _) ← Unrolled.of s (near x)
        let k := if out then k else k.turned
        let here := l.map fun (_, f) => f.partition on
        if here.any fun (a, b) => !a.isEmpty && !b.isEmpty then return false
        return ok && (← Region.grouped k e (← (here.filter fun (a, b) => !a.isEmpty || b.isEmpty).mapM fun (a, _) => a.mapM (Loop.of k)))
      shown told s!"{named s} with a hole of another" left
    if (mine.map (·.length)).sum > 1 then
      let left := "which hollows are of one body"
      let sides := fun (l : List Read) => l.mapM fun f => do
        let (s, out) ← surfs.getD f.number none
        return Region.Side.of s out (← loops.getD f.number none)
      let on := fun (l : List Read) => ((l.flatMap fun f => f.loops.flatten.flatMap fun (e, _) => drawn.getD e []).take 6)
      -- Each shell is compared with each face of the others, along a few rays.
      unless ← spend ((mine.map (·.length)).sum * (mine.map fun b => (b.map (·.length)).sum).sum * 20) do leave left; continue
      let mine := mine.map fun b => ((b.headD [], sides (b.headD [])), b.drop 1)
      let around := fun (l : List Read × Option (List Region.Side)) (p : List Read) => l.2.bind fun l => ((on p).map middle).findSome? (Region.around l)
      let is := fun (n : Int) (x : Option Int) => x.map (· == n)
      for ((outer, hollows), i) in mine.zipIdx do
        for hollow in hollows do
          shown (is 1 (around outer hollow)) "a hollow outside its body" left
          for ((other, _), j) in mine.zipIdx do
            if i != j then
              -- Another body around the hollow is around this one too.
              match around other hollow with
              | some 0 => pure ()
              | some 1 => shown (is 0 (around outer other.1)) "a hollow of another body" left
              | _ => leave left
        if hollows.isEmpty then
          shown (outer.2.bind (Region.outward · (amid (on outer.1)))) "a hollow as a body" left

/-- Whether the closed shell of the faces `faces` in the entities `text` faces out, where that is shown: the first of the entities has the
number `first`, and each face comes with its surface and whether it points out of it. This is for a shell whose volume is not known. -/
def outward (first : Nat) (text : String) (faces : List (Nat × Option (Surf × Bool))) : Option Bool := do
  let .ok t := Text.read first text | none
  let path := fun ((e, fwd) : Nat × Bool) => (do
    let (a, b, c) ← edge t e
    let (l, true) ← (← t.curve c).between (← vertex t a) (← vertex t b) | none
    return if fwd then l else l.reverse.map Patch.back : Option (List Patch))
  let shell ← faces.mapM fun (n, s) => do
    let f ← face t n
    let (s, out) ← s
    let loops ← (← seamless t f).mapM fun l => (l.mapM path).map List.flatten
    return (Region.Side.of s out loops, loops)
  Region.outward (shell.map (·.1)) (amid ((shell.flatMap (·.2.flatten)).take 6))

/-- Whether `text` is the entities `data` between the lines that every file has: before them its header, the units, which are the
millimetre, the radian and the steradian, and the accuracy, of `10 ^ -places` in the unit of length, and after them its end. The
header has the name `name` and the description `about`. -/
def wrapped (text data name about : String) (places : Int) : Bool :=
  let before := ["ISO-10303-21;", "HEADER;", s!"FILE_DESCRIPTION(('{about}'),'2;1');", s!"FILE_NAME('{name}','',(''),(''),'leancad','leancad','');",
    "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 1 1 1 1 }'));", "ENDSEC;", "DATA;",
    "#1=APPLICATION_CONTEXT('core data for automotive mechanical design processes');",
    "#2=APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2000,#1);",
    "#3=PRODUCT_CONTEXT('',#1,'mechanical');", "#4=PRODUCT_DEFINITION_CONTEXT('part definition',#1,'design');",
    "#5=(LENGTH_UNIT() NAMED_UNIT(*) SI_UNIT(.MILLI.,.METRE.));", "#6=(NAMED_UNIT(*) PLANE_ANGLE_UNIT() SI_UNIT($,.RADIAN.));",
    "#7=(NAMED_UNIT(*) SI_UNIT($,.STERADIAN.) SOLID_ANGLE_UNIT());",
    s!"#8=UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(1.E{-places}),#5,'distance_accuracy_value','confusion accuracy');",
    "#9=(GEOMETRIC_REPRESENTATION_CONTEXT(3) GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#8)) " ++
      "GLOBAL_UNIT_ASSIGNED_CONTEXT((#5,#6,#7)) REPRESENTATION_CONTEXT('','3D'));"]
  text == String.join (before.map (· ++ "\n")) ++ data ++ "ENDSEC;\nEND-ISO-10303-21;\n"

/-- The edges' curves, between their vertices: the number of each, its ends, whether they are one vertex, and its pieces. -/
private def tracks (t : Text) : C (List (Nat × V3 Rat × V3 Rat × Bool × List Patch)) := do
  let mut all := []
  for n in t.named "EDGE_CURVE" do
    let some (a, b, c) := edge t n | differs "an edge that is not read"
    let some (p, q) := (do return (← vertex t a, ← vertex t b)) | differs "a vertex that is not read"
    let some g := t.curve c | differs "a curve that is not read"
    match g.between p q with
    | some (_, false) => differs "a line that runs the other way"
    | some (l, true) => all := (n, p, q, a == b, l) :: all
    | none => leave "the part of a curve that an edge has"
  return all

/-- How far the edges reach from the origin, and the accuracy of their file: its number of places, and the distance. -/
private def extent (tracks : List (Nat × V3 Rat × V3 Rat × Bool × List Patch)) : Rat × Int × Rat :=
  let size := tracks.foldl (fun m (_, _, _, _, l) => l.foldl (fun m p => max m p.box.long.hi) m) 0
  let digits := accuracy size
  (size, digits, if digits ≥ 0 then mkRat 1 (10 ^ digits.toNat) else (10 ^ (-digits).toNat : Nat))

/-- Whether the curve of the pieces `l` reaches from `p` to `q`, to within `d`. -/
private def reaches (l : List Patch) (p q : V3 Rat) (d : Rat) : C Unit :=
  let (x, y) := ends l
  shown (both (within (x - V3.iv p).long d) (within (y - V3.iv q).long d)) "a curve that misses its vertices" "whether a curve reaches its vertices"

/-- The faces along each edge, and whether it runs forward round them. -/
private def beside (faces : List Read) : Std.HashMap Nat (List (Nat × Bool)) :=
  faces.foldl (init := {}) fun m f => f.loops.flatten.foldl (fun m (e, fwd) => m.insert e ((f.number, fwd) :: m.getD e [])) m

/-- Nothing may be left over in a file that was not looked at. -/
private def looked (t : Text) : C Unit := do
  let known := ["CARTESIAN_POINT", "DIRECTION", "VECTOR", "AXIS1_PLACEMENT", "AXIS2_PLACEMENT_3D", "VERTEX_POINT", "EDGE_CURVE", "ORIENTED_EDGE",
    "EDGE_LOOP", "VERTEX_LOOP", "FACE_BOUND", "FACE_OUTER_BOUND", "ADVANCED_FACE", "CLOSED_SHELL", "ORIENTED_CLOSED_SHELL", "MANIFOLD_SOLID_BREP", "BREP_WITH_VOIDS",
    "LINE", "CIRCLE", "ELLIPSE", "PARABOLA", "HYPERBOLA", "TRIMMED_CURVE", "B_SPLINE_CURVE_WITH_KNOTS", "BOUNDED_CURVE", "PLANE", "SPHERICAL_SURFACE",
    "CYLINDRICAL_SURFACE", "CONICAL_SURFACE", "TOROIDAL_SURFACE", "DEGENERATE_TOROIDAL_SURFACE", "SURFACE_OF_REVOLUTION",
    "SURFACE_OF_LINEAR_EXTRUSION", "B_SPLINE_SURFACE_WITH_KNOTS", "BOUNDED_SURFACE"] ++ frameNames
  for e in t.all do
    unless (e.head?.map fun x => known.contains x.1).getD false do leave "an entity that is not known"

/-- `check first text book` compares the entities `text`, the first of which has the number `first`, with the solid that `book` says
they stand for. -/
def check (first : Nat) (text : String) (book : Ledger) : Res Verdict := do
  let t ← match Text.read first text with
    | .ok t => pure t
    | .error n => refuse .contradicted s!"the file written is not read back: its entity #{n}"
  let run : C Int := do
    meant t
    if !onePart t then differs "its solids are not one part"
    let bodies ← shape t book
    let faces := bodies.flatten.flatten
    let surfs : Std.HashMap Nat (Option (Surf × Bool)) := .ofList book.faces
    let solidEdges : Std.HashMap Nat (Edge × List (Surf × Bool × Bool)) := .ofList book.edges
    let along := beside faces
    let curves ← tracks t
    let (size, digits, d) := extent curves
    for (n, p, q, closed, l) in curves do
      let uses := along.getD n []
      let sides := uses.map fun (f, fwd) => ((surfs.getD f none), fwd)
      let known := sides.filterMap (·.1)
      let on := (known.map (·.1)).eraseDups
      reaches l p q d
      if !ahead d l then leave "whether a curve turns back"
      if !once d l then leave "whether an edge runs along its curve once"
      if known.length < sides.length then leave "an edge of a rounded plate"
      for s in on do
        shown (← lies s d l) s!"an edge that is not on its {s.kind}" s!"whether an edge is on its {s.kind}"
      -- An edge that the solid does not have is a seam, and its surface alone tells it.
      let some (e, faces) := solidEdges[n]? | do
        unless uses.length = 2 && (uses.map (·.1)).eraseDups.length = 1 || known.length < sides.length do differs "an edge that the solid does not have"
        continue
      if known.length = sides.length then
        let mine := sides.filterMap fun (s, fwd) => s.map fun (s, out) => (s, out, fwd)
        unless mine.length = faces.length && faces.all (fun f => mine.count f = faces.count f) do differs "an edge between other faces"
      let near := fun (a : V3 Rat) (b : P3) => within ((V3.iv a) - V3.of b).long d
      match e.corners with
      | [a, b] => shown (both (near p a) (near q b)) "a vertex elsewhere" "where a vertex is"
      | _ => unless closed do differs "an edge that does not close"
      match framed e.curve with
      | [] => if let [s, s'] := on then
          let told ← spend ((l.map fun p => p.work s + p.work s').sum)
          unless told && Patch.measured s && Patch.measured s' && oneWay s s' d l do leave "whether two surfaces cross along an edge"
      | frame => for s in frame do shown (← lies s d l) "an edge on another curve" "whether an edge is on its curve"
      shown (Patch.comes (V3.of e.mark) d (steps l) l) "an edge that runs elsewhere" "whether an edge runs through its middle"
      if closed then
        let way := e.curve.way ((e.ends.map (·.1)).getD (.turn 1 0))
        shown ((outset d l).bind fun v => (v.dot (V3.of way)).signOf.map (· > 0)) "an edge that runs the other way" "which way an edge runs"
    let drawn : Std.HashMap Nat (List Patch) := .ofList (curves.map fun (n, _, _, _, l) => (n, l))
    let path := fun ((e, fwd) : Nat × Bool) => (do
      let l ← drawn[e]?
      return if fwd then l else l.reverse.map Patch.back : Option (List Patch))
    let loops : Std.HashMap Nat (Option (List (List Patch))) :=
      .ofList (faces.map fun f => (f.number, (seamless t f).bind fun l => l.mapM fun l => (l.mapM path).map List.flatten))
    for f in faces do
      let some (s, out) := surfs.getD f.number none | leave "a rounded plate"
      let some g := t.skin f.skin | differs s!"{named s} that is not read"
      let far := 2 * size + d
      shown (← g.on s d far) s!"another {s.kind}" s!"{named s} as it is written"
      shown ((facing s out (normals g far)).map (· == f.sense)) s!"{named s} that faces the other way" s!"which way {named s} faces"
      -- Two outlines on either side of one edge bound two regions, and a face is one. `seamless` joins them.
      let ways := f.loops.map fun l => (l.map (·.1)).eraseDups
      unless ways.flatten.eraseDups.length = ways.flatten.length do differs s!"{named s} that an edge cuts in two"
      let l := loops.getD f.number none
      unless !f.loops.isEmpty && l.any (g.covers s out · d far) do leave s!"whether {named s} covers its face"
      -- The seams are the edges that the solid does not have.
      let seams := (f.loops.flatten.map (·.1)).eraseDups.filter fun e => (solidEdges[e]?).isNone
      unless seams.isEmpty || l.any (seamsFit t f g s out seams path · d far) do leave s!"whether {named s} has its seams where it is cut"
    nested book surfs drawn loops bodies
    looked t
    return digits
  -- A surface that is not measured is left open whatever the rest comes to, so that a quarter of the work must do for that.
  let sure := book.faces.all fun (_, s) => s.any fun (s, _) => Patch.measured s
  let work := if sure then patience else patience / 4
  let (places, s) ← run.run { work }
  return { places, left := s.left, work := work - s.work }

/-- The patches of a surface as written, as far as `size` from the origin of space. -/
private def Skin.patches (g : Skin) (size : Rat) : List Patch :=
  let one := fun (v : V3 Iv) => v.smul (Iv.over v.long)
  let long := fun (g : Track) => match g with
    | .line o .. | .round o .. | .bowl o .. | .branch o .. => g.patches (size + o.long.hi)
    | .pieces l => l
  match g with
  | .net l => l.flatten
  | .drawn g v => let l := long g; l.map (Patch.drawn (one v) (l.foldl (fun m p => max m p.box.long.hi) 0 + size))
  | .turned g o z => (long g).flatMap (Patch.turned o (one z))

/-- The work that `fits` may do, more than `patience` as it is shared among the processor's cores. -/
def patient : Nat := 8 * patience

/-- `fits first text sewn` reads the entities `text`, the first of which has the number `first`, and shows how the file fits together. Its
faces and edges are those that `sewn` says, with the same faces along each edge and in the same directions. Each edge's curve goes from vertex
to vertex, past the middles of the pieces it stands for, and is within the accuracy of the surfaces of both its faces, as they are
written, from end to end. It does not show that those surfaces are the body's. -/
def fits (first : Nat) (text : String) (sewn : Sewn) : Res Verdict := do
  let t ← match Text.read first text with
    | .ok t => pure { t with exact := false }
    | .error n => refuse .contradicted s!"the file written is not read back: its entity #{n}"
  let run : C Int := do
    meant t
    if !onePart t then differs "its solids are not one part"
    let faces := (← shape t { faces := sewn.faces.map fun (n, _) => (n, none) } (whole := true)).flatten.flatten
    let along := beside faces
    -- The face of the file for each of the body's.
    let homes := sewn.faces.flatMap fun (n, l) => l.map (·, n)
    let home : Std.HashMap Nat Nat := .ofList homes
    if home.size != homes.length then differs "a face that is written twice"
    let uses : Std.HashMap Nat (List (Option Nat × Bool)) :=
      sewn.uses.foldl (fun m (k, f, fwd) => m.insert k ((home[f]?, fwd) :: m.getD k [])) {}
    let edges : Std.HashMap Nat (List (Nat × Bool × V3 Rat)) := .ofList sewn.edges
    let alike := fun (a b : List (Option Nat × Bool)) => a.length = b.length && a.all fun x => a.count x = b.count x
    for (e, l) in sewn.edges do
      let mine := (along.getD e []).map fun (f, fwd) => (some f, fwd)
      unless l.all fun (k, back, _) => alike mine ((uses.getD k []).map fun (f, fwd) => (f, fwd != back)) do differs "an edge between other faces"
    let kept : Std.HashSet Nat := .ofList (sewn.edges.flatMap fun (_, l) => l.map (·.1))
    -- What is not written is within a face.
    unless uses.toList.all fun (k, l) => kept.contains k || l.all (fun (x : Option Nat × Bool) => x.1.isSome && some x.1 = l.head?.map (·.1)) do
      differs "an edge of the body that is not written"
    let curves ← tracks t
    let (size, digits, d) := extent curves
    let mut skins : Std.HashMap Nat (List Upon.Piece) := {}
    for f in faces do
      let some g := t.skin f.skin | leave "how a surface is written"
      skins := skins.insert f.number ((g.patches (size + d)).map Upon.Piece.of)
    -- Each curve is compared with each of its surfaces on its own, with the same part of the work. Where that is too little, it may take
    -- what the others have left.
    let pairs := (curves.map fun (n, _) => (along.getD n []).length).sum
    let share := (← get).work / max 1 pairs
    let told := curves.map fun (n, p, q, _, l) => (n, p, q, l, (along.getD n []).filterMap fun ((f, _) : Nat × Bool) => skins[f]?.map fun on =>
      (on, Task.spawn fun _ => Upon.lies on d l share))
    for (n, p, q, l, on) in told do
      reaches l p q d
      let some mine := edges[n]? | differs "an edge that the body does not have"
      for (_, _, m) in mine do
        shown (Patch.comes (V3.iv m) d (steps l) l) "an edge that runs elsewhere" "whether an edge runs through its middle"
      for (on, x) in on do
        let (ok, left) := x.get
        let _ ← spend (share - left)
        let ok ← if ok.isSome || left > 0 then pure ok else do
          let (ok, left) := Upon.lies on d l (← get).work
          modify ({ · with work := left })
          pure ok
        shown ok "an edge that is not on both its surfaces" "whether an edge is on both its surfaces"
    return digits
  let (places, s) ← run.run { work := patient }
  return { places, left := s.left ++ ["surfaces fitted by splines"], fitted := s.left.isEmpty, work := patient - s.work }

/-! ### Against a loft -/

open scoped FloatConst

/-- Whether pieces have weights that are one. -/
private def plain (l : List Patch) : Bool := let one := Fine.ofRat 1; l.all fun p => p.net.all fun r => r.all fun q => q.w.lo = one.lo && q.w.hi = one.hi

/-- The pieces of a curve that goes up or down at an even pace, each with the heights at its ends. -/
private def climbing (f : Loft.Sought) (l : List Patch) : Option (List ((Rat × Rat) × Patch)) := do
  let height := fun (p : Pole) => let p := p.place.mid; f.height ⟨Rat.float p.x, Rat.float p.y, Rat.float p.z⟩
  let l := l.map fun p => ((height p.first, height p.last), p)
  guard (l.all (fun ((a, b), _) => a < b) || l.all fun ((a, b), _) => b < a)
  return l

/-- The surface `g` as one that a loft's skin is compared with between the heights `z`, where it is a plane, or swept out along a horizontal
direction or about a vertical axis, which may be off by no more than `d` as far as `far`. An axis is taken through the point of the
loft that it passes that near. -/
private def Skin.ground (g : Skin) (f : Loft.Sought) (z : Rat × Rat) (d far : Rat) : Option Loft.Ground := do
  let upright := fun (v : V3 Iv) => (Iv.size v.x).2 * far ≤ d * v.long.lo && (Iv.size v.y).2 * far ≤ d * v.long.lo
  let curve := fun (g : Track) => match g with
    | .line p v _ => do
      guard ((Iv.size v.z).1 > 0)
      let at_ := fun (z : Rat) => p + v.smul ((Iv.ofRat z - p.z).mul (Iv.ofRat 1 * (if v.z.lo > 0 then Iv.over v.z else -Iv.over (-v.z))) Fine.bits)
      return [(z, plainPiece [at_ z.1, at_ z.2])]
    | .pieces l => do guard (plain l); climbing f l
    | _ => none
  match g with
  | .drawn (.line o x _) y => return .plane o (x.cross y)
  | .drawn (.round o a b none) v =>
    -- The vectors across `v` whose products with `a` and `b` are one and zero.
    let (p, q) := (b.cross v, v.cross a)
    let k := a.dot p
    let k ← if k.lo > 0 then some (Iv.over k) else if k.hi < 0 then some (-Iv.over (-k)) else none
    return .oval o (p.smul k) (q.smul k) (max a.long.hi b.long.hi)
  | .drawn g v => guard ((Iv.size v.z).2 * far ≤ d * v.long.lo); return .drawn ⟨v.x, v.y, .ofRat 0⟩ (← curve g)
  | .turned g o v =>
    guard (upright v)
    let l ← curve g
    let near := fun (p : V3 Iv) => (Iv.size (p.x - o.x)).2 ≤ d && (Iv.size (p.y - o.y)).2 ≤ d
    let tips := f.loft.tipPoints.filter fun p => z.1 ≤ p.z.lo && p.z.hi ≤ z.2
    guard (tips.all near)
    -- Some point of the curve that is off the axis tells its direction from there.
    let points := l.flatMap fun (_, p) => [p.first.place.mid, p.last.place.mid]
    let out := points.foldl (init := ((0, 0) : Float × Float)) fun m p =>
      let v := (Rat.float (p.x - o.x.mid), Rat.float (p.y - o.y.mid))
      if v.1 * v.1 + v.2 * v.2 > m.1 * m.1 + m.2 * m.2 then v else m
    let long := (out.1 * out.1 + out.2 * out.2).sqrt * (1 + Tol.rounding)
    return .turned o l (floatRat (out.1 / long), floatRat (out.2 / long))
  | .net _ => none

/-- A piece of a curve as one along the second parameter. -/
private def upward (p : Patch) : Patch := ⟨[p.net.map (·.headD default)]⟩

/-- Whether the edge's curve `g` from `p` to `q`, whose pieces are `l`, is within `d` of the skin, along the line of it that is given back. -/
private def Track.along (g : Track) (f : Loft.Sought) (p q : V3 Rat) (l : List Patch) (e : Int) (work : Nat) : Option Loft.Cell × Nat :=
  let t := f.loft
  let all := l.map Upon.Piece.of
  let at_ := fun (x : Float) =>
    let y := x * all.length.real; let k := min (all.length - 1) y.floor.toUInt64.toNat
    match all[k]? with | some p => p.point (y - k.real) | none => ⟨0, 0, 0⟩
  let c := f.seen p q at_
  match g with
  | .round o a b none => Id.run do
    if c.z.1 != c.z.2 then return (none, work)
    let angle := fun (v : F3) =>
      let v := v - V3.mk (Rat.float o.x.mid) (Rat.float o.y.mid) (Rat.float o.z.mid)
      let on := fun (a : V3 Iv) => let a : F3 := ⟨Rat.float a.x.mid, Rat.float a.y.mid, Rat.float a.z.mid⟩; v.dot a / a.dot a
      Float.atan2 (on b) (on a)
    let ends := fun (p : V3 Rat) => (⟨Rat.float p.x, Rat.float p.y, Rat.float p.z⟩ : F3)
    let turns := Loft.turnsIn c.s
    let places := c.s.1 :: turns ++ [c.s.2]
    let points := ends p :: turns.map (fun s => f.point c.z.1 s.floor 0) ++ [ends q]
    -- The angles go up, and once round in all where the ends are one, and less than that where they are not.
    let round := (Iv.pi * .ofRat 2).mid
    let once := Rat.float round
    let angles := (points.drop 1).foldl (init := [floatRat (angle (ends p))]) fun l p =>
      let last := l.getLastD 0
      let x := Rat.float (floatRat (angle p) - last)
      l ++ [last + floatRat (x - once * (x / once).floor)]
    let from_ := angles.headD 0
    let angles := if p == q then angles.dropLast ++ [from_ + round] else angles
    if !(angles.zip (angles.drop 1)).all (fun (a, b) => a < b) || angles.getLastD 0 - from_ > round then return (none, work)
    let cells := (places.zip (places.drop 1)).zip (angles.zip (angles.drop 1))
    -- About the products of numbers that it takes to have the series of the outlines' pieces, and to add them up.
    let cost := 400 * t.spans.size * cells.length
    if work < cost then return (none, 0)
    return (if cells.all fun (s, w) => t.followsArc e ⟨s, c.z⟩ o a b w then some c else none, work - cost)
  | _ => Id.run do
    if !plain l then return (none, work)
    -- The curve is cut where it comes to the next piece of the skin.
    let cells := (l.zip (l.drop 1)).foldl (init := (([] : List (Loft.Cell × Patch)), if c.z.1 = c.z.2 then c.s.1 else c.z.1)) fun (acc, from_) (p, _) =>
      let q := p.last.place.mid
      if c.z.1 = c.z.2 then
        let on := f.place c.z.1 (Rat.float q.x, Rat.float q.y)
        let to := if c.s.1 < c.s.2 then c.s.1 + t.onFrom c.s.1 on else c.s.1 - t.onFrom on c.s.1
        (acc ++ [(⟨(from_, to), c.z⟩, p)], to)
      else let to := f.height ⟨Rat.float q.x, Rat.float q.y, Rat.float q.z⟩; (acc ++ [(⟨c.s, (from_, to)⟩, upward p)], to)
    let last := l.getLastD default
    let cells := cells.1 ++ [(if c.z.1 = c.z.2 then ⟨(cells.2, c.s.2), c.z⟩ else ⟨c.s, (cells.2, c.z.2)⟩, if c.z.1 = c.z.2 then last else upward last)]
    let mut work := work
    let cells := cells.flatMap fun (c, p) => if c.z.1 = c.z.2 then (f.split c.z.1 p c.s p).map fun (s, p) => (⟨s, c.z⟩, p) else [(c, p)]
    for (c, p) in cells do
      let (ok, w) := t.follows e work c p
      if ok != some true then return (none, w)
      work := w
    return (some c, work)

/-- Whether the surface `g` of a face, whose sense is `sense`, is the skin over the rectangle `c`, and what work is left. Where it is given by
control points they go over just that rectangle. Any other is near the skin there, and the skin goes over it one way, so that the lines round the
rectangle bound the same part of both. The surface faces out. -/
private def Skin.isWall (g : Skin) (f : Loft.Sought) (sense : Bool) (c : Loft.Cell) (d far : Rat) (work : Nat) : Bool × Nat :=
  let t := f.loft
  match g with
  | .net l => Id.run do
    if !plain l.flatten then return (false, work)
    let some (cells, all, out) := f.spread l | return (false, work)
    let same := t.upright all
    if (same.s, same.z) != (c.s, c.z) || out != sense then return (false, work)
    let mut work := work
    for (c, p) in cells do
      let (ok, w) := t.follows (t.unitsOf (d * mkRat 4 7)) work c p
      work := w
      if ok != some true then return (false, work)
    return (true, work)
  | _ => Id.run do
    let some on := g.ground f c.z (d / 4) far | return (false, work)
    let cells := t.tiles c (if t.isTilted then [] else on.levels)
    -- About the products of numbers for the skin over a cell and for its distance from the surface, which is of twice its degree.
    let cost := 4000 * t.spans.size * cells.length
    if work < cost then return (false, 0)
    let work := work - cost
    let e := t.unitsOf (d / 4)
    if !Loft.halved (t.isOn e on) 3 cells then return (false, work)
    let one := fun (k : Int) => Loft.halved (fun c => t.goesRound on c = k) 6 cells
    let some turn := if one 1 then some true else if one (-1) then some false else none | return (false, work)
    -- The way out is to the right of the way round.
    let out := (normals g far).findSome? fun (p, n) =>
      let v : V3 Iv := match on with
        | .plane _ n => ⟨n.x, n.y, .ofRat 0⟩
        | .drawn v _ => ⟨v.y, -v.x, .ofRat 0⟩
        | .turned o _ _ => ⟨.ofRat p.x - o.x, .ofRat p.y - o.y, .ofRat 0⟩
        | .oval o a b _ => let w := V3.iv p - o; a.smul (a.dot w) + b.smul (b.dot w)
      (v.dot n).signOf.map fun k => (k > 0) == turn
    return (out == some sense, work)

/-- Whether the plane `g` as written, as far as `far` from its origin, is within `d` of the plane of an end of the loft, and faces out
of the loft. -/
private def Skin.isEnd (g : Skin) (t : Loft) (upper sense : Bool) (d far : Rat) : Bool := match g, t.flatEnd upper with
  | .drawn (.line o x _) y, some (c, n) =>
    -- A point of the plane as written along the normal of the end.
    let off := fun (v : V3 Iv) => (Iv.size (n.dot v)).2
    let up := fun (v : V3 Iv) => (n.dot v).signOf.map fun k => (k > 0) == upper
    decide (off (o - c) + far * (off x + off y) ≤ d * n.long.lo) && (normals g far).findSome? (fun (_, v) => up v) == some sense
  | _, _ => false

/-- `lofted first text loft` compares the entities `text`, the first of which has the number `first`, with a loft.
For a file in which nothing is left open,

* every edge's curve is within the file's accuracy of a line of the skin at one height or at one place around the outlines, point for point from
  its start to its end;
* the loops of each face are the lines round a rectangle of such heights and places, or round one of the flat ends;
* these rectangles do not overlap and together are the whole skin, and each flat end that the loft has is there once;
* every surface is within that accuracy of the skin over its rectangle, or of the plane of the end, covers it once, and faces out.

The skin is that of the numbers of `loft`, which are enclosures. What is not shown is listed, and nothing is refused for it. -/
def lofted (first : Nat) (text : String) (loft : Loft) : Res Verdict := do
  let t ← match Text.read first text with
    | .ok t => pure { t with exact := false }
    | .error n => refuse .contradicted s!"the file written is not read back: its entity #{n}"
  let run : C Int := do
    meant t
    if !onePart t then differs "its solids are not one part"
    let bodies ← shape t { faces := (t.named "ADVANCED_FACE").map (·, none) } (whole := true)
    let faces := bodies.flatten.flatten
    if bodies.map (·.length) != [1] then leave "a loft that is not one solid without hollows"
    let curves ← tracks t
    let (size, digits, d) := extent curves
    let f := loft.sought (d / 16)
    let e := loft.unitsOf (d * mkRat 1 7)
    let mut lines : Std.HashMap Nat Loft.Cell := {}
    let share := (← get).work / (curves.length + faces.length)
    let told := curves.map fun (n, p, q, _, l) => (n, p, q, l, Task.spawn fun _ =>
      match (edge t n).bind fun (_, _, c) => t.curve c with
      | some g => g.along f p q l e share
      | none => (none, share))
    for (n, p, q, l, x) in told do
      reaches l p q d
      let (c, left) := x.get
      let _ ← spend (share - left)
      match c with
      | some c => lines := lines.insert n c
      | none => leave "whether an edge is on the loft"
    let roles := faces.map fun face => (do
      let loops ← (face.loops.filter (!·.isEmpty)).mapM fun l => l.mapM fun (n, fwd) => do
        let c ← lines[n]?
        return if fwd then c else (⟨(c.s.2, c.s.1), (c.z.2, c.z.1)⟩ : Loft.Cell)
      let role ← loft.role loops
      -- A point that is a loop is where the skin comes to one, at an end of the face.
      guard (face.points.all fun p => loft.tipPoints.any (fun q => (V3.iv p - q).long.hi ≤ d) &&
        match role with | .wall c => [c.z.1, c.z.2].contains (f.height ⟨Rat.float p.x, Rat.float p.y, Rat.float p.z⟩) | .flat _ => false)
      return role : Option Loft.Role)
    match roles.mapM id with
    | none => leave "what a face is of the loft"
    | some roles => unless loft.whole roles do leave "whether the faces are the whole loft"
    let far := 2 * size + d
    let walls := (faces.zip roles).filterMap fun
      | (face, some (.wall c)) => some (Task.spawn fun _ => match t.skin face.skin with
        | some g => g.isWall f face.sense c (d / 4) far share
        | none => (false, share))
      | _ => none
    for x in walls do
      let (ok, left) := x.get
      let _ ← spend (share - left)
      unless ok do leave "whether a surface is on the loft"
    for (face, role) in faces.zip roles do
      if let some (.flat upper) := role then
        let ok := (t.skin face.skin).any (·.isEnd loft upper face.sense (d / 2) far)
        unless ok do leave "whether an end is flat"
    looked t
    return digits
  let (places, s) ← run.run { work := patient }
  return { places, left := s.left, work := patient - s.work }

end LeanKernel.Reread
