import LeanKernel.Ops
import LeanKernel.Fit
import Std.Data.HashMap

/-!
# Writing STEP files

In this file we write a solid as a STEP file (AP214), with exact surfaces and curves and their numbers as decimals.

## Main definitions

* `Step.digits`, `Step.real`: the digits of a number, refused where its enclosure does not determine them.
* `Net.putChain`: polynomial pieces written as one spline.
* `Step.surface`: a surface as a STEP entity.
* `Step.partsOf`: the loops of a face, grouped by the connected regions of the face.
* `Step.body`, `Step.file`: a B-rep as STEP bodies, and a complete file.
* `Solid.step`, `Solid.steps`: solids as a STEP file.

## Tags

STEP, AP214, ISO 10303-21, export, B-rep, B-spline
-/

namespace LeanKernel.Step
open LeanKernel

structure State where
  lines : Array String := #[]
  points : List ((P3 × Nat) × Nat) := []
  /-- The points, directions, vectors and axis placements written so far, keyed by their text, so that none is written
  twice. -/
  known : Std.HashMap String Nat := {}

/-- The writer, which holds the file so far or the reason there is none. -/
abbrev W := StateT State Res

/-- The number of the first entity after the header's own entities. -/
def first : Nat := 10

def put (text : String) : W Nat := fun s =>
  -- We destructure the state so that the line is added to it in place, not to a copy.
  match s with
  | ⟨lines, points, known⟩ =>
    if ["CART", "DIRE", "VECT", "AXIS"].contains (text.take 4).toString then
      match known[text]? with
      | some n => .ok (n, ⟨lines, points, known⟩)
      | none => let n := first + lines.size; .ok (n, ⟨lines.push text, points, known.insert text n⟩)
    else let n := lines.size; .ok (first + n, ⟨lines.push text, points, known⟩)

/-- The digits of a number, to 17 places. The result is `none` if its enclosure does not determine them. -/
def digits (x : Iv) : Option String :=
  -- A number very close to zero is written by its own digits, not by its places after the point, where it may have none.
  let least := if x.lo < 0 then -x.hi else x.lo
  if least ≤ 0 || least * (10 ^ 9 : Nat) ≥ 1 then x.decimal? 17 else
    let k := (toString (1 / least).ceil.toNat).length
    ((Iv.mk (x.lo * (10 ^ k : Nat)) (x.hi * (10 ^ k : Nat))).decimal? 17).map fun t => t ++ "E-" ++ toString k

/-- A number as written. We refuse to write digits that are not determined. -/
def real (x : Iv) : W String :=
  match digits x with
  | some t => pure t
  | none => refuse .digits "a number is not told to the 17 places it is written to"
def ref (n : Nat) : String := "#" ++ toString n
def refs (l : List Nat) : String := "(" ++ String.intercalate "," (l.map ref) ++ ")"
end LeanKernel.Step
/-! ### From floats -/
namespace LeanKernel.Net
open Step (W put ref refs)
open scoped FloatConst

/-- A number in decimals, to 10⁻¹³. -/
def dec (x : Float) : String :=
  let a := x.abs
  if a ≥ 1e5 || x.isNaN then ((Step.digits (Iv.ofRat (floatRat x))).getD "0.") else
    let n := (a * 1e13).round.toUInt64.toNat
    let part := toString (n % 10000000000000)
    let part := if n % 10000000000000 = 0 then "" else (("".pushn '0' (13 - part.length) ++ part).dropEndWhile '0').toString
    (if x < 0 && n > 0 then "-" else "") ++ toString (n / 10000000000000) ++ "." ++ part

def triple (p : Pt) : String := "(" ++ dec p.x ++ "," ++ dec p.y ++ "," ++ dec p.z ++ ")"
def point (p : Pt) : W Nat := put ("CARTESIAN_POINT(''," ++ triple p ++ ")")

/-- How the parameterization of a sphere is to lie, given by the direction of its poles and, perpendicular to that, the
direction its angle is measured from, as integer vectors. Where the parameters begin and end there is a seam from pole to pole,
which readers draw where it crosses the face. The seam must therefore stay well clear of the points the face's edges pass
through and of those between them and their mean. We take the first choice that does, or else the one that comes closest.
Where none does, as on a belt, we take one that keeps only the poles clear, where a single point takes the parameters of a
whole turn. -/
def poles (o : Pt) (passed : Array Pt) : (Int × Int × Int) × (Int × Int × Int) :=
  let ways : List (Int × Int × Int) := [(0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 2, 2), (2, -1, 2), (2, 2, -1), (-1, 2, 2)]
  let all := ways.flatMap fun ((x, y, z) : Int × Int × Int) =>
    ([(z, 0, -x), (-z, 0, x), (0, -z, y), (0, z, -y), (-y, x, 0), (y, -x, 0)] : List (Int × Int × Int)).filterMap fun w =>
      if w = (0, 0, 0) then none else some ((x, y, z), w)
  let one := fun ((x, y, z) : Int × Int × Int) => (⟨Float.ofInt x, Float.ofInt y, Float.ofInt z⟩ : Pt).unit
  let edges := passed.map fun p => (p - o).unit
  let m := (edges.foldl (· + ·) (⟨0, 0, 0⟩ : Pt)).smul (1 / max 1 edges.size.toFloat)
  let inner := if m.len < 0.1 then #[] else #[m.unit] ++ edges.map fun e => (e + m.unit).unit
  let seam := fun ((z, x) : (Int × Int × Int) × (Int × Int × Int)) =>
    let (z, x) := (one z, one x); let y := z.cross x
    (edges ++ inner).foldl (fun c e => min c (if e.dot x > 0 then (e.dot y).abs else (e.cross z).len)) (1 : Float)
  let ends := fun ((z, _) : (Int × Int × Int) × (Int × Int × Int)) => edges.foldl (fun c e => min c (e.cross (one z)).len) (1 : Float)
  let first := fun (clear : (Int × Int × Int) × (Int × Int × Int) → Float) (well : Float) =>
    (all.find? fun w => clear w > well).getD (all.foldl (fun b w => if clear w > clear b then w else b) ((0, 0, 1), (1, 0, 0)))
  let w := first seam 0.3
  if seam w > 0.05 then w else first ends 0.1

/-- The blossom of a polynomial given by its Bézier control points over `a` to `b`, at as many parameters as its degree. We
take one de Casteljau step per parameter, so that the result is the control point of the spline that has those parameters as
knots. -/
def blossom (l : Array Pt) (a b : Float) (at_ : Array Float) : Pt :=
  (at_.foldl (init := l) fun l t => (Array.range (l.size - 1)).map fun i => (l[i]!).mix l[i + 1]! ((t - a) / (b - a)))[0]!

/-- The control points of a polynomial, degree-elevated to as many as a polynomial of degree `d` has. -/
def raised (d : Nat) (p : Array Pt) : Array Pt :=
  (List.range (d + 1 - p.size)).foldl (init := p) fun (p : Array Pt) _ =>
    let m := p.size
    (Array.range (m + 1)).map fun i => if i = 0 then p[0]! else if i = m then p[m - 1]! else (p[i]!).mix p[i - 1]! (i.real / m.real)

/-- Polynomial pieces, each starting where the last ends, written as one spline. The spline is parameterized so that each
piece continues at the speed the previous one arrived with, and each knot is repeated as few times as possible. -/
def putChain (l : Array (Array Pt)) (tol : Float) : W Nat := do
  let n := l.size; let d := l.foldl (fun d p => max d (p.size - 1)) 1
  -- We raise all pieces to the highest degree present.
  let l := l.map (raised d)
  -- A piece may come to rest at its end, and then its speed there is no guide.
  let still := fun (p : Array Pt) (x : Float) => x < tol || x < 1e-4 * (p[d]! - p[0]!).len
  let mut ts := #[0.0, 1]
  for i in [1:n] do
    let a := ((l[i - 1]!)[d]! - (l[i - 1]!)[d - 1]!).len; let b := ((l[i]!)[1]! - (l[i]!)[0]!).len
    ts := ts.push (ts[i]! + (ts[i]! - ts[i - 1]!) * (if still l[i - 1]! a || still l[i]! b then 1 else b / a))
  let poles := fun (m : Nat) =>
    let knots := Array.replicate (d + 1) 0.0 ++ ((ts.extract 1 n).flatMap fun t => Array.replicate m t) ++ Array.replicate (d + 1) ts.back!
    (Array.range (knots.size - d - 1)).mapM fun i =>
      let of := (Array.range n).filterMap fun k => if ts[k]! < knots[i]! || ts[k + 1]! > knots[i + d + 1]! then none else
        some (blossom l[k]! ts[k]! ts[k + 1]! (knots.extract (i + 1) (i + d + 1)))
      if m = d || of.all fun q => (q - of[0]!).len < tol then some of[0]! else none
  let some (m, p) := ((List.range d).map (· + 1)).findSome? fun m => (poles m).map fun p => (m, p) | throw "a curve in parts that do not meet"
  put ("B_SPLINE_CURVE_WITH_KNOTS(''," ++ toString d ++ "," ++ refs (← p.mapM point).toList ++ ",.UNSPECIFIED.,.F.,.F.,(" ++
    String.intercalate "," ((List.range (n + 1)).map fun i => toString (if i = 0 || i = n then d + 1 else m)) ++ "),(" ++
    String.intercalate "," (ts.toList.map dec) ++ "),.UNSPECIFIED.)")
end LeanKernel.Net

namespace LeanKernel.Step
open LeanKernel

def triple (p : V3 Iv) : W String := do
  return "(" ++ (← real p.x) ++ "," ++ (← real p.y) ++ "," ++ (← real p.z) ++ ")"

/-- The square root of an exact number, computed to twice the bits, since a root has half the bits of its
argument. A negative number has no root and is refused. Its sign is determined exactly. -/
def lengthIv (x : Surd) : W Iv :=
  if x.sign < 0 then refuse .noRoot s!"the root of {x}, which is below zero, is asked for"
  else pure (Iv.sqrtOfSquare (Iv.ofSurd x (2 * Iv.bits)))
/-- The length of a vector, the square root of a sum of squares. -/
def lengthOf (p : P3) : Iv := Iv.sqrtOfSquare (Iv.ofSurd (p.dot p) (2 * Iv.bits))
/-- The reciprocal of a positive number. -/
def overIv (x : Iv) : Iv := ⟨Iv.down x.hi⁻¹, Iv.up x.lo⁻¹⟩
def ivs (p : P3) : V3 Iv := V3.of p
def unit (p : P3) : V3 Iv := (ivs p).smul (overIv (lengthOf p))

def point (p : P3) : W Nat := do put ("CARTESIAN_POINT(''," ++ (← triple (ivs p)) ++ ")")
def direction (p : P3) : W Nat := do
  if p.isZero then throw "a direction of no length"
  put ("DIRECTION(''," ++ (← triple (unit p)) ++ ")")

/-- Some direction perpendicular to `a`. -/
def across (a : P3) : P3 :=
  let x := a.cross (vec 1 0 0)
  let y := a.cross (vec 0 1 0)
  if (x.dot x - y.dot y).sign ≥ 0 then x else y

def frame (o z x : P3) : W Nat := do
  put ("AXIS2_PLACEMENT_3D(''," ++ ref (← point o) ++ "," ++ ref (← direction z) ++ "," ++ ref (← direction x) ++ ")")

/-- The same as `frame`, for enclosures. -/
def frameIv (o z x : V3 Iv) : W Nat := do
  let one := fun (v : V3 Iv) => do put ("DIRECTION(''," ++ (← triple (v.smul (overIv (Iv.sqrtOfSquare (v.dot v))))) ++ ")")
  let o ← put ("CARTESIAN_POINT(''," ++ (← triple o) ++ ")")
  put ("AXIS2_PLACEMENT_3D(''," ++ ref o ++ "," ++ ref (← one z) ++ "," ++ ref (← one x) ++ ")")

/-- An ellipse centered at `c`, with its semi-axes found from any pair of conjugate semi-diameters `u` and `w`. -/
def ellipse (c u w : P3) : W Nat := do
  let n := ivs (u.cross w)
  let write := fun (a b : V3 Iv) => do
    put ("ELLIPSE(''," ++ ref (← frameIv (ivs c) n a) ++ "," ++ (← real (Iv.sqrtOfSquare (a.dot a))) ++ "," ++ (← real (Iv.sqrtOfSquare (b.dot b))) ++ ")")
  let cross := u.dot w
  if cross.isZero then write (ivs u) (ivs w)
  else
    -- The semi-axes lie at half the angle of (u² - w², 2 u·w).
    let s := Iv.ofSurd (u.dot u - w.dot w)
    let t := Iv.ofSurd (2 * cross)
    let cos2 := s * overIv (Iv.sqrtOfSquare (s * s + t * t))
    let half := Iv.ofRat (1 / 2)
    -- One plus or minus a cosine is never negative.
    let co := Iv.sqrtOfSquare (half * (Iv.ofRat 1 + cos2))
    let si := Iv.sqrtOfSquare (half * (Iv.ofRat 1 - cos2))
    let si := if cross.sign < 0 then -si else si
    let (u, w) := (ivs u, ivs w)
    write (u.smul co + w.smul si) (w.smul co - u.smul si)

/-- The vertex at the point `p`. It is the `k`th one there, where faces that only touch each get their own. -/
def vertex (p : P3) (k : Nat := 0) : W Nat := do
  match (← get).points.find? (·.1 == (p, k)) with
  | some (_, n) => return n
  | none =>
    let n ← put ("VERTEX_POINT(''," ++ ref (← point p) ++ ")")
    modify fun s => { s with points := ((p, k), n) :: s.points }
    return n

/-- The polynomial pieces of a spline fitted to `on` over `[0, 1]`, to within `tol`. `Net.fit` halves a part only at an
integer, so we fit it over `[0, 2²⁰]`, which lets it halve each part twenty times, more than a curve of float precision
needs. -/
def fitted (on : Net.Path) (tol : Float) : Array (Array Net.Pt) :=
  Net.fit (fun a b t => some (on ((a + (b - a) * t) / 1048576))) tol 0 1048576

/-- The offset curve of the ellipse given by `u` and `w`, at `s` times its longer semi-axis, from one angle to another. It is
neither a conic nor a rational spline, so we write a spline that approximates it. The ellipse together with the offset
distance represents it exactly, as a spheroid does for a surface, but not every reader supports that, nor a spheroid's at the
ends of its axis. -/
def beside (c u w : P3) (s : Surd) (from_ to_ : Float) : W Nat := do
  let (o, x, y) := (P3.float c, P3.float u, P3.float w)
  let size := max (F3.len x) (F3.len y)
  let tol := size * 1e-11
  Net.putChain (fitted (fun t => let p := besideF o x y (Surd.float s * size / F3.len x) (from_ + (to_ - from_) * t); ⟨p.x, p.y, p.z⟩) tol) tol
def quarter : Float := Float.acos 0

/-- A cubic, given by its control points. -/
def cubed (poles : List P3) : W Nat := do
  put ("B_SPLINE_CURVE_WITH_KNOTS('',3," ++ refs (← poles.mapM point) ++ ",.UNSPECIFIED.,.F.,.F.,(4,4),(0.,1.),.UNSPECIFIED.)")

/-- `fitTol size` is the tolerance to which a spline approximates the curve it represents, for a curve of about that
size: a few digits short of float precision. -/
def fitTol (size : Float) : Float := size * 1e-11

private def conic (p shoulder q : P3) (w2 : Surd) : W Nat := do
  let poles ← [p, shoulder, q].mapM point
  put ("(BOUNDED_CURVE()B_SPLINE_CURVE(2," ++ refs poles ++ ",.UNSPECIFIED.,.F.,.F.)B_SPLINE_CURVE_WITH_KNOTS((3,3),(0.,1.),.UNSPECIFIED.)" ++
    "CURVE()GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_CURVE((1.," ++ (← real (← lengthIv w2)) ++ ",1.))REPRESENTATION_ITEM(''))")

def edge (g : Curve) (ends : Option (Curve.At × Curve.At)) (tips : Option (P3 × P3) := none)
    (which : Nat × Nat := (0, 0)) : W Nat := do
  let c ← match g with
    | .line p v => do
      let d ← put ("VECTOR(''," ++ ref (← direction v) ++ ",1.)")
      put ("LINE(''," ++ ref (← point p) ++ "," ++ ref d ++ ")")
    | .circle o a u _ r2 => do
      put ("CIRCLE(''," ++ ref (← frame o a u) ++ "," ++ (← real (← lengthIv r2)) ++ ")")
    | .ellipse c u w => ellipse c u w
    | .beside c u w s => beside c u w s 0 (4 * quarter)
    | .bow .. => do
      -- We write exactly this piece of it, as a quotient of two quadratics in `t`.
      let some (a, b) := ends | throw "a conic with no ends"
      let (shoulder, w2) := g.shoulder a b
      conic ((tips.map (·.1)).getD (g.point a)) shoulder ((tips.map (·.2)).getD (g.point b)) w2
    | .cube .. => do
      let some (.t a, .t b) := ends | throw "a cubic with no ends"
      cubed (g.poles a b)
    | .traced h => do
      let some (.t a, .t b) := ends | throw "an arc with no ends"
      let pt := fun (p : F3) => (⟨p.x, p.y, p.z⟩ : Net.Pt)
      let tip := fun (f : P3 × P3 → P3) (x : Curve.At) => pt (P3.float ((tips.map f).getD (g.point x)))
      let size := h.knots.foldl (fun m (p, _) => max m (pt (P3.float p) - pt (h.at_ 0).1).len) 0
      let l := Net.fit (fun a b t => some (pt (h.on a b t))) (fitTol size) (Surd.float a) (Surd.float b)
      Net.putChain (l.modify 0 (·.set! 0 (tip (·.1) (.t a))) |>.modify (l.size - 1) fun p => p.set! (p.size - 1) (tip (·.2) (.t b))) (fitTol size)
    | .tubed _ _ al => do
      let some (x, y) := ends | throw "a crossing's piece with no ends"
      let some on := tubedPiece al x y | throw "a crossing's piece with no ends"
      let pt := fun (p : P3) => let p := P3.float p; (⟨p.x, p.y, p.z⟩ : Net.Pt)
      let size := (pt (g.point x) - pt (g.point y)).len + (pt al.f).len
      -- As `fitted` does, but with the curve's own points, which are found exactly but for the last few digits.
      let l := Net.fit (fun a b t => (on (floatRat ((a + (b - a) * t) / 1048576))).map pt) (fitTol size) 0 1048576
      if l.isEmpty then throw "a crossing's piece that is not there"
      Net.putChain (l.modify 0 (·.set! 0 (pt (g.point x))) |>.modify (l.size - 1) fun p => p.set! (p.size - 1) (pt (g.point y))) (fitTol size)
    | .crossed _ _ al => do
      let some (x, y) := ends | throw "a crossing's piece with no ends"
      let some on := al.floatPiece x y | throw "a crossing's piece with no ends"
      let pt := fun (p : F3) => (⟨p.x, p.y, p.z⟩ : Net.Pt)
      let size := (pt (P3.float (g.point x)) - pt (P3.float (g.point y))).len + (pt (P3.float al.e)).len
      let l := fitted (fun t => pt (on t)) (fitTol size)
      Net.putChain (l.modify 0 (·.set! 0 (pt (P3.float (g.point x)))) |>.modify (l.size - 1) fun p => p.set! (p.size - 1) (pt (P3.float (g.point y)))) (fitTol size)
  let (a, b) := ends.getD (.turn 1 0, .turn 1 0)
  put ("EDGE_CURVE(''," ++ ref (← vertex ((tips.map (·.1)).getD (g.point a)) which.1) ++ "," ++
    ref (← vertex ((tips.map (·.2)).getD (g.point b)) which.2) ++ "," ++ ref c ++ ",.T.)")

def tf (b : Bool) : String := if b then ".T." else ".F."

def loop (edges : List (Nat × Bool)) : W Nat := do
  let l ← edges.mapM fun (e, fwd) => put ("ORIENTED_EDGE('',*,*," ++ ref e ++ "," ++ tf fwd ++ ")")
  put ("EDGE_LOOP(''," ++ refs l ++ ")")

/-- The arctangent of a positive number. -/
def atan (x : Iv) : Iv :=
  let one := fun (q : Rat) =>
    if q ≤ 1 then Iv.atan q else Iv.ofRat (1 / 2) * Iv.pi - Iv.atan q⁻¹
  ⟨(one x.lo).lo, (one x.hi).hi⟩

/-- A curve revolved about the line through `c` along `a`. -/
def turnedOn (c a : P3) (curve : Nat) : W Nat := do
  let axis ← put ("AXIS1_PLACEMENT(''," ++ ref (← point c) ++ "," ++ ref (← direction a) ++ ")")
  put ("SURFACE_OF_REVOLUTION(''," ++ ref curve ++ "," ++ ref axis ++ ")")

/-- The offset curves of an ellipse, each `s` times the length of `u` out from it, as the control points of polynomials over
the same parameter spans. We use as many as approximate them all to within 10⁻¹¹ of the size, and also return the knot
multiplicities and knots for that count. -/
def followed (o x y : F3) (l : List Float) : W (List (Array Net.Pt) × String × String) := do
  let parts := fun (n : Nat) (s : Float) => ((List.range n).mapM fun (i : Nat) =>
    let l := (Net.spots Net.usual).map fun t => let p := besideF o x y s (4 * quarter * (i.toFloat + t) / n.toFloat); (⟨p.x, p.y, p.z⟩ : Net.Pt)
    if Net.strays Net.usual l < F3.len x * 1e-11 then some (Net.through (l.extract 0 (Net.usual + 1))) else none)
  let found : Option (Nat × List (List (Array Net.Pt))) := (List.range 12).findSome? fun k => do
    let n := 4 * 2 ^ k
    return (n, ← l.mapM (parts n))
  let some (n, l) := found | refuse .unsupported "a curve beside an ellipse that no polynomials follow"
  let join := String.intercalate ","
  return (l.map fun l => l.head! ++ (l.tail.toArray.flatMap fun p => p.extract 1 p.size),
    join ((List.range (n + 1)).map fun i => toString (if i = 0 || i = n then Net.usual + 1 else Net.usual)),
    join ((List.range (n + 1)).map fun i => toString i ++ "."))

/-- A sloped surface around an ellipse between the heights `h` and `k`, in multiples of its `a`, straight across. -/
def slope (c u w a : P3) (h k : Surd) : W Nat := do
  let (o, x, y, z) := (P3.float c, P3.float u, P3.float w, P3.float a)
  let (l, times, knots) ← followed o x y [-(Surd.float h), -(Surd.float k)]
  let [p, q] := l | throw "a slope with no ends"
  let up := fun (p : Net.Pt) (h : Surd) => let d := z.smul (Surd.float h); Net.point ⟨p.x + d.x, p.y + d.y, p.z + d.z⟩
  let net ← (p.zip q).toList.mapM fun ((p, q) : Net.Pt × Net.Pt) => do return refs [← up p h, ← up q k]
  put ("B_SPLINE_SURFACE_WITH_KNOTS(''," ++ toString Net.usual ++ ",1,(" ++ String.intercalate "," net ++ "),.UNSPECIFIED.,.F.,.F.,.F.,(" ++
    times ++ "),(2,2),(" ++ knots ++ "),(0.,1.),.UNSPECIFIED.)")

/-- A quarter-circle fillet along an ellipse, up along its `a`, and when `both` holds also from as far below it. Across it
is a rational spline. -/
def beading (c u w a : P3) (outer both : Bool) : W Nat := do
  let (o, x, y, z) := (P3.float c, P3.float u, P3.float w, P3.float a)
  let (l, times, knots) ← followed o x y [0, Surd.float (← Curve.beadOff u a outer)]
  let [p, q] := l | throw "a round with no ends"
  let up := fun (k : Float) (p : Net.Pt) => Net.point ⟨p.x + k * z.x, p.y + k * z.y, p.z + k * z.z⟩
  let h ← real (Iv.ofSurd (root 2 * Surd.ofRat (1 / 2)))
  let net ← (p.zip q).toList.mapM fun ((p, q) : Net.Pt × Net.Pt) => do
    let poles : List (Float × Net.Pt) := (if both then [(-1, q), (-1, p)] else []) ++ [(0, p), (1, p), (1, q)]
    return refs (← poles.mapM fun (k, p) => up k p)
  let join := String.intercalate ","
  put ("(BOUNDED_SURFACE()B_SPLINE_SURFACE(" ++ toString Net.usual ++ ",2,(" ++ join net ++ "),.UNSPECIFIED.,.F.,.F.,.F.)" ++
    "B_SPLINE_SURFACE_WITH_KNOTS((" ++ times ++ ")," ++ (if both then "(3,2,3),(" else "(3,3),(") ++ knots ++ (if both then "),(0.,1.,2.)" else "),(0.,1.)") ++ ",.UNSPECIFIED.)" ++
    "GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_SURFACE((" ++ join (net.map fun _ => (if both then "(1.," ++ h ++ "," else "(") ++ "1.," ++ h ++ ",1.)") ++
    "))REPRESENTATION_ITEM('')SURFACE())")

/-- The rounded rim of an offset plate, going out from its rim from below to above. Across it is a half circle, as a rational
spline whose three control points are set by the offset outward and up. Along it are polynomials, as many as approximate both
the rim and the outward direction from it to within 10⁻¹¹ of the size. -/
def rounding (c u w : P3) (s : Surd) : W Nat := do
  let (o, x, y) := (P3.float c, P3.float u, P3.float w)
  let d := Surd.float s * F3.len x
  let up := (F3.unit (x.cross y)).smul d
  let pt := fun (p : F3) => (⟨p.x, p.y, p.z⟩ : Net.Pt)
  let (l, times, knots) ← followed o x y [0, Surd.float s]
  let [brim, out] := l | throw "a plate with no brim"
  let b := pt up
  let h ← real (Iv.ofSurd (root 2 * Surd.ofRat (1 / 2)))
  let net ← (brim.zip out).toList.mapM fun ((p, q) : Net.Pt × Net.Pt) => do
    return refs (← [p - b, q - b, q, q + b, p + b].mapM fun (p : Net.Pt) => Net.point p)
  let row := "(1.," ++ h ++ ",1.," ++ h ++ ",1.)"
  let join := String.intercalate ","
  let deg := toString Net.usual
  put ("(BOUNDED_SURFACE()B_SPLINE_SURFACE(" ++ deg ++ ",2,(" ++ join net ++ "),.UNSPECIFIED.,.F.,.F.,.F.)" ++
    "B_SPLINE_SURFACE_WITH_KNOTS((" ++ times ++ "),(3,2,3),(" ++ knots ++ "),(0.,1.,2.),.UNSPECIFIED.)" ++
    "GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_SURFACE((" ++ join (net.map fun _ => row) ++ "))REPRESENTATION_ITEM('')SURFACE())")

/-- An offset plate, or the part of it on one side of a closed edge around it, as faces. These are the flat faces and the
rounded one between them, with their edges. The flag `out` records whether the inside of the plate is the solid, and `loops`
are the face's own loops, already written. -/
def plateFaces (c u w : P3) (s : Surd) (out : Bool) (sides : List Bool) (loops : List (List (Nat × Bool))) : W (List (Nat × List Nat)) := do
  let up := u.cross w
  let high := up.smul (s * (← rootOf "a plate's half axis" (u.dot u / up.dot up)))
  let bound := fun (l : List (Nat × Bool)) => do put ("FACE_BOUND(''," ++ ref (← loop l) ++ ",.T.)")
  let flats ← sides.mapM fun top => do
    let o := if top then c + high else c - high
    let e ← edge (.ellipse o u w) none
    let a := if top == out then up else -up
    let p ← put ("PLANE(''," ++ ref (← frame o a u) ++ ")")
    let n ← put ("ADVANCED_FACE(''," ++ refs [← bound [(e, top == out)]] ++ "," ++ ref p ++ ",.T.)")
    return (n, e, top)
  let bounds ← (loops ++ flats.map fun ((_, e, top) : Nat × Nat × Bool) => [(e, top != out)]).mapM bound
  let n ← put ("ADVANCED_FACE(''," ++ refs bounds ++ "," ++ ref (← rounding c u w s) ++ "," ++ tf out ++ ")")
  return (n, loops.flatten.map (·.1) ++ flats.map (·.2.1)) :: flats.map fun ((n, e, _) : Nat × Nat × Bool) => (n, [e])

/-- A surface, and whether it is written facing inward. The point `at_` is a point of the face on it. -/
def surface (at_ : Option P3) (passed : Array Net.Pt) : Surf → W (Nat × Bool)
  | .quad c a p q s => do
    -- Its section is ρ² = p + q z + s z², with `z` measured from `c` in true lengths.
    let a2 := a.dot a
    let up := overIv (lengthOf a)
    let e := across a
    let turned := fun (curve : Nat) (inward : Bool) => do return (← turnedOn c a curve, inward)
    if s.isZero then
      let way := if q.sign < 0 then -a else a
      let f ← frame (c - a.smul (p / q)) (way.cross e) way
      turned (← put ("PARABOLA(''," ++ ref f ++ "," ++ (← real (Iv.ofSurd (q.abs / 4) * up)) ++ ")")) (q.sign < 0)
    else
      let m := p - q * q / (4 * s)            -- This is ρ² at the center.
      let h := -(q / (2 * s))
      let o := c + a.smul h
      let size := fun (x : Surd) => do real (← lengthIv x)
      if s.sign < 0 then
        -- Upright or lying, whichever is the longer, as it is written.
        let f ← frame o (e.cross a) e
        turned (← put ("ELLIPSE(''," ++ ref f ++ "," ++ (← size m) ++ "," ++ (← size (-(m / s) * a2)) ++ ")")) false
      else if m.sign > 0 then
        let f ← frame o (e.cross a) e
        turned (← put ("HYPERBOLA(''," ++ ref f ++ "," ++ (← size m) ++ "," ++ (← size (m / s * a2)) ++ ")")) false
      else
        let below := match at_ with | some x => (a.dot (x - o)).sign < 0 | none => false
        let way := if below then -a else a
        let f ← frame o (way.cross e) way
        turned (← put ("HYPERBOLA(''," ++ ref f ++ "," ++ (← size (-(m / s) * a2)) ++ "," ++ (← size (-m)) ++ ")")) below
  | .husk c u v w _ s => do
    if v.isZero then
      let d ← put ("VECTOR(''," ++ ref (← direction (u.cross w)) ++ ",1.)")
      return (← put ("SURFACE_OF_LINEAR_EXTRUSION(''," ++ ref (← beside c u w s 0 (4 * quarter)) ++ "," ++ ref d ++ ")"), false)
    return (← turnedOn c w (← beside c u w s (-quarter) quarter), false)
  | .spun c a q => do
    let e := across a
    let (g, inward) ← Surf.profile c a q (e.smul (← rootOf "a turned conic's axis" (e.dot e)).inv)
    let curve ← match g with
      | .bow m u w _ => do
        put ("PARABOLA(''," ++ ref (← frame m (w.cross u) w) ++ "," ++ (← real (Iv.ofSurd (u.dot u / 4) * overIv (lengthOf w))) ++ ")")
      | .ellipse m u w => ellipse m u w
      | _ => throw "a turned conic of another kind"
    return (← turnedOn c a curve, inward)
  | .tube c u w => do
    let d ← put ("VECTOR(''," ++ ref (← direction (u.cross w)) ++ ",1.)")
    return (← put ("SURFACE_OF_LINEAR_EXTRUSION(''," ++ ref (← ellipse c u w) ++ "," ++ ref d ++ ")"), false)
  | .lathe c a o g k b => do
    let e := across a
    let e := e.smul (← rootOf "a turned cubic's axis" (e.dot e)).inv
    let at_ := fun (x : Surd × Surd) => e.smul x.1 + a.smul x.2
    -- The part of it that the face's edges pass, extended past them to where it reaches the axis, where a face of it may
    -- close.
    let fl := Surd.float
    let (af, det) := (P3.float a, g.1 * k.2 - g.2 * k.1)
    let ts := passed.toList.map fun p =>
      let d := (⟨p.x, p.y, p.z⟩ : F3) - P3.float c
      let h := d.dot af / af.dot af
      let q := (F3.len (d - af.smul h) - fl o.1, h - fl o.2)
      let (x, y) := ((q.1 * fl k.2 - q.2 * fl k.1) / fl det, (fl g.1 * q.2 - fl g.2 * q.1) / fl det)
      Surd.ofRat (floatRat ((if y * (x + fl b) < 0 then -1 else 1) * (max x 0).sqrt))
    let rho : Poly := Poly.trim [o.1, b * k.1, g.1, k.1]
    let poles := (solved (rho.degree + 1) rho).toOption.getD []
    let (lo, hi) := (ts.foldl (fun x y => if y.lt x then y else x) (ts.headD 0), ts.foldl (fun x y => if x.lt y then y else x) (ts.headD 0))
    let lo := match poles.filter (·.lt lo) with | x :: l => l.foldl (fun x y => if x.lt y then y else x) x | [] => lo
    let hi := match poles.filter (hi.lt ·) with | x :: l => l.foldl (fun x y => if y.lt x then y else x) x | [] => hi
    let curve ← cubed ((Curve.cube (c + at_ o) (at_ g) (at_ k) b).poles lo hi)
    -- It is written with its outside to the right of the cubic's direction, which differs on the two sides of the point
    -- where the cubic crosses itself.
    let m := fl ((lo + hi) / 2)
    return (← turnedOn c a curve, (m * m + fl b) * fl det > 0)
  | .wall c v w b => do
    -- We write only as much of it as the face's edges span.
    let ts := passed.toList.flatMap fun p =>
      let d := (⟨p.x, p.y, p.z⟩ : F3) - P3.float c; let (x, y) := Surf.flat v w d; let t := (max x 0).sqrt
      let side := y * (x + Surd.float b)
      if side > 0 then [t] else if side < 0 then [-t] else [t, -t]
    let (lo, hi) := (ts.foldl min (ts.headD 0), ts.foldl max (ts.headD 0))
    let g ← cubed ((Curve.cube c v w b).poles (Surd.ofRat (floatRat lo)) (Surd.ofRat (floatRat hi)))
    let d ← put ("VECTOR(''," ++ ref (← direction (v.cross w)) ++ ",1.)")
    -- Between its self-intersections it winds around its interior the opposite way from beyond them.
    return (← put ("SURFACE_OF_LINEAR_EXTRUSION(''," ++ ref g ++ "," ++ ref d ++ ")"), b.sign ≥ 0 || lo + hi > 2 * (-(Surd.float b)).sqrt || lo + hi < -2 * (-(Surd.float b)).sqrt)
  | .trough c u w => do
    -- We place the parabola at its vertex.
    let t := -(u.dot w / (2 * w.dot w))
    let (o, v) := (c + u.smul t + w.smul (t * t), u + w.smul (2 * t))
    let f ← frame o (w.cross v) w
    let far := Iv.ofSurd (v.dot v / 4) * overIv (lengthOf w)
    let d ← put ("VECTOR(''," ++ ref (← direction (u.cross w)) ++ ",1.)")
    let g ← put ("PARABOLA(''," ++ ref f ++ "," ++ (← real far) ++ ")")
    return (← put ("SURFACE_OF_LINEAR_EXTRUSION(''," ++ ref g ++ "," ++ ref d ++ ")"), false)
  | .horn c u w m => do
    -- It is made of lines from its apex to the ellipse, which uses the nine control points of a circle.
    let h := root 2 * Surd.ofRat (1 / 2)
    let round : List (Surd × Surd × Surd) := [(1, 0, 1), (1, 1, h), (0, 1, 1), (-1, 1, h), (-1, 0, 1), (-1, -1, h), (0, -1, 1), (1, -1, h), (1, 0, 1)]
    let net ← round.mapM fun (x, y, _) => do return refs [← point c, ← point (c + m + u.smul x + w.smul y)]
    let weights ← round.mapM fun (_, _, k) => do let k ← real (Iv.ofSurd k); return "(" ++ k ++ "," ++ k ++ ")"
    let rows := fun (l : List String) => "(" ++ String.intercalate "," l ++ ")"
    return (← put ("(BOUNDED_SURFACE()B_SPLINE_SURFACE(2,1," ++ rows net ++ ",.UNSPECIFIED.,.F.,.F.,.F.)" ++
      "B_SPLINE_SURFACE_WITH_KNOTS((3,2,2,2,3),(2,2),(0.,0.25,0.5,0.75,1.),(0.,1.),.UNSPECIFIED.)" ++
      "GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_SURFACE(" ++ rows weights ++ ")REPRESENTATION_ITEM('')SURFACE())"),
      ((u.cross w).dot m).sign < 0)
  | .egg c u v w => do
    -- We use the nine-by-five control net of the sphere, stretched.
    let h := root 2 * Surd.ofRat (1 / 2)
    let round : List (Surd × Surd × Surd) := [(1, 0, 1), (1, 1, h), (0, 1, 1), (-1, 1, h), (-1, 0, 1), (-1, -1, h), (0, -1, 1), (1, -1, h), (1, 0, 1)]
    let up : List (Surd × Surd × Surd) := [(0, -1, 1), (1, -1, h), (1, 0, 1), (1, 1, h), (0, 1, 1)]
    let net ← round.mapM fun (x, y, _) => do
      return refs (← up.mapM fun (r, z, _) => point (c + u.smul (x * r) + v.smul (y * r) + w.smul z))
    let weights ← round.mapM fun (_, _, k) => do
      return "(" ++ String.intercalate "," (← up.mapM fun (_, _, l) => real (Iv.ofSurd (k * l))) ++ ")"
    let rows := fun (l : List String) => "(" ++ String.intercalate "," l ++ ")"
    return (← put ("(BOUNDED_SURFACE()B_SPLINE_SURFACE(2,2," ++ rows net ++ ",.UNSPECIFIED.,.F.,.F.,.F.)" ++
      "B_SPLINE_SURFACE_WITH_KNOTS((3,2,2,2,3),(3,2,3),(0.,0.25,0.5,0.75,1.),(0.,0.5,1.),.UNSPECIFIED.)" ++
      "GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_SURFACE(" ++ rows weights ++ ")REPRESENTATION_ITEM('')SURFACE())"),
      ((u.cross v).dot w).sign < 0)
  | .saddle c u v w => do
    let at_ := fun (x y : Surd) => point (c + u.smul x + v.smul y + w.smul (x * y))
    let net := [[← at_ (-1) (-1), ← at_ (-1) 1], [← at_ 1 (-1), ← at_ 1 1]]
    return (← put ("B_SPLINE_SURFACE_WITH_KNOTS('',1,1,(" ++ String.intercalate "," (net.map refs) ++
      "),.UNSPECIFIED.,.F.,.F.,.F.,(2,2),(2,2),(-1.,1.),(-1.,1.),.UNSPECIFIED.)"), ((u.cross v).dot w).sign < 0)
  -- The own normal of a lemon, circle by circle, points inward.
  | s@(.torus _ _ R _) => do return (← plain s, R.sign < 0)
  | s => do return (← plain s, false)
where plain : Surf → W Nat
  | .plane n d => do
    put ("PLANE(''," ++ ref (← frame (n.smul (d / n.dot n)) n (across n)) ++ ")")
  | .sphere c r2 => do
    let o := P3.float c; let (z, x) := Net.poles ⟨o.x, o.y, o.z⟩ passed
    let way := fun ((x, y, z) : Int × Int × Int) => vec (Surd.ofRat x) (Surd.ofRat y) (Surd.ofRat z)
    put ("SPHERICAL_SURFACE(''," ++ ref (← frame c (way z) (way x)) ++ "," ++ (← real (← lengthIv r2)) ++ ")")
  | .cyl c a r2 => do
    put ("CYLINDRICAL_SURFACE(''," ++ ref (← frame c a (across a)) ++ "," ++ (← real (← lengthIv r2)) ++ ")")
  | .cone c a k2 => do
    -- We place it where its face has an edge, and at the axis's own length from its apex only if that gives none. A reader
    -- has about sixteen digits, and with a distant apex, or a nearly flat cone, it could not locate the face.
    let h := ((at_.map fun p => (p - c).dot a / a.dot a).filter fun h => h.sign > 0).getD 1
    put ("CONICAL_SURFACE(''," ++ ref (← frame (c + a.smul h) a (across a)) ++ "," ++
      (← real (← lengthIv (k2 * a.dot a * (h * h)))) ++ "," ++ (← real (atan (← lengthIv k2))) ++ ")")
  | .torus c a R r => do
    let f ← frame c a (across a)
    let sizes := ref f ++ "," ++ (← real (Iv.ofSurd R.abs)) ++ "," ++ (← real (Iv.ofSurd r))
    if (R - r).sign > 0 then put ("TOROIDAL_SURFACE(''," ++ sizes ++ ")")
    else put ("DEGENERATE_TOROIDAL_SURFACE(''," ++ sizes ++ "," ++ (if R.sign < 0 then ".F." else ".T.") ++ ")")
  | _ => refuse .unsupported "a surface not written"

/-- Whether a closed loop in the plane with normal `n` encloses the point `p` of that plane. We count
how often a ray from the point crosses the loop, along the first of several directions that hits no vertex. -/
def goesRound (n : P3) (l : List Coedge) (p : P3) : Res Bool := do
  let u := across n
  let w := n.cross u
  let ways : List (Rat × Rat) := [(1, 0), (0, 1), (3, 1), (1, 3), (-2, 5), (7, -3), (-5, -8), (11, 4)]
  let cast := fun (way : P3) => (do
    let m := n.cross way
    let wall := Surf.plane m (m.dot p)
    let hits ← l.mapM fun (e : Coedge) => (do
      match ← e.edge.curve.meets wall with
      | none => return none
      | some places =>
        let sides : List Curve.At := (e.edge.ends.map fun (a, b) => [a, b]).getD []
        -- At a vertex, or where the ray is tangent, we try another direction.
        if sides.any fun a => (m.dot (e.edge.curve.point a - p)).isZero then return none
        if e.edge.curve.frame?.isSome && places.length = 1 then return none
        let inside := places.filter fun (a : Curve.At) => (way.dot (e.edge.curve.point a - p)).sign > 0 &&
          match e.edge.ends, a with
          | none, _ => true
          | some (.t x, .t y), .t z => ((z - x).sign * (z - y).sign) < 0
          | some (.turn x y, .turn x' y'), .turn x'' y'' =>
            turnLt (turnFrom (x, y) (x'', y'')) (turnFrom (x, y) (x', y'))
          | _, _ => false
        return some inside.length : Res (Option Nat))
    return (hits.mapM id).map fun (l : List Nat) => l.foldl (· + ·) 0 : Res (Option Nat))
  let found := ways.findSome? fun (x, y) =>
    match cast (u.smul (Surd.ofRat x) + w.smul (Surd.ofRat y)) with
    | .ok (some k) => some (k % 2 = 1)
    | _ => none
  match found with
  | some b => return b
  | none => refuse .undecided "which part of a plane a hole is in is not told"

/-- Twice the signed area of a closed polygon in the plane, positive counter-clockwise. -/
def areaF (l : List (Float × Float)) : Float :=
  (l.zip (l.drop 1 ++ l.take 1)).foldl (fun acc (a, b) => acc + (a.1 * b.2 - a.2 * b.1)) 0

/-- The winding number of the polygon around the point `p`. -/
def woundF (l : List (Float × Float)) (p : Float × Float) : Float :=
  let t := (l.zip (l.drop 1 ++ l.take 1)).foldl (init := (0 : Float)) fun acc (a, b) =>
    let (x, y) := (a.1 - p.1, a.2 - p.2); let (z, w) := (b.1 - p.1, b.2 - p.2)
    acc + Float.atan2 (x * w - y * z) (x * z + y * w)
  (t / tau).round

/-- The loops of a face, grouped by the regions they bound. Two loops belong to one region if every loop has
both on the same side of it. For this we map the surface to a plane: a sphere by projection from the
queried point, and a tube with one of its ends at the plane's center. -/
def partsNear (f : Face) : Res (List (List (List Coedge))) := do
  if f.loops.length ≤ 1 then return [f.loops]
  let trails := f.loops.map fun l => l.flatMap (·.trail.dropLast)
  let mid := fun (l : List Coedge) => match l with
    | c :: _ => let t := c.trail.dropLast; t.getD (t.length / 2) ⟨0, 0, 0⟩
    | [] => ⟨0, 0, 0⟩
  let turned := fun (x : Float) => if f.out then x else -x
  -- Whether a point is to the left of a loop.
  let left : Option (List F3 → F3 → Bool) := match f.surf with
    | .plane n _ =>
      let (e, g) := frameF (F3.unit (P3.float n))
      let flat := fun (p : F3) => (p.dot e, p.dot g)
      some fun l p => let l := l.map flat
        if turned (areaF l) > 0 then woundF l (flat p) != 0 else woundF l (flat p) == 0
    | .sphere c _ => some fun l p =>
        -- Projected from `p` onto the plane of the far side, `p` itself is outside every loop.
        let o := P3.float c
        let a := F3.unit (p - o); let (e, g) := frameF a
        let r := F3.len (p - o)
        let flat := fun (q : F3) => let w := q - o; let k := 1 / (r - w.dot a + 1e-300); (k * w.dot e, k * w.dot g)
        -- The far side is seen from inside the sphere, so the orientation is reversed.
        turned (areaF (l.map flat)) > 0
    | .cyl c a _ | .cone c a _ | .quad c a .. | .tube c a _ | .horn c a .. =>
      let a := match f.surf with | .tube _ u w | .horn _ u w _ => u.cross w | _ => a
      let a := F3.unit (P3.float a); let o := P3.float c; let (e, g) := frameF a
      let all := trails.flatten.map fun p => (p - o).dot a
      let lo := all.foldl min 1e300; let hi := all.foldl max (-1e300)
      let flat := fun (q : F3) =>
        let w := q - o
        -- We invert it, so that it is seen from outside the tube.
        let k := (-(w.dot a - lo) / (hi - lo + 1e-300)).exp
        let t := Float.atan2 (w.dot g) (w.dot e)
        (k * t.cos, k * t.sin)
      some fun l p => let l := l.map flat
        if turned (areaF l) > 0 then woundF l (flat p) != 0 else woundF l (flat p) == 0
    | .egg c u v w => some fun l p =>
        -- We proceed as for a sphere, after mapping it back to one.
        let o := P3.float c; let (u, v, w) := (P3.float u, P3.float v, P3.float w)
        let back := fun (q : F3) => let d := q - o; (⟨d.dot u / u.dot u, d.dot v / v.dot v, d.dot w / w.dot w⟩ : F3)
        let a := F3.unit (back p); let (e, g) := frameF a
        let flat := fun (q : F3) => let d := back q; let k := 1 / (1 - d.dot a + 1e-300); (k * d.dot e, k * d.dot g)
        (turned (areaF (l.map flat)) > 0) == ((u.cross v).dot w > 0)
    | .husk .. | .plate .. | .eave .. | .bead .. | .spun .. | .lathe .. => none
    | .saddle _ u v w =>
      -- The projection reverses the loop when the parameters make a left-handed frame.
      let reverse := ((u.cross v).dot w).sign < 0
      let (u, v, w) := (P3.float u, P3.float v, P3.float w)
      let flat := fun (p : F3) => (p.dot (v.cross w), p.dot (w.cross u))
      some fun l p => let l := l.map flat
        if (turned (areaF l) > 0) != reverse then woundF l (flat p) != 0 else woundF l (flat p) == 0
    | .torus .. => none
    | .wall c v w b =>
      let a := P3.float (v.cross w)
      let flat := fun (p : F3) => let (x, y) := Surf.flat v w (p - P3.float c)
        ((max x 0).sqrt * (if y * (x + Surd.float b) < 0 then -1 else 1), -(p.dot a))
      some fun l p => let l := l.map flat
        if turned (areaF l) > 0 then woundF l (flat p) != 0 else woundF l (flat p) == 0
    | .trough c u w =>
      let (c, u, a) := (P3.float c, P3.float u, P3.float (u.cross w))
      let x := a.cross (P3.float w)
      let flat := fun (p : F3) => ((p - c).dot x * (if u.dot x > 0 then 1 else -1), -(p.dot a))
      some fun l p => let l := l.map flat
        if turned (areaF l) > 0 then woundF l (flat p) != 0 else woundF l (flat p) == 0
  match left with
  | none => return [f.loops]
  | some left =>
    let keys := f.loops.zipIdx.map fun (l, i) => (trails.zipIdx.map fun (t, k) => i = k || left t (mid l), l)
    return keys.foldl (init := ([] : List (List Bool × List (List Coedge)))) (fun acc (k, l) =>
      if acc.any (·.1 = k) then acc.map fun (k', ls) => if k' = k then (k', ls ++ [l]) else (k', ls) else acc ++ [(k, [l])])
      |>.map (·.2)

/-- A ray test in projection also works for a graph over a plane. Each test plane
in `goesRound` contains the direction of projection. -/
private def projectedParts (f : Face) (n : P3) : Res (List (List (List Coedge))) := do
  let sized ← f.projectedLoops n
  let outer := sized.filter (·.2.2)
  let holes := sized.filter (!·.2.2)
  -- A hole belongs to the smallest outer loop that encloses it.
  let homes ← holes.mapM fun (h, _) => do
    let some p := h.head?.map fun e => e.edge.curve.point ((e.edge.ends.map (·.1)).getD (.turn 1 0)) | throw "a hole of no edges"
    let round ← outer.zipIdx.filterM fun ((o, _), _) => goesRound n o p
    -- Of two that are the same size, we take the later.
    match round with
    | first :: rest =>
      let (_, k) ← rest.foldlM (init := first) fun best o => do
        return if (← signOf "which of two projected loops is the larger" (best.1.2.1 - o.1.2.1)) ≥ 0 then o else best
      return (k, h)
    | [] => refuse .unsupported "a hole in no projected region" [.surf f.surf]
  return outer.zipIdx.map fun ((o, _), k) => o :: (homes.filter (·.1 = k)).map (·.2)

private def partsOnSheet (f : Face) : Res (List (List (List Coedge))) := do
  if let some n := f.sheetNormal? then return ← projectedParts f n
  -- What a crossing comes to determines how many parts there are, but not which of them a loop is of. Nor does the
  -- measure of a saddle, whose loops can bound one region with holes or several apart.
  if f.surf matches .saddle .. then return ← partsNear f
  if f.loops.flatten.any fun e => e.edge.curve matches .traced _ || e.edge.curve matches .bow .. | .cube .. then return ← partsNear f
  let m ← match f.measure with
    | .ok m => pure m
    | .error _ => return ← partsNear f
  if m.parts = 1 then return [f.loops]
  if m.parts = f.loops.length then return f.loops.map ([·])
  match f.surf with
  | .plane n _ =>
    projectedParts f n
  | .torus .. =>
    return (← f.ringSpans).map fun s => (s.first.toList ++ s.last.toList).map ([·])
  | .cyl c a _ | .cone c a _ | .quad c a .. =>
    -- We pair off the bands along the axis. A hole, which does not go round, is placed as a traced loop is.
    let round ← f.loops.filterM (Face.round a)
    if round.length < f.loops.length then return ← partsNear f
    -- We place each band at its mean height, signed by its direction of turn about the axis.
    let placed ← round.mapM fun l => do
      let v := (Val.sum (l.map (Face.heightTurn c a 1))).enclose
      let t ← signOf "which way a rim turns about its axis" (Val.sum (l.map (Face.turnAbout a)))
      return (l, if t > 0 then v else -v)
    let l := (sortBy (fun x y => x.2.hi < y.2.lo) placed).map (·.1)
    if l.length < round.length then refuse .unsupported "two rims of a tube at one height"
    return Brep.byTwos l
  | _ => refuse .unsupported s!"which part of a {f.surf.kind} a hole is in is not told"

/-- The loops of a face, as one list per connected region of the face. -/
def partsOf (f : Face) : Res (List (List (List Coedge))) := do
  let some (a, b) := f.sheets? | return ← partsOnSheet f
  return (← partsOnSheet a) ++ (← partsOnSheet b)

/-- The boundary of a whole sphere or torus, which is an edge along its seams. -/
def seams : Surf → W (List (Nat × Bool))
  | .egg c u _ w => do
    let e ← edge (Curve.ellipse c u w) (some (.turn 0 (-1), .turn 0 1))
    return [(e, true), (e, false)]
  | .husk c u _ w long s => do
    let tip := w.smul (1 + s * (← rootOf "a spheroid's half axes" ((if long then w.dot w else u.dot u) / w.dot w)))
    let e ← put ("EDGE_CURVE(''," ++ ref (← vertex (c - tip)) ++ "," ++ ref (← vertex (c + tip)) ++ "," ++ ref (← beside c u w s (-quarter) quarter) ++ ",.T.)")
    return [(e, true), (e, false)]
  | .sphere c r2 => do
    let r ← rootOf "a ball's radius" r2
    let g := Curve.circle c (vec 0 (-1) 0) (vec r 0 0) (vec 0 0 r) r2
    let e ← edge g (some (.turn 0 (-1), .turn 0 1))
    return [(e, true), (e, false)]
  | .quad c a p q s => do
    if s.sign ≥ 0 then refuse .unsupported "a whole surface without end"
    let m := p - q * q / (4 * s)
    let o := c + a.smul (-(q / (2 * s)))
    let .circle _ _ u _ _ ← Curve.mkCircle o a m | throw "no circle"
    let g := Curve.ellipse o u (a.smul (← rootOf "a spheroid's length" (-(m / s))))
    let e ← edge g (some (.turn 0 (-1), .turn 0 1))
    return [(e, true), (e, false)]
  | .torus c a R r => do
    if (R - r).sign ≤ 0 then
      -- An apple or a lemon has one seam up its outer side, from the axis back to the axis.
      let .circle _ _ u _ _ ← Curve.mkCircle c a 1 | throw "no circle"
      let w := a.smul (r / (← rootOf "a torus's axis" (a.dot a)))
      let co := -(R / r)
      let si ← rootOf "where a torus meets its axis" (1 - co * co)
      let g := Curve.circle (c + u.smul R) (u.cross a) (u.smul r) w (r * r)
      let g := if si.isZero then Curve.circle (c + u.smul R) (u.cross a) (u.smul (-r)) (-w) (r * r) else g
      let e ← edge g (if si.isZero then none else some (.turn co (-si), .turn co si))
      return [(e, true), (e, false)]
    let .circle _ _ u _ _ ← Curve.mkCircle c a ((R + r) * (R + r)) | throw "no circle"
    let len ← rootOf "a torus's axis" (a.dot a)
    let outer := Curve.circle c a u ((a.cross u).smul len.inv) ((R + r) * (R + r))
    -- The second seam goes around the tube where the outer circle starts, up its outer side.
    let tube := Curve.circle (c + u.smul (R / (R + r))) (u.cross a) (u.smul (r / (R + r))) (a.smul (r / len)) (r * r)
    let e ← edge outer none
    let t ← edge tube none
    return [(e, true), (t, true), (e, false), (t, false)]
  | _ => refuse .unsupported "a whole surface without end"

/-- The seam of a horn torus's face from its one circle to the point where the horn closes. Nothing else
determines which of the two arcs from the circle to that point the face takes, since both end there. -/
def hornSeam (f : Face) (loops : List (List Coedge)) : W (List (Nat × Bool)) := do
  let .torus c a R r := f.surf | return []
  if R ≠ r || loops.length ≠ 1 then return []
  if loops.flatten.any (·.edge.ends.isSome) then return []
  let [span] ← ({ f with loops := loops } : Face).ringSpans | return []
  let some e := span.first.or span.last | return []
  let up := span.first.isSome
  let p := e.edge.curve.point (.turn 1 0)
  let h := a.dot (p - c) / a.dot a
  let w := p - c - a.smul h
  let dir := w.smul (← rootOf "a horn's circle" (w.dot w)).inv
  let k := a.smul (← rootOf "a torus's axis" (a.dot a)).inv
  let m := c + dir.smul R
  let (x, y) := if up then span.start else span.stop
  let u := p - m
  let on := (k.smul x - dir.smul y).smul r
  let on := if up then on else -on
  let (co, si) := turnFrom span.start span.stop
  let g := Curve.circle m (u.cross on) u on (r * r)
  let n ← edge g (some (.turn 1 0, .turn co si))
  return [(n, true), (n, false)]

/-- The profile of a two-sheet hyperboloid from the vertex on the side of `p` to `p`.
For the axial distance `h` from the middle and the vertex distance `d`, the parameter
is `t = (h + √(h² - d²)) / d`. Axial and radial coordinates are proportional to
`t + 1/t` and `t - 1/t` respectively. -/
def sheetProfile (s : Surf) (p : P3) : Res (Curve × Curve.At × Curve.At) := do
  let .quad c a b q k := s | refuse .unsupported "a profile needs a quadric" [.surf s]
  unless k.sign > 0 && (q * q - 4 * b * k).sign > 0 do
    refuse .unsupported "a profile needs two sheets" [.surf s]
  let o := c - a.smul (q / (2 * k))
  let d ← rootOf "a hyperboloid's vertex" ((q * q - 4 * b * k) / (4 * k * k))
  let h := a.dot (p - o) / a.dot a
  unless d.lt h.abs do refuse .unsupported "a sheet with no height" [.surf s]
  let r ← rootOf "a hyperboloid's meridian" (h * h - d * d)
  let u := a.smul (if h.sign > 0 then d / 2 else -(d / 2))
  let v := (p - o - a.smul h).smul (d / (2 * r))
  return (.bow o (u + v) (u - v) true, .t 1, .t ((h.abs + r) / d))

/-- Revolve the profile as far as the widest rim of this patch. -/
private def sheetSurface (f : Face) (n : P3) : W Nat := do
  -- Put the parameter seam in the gap outside the outer arc. A seam coinciding
  -- with a meridian leaves its angle ambiguous between zero and a full turn.
  let points ← f.loops.flatten.filterMapM fun e => do
    let .circle .. := e.edge.curve | return none
    let some t := (match e.edge.ends with
      | some (.turn x y, .turn u v) => between (u, v) (x, y)
      | _ => some (1, 0))
      | refuse .unsupported "no angle outside the rim of a sheet" [.surf f.surf]
    return some (e.edge.curve.point (.turn t.1 t.2))
  let some p := points.head? | refuse .unsupported "a sheet with no rim" [.surf f.surf]
  let p := points.foldl (fun x y => if (n.dot (x - y)).sign > 0 then y else x) p
  let (g, a, b) ← sheetProfile f.surf p
  let (shoulder, w2) := g.shoulder a b
  let tip := g.point a
  turnedOn tip (-n) (← conic tip shoulder p w2)

/-- A cap becomes two patches for writing. Its two arcs also replace the circle
on the adjoining face. Both patches use the same two meridian edges. -/
private structure Cap where
  rim : Nat
  arcs : Edge × Edge
  sides : Edge × Edge
  patches : List Face

/-- Split a complete rim. A hole reaching the vertex supplies the inner arc of
one patch and the sides of the other. For holes away from the vertex choose
two clear meridians, opposite when possible. -/
private def splitCap (b : Brep) (f : Face) (rim : Coedge) (notches holes : List (List Coedge)) : Res Cap := do
  let .circle o a u v _ := rim.edge.curve | refuse .unsupported "a cap with no circular rim" [.surf f.surf]
  let some i := rim.number b | refuse .unsupported "a missing rim" [.surf f.surf]
  let at_ := fun (p : P3) => do
    let (x, y) := (u.dot (p - o), v.dot (p - o))
    let len ← rootOf "the direction of a cap's seam" (x * x + y * y)
    if len.isZero then refuse .unsupported "a rim direction on the axis" [.surf f.surf]
    return (x / len, y / len)
  let arcs ← holes.flatten.filterMapM fun e => do
    let .circle _ n .. := e.edge.curve | return none
    let some (l, r) := e.edge.ends | refuse .unsupported "a whole circle across a cap's seam" [.surf f.surf]
    let (x, y) := (← at_ (e.edge.curve.point l), ← at_ (e.edge.curve.point r))
    return some (if (a.dot n).sign > 0 then (x, y) else (y, x))
  let free := fun t => arcs.all fun (x, y) => turnLt (turnFrom x y) (turnFrom x t)
  let (x, y, inner, rest) ← match notches with
    | [] => do
      if holes.isEmpty then pure ((1, 0), (-1, 0), [], []) else
        let stops := sortBy turnLt (arcs.flatMap fun (x, y) => [x, y])
        let gaps := stops.zip (stops.drop 1 ++ stops.take 1)
        let some (x, z) := gaps.findSome? fun (l, r) => ((between l r).filter free).map (·, r)
          | refuse .unsupported "no straight seam to the vertex of a cap misses its holes" [.surf f.surf]
        let opposite := (-x.1, -x.2)
        let some y := if free opposite then some opposite else between x z
          | refuse .unsupported "no second seam to the vertex of a cap" [.surf f.surf]
        pure (x, y, [], [])
    | [hole] => do
      let (before, after) := hole.span fun e => !(e.edge.curve matches .circle ..)
      let arc :: after := after | refuse .unsupported "a cut to the vertex with no rim" [.surf f.surf]
      let some (p, q) := arc.ends | refuse .unsupported "a closed cut to the vertex" [.surf f.surf]
      let rest := after ++ before
      let (x, y) := (← at_ q, ← at_ p)
      unless rest.all (·.edge.curve matches .bow ..) && free x && free y do
        refuse .unsupported "a cut to the vertex without two clear meridians" [.surf f.surf]
      pure (x, y, [arc], rest)
    | _ => refuse .unsupported "several cuts meeting at the vertex of a cap" [.surf f.surf]
  let side := fun (t : Surd × Surd) (start : Option P3) => do
    let p := rim.edge.curve.point (.turn t.1 t.2)
    let (g, tip, stop) ← sheetProfile f.surf p
    let some from_ := start.elim (some tip) g.at?
      | refuse .unsupported "a cap's seam missing a corner" [.surf f.surf]
    return (⟨g, some (from_, stop), [], none⟩ : Edge)
  let ends := inner.head?.bind Coedge.ends
  let l ← side x (ends.map (·.2))
  let r ← side y (ends.map (·.1))
  let arc := fun (x y : Surd × Surd) =>
    { rim.edge with ends := some (.turn x.1 x.2, .turn y.1 y.2), tips := none }
  -- Traverse each outer arc in the sense of the rim and the inner arc in
  -- the opposite sense. Each shared meridian runs once in each direction.
  let (i₁, i₂) := if rim.fwd then (x, y) else (y, x)
  let (first, second) := (arc i₁ i₂, arc i₂ i₁)
  let one := [⟨first, rim.fwd⟩, ⟨r, false⟩] ++ inner ++ [⟨l, true⟩]
  let two := [⟨second, rim.fwd⟩, ⟨l, false⟩] ++ rest ++ [⟨r, true⟩]
  let placed ← holes.mapM fun h => do
    let some (p, _) := h.head?.bind Coedge.ends | refuse .unsupported "a cap hole with no corner" [.surf f.surf]
    return (turnLt (turnFrom i₁ (← at_ p)) (turnFrom i₁ i₂), h)
  let (left, right) := placed.partition (·.1)
  return ⟨i, (first, second), (l, r), [{ f with loops := one :: left.map (·.2) },
    { f with loops := two :: right.map (·.2) }]⟩

/-- A sector whose outer boundary meets the vertex is already closed.
An inner boundary there still leaves the outer circle to split. -/
private def cap? (b : Brep) (f : Face) : Res (Option Cap) := do
  let some n := f.sheetNormal? | return none
  let .quad c a .. := f.surf | return none
  -- The maximum height is on a rim. A section aslant could reach it between ends,
  -- and we cannot use the sweep of a rim for the angle of such an edge.
  for e in f.loops.flatten do
    let ok := match e.edge.curve with
      | .circle o b .. => a.parallel b && ((o - c).cross a).isZero
      | .bow o u v _ => let m := u.cross v; (m.dot a).isZero && (m.dot (o - c)).isZero
      | _ => false
    unless ok do refuse .unsupported "a hyperboloid cut aslant needs a separate profile bound" [.surf f.surf]
  let reaches := fun (loop : List Coedge) => loop.any fun e => e.ends.any fun (p, q) =>
    let (u, v) := ((p - c).cross a, (q - c).cross a)
    u.isZero || (e.edge.curve matches .bow ..) && (u.dot v).sign < 0
  let outer :: holes := f.loops | return none
  if reaches outer then return none
  let (notches, holes) := holes.partition reaches
  if notches.isEmpty then
    let turn := Val.sum (f.loops.flatten.map (Face.turnAbout n))
    unless ← windsOf "whether a sheet covers its vertex" turn do return none
  let [rim] := outer | refuse .unsupported "a cap with a seam across a divided rim" [.surf f.surf]
  if rim.edge.ends.isSome then refuse .unsupported "a cap whose seam does not start on a full circle" [.surf f.surf]
  return some (← splitCap b f rim notches holes)

/-- Each connected region contributes its geometry once, even if written as
several faces. A split cap also records the vertex inside its rim. -/
private structure Patch where
  face : Face
  source : Option Face
  tip : Option P3 := none

/-- The connected patches and their common edge table for STEP alone. -/
private def patches (b : Brep) : Res (Brep × List (Face × List Patch)) := do
  let faces ← b.faces
  let grouped ← faces.mapM fun f => do
    let groups ← if f.loops.isEmpty then pure [[]] else partsOf f
    groups.mapM fun loops => do
      let part := { f with loops }
      return (part, ← cap? b part)
  let caps := grouped.flatten.filterMap (·.2)
  if caps.isEmpty then
    return (b, faces.zip (grouped.map fun g => g.map fun (f, _) => { face := f, source := some f }))
  let rims := caps.map fun c => (c.rim, c.arcs)
  for c in caps do
    unless (rims.lookup c.rim).any fun (a, b) =>
        a.ends == c.arcs.1.ends || b.ends == c.arcs.1.ends do
      refuse .unsupported "two caps need different seams" (c.patches.map (.surf ·.surf))
  let replace := fun (e : Coedge) =>
    match (e.number b).bind (rims.lookup ·) with
    | some (x, y) => if e.fwd then [⟨x, true⟩, ⟨y, true⟩] else [⟨y, false⟩, ⟨x, false⟩]
    | none => [e]
  let edges := b.edges.zipIdx.flatMap fun (e, i) =>
    match rims.lookup i with
    | some (x, y) => [x, y]
    | none => [e]
  let parts : List (List Patch) := grouped.map fun group =>
    group.flatMap fun (f, cap) => match cap with
      | some c => c.patches.zipIdx.map fun (p, j) =>
        if j = 0 then ⟨p, some f, some (c.sides.1.curve.point (.t 1))⟩ else { face := p, source := none }
      | none => [{ face := { f with loops := f.loops.map (·.flatMap replace) }, source := some f }]
  return ({ b with edges := edges ++ caps.flatMap fun c => [c.sides.1, c.sides.2] }, faces.zip parts)

structure Made where
  entity : Nat
  edges : List Nat
  /-- A third of the integral of `x · n` over it, when known. -/
  volume : Option Val
  box : Option Box
  source : Option Face

def boxOf (l : List Box) : Option Box := match l with | b :: rest => some (rest.foldl Box.join b) | [] => none

/-- A point of a shell, including a shell with no edge. The centre of a
cavity could lie on an island of material, so use its boundary. -/
private def shellPoint (f : Face) : Option P3 := do
  unless f.loops.isEmpty do
    return ← f.loops.flatten.findSome? fun e =>
      (e.ends.map (·.1)).or (e.edge.curve.frame?.map fun (c, u, _) => c + u)
  match f.surf with
  | .sphere c r2 => return c + vec (← r2.root?) 0 0
  | .egg c u .. => return c + u
  | .torus c a R r => return (← (Curve.mkCircle c a ((R + r) * (R + r))).toOption).point (.turn 1 0)
  | .quad c a p q s =>
    let h := -(q / (2 * s))
    return (← (Curve.mkCircle (c + a.smul h) a (p + q * h + s * h * h)).toOption).point (.turn 1 0)
  | _ => none

/-- Test a transverse hit against the original trimming loops. A plane and
each sheet of a two-sheet hyperboloid admit a one-to-one projection. -/
private def onRegion (f : Face) (p : P3) : Option Bool := do
  if let .cyl _ a _ := f.surf then
    let heights ← f.loops.mapM fun l => do
      let [e] := l | none
      let .circle c n .. := e.edge.curve | none
      guard (a.parallel n && e.edge.ends.isNone)
      return (a.dot (p - c)).sign
    let [x, y] := heights | none
    guard (x != 0 && y != 0)
    return x != y
  if let some n := f.sheetNormal? then
    if (n.dot (f.surf.grad p)).sign < 0 then return false
  let n ← match f.surf with
    | .plane n _ => some n
    | _ => f.sheetNormal?
  guard (f.loops.flatten.all fun e => e.edge.curve matches .line .. | .circle .. | .ellipse ..)
  let reaches ← f.loops.mapM fun l => (goesRound n l p).toOption
  return (reaches.filter id).length % 2 == 1

/-- Count intersections of a ray with the shell. Avoid tangencies, hits on
shared edges and directions requiring an unsupported trimming test. -/
private def encloses (faces : List Face) (p : P3) : Option Bool := do
  if let [f] := faces then
    if f.loops.isEmpty then
      let s := f.surf.side p
      guard (s != 0)
      return s < 0
  guard (faces.all (·.surf.second))
  let cast := fun (d : P3) => (do
    let mut odd := false
    for f in faces do
      let some ts ← ((Curve.line p d).meetsSquare f.surf).toOption | none
      for t in ts do
        let .t t := t | none
        if t.sign < 0 then continue
        let x := p + d.smul t
        guard (!(d.dot (f.surf.grad x)).isZero)
        guard (!faces.any fun g => g.surf != f.surf && g.surf.side x == 0)
        if ← onRegion f x then
          guard (t.sign > 0)
          odd := !odd
    return odd : Option Bool)
  let axes := faces.filterMap Face.sheetNormal?
  let ways := [vec 1 0 0, vec 0 1 0, vec 0 0 1, vec 1 2 3, vec 3 (-1) 2, vec 2 3 (-1)]
  return ← ((axes ++ ways).flatMap fun d => [d, -d]).findSome? cast

/-- A box that holds the whole of a face, or `none` where none is shown to. A sphere, a torus and an ellipsoid have one
whatever part of them the face is. On a plane, a cylinder or a cone, a line of the surface through a point of the face
runs both ways to its edges, or to the cone's apex, so that a box of those holds the face. The ends of an arc do not
bound it, and points traced along a curve do not either: an arc gets the box of its whole curve, and a traced one
none. -/
private def faceBox? (f : Face) : Option Box := do
  match f.surf with
  | .sphere c r2 => return (Box.point c).grow (← (Iv.ofSurd r2).sqrt?).hi
  | .torus c _ R r => return (Box.point c).grow (up (R.abs + r))
  | .egg c u v w => return (Box.point c).grow (← (Iv.ofSurd (u.dot u + v.dot v + w.dot w)).sqrt?).hi
  | .plane .. | .cyl .. | .cone .. | .tube .. =>
    let tip := match f.surf with | .cone c .. => [Box.point c] | _ => []
    let edges ← f.loops.flatten.mapM fun e => match e.edge.curve, e.ends with
      | .traced _, _ => none
      | .line .., some (p, q) => some ((Box.point p).join (Box.point q))
      | g, _ => g.box?
    guard !edges.isEmpty
    boxOf (tip ++ edges)
  | _ => none

/-- Whether the point `p` is shown to lie outside a box. -/
private def outside (p : P3) (l : Box) : Bool :=
  let past := fun (x : Surd) (lo hi : Rat) => let i := Iv.ofSurd x; hi < i.lo || i.hi < lo
  past p.x l.lo.1 l.hi.1 || past p.y l.lo.2.1 l.hi.2.1 || past p.z l.lo.2.2 l.hi.2.2

private structure Shell where
  entity : Nat
  volume : Option Val
  faces : List Face

/-- A box that holds a whole shell, where each of its faces has one. What a closed shell surrounds is in it too. -/
private def Shell.box? (s : Shell) : Option Box := (s.faces.mapM faceBox?).bind boxOf

/-- A connected cavity lies inside one or more disjoint, nested outer
boundaries. The innermost has the least volume. A box can neither
distinguish a bracket from a block nor prove containment in a ring. It
does show that a shell surrounds nothing outside it. -/
private def owner (outer : List Shell) (h : Shell) : Res Nat := do
  let larger ← outer.filterM fun o => do
    let (some v, some w) := (h.volume, o.volume) | return true
    return (← signOf "which of two shells is the larger" (w + v)) > 0
  -- Every cavity in a closed bounded solid has a surrounding boundary.
  -- If there is only one possibility, no point test is needed.
  if let [o] := larger then return o.entity
  let some p := h.faces.findSome? shellPoint
    | refuse .unsupported "no boundary point for placing a cavity" (h.faces.map (.surf ·.surf))
  let larger := larger.filter fun o => !o.box?.any (outside p)
  if let [o] := larger then return o.entity
  let fit := larger.filterMap fun o => match encloses o.faces p with
    | some false => none
    | test => some (o, test.isSome)
  let first :: rest := fit | refuse .unsupported "no solid surrounds a cavity" (h.faces.map (.surf ·.surf))
  let (o, certain) ← rest.foldlM (init := first) fun best next => do
    let (some a, some b) := (best.1.volume, next.1.volume)
      | refuse .unsupported "unknown volume of a possible shell around a cavity"
    return if (← signOf "which of two shells is the larger" (b - a)) > 0 then best else next
  -- An unresolved smaller shell may be the true owner. A larger one
  -- cannot interfere once containment in the smaller one is known.
  if !rest.isEmpty && !certain then
    refuse .unsupported "cannot tell which solid surrounds a cavity" (o.faces.map (.surf ·.surf))
  return o.entity

def body (b : Brep) : W (List Nat) := do
  let (b, grouped) ← patches b
  let corners := b.vertices (grouped.flatMap fun (_, group) => group.map (·.face))
  let edges ← b.edges.zipIdx.mapM fun (e, i) => do
    let which := fun (j : Nat) => match corners.find? (·.2.contains j) with
      | some (p, _) => (corners.filter (·.1 == p)).findIdx (·.2.contains j)
      | none => 0
    edge e.curve e.ends e.tips (which (2 * i), which (2 * i + 1))
  let number := fun (c : Coedge) => (c.number b).bind (edges[·]?)
  let mut made : List Made := []
  for (f, group) in grouped do
    for ⟨part, source, tip⟩ in group do
      let loops := part.loops
      if let .plate c u w s := f.surf then
        let written ← loops.mapM fun l => l.mapM fun e => do
          let some n := number e | throw "an edge not written"
          return (n, e.fwd)
        -- Its edge runs around the side it has, as seen from outside it.
        let about : Curve → Option P3 := fun | .beside _ u w _ => some (u.cross w) | g => g.frame?.map fun (_, u, w) => u.cross w
        let sides := match loops.flatten.head?.map fun e => (e, about e.edge.curve) with
          | some (e, some n) => [((n.dot (u.cross w)).sign > 0) == (e.fwd == f.out)]
          | _ => [true, false]
        let m ← part.measure
        let third := Val.ofSurd (Surd.ofRat (1 / 3)) * ((V3.of m.centre).dot m.vector + m.about)
        for (n, own) in ← plateFaces c u w s f.out sides written do
          let box := Solid.Surf.huskBox c u w false s
          made := ⟨n, own, if own.length > 1 then some third else some 0, some box, source⟩ :: made
        continue
      let mut own : List Nat := []
      let mut bounds : List Nat := []
      if loops.isEmpty then
        let l ← seams f.surf
        own := l.map (·.1)
        bounds := [← put ("FACE_OUTER_BOUND(''," ++ ref (← loop l) ++ ",.T.)")]
      for l in loops do
        let l' ← l.mapM fun c => do
          let some n := number c | throw "an edge not written"
          return (n, c.fwd)
        let l' := l' ++ (← hornSeam f loops)
        own := own ++ l'.map (·.1)
        bounds := bounds ++ [← put ((if bounds.isEmpty && loops.length = 1 then "FACE_OUTER_BOUND(''," else "FACE_BOUND(''," ) ++
          ref (← loop l') ++ ",.T.)")]
      let some_ := loops.flatten.findSome? fun e =>
        (e.ends.map (·.1)).or (e.edge.curve.frame?.map fun (c, u, _) => c + u)
      let (s, inward) ← if let some n := part.sheetNormal? then pure (← sheetSurface part n, false)
      else if let .eave c u w a := f.surf then
        -- Its normal points out of its interior when taken as around the ellipse and then up.
        let l := (loops.flatten.filterMap fun e => match e.edge.curve with
          | .beside o .. | .ellipse o .. => some (a.dot (o - c) / a.dot a)
          | _ => none).mergeSort fun x y => (x - y).sign ≤ 0
        let [h, k] := l | refuse .unsupported "a slope round an ellipse that does not end above and below"
        pure (← slope c u w a h k, decide (((u.cross w).dot a).sign < 0))
      else if let .bead c u w a outer := f.surf then
        -- This is the half it lies in, above or below the ellipse. Around the ellipse then up points out of it where it is
        -- inside that half.
        let ends := loops.flatten.filterMap fun e => match e.edge.curve with
          | .beside o .. => some (a.dot (o - c)).sign
          | _ => none
        let a := if ends.any (· > 0) then a else -a
        pure (← beading c u w a outer (ends.length == 2), decide (((u.cross w).dot a).sign < 0) != outer)
      else surface some_ ((f.loops.flatten.flatMap (Coedge.trail · |>.dropLast)).toArray.map fun p => ⟨p.x, p.y, p.z⟩) f.surf
      let n ← put ("ADVANCED_FACE(''," ++ refs bounds ++ "," ++ ref s ++ "," ++ tf (f.out != inward) ++ ")")
      let some original := source | do
        made := ⟨n, own, some 0, none, none⟩ :: made
        continue
      let third := (original.measure.toOption).map fun m =>
        Val.ofSurd (Surd.ofRat (1 / 3)) * ((V3.of m.centre).dot m.vector + m.about)
      let round := fun (o : P3) (r2 : Surd) => do
        let some r := (Iv.ofSurd r2).sqrt? | throw "a round face whose radius squared is below zero"
        return some ((Box.point o).grow r.hi)
      let box ← match f.surf, original.loops with
        | .sphere c r2, _ => round c r2
        | .torus c _ R r, _ => pure <| some ((Box.point c).grow (up (R.abs + r)))
        | .husk c u _ w long s, [] => pure <| some (Solid.Surf.huskBox c u w long s)
        | .quad c a p q s, [] =>
          let m := p - q * q / (4 * s)
          round (c + a.smul (-(q / (2 * s)))) (m - m / s * a.dot a)
        | _, _ => pure <| boxOf ((tip.map Box.point).toList ++ original.loops.flatten.filterMap fun e => match e.ends with
          | some (p, q) => some ((Box.point p).join (Box.point q))
          | none => e.edge.curve.box?)
      made := ⟨n, own, third, box, source⟩ :: made
  let groups := shells made.length (made.map fun m => (m.entity, m.edges))
  let found ← groups.mapM fun g => do
    let own := made.filter fun m => g.contains m.entity
    let n ← put ("CLOSED_SHELL(''," ++ refs g ++ ")")
    let shell : Shell := ⟨n, (own.mapM fun (m : Made) => m.volume).map Val.sum, own.filterMap (·.source)⟩
    return (shell, boxOf (own.filterMap (·.box)))
  let holds := fun (a b : Option Box) => match a, b with
    | some a, some b => a.lo.1 ≤ b.lo.1 && a.lo.2.1 ≤ b.lo.2.1 && a.lo.2.2 ≤ b.lo.2.2 &&
        b.hi.1 ≤ a.hi.1 && b.hi.2.1 ≤ a.hi.2.1 && b.hi.2.2 ≤ a.hi.2.2
    | _, _ => false
  -- A shell faces inward if its volume is negative. If the volume is unknown, the shell must be
  -- simple, which means alone or not contained in any other shell's box.
  let signed ← found.mapM fun (shell, box) => do
    if let some v := shell.volume then return (shell, decide ((← signOf "which way a shell faces" v) > 0))
    if found.any fun (other, b) => other.entity ≠ shell.entity && holds b box then
      refuse .unsupported "a shell within another, of no known volume"
    return (shell, true)
  let (outer, hollow) := signed.partition (·.2)
  let outer := outer.map (·.1)
  let homes ← hollow.mapM fun (h, _) => do return (← owner outer h, h.entity)
  outer.mapM fun o => do
    match (homes.filter (·.1 = o.entity)).map (·.2) with
    | [] => put ("MANIFOLD_SOLID_BREP(''," ++ ref o.entity ++ ")")
    | voids =>
      let l ← voids.mapM fun v => put ("ORIENTED_CLOSED_SHELL('',*," ++ ref v ++ ",.T.)")
      put ("BREP_WITH_VOIDS(''," ++ ref o.entity ++ "," ++ refs l ++ ")")

/-- `wrap name body` wraps what `body` writes in a complete STEP file. -/
def wrap (name : String) (body : W (List Nat)) : Res String := do
  let all : W Unit := do
    let solids ← body
    let axes ← frame (vec 0 0 0) (vec 0 0 1) (vec 1 0 0)
    let rep ← put ("ADVANCED_BREP_SHAPE_REPRESENTATION('" ++ name ++ "'," ++ refs (axes :: solids) ++ ",#9)")
    let product ← put ("PRODUCT('" ++ name ++ "','" ++ name ++ "','',(#3))")
    let _ ← put ("PRODUCT_RELATED_PRODUCT_CATEGORY('part',$,(" ++ ref product ++ "))")
    let formed ← put ("PRODUCT_DEFINITION_FORMATION('',''," ++ ref product ++ ")")
    let defined ← put ("PRODUCT_DEFINITION('design',''," ++ ref formed ++ ",#4)")
    let shape ← put ("PRODUCT_DEFINITION_SHAPE('',''," ++ ref defined ++ ")")
    let _ ← put ("SHAPE_DEFINITION_REPRESENTATION(" ++ ref shape ++ "," ++ ref rep ++ ")")
  let (_, s) ← all.run {}
  let head := "ISO-10303-21;\nHEADER;\nFILE_DESCRIPTION((''),'2;1');\nFILE_NAME('" ++ name ++
    "','',(''),(''),'leancad','leancad','');\n" ++
    "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 1 1 1 1 }'));\nENDSEC;\nDATA;\n" ++
    "#1=APPLICATION_CONTEXT('core data for automotive mechanical design processes');\n" ++
    "#2=APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2000,#1);\n" ++
    "#3=PRODUCT_CONTEXT('',#1,'mechanical');\n#4=PRODUCT_DEFINITION_CONTEXT('part definition',#1,'design');\n" ++
    "#5=(LENGTH_UNIT() NAMED_UNIT(*) SI_UNIT(.MILLI.,.METRE.));\n" ++
    "#6=(NAMED_UNIT(*) PLANE_ANGLE_UNIT() SI_UNIT($,.RADIAN.));\n" ++
    "#7=(NAMED_UNIT(*) SI_UNIT($,.STERADIAN.) SOLID_ANGLE_UNIT());\n" ++
    "#8=UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(1.E-7),#5,'distance_accuracy_value','confusion accuracy');\n" ++
    "#9=(GEOMETRIC_REPRESENTATION_CONTEXT(3) GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#8)) GLOBAL_UNIT_ASSIGNED_CONTEXT((#5,#6,#7)) REPRESENTATION_CONTEXT('','3D'));\n"
  let data := s.lines.toList.zipIdx.map fun (l, i) => ref (first + i) ++ "=" ++ l ++ ";\n"
  return head ++ String.join data ++ "ENDSEC;\nEND-ISO-10303-21;\n"

/-- Bodies in one file, where no two share an edge or a vertex. -/
def file (name : String) (l : List Brep) : Res String := do
  if l.any (!·.closed) then refuse .unclosed "an edge without a face on each side"
  if l.all fun b => b.edges.isEmpty && b.whole.isEmpty then throw "nothing is left of it"
  wrap name do return (← l.mapM fun b => do modify ({ · with points := [] }); body b).flatten

end LeanKernel.Step

/-- Solids as a STEP file, each as its own body, as `Solid.unite` leaves them. -/
def LeanKernel.Solid.steps (l : List LeanKernel.Solid) (name : String) : LeanKernel.Res String := do
  LeanKernel.Step.file name (← l.mapM Brep.make)

/-- A recipe's solid as a STEP file. -/
def LeanKernel.Solid.step (s : LeanKernel.Solid) (name : String) : LeanKernel.Res String := steps [s] name
