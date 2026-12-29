import LeanKernel.Checked
import LeanKernel.Tight
import LeanKernel.Ops
import LeanKernel.Fit
import LeanKernel.Reread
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
* `Step.checked`: a complete file, and what its check against the solids leaves open.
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
  /-- What the edges and faces written so far stand for. -/
  book : Reread.Ledger := {}

/-- The writer, which holds the file so far or the reason there is none. -/
abbrev W := StateT State Res

/-- The number of the first entity after the header's own entities. -/
def first : Nat := 10

/-- The entities written so far. -/
private def State.text (s : State) : String :=
  String.join (s.lines.toList.zipIdx.map fun (l, i) => s!"#{first + i}={l};\n")

def put (text : String) : W Nat := fun s =>
  -- We destructure the state so that the line is added to it in place, not to a copy.
  match s with
  | ⟨lines, points, known, book⟩ =>
    if ["CART", "DIRE", "VECT", "AXIS"].contains (text.take 4).toString then
      match known[text]? with
      | some n => .ok (n, ⟨lines, points, known, book⟩)
      | none => let n := first + lines.size; .ok (n, ⟨lines.push text, points, known.insert text n, book⟩)
    else let n := lines.size; .ok (first + n, ⟨lines.push text, points, known, book⟩)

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
  let some (m, p) := ((List.range d).map (· + 1)).findSome? fun m => (poles m).map fun p => (m, p) | refuse .unsupported "a curve in parts that do not meet"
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
  if p.isZero then refuse .invalid "a direction of no length"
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
size: a few digits short of float precision. The spline of a crossing, a trace or a parallel of an ellipse then keeps to the two
surfaces it lies on within a hundredth of the accuracy that a file states, which `.github/step.py` checks at points along it. -/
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
      let some (a, b) := ends | refuse .unsupported "a conic with no ends"
      let (shoulder, w2) := g.shoulder a b
      conic ((tips.map (·.1)).getD (g.point a)) shoulder ((tips.map (·.2)).getD (g.point b)) w2
    | .cube .. => do
      let some (.t a, .t b) := ends | refuse .unsupported "a cubic with no ends"
      cubed (g.poles a b)
    | .traced h => do
      let some (.t a, .t b) := ends | refuse .unsupported "an arc with no ends"
      let pt := fun (p : F3) => (⟨p.x, p.y, p.z⟩ : Net.Pt)
      let tip := fun (f : P3 × P3 → P3) (x : Curve.At) => pt (P3.float ((tips.map f).getD (g.point x)))
      let size := h.knots.foldl (fun m (p, _) => max m (pt (P3.float p) - pt (h.at_ 0).1).len) 0
      let l := Net.fit (fun a b t => some (pt (h.on a b t))) (fitTol size) (Surd.float a) (Surd.float b)
      Net.putChain (l.modify 0 (·.set! 0 (tip (·.1) (.t a))) |>.modify (l.size - 1) fun p => p.set! (p.size - 1) (tip (·.2) (.t b))) (fitTol size)
    | .tubed _ _ al => do
      let some (x, y) := ends | refuse .unsupported "a crossing's piece with no ends"
      let some on := tubedPiece al x y | refuse .unsupported "a crossing's piece with no ends"
      let pt := fun (p : P3) => let p := P3.float p; (⟨p.x, p.y, p.z⟩ : Net.Pt)
      let size := (pt (g.point x) - pt (g.point y)).len + (pt al.f).len
      -- As `fitted` does, but with the curve's own points, which are found exactly but for the last few digits.
      let l := Net.fit (fun a b t => (on (floatRat ((a + (b - a) * t) / 1048576))).map pt) (fitTol size) 0 1048576
      if l.isEmpty then refuse .unsupported "a crossing's piece that is not there"
      Net.putChain (l.modify 0 (·.set! 0 (pt (g.point x))) |>.modify (l.size - 1) fun p => p.set! (p.size - 1) (pt (g.point y))) (fitTol size)
    | .crossed _ _ al => do
      let some (x, y) := ends | refuse .unsupported "a crossing's piece with no ends"
      let some on := al.floatPiece x y | refuse .unsupported "a crossing's piece with no ends"
      let pt := fun (p : F3) => (⟨p.x, p.y, p.z⟩ : Net.Pt)
      let size := (pt (P3.float (g.point x)) - pt (P3.float (g.point y))).len + (pt (P3.float al.e)).len
      let l := fitted (fun t => pt (on t)) (fitTol size)
      Net.putChain (l.modify 0 (·.set! 0 (pt (P3.float (g.point x)))) |>.modify (l.size - 1) fun p => p.set! (p.size - 1) (pt (P3.float (g.point y)))) (fitTol size)
  let (a, b) := ends.getD (.turn 1 0, .turn 1 0)
  put ("EDGE_CURVE(''," ++ ref (← vertex ((tips.map (·.1)).getD (g.point a)) which.1) ++ "," ++
    ref (← vertex ((tips.map (·.2)).getD (g.point b)) which.2) ++ "," ++ ref c ++ ",.T.)")

def tf (b : Bool) : String := if b then ".T." else ".F."

/-- The loop of the `edges`, each with whether it is run forward. Where it runs along a seam to the axis and back, it starts at the
axis: Open CASCADE finds the point there for certain only at the loop's first vertex, and otherwise may leave out the seam. -/
def loop (edges : List (Nat × Bool)) : W Nat := do
  let n := edges.length
  let turns := (List.range n).find? fun i => match edges[i]?, edges[(i + n - 1) % n]? with
    | some (e, x), some (f, y) => e == f && x != y && n > 1
    | _, _ => false
  let l ← (edges.rotateLeft (turns.getD 0)).mapM fun (e, fwd) => put ("ORIENTED_EDGE('',*,*," ++ ref e ++ "," ++ tf fwd ++ ")")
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
  let [p, q] := l | refuse .unsupported "a slope with no ends"
  let up := fun (p : Net.Pt) (h : Surd) => let d := z.smul (Surd.float h); Net.point ⟨p.x + d.x, p.y + d.y, p.z + d.z⟩
  let net ← (p.zip q).toList.mapM fun ((p, q) : Net.Pt × Net.Pt) => do return refs [← up p h, ← up q k]
  put ("B_SPLINE_SURFACE_WITH_KNOTS(''," ++ toString Net.usual ++ ",1,(" ++ String.intercalate "," net ++ "),.UNSPECIFIED.,.F.,.F.,.F.,(" ++
    times ++ "),(2,2),(" ++ knots ++ "),(0.,1.),.UNSPECIFIED.)")

/-- A quarter-circle fillet along an ellipse, up along its `a`, and when `both` holds also from as far below it. Across it
is a rational spline. -/
def beading (c u w a : P3) (outer both : Bool) : W Nat := do
  let (o, x, y, z) := (P3.float c, P3.float u, P3.float w, P3.float a)
  let (l, times, knots) ← followed o x y [0, Surd.float (← Curve.beadOff u a outer)]
  let [p, q] := l | refuse .unsupported "a round with no ends"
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
  let [brim, out] := l | refuse .unsupported "a plate with no brim"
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

/-- A torus that reaches its axis, revolved from the arc on the side of the axis that `d` points to. The arc runs from its lower
end on the axis to its upper one, so its surface has no other point of the circle, which a reader could take a point for. -/
private def turnedArc (c a : P3) (R r : Surd) (d : P3) : W (Nat × Bool) := do
  let d := d.smul (← rootOf "a torus's meridian" (d.dot d)).inv
  let up := a.smul (← rootOf "a torus's axis" (a.dot a)).inv
  -- The cosine and the sine of the angle at the tube's centre from the outermost point to an end.
  let co := -(R / r)
  let si ← rootOf "where a torus meets its axis" (1 - co * co)
  let circle ← put ("CIRCLE(''," ++ ref (← frame (c + d.smul R) (d.cross up) (d.smul co - up.smul si)) ++ "," ++ (← real (Iv.ofSurd r)) ++ ")")
  let turn := if si.isZero then Iv.ofRat 2 * Iv.pi else Iv.ofRat 4 * atan (Iv.ofSurd (si / (1 + co)))
  let arc ← put ("TRIMMED_CURVE(''," ++ ref circle ++ ",(PARAMETER_VALUE(0.)),(PARAMETER_VALUE(" ++ (← real turn) ++ ")),.T.,.PARAMETER.)")
  return (← turnedOn c a arc, false)

/-- The span of the numbers `l`, and a twentieth more at each end. -/
private def spanned (l : Array Float) : Rat × Rat :=
  let (lo, hi) := (l.foldl min l[0]!, l.foldl max l[0]!)
  let more := (hi - lo) / 20
  (floatRat (lo - more), floatRat (hi + more))

/-- The piece of a turned cubic's profile that a face is on, from `lo` to `hi`, and whether it reaches the axis at each. -/
private structure LatheArc where
  c : P3
  a : P3
  o : Surd × Surd
  g : Surd × Surd
  k : Surd × Surd
  b : Surd
  lo : Surd
  hi : Surd
  low : Bool
  high : Bool

/-- The part of a turned cubic that the points `passed` are on, extended past them to where it reaches the axis, where a face of
it may close. -/
private def latheArc (c a : P3) (o g k : Surd × Surd) (b : Surd) (passed : Array F3) : Res LatheArc := do
  let fl := Surd.float
  let (af, det) := (P3.float a, g.1 * k.2 - g.2 * k.1)
  let ts := passed.toList.map fun p =>
    let d := p - P3.float c
    let h := d.dot af / af.dot af
    let q := (F3.len (d - af.smul h) - fl o.1, h - fl o.2)
    let (x, y) := ((q.1 * fl k.2 - q.2 * fl k.1) / fl det, (fl g.1 * q.2 - fl g.2 * q.1) / fl det)
    Surd.ofRat (floatRat ((if y * (x + fl b) < 0 then -1 else 1) * (max x 0).sqrt))
  let rho : Poly := Poly.trim [o.1, b * k.1, g.1, k.1]
  let poles := (solved (rho.degree + 1) rho).toOption.getD []
  let (lo, hi) := (ts.foldl (fun x y => if y.lt x then y else x) (ts.headD 0), ts.foldl (fun x y => if x.lt y then y else x) (ts.headD 0))
  let below := poles.filter (·.lt lo)
  let above := poles.filter (hi.lt ·)
  return ⟨c, a, o, g, k, b, below.foldl (fun x y => if x.lt y then y else x) (below.headD lo),
    above.foldl (fun x y => if y.lt x then y else x) (above.headD hi), !below.isEmpty, !above.isEmpty⟩

/-- The whole profile, on the side of the axis that `d` points to. -/
private def LatheArc.profile (l : LatheArc) (d : P3) : Res Curve := do
  let d := d.smul (← rootOf "a turned cubic's axis" (d.dot d)).inv
  let at_ := fun (x : Surd × Surd) => d.smul x.1 + l.a.smul x.2
  return .cube (l.c + at_ l.o) (at_ l.g) (at_ l.k) l.b

private def LatheArc.written (l : LatheArc) (d : P3) : W (Nat × Bool) := do
  let curve ← cubed ((← l.profile d).poles l.lo l.hi)
  -- It is written with its outside to the right of the cubic's direction, which differs on the two sides of the point
  -- where the cubic crosses itself.
  let m := Surd.float ((l.lo + l.hi) / 2)
  return (← turnedOn l.c l.a curve, (m * m + Surd.float l.b) * Surd.float (l.g.1 * l.k.2 - l.g.2 * l.k.1) > 0)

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
      | _ => refuse .unsupported "a turned conic of another kind"
    return (← turnedOn c a curve, inward)
  | .tube c u w => do
    let d ← put ("VECTOR(''," ++ ref (← direction (u.cross w)) ++ ",1.)")
    return (← put ("SURFACE_OF_LINEAR_EXTRUSION(''," ++ ref (← ellipse c u w) ++ "," ++ ref d ++ ")"), false)
  | .lathe c a o g k b => do return (← (← latheArc c a o g k b (passed.map fun p => ⟨p.x, p.y, p.z⟩)).written (across a))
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
    -- As much of it as the face's edges span, since a reader does not find points on a parabola without ends for certain.
    let n := P3.float (u.cross w)
    let (lo, hi) := spanned (passed.map fun p => (((⟨p.x, p.y, p.z⟩ : F3) - P3.float c).cross (P3.float w)).dot n / n.dot n)
    let (x, y) := (Surd.ofRat lo, Surd.ofRat hi)
    let at_ := fun (t : Surd) => c + u.smul t + w.smul (t * t)
    let g ← conic (at_ x) (c + u.smul ((x + y) / 2) + w.smul (x * y)) (at_ y) 1
    let d ← put ("VECTOR(''," ++ ref (← direction (u.cross w)) ++ ",1.)")
    return (← put ("SURFACE_OF_LINEAR_EXTRUSION(''," ++ ref g ++ "," ++ ref d ++ ")"), false)
  | .horn c u w m => do
    -- It is made of lines from its apex to an ellipse, which uses the nine control points of a circle. This is the ellipse it is
    -- given by, or one a little further out than the face's edges go, or on the other side of the apex if the face is there.
    let n := P3.float (u.cross w)
    let ks := passed.map fun p => ((⟨p.x, p.y, p.z⟩ : F3) - P3.float c).dot n / (P3.float m).dot n
    let far := ks.foldl (fun x y => if y.abs > x.abs then y else x) 0
    if ks.any fun k => k * far < -Tol.side * far * far then refuse .unsupported "a face on both sides of an oblique cone's apex" [.surf (.horn c u w m)]
    let k := if 0 ≤ far && far * 1.0625 ≤ 1 then 1 else Surd.ofRat (floatRat (far * 1.0625))
    let (u, w, m) := (u.smul k, w.smul k, m.smul k)
    let h := root 2 * Surd.ofRat (1 / 2)
    let round : List (Surd × Surd × Surd) := [(1, 0, 1), (1, 1, h), (0, 1, 1), (-1, 1, h), (-1, 0, 1), (-1, -1, h), (0, -1, 1), (1, -1, h), (1, 0, 1)]
    let net ← round.mapM fun (x, y, _) => do return refs [← point c, ← point (c + m + u.smul x + w.smul y)]
    let weights ← round.mapM fun (_, _, k) => do let k ← real (Iv.ofSurd k); return "(" ++ k ++ "," ++ k ++ ")"
    let rows := fun (l : List String) => "(" ++ String.intercalate "," l ++ ")"
    return (← put ("(BOUNDED_SURFACE()B_SPLINE_SURFACE(2,1," ++ rows net ++ ",.UNSPECIFIED.,.F.,.F.,.F.)" ++
      "B_SPLINE_SURFACE_WITH_KNOTS((3,2,2,2,3),(2,2),(0.,0.25,0.5,0.75,1.),(0.,1.),.UNSPECIFIED.)" ++
      "GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_SURFACE(" ++ rows weights ++ ")REPRESENTATION_ITEM('')SURFACE())"),
      (((u.cross w).dot m).sign < 0) != (k.sign < 0))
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
    -- It is written as far as its vectors reach, and further where the face does.
    let near := passed.map fun p =>
      let (x, y, _) := Surf.shares (α := Float) u v w ((⟨p.x, p.y, p.z⟩ : F3) - P3.float c)
      (x, y)
    let span := fun (l : Array Float) => match l.isEmpty with
      | true => ((-1, 1) : Rat × Rat)
      | false => let (lo, hi) := spanned l; (if lo < -1 then lo else -1, if 1 < hi then hi else 1)
    let ((x₀, x₁), (y₀, y₁)) := (span (near.map (·.1)), span (near.map (·.2)))
    let net ← [x₀, x₁].mapM fun x => [y₀, y₁].mapM fun y => at_ (Surd.ofRat x) (Surd.ofRat y)
    let knots := fun (x y : Rat) => do return "(" ++ (← real (Iv.ofRat x)) ++ "," ++ (← real (Iv.ofRat y)) ++ ")"
    return (← put ("B_SPLINE_SURFACE_WITH_KNOTS('',1,1,(" ++ String.intercalate "," (net.map refs) ++
      "),.UNSPECIFIED.,.F.,.F.,.F.,(2,2),(2,2)," ++ (← knots x₀ x₁) ++ "," ++ (← knots y₀ y₁) ++ ",.UNSPECIFIED.)"), ((u.cross v).dot w).sign < 0)
  | s@(.torus c a R r) => do if (R - r).sign < 0 then turnedArc c a R r (across a) else return (← plain s, false)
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
    let sizes := ref f ++ "," ++ (← real (Iv.ofSurd R)) ++ "," ++ (← real (Iv.ofSurd r))
    -- One whose tube touches itself at the centre is the outer side of a torus that crosses itself.
    if (R - r).isZero then put ("DEGENERATE_TOROIDAL_SURFACE(''," ++ sizes ++ ",.T.)") else put ("TOROIDAL_SURFACE(''," ++ sizes ++ ")")
  | _ => refuse .unsupported "a surface not written"

/-- Twice the signed area of a closed polygon in the plane, positive counter-clockwise. -/
def areaF (l : List (Float × Float)) : Float :=
  (l.zip (l.drop 1 ++ l.take 1)).foldl (fun acc (a, b) => acc + (a.1 * b.2 - a.2 * b.1)) 0

/-- A spline surface of degree two both ways, through the control points `net` with the weights `weights`, over the knots `us`
and `vs`, each of which is written once within and three times at the ends. -/
private def biquadratic (net : List (List Nat)) (weights : List (List Rat)) (us vs : List Rat) : W Nat := do
  let rows := fun (l : List String) => "(" ++ String.intercalate "," l ++ ")"
  let number := fun (x : Rat) => real (Iv.ofRat x)
  let times := fun (l : List Rat) => rows (l.zipIdx.map fun (_, i) => if i = 0 || i + 1 = l.length then "3" else "1")
  let knots := fun (l : List Rat) => do return rows (← l.mapM number)
  let weights ← weights.mapM fun l => do return rows (← l.mapM number)
  put ("(BOUNDED_SURFACE()B_SPLINE_SURFACE(2,2," ++ rows (net.map refs) ++ ",.UNSPECIFIED.,.F.,.F.,.F.)" ++
    "B_SPLINE_SURFACE_WITH_KNOTS(" ++ times us ++ "," ++ times vs ++ "," ++ (← knots us) ++ "," ++ (← knots vs) ++ ",.UNSPECIFIED.)" ++
    "GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_SURFACE(" ++ rows weights ++ ")REPRESENTATION_ITEM('')SURFACE())")

/-- The mean and the product of each two neighbours of a list, which are what the control points of a polynomial of degree
two are made of. -/
private def blossoms (l : List Rat) : List (Rat × Rat) :=
  (l.zip (l.drop 1)).map fun (x, y) => ((x + y) / 2, x * y)

/-- The points that the edges of a face pass through, in floats. -/
private def _root_.LeanKernel.Face.passed (f : Face) : Array F3 :=
  (f.loops.flatten.flatMap Coedge.trail).toArray

/-- The part of a paraboloid `ρ² = p + q h` that the face `f` is on, `h` being the distance along `a` from `c` in units of
`|a|`. It is written over a rectangle across its axis, where its height is a polynomial, so it has neither a seam nor a pole. -/
private def bowl (f : Face) (c a : P3) (p q : Surd) : W Nat := do
  let (e, g) := let e := across a; (e, a.cross e)
  let near := f.passed.map (· - P3.float c)
  let along := fun (e : P3) => let e := P3.float e; spanned (near.map fun d => d.dot e / e.dot e)
  let ((x₀, x₁), (y₀, y₁)) := (along e, along g)
  let net ← (blossoms [x₀, x₀, x₁, x₁]).mapM fun (x, xx) => (blossoms [y₀, y₀, y₁, y₁]).mapM fun (y, yy) =>
    point (c + e.smul (Surd.ofRat x) + g.smul (Surd.ofRat y) +
      a.smul ((e.dot e * Surd.ofRat xx + g.dot g * Surd.ofRat yy - p) / q))
  biquadratic net (net.map (·.map fun _ => 1)) [x₀, x₁] [y₀, y₁]

/-- A rotation near one that takes the third axis to the unit vector `d`, as three columns of rational numbers. -/
private def turnTo (d : F3) : List (Rat × Rat × Rat) :=
  let part := fun (x : Float) => (floatRat ((x * 64).round)) / 64
  let (w, x, y) := if d.z < -0.9 then (0, 1, 0) else (part (1 + d.z), part (-d.y), part d.x)
  let (w, x, y, z) := if d.z < -0.9 then (part d.x, part (1 - d.z), 0, part d.y) else (w, x, y, 0)
  let n := w * w + x * x + y * y + z * z
  [((w * w + x * x - y * y - z * z) / n, 2 * (x * y + w * z) / n, 2 * (x * z - w * y) / n),
   (2 * (x * y - w * z) / n, (w * w - x * x + y * y - z * z) / n, 2 * (y * z + w * x) / n),
   (2 * (x * z + w * y) / n, 2 * (y * z - w * x) / n, (w * w - x * x - y * y + z * z) / n)]

/-- The part of an ellipsoid that the face `f` is on, where the ellipsoid has the centre `o` and the three semi-axes `axes`, which
are perpendicular to each other, in a right-handed order, and in floats `near`. In a left-handed one the loops would turn the
other way as seen from outside, and the point below would be taken on the face.

It is the image of a unit sphere, which is projected from one of its points onto the plane through its centre. The other way
round this is a quotient of polynomials of degree two, with neither a seam nor a pole, and it leaves out that one point alone. So
the point has to be off the face, and as far from its edges as may be. -/
private def spheroid (f : Face) (o : P3) (near : F3 × F3 × F3) (axes : List (V3 Iv)) : W Nat := do
  let (ef, gf, hf) := near
  let back := fun (p : F3) => let d := p - P3.float o; (⟨d.dot ef / ef.dot ef, d.dot gf / gf.dot gf, d.dot hf / hf.dot hf⟩ : F3)
  let loops := f.loops.map fun l => ((l.flatMap (·.trail.dropLast)).map back)
  let passed := f.passed.map back
  let ways : List F3 := [-1, 0, 1].flatMap fun x => [-1, 0, 1].flatMap fun y => [-1, 0, 1].filterMap fun z =>
    if x == 0 && y == 0 && z == 0 then none else some (F3.unit (⟨x, y, z⟩ : F3))
  let means := loops.filterMap fun l =>
    let m := l.foldl (· + ·) (⟨0, 0, 0⟩ : F3); if F3.len m < Tol.corner then none else some (F3.unit m)
  let projected := fun (m : List (Rat × Rat × Rat)) (p : F3) =>
    match m.map fun (x, y, z) => p.dot (⟨x.float, y.float, z.float⟩ : F3) with
    | [x, y, z] => (x / (1 - z), y / (1 - z))
    | _ => (0, 0)
  let choices := (ways ++ means ++ means.map (·.smul (-1))).filterMap fun d =>
    let m := turnTo d
    let eye := match m[2]? with | some (x, y, z) => (⟨x.float, y.float, z.float⟩ : F3) | none => d
    let clear := passed.foldl (fun k p => min k (F3.len (p - eye))) 2
    -- Seen from the point, a face that it is off has an outer loop.
    if clear < 0.02 || !loops.any fun l => (areaF (l.map (projected m)) < 0) == f.out then none else some (m, clear)
  let first :: rest := choices
    | refuse .unsupported s!"{if f.surf matches .egg .. then "an ellipsoid" else "a spheroid"}'s face with no point clear of it to project it from" [.surf f.surf]
  let (m, _) := rest.foldl (fun x y => if y.2 > x.2 then y else x) first
  let flat := passed.map (projected m)
  let spans := fun (l : Array Float) => let (x, y) := spanned l; if x < 0 && 0 < y then [x, 0, y] else [x, y]
  let (us, vs) := (spans (flat.map (·.1)), spans (flat.map (·.2)))
  let ends := fun (l : List Rat) => blossoms (l.take 1 ++ l ++ l.drop (l.length - 1))
  let net ← (ends us).mapM fun (u, uu) => (ends vs).mapM fun (v, vv) => do
    let k := 1 + uu + vv
    let of := fun (x : Rat × Rat × Rat → Rat) =>
      ((m.map x).zipWith (· * ·) [2 * u, 2 * v, uu + vv - 1]).sum / k
    let at_ := (axes.zip [of (·.1), of (·.2.1), of (·.2.2)]).foldl (fun acc (e, t) => acc + e.smul (Iv.ofRat t)) (ivs o)
    return ((← put ("CARTESIAN_POINT(''," ++ (← triple at_) ++ ")"), k) : Nat × Rat)
  biquadratic (net.map (·.map (·.1))) (net.map (·.map (·.2))) us vs

/-- The surface of the face `f` on an ellipsoid that is cut, or on a quadric of revolution that reaches its axis, where it does, and
whether it is written facing inward. The other quadrics are written by `surface`. -/
private def rounded? (f : Face) : W (Option (Nat × Bool)) := do
  if let .egg c u v w := f.surf then
    if f.loops.isEmpty then return none
    -- `spheroid` takes a right-handed frame. The axes of an ellipsoid may be given as a left-handed one, as in a mirror.
    let w := if ((u.cross v).dot w).sign < 0 then -w else w
    return some (← spheroid f c (P3.float u, P3.float v, P3.float w) [ivs u, ivs v, ivs w], true)
  let .quad c a p q s := f.surf | return none
  if s.isZero then return some (← bowl f c a p q, q.sign > 0)
  let m := p - q * q / (4 * s)
  let o := c - a.smul (q / (2 * s))
  if s.sign < 0 then
    let half := a.smul (← rootOf "a spheroid's length" (-(m / s)))
    if !f.loops.isEmpty then
      let root ← lengthIv m
      let (e, g) := let e := across a; (e, a.cross e)
      let long := fun (d : P3) => (F3.unit (P3.float d)).smul (Surd.float m).sqrt
      return some (← spheroid f o (long e, long g, P3.float half) [(unit e).smul root, (unit g).smul root, ivs half], true)
    let .circle _ _ u w _ ← Curve.mkCircle o a m | refuse .unsupported "a circle of no radius or no axis"
    return some (← surface none #[] (.egg o u w half))
  if !m.isZero then return none
  -- A double cone is written as the one of its two sides that the face is on.
  let heights : Array Float := f.passed.map fun p => (p - P3.float o).dot (P3.float a)
  let far := heights.foldl (fun x y => if y.abs > x.abs then y else x) 0
  if heights.any fun h => h * far < -Tol.side * far * far then
    refuse .unsupported "a face on both sides of a double cone" [.surf f.surf]
  let way := if far < 0 then -a else a
  let at_ := f.loops.flatten.findSome? fun e =>
    let l : List P3 := (e.ends.map (·.1)).toList ++ (e.edge.curve.frame?.map fun (c, u, _) => c + u).toList
    l.find? fun p => !(a.dot (p - o)).isZero
  return some (← surface at_ #[] (.cone o way (s / a.dot a)))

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
  -- A loop is placed by one of its points, well away from the others, which it may touch.
  let mid := fun (i : Nat) => match f.loops[i]? with
    | some (c :: _) =>
      let t := c.trail.dropLast.toArray
      let others := (trails.eraseIdx i).flatten
      let clear := fun (p : F3) => others.foldl (fun m q => min m (F3.len (q - p))) 1e300
      let places := (List.range 6).map fun k => let p := t.getD ((k + 3) % 6 * t.size / 6) ⟨0, 0, 0⟩; (p, clear p)
      (places.foldl (fun x y => if y.2 > 2 * x.2 then y else x) (places.headD (⟨0, 0, 0⟩, 0))).1
    | _ => ⟨0, 0, 0⟩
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
        let flat := fun (q : F3) => let w := q - o; let k := 1 / (r - w.dot a + Tol.tiny); (k * w.dot e, k * w.dot g)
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
        let k := (-(w.dot a - lo) / (hi - lo + Tol.tiny)).exp
        let t := Float.atan2 (w.dot g) (w.dot e)
        (k * t.cos, k * t.sin)
      some fun l p => let l := l.map flat
        if turned (areaF l) > 0 then woundF l (flat p) != 0 else woundF l (flat p) == 0
    | .egg c u v w => some fun l p =>
        -- We proceed as for a sphere, after mapping it back to one.
        let o := P3.float c; let (u, v, w) := (P3.float u, P3.float v, P3.float w)
        let back := fun (q : F3) => let d := q - o; (⟨d.dot u / u.dot u, d.dot v / v.dot v, d.dot w / w.dot w⟩ : F3)
        let a := F3.unit (back p); let (e, g) := frameF a
        let flat := fun (q : F3) => let d := back q; let k := 1 / (1 - d.dot a + Tol.tiny); (k * d.dot e, k * d.dot g)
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
      -- Along `u` and then `u × w`, which is how it is seen from outside, as `w` points into it.
      let flat := fun (p : F3) => ((p - c).dot x * (if u.dot x > 0 then 1 else -1), p.dot a)
      some fun l p => let l := l.map flat
        if turned (areaF l) > 0 then woundF l (flat p) != 0 else woundF l (flat p) == 0
  match left with
  | none => return [f.loops]
  | some left =>
    let keys := f.loops.zipIdx.map fun (l, i) => (trails.zipIdx.map fun (t, k) => i = k || left t (mid i), l)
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
    let some p := h.head?.map fun e => e.edge.curve.point ((e.edge.ends.map (·.1)).getD (.turn 1 0)) | refuse .unclosed "a hole of no edges"
    let round ← outer.zipIdx.filterM fun ((o, _), _) => goesRound n o p
    -- Of two that are the same size, we take the later.
    match round with
    | first :: rest =>
      let (_, k) ← rest.foldlM (init := first) fun best o => do
        return if (← signOf "which of two projected loops is the larger" (best.1.2.1 - o.1.2.1)) ≥ 0 then o else best
      return (k, h)
    | [] => refuse .unsupported "a hole in no projected region" [.surf f.surf]
  return outer.zipIdx.map fun ((o, _), k) => o :: (homes.filter (·.1 = k)).map (·.2)

/-- The rims of a tube in order along its axis, each with whether the face is above it, grouped by the bands they bound. A band
has a rim at each end. One that reaches the axis, as at a cone's apex, has one alone. -/
private def pairedRims : List (List Coedge × Iv × Bool) → List (List (List Coedge))
  | (l, _, true) :: (m, _, false) :: rest => [l, m] :: pairedRims rest
  | (l, _) :: rest => [l] :: pairedRims rest
  | [] => []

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
    -- We place each rim at its mean height, and note whether the face is above it. It is to the left, seen from outside the
    -- solid, so above a rim that turns with the axis if that is outside the tube too.
    let placed ← round.mapM fun l => do
      let v := (Val.sum (l.map (Face.heightTurn c a 1))).enclose
      let t ← signOf "which way a rim turns about its axis" (Val.sum (l.map (Face.turnAbout a)))
      return (l, if t > 0 then v else -v, (decide (t > 0)) == f.out)
    let sorted := sortBy (fun x y => x.2.1.hi < y.2.1.lo) placed
    if (sorted.zip (sorted.drop 1)).any fun (x, y) => !(x.2.1.hi < y.2.1.lo) then
      refuse .unsupported "two rims of a tube at one height"
    return pairedRims sorted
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
    let .circle _ _ u _ _ ← Curve.mkCircle o a m | refuse .unsupported "a circle of no radius or no axis"
    let g := Curve.ellipse o u (a.smul (← rootOf "a spheroid's length" (-(m / s))))
    let e ← edge g (some (.turn 0 (-1), .turn 0 1))
    return [(e, true), (e, false)]
  | .torus c a R r => do
    if (R - r).sign ≤ 0 then
      -- An apple or a lemon has one seam up its outer side, from the axis back to the axis.
      let .circle _ _ u _ _ ← Curve.mkCircle c a 1 | refuse .unsupported "a circle of no radius or no axis"
      let w := a.smul (r / (← rootOf "a torus's axis" (a.dot a)))
      let co := -(R / r)
      let si ← rootOf "where a torus meets its axis" (1 - co * co)
      let g := Curve.circle (c + u.smul R) (u.cross a) (u.smul r) w (r * r)
      let g := if si.isZero then Curve.circle (c + u.smul R) (u.cross a) (u.smul (-r)) (-w) (r * r) else g
      -- Where the tube touches itself at the centre, the seam ends at a vertex of its own for each side.
      let e ← edge g (some (if si.isZero then (.turn 1 0, .turn 1 0) else (.turn co (-si), .turn co si))) none (0, if si.isZero then 1 else 0)
      return [(e, true), (e, false)]
    let .circle _ _ u _ _ ← Curve.mkCircle c a ((R + r) * (R + r)) | refuse .unsupported "a circle of no radius or no axis"
    let len ← rootOf "a torus's axis" (a.dot a)
    let outer := Curve.circle c a u ((a.cross u).smul len.inv) ((R + r) * (R + r))
    -- The second seam goes around the tube where the outer circle starts, up its outer side.
    let tube := Curve.circle (c + u.smul (R / (R + r))) (u.cross a) (u.smul (r / (R + r))) (a.smul (r / len)) (r * r)
    let e ← edge outer none
    let t ← edge tube none
    return [(e, true), (t, true), (e, false), (t, false)]
  | s => refuse .unsupported s!"a face over the whole of a {s.kind}" [.surf s]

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

/-- A surface of revolution that reaches its axis, as a face with a point of the axis inside it needs it. -/
private structure Poled where
  centre : P3
  axis : P3
  /-- The meridian on the side of the axis that a vector points to, with its places on the axis: where it starts, and where it
  ends if it does. -/
  meridian : P3 → Res (Curve × Curve.At × Option Curve.At)
  /-- The surface, with its own seam on that side. -/
  written : P3 → W (Nat × Bool)

/-- The arc `m + cos θ u + sin θ w` from the angle `x` to the angle `y`, as three quotients of quadratics. -/
private def arcOf (m u w : P3) (x y : Float) : W Nat := do
  let (m, u, w) := (P3.float m, P3.float u, P3.float w)
  let half := (y - x) / 6
  let at_ := fun (t : Float) (k : Float) => pointF (m + u.smul (t.cos / k) + w.smul (t.sin / k))
  let poles ← (List.range 7).mapM fun (i : Nat) => at_ (x + half * i.toFloat) (if i % 2 = 0 then 1 else half.cos)
  let weights ← (List.range 7).mapM fun i => if i % 2 = 0 then pure "1." else do return ← real (Iv.ofRat (floatRat half.cos))
  put ("(BOUNDED_CURVE()B_SPLINE_CURVE(2," ++ refs poles ++ ",.UNSPECIFIED.,.F.,.F.)B_SPLINE_CURVE_WITH_KNOTS((3,2,2,3),(0.,1.,2.,3.),.UNSPECIFIED.)" ++
    "CURVE()GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_CURVE((" ++ String.intercalate "," weights ++ "))REPRESENTATION_ITEM(''))")
where pointF (p : F3) : W Nat := point ⟨Surd.ofRat (floatRat p.x), Surd.ofRat (floatRat p.y), Surd.ofRat (floatRat p.z)⟩

/-- The profile of a turned conic that reaches its axis, on the side of the axis that `d` points to, from where it leaves the axis to
where it comes back to it, if it does. -/
private def spunArc (c a : P3) (q : Conic) (d : P3) : Res (Curve × Bool × Curve.At × Option Curve.At) := do
  let d := d.smul (← rootOf "a turned conic's axis" (d.dot d)).inv
  let (g, inward) ← Surf.profile c a q d
  let (g, places) ← (match g with
    | .ellipse m u w => do return (g, ← Curve.turns (u.dot d) (w.dot d) ((m - c).dot d))
    | .bow m u w false => do
      let l ← Curve.roots (w.dot d) (u.dot d) ((m - c).dot d)
      -- One that only comes back to the axis is taken backward.
      if l.any fun t => ((u + w.smul (2 * t)).dot d).sign > 0 then return (g, l.map Curve.At.t) else return (.bow m (-u) w false, l.map fun t => Curve.At.t (-t))
    | _ => refuse .unsupported "a turned conic of another kind" : Res (Curve × List Curve.At))
  let leaves := fun (x : Curve.At) => ((g.way x).dot d).sign > 0
  let some start := places.find? leaves | refuse .unsupported "a turned conic that only touches its axis" [.surf (.spun c a q)]
  return (g, inward, start, places.find? (!leaves ·))

/-- How the surface of `f` is written with a seam that is told, if it reaches its axis and a reader does not find the seam by
itself. -/
private def poled? (f : Face) : Option Poled :=
  match f.surf with
  | .cone c a k2 =>
    let far := f.loops.flatten.findSome? fun e =>
      let l : List P3 := (e.ends.map fun (p, q) => [p, q]).getD [] ++ (e.edge.curve.frame?.map fun (c, u, _) => c + u).toList
      l.find? fun p => !(a.dot (p - c)).isZero
    some ⟨c, a, fun d => do
      let side ← rootOf "a cone's side" (k2 * a.dot a / d.dot d)
      return (.line c (a + d.smul side), .t 0, none), fun d => do
      -- It is placed where the face has an edge, as `surface` places it.
      let h := ((far.map fun p => (p - c).dot a / a.dot a).filter fun h => h.sign > 0).getD 1
      return (← put ("CONICAL_SURFACE(''," ++ ref (← frame (c + a.smul h) a d) ++ "," ++
        (← real (← lengthIv (k2 * a.dot a * (h * h)))) ++ "," ++ (← real (atan (← lengthIv k2))) ++ ")"), false)⟩
  | .torus c a R r =>
    if (R - r).sign ≥ 0 then none else some ⟨c, a, fun d => do
      let d := d.smul (← rootOf "a torus's meridian" (d.dot d)).inv
      let (u, w) := (d.smul r, a.smul (r / (← rootOf "a torus's axis" (a.dot a))))
      let co := -(R / r)
      let si ← rootOf "where a torus meets its axis" (1 - co * co)
      return (.circle (c + d.smul R) (u.cross w) u w (r * r), .turn co (-si), some (.turn co si)), turnedArc c a R r⟩
  | s@(.quad c a p q k) => do
    let n ← f.sheetNormal?
    let mid := c - a.smul (q / (2 * k))
    let heights := f.passed.map fun p => ((p - P3.float mid).dot (P3.float a) / (P3.float a).dot (P3.float a)).abs
    -- The profile goes a little further out than the face does.
    let far := Surd.ofRat (floatRat (heights.foldl max 0 * 1.0625))
    let profile := fun (d : P3) => do
      let up := if (n.dot a).sign > 0 then -far else far
      let h := up - q / (2 * k)
      sheetProfile s (c + a.smul h + d.smul (← rootOf "a hyperboloid's meridian" ((p + q * h + k * h * h) / d.dot d)))
    some ⟨mid, a, fun d => do let (g, x, _) ← profile d; return (g, x, none), fun d => do
      let (g, x, y) ← profile d
      let (shoulder, w2) := g.shoulder x y
      return (← turnedOn mid (-n) (← conic (g.point x) shoulder (g.point y) w2), false)⟩
  | .spun c a q => do
    let _ ← (spunArc c a q (across a)).toOption
    some ⟨c, a, fun d => do let (g, _, x, y) ← spunArc c a q d; return (g, x, y), fun d => do
      let (g, inward, x, y) ← spunArc c a q d
      let curve ← match g, x, y with
        | .ellipse m u w, .turn c s, some (.turn c' s') => do
          let turn := fun (c s : Surd) => Float.atan2 (Surd.float s) (Surd.float c)
          let (x, y) := (turn c s, turn c' s')
          arcOf m u w x (if y > x then y else y + tau)
        | .bow m u w _, .t x, y => do
          -- One that does not come back goes a little further out than the face does.
          let far := f.passed.foldl (fun t p => max t ((p - P3.float m).dot (P3.float u) / (P3.float u).dot (P3.float u))) (Surd.float x)
          let y := match y with | some (.t y) => y | _ => x + Surd.ofRat (floatRat ((far - Surd.float x) * 1.0625))
          conic (g.point (.t x)) (m + u.smul ((x + y) / 2) + w.smul (x * y)) (g.point (.t y)) 1
        | _, _, _ => refuse .unsupported "a turned conic of another kind"
      -- Reversed, it has its outside on the other side.
      let back := match g, Surf.profile c a q (d.smul ((d.dot d).root?.getD 1).inv) with
        | .bow _ u _ _, .ok (.bow _ v _ _, _) => (u.dot v).sign < 0
        | _, _ => false
      return (← turnedOn c a curve, inward != back)⟩
  | .lathe c a o g k b => do
    let l ← (latheArc c a o g k b f.passed).toOption
    guard (l.low || l.high)
    some ⟨c, a, fun d => do
      let p ← l.profile d
      -- One that reaches the axis at its end alone is taken backward.
      if l.low then return (p, .t l.lo, if l.high then some (.t l.hi) else none)
      let .cube m v w b := p | refuse .unsupported "a turned cubic with another profile"
      return (.cube m v (-w) b, .t (-l.hi), none), l.written⟩
  | _ => none

/-- A place on an edge of a face where the meridian of its seam crosses it: the edge's number, the place on it, the point there, the
place on the meridian, and whether the face lies on the far side of the edge along the meridian. -/
private structure Crossing where
  edge : Nat
  on : Curve.At
  point : P3
  place : Curve.At
  beyond : Bool

/-- A direction from the axis of a face's surface that a seam could take: a vector along it, how often its meridian crosses each
edge of the face, how often it crosses them all, and how far it keeps from their corners, as the sine of an angle. -/
private structure Way where
  along : P3
  hits : List (Coedge × Nat)
  count : Nat
  clear : Float

/-- The direction whose meridian crosses the fewest edges, and of those the one furthest from their corners. -/
private def Way.least : List Way → Option Way
  | [] => none
  | w :: l => some (l.foldl (fun x y => if y.count < x.count || y.count = x.count && y.clear > x.clear then y else x) w)

/-- What a face needs before it is written: the places where its edges are to be cut, the seams within it, and its surface. -/
private structure Seamed where
  cuts : List (Nat × Curve.At)
  seams : List Edge
  written : W (Nat × Bool)

/-- The seams of the part `f` of a face, if a point of the axis is inside it. A reader needs the surface cut open there, along one
meridian: from the axis to the first edge of the face, and on wherever that meridian comes back into it. We take the meridian that
crosses the fewest edges, well clear of the corners. -/
private def seamed? (b : Brep) (f : Face) : Res (Option Seamed) := do
  if f.loops.isEmpty then return none
  let some t := poled? f | return none
  let some i := b.surfs.findIdx? (· == f.surf) | return none
  let (e, g) := let e := across t.axis; (e, t.axis.cross e)
  let long := F3.len (P3.float g) / F3.len (P3.float e)
  let (mid, ef, gf) := (P3.float t.centre, F3.unit (P3.float e), F3.unit (P3.float g))
  let flat := fun (p : F3) => (((p - mid).dot ef, (p - mid).dot gf) : Float × Float)
  let all := f.loops.flatten
  let trails : List (Coedge × List (Float × Float)) := all.map fun c => (c, c.trail.map flat)
  let ends := all.flatMap fun (c : Coedge) => (c.ends.map fun (p, q) => [p, q]).getD []
  let (m, start, stop) ← t.meridian e
  let onAxis := ([start] ++ stop.toList).map m.point
  let through := fun (p : P3) (c : Coedge) => match c.edge.curve.at? p with
    | some x => c.edge.ends.isNone || !(Brep.inside c.edge [x]).isEmpty
    | none => false
  let touches := fun (l : List Coedge) (p : P3) => l.any fun c => through p c || c.ends.any fun (x, y) => x == p || y == p
  -- Where an edge of the face runs through a point of the axis, or ends there, that point is not inside it. A seam goes to it all
  -- the same if another loop of the face goes round the axis. One that does not is a hole, and a seam would cut its face in two.
  let another := f.loops.any fun l => woundF (l.flatMap fun c => (c.trail.map flat).dropLast) (0, 0) != 0 && !onAxis.any (touches l)
  let bare := fun (x : Curve.At) =>
    let p := m.point x
    (another || !ends.contains p) && all.all fun (c : Coedge) => c.edge.ends.isNone || !through p c
  -- Where an edge runs through the point where the surface starts and another loop goes round the axis, a reader needs the two loops
  -- joined by a seam that leaves that point outside the face.
  let held := another && !bare start && stop.isNone
  if !held && !([start] ++ stop.toList).any bare then return none
  let wide := trails.foldl (fun m (_, l) => l.foldl (fun m (u, v) => max m (max u.abs v.abs)) m) (0 : Float)
  let corners := all.flatMap fun c => (c.ends.map fun (p, q) => [flat (P3.float p), flat (P3.float q)]).getD []
  let allWays : List Way := (List.range 48).filterMap fun (k : Nat) =>
    let turn := tau * (k.toFloat + 0.37) / 48
    let (x, y) := (floatRat (turn.cos * 8).round, floatRat (turn.sin * 8 / long * 1024).round / 1024)
    let (xf, yf) : Float × Float := let (x, y) := (x.float, y.float * long); let l := (x * x + y * y).sqrt; (x / l, y / l)
    -- How far a point is to the left of the way, and along it.
    let off : Float × Float → Float × Float := fun (u, v) => (xf * v - yf * u, xf * u + yf * v)
    let clear := corners.foldl (fun m p => let (s, c) := off p; let l := (s * s + c * c).sqrt
      if l < Tol.side then m else min m (if c > 0 then s.abs / l else 1)) (1 : Float)
    let hits : List (Coedge × Nat) := trails.map fun (c, l) => (c, ((l.zip (l.drop 1)).filter fun (p, q) =>
      let ((s, c), (s', c')) := (off p, off q); (s < 0) != (s' < 0) && (c * s' - c' * s) / (s' - s) > wide * Tol.corner).length)
    -- Along the frame itself, or halfway, it may go through the point that a circle starts from.
    let aligned := x = 0 || y = 0 || (xf.abs - yf.abs).abs < Tol.aligned
    if aligned || clear < 0.02 then none
    else some ⟨e.smul (Surd.ofRat x) + g.smul (Surd.ofRat y), hits, (hits.map (·.2)).sum, clear⟩
  -- A seam cuts the edges that it crosses, and one whose ends were moved cannot be cut.
  let ways := allWays.filter fun w => !w.hits.any fun (c, n) => n > 0 && c.edge.tips.isSome
  -- The places along one of the ways at which it crosses the edges, in order.
  let crossed := fun (way : Way) => do
    let d := way.along
    let (m, start, stop) ← t.meridian d
    let n := t.axis.cross d
    let found ← way.hits.mapM fun ((c, count) : Coedge × Nat) => do
      -- An edge that closes on itself goes round, and is met by every meridian or by none, which its polygon might miss.
      if count = 0 && c.edge.ends.any (fun (x, y) => x != y) then return ([] : List Crossing)
      let some places ← c.edge.curve.meets (.plane n (n.dot t.centre)) | refuse .unsupported "an edge along a meridian clear of its corners"
      let l := (match c.edge.ends with | some _ => Brep.inside c.edge places | none => places).filter fun x => (d.dot (c.edge.curve.point x - t.centre)).sign > 0
      let some k := c.number b | refuse .unsupported "an edge that the boundary does not list"
      unless l.length = count do refuse .unsupported "an edge that a seam's meridian touches" [.surf f.surf]
      l.mapM fun x => do
        let p := c.edge.curve.point x
        -- The point on a crossing is found but for its last digits, and the seam ends at that point.
        let some at_ := (m.at? p).orElse fun _ => match m with
            | .line q v => some (.t ((p - q).dot v / v.dot v))
            | .cube q v w b => let (x, y) := Surf.flat v w (p - q); if (x + b).isZero then none else some (.t (y / (x + b)))
            | _ => none
          | refuse .unsupported "an edge that a seam's meridian does not meet" [.surf f.surf]
        let left := (f.surf.grad p).cross (c.edge.curve.way x)
        return ⟨k, x, p, at_, (left.dot (m.way at_)).sign == (if f.out == c.fwd then 1 else -1)⟩
    let angle := fun (x : Curve.At) => match start, x with
      | .turn a b, .turn x y => turnFrom (a, b) (x, y)
      | _, .t t => (t, 0)
      | _, _ => (0, 0)
    let before := fun (x y : Crossing) => match x.place, y.place with
      | .t x, .t y => x.lt y
      | _, _ => turnLt (angle x.place) (angle y.place)
    return (m, start, stop, sortBy before found.flatten)
  let poles := fun ((_, start, stop, l) : Curve × Curve.At × Option Curve.At × List Crossing) => match l.head?, l.getLast? with
    | some first, some last => (!first.beyond && bare start, last.beyond && stop.any bare)
    | _, _ => (false, false)
  let mut best := Way.least (ways.filter (·.count > 0))
  -- At a corner on the axis the face goes on along some of the meridians alone.
  if ([start] ++ stop.toList).any fun x => ends.contains (m.point x) then
    let mut left := ways.filter (·.count > 0)
    for _ in ways do
      let some way := Way.least left | break
      let (low, high) := poles (← crossed way)
      if low || high then best := some way; break
      left := left.filter (·.along != way.along)
  if held then
    best := none
    let mut left := ways.filter (·.count > 1)
    for _ in ways do
      let some way := Way.least left | break
      if (← crossed way).2.2.2.head?.any (·.beyond) then best := some way; break
      left := left.filter (·.along != way.along)
  -- Where every way crosses an edge that cannot be cut, one of them still tells whether the face holds a point of the axis. On a
  -- surface that goes on without end, a face does not if a meridian misses its edges.
  if best.isNone && !held then
    if let some way := Way.least (allWays.filter fun w => w.count > 0 || stop.isNone) then
      let (low, high) := poles (← crossed way)
      unless low || high do return none
  let some way := best
    | refuse .unsupported "a face round its surface's axis with no meridian clear of its corners" [.surf f.surf]
  let (m, start, stop, l) ← crossed way
  let some first := l.head? | return none
  let (low, high) := poles (m, start, stop, l)
  unless low || high || held do return none
  let seam := fun (m : Curve) (x y : Curve.At × P3) =>
    let tips := if m.point x.1 == x.2 && m.point y.1 == y.2 then none else some (x.2, y.2)
    (⟨m, some (x.1, y.1), [⟨i, f.out, true⟩, ⟨i, f.out, false⟩], tips⟩ : Edge)
  -- Where the meridian crosses no edge at all, it is one seam from end to end.
  if let (true, true, some way) := (low, high, Way.least (ways.filter (·.count = 0))) then
    let (m, start, some stop, _) ← crossed way | return none
    return some ⟨[], [seam m (start, m.point start) (stop, m.point stop)], t.written way.along⟩
  let mut from_ : Option (Curve.At × P3) := if first.beyond then none else some (start, m.point start)
  let mut seams : List Edge := []
  for x in l do
    match from_, x.beyond with
    | some y, false => seams := seams ++ [seam m y (x.place, x.point)]; from_ := none
    | none, true => from_ := some (x.place, x.point)
    | _, _ => refuse .unsupported "a face whose sides do not alternate along a meridian" [.surf f.surf]
  if let some y := from_ then
    let some stop := stop | refuse .unsupported "a face without end along a meridian" [.surf f.surf]
    seams := seams ++ [seam m y (stop, m.point stop)]
  return some ⟨l.map fun (x : Crossing) => (x.edge, x.on), seams, t.written way.along⟩

/-- A connected region of a face as it is written, whose measures are those of `source`. -/
private structure Patch where
  face : Face
  source : Face
  written : Option (W (Nat × Bool)) := none

/-- The places on the whole circles and ellipses round the part `f` of a face where another edge of `f` touches them, each with the
number of its edge. The face is not divided there, and the boundary has no vertex on the rim, but a reader asks for one, and for
both rims in one loop, each of two edges: to it two that go round the surface and meet otherwise cross.

On a plane neither goes round, and there are no such places. But where two rims bend alike there, a reader loses the face or takes
it for another, and we refuse. The centre of a horn torus, where it has no normal, is none
(`hornSeam`), nor is the vertex of a closed edge that has one. A reader takes these as they are. On an ellipsoid, as `spheroid`
writes it, it takes neither form for certain, and we refuse. -/
private def rimTouches (b : Brep) (f : Face) : Res (List (Nat × Curve.At)) := do
  let all := f.loops.flatten
  -- On a plane a reader needs no vertex where two rims touch, unless they bend alike, which two circles never do.
  let plane := f.surf matches .plane ..
  if plane && all.all fun c => c.edge.curve matches .line .. | .circle .. then return []
  let boxOf := fun (c : Coedge) => match c.edge.curve, c.ends with
    | .line .., some (p, q) => some ((Box.point p).join (Box.point q))
    | g, _ => g.box?
  let apart := fun (c d : Coedge) => match boxOf c, boxOf d with
    | some x, some y => (x.meet y).isNone
    | _, _ => false
  let l ← (all.filter (·.edge.ends.isNone)).mapM fun c => do
    let some k := c.number b | refuse .unsupported "an edge that the boundary does not list"
    let closed := fun (d : Coedge) => d.edge.ends.any fun (x, y) => x == y
    let l ← (all.filter fun d => d.number b != some k && !closed d && !apart c d).mapM fun d => do
      let holds := fun (p : P3) => d.edge.corners.contains p || match d.edge.curve.at? p with
        | some y => d.edge.ends.isNone || !(Brep.inside d.edge [y]).isEmpty
        | none => false
      -- One surface through the other edge that does not hold this one tells every place where the two may touch. Two circles of
      -- one plane and one torus are told by a sphere.
      let flat := d.edge.curve.frame?.map fun (o, u, w) => let n := u.cross w; Surf.plane n (n.dot o)
      let round := match d.edge.curve with | .circle o _ _ _ r2 => some (Surf.sphere o r2) | _ => none
      let found := (flat.toList ++ round.toList ++ d.edge.uses.filterMap (b.surfs[·.surf]?)).map (c.edge.curve.meets ·)
      match found.findSome? fun | .ok (some l) => some l | _ => none with
      | some l => (l.filter fun x => let p := c.edge.curve.point x; holds p && !(f.surf.grad p).isZero).filterM fun x => do
        -- Which of two edges that bend alike goes on inside the other is not told.
        let some y := d.edge.curve.at? (c.edge.curve.point x) | return true
        let alike := ((c.edge.curve.way x).cross (d.edge.curve.way y)).isZero &&
          match c.edge.curve.bend x, d.edge.curve.bend y with | some u, some v => ((u - v).cross (c.edge.curve.way x)).isZero | _, _ => false
        if alike then
          refuse .unsupported "two edges round a face that touch and bend alike" [.surf f.surf, .point (c.edge.curve.point x)]
        return true
      | none => if plane then return [] else refuse .unsupported s!"whether two edges round one face touch is not told: {f.surf.told}; without that no STEP file is written" [.surf f.surf]
    return if plane then [] else l.flatten.eraseDups.map (k, ·)
  let egg := match f.surf with | .egg .. => true | .quad _ _ _ _ s => s.sign < 0 | _ => false
  if let (true, some (k, x)) := (egg, l.flatten.head?) then
    refuse .unsupported "two rims of a face on an ellipsoid that touch" ([.surf f.surf] ++ (b.edges[k]?.map fun e => .point (e.curve.point x)).toList)
  return l.flatten

/-- The sphere of the part `f` of a face, of which `touches` are the places where two rims touch, with its poles on the axis of one
of these rims, so that this rim goes round. Its seam is opposite to the place. Both poles are clear of the edges. -/
private def roundTouch? (b : Brep) (f : Face) (touches : List (Nat × Curve.At)) : Res (Option (W (Nat × Bool))) := do
  let .sphere c r2 := f.surf | return none
  if touches.isEmpty then return none
  let trail := f.loops.flatten.flatMap Coedge.trail
  let found := touches.findSome? fun (i, x) => do
    let g := (← b.edges[i]?).curve
    let (o, u, w) ← g.frame?
    let axis := u.cross w
    let pole := (F3.unit (P3.float axis)).smul (Surd.float r2).sqrt
    guard <| trail.all fun p => [pole, pole.smul (-1)].all fun q => F3.len (p - P3.float c - q) > 0.02 * F3.len pole
    return (axis, o - g.point x)
  let some (z, x) := found | refuse .unsupported "a face of a sphere with two rims that touch, and an edge at the pole of each" [.surf f.surf]
  return some do
    return (← put ("SPHERICAL_SURFACE(''," ++ ref (← frame c z x) ++ "," ++ (← real (← lengthIv r2)) ++ ")"), false)

/-- The loops `loops` of the face `f`, which `partsOf` leaves together, as one list per region where they bound a torus's. Loops that
all bound discs are a region each. The result is `none` for more than two rims of bands, and for a hole beside several regions, where
we do not tell which bound one. Whether a loop bounds a disc is found in floating point, and the check of the file that is written
tells it again.

The torus is unrolled by its two angles, as seen from outside. A loop that goes round either way bounds a band with another, one that
turns to the left bounds a disc, and one that turns to the right a hole, in a band, in a disc or in the whole torus. -/
private def torusParts (f : Face) (loops : List (List Coedge)) : Option (List (List (List Coedge))) := Id.run do
  let .torus c a R _ := f.surf | return some [loops]
  let (o, a, R) := (P3.float c, F3.unit (P3.float a), Surd.float R)
  let (e, g) := frameF a
  let near := fun (x : Float) => x - tau * (x / tau).round
  let after := fun (p q : Float × Float) => (p.1 + near (q.1 - p.1), p.2 + near (q.2 - p.2))
  let mut bands := 0; let mut discs : List (List (Float × Float)) := []; let mut holes : List (Float × Float) := []
  for l in loops do
    let l := (l.flatMap (·.trail.dropLast)).map fun p =>
      let d := p - o
      let (x, y) := (d.dot e, d.dot g)
      (Float.atan2 y x, Float.atan2 (d.dot a) ((x * x + y * y).sqrt - R))
    let first := l.headD (0, 0)
    let unrolled := (l.drop 1).foldl (fun acc q => after (acc.headD first) q :: acc) [first]
    let last := after (unrolled.headD first) first
    if (last.1 - first.1).abs > 1 || (last.2 - first.2).abs > 1 then bands := bands + 1
    else if (areaF unrolled.reverse > 0) == f.out then discs := unrolled :: discs
    else holes := first :: holes
  let copies : List Float := [-2, -1, 0, 1, 2]
  let within := fun (l : List (Float × Float)) (p : Float × Float) =>
    copies.any fun i => copies.any fun k => woundF l (p.1 + i * tau, p.2 + k * tau) != 0
  match discs with
  | [] => return if bands > 2 then none else some [loops]
  | [l] => return if bands > 0 || !holes.all (within l) then none else some [loops]
  | _ => return if bands > 0 || !holes.isEmpty then none else some (loops.map ([·]))

/-- The connected regions of the faces, each with the seams it needs, and the boundary with those seams for edges, and with the
edges cut where a seam ends on them or where two rims of a face touch. This is for writing alone. -/
private def patches (b : Brep) : Res (Brep × List (Face × List Patch)) := do
  let faces ← b.faces
  let grouped ← faces.mapM fun f => do
    let groups ← if f.loops.isEmpty then pure [[]] else partsOf f
    let some groups := groups.mapM (torusParts f)
      | refuse .unsupported "which loops bound one part of a torus is not told" [.surf f.surf]
    let groups := groups.flatten
    return (f, ← groups.mapM fun loops => do
      let part := { f with loops }
      return (part, ← rimTouches b part, ← seamed? b part))
  let found := grouped.flatMap fun (_, l) => l.filterMap (·.2.2)
  let touched := grouped.flatMap fun (_, l) => l.flatMap (·.2.1)
  let cuts := (found.flatMap (·.cuts) ++ touched).eraseDups
  if cuts.isEmpty && found.isEmpty then return (b, grouped.map fun (f, l) => (f, l.map fun (p, _) => { face := p, source := p }))
  let pieces := b.edges.zipIdx.map fun (e, i) =>
    match e.ends, cuts.filterMap fun (j, x) => if i = j then some x else none with
    -- A closed edge on which one seam ends is one edge still, from that place all the way round.
    | none, [x] => if touched.contains (i, x) then Brep.cutAt e [x] else [{ e with ends := some (x, x) }]
    | _, l => Brep.cutAt e l
  let replace := fun (c : Coedge) => match (c.number b).bind (pieces[·]?) with
    | some l => let l := l.map fun e => (⟨e, c.fwd⟩ : Coedge); if c.fwd then l else l.reverse
    | none => [c]
  let done ← grouped.mapM fun (f, l) => do
    return (f, ← l.mapM fun (part, touches, s) => do
      if touches.isEmpty && s.isNone then
        return ({ face := { part with loops := part.loops.map (·.flatMap replace) }, source := part } : Patch)
      let seams := (s.map (·.seams)).getD []
      let all := part.loops.flatten.flatMap replace ++ seams.flatMap fun e => [⟨e, true⟩, ⟨e, false⟩]
      let loops ← loopsOf (fun p d => do
        let (n, a) ← f.surf.seenFrom p d
        return (if f.out then n else -n, a)) all.length all
      return ⟨{ part with loops }, part, (s.map (·.written)).or (← roundTouch? b part touches)⟩)
  return ({ b with edges := pieces.flatten ++ found.flatMap (·.seams) }, done)

structure Made where
  entity : Nat
  edges : List Nat
  /-- A third of the integral of `x · n` over it, when known. -/
  volume : Option Val
  box : Option Box
  source : Face

def boxOf (l : List Box) : Option Box := match l with | b :: rest => some (rest.foldl Box.join b) | [] => none

/-- A box that the face `m` is certainly within, if one is known. Its `box` alone holds the ends of its edges. A face of a ruled
surface lies between its edges and its apex, if it has one. -/
private def Made.reach (m : Made) : Option Box := do
  let own ← m.box
  if m.source.loops.isEmpty then return own
  let b := (m.source.loops.flatten.filterMap (·.edge.curve.box?)).foldl Box.join own
  match m.source.surf with
  | .plane .. | .sphere .. | .cyl .. | .torus .. | .tube .. | .trough .. | .wall .. | .saddle .. => return b
  | .cone c .. | .horn c .. => return b.join (.point c)
  | .egg c u v w => return (Box.point c).grow (Iv.sqrtOfSquare (.ofSurd (u.dot u + v.dot v + w.dot w))).hi
  | .quad c a p q s =>
    -- About its axis it is round, and along it no part goes beyond its edges but to where it reaches the axis.
    let heights ← (if s.isZero then (if q.isZero then some [] else some [-(p / q)]) else do
      let d := q * q - 4 * p * s
      if d.sign < 0 then return []
      let r ← d.root?
      return [(-q + r) / (2 * s), (-q - r) / (2 * s)])
    let b := heights.foldl (fun b h => b.join (.point (c + a.smul h))) b
    return b.grow (max (b.hi.1 - b.lo.1) (max (b.hi.2.1 - b.lo.2.1) (b.hi.2.2 - b.lo.2.2)))
  | _ => none

/-- A box that the face `m` is not within a part of: it is about points of its edges, or about the whole face if that has none. -/
private def Made.held (m : Made) : Option Box :=
  if m.source.loops.isEmpty then m.box
  else boxOf (m.source.loops.flatten.flatMap fun e => .point e.edge.mark :: (e.ends.elim [] fun (p, q) => [.point p, .point q]))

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

/-- The loop `l` from a point that it passes twice, if there is one: Open CASCADE takes a loop that comes back to such a point
later on for one that crosses itself. -/
private def fromMeeting (l : List Coedge) : List Coedge :=
  let starts := l.map fun c => c.ends.map (·.1)
  l.rotateLeft ((starts.findIdx? fun p => p.isSome && starts.count p > 1).getD 0)

def body (b : Brep) : W (List Nat) := do
  let (b, grouped) ← patches b
  let corners := b.vertices (grouped.flatMap fun (_, group) => group.map (·.face))
  let edges ← b.edges.zipIdx.mapM fun (e, i) => do
    let which := fun (j : Nat) => match corners.find? (·.2.contains j) with
      | some (p, _) => (corners.filter (·.1 == p)).findIdx (·.2.contains j)
      | none => 0
    edge e.curve e.ends e.tips (which (2 * i), which (2 * i + 1))
  let number := fun (c : Coedge) => (c.number b).bind (edges[·]?)
  let stands := (edges.zip b.edges).map fun (n, e) =>
    (n, e, e.uses.filterMap fun u => (b.surfs[u.surf]?).map fun s => (s, u.out, u.fwd))
  modify fun s => { s with book.edges := stands ++ s.book.edges }
  let stand := fun (n : Nat) (s : Option (Surf × Bool)) => modify fun (st : State) => { st with book.faces := (n, s) :: st.book.faces }
  let mut made : List Made := []
  for (f, group) in grouped do
    for ⟨part, source, own?⟩ in group do
      let loops := part.loops
      if let .plate c u w s := f.surf then
        let written ← loops.mapM fun l => l.mapM fun e => do
          let some n := number e | refuse .unsupported "an edge that was not written before its face"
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
          stand n none
          made := ⟨n, own, if own.length > 1 then some third else some 0, some box, source⟩ :: made
        continue
      let mut own : List Nat := []
      let mut bounds : List Nat := []
      if loops.isEmpty then
        let l ← seams f.surf
        own := l.map (·.1)
        bounds := [← put ("FACE_OUTER_BOUND(''," ++ ref (← loop l) ++ ",.T.)")]
      for l in loops do
        let l' ← (fromMeeting l).mapM fun c => do
          let some n := number c | refuse .unsupported "an edge that was not written before its face"
          return (n, c.fwd)
        let l' := l' ++ (← hornSeam f loops)
        own := own ++ l'.map (·.1)
        bounds := bounds ++ [← put ((if bounds.isEmpty && loops.length = 1 then "FACE_OUTER_BOUND(''," else "FACE_BOUND(''," ) ++
          ref (← loop l') ++ ",.T.)")]
      let some_ := loops.flatten.findSome? fun e =>
        (e.ends.map (·.1)).or (e.edge.curve.frame?.map fun (c, u, _) => c + u)
      let (s, inward) ← if let some written := own? then written
      else if let some n := part.sheetNormal? then pure (← sheetSurface part n, false)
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
      else if let some written ← rounded? part then pure written
      else surface some_ ((f.loops.flatten.flatMap (Coedge.trail · |>.dropLast)).toArray.map fun p => ⟨p.x, p.y, p.z⟩) f.surf
      let n ← put ("ADVANCED_FACE(''," ++ refs bounds ++ "," ++ ref s ++ "," ++ tf (f.out != inward) ++ ")")
      stand n (some (f.surf, f.out))
      let third := (source.measure.toOption).map fun m =>
        Val.ofSurd (Surd.ofRat (1 / 3)) * ((V3.of m.centre).dot m.vector + m.about)
      let round := fun (o : P3) (r2 : Surd) => do
        let some r := (Iv.ofSurd r2).sqrt? | refuse .noRoot "a round face whose radius squared is below zero"
        return some ((Box.point o).grow r.hi)
      let box ← match f.surf, source.loops with
        | .sphere c r2, _ => round c r2
        | .torus c _ R r, _ => pure <| some ((Box.point c).grow (up (R.abs + r)))
        | .husk c u _ w long s, [] => pure <| some (Solid.Surf.huskBox c u w long s)
        | .quad c a p q s, [] =>
          let m := p - q * q / (4 * s)
          round (c + a.smul (-(q / (2 * s)))) (m - m / s * a.dot a)
        | _, _ => pure <| boxOf ((source.loops ++ part.loops).flatten.filterMap fun e => match e.ends with
          | some (p, q) => some ((Box.point p).join (Box.point q))
          | none => e.edge.curve.box?)
      made := ⟨n, own, third, box, source⟩ :: made
  modify fun s => { s with book.solids := made.map (·.entity) :: s.book.solids }
  let groups := shells made.length (made.map fun m => (m.entity, m.edges))
  let found ← groups.mapM fun g => do
    let own := made.filter fun m => g.contains m.entity
    let n ← put ("CLOSED_SHELL(''," ++ refs g ++ ")")
    let shell : Shell := ⟨n, (own.mapM fun (m : Made) => m.volume).map Val.sum, own.map (·.source)⟩
    return (shell, boxOf (own.filterMap Made.held), (own.mapM Made.reach).bind boxOf)
  let mayHold := fun (a b : Option Box) => match a, b with
    | some a, some b => a.lo.1 ≤ b.lo.1 && a.lo.2.1 ≤ b.lo.2.1 && a.lo.2.2 ≤ b.lo.2.2 &&
        b.hi.1 ≤ a.hi.1 && b.hi.2.1 ≤ a.hi.2.1 && b.hi.2.2 ≤ a.hi.2.2
    | _, _ => true
  -- A shell faces inward if its volume is negative. If the volume is unknown, it does if it has points outside of each box that
  -- another shell is certainly within, and otherwise the lines through the shell tell.
  let signed ← (groups.zip found).mapM fun (own, shell, box, _) => do
    if let some v := shell.volume then return (shell, decide ((← signOf "which way a shell faces" v) > 0))
    if found.any fun (other, _, b) => other.entity ≠ shell.entity && mayHold b box then
      let s ← get
      let some out := Reread.outward first s.text (s.book.faces.filter fun (n, _) => own.contains n)
        | refuse .unsupported "a shell that may be within another, of no known volume"
      return (shell, out)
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

/-- A name as the text between two quotes, in which a quote or a backslash stands twice. A character that is no printing one of ASCII
is left out, as it would need another encoding. -/
def quoted (name : String) : String :=
  String.ofList (name.toList.flatMap fun c => if c = '\'' || c = '\\' then [c, c] else if ' ' ≤ c && c ≤ '~' then [c] else [])

/-- What stands before a file's own entities, for a file with the description `about`, accurate to the length `within`. -/
private def head (name about within : String) : String :=
  "ISO-10303-21;\nHEADER;\nFILE_DESCRIPTION(('" ++ about ++ "'),'2;1');\nFILE_NAME('" ++ name ++
    "','',(''),(''),'leancad','leancad','');\n" ++
    "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 1 1 1 1 }'));\nENDSEC;\nDATA;\n" ++
    "#1=APPLICATION_CONTEXT('core data for automotive mechanical design processes');\n" ++
    "#2=APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2000,#1);\n" ++
    "#3=PRODUCT_CONTEXT('',#1,'mechanical');\n#4=PRODUCT_DEFINITION_CONTEXT('part definition',#1,'design');\n" ++
    "#5=(LENGTH_UNIT() NAMED_UNIT(*) SI_UNIT(.MILLI.,.METRE.));\n" ++
    "#6=(NAMED_UNIT(*) PLANE_ANGLE_UNIT() SI_UNIT($,.RADIAN.));\n" ++
    "#7=(NAMED_UNIT(*) SI_UNIT($,.STERADIAN.) SOLID_ANGLE_UNIT());\n" ++
    "#8=UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(" ++ within ++ "),#5,'distance_accuracy_value','confusion accuracy');\n" ++
    "#9=(GEOMETRIC_REPRESENTATION_CONTEXT(3) GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#8)) GLOBAL_UNIT_ASSIGNED_CONTEXT((#5,#6,#7)) REPRESENTATION_CONTEXT('','3D'));\n"

/-- The entities of a file with the name `name` that has the solids `body`, and what its edges and faces stand for. -/
def entities (name : String) (body : W (List Nat)) : Res (String × Reread.Ledger) := do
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
  return (s.text, s.book)

/-- What the writer may say beyond the comparison with the boundary. -/
private inductive Evidence where
  | boundary
  | missing
  | confirmed

private def writeChecked (evidence : Evidence) (name : String) (body : W (List Nat))
    (alter alterHead : String → String) : Res (String × Reread.Verdict) := do
  let name := quoted name
  let (data, book) ← entities name body
  let data := alter data
  -- Where the surfaces are not shown to be those of a loft, the file is looked at as that of any body.
  let lofted ← book.loft.mapM (Reread.lofted first data)
  let v ← match lofted.filter (·.left.isEmpty), book.sewn with
    | some v, _ => pure v
    | none, some sewn => Reread.fits first data sewn
    | none, none => Reread.check first data book
  let within := "1.E" ++ toString (-v.places)
  let about := if v.left.isEmpty then
      if lofted.any (·.left.isEmpty) then s!"compared with the loft whose numbers the kernel holds within {within}"
      else match evidence with
        | .boundary => s!"compared with its boundary within {within}"
        | .missing => "not checked: volume not confirmed from the recipe"
        | .confirmed => s!"checked against its solid within {within}"
    else if v.fitted then s!"written, its edges fit within {within}; the surfaces are not compared"
    else "not checked: " ++ String.intercalate ", " v.left
  let text := alterHead (head name about within) ++ data ++ "ENDSEC;\nEND-ISO-10303-21;\n"
  unless Reread.wrapped text data name about v.places do
    refuse .contradicted "the file written is not read back: a line before its first entity"
  return (text, v)

/-- `checked name body` is what `body` writes, as a complete STEP file, and what its check against the solids gave
(`Reread.check`), or against a loft (`Reread.lofted`). The text is read back for it, and refused if it is not one of these solids. What the
check does not show is in the file's description, after "not checked". Of a body whose surfaces have no equations it is only looked at whether its edges fit
(`Reread.fits`), and the description says no more than that.
`alter` changes the entities before they are read, and `alterHead` the lines before them, which is for tests of the check. -/
def checked (name : String) (body : W (List Nat)) (alter alterHead : String → String := id) : Res (String × Reread.Verdict) := do
  writeChecked .boundary name body alter alterHead

/-- `wrap name body` wraps what `body` writes in a complete STEP file. -/
def wrap (name : String) (body : W (List Nat)) : Res String := do return (← checked name body).1

/-- Only an unsupported measure can leave a boundary without a report. In that case
check the other faces too, since the first unsupported face stops the measurement. -/
private def boundaryReport (b : Brep) : Res (Option Report) := do
  if b.edges.isEmpty && b.whole.isEmpty then refuse .invalid "nothing is left of it: the solid has no volume, so there is no body to write"
  match b.measure with
  | .ok r => return some r
  | .error why =>
    if why.kind != .unsupported then .error why
    for f in ← b.faces do
      if let .error e := f.bounded then
        if e.kind != .unsupported then .error e
    return none

private def writeBodies (evidence : Evidence) (name : String) (l : List Brep)
    (alter alterHead : String → String) : Res (String × Reread.Verdict) := Res.during "step" do
  if l.any (!·.closed) then refuse .unclosed "an edge without a face on each side, so the boundary does not close"
  if l.isEmpty then refuse .invalid "nothing is left of it: the solid has no volume, so there is no body to write"
  if let .boundary := evidence then
    for b in l do
      if let some r ← boundaryReport b then
        discard <| r.checked none
  writeChecked evidence name (alter := alter) (alterHead := alterHead) do
    let mut ids := []
    for b in l do
      modify ({ · with points := [] })
      let made ← body b
      if made.isEmpty then refuse .invalid "the boundary gave no solid to write"
      ids := made :: ids
    return ids.reverse.flatten

/-- Bodies in one file, where no two share an edge or a vertex, and what the check of the file gave. `alter` and `alterHead` are
as for `checked`. -/
def fileChecked (name : String) (l : List Brep) (alter alterHead : String → String := id) : Res (String × Reread.Verdict) :=
  writeBodies .boundary name l alter alterHead

/-- Check signs even without bounds. An interval can confirm containment without
being narrow. The tolerance in the description belongs to the geometry alone. -/
def volumeAgrees (report : Option Report) (bounds : Res Tight.Answer) : Res Bool := do
  if let some r := report then
    if let .error _ := bounds then discard <| r.checked none
  let interval ← match bounds with
    | .ok w => pure (some (w.lo, w.hi))
    | .error why => if why.kind == .undecided || why.kind == .unsupported then pure none else .error why
  let some r := report | return false
  if interval.isNone then return false
  let result ← r.checked interval
  return (result matches .between ..) && r.volume.against r.volume.enclose 0 == some 1 &&
    r.area.all (fun a => (a.against a.enclose 0).any (· ≥ 0))

/-- Compare the report of this boundary with bounds obtained from its recipe. -/
def volumeConfirmed (s : Solid) (b : Brep) : Res Bool := do
  volumeAgrees (← boundaryReport b) s.volumeWithin

/-- Make each boundary once. Check every body, including those after a missing report. -/
def ofRecipes (name : String) (l : List Solid) : Res String := do
  let bodies ← l.mapM Brep.make
  let checks ← (l.zip bodies).mapM fun (s, b) => volumeConfirmed s b
  let evidence := if checks.all id then Evidence.confirmed else Evidence.missing
  return (← writeBodies evidence name bodies id id).1

/-- Bodies in one file, where no two share an edge or a vertex. -/
def file (name : String) (l : List Brep) : Res String := do return (← fileChecked name l).1

end LeanKernel.Step

/-- Solids as a STEP file, each as its own body, as `Solid.unite` leaves them. -/
def LeanKernel.Solid.steps (l : List LeanKernel.Solid) (name : String) : LeanKernel.Res String := Res.during "steps" do
  LeanKernel.Step.ofRecipes name l

/-- The boundary `b` as a STEP file. Without the recipe only the boundary is compared. -/
def LeanKernel.Brep.step (b : LeanKernel.Brep) (name : String) : LeanKernel.Res String :=
  LeanKernel.Step.file name [b]

/-- A recipe's solid as a STEP file. -/
def LeanKernel.Solid.step (s : LeanKernel.Solid) (name : String) : LeanKernel.Res String :=
  (steps [s] name).calledAs "step" "steps"
