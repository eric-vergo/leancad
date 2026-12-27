import LeanKernel.Step
import LeanKernel.Fit
import LeanKernel.Knit

/-!
# Solids bounded by surfaces of any kind

In this file we define solids whose boundary is not made of the surfaces the exact kernel (`Brep`) handles, and we write
them out as STEP. Such a solid is given by two things: whether a point is inside it, and the surfaces on which its
boundary lies, each a map of the unit square.

We trace every intersection curve of two surfaces and split it where a third surface crosses it. A segment of such a
curve bounds a face where the solid is on one side of the surface immediately to its left and not immediately to its
right. The rule is therefore the one the exact kernel uses, but everything here is computed in floating point. Nothing
in this file is exact, and nothing is proved.

## Main definitions

* `Skin`: a surface, given as a map of the unit square.
* `Shape`: a solid, given by a function below zero inside it and the surfaces on which its boundary lies.
* `crossing`: the intersection curves of two surfaces.
* `Shape.net`: the faces, edges and vertices of a solid.
* `Net.body`: the solid written out as STEP.
* `Shape.step`: the STEP file of a solid.

## Implementation notes

Surfaces join along their borders, and two surfaces that share a border share an edge. We search for intersections from
each pair of small patches whose bounding boxes overlap. So an intersection smaller than a patch can be missed, and two
surfaces that touch without crossing are refused or missed.

## Tags

B-rep, intersection curve, surface, face, edge, STEP
-/

namespace LeanKernel.Net

open scoped FloatConst

/-- The form in which a surface is written out. It is written as splines unless it is one of the analytic surfaces. -/
inductive Form where
  | spline
  | plane (o z : Pt)
  | cyl (o z : Pt) (r : Float)
  /-- A cone, given by its radius `r` at `o` and the rate `k` at which the radius grows along `z`. -/
  | cone (o z : Pt) (r k : Float)
  | ball (o : Pt) (r : Float)
  | ring (o z : Pt) (R r : Float)
deriving Inhabited, Repr

/-- A surface moved by a rigid motion. -/
def Form.map (f : Form) (move : Pt → Pt) : Form :=
  let way := fun (o z : Pt) => (move (o + z) - move o).unit
  match f with
  | .spline => .spline
  | .plane o z => .plane (move o) (way o z)
  | .cyl o z r => .cyl (move o) (way o z) r
  | .cone o z r k => .cone (move o) (way o z) r k
  | .ball o r => .ball (move o) r
  | .ring o z R r => .ring (move o) (way o z) R r

/-- `f.normal p` is the outward normal at `p` of the analytic surface `f`, as STEP defines it, computed from the
surface's own parameters. On the inner part of a torus that passes through its own axis (`R < 0`), it points into the
tube, as it does there from the far side of the axis. -/
def Form.normal (f : Form) (p : Pt) : Option Pt := match f with
  | .spline => none
  | .plane _ z => some z
  | .cyl o z _ => let w := p - o; some (w - z.smul (w.dot z)).unit
  | .cone o z r k => let w := p - o; let h := w.dot z
    some ((w - z.smul h).unit.smul (if r + k * h < 0 then -1 else 1) - z.smul k).unit
  | .ball o _ => some (p - o).unit
  | .ring o z R _ => let w := p - o; let e := (w - z.smul (w.dot z)).unit
    some ((w - e.smul R).unit.smul (if R < 0 then -1 else 1))

/-- `f.half p` is the nappe of the cone `f` on which `p` lies. -/
def Form.half (f : Form) (p : Pt) : Form := match f with
  | .cone o z r k => let h := (p - o).dot z; if r + k * h < 0 then .cone (o + z.smul h) z (-(r + k * h)) (-k) else f
  | _ => f

/-- `f.off p` is the distance from `p` to the analytic surface `f`. For a spline surface it is `1e300`, as if the
surface were not there. -/
def Form.off (f : Form) (p : Pt) : Float :=
  let split := fun (o z : Pt) => let w := p - o; let h := w.dot z; ((w - z.smul h).len, h)
  match f with
  | .spline => 1e300
  | .plane o z => ((p - o).dot z).abs
  | .cyl o z r => ((split o z).1 - r).abs
  -- This is the distance to both nappes.
  | .cone o z r k => let (d, h) := split o z; (d - (r + k * h).abs).abs / (1 + k * k).sqrt
  | .ball o r => ((p - o).len - r).abs
  | .ring o z R r => let (d, h) := split o z; (((d - R) * (d - R) + h * h).sqrt - r).abs

/-- `circleOf p q s tol` is the circle through `p`, `q` and `s`, given by its center, its axis and its radius. The
points run counterclockwise about the axis. It is `none` when the points are within `tol` of collinear. -/
def circleOf (p q s : Pt) (tol : Float) : Option (Pt × Pt × Float) :=
  let a := q - p; let b := s - p; let n := a.cross b
  if n.len ≤ tol * max a.len b.len then none else
    let w := ((b.smul (a.dot a) - a.smul (b.dot b)).cross n).smul (0.5 / (n.dot n))
    some (p + w, n.unit, w.len)

/-- A surface, given as a map of the unit square. -/
structure Skin where
  at_ : Float → Float → Pt
  form : Form := .spline
instance : Inhabited Skin := ⟨⟨fun _ _ => default, .spline⟩⟩

/-- `limit n h f` is the limit at `0` of the smooth curve `f`, extrapolated from its values at `h`, `2h`, … `n h`. It
is the value at `0` of the unique polynomial of degree less than `n` through those values. Each value is weighted by a
binomial coefficient of alternating sign, since the `n`th difference of that polynomial is zero. -/
def limit (n : Nat) (h : Float) (f : Float → Pt) : Pt := Id.run do
  let mut sum : Pt := ⟨0, 0, 0⟩
  let mut w := 1.0
  for i in [1:n + 1] do
    w := -w * (n + 1 - i).toFloat / i.toFloat
    sum := sum - (f (i.toFloat * h)).smul w
  return sum

def Skin.rates (s : Skin) (u v : Float) : Pt × Pt :=
  let h := 1e-5
  ((s.at_ (u + h) v - s.at_ (u - h) v).smul (0.5 / h), (s.at_ u (v + h) - s.at_ u (v - h)).smul (0.5 / h))
/-- The normal of a surface. It is taken from the surface's analytic form if it has one. At a tip it is the limit of
the normal there. -/
def Skin.normal (s : Skin) (u v : Float) : Pt :=
  let (a, b) := s.rates u v
  let n := a.cross b
  let n := if n.dot n > 1e-18 * (a.dot a) * (a.dot a) + 1e-18 * (b.dot b) * (b.dot b) then n else
    limit 4 2e-3 fun h => let (a, b) := s.rates (u + (0.5 - u) * h) (v + (0.5 - v) * h); (a.cross b).unit
  match s.form.normal (s.at_ u v) with
  | some w => if (w.dot n).abs > 0.5 * n.len then w.smul (if w.dot n < 0 then -n.len else n.len) else n
  | none => n

/-- `s.moved d` is the surface `s` offset by `d` along its normals. -/
def Skin.moved (s : Skin) (d : Float) : Skin :=
  -- A flat surface moves the same way everywhere, and its plane gives that move exactly.
  if let .plane o z := s.form then
    let w := z.smul (if z.dot (s.normal 0.5 0.5) < 0 then -d else d)
    ⟨fun u v => s.at_ u v + w, .plane (o + w) z⟩
  else
  let square := fun (u v : Float) =>
    -- These differences are fourth-order accurate over longer steps, so that curves on the result are traced closely.
    let h := 1e-3
    let rate := fun (f : Float → Pt) => (f h - f (-h)).smul 8 - (f (2 * h) - f (-2 * h))
    let a := rate fun t => s.at_ (u + t) v; let b := rate fun t => s.at_ u (v + t)
    (a.cross b, a.dot a + b.dot b)
  let way := fun (u v : Float) =>
    let (n, k) := square u v
    let in_ := fun (h : Float) => (square (u + (0.5 - u) * h) (v + (0.5 - v) * h)).1
    if n.len > 0.02 * k || n.len > 0.05 * (in_ 0.16).len then n.unit else
      -- Near a tip one tangent vanishes. There we extrapolate the normal from eight points further in, where it is
      -- well defined.
      (limit 8 0.02 fun h => (in_ h).unit).unit
  ⟨fun u v => s.at_ u v + (way u v).smul d, .spline⟩

/-- How the surfaces of a solid relate to its boundary. -/
inductive Made where
  /-- The surfaces cover the boundary, and may cover more than that. -/
  | over
  /-- The surfaces are exactly the boundary, whole, and each is joined to others all the way round. -/
  | whole
  /-- The surfaces cover the part between the last two, which are flat and share one axis. That part is a wedge, `n` of
  which go round the axis, so the whole is the part repeated `n` times. Anything else made from such a solid is no
  longer of this kind, and then lacks some of its surfaces. -/
  | part (n : Nat)
/-- A boolean determines whether the surfaces are the whole boundary. -/
instance : Coe Bool Made := ⟨fun b => if b then .whole else .over⟩
def Made.isWhole : Made → Bool
  | .whole => true
  | _ => false

/-- A solid, given by a function that is below zero inside it and by the surfaces on which its boundary lies. -/
structure Shape where
  skins : Array Skin
  side : Pt → Float
  plain : Made := .over
instance : Inhabited Shape := ⟨⟨#[], fun _ => 1, .over⟩⟩

def lower (a b : Pt) : Pt := ⟨min a.x b.x, min a.y b.y, min a.z b.z⟩
def upper (a b : Pt) : Pt := ⟨max a.x b.x, max a.y b.y, max a.z b.z⟩
@[inline] def meets (alo ahi blo bhi : Pt) : Bool :=
  alo.x ≤ bhi.x && blo.x ≤ ahi.x && alo.y ≤ bhi.y && blo.y ≤ ahi.y && alo.z ≤ bhi.z && blo.z ≤ ahi.z

/-- The coordinates of some points in sequence. Unlike taking a point out of an array, reading them allocates
nothing. -/
def floats (l : Array Pt) : FloatArray := l.foldl (fun (out : FloatArray) (p : Pt) => ((out.push p.x).push p.y).push p.z) FloatArray.empty

/-! ### Spatial lookup -/

/-- `offBox lo hi p` is the distance from `p` to the box with corners `lo` and `hi`. -/
def offBox (lo hi p : Pt) : Float := (p - upper lo (lower hi p)).len

/-- Boxes, each with its index, split in halves by their centers until few are left together. Each half carries its
bounding box, so that whatever meets a given box is found by looking only near it. -/
inductive Boxes where
  | few (l : Array (Nat × Pt × Pt))
  | halves (lo hi : Pt) (a b : Boxes)
deriving Inhabited

namespace Boxes
/-- `halved n l` splits the boxes `l` at most `n` times, each time across the axis along which their centers are spread
widest. -/
def halved : Nat → Array (Nat × Pt × Pt) → Boxes
  | 0, l => .few l
  | n + 1, l =>
    if l.size ≤ 8 then .few l else
      let mid := fun (x : Nat × Pt × Pt) => x.2.1 + x.2.2
      let least := l.foldl (fun m x => lower m (mid x)) (mid l[0]!)
      let most := l.foldl (fun m x => upper m (mid x)) (mid l[0]!)
      let w := most - least
      let way : Pt → Float := if w.x ≥ w.y && w.x ≥ w.z then Pt.x else if w.y ≥ w.z then Pt.y else Pt.z
      let m := (way least + way most) / 2
      let (a, b) := l.partition fun x => way (mid x) < m
      if a.isEmpty || b.isEmpty then .few l else
        .halves (l.foldl (fun m x => lower m x.2.1) l[0]!.2.1) (l.foldl (fun m x => upper m x.2.2) l[0]!.2.2) (halved n a) (halved n b)

/-- The spatial index of a list of boxes. A box that is empty, or has NaN coordinates, meets nothing. -/
def of (l : Array (Pt × Pt)) : Boxes :=
  halved 48 ((l.mapIdx fun i x => (i, x.1, x.2)).filter fun x => meets x.2.1 x.2.2 x.2.1 x.2.2)
def ofPlaces (l : Array Pt) : Boxes := of (l.map fun p => (p, p))

def gather (lo hi : Pt) : Boxes → Array Nat → Array Nat
  | .few l, out => l.foldl (fun out x => if meets x.2.1 x.2.2 lo hi then out.push x.1 else out) out
  | .halves c d a b, out => if meets c d lo hi then gather lo hi b (gather lo hi a out) else out

/-- The indices of the boxes that meet the box from `lo` to `hi`, in ascending order. -/
def meeting (t : Boxes) (lo hi : Pt) : Array Nat := (gather lo hi t #[]).qsort (· < ·)
/-- The indices of the boxes within `near` of `p` along each axis. -/
def about (t : Boxes) (p : Pt) (near : Float) : Array Nat :=
  let g : Pt := ⟨near, near, near⟩
  t.meeting (p - g) (p + g)

def off (p : Pt) : Boxes → Float
  | .few l => l.foldl (fun (m : Float) x => min m (offBox x.2.1 x.2.2 p)) 1e300
  | .halves lo hi _ _ => offBox lo hi p
/-- `nearest p far t best` is the distance from `p` to the nearest of the boxes, if that is less than `best`. The
distance to each is given by `far`. We do not call `far` for any box further away than a distance already found. -/
def nearest (p : Pt) (far : Nat → Float) : Boxes → Float → Float
  | .few l, best => l.foldl (fun (best : Float) x => if offBox x.2.1 x.2.2 p ≥ best then best else
      let d := far x.1; if d < best then d else best) best
  | .halves lo hi a b, best => if offBox lo hi p ≥ best then best else
      if off p a ≤ off p b then nearest p far b (nearest p far a best) else nearest p far a (nearest p far b best)
end Boxes

namespace Shape
def union (a b : Shape) : Shape := ⟨a.skins ++ b.skins, fun p => min (a.side p) (b.side p), false⟩
/-- `nearTo l others in_` keeps those surfaces of `l` that come near the bounding box of `others`, and those far from it
that lie inside the region `others` bound. That region may be unbounded, as a half-space is, and contain them whole. -/
def nearTo (l others : Array Skin) (in_ : Pt → Bool) : Array Skin := Id.run do
  let box := fun (s : Skin) => Id.run do
    let mut lo := s.at_ 0 0; let mut hi := lo; let mut step := 0.0
    for i in [0:17] do
      for j in [0:17] do
        let p := s.at_ (i.real / 16) (j.real / 16)
        if j > 0 then step := max step (p - s.at_ (i.real / 16) ((j - 1).real / 16)).len
        if i > 0 then step := max step (p - s.at_ ((i - 1).real / 16) (j.real / 16)).len
        lo := lower lo p; hi := upper hi p
    let g : Pt := ⟨step, step, step⟩
    return (lo - g, hi + g)
  let some first := others[0]? | return l
  let own : Array (Pt × Pt) := (l.map fun s => Task.spawn fun _ => box s).map Task.get
  let mut lo : Pt := (box first).1; let mut hi : Pt := (box first).2
  for s in others do
    -- The box only grows. Once all of the surfaces come near it, the remaining others change nothing.
    if own.all fun x => meets x.1 x.2 lo hi then return l
    let x : Pt × Pt := box s
    lo := lower lo x.1; hi := upper hi x.2
  return (Array.range l.size).filterMap fun i =>
    let x := own[i]!; if meets x.1 x.2 lo hi || in_ (l[i]!.at_ 0.5 0.5) then some l[i]! else none
/-- The surfaces of `a` that may also bound part of the inside of `b`. -/
def shares (a b : Shape) : Array Skin := nearTo a.skins b.skins fun p => b.side p < 0
def inter (a b : Shape) : Shape := ⟨shares a b ++ shares b a, fun p => max (a.side p) (b.side p), false⟩
def diff (a b : Shape) : Shape := ⟨a.skins ++ shares b a, fun p => max (a.side p) (-(b.side p)), false⟩
/-- `a.less l` is the body `a` minus all the bodies of `l` at once. The box in which the surfaces of `a` lie is computed
once for all of them. At a point already outside `a`, none of the others is evaluated. -/
def less (a : Shape) (l : Array Shape) : Shape :=
  ⟨a.skins ++ nearTo (l.flatMap (·.skins)) a.skins (fun p => a.side p < 0), fun p => Id.run do
    let mut d := a.side p
    for b in l do
      if d > 0 then return d
      d := max d (-(b.side p))
    return d, false⟩
/-- The union of many bodies. At a point already inside one of them, no other is evaluated. -/
def unite (l : Array Shape) : Shape :=
  ⟨l.flatMap (·.skins), fun p => Id.run do
    let mut d := 1e300
    for b in l do
      if d < 0 then return d
      d := min d (b.side p)
    return d, false⟩
instance : Union Shape := ⟨union⟩
instance : Inter Shape := ⟨inter⟩
instance : SDiff Shape := ⟨diff⟩
end Shape

/-! ### Roots -/

def worst (f : Array Float) : Float := f.foldl (fun m x => if x.abs > m then x.abs else if x.isNaN then 1e300 else m) 0

/-- `root f x0 reach tol h` is a common zero of the functions `f`, as many as there are unknowns, found by Newton's
method from the nearby start `x0`. It is `none` if the iteration moves farther than `reach` from the start. Derivatives
are taken over steps of `h`, and a function known less accurately needs a larger `h`. -/
def root (f : Array Float → Array Float) (x0 : Array Float) (reach : Float) (tol : Float) (h : Float := 1e-6) :
    Option (Array Float) := Id.run do
  let n := x0.size
  let mut x := x0
  let mut y := f x
  let mut jac : Array (Array Float) := #[]
  let mut was := 1e300
  for step in [0:24] do
    let off := worst y
    if off < tol * 1e-3 then return some x
    if off < tol && off ≥ was * 0.5 then return some x
    -- We keep the same Jacobian as long as it keeps working.
    if step = 0 || off > was * 0.1 then
      let cols := (Array.range n).map fun i =>
        let a := f (x.set! i (x[i]! + h)); let b := f (x.set! i (x[i]! - h))
        a.zipWith (fun p q => (p - q) / (2 * h)) b
      jac := (Array.range n).map fun r => cols.map (·[r]!)
    was := off
    let some d := solve (jac.zipWith (fun r y => r.push (-y)) y) | return none
    x := x.zipWith (· + ·) d
    let mut far := 0.0
    for i in [0:n] do far := max far (x[i]! - x0[i]!).abs
    if !(far ≤ reach) then return none
    y := f x
  return if worst y < tol then some x else none

/-! ### Curves -/

/-- A point of a curve, given by its position, its direction and its parameters on each surface on which it lies. -/
structure Knot where
  p : Pt
  way : Pt
  par : Array Float
deriving Inhabited

structure Strand where
  owners : Array Nat
  knots : Array Knot
  /-- The indices of the knots that are vertices. -/
  nodes : Array Nat := #[]
  /-- The point between two knots a given fraction of the way from the first. -/
  on : Knot → Knot → Float → Option Knot
  /-- The point between two knots where the curve crosses a surface, found from a nearby starting point. -/
  pass : Knot → Knot → Float → Skin → Float → Float → Option (Knot × Float × Float)
  /-- The surfaces the curve crosses, each with the crossing point and the surface's parameters there. -/
  hits : Array (Nat × Knot × Float × Float) := #[]
  /-- The crossings near a vertex the curve already has. -/
  near : Array (Nat × Knot × Float × Float) := #[]
  /-- The crossings at such a vertex itself. -/
  tips : Array (Nat × Knot × Float × Float) := #[]
instance : Inhabited Strand := ⟨⟨#[], #[], #[], fun _ _ _ => none, fun _ _ _ _ _ _ => none, #[], #[], #[]⟩⟩

/-- The bounding box of some knots. -/
def boxOf (l : Array Knot) : Pt × Pt := l.foldl (fun (a, b) k => (lower a k.p, upper b k.p)) (l[0]!.p, l[0]!.p)
/-- `reachOf l more` is a box containing the curve through the knots `l`, enlarged by `more`. Between two knots the
curve strays no further from them than they are apart. -/
def reachOf (l : Array Knot) (more : Float) : Pt × Pt :=
  let r := (Array.range (l.size - 1)).foldl (fun m i => max m (l[i + 1]!.p - l[i]!.p).len) 0 + more
  let g : Pt := ⟨r, r, r⟩; let (a, b) := boxOf l
  (a - g, b + g)

/-- A small patch of a surface, for locating points. -/
structure Patch where
  u : Float
  v : Float
  p : Pt
  lo : Pt
  hi : Pt
  /-- The normal of the patch, from the cross product of its diagonals. -/
  n : Pt
  /-- How far below and above the plane through `p` the patch extends. -/
  low : Float
  high : Float
  /-- The corners of the patch and the midpoints of its sides. -/
  q : Array Pt
  /-- Whether the two parameter directions of the patch are nearly parallel, or flip over, at a corner. -/
  folds : Bool
  /-- Dual vectors giving how far a point is from the middle of the patch along its two parameter directions, measured
  so that it is 1 from side to side. Each comes with how far a point of the patch or of a neighbouring patch may be,
  which is half as far again as its own border where that bulges. -/
  ways : Array (Pt × Float)
deriving Inhabited

/-- A surface divided into `nu` by `nv` patches. -/
structure Grid where
  nu : Nat
  nv : Nat
  cells : Array Patch
  lo : Pt
  hi : Pt
  /-- A spatial index of the patches, built when first needed. -/
  tree : Thunk Boxes
  /-- For a flat surface with four straight sides, its vertices in order around it. Otherwise it is empty. -/
  corners : Array Pt
  /-- The normal of each patch at its middle, also built when first needed. -/
  square : Thunk (Array Pt)
deriving Inhabited

def Skin.grid (s : Skin) (fine : Float) : Grid := Id.run do
  -- We take enough patches that each is within `fine` in length and turns little.
  let count := fun (f : Float → Float → Pt) => Id.run do
    let mut most := 0.0; let mut bend := 0.0
    for j in [0:5] do
      let v := j.real / 4
      let l := (Array.range 25).map fun i => f (i.real / 24) v
      let mut len := 0.0; let mut turn := 0.0
      for i in [1:25] do
        len := len + (l[i]! - l[i - 1]!).len
        if i > 1 then
          let a := (l[i]! - l[i - 1]!).unit; let b := (l[i - 1]! - l[i - 2]!).unit
          turn := turn + (a.cross b).len
      most := max most len; bend := max bend turn
    let n := max (most / fine) (bend * 5)
    return max 4 (min 64 (n.ceil.toUInt64.toNat))
  let nu := count s.at_
  let nv := count fun v u => s.at_ u v
  let pts := (Array.range (2 * nu + 1)).map fun i => (Array.range (2 * nv + 1)).map fun j =>
    s.at_ (i.real / (2 * nu).real) (j.real / (2 * nv).real)
  let mut cells : Array Patch := #[]
  let big : Pt := ⟨1e300, 1e300, 1e300⟩
  let mut lo := big; let mut hi := -big
  for i in [0:nu] do
    for j in [0:nv] do
      let mut a := big; let mut b := -big
      for k in [0:3] do
        for l in [0:3] do
          let p := (pts[2 * i + k]!)[2 * j + l]!
          a := lower a p; b := upper b p
      -- This is how far the patch bulges in between its corners.
      let m := (pts[2 * i + 1]!)[2 * j + 1]!
      let c := (((pts[2 * i]!)[2 * j]! + (pts[2 * i + 2]!)[2 * j + 2]!).smul 0.5 - m).len +
        (((pts[2 * i]!)[2 * j + 2]! + (pts[2 * i + 2]!)[2 * j]!).smul 0.5 - m).len
      let g : Pt := ⟨c * 0.5 + 1e-9, c * 0.5 + 1e-9, c * 0.5 + 1e-9⟩
      a := a - g; b := b + g
      lo := lower lo a; hi := upper hi b
      let at_ := fun (k l : Nat) => (pts[2 * i + k]!)[2 * j + l]!
      let q := #[at_ 0 0, at_ 1 0, at_ 2 0, at_ 0 1, at_ 2 1, at_ 0 2, at_ 1 2, at_ 2 2]
      let n := ((at_ 2 2 - at_ 0 0).cross (at_ 0 2 - at_ 2 0)).unit
      let mut low := 0.0; let mut high := 0.0
      for p in q do let h := (p - m).dot n; low := min low h; high := max high h
      let more := (high - low) * 0.3 + 1e-9
      let folds := #[(0, 0), (0, 2), (2, 0), (2, 2)].any fun (k, l) =>
        let su := (at_ 1 l - at_ k l).smul (1 - k.toFloat); let sv := (at_ k 1 - at_ k l).smul (1 - l.toFloat)
        (su.cross sv).dot n < 0.1 * su.len * sv.len
      let ways : Array (Pt × Float) :=
        let x := q[4]! - q[3]!; let y := q[6]! - q[1]!; let z := x.cross y; let k := 1 / z.dot z
        #[(y.cross z).smul k, (z.cross x).smul k].map fun (w : Pt) =>
          (w, q.foldl (fun (far : Float) (p : Pt) => max far ((p - m).dot w).abs) 0.8 * 1.5)
      cells := cells.push ⟨(i.real + 0.5) / nu.real, (j.real + 0.5) / nv.real, m, a, b, n, low - more, high + more, q, folds, ways⟩
  let all := cells; let size := (hi - lo).len
  let corners : Array Pt := if !(s.form matches .plane ..) then #[] else
    let first := pts[0]!; let last := pts[2 * nu]!
    let q := #[first[0]!, last[0]!, last[2 * nv]!, first[2 * nv]!]
    let straight := #[pts.map (·[0]!), last, pts.map (·[2 * nv]!), first].all fun (l : Array Pt) =>
      let way := (l.back! - l[0]!).unit; l.all fun (p : Pt) => ((p - l[0]!).cross way).len < 1e-9 * size
    let n := (q[1]! - q[0]!).cross (q[3]! - q[0]!)
    let round := (Array.range 4).all fun (i : Nat) =>
      ((q[(i + 1) % 4]! - q[i]!).cross (q[(i + 2) % 4]! - q[(i + 1) % 4]!)).dot n > 1e-12 * n.dot n
    if straight && round then q else #[]
  return ⟨nu, nv, all, lo, hi, Thunk.mk fun _ => .of (all.map fun (c : Patch) => (c.lo, c.hi)), corners,
    Thunk.mk fun _ => all.map fun (c : Patch) => (s.normal c.u c.v).unit⟩

/-- `inCommon a b least` is the midpoint of the segment that the flat quadrilaterals with vertices `a` and `b` have in
common, if that segment is longer than `least`. -/
def inCommon (a b : Array Pt) (least : Float) : Option Pt := Id.run do
  let square := fun (q : Array Pt) => ((q[1]! - q[0]!).cross (q[3]! - q[0]!)).unit
  let n := square a; let m := square b
  if (n.cross m).len < 1e-4 then return none
  let w := (n.cross m).unit; let d := w.cross n
  let o := a[0]! + d.smul ((b[0]! - a[0]!).dot m / d.dot m)
  -- We cut the line through a point of both planes down to the interval that each quadrilateral leaves of it.
  let mut lo := -1e300; let mut hi := 1e300
  for (q, z) in #[(a, n), (b, m)] do
    for i in [0:4] do
      let into := z.cross (q[(i + 1) % 4]! - q[i]!)
      let x := (o - q[i]!).dot into; let goes := w.dot into
      let along := goes.abs < 1e-12 * into.len
      if along && x < 0 then return none
      if !along && goes > 0 then lo := max lo (-x / goes)
      if !along && goes < 0 then hi := min hi (-x / goes)
  return if hi - lo > least then some (o + w.smul ((lo + hi) / 2)) else none

def sheetsOf (grids : Array Grid) : Boxes := .of (grids.map fun g => (g.lo, g.hi))

/-- `c.holds p` checks whether a point `p` over the patch `c` may lie on that patch, and not only on one further along.
This matters because a long oblique patch lies in a box much larger than itself. Where the patch folds, its parameter
directions decide nothing. -/
def Patch.holds (c : Patch) (p : Pt) : Bool :=
  c.folds || c.ways.all fun ((w, far) : Pt × Float) => !(((p - c.p).dot w).abs > far)

/-- The parameters of a patch from which we search for the foot of a point over it. These are the parameters of its
middle and, where it folds, also those of the nearest of its points, since two nearly parallel directions determine
little as far away as its middle. -/
def Grid.starts (g : Grid) (c : Patch) (p : Pt) : Array (Float × Float) :=
  if !c.folds then #[(c.u, c.v)] else
    let k := (Array.range c.q.size).foldl (fun (m i : Nat) => if (c.q[i]! - p).len < (c.q[m]! - p).len then i else m) 0
    let (i, j) := (#[(-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)] : Array (Float × Float))[k]!
    #[(c.u, c.v), (c.u + 0.5 * i / g.nu.real, c.v + 0.5 * j / g.nv.real)]

/-- `c.reaches d` checks whether the patch `c`, or a neighbour of it, may reach the slab in which the patch `d` lies,
and within that slab reach `d` or a neighbour of it. -/
def Patch.reaches (c d : Patch) : Bool := Id.run do
  let mut lo := (c.p - d.p).dot d.n; let mut hi := lo
  for p in c.q do let h := (p - d.p).dot d.n; lo := min lo h; hi := max hi h
  let more := (c.high - c.low) * 0.5
  if !(lo - more ≤ d.high && hi + more ≥ d.low) then return false
  if c.folds || d.folds then return true
  for (w, far) in d.ways do
    let mut least := (c.p - d.p).dot w; let mut most := least
    for p in c.q do let h := (p - d.p).dot w; least := min least h; most := max most h
    let wide := (most - least) * 0.5
    if least - wide > far || most + wide < -far then return false
  return true

def both (a b : Skin) (x : Array Float) : Pt := a.at_ x[0]! x[1]! - b.at_ x[2]! x[3]!

/-- `wayAt a b x` is the direction of the intersection curve of the surfaces `a` and `b` at the parameters `x` of each.
It is zero where they are tangent. -/
def wayAt (a b : Skin) (x : Array Float) : Pt :=
  let n := (a.normal x[0]! x[1]!).unit; let m := (b.normal x[2]! x[3]!).unit
  n.cross m

/-- `onBoth a b x m w reach tol` is the point on both surfaces `a` and `b` in the plane through `m` across the curve,
with normal `w`. At each step we move to the intersection of the two tangent planes and that plane. -/
def onBoth (a b : Skin) (x : Array Float) (m w : Pt) (reach tol : Float) : Option (Array Float) := Id.run do
  let u0 := x[0]!; let v0 := x[1]!; let s0 := x[2]!; let t0 := x[3]!
  let mut u := u0; let mut v := v0; let mut s := s0; let mut t := t0
  let mut was := 1e300
  for _ in [0:16] do
    let p := a.at_ u v; let q := b.at_ s t
    let off := max (p - q).len ((p - m).dot w).abs
    if off < tol * 1e-3 || (off < tol && off ≥ was * 0.5) then return some #[u, v, s, t]
    was := off
    let (au, av) := a.rates u v; let (bs, bt) := b.rates s t
    let n := au.cross av; let k := bs.cross bt
    -- This is the point `p + d`, with `d` perpendicular to `n`, on the other surface's tangent plane and on the cross
    -- plane.
    let e := (q - p).dot k; let f := (m - p).dot w
    let det := n.dot (k.cross w)
    let d := ((w.cross n).smul e + (n.cross k).smul f).smul (1 / det)
    let g := p + d - q
    let nn := n.dot n; let kk := k.dot k
    let du := (d.cross av).dot n / nn; let dv := (au.cross d).dot n / nn
    let ds := (g.cross bt).dot k / kk; let dt := (bs.cross g).dot k / kk
    u := u + du; v := v + dv; s := s + ds; t := t + dt
    if !((u - u0).abs ≤ reach && (v - v0).abs ≤ reach && (s - s0).abs ≤ reach && (t - t0).abs ≤ reach) then return none
  let p := a.at_ u v
  return if (p - b.at_ s t).len < tol && ((p - m).dot w).abs < tol then some #[u, v, s, t] else none

def knotOf (a b : Skin) (x : Array Float) (near : Pt) : Knot :=
  let w := wayAt a b x
  let w := if w.len < 1e-7 then near.unit else w.unit
  ⟨a.at_ x[0]! x[1]!, if w.dot near < 0 then -w else w, x⟩

/-- `s.step u v d` is the step `d` along the surface `s` at `(u, v)`, written in its parameters. -/
def Skin.step (s : Skin) (u v : Float) (d : Pt) : Float × Float :=
  let (a, b) := s.rates u v
  let n := a.cross b; let k := 1 / (n.dot n)
  ((d.cross b).dot n * k, (a.cross d).dot n * k)

/-- `s.foot p u v` is the parameters of the point of the surface `s` nearest `p`, found starting from the nearby
parameters `(u, v)`. -/
def Skin.foot (s : Skin) (p : Pt) (u v : Float) : Float × Float := Id.run do
  let mut u := u; let mut v := v; let mut was := 1e300
  for _ in [0:40] do
    let (a, b) := s.step u v (p - s.at_ u v)
    if !(a.abs + b.abs < 1e3) then return (u, v)
    let k := min 1 (0.1 / (max a.abs b.abs + 1e-300))
    let x := max 0 (min 1 (u + k * a)); let y := max 0 (min 1 (v + k * b))
    let much := (x - u).abs + (y - v).abs
    u := x; v := y
    -- We stop as close as we get, also where the parameters stall or a border we would cross holds them back.
    if a.abs + b.abs < 1e-14 || (much < 1e-12 && much ≥ was * 0.5) then break
    was := much
  return (u, v)

/-- Whether a parameter `t` of a surface is at one of its borders, or next to it. -/
def rim (t : Float) : Bool := t.abs < 1e-4 || (t - 1).abs < 1e-4

/-- Whether a border of one of the surfaces `a` and `b` also lies on the other near a point. With `parts` it must lie
along one of the other's own borders, where that border only separates them. Otherwise it must lie inside the other,
with the two facing the same way there, where they touch. We test beside the point, since at the point itself a surface
that folds there faces no direction at all. -/
def lies (a b : Skin) (x : Array Float) (side : Nat) (edge size : Float) (parts : Bool) : Bool :=
  let (s, t, u, v, f, g) := if side < 2 then (a, b, x[0]!, x[1]!, x[2]!, x[3]!) else (b, a, x[2]!, x[3]!, x[0]!, x[1]!)
  #[0.06, -0.06].any fun d =>
    let (u, v) := if side % 2 = 0 then (edge, v + d) else (u + d, edge)
    let p := s.at_ u v
    -- We search from beside the point on that surface too.
    #[(0, 0), (d, 0), (-d, 0), (0, d), (0, -d)].any fun (i, j) =>
      let (f, g) := t.foot p (max 0 (min 1 (f + i))) (max 0 (min 1 (g + j)))
      (min (min f (1 - f)) (min g (1 - g)) < 1e-3) == parts && (t.at_ f g - p).len < size * 1e-8 &&
        (parts || ((s.normal u v).unit.cross (t.normal f g).unit).len < 1e-5)

/-- The tolerance to which a surface standing in for a slower one matches it, for a shape of size one. -/
def held : Float := 1e-9

/-- `s.keeps l u v size` checks whether the points `l` in sequence, starting near the parameters `(u, v)` of the surface
`s`, all lie on it to within `held`. If they do, nothing distinguishes one of them from another as the place where it is
crossed, and we return the parameters of the last. Given `foot`, it checks instead whether they all lie on a curve of
the surface. -/
def Skin.keeps (s : Skin) (l : Array Pt) (u v size : Float) (foot : Pt → Float → Float → Float × Float := s.foot) :
    Option (Float × Float) :=
  l.foldlM (init := (u, v)) fun (u, v) p =>
    let (u, v) := foot p u v
    if (s.at_ u v - p).len < 2 * held * size then some (u, v) else none

/-- `atCorner a b n size` moves the end `n` of a curve of the surfaces `a` and `b` to a vertex. Where the two surfaces
coincide to within `held` from the end of the curve on to a vertex of either that lies ahead of it, the curve ends at
that vertex, the nearest such one. They must coincide as surfaces, not only along a shared line, so they face the same
way there and halfway to the vertex. -/
def atCorner (a b : Skin) (n : Knot) (size : Float) : Knot := Id.run do
  let mut best := n; let mut near := 1e300
  if (wayAt a b n.par).len > 1e-3 then return n
  for (one, two, i, j) in #[(a, b, 0, 2), (b, a, 2, 0)] do
    let (x, y) := (n.par[i]!, n.par[i + 1]!)
    for (u, v) in #[(0.0, 0.0), (0, 1), (1, 0), (1, 1)] do
      let p := one.at_ u v; let far := (p - n.p).len
      if far < near && (p - n.p).dot n.way > -1e-9 * size then
        let way := (Array.range 8).map fun k => let t := (k + 1).real / 8; one.at_ (x + (u - x) * t) (y + (v - y) * t)
        let one_ := (two.keeps (way.extract 0 4) n.par[j]! n.par[j + 1]! size).any fun (f, g) =>
          ((one.normal ((x + u) / 2) ((y + v) / 2)).unit.cross (two.normal f g).unit).len ≤ 1e-3
        if let some (f, g) := if one_ then two.keeps way n.par[j]! n.par[j + 1]! size else none then
          best := { n with p, par := if i = 0 then #[u, v, f, g] else #[f, g, u, v] }; near := far
  return best

/-- The end part of a curve that ends on a border both its surfaces share, or along which they touch.

Near such a border the surfaces separate by very little, roughly the square of the distance from the border, so a common
point is lost in the accuracy of each surface and any point of the border looks like one. We therefore determine the
curve from points well away from the border and continue it as the polynomial through them. On a border both surfaces
share, the curve ends at one point of that border on either surface, which is also determined: where the surface folds
there, if it does. -/
structure Tail where
  side : Nat
  edge : Float
  /-- How far from the border the nearest of the points is. -/
  off : Float
  told : Array (Array Float)
  /-- How far from the border the curve ends. Closer than that, it can no longer be distinguished from the border. -/
  stop : Float := 0

/-- `t.par x` is the parameters of both surfaces along the curve, as a function of the parameter `x` that goes to the
border. -/
def Tail.par (t : Tail) (x : Float) : Array Float := (Array.range 4).map fun j => Id.run do
  let mut q := t.told.map (·[j]!)
  for r in [1:q.size] do
    for i in [0:q.size - r] do
      let a := (t.told[i]!)[t.side]!; let b := (t.told[i + r]!)[t.side]!
      q := q.set! i (((b - x) * q[i]! + (x - a) * q[i + 1]!) / (b - a))
  return q[0]!

def Tail.knot (t : Tail) (a : Skin) (x : Float) (near : Pt) : Knot :=
  let at_ := fun (x : Float) => let f := t.par x; a.at_ f[0]! f[1]!
  let d := (if t.edge < 0.5 then 1e-3 else -1e-3) * t.off
  let w := at_ (x + d) - (if (x - t.edge).abs < d.abs then at_ x else at_ (x - d))
  ⟨at_ x, if w.dot near < 0 then -w.unit else w.unit, t.par x⟩

/-- Whether the knot `k` is on the curve. -/
def Tail.has (t : Tail) (k : Knot) : Bool :=
  let x := k.par[t.side]!
  (x - t.edge).abs < t.off * 1.000001 && worst ((k.par.extract 0 4).zipWith (· - ·) (t.par x)) < 1e-2

/-- `t.on a k l s` is the point a fraction `s` of the way from the knot `k` to the knot `l`, measured by distance from
the border. We measure it so because the curve may approach the border as the square of that distance. -/
def Tail.on (t : Tail) (a : Skin) (k l : Knot) (s : Float) : Knot :=
  let off := fun (k : Knot) => let x := k.par[t.side]!
    if t.edge < 0.5 then max x t.stop else min x (1 - t.stop)
  t.knot a (off k + (off l - off k) * s) (l.p - k.p)

/-- `nearest f p t` is the parameter of the point of the curve `f` nearest `p`, found starting from the nearby
parameter `t`. -/
def nearest (f : Path) (p : Pt) (t : Float) : Float := Id.run do
  let mut x := t
  for _ in [0:30] do
    let h := 1e-6
    let d := (f (x + h) - f (x - h)).smul (0.5 / h)
    let g := 1e-4; let m := f x
    let bend := (f (x + g) + f (x - g) - m.smul 2).smul (1 / (g * g))
    -- We use the curvature, since otherwise the steps grow from far outside a tight bend.
    let k := d.dot d; let k' := k - (p - m).dot bend
    let e := (p - m).dot d / (if k' > 0.05 * k then k' else k)
    if !e.isFinite then return x
    x := max 0 (min 1 (x + max (-0.1) (min 0.1 e)))
    if e.abs < 1e-14 then break
  return x

/-- `s.border side` is a border of the surface `s`. Sides `0` and `1` are those of the first parameter, and sides `2`
and `3` those of the second. -/
def Skin.border (s : Skin) (side : Nat) (t : Float) : Pt :=
  match side with | 0 => s.at_ 0 t | 1 => s.at_ 1 t | 2 => s.at_ t 0 | _ => s.at_ t 1

/-- `s.atRim p u v size` is the parameters `(u, v)` of the point `p` of the surface `s`, replaced by those on a border
where `p` is on that border to within `held`. This is needed because a surface that folds along a border moves off it
more slowly than its parameters do, so the parameters found for a point on it may be well inside. -/
def Skin.atRim (s : Skin) (p : Pt) (u v size : Float) : Float × Float :=
  if rim u || rim v then (u, v) else
    let e := if u < 0.5 then 0.0 else 1.0; let g := if v < 0.5 then 0.0 else 1.0
    let a := nearest (fun (t : Float) => s.at_ e t) p v; let b := nearest (fun (t : Float) => s.at_ t g) p u
    if (s.at_ e a - p).len < 2 * held * size then (e, a) else if (s.at_ b g - p).len < 2 * held * size then (b, g) else (u, v)

/-- `folds square v` is where the normal `square` of a surface flips along a border, near the parameter `v`. The
surface folds there. -/
def folds (square : Float → Pt) (v : Float) : Option Float := Id.run do
  let mut lo := max 0 (v - 0.05); let mut hi := min 1 (v + 0.05)
  let way := square lo
  if way.dot (square hi) > 0 then return none
  for _ in [0:50] do
    let m := (lo + hi) / 2
    if way.dot (square m) > 0 then lo := m else hi := m
  return some ((lo + hi) / 2)

/-- `besideAt across v` is the point nearest the parameter `v` where two surfaces that share a border are tangent along
it. Nowhere else can another of their curves leave the border. The argument `across` is the signed inclination of one
surface to the other. It is `none` if they are tangent all along the border, or nowhere near `v`. -/
def besideAt (across : Float → Float) (v : Float) : Option Float := Id.run do
  let n := 16
  let lo := max 0 (v - 0.05); let hi := min 1 (v + 0.05)
  let at_ := fun (i : Nat) => lo + (hi - lo) * i.real / n.real
  let l := (Array.range (n + 1)).map fun (i : Nat) => across (at_ i)
  if worst l < 1e-3 then return none
  let mut best : Option Float := none
  for i in [0:n] do
    -- For two values that are effectively zero, the signs mean nothing.
    if (l[i]! < 0 : Bool) == (l[i + 1]! < 0 : Bool) || max l[i]!.abs l[i + 1]!.abs < 1e-5 then continue
    let mut a := at_ i; let mut b := at_ (i + 1)
    for _ in [0:50] do
      let m := (a + b) / 2
      if (across m < 0 : Bool) == (l[i]! < 0 : Bool) then a := m else b := m
    let x := (a + b) / 2
    if best.all fun (y : Float) => (x - v).abs < (y - v).abs then best := some x
  return best

/-- Five points of a curve at multiples of `e` from a border it reaches, following its points in `out`, together with
those points of `out` that are further away. The distances may instead be taken from a parameter line inside the
surface, in the direction `into` from it, which is up for `1` and down for `-1`. -/
def tellAt (a b : Skin) (out : Array Knot) (first side : Nat) (edge e tol : Float)
    (into : Float := if edge < 0.5 then 1 else -1) : Option (Array (Array Float) × Array Knot) := do
  let off := fun (k : Knot) => (k.par[side]! - edge).abs
  let kept := (Array.range out.size).filterMap fun i => if i < first || off out[i]! > 5.0001 * e then some out[i]! else none
  let k := kept.back?.getD out[first]!
  let (da, db) := a.step k.par[0]! k.par[1]! k.way; let (dc, dd) := b.step k.par[2]! k.par[3]! k.way
  let way := #[da, db, dc, dd]
  let free := ((List.range 4).filter (· != side)).toArray
  let mut told : Array (Array Float) := #[]
  for j in [0:5] do
    let x := edge + into * e * (5 - j).toFloat
    -- We interpolate between the knots the point lies between, or extrapolate from the last knot along its direction.
    -- After that, we continue from the points already found.
    let g := if let some (p, q) := if told.size < 2 then ((out.extract first out.size).zip (out.extract (first + 1) out.size)).find? fun (p, q) =>
          off p ≥ (x - edge).abs && off q ≤ (x - edge).abs else none then
        let s := (x - p.par[side]!) / (q.par[side]! - p.par[side]!)
        (p.par.extract 0 4).zipWith (fun p q => p + s * (q - p)) q.par
      else if told.size < 2 then
        let f := told.back?.getD k.par
        (f.extract 0 4).zipWith (fun f' d => f' + d * (x - f[side]!) / way[side]!) way
      else ({ side, edge, off := e, told } : Tail).par x
    let full := fun (z : Array Float) => free.zipIdx.foldl (init := g.set! side x) fun f (i, c) => f.set! i z[c]!
    let z ← root (fun z => let d := both a b (full z); #[d.x, d.y, d.z]) (free.map (g[·]!)) 0.1 tol
    guard (z.all fun c => -1e-7 < c && c < 1 + 1e-7)
    told := told.push (full z)
  return (told, kept)

/-- A curve brought to such a border, given by its computed points and its end part.

The closer to the border we compute it from, the less it bends on the way, but the less accurately its position is
known. So we compute it from the distance at which its end point changes least when one point is dropped. -/
def tailed (a b : Skin) (out : Array Knot) (side : Nat) (edge tol : Float) (both_ : Option Nat := none)
    (into : Float := if edge < 0.5 then 1 else -1) : Option (Array Knot × Tail) := do
  let off := fun (k : Knot) => (k.par[side]! - edge).abs
  -- This is the point from which on the curve only gets closer.
  let first := (List.range (out.size - 1)).foldr (init := out.size - 1) fun i n =>
    if n = i + 1 && off out[i]! > off out[n]! then i else n
  let all := off out[first]! / 5
  let far := min 0.03 all
  let mut best : Option (Float × Tail × Array Knot) := none
  let from_ := fun (e : Float) => (tellAt a b out first side edge e tol into).map fun (told, kept) =>
    let t : Tail := { side, edge, off := e, told }
    (worst ((t.par edge).zipWith (· - ·) ({ t with told := told.extract 1 5 }.par edge)), t, kept)
  for i in [0:7] do
    let e := far / (2 ^ i).toFloat
    if e < 1e-4 then break
    if let some x := from_ e then
      if x.1 < (best.map (·.1)).getD 1e300 then best := some x else break
  -- Closer to the border than `held`, any point by it would do as a point of the curve, and the result is worthless.
  -- Beside where a surface passes through itself, such a point can be far off in its parameters. In that case we
  -- compute from further away.
  let parts := fun (x : Float × Tail × Array Knot) =>
    let (s, i) := if side < 2 then (a, 0) else (b, 2)
    let f := x.2.1.told.back!; let p := s.at_ f[i]! f[i + 1]!
    let line := fun (v : Float) => if side % 2 = 0 then s.at_ edge v else s.at_ v edge
    (line (nearest line p f[if side % 2 = 0 then i + 1 else i]!) - p).len > 2 * held * (tol * 1e11)
  if !best.any parts then
    let mut other : Option (Float × Tail × Array Knot) := none
    for i in [0:7] do
      let e := all / (2 ^ i).toFloat
      if e ≤ far then break
      if let some x := from_ e then
        if parts x && x.1 < (other.map (·.1)).getD 1e300 then other := some x
    best := other <|> best
  let (_, t0, kept) ← best
  let e := t0.off; let told := t0.told; let mut t := t0
  let way := (kept.back?.getD out[first]!).way
  -- This handles a border of the other surface that the curve reaches together with this one, so that both have it.
  let mut turns := false
  if let some i := both_ then
    let on := fun (v : Float) => if side = 0 then (edge, v) else (v, edge)
    -- Next to a vertex, the end snaps to the vertex.
    let corner := fun (v : Float) => if v < 1e-3 then 0 else if v > 1 - 1e-3 then 1 else v
    let fold := folds (fun v => a.normal (on v).1 (on v).2) (t.par edge)[1 - side]!
    let g := t.par edge; let there := if g[i]! < 0.5 then 0.0 else 1.0
    let on' := fun (v : Float) => if i = 2 then (there, v) else (v, there)
    -- A normal that turns fast may do so without a fold, some way from where the curve ends. The curve ends where the
    -- two surfaces are tangent, as they are at a fold too.
    let across := fun (v : Float) =>
      let p := a.at_ (on v).1 (on v).2
      let w := on' (nearest (fun (w : Float) => b.at_ (on' w).1 (on' w).2) p g[5 - i]!)
      let x := max 0 (v - 1e-5); let y := min 1 (v + 1e-5)
      ((a.normal (on v).1 (on v).2).unit.cross (b.normal w.1 w.2).unit).dot (a.at_ (on y).1 (on y).2 - a.at_ (on x).1 (on x).2).unit
    let told_ := g[1 - side]!
    let ends := fold.map fun (f : Float) => (besideAt across told_).getD f
    let v := corner (ends.getD told_)
    turns := match fold, ends with
      | some f, some e => (f - e).abs < 1e-3
      | _, _ => false
    let p := a.at_ (on v).1 (on v).2
    let v' := corner (nearest (fun v => b.at_ (on' v).1 (on' v).2) p g[5 - i]!)
    if (b.at_ (on' v').1 (on' v').2 - p).len < tol * 1e3 then
      t := { t with told := told.push #[(on v).1, (on v).2, (on' v').1, (on' v').2] }
  let last := t.knot a edge way
  let par := last.par.map fun c => if c < 1e-5 then 0 else if c > 1 - 1e-5 then 1 else c
  let all := kept ++ told.map fun f => knotOf a b f way
  -- Where the surface folds, a point does not determine its parameters. But there the curve runs along the border,
  -- closer the nearer it gets. It ends where the two coincide to within `held`, and the border continues it.
  if let (true, some i) := (turns, both_) then
    let on := fun (j : Nat) (v : Float) => par.set! j v
    let put := fun (s : Skin) (j : Nat) (f : Array Float) => s.at_ f[j]! f[j + 1]!
    let mut x := e
    for _ in [0:30] do
      x := x / 2
      let k := t.knot a (if edge < 0.5 then x else 1 - x) way
      let v := nearest (fun v => put a 0 (on (1 - side) v)) k.p k.par[1 - side]!
      let f := on (1 - side) v; let p := put a 0 f
      if (p - k.p).len < tol * 1e11 * held then
        let f := f.set! (5 - i) (nearest (fun v => put b 2 (on (5 - i) v)) p k.par[5 - i]!)
        return (all.push ⟨p, k.way, f⟩, { t with stop := x })
  return (all.push { last with par, p := a.at_ par[0]! par[1]! }, t)

/-- `leavesBetween x y rx ry` checks whether a parameter going from `x` to `y` inside a surface's range, with
derivatives `rx` and `ry` over the step at each end, leaves that range in between. -/
def leavesBetween (x y rx ry : Float) : Bool := #[0.1, 0.25, 0.4, 0.5, 0.6, 0.75, 0.9].any fun (t : Float) =>
  let s := 1 - t
  let z := x * (s * s * (1 + 2 * t)) + y * (t * t * (3 - 2 * t)) + t * s * (s * rx - t * ry)
  z < -1e-7 || z > 1 + 1e-7

/-- `follow a b x0 sign size` is the intersection curve of the surfaces `a` and `b`, traced from the point with
parameters `x0` to a border, or back round to where it began. -/
def follow (a b : Skin) (x0 : Array Float) (sign : Float) (size : Float) : Array Knot × Bool × Option Tail := Id.run do
  let tol := size * 1e-11
  let w0 := (wayAt a b x0).unit.smul sign
  let start : Knot := ⟨a.at_ x0[0]! x0[1]!, w0, x0⟩
  let mut out : Array Knot := #[start]
  let mut h := size / 100
  let mut gone := 0.0
  let mut most := (wayAt a b x0).len     -- The steepest angle at which the two have crossed.
  let mut asked := 0.0; let mut straight := false     -- The step that reached another curve, and whether to step over.
  for _ in [0:6000] do
    let k := out.back!
    let x := k.par
    let (da, db) := a.step x[0]! x[1]! k.way
    let (dc, dd) := b.step x[2]! x[3]! k.way
    -- No step is much longer than a narrow surface is wide.
    h := min h (max (1.5 / (worst #[da, db, dc, dd] + 1e-300)) (size * 1e-6))
    let next := #[x[0]! + h * da, x[1]! + h * db, x[2]! + h * dc, x[3]! + h * dd]
    let reach := 0.2 + 3 * h * worst #[da, db, dc, dd]
    let got := onBoth a b next (k.p + k.way.smul h) k.way reach tol
    let mut ok := false
    if h < size * 1e-8 then return (out, false, none)
    match got with
    | none => h := h / 2
    | some y =>
      -- A shared border lies on both surfaces all along and is not an intersection. A curve that reaches it ends there.
      let edge := fun (y : Array Float) (i : Nat) => if y[i]! < 0.5 then 0.0 else 1.0
      let other := fun (y : Array Float) => #[2, 3].find? fun i => rim y[i]!
      let shared := fun (y : Array Float) => if !(rim y[0]! || rim y[1]!) || !(rim y[2]! || rim y[3]!) then none else
        #[0, 1].find? fun i => rim y[i]! && lies a b y i (edge y i) size true
      if out.size > 1 then
        if let some i := shared y then
          if let some (l, t) := tailed a b out i (edge y i) tol (other y) then return (l, false, some t)
          h := h / 2; continue
      let outside := fun (y : Array Float) => (List.range 4).filter fun i => y[i]! < 0 || y[i]! > 1
      let over := outside y
      let n := knotOf a b y k.way
      let turn := n.way.dot k.way
      -- Of two curves side by side, each has the surfaces the other way round. Where that flips, the step has landed on
      -- the next curve. If it flips however short the step, two curves cross there, and we go straight on.
      let next_ := !straight && over.isEmpty && ((wayAt a b x).dot k.way) * ((wayAt a b y).dot n.way) < 0
      if next_ && asked == 0 then asked := h
      if next_ && h ≤ size * 1e-5 then h := asked; straight := true
      else if turn < 0.98 || ((n.p - k.p).unit.dot k.way) < 0.99 || next_ then h := h / 2
      -- Nor may the curve leave a surface and come back within one step.
      else if over.isEmpty && (let (ea, eb) := a.step y[0]! y[1]! n.way; let (ec, ed) := b.step y[2]! y[3]! n.way
          let r := #[da, db, dc, dd]; let q := #[ea, eb, ec, ed]
          (List.range 4).any fun (i : Nat) => leavesBetween x[i]! y[i]! (h * r[i]!) (h * q[i]!)) then h := h / 2
      else if over.isEmpty then
        -- We check whether we are back at the start.
        let d := start.p - k.p
        let along := d.dot k.way
        if gone > 3 * h && out.size > 3 && along > 0 && along ≤ h * 1.0001 && d.len < 1.5 * h &&
            (d - k.way.smul along).len < 0.2 * h && start.way.dot n.way > 0.9 then
          let close := (List.range 4).all fun i => (x0[i]! - x[i]!).abs < 0.25
          if close then return (out.push { start with way := start.way }, true, none)
        let cross := (wayAt a b y).len
        most := max most cross
        if most > 1e-3 && cross < min 4e-3 (0.03 * most) then
          let off := fun (y : Array Float) (i : Nat) => min y[i]! (1 - y[i]!)
          -- The curve must be heading toward the border, not running along it.
          if let some i := (List.range 4).find? fun i =>
              off y i < 0.02 && off x i - off y i > 0.05 * worst (y.zipWith (· - ·) x) && lies a b y i (edge y i) size false then
            if let some (l, t) := tailed a b (out.push n) i (edge y i) tol then return (l, false, some t)
            h := h / 2; continue
        out := out.push n; gone := gone + h; ok := true; asked := 0; straight := false
        if turn > 0.998 then h := min (h * 1.6) (size / 20)
      else
        -- We find the border the curve reaches first.
        let mut best : Option (Knot × Float) := none; let mut side := 0
        for i in over do
          let edge := if y[i]! < 0 then 0.0 else 1.0
          let free := (List.range 4).filter (· != i)
          let full := fun (z : Array Float) => Id.run do
            let mut f := x
            f := f.set! i edge
            for (j, c) in free.zipIdx do f := f.set! j z[c]!
            return f
          let t := (edge - x[i]!) / (y[i]! - x[i]!)
          let z0 := (free.map fun j => x[j]! + t * (y[j]! - x[j]!)).toArray
          match root (fun z => let d := both a b (full z); #[d.x, d.y, d.z]) z0 reach tol with
          | some z =>
            let f := full z
            let n := knotOf a b f k.way
            let along := (n.p - k.p).dot k.way
            -- The border the curve sets out from is not one it reaches, except that a curve shorter than the step ends
            -- there too.
            let left := (x[i]! - edge).abs < 1e-9 && along < 1e-7 * size
            if z.all (fun c => c ≥ -1e-9 && c ≤ 1 + 1e-9) && along > -1e-7 * size && along < 1.5 * h && !left then
              if (best.map (·.2)).getD 1e300 > along then best := some ({ n with par := f.map fun c => max 0 (min 1 c) }, along); side := i
          | none => pure ()
        match best with
        | some (n, along) =>
          let edge := if y[side]! < 0 then 0.0 else 1.0
          let (f, g) := a.atRim n.p n.par[0]! n.par[1]! size; let (f', g') := b.atRim n.p n.par[2]! n.par[3]! size
          let par := #[f, g, f', g']
          if let some i := shared par then
            if let some (l, t) := tailed a b out i (if par[i]! < 0.5 then 0 else 1) tol (other par) then return (l, false, some t)
            h := h / 2; continue
          if most > 1e-3 && lies a b n.par side edge size false then
            if let some (l, t) := tailed a b out side edge tol then return (l, false, some t)
            h := h / 2; continue
          -- Where its direction is known, the last step turns no more than any other.
          if (wayAt a b n.par).len > 1e-3 && n.way.dot k.way < 0.98 && h > size * 1e-6 then h := h / 2; continue
          let n := atCorner a b n size
          -- Where the surfaces touch, their normals do not determine the direction. We then take it from the circle
          -- that has the last direction and passes through here.
          let d := (n.p - k.p).unit; let way := d.smul (2 * d.dot k.way) - k.way
          let n := if (wayAt a b n.par).len ≤ 1e-3 && along > 1e-5 * size && n.way.dot way < 0.98 then { n with way } else n
          if along > 1e-7 * size || out.size = 1 then out := out.push n
          else out := out.pop.push n
          return (out, false, none)
        | none => h := h / 2
    if ok then continue
  return (out, false, none)

/-- `holds l p tol` checks whether the sequence of knots `l` passes within `tol` of the point `p`. -/
def holds (l : Array Knot) (p : Pt) (tol : Float) : Bool := Id.run do
  for i in [1:l.size] do
    let a := l[i - 1]!; let b := l[i]!
    let d := b.p - a.p
    let h := d.len
    let t := (p - a.p).dot d / (d.dot d)
    if t > -0.1 && t < 1.1 && (p - a.p).len < 1.2 * h + tol then
      let t := max 0 (min 1 t)
      let t2 := t * t; let t3 := t2 * t
      let q := a.p.smul (2 * t3 - 3 * t2 + 1) + a.way.smul (h * (t3 - 2 * t2 + t)) +
        b.p.smul (3 * t2 - 2 * t3) + b.way.smul (h * (t3 - t2))
      if (p - q).len < tol + 0.002 * h then return true
  return false

/-- `s.passes p tol` checks whether the strand `s` passes within `tol` of `p`, using the curve itself between the knots
rather than a cubic. -/
def Strand.passes (s : Strand) (p : Pt) (tol : Float) : Bool :=
  (Array.range (s.knots.size - 1)).any fun i => Id.run do
    let a := s.knots[i]!; let b := s.knots[i + 1]!
    let d := b.p - a.p; let h := d.len
    if (p - a.p).len > 1.2 * h + tol then return false
    let mut t := 0.0; let mut q := a.p
    for _ in [0:12] do
      t := max 0 (min 1 (t + (p - q).dot d / (h * h + 1e-300)))
      let some k := s.on a b t | return false
      q := k.p
      if (p - q).len < tol then return true
    return false

/-- `cubic a b t` is the cubic Hermite curve between the knots `a` and `b`, at the parameter `t`. -/
def cubic (a b : Knot) (t : Float) : Pt :=
  let l := (b.p - a.p).len; let s := 1 - t
  a.p.smul (s * s * (1 + 2 * t)) + b.p.smul (t * t * (3 - 2 * t)) + a.way.smul (l * t * s * s) - b.way.smul (l * t * t * s)

/-- `forkAt a b x0 size` is a point where the surfaces `a` and `b` touch, searched for from their parameters `x0`.

It is a single point on both to within `held`, where they face the same way, and from which they separate to one side
along one direction and to the other side along another. So two of their curves cross there. Along a line they share or
touch along, or where they touch and separate to one side only, there is no such point. -/
def forkAt (a b : Skin) (x0 : Array Float) (size : Float) : Option (Array Float) := do
  -- We find where the two come closest. There the offset from one to the other is perpendicular to the first, and the
  -- two are parallel.
  let x ← root (fun (x : Array Float) =>
    let (au, av) := a.rates x[0]! x[1]!; let (bs, bt) := b.rates x[2]! x[3]!
    let n := (au.cross av).unit; let d := both a b x
    #[n.dot bs.unit, n.dot bt.unit, d.dot au.unit / size, d.dot av.unit / size]) x0 0.2 1e-8
  guard (x.all fun (c : Float) => c > 1e-6 && c < 1 - 1e-6)
  guard ((both a b x).len < 2 * held * size)
  -- We measure how one surface turns relative to the other over a step along either of two directions. These are the
  -- second derivatives of their gap.
  let n := (a.normal x[0]! x[1]!).unit; let m := (b.normal x[2]! x[3]!).unit
  let same : Float := if n.dot m < 0 then -1 else 1
  let e := (a.rates x[0]! x[1]!).1.unit; let f := n.cross e
  let turns := fun (w : Pt) =>
    let at_ := fun (h : Float) =>
      let (u, v) := a.step x[0]! x[1]! (w.smul h); let (s, t) := b.step x[2]! x[3]! (w.smul h)
      (a.normal (x[0]! + u) (x[1]! + v)).unit - (b.normal (x[2]! + s) (x[3]! + t)).unit.smul same
    at_ (1e-3 * size) - at_ (-1e-3 * size)
  let p := turns e; let q := turns f
  let (k, l, g, h) := (p.dot e, p.dot f, q.dot e, q.dot f)
  guard (k * h - l * g < -1e-4 * (k * k + l * l + g * g + h * h))
  return x

/-- The points where two surfaces touch through which one of their curves `knots` runs, each with the knot at which it
lies. These are where the surfaces start crossing the other way round, or where they cross at the shallowest angle. -/
def forksOn (a b : Skin) (knots : Array Knot) (size : Float) : Array (Nat × Array Float) :=
  let cross := knots.map fun (k : Knot) => (wayAt a b k.par).dot k.way
  let most := worst cross
  (Array.range knots.size).filterMap fun (i : Nat) =>
    if i = 0 then none else
    let c := cross[i]!; let d := cross[i - 1]!
    if !(c * d < 0 || (i + 1 < knots.size && c.abs < 0.05 * most && c.abs ≤ d.abs && c.abs ≤ cross[i + 1]!.abs)) then none else
      (forkAt a b (if c.abs < d.abs then knots[i]! else knots[i - 1]!).par size).map fun (x : Array Float) => (i, x)

/-- `stepOff a b p` is how close the cubic between the knots `a` and `b` comes to `p`. -/
def stepOff (a b : Knot) (p : Pt) : Float := Id.run do
  let d := b.p - a.p
  let mut t := max 0 (min 1 ((p - a.p).dot d / (d.dot d + 1e-300)))
  for _ in [0:6] do t := max 0 (min 1 (t + (p - cubic a b t).dot d / (d.dot d + 1e-300)))
  return (p - cubic a b t).len

/-- The intersection curves `l` of two surfaces, each with how its ends are determined, split where two of them cross,
which is where the surfaces touch.

How close to such a point a curve can be found goes as the square root of the surfaces' accuracy, and there it may
equally well cross over from one curve to the other. So each part ends at the point itself, and is determined there from
points well away from it, as at a border. The result is `none` if there is no such point. -/
def forked (a b : Skin) (l : Array (Array Knot × Array Tail)) (size : Float) : Option (Array (Array Knot × Array Tail)) := Id.run do
  let mut places : Array (Pt × Array Float × Float) := #[]
  for (knots, _) in l do
    for (_, x) in forksOn a b knots size do
      let p := a.at_ x[0]! x[1]!
      if places.any fun ((q, _, _) : Pt × Array Float × Float) => (q - p).len < size * 1e-5 then continue
      -- This is the neighbourhood around the point. It must contain no border on which a curve ends.
      let far := l.foldl (init := size * 1e-3) fun (m : Float) ((knots, _) : Array Knot × Array Tail) =>
        #[knots[0]!, knots.back!].foldl (init := m) fun (m : Float) (k : Knot) => if k.par.any rim then min m (0.3 * (k.p - p).len) else m
      if far > size * 3e-5 then places := places.push (p, x, far)
  if places.isEmpty then return none
  -- This is a part that reaches such a point, ended there.
  let ended : Array Knot → Array Float → Option (Array Knot × Tail) := fun part x => do
    let k ← part.back?
    let p := a.at_ x[0]! x[1]!; let w := (p - k.p).unit
    let (da, db) := a.step k.par[0]! k.par[1]! w; let (dc, dd) := b.step k.par[2]! k.par[3]! w
    let d := #[da, db, dc, dd]
    let side := (Array.range 4).foldl (fun (m i : Nat) => if d[i]!.abs > d[m]!.abs then i else m) 0
    let (all, t) ← tailed a b part side x[side]! (size * 1e-11) none (if d[side]! > 0 then -1 else 1)
    let all := all.pop.push { all.back! with p, par := x }
    -- We keep its starting point as it was.
    let all := if (all[0]!.p - part[0]!.p).len < size * 1e-8 then all.set! 0 part[0]! else all
    return (all, { t with told := t.told.push x })
  let back := fun (l : Array Knot) => l.reverse.map fun (k : Knot) => { k with way := -k.way }
  let mut out : Array (Array Knot × Array Tail) := #[]
  for (knots, tails) in l do
    -- These are the parts in between, each with the points at which it begins and ends.
    let at_ := (Array.range (knots.size - 1)).map fun (i : Nat) =>
      places.findIdx? fun ((p, _, far) : Pt × Array Float × Float) => stepOff knots[i]! knots[i + 1]! p < far
    let mut parts : Array (Array Knot × Option Nat × Option Nat) := #[]
    let mut from_ := 0; let mut begin_ : Option Nat := none
    for i in [0:at_.size] do
      if let some j := at_[i]! then
        if i = 0 || at_[i - 1]! != some j then parts := parts.push (knots.extract from_ (i + 1), begin_, some j)
        from_ := i + 1; begin_ := some j
    if parts.isEmpty then out := out.push (knots, tails); continue
    parts := parts.push (knots.extract from_ knots.size, begin_, none)
    -- A curve that began or stopped at the point itself has no part there.
    parts := parts.filter fun ((part, i, j) : Array Knot × Option Nat × Option Nat) =>
      part.size > 1 || #[i, j].all fun (j : Option Nat) => j.all fun (j : Nat) => (part[0]!.p - places[j]!.1).len ≥ places[j]!.2.2
    let told : Option (Array (Array Knot × Array Tail)) := parts.mapM fun ((part, i, j) : Array Knot × Option Nat × Option Nat) => do
      let (part, tails) ← match j with
        | some j => (ended part places[j]!.2.1).map fun ((l, t) : Array Knot × Tail) => (l, tails.push t)
        | none => some (part, tails)
      match i with
        | some i => (ended (back part) places[i]!.2.1).map fun ((l, t) : Array Knot × Tail) => (back l, tails.push t)
        | none => some (part, tails)
    match told with
    | some l => out := out ++ l
    | none => out := out.push (knots, tails)
  return some out

/-- `crossing ia ib a b ga gb size starts tips` is the intersection curves of the surfaces `a` and `b`, which have
indices `ia` and `ib` and grids `ga` and `gb`. -/
def crossing (ia ib : Nat) (a b : Skin) (ga gb : Grid) (size : Float)
    (starts tips : Array (Array Float)) : Array Strand := Id.run do
  let mut out : Array Strand := #[]
  let mut rows : Array (Array Knot × Array Tail) := #[]     -- The knots and the ends of each curve.
  if !meets ga.lo ga.hi gb.lo gb.hi then return out
  let tol := size * 2e-12
  -- We find the point a fraction of the way between two knots from how the surfaces' parameters change at each. This
  -- gives a starting guess, how far the point may be from it, and whether a candidate can be it. Two surfaces that
  -- share a border continue into each other beyond it, lying on both, and the curve may run right beside it. So the
  -- point must be inside both, and between the two knots in their parameters as well.
  let start := fun (k l : Knot) (t : Float) =>
    let far := l.par.zipWith (· - ·) k.par; let h := (l.p - k.p).len
    let goes := fun (q : Knot) =>
      let (da, db) := a.step q.par[0]! q.par[1]! q.way; let (dc, dd) := b.step q.par[2]! q.par[3]! q.way
      let r := #[da, db, dc, dd].map (· * h)
      if worst r < 3 * worst far then r else far
    let (r, q) := (goes k, goes l)
    let x := (Array.range 4).map fun i =>
      k.par[i]! + t * far[i]! + t * ((1 : Float) - t) * (((1 : Float) - t) * (r[i]! - far[i]!) - t * (q[i]! - far[i]!))
    (x, min 0.5 (0.5 * worst far + 1e-6))
  let within := fun (x : Array Float) => (x.extract 0 4).all fun c => -1e-7 < c && c < 1 + 1e-7
  let on := fun (tails : Array Tail) (k l : Knot) (t : Float) =>
    if let some e := tails.find? fun e => e.has k && e.has l then some (e.on a k l t) else
    let d := l.p - k.p; let (x, reach) := start k l t
    ((onBoth a b x (k.p.mix l.p t) d.unit reach tol).filter within).map fun x => knotOf a b x d
  let pass := fun (tails : Array Tail) (k l : Knot) (t : Float) (s : Skin) (u v : Float) =>
    if let some e := tails.find? fun e => e.has k && e.has l then
      (root (fun x => let f := e.par x[0]!; let d := a.at_ f[0]! f[1]! - s.at_ x[1]! x[2]!; #[d.x, d.y, d.z])
        #[(e.on a k l t).par[e.side]!, u, v] 0.5 tol).map fun x => (e.knot a x[0]! (l.p - k.p), x[1]!, x[2]!)
    else
    ((root (fun x => let p := a.at_ x[0]! x[1]!; let d := p - b.at_ x[2]! x[3]!; let e := p - s.at_ x[4]! x[5]!
      #[d.x, d.y, d.z, e.x, e.y, e.z]) ((start k l t).1 ++ #[u, v]) 0.5 tol).filter within).map fun x =>
        (knotOf a b (x.extract 0 4) (l.p - k.p), x[4]!, x[5]!)
  -- For a curve begun or ended beside a point where the surfaces touch, its ends do not determine whether we already
  -- have it, but two points well inside it do. Where two curves cross, though, a curve may switch from one to the
  -- other, and be new before that point and not after. Then we use two points of each part in between. We measure by
  -- arc length, not by knots, since knots crowd at such a point, where all curves look alike.
  let had := fun (out : Array Strand) (all : Array Knot) (tails : Array Tail) (near : Float) =>
    let far := (Array.range (all.size - 1)).foldl (init := #[(0 : Float)]) fun (l : Array Float) (i : Nat) =>
      l.push (l.back! + ((all[i + 1]!).p - (all[i]!).p).len)
    let long := far.back!
    let at_ := fun (x : Float) =>
      let i := ((Array.range (all.size - 1)).find? fun (i : Nat) => far[i + 1]! ≥ x).getD 0
      ((on tails all[i]! all[i + 1]! ((x - far[i]!) / (far[i + 1]! - far[i]! + 1e-300))).getD all[i]!).p
    let first := at_ (0.37 * long)
    if !out.any fun (s : Strand) => s.passes first near then false else
      let ends := #[(0 : Float)] ++ ((forksOn a b all size).map fun ((i, _) : Nat × Array Float) => far[i]!) ++ #[long]
      let parts := ((Array.range (ends.size - 1)).map fun (i : Nat) => (ends[i]!, ends[i + 1]!)).filter
        fun ((x, y) : Float × Float) => y - x > size * 1e-4
      (if parts.isEmpty then #[((0 : Float), long)] else parts).all fun ((x, y) : Float × Float) =>
        let inner := #[0.37, 0.61].map fun (t : Float) => at_ (x + t * (y - x))
        out.any fun (s : Strand) => inner.all fun (p : Pt) => s.passes p near
  let strand := fun (all : Array Knot) (tails : Array Tail) =>
    ({ owners := #[ia, ib], knots := all, nodes := #[0, all.size - 1], on := on tails, pass := pass tails } : Strand)
  -- We start from where a border of one surface crosses the other, since every curve that has ends has them there.
  let begun : Array Strand → Array Float → Option (Array Knot × Array Tail) := fun out y => Id.run do
    let w := wayAt a b y
    if w.len < 1e-5 then return none
    -- On a border of each, the two surfaces are side by side there and the border is the curve, except at a vertex
    -- where the curve leaves both.
    let edge := fun (t : Float) => t < 1e-6 || t > 1 - 1e-6
    let one := edge y[0]! || edge y[1]!; let two := edge y[2]! || edge y[3]!
    let p := a.at_ y[0]! y[1]!
    if out.any fun s => (s.knots[0]!.p - p).len < size * 1e-6 || (s.knots.back!.p - p).len < size * 1e-6 then return none
    let slant := w.len; let w := w.unit
    let leaves := fun (s : Skin) (u v : Float) => let (x, z) := s.rates u v
      (!edge u || (w.cross z.unit).len > 1e-3) && (!edge v || (w.cross x.unit).len > 1e-3)
    if one == two && !(one && slant > 1e-3 && leaves a y[0]! y[1]! && leaves b y[2]! y[3]!) then return none
    let (da, db) := a.step y[0]! y[1]! w; let (dc, dd) := b.step y[2]! y[3]! w
    let d := #[da, db, dc, dd]
    -- A point counts as on a border by the test above, since it is known no better than that, and from slightly inside
    -- it a direction leads out.
    let in_ := fun (sign : Float) => (List.range 4).all fun i =>
      !edge y[i]! || (if y[i]! < 0.5 then sign * d[i]! > 0 else sign * d[i]! < 0)
    let sign := if in_ 1 then 1.0 else if in_ (-1) then -1.0 else 0.0
    if sign == 0 then return none
    let (all, _, tail) := follow a b y sign size
    if all.size < 2 || (all.back!.p - p).len < size * 1e-6 && all.size < 4 || had out all tail.toArray (size * 1e-6) then return none
    return some (all, tail.toArray)
  for y in starts do
    if let some (all, tails) := begun out y then out := out.push (strand all tails); rows := rows.push (all, tails)
  -- These are the places from which to search for a curve, each given by the parameters on both surfaces, the point,
  -- its direction, and how far from those parameters it may be. Two flat surfaces intersect in one segment, from border
  -- to border. We start in the middle of it if none was found from the borders above. Otherwise we start from pairs of
  -- patches of the two surfaces.
  let seeds : Array (Array Float × Pt × Pt × Array Float) :=
    if ga.corners.size = 4 && gb.corners.size = 4 then
      match (if out.isEmpty then inCommon ga.corners gb.corners (size * 1e-6) else none) with
      | none => #[]
      | some m => let (u, v) := a.foot m 0.5 0.5; let (s, t) := b.foot m 0.5 0.5; #[(#[u, v, s, t], m, wayAt a b #[u, v, s, t], #[0.1, 0.1, 0.1, 0.1])]
    else
      let near := #[1 / ga.nu.real, 1 / ga.nv.real, 1 / gb.nu.real, 1 / gb.nv.real]
      (ga.tree.get.meeting gb.lo gb.hi).flatMap fun (i : Nat) =>
        let c := ga.cells[i]!
        (gb.tree.get.meeting c.lo c.hi).filterMap fun (k : Nat) =>
          let d := gb.cells[k]!
          if c.reaches d && d.reaches c then some (#[c.u, c.v, d.u, d.v], (c.p + d.p).smul 0.5, (ga.square.get[i]!).cross gb.square.get[k]!, near) else none
  for (x, m, w, near) in seeds do
    if w.len < 1e-9 then continue
    let some y := onBoth a b x m w.unit (3 * worst near) tol | continue
    if (Array.range 4).any fun (i : Nat) => (y[i]! - x[i]!).abs > near[i]! then continue
    -- Where the surfaces share a border, they lie side by side.
    if y.any fun t => t < 1e-6 || t > 1 - 1e-6 then continue
    let w := wayAt a b y
    if w.len < 1e-4 then continue
    let p := a.at_ y[0]! y[1]!
    if out.any fun s => holds s.knots p (size * 1e-6) then continue
    let (up, round, tail) := follow a b y 1 size
    let (all, tails) ← if round then pure (up, #[]) else
      let (down, _, tail') := follow a b y (-1) size
      pure ((down.reverse.pop.map fun k => { k with way := -k.way }) ++ up, tail.toArray ++ tail'.toArray)
    if all.size < 2 then continue
    if had out all tails (size * 1e-6) then continue
    out := out.push (strand all tails); rows := rows.push (all, tails)
  -- A curve may be too short for the patches to find, and may begin at a vertex the borders already have.
  for y in tips do
    if let some (all, tails) := begun out y then out := out.push (strand all tails); rows := rows.push (all, tails)
  let some parts := forked a b rows size | return out
  -- Two curves that crossed over into each other at such a point have parts that are the same.
  return parts.foldl (init := #[]) fun (out : Array Strand) ((all, tails) : Array Knot × Array Tail) =>
    if had out all tails (size * 1e-5) then out else out.push (strand all tails)

def borderPar (side : Nat) (t : Float) : Array Float :=
  match side with | 0 => #[0, t] | 1 => #[1, t] | 2 => #[t, 0] | _ => #[t, 1]

/-- A segment of a border of a surface, with points along it. -/
structure Rim where
  skin : Nat
  side : Nat
  a : Float
  b : Float
  pts : Array Pt
deriving Inhabited

def Rim.at_ (r : Rim) (skins : Array Skin) (t : Float) : Pt := (skins[r.skin]!).border r.side (r.a + (r.b - r.a) * t)

/-- Every border of the surfaces `skins`, split where another ends on it, so that any two coincide either all along or
nowhere. -/
def rims (skins : Array Skin) (near : Float) : Array Rim := Id.run do
  let n := 32
  let make := fun (i side : Nat) (a b : Float) =>
    (⟨i, side, a, b, (Array.range (n + 1)).map fun k => (skins[i]!).border side (a + (b - a) * k.real / n.real)⟩ : Rim)
  let all := (skins.mapIdx fun i _ => Task.spawn fun _ => ((Array.range 4).map fun side => make i side 0 1).filter fun r =>
    -- We drop a border that degenerates to a point.
    r.pts.any fun p => (p - r.pts[0]!).len > 10 * near).flatMap Task.get
  -- These are the points where the borders end, each point once.
  let tips := all.flatMap fun r => #[r.pts[0]!, r.pts[n]!]
  let boxes := Boxes.ofPlaces tips
  let mut first := Array.replicate tips.size false
  for i in [0:tips.size] do
    let p := tips[i]!
    if !(boxes.about p (2 * near)).any fun j => first[j]! && (p - tips[j]!).len < near then first := first.set! i true
  let ends := (Array.range tips.size).filterMap fun i => if first[i]! then some tips[i]! else none
  let boxes := Boxes.ofPlaces ends
  return (all.map fun r => Task.spawn fun _ => Id.run do
    let mut lo := r.pts[0]!; let mut hi := lo
    for p in r.pts do lo := lower lo p; hi := upper hi p
    let mut step := near
    for k in [1:n + 1] do step := max step (r.pts[k]! - r.pts[k - 1]!).len
    let g : Pt := ⟨step, step, step⟩
    let mut cuts : Array Float := #[]
    for i in boxes.meeting (lo - g) (hi + g) do
      let p := ends[i]!
      let mut best := 0; let mut far := 1e300
      for k in [0:n + 1] do
        let d := (r.pts[k]! - p).len
        if d < far then far := d; best := k
      if far > step then continue
      let t := nearest ((skins[r.skin]!).border r.side) p (best.real / n.real)
      let q := r.at_ skins t
      if (q - p).len < near && (q - r.pts[0]!).len > 2 * near && (q - r.pts[n]!).len > 2 * near then
        if !cuts.any fun x => (r.at_ skins x - q).len < 2 * near then cuts := cuts.push t
    if cuts.isEmpty then return #[r]
    let l := (#[0.0] ++ cuts ++ #[1.0]).qsort (· < ·)
    return (Array.range (l.size - 1)).map fun k => make r.skin r.side l[k]! l[k + 1]!).flatMap Task.get

/-- The borders of all surfaces, with those that are the same curve merged into one. -/
def seams (skins : Array Skin) (size : Float) : Array Strand := Id.run do
  let near := size * 1e-7
  let todo := rims skins near
  let boxes := Boxes.ofPlaces (todo.map fun r => r.pts[0]!)
  let first := fun (r : Rim) => r.pts[0]!; let last := fun (r : Rim) => r.pts[32]!
  -- For each border, we find the later ones that are the same curve, each with its parameter as a function of this
  -- one's.
  let mates : Array (Task (Array (Nat × (Float → Float)))) := (Array.range todo.size).map fun a => Task.spawn fun _ =>
    let r := todo[a]!; let curve : Path := r.at_ skins
    -- Such a border begins where this one begins or ends.
    ((boxes.about (first r) (2 * near) ++ boxes.about (last r) (2 * near)).qsort (· < ·)).filterMap fun (b : Nat) => Id.run do
      if b ≤ a then return none
      let q := todo[b]!
      let fwd : Bool := (first q - first r).len < near && (last q - last r).len < near
      let back : Bool := (first q - last r).len < near && (last q - first r).len < near
      if !fwd && !back then return none
      let full := fun (t : Float) => q.a + (q.b - q.a) * t
      -- One that begins where it ends could run either way.
      let same := fun (flip : Bool) => (Array.range 9).all fun k => (q.pts[4 * if flip then 8 - k else k]! - r.pts[4 * k]!).len < near * 0.1
      if fwd && same false then return some (b, full)
      if back && same true then return some (b, fun t => full (1 - t))
      -- This handles the same curve at other parameters.
      let other : Path := q.at_ skins
      let find := fun (flip : Bool) (t : Float) =>
        let p := curve t
        -- We start from the parameter of its own nearest point.
        let x := Id.run do
          let mut best := if flip then 1 - t else t; let mut far := (other best - p).len
          for k in [0:33] do
            let d := (q.pts[k]! - p).len
            if d < 0.5 * far then far := d; best := k.real / 32
          return best
        nearest other p x
      for flip in [false, true] do
        if (if flip then back else fwd) then
          if (Array.range 9).all fun k => let t := k.real / 8; (other (find flip t) - curve t).len < near then
            return some (b, fun t => full (find flip t))
      return none
  let mut used := Array.replicate todo.size false
  let mut out : Array (Task Strand) := #[]
  for a in [0:todo.size] do
    if used[a]! then continue
    let r := todo[a]!
    let curve : Path := r.at_ skins
    let side := r.side
    -- For each border that shares this one, we record its parameter as a function of this one's.
    let mut own : Array (Nat × Nat × (Float → Float)) := #[(r.skin, side, fun t => r.a + (r.b - r.a) * t)]
    for (b, f) in mates[a]!.get do
      if used[b]! then continue
      own := own.push (todo[b]!.skin, todo[b]!.side, f); used := used.set! b true
    let wide := r.b - r.a
    let knot := fun (t : Float) =>
      let h := 1e-5
      -- At an end we take a one-sided difference from three points, since the curve may not continue past it.
      let from_ := fun (h : Float) => (curve (t + h)).smul 4 - (curve t).smul 3 - curve (t + 2 * h)
      let way := if t < h then from_ h else if t > 1 - h then -(from_ (-h)) else curve (t + h) - curve (t - h)
      (⟨curve t, way.unit, own.foldl (fun acc (_, side, f) => acc ++ borderPar side (f t)) #[]⟩ : Knot)
    let num := fun (k : Knot) => ((if side < 2 then k.par[1]! else k.par[0]!) - r.a) / wide
    let on := fun (k l : Knot) (t : Float) => some (knot (num k + t * (num l - num k)))
    let pass := fun (k l : Knot) (t : Float) (s : Skin) (u v : Float) =>
      let t0 := num k + t * (num l - num k)
      (root (fun x => let d := curve x[0]! - s.at_ x[1]! x[2]!; #[d.x, d.y, d.z]) #[t0, u, v] 0.5 (size * 1e-10)).map
        fun x => (knot x[0]!, x[1]!, x[2]!)
    -- The knots are fine enough that no part of the curve is skipped.
    let owners := own.map (·.1)
    out := out.push (Task.spawn fun _ => { owners, knots := (Array.range 33).map fun k => knot (k.real / 32), nodes := #[0, 32], on, pass })
  return out.map Task.get

/-- `s.onto skins grids size` adds to the strand `s` each surface it lies on all along without bounding it. Such a
border is also one of that surface's curves. -/
def Strand.onto (s : Strand) (skins : Array Skin) (grids : Array Grid) (size : Float) (sheets : Boxes := sheetsOf grids) : Strand := Id.run do
  let near := size * 1e-7
  let mut s := s
  let n := s.knots.size - 1
  let l := #[n / 2, n / 3, 0, n, 1, n - 1, n / 5, 2 * n / 3, 4 * n / 5].map fun i => (s.knots[i]!).p
  for j in sheets.about l[0]! (2 * near) do
    if s.owners.contains j then continue
    let g := grids[j]!; let k := skins[j]!
    let pad : Pt := ⟨near, near, near⟩
    if !meets l[0]! l[0]! (g.lo - pad) (g.hi + pad) then continue
    let find : Pt → Option (Float × Float) := fun (p : Pt) => Id.run do
      for i in g.tree.get.about p near do
        let c := g.cells[i]!
        if c.holds p then
          for (f, h) in g.starts c p do
            let (u, v) := k.foot p f h
            if (k.at_ u v - p).len < near then return some (u, v)
      return none
    if !(l.all fun p => (find p).isSome) then continue
    let add := fun (x : Knot) => match find x.p with
      | some (u, v) => { x with par := x.par.push u |>.push v }
      | none => { x with par := x.par.push 0 |>.push 0 }
    let old := s
    s := { s with
      owners := s.owners.push j
      knots := s.knots.map add
      on := fun a b t => (old.on a b t).map add
      pass := fun a b t q u v => (old.pass a b t q u v).map fun (x, u, v) => (add x, u, v) }
  return s

/-- `midway a b` is the point of the cubic halfway between the knots `a` and `b`. -/
def midway (a b : Knot) : Pt :=
  (a.p + b.p).smul 0.5 + (a.way - b.way).smul ((b.p - a.p).len / 8)

/-- `s.footNear p u v near past rounds` is the parameters of the point of the surface `s` nearest `p`, which may lie up
to `past` beyond its borders.

It is `none` once `p` is seen to be more than `near` off the surface, that is, further from it along the normal than
there is still to go along it. The search stops once it has stayed stuck past the borders for `rounds` iterations in a
row. -/
def Skin.footNear (s : Skin) (p : Pt) (u v near : Float) (past : Float := 0.5) (rounds : Nat := 40) : Option (Float × Float) := Id.run do
  let mut u := u; let mut v := v; let mut was := 1e300; let mut out : Nat := 0
  let stuck : Float → Float → Bool := fun x y => x == y && (y ≤ -past || y ≥ 1 + past)
  for _ in [0:40] do
    let d := p - s.at_ u v
    let (x, y) := s.rates u v
    let n := x.cross y; let q := 1 / (n.dot n)
    let a := (d.cross y).dot n * q; let b := (x.cross d).dot n * q
    if !(a.abs + b.abs < 1e3) then return some (u, v)
    let off := (d.dot n).abs * q.sqrt
    if off > near && off > (x.smul a + y.smul b).len then return none
    let k := min 1 (0.1 / (max a.abs b.abs + 1e-300))
    let x := max (-past) (min (1 + past) (u + k * a)); let y := max (-past) (min (1 + past) (v + k * b))
    let much := (x - u).abs + (y - v).abs
    out := if stuck u x || stuck v y then out + 1 else 0
    u := x; v := y
    if a.abs + b.abs < 1e-13 || (much < 1e-12 && much ≥ was * 0.5) || out ≥ rounds then break
    was := much
  return some (u, v)

/-- `s.footOut p u v` is `s.footNear p u v` however far `p` is from the surface. -/
def Skin.footOut (s : Skin) (p : Pt) (u v : Float) (past : Float := 0.5) (rounds : Nat := 40) : Float × Float :=
  (s.footNear p u v 1e300 past rounds).getD (u, v)

/-- A point at the fraction `t` along a step, above a surface. It records the parameters of its foot on the surface, its
signed distance from the surface and the surface normal there, when the foot is straight below it. -/
structure Below where
  t : Float
  u : Float
  v : Float
  h : Float
  z : Pt

/-- `s.below a b k t u v size` is the `Below` record of the point at fraction `t` of the step of `s` from the knot `a`
to the knot `b`, above the surface `k`. The foot is searched for from the parameters `(u, v)`. -/
def Strand.below (s : Strand) (a b : Knot) (k : Skin) (t u v size : Float) : Option Below :=
  let m := if t == 0 then a else if t == 1 then b else (s.on a b t).getD a
  let (u, v) := k.footOut m.p u v 0.2 3  -- A foot well past the borders is of no use.
  let d := m.p - k.at_ u v; let z := k.normal u v; let h := d.dot z.unit
  if d.len < 1.001 * h.abs + 1e-9 * size then some ⟨t, u, v, h, z⟩ else none

/-- `s.through a b k mid u v size` is where the step of `s` from `a` to `b` crosses the surface `k`.

We find it from the distance to the surface at points along the step, each from its foot found from some parameters, and
solve between two points where the side changes. Only a foot straight below a point determines a side, and only for the
layer it is on. A surface may fold there, so where the next point has no foot, the search goes on to where the layer
ends. -/
def Strand.through (s : Strand) (a b : Knot) (k : Skin) (mid : Option Below) (u v size : Float) : Option (Knot × Float × Float) :=
  -- Each foot is searched for from the foot of the middle, if there is one.
  let (u, v) := match mid with | some m => (m.u, m.v) | none => (u, v)
  let between : Below → Below → Option (Knot × Float × Float) := fun (p q : Below) => do
    guard (p.h * q.h ≤ 0 && p.z.dot q.z > 0)
    let x := p.h / (p.h - q.h + 1e-300)
    let (m, f, g) ← s.pass a b (p.t + x * (q.t - p.t)) k (p.u + x * (q.u - p.u)) (p.v + x * (q.v - p.v))
    guard (f > -1e-8 && g > -1e-8 && f < 1 + 1e-8 && g < 1 + 1e-8)
    return (m, f, g)
  let on_ : Below → Float → Option (Knot × Float × Float) := fun (p : Below) (to : Float) => Id.run do
    let mut p := p; let mut to := to
    for _ in [0:6] do
      let t := (p.t + to) / 2
      match s.below a b k t p.u p.v size with
      | none => to := t
      | some q =>
        if let some r := between p q then return some r
        p := q
    return none
  -- The surface is too far below the middle of the step for either end to reach it.
  if mid.any fun (m : Below) => m.h.abs > (b.p - a.p).len then none else
  -- If the layer is below neither the middle nor an end, there is no crossing.
  let first := s.below a b k 0 u v size; let last := s.below a b k 1 u v size
  if mid.isNone && first.isNone && last.isNone then none else
  let feet : Array (Option Below) := #[first] ++ ((#[1, 2, 3] : Array Nat).map fun (i : Nat) => s.below a b k (i.real / 8) u v size) ++ #[mid] ++
    ((#[5, 6, 7] : Array Nat).map fun (i : Nat) => s.below a b k (i.real / 8) u v size) ++ #[last]
  (Array.range 8).findSome? fun (i : Nat) =>
    match feet[i]!, feet[i + 1]! with
    | some p, some q => between p q
    | some p, none => on_ p ((i + 1).real / 8)
    | none, some q => on_ q (i.real / 8)
    | none, none => none

/-- `s.whence k i x u v size` is the vertex from which the curve `s` lies on the surface `k` all the way to the point
`x` in its step `i`. That vertex is where the curve crosses the surface. -/
def Strand.whence (s : Strand) (k : Skin) (i : Nat) (x : Knot) (u v size : Float)
    (foot : Pt → Float → Float → Float × Float := k.foot) : Option (Knot × Float × Float) :=
  #[(Array.range i).reverse, (Array.range (s.knots.size - i)).map (· + i)].findSome? fun (l : Array Nat) => do
    let m ← l.findIdx? s.nodes.contains
    let l := (l.extract 0 (m + 1)).map (s.knots[·]!)
    let half := ((s.on x l[0]! 0.5).getD x).p
    let (u, v) ← k.keeps (#[half] ++ l.map (·.p)) u v size foot
    return (l.back!, u, v)

/-- What curves may cross. These are the surfaces, and the borders no other surface shares, with the steps of each
border and their bounding boxes. -/
structure Passed where
  sheets : Boxes
  borders : Boxes
  steps : Array (Array (Knot × Knot × Pt × Pt))

def passedOf (grids : Array Grid) (lonely : Array Strand) : Passed where
  sheets := sheetsOf grids
  borders := .of (lonely.map fun f =>
    let (a, b) := boxOf f.knots; let r := (b - a).len * 0.5; let g : Pt := ⟨r, r, r⟩
    (a - g, b + g))
  steps := lonely.map fun f => (Array.range (f.knots.size - 1)).map fun m =>
    let x := f.knots[m]!; let y := f.knots[m + 1]!
    let w := (midway x y - (x.p + y.p).smul 0.5).len * 1.5
    let pad : Pt := ⟨w, w, w⟩
    (x, y, lower x.p y.p - pad, upper x.p y.p + pad)

/-- `s.cut skins grids size lonely` is the strand `s` split where it crosses any other surface. -/
def Strand.cut (s : Strand) (skins : Array Skin) (grids : Array Grid) (size : Float) (lonely : Array Strand)
    (passed : Passed := passedOf grids lonely) : Strand := Id.run do
  let near := size * 1e-6
  let ends := s.nodes.map fun i => (s.knots[i]!).p
  -- For each step, we collect the vertices in it, with how far along they are.
  let mut more : Array (Array (Float × Knot)) := Array.replicate s.knots.size #[]
  let mut seen := ends
  let mut hits := #[]
  let mut tips : Array (Nat × Knot × Float × Float) := #[]
  -- On a border no other surface shares, which may run along a face it only touches, we find crossings with a fence
  -- standing up from it.
  let mut fenced : Array Nat := #[]
  let mut also := #[]
  -- These are the bounding boxes of the curve and of each of its steps.
  let boxes := (Array.range s.knots.size).map fun i =>
    if i = 0 then (default, default, 0.0) else
      let a := s.knots[i - 1]!; let b := s.knots[i]!
      let bulge := (midway a b - (a.p + b.p).smul 0.5).len * 1.5 + near
      let r : Pt := ⟨bulge, bulge, bulge⟩
      (lower a.p b.p - r, upper a.p b.p + r, bulge)
  let whole := (boxes.extract 1 boxes.size).foldl (fun (a, b) (c, d, _) => (lower a c, upper b d)) (s.knots[0]!.p, s.knots[0]!.p)
  for m in passed.borders.meeting whole.1 whole.2 do
    let j := lonely[m]!.owners[0]!
    if s.owners.contains j then continue
    -- These are the border's own steps that may be met.
    let theirs := passed.steps[m]!.filter fun (_, _, lo, hi) => meets whole.1 whole.2 lo hi
    if theirs.isEmpty then continue
    let k := skins[j]!
    for i in [1:s.knots.size] do
      let a := s.knots[i - 1]!; let b := s.knots[i]!
      let d := b.p - a.p; let h := d.len
      let (from_, to, r) := boxes[i]!
      for (x, y, lo, hi) in theirs do
        if !meets from_ to lo hi then continue
        -- The surface's parameters vary linearly along its border.
        let at_ := fun (t : Float) => (x.par[0]! + t * (y.par[0]! - x.par[0]!), x.par[1]! + t * (y.par[1]! - x.par[1]!))
        let fence : Skin := ⟨fun t up => let (u, v) := at_ t; k.at_ u v + (k.normal u v).unit.smul (up * size), .spline⟩
        let n := (y.p - x.p).cross (k.normal x.par[0]! x.par[1]!).unit
        let dn := d.dot n
        if dn.abs < 1e-6 * h * n.len then continue
        let t := (x.p - a.p).dot n / dn
        if t < -0.5 || t > 1.5 then continue
        let t := max 0 (min 1 t)
        let e := y.p - x.p
        let t1 := max 0 (min 1 ((a.p + d.smul t - x.p).dot e / e.dot e))
        let some (z, t1, up) := s.pass a b t fence t1 0 | continue
        if t1 < -1e-8 || t1 > 1 + 1e-8 || up.abs > 1e-7 then continue
        let along := (z.p - a.p).dot d / (h * h)
        if along < -1e-6 || along > 1 + 1e-6 || (z.p - a.p - d.smul along).len > 2 * r then continue
        if seen.any fun p => (p - z.p).len < near then continue
        let (u, v) := at_ t1
        if !fenced.contains j then fenced := fenced.push j
        if let some (y, u, v) := s.whence k i z u v size then
          if !(hits ++ also).any fun (i, z, _, _) => i = j && (z.p - y.p).len < near then also := also.push (j, y, u, v)
          continue
        hits := hits.push (j, z, max 0 (min 1 u), max 0 (min 1 v))
        seen := seen.push z.p
        more := more.modify i (·.push (along, z))
  for j in passed.sheets.meeting whole.1 whole.2 do
    if s.owners.contains j then continue
    let g := grids[j]!; let k := skins[j]!
    for i in [1:s.knots.size] do
      let (lo, hi, bulge) := boxes[i]!
      if !meets lo hi g.lo g.hi then continue
      let a := s.knots[i - 1]!; let b := s.knots[i]!
      let d := b.p - a.p; let h := d.len
      -- These are the feet of the middle of the step already searched from, since those of adjacent patches are the
      -- same.
      let mut looked : Array (Float × Float) := #[]
      for m in g.tree.get.meeting lo hi do
        let c := g.cells[m]!
        -- The whole step lies to one side of the slab the patch is in.
        let x := (a.p - c.p).dot c.n; let y := (b.p - c.p).dot c.n
        if min x y - bulge > c.high || max x y + bulge < c.low then continue
        -- This is where the chord meets the plane of the patch.
        let (su, sv) := k.rates c.u c.v
        let n := su.cross sv
        let dn := d.dot n
        let t := if dn.abs < 1e-9 * h * n.len then 0.5 else (c.p - a.p).dot n / dn
        -- This is less reliable the more the chord runs along the patch, which deviates from its plane by this much.
        let slack := max c.low.abs c.high.abs * n.len / (dn.abs + 1e-300)
        if !c.folds && (t < -0.5 - slack || t > 1.5 + slack) then continue
        let q := a.p + d.smul (max 0 (min 1 t)) - c.p
        let nn := 1 / (n.dot n)
        let u := (q.cross sv).dot n * nn; let v := (su.cross q).dot n * nn
        let met := u.abs * g.nu.real < 1.2 && v.abs * g.nv.real < 1.2
        let from_ := fun (_ : Unit) => if met then s.pass a b (max 0 (min 1 t)) k (c.u + u) (c.v + v) else none
        -- Where the plane of the patch does not locate the crossing, as at a fold, we use the two ends of the step
        -- being on opposite sides.
        let sure : Bool := met && t > -0.5 && t < 1.5
        let mut found : Option (Knot × Float × Float) := if sure then from_ () else none
        if c.folds && found.isNone then
          let mid := s.below a b k 0.5 c.u c.v size
          if !mid.any fun (x : Below) => looked.any fun ((f, g) : Float × Float) => (x.u - f).abs + (x.v - g).abs < 1e-7 then
            if let some x := mid then looked := looked.push (x.u, x.v)
            found := s.through a b k mid c.u c.v size
        if !sure && found.isNone then found := from_ ()
        let some (x, u, v) := found | continue
        if u < -1e-8 || v < -1e-8 || u > 1 + 1e-8 || v > 1 + 1e-8 then continue
        let along := (x.p - a.p).dot d / (h * h)
        if along < -1e-6 || along > 1 + 1e-6 || (x.p - a.p - d.smul along).len > 2 * bulge then continue
        -- Where the curve only grazes the surface, the point is known less accurately.
        let sin := (x.way.dot (k.normal u v).unit).abs
        if sin < 1e-2 && fenced.contains j then continue
        -- A curve that runs along the surface crosses it nowhere, though every point would do.
        if sin < 1e-4 && #[a.p, b.p].all (fun q => let (u, v) := k.footOut q u v; (k.at_ u v - q).len < size * 1e-8) then continue
        let blur := min ((if sin < 1e-6 then 1e-3 else 1e-4) * size) (max near (size * 3e-8 / (sin + 1e-9)))
        if seen.any fun p => (p - x.p).len < blur then
          -- The point is near a vertex already there. A crossing of another surface may still begin with that vertex,
          -- also right at it where the two share a border.
          if !(hits.any fun (i, y, _, _) => i = j && (y.p - x.p).len < blur) && !ends.any fun p => (p - x.p).len < size * 3e-8 then
            -- We take the vertex itself where the two are one point as far as can be known. A curve that only touches
            -- separates from it by half the distance along times the sine, so a crossing is known to twice the solve
            -- tolerance divided by that.
            let known := min blur (2e-10 * size / (sin + 1e-300))
            let (x, u, v) := ((s.nodes.map fun m => s.knots[m]!) ++ hits.map (·.2.1)).foldl (init := (x, u, v)) fun (z, u, v) y =>
              let (f, g) := k.foot y.p u v
              if (y.p - x.p).len < known && (k.at_ f g - y.p).len < size * 1e-9 then (y, f, g) else (z, u, v)
            also := also.push (j, x, max 0 (min 1 u), max 0 (min 1 v))
          else if !(hits ++ tips).any fun (i, y, _, _) => i = j && (y.p - x.p).len < blur then
            tips := tips.push (j, x, max 0 (min 1 u), max 0 (min 1 v))
          continue
        if let some (y, u, v) := s.whence k i x u v size then
          if !(hits ++ also).any fun (i, z, _, _) => i = j && (z.p - y.p).len < near then also := also.push (j, y, u, v)
          continue
        hits := hits.push (j, x, max 0 (min 1 u), max 0 (min 1 v))
        seen := seen.push x.p
        more := more.modify i (·.push (along, x))
  let mut knots : Array Knot := #[]
  let mut nodes : Array Nat := #[]
  for i in [0:s.knots.size] do
    for (_, x) in (more[i]!).qsort (fun a b => a.1 < b.1) do
      -- A crossing at a knot replaces that knot.
      if !knots.isEmpty && (knots.back!.p - x.p).len < near && !nodes.contains (knots.size - 1) then knots := knots.pop
      nodes := nodes.push knots.size; knots := knots.push x
    let k := s.knots[i]!
    let isNode := s.nodes.contains i
    if !isNode && !knots.isEmpty && (knots.back!.p - k.p).len < near then continue
    if isNode then nodes := nodes.push knots.size
    knots := knots.push k
  return { s with knots, nodes, hits := s.hits ++ hits, near := s.near ++ also, tips := s.tips ++ tips }

/-- `twins a b ga gb size` checks whether the surfaces `a` and `b` coincide somewhere, that is, at some point of the
first that lies on the second and all around it. Surfaces that only touch, possibly along a line, separate again away
from it. -/
def twins (a b : Skin) (ga gb : Grid) (size : Float) : Bool := Id.run do
  if !meets ga.lo ga.hi gb.lo gb.hi then return false
  let near := size * 1e-7
  let pad : Pt := ⟨near, near, near⟩
  let du := 0.3 / ga.nu.real; let dv := 0.3 / ga.nv.real
  -- Two flat surfaces at an angle to each other never coincide.
  if let (.plane _ x, .plane _ y) := (a.form, b.form) then
    if (x.unit.cross y.unit).len > 1e-3 then return false
  for i in ga.tree.get.meeting (gb.lo - pad) (gb.hi + pad) do
    let c := ga.cells[i]!
    let mine := ga.square.get[i]!
    let l := ((gb.tree.get.meeting (c.lo - pad) (c.hi + pad)).filter fun (k : Nat) =>
      c.reaches gb.cells[k]! && ((gb.square.get[k]!).cross mine).len < 0.6).map (gb.cells[·]!)
    if l.isEmpty then continue
    for (i, j) in #[(0.0, 0.0), (1, 1), (1, -1), (-1, 1), (-1, -1), (1, 0), (-1, 0), (0, 1), (0, -1)] do
      let u0 := c.u + i * du; let v0 := c.v + j * dv
      let p := a.at_ u0 v0
      if !meets p p (gb.lo - pad) (gb.hi + pad) then continue
      for d in l do
        let h := (p - d.p).dot d.n
        if h < d.low - near || h > d.high + near || !meets p p (d.lo - pad) (d.hi + pad) || !d.holds p then continue
        -- We clamp to the borders only at the end, since otherwise a point past one would be tracked along it.
        -- We start from where the point lies along the two directions of the patch, and search only as long as the
        -- point may be on the surface.
        let far := p - d.p
        let ways := d.ways.map fun ((w, _) : Pt × Float) => max (-0.45) (min 0.45 (far.dot w))
        let some (u, v) := b.footNear p (d.u + ways[0]! / gb.nu.real) (d.v + ways[1]! / gb.nv.real) near 0.2 3 | continue
        -- Where the surface has nothing past its borders, we clamp to them.
        let (u, v) := if (b.at_ u v - p).len ≥ 0 then (max 0 (min 1 u), max 0 (min 1 v)) else b.foot p d.u d.v
        if (b.at_ u v - p).len < near && ((b.normal u v).unit.cross (a.normal u0 v0).unit).len < 1e-5 then
          let on := fun (x : Float × Float) =>
            let q := a.at_ (u0 + x.1 * du) (v0 + x.2 * dv)
            let (u, v) := b.footOut q u v
            (b.at_ u v - q).len < near
          if #[(1.0, 0.0), (-1, 0), (0, 1), (0, -1)].all on then return true
          break
  return false

/-- `s.cutBy k g size` is a curve `s` on one of two such surfaces, split where it crosses the borders of the other
surface `k`. -/
def Strand.cutBy (s : Strand) (k : Skin) (g : Grid) (size : Float) : Strand := Id.run do
  let near := size * 1e-7
  -- The curve crosses a border only in a step that has both ends on the other surface, which a plane decides quickly,
  -- and that reaches a patch along the borders.
  let n := s.knots.size
  let on : Array Bool := match k.form with
    | .plane o z => let z := z.unit; s.knots.map fun (x : Knot) => decide (((x.p - o).dot z).abs < 2 * near)
    | _ => s.knots.map fun (_ : Knot) => true
  if !(Array.range (n - 1)).any (fun (i : Nat) => on[i]! && on[i + 1]!) then return s
  -- This is the bounding box of each step, indexed by the knot at its end.
  let boxes : Array (Pt × Pt) := (Array.range n).map fun (i : Nat) =>
    let a := s.knots[i - 1]!; let b := s.knots[i]!
    let r := (midway a b - (a.p + b.p).smul 0.5).len * 1.5 + near; let pad : Pt := ⟨r, r, r⟩
    (lower a.p b.p - pad, upper a.p b.p + pad)
  let whole : Pt × Pt := boxes.foldl (fun (m b : Pt × Pt) => (lower m.1 b.1, upper m.2 b.2)) boxes[0]!
  let rim := ((g.tree.get.meeting whole.1 whole.2).map (g.cells[·]!)).filter fun (c : Patch) =>
    (min c.u (1 - c.u) * g.nu.real < 1 || min c.v (1 - c.v) * g.nv.real < 1)
  let may : Array Bool := (Array.range (n + 1)).map fun (i : Nat) =>
    decide (0 < i) && decide (i < n) && on[i - 1]! && on[i]! && rim.any fun (c : Patch) => meets c.lo c.hi boxes[i]!.1 boxes[i]!.2
  if !may.any (fun (b : Bool) => b) then return s
  -- These are the parameters of the other surface along the curve, and `none` where the curve is off that surface.
  let foot := fun (p : Pt) => Id.run do
    let mut best := g.cells[0]!; let mut far := 1e300
    for c in g.cells do
      let d := (c.p - p).len
      if d < far then far := d; best := c
    let (u, v) := k.footOut p best.u best.v
    if (k.at_ u v - p).len < near then return some (u, v) else return none
  let l : Array (Option (Float × Float)) := (Array.range n).map fun (i : Nat) => if may[i]! || may[i + 1]! then foot (s.knots[i]!).p else none
  -- We describe each of the four borders of the other surface by how far past it a point is, where along it the point
  -- is, and the parameters a given way along it.
  let lines : Array ((Float × Float → Float) × (Float × Float → Float) × (Float → Float × Float)) :=
    #[(fun p => p.1, fun p => p.2, fun t => (0, t)), (fun p => p.1 - 1, fun p => p.2, fun t => (1, t)),
      (fun p => p.2, fun p => p.1, fun t => (t, 0)), (fun p => p.2 - 1, fun p => p.1, fun t => (t, 1))]
  -- The curve crosses a border exactly at the knot when it is on the border there and on opposite sides before and
  -- after.
  let passes := fun (i : Nat) => Id.run do
    if i = 0 then return false
    let (some (some p), some (some q), some (some r)) := (l[i - 1]?, l[i]?, l[i + 1]?) | return false
    return lines.any fun (f, other, _) => (f q).abs ≤ 1e-8 && (f p).abs > 1e-8 && (f r).abs > 1e-8 && (f p < 0) != (f r < 0) &&
      other q > -1e-8 && other q < 1 + 1e-8
  let mut knots : Array Knot := #[s.knots[0]!]
  let mut nodes : Array Nat := #[0]
  for i in [1:s.knots.size] do
    let mut found : Array (Float × Knot) := #[]
    if let (some p, some q) := (l[i - 1]!, l[i]!) then
      for (f, other, line) in lines do
        if (f p < -1e-8 && f q > 1e-8) || (f p > 1e-8 && f q < -1e-8) then
          let mut a := s.knots[i - 1]!; let mut b := s.knots[i]!
          let mut last := p; let mut x := 0.0; let mut y := 1.0
          for _ in [0:50] do
            let some m := s.on a b 0.5 | break
            let (u, v) := k.footOut m.p last.1 last.2
            last := (u, v)
            if (f last < 0) == (f p < 0) then a := m; x := (x + y) / 2 else b := m; y := (x + y) / 2
          let foot := fun (p : Pt) (u v : Float) => line (nearest (fun t => let (u, v) := line t; k.at_ u v) p (other (u, v)))
          if other last > -1e-8 && other last < 1 + 1e-8 && (s.whence k i b last.1 last.2 size foot).isNone then found := found.push (x, b)
    for (_, x) in found.qsort (fun a b => a.1 < b.1) do
      if (x.p - knots.back!.p).len < near * 10 then
        if !nodes.contains (knots.size - 1) then nodes := nodes.push (knots.size - 1)
      else nodes := nodes.push knots.size; knots := knots.push x
    let x := s.knots[i]!
    let isNode := s.nodes.contains i || passes i
    if !found.isEmpty && (x.p - knots.back!.p).len < near * 10 then
      if isNode then knots := knots.pop.push x
      continue
    if isNode then nodes := nodes.push knots.size
    knots := knots.push x
  return { s with knots, nodes }

/-- `s.off p` is how far `p` is from the curve `s`, where that is not far, with the index of the knot after the nearest
point and the nearest point itself. -/
def Strand.off (s : Strand) (p : Pt) : Float × Nat × Knot := Id.run do
  let gap := fun (a b : Knot) =>
    let w := b.p - a.p
    let t := max 0 (min 1 ((p - a.p).dot w / (w.dot w + 1e-300)))
    (p - (a.p + w.smul t)).len
  let mut far := 1e300; let mut at_ := 1
  for i in [1:s.knots.size] do
    let d := gap s.knots[i - 1]! s.knots[i]!
    if d < far then far := d; at_ := i
  let some a := s.knots[at_ - 1]? | return (far, at_, default)
  let some b := s.knots[at_]? | return (far, at_, default)
  let mut a := a; let mut b := b
  for _ in [0:40] do
    let l := (b.p - a.p).len
    if far > l || l == 0 then break
    let some m := s.on a b 0.5 | break
    if (p - m.p).dot m.way * ((b.p - a.p).dot m.way) > 0 then a := m else b := m
    far := gap a b
  return (far, at_, a)


/-- `k.stays on m l on' skins size` checks whether the knots `k` and `l`, this close together, are the same point of the
`m`th surface of `k`, if `l` lies on it too. They are when the surface stays there between the parameters of both. A
surface that folds comes back past the point further on, having been elsewhere in between. -/
def Knot.stays (k : Knot) (on : Array Nat) (m : Nat) (l : Knot) (on' : Array Nat) (skins : Array Skin) (size : Float) : Bool :=
  (Array.range on'.size).any fun (n : Nat) =>
    on'[n]! = on[m]! && #[0.25, 0.5, 0.75].all fun (t : Float) =>
      let to := fun (c : Nat) => k.par[2 * m + c]! + t * (l.par[2 * n + c]! - k.par[2 * m + c]!)
      ((skins[on[m]!]!).at_ (to 0) (to 1) - k.p).len < size * 1e-5

/-- `s.mark x skins size` is the curve `s` of two surfaces with the vertex `x` added, if `x` lies on the curve and is
not a vertex yet. It must lie on the curve on both surfaces, since with parameters on another layer the curve would go
there from one knot and back to the next. -/
def Strand.mark (s : Strand) (x : Knot) (skins : Array Skin) (size : Float) : Strand := Id.run do
  if s.nodes.any fun i => ((s.knots[i]!).p - x.p).len < size * 1e-5 then return s
  for i in [1:s.knots.size] do
    let a := s.knots[i - 1]!; let b := s.knots[i]!
    if holds #[a, b] x.p (size * 1e-6) && (x.p - a.p).dot (b.p - a.p) ≥ 0 && (x.p - b.p).dot (b.p - a.p) ≤ 0 then
      let (_, _, own) := s.off x.p
      -- We test this where the curve's own point there is found.
      if (own.p - x.p).len < size * 1e-5 &&
        !((Array.range s.owners.size).all fun (m : Nat) => x.stays s.owners m own s.owners skins size) then return s
      let way := if x.way.len == 0 then (b.p - a.p).unit else a.way.mix b.way (min 1 ((x.p - a.p).len / (b.p - a.p).len))
      let x := { x with way := way.unit }
      return { s with
        knots := s.knots.extract 0 i ++ #[x] ++ s.knots.extract i s.knots.size
        nodes := s.nodes.filter (· < i) ++ #[i] ++ (s.nodes.filter (· ≥ i)).map (· + 1) }
  return s

/-- `k.alike on m l on' tol` checks whether the points `k` and `l` have the same parameters, to within `tol`, on the
`m`th surface of `k`, if `l` lies on it too. -/
def Knot.alike (k : Knot) (on : Array Nat) (m : Nat) (l : Knot) (on' : Array Nat) (tol : Float) : Bool :=
  (Array.range on'.size).any fun (n : Nat) =>
    on'[n]! = on[m]! && #[0, 1].all fun (c : Nat) => (k.par[2 * m + c]! - l.par[2 * n + c]!).abs ≤ tol

/-- `t.beside about skins size` checks whether two surfaces intersect in the curve `t` only because of their limited
accuracy.

That is so when the curve runs beside their borders, at each point beside one of the borders around it, and between the
curve and that border the two surfaces are nowhere further apart than both tolerances `held` together. We measure
between the curve and the border in the parameters of the surface the border belongs to, across any fold in between. -/
def Strand.beside (t : Strand) (about : Pt → Array Strand) (skins : Array Skin) (size : Float) : Bool :=
  -- `at_` gives the borders, out of some, that the curve is beside at a point. With `passing` they include those it may
  -- only cross, and otherwise only those it runs along.
  let at_ := fun (x : Float) (about : Pt → Array Strand) (passing : Bool) =>
    -- We test between two knots, and at the ends. Where an end is a true passing of another border, it is the furthest
    -- from the border there.
    let i := (x * (t.knots.size - 1).real).toUInt64.toNat
    let k := if x == 0 || x == 1 then t.knots[i]! else (t.on t.knots[i]! t.knots[i + 1]! 0.5).getD t.knots[i]!
    -- We take its direction from knot to knot, since where the two touch, their normals do not determine it.
    let goes := ((t.knots[min (i + 1) (t.knots.size - 1)]!).p - (t.knots[min i (t.knots.size - 2)]!).p).unit
    (about k.p).filter fun (e : Strand) =>
      #[0, 1].any (fun slot => e.owners.contains t.owners[slot]!) &&
      let (far, _, q) := e.off k.p
      far < 1e-3 * size && (passing || (goes.cross q.way).len < 0.1) && #[0, 1].all fun slot =>
        match e.owners.findIdx? (· = t.owners[slot]!) with
        | none => true
        | some m =>
          let (s, o) := (skins[t.owners[slot]!]!, skins[t.owners[1 - slot]!]!)
          let way := #[0.25, 0.5, 0.75, 1].map fun (y : Float) =>
            let to := fun (i : Nat) => k.par[2 * slot + i]! + y * (q.par[2 * m + i]! - k.par[2 * slot + i]!)
            s.at_ (to 0) (to 1)
          -- We also look past the border of the other surface, where the border the curve runs beside continues onto
          -- the next surface.
          (o.keeps way k.par[2 * (1 - slot)]! k.par[2 * (1 - slot) + 1]! size o.footOut).isSome
  -- The curve must run along a border in the middle, or along another border it switches to.
  let first := at_ 0.5 about false
  !first.isEmpty && #[0.0, 1, 0.3, 0.7, 0.1, 0.9].all fun (x : Float) =>
    !(at_ x (fun _ => first) true).isEmpty || !(at_ x about false).isEmpty

/-- The tolerance a point on two surfaces is solved to, for a shape of size one. -/
def solved : Float := 1e-10

/-- `knownAt sine size` is how accurately a point is known where two things intersect with the given `sine` between
them. It is the solve tolerance divided by the sine, twice that where they touch, and its square root where they lie
along each other. -/
def knownAt (sine size : Float) : Float :=
  max (size * 1e-6) (min (size * solved.sqrt) (2 * solved * size / (sine.abs + 1e-300)))

/-- How accurately the point `k` of the curve `s` is known. On an intersection curve this depends on how shallow the
angle between its two surfaces is. -/
def Strand.known (s : Strand) (skins : Array Skin) (k : Knot) (size : Float) : Float :=
  if s.owners.size != 2 || k.par.size < 4 then size * 1e-6 else
    let way := fun (slot : Nat) => ((skins[s.owners[slot]!]!).normal k.par[2 * slot]! k.par[2 * slot + 1]!).unit
    knownAt ((way 0).cross (way 1)).len size

/-- How accurately the point `k` of a border `s` is known. The border is itself known exactly, so this depends on how
shallowly it crosses the surfaces it crosses there. -/
def Strand.knownBorder (s : Strand) (skins : Array Skin) (k : Knot) (size : Float) : Float :=
  s.hits.foldl (init := size * 1e-6) fun far (c, x, u, v) =>
    if (x.p - k.p).len > size * solved.sqrt then far else max far (knownAt (x.way.unit.dot ((skins[c]!).normal u v).unit) size)

/-- `s.met p size known is` is the curve `s` with a vertex at `p`, where another curve reaches its interior. The vertex
is known to within `known`.

If an existing vertex were searched for any wider, one of two distinct vertices would be lost to this curve. A point
that is off the curve, if only slightly, is checked with `is` for whether it is at that knot of this curve at all. -/
def Strand.met (s : Strand) (p : Pt) (size known : Float) (is : Knot → Bool := fun _ => true) : Strand :=
  if s.nodes.any fun i => ((s.knots[i]!).p - p).len < known then s else
    let (far, i, x) := s.off p
    if far > size * 1e-6 || (x.p - p).len > size * 1e-6 || (far > size * 1e-8 && !is x) then s else
    if (x.p - (s.knots[i - 1]!).p).len < size * 1e-9 then { s with nodes := (s.nodes.push (i - 1)).qsort (· < ·) } else
    { s with
      knots := s.knots.extract 0 i ++ #[x] ++ s.knots.extract i s.knots.size
      nodes := s.nodes.filter (· < i) ++ #[i] ++ (s.nodes.filter (· ≥ i)).map (· + 1) }

/-- `groups n pairs` gives, for each of `n` items joined by `pairs`, the smallest item in its group. -/
def groups (n : Nat) (pairs : Array (Nat × Nat)) : Array Nat := Id.run do
  let mut up := Array.range n
  let root := fun (up : Array Nat) (i : Nat) => Id.run do
    let mut i := i
    for _ in [0:n] do if up[i]! = i then break else i := up[i]!
    return i
  for (a, b) in pairs do
    let x := root up a; let y := root up b
    -- The two items themselves also point straight at the root, so that no path there is walked twice.
    for i in #[x, y, a, b] do up := up.set! i (min x y)
  -- The parent of each item comes before it and is already resolved.
  return (Array.range n).foldl (init := up) fun up i => up.set! i up[up[i]!]!

/-- For each surface, all the others that coincide with it, built from the earlier ones listed for each in `same`. -/
def palsOf (same : Array (Array Nat)) : Array (Array Nat) :=
  (Array.range same.size).foldl (init := same) fun l j => same[j]!.foldl (init := l) fun l i => l.modify i (·.push j)

/-- The largest distance from a surface at which its sides are tested, for a shape of size one. -/
def lookedAt : Float := 5e-9

/-- A segment of a curve between two vertices. -/
structure Piece where
  owners : Array Nat
  knots : Array Knot
  first : Nat
  last : Nat
  on : Knot → Knot → Float → Option Knot := fun _ _ _ => none
instance : Inhabited Piece := ⟨{ owners := #[], knots := #[], first := 0, last := 0 }⟩

def Piece.length (p : Piece) : Float := (Array.range (p.knots.size - 1)).foldl (init := 0) fun d i => d + ((p.knots[i + 1]!).p - (p.knots[i]!).p).len

/-- `k.across p` is how far `p` is from the curve point `k` that should match it, measured across the curve. Distance
along the curve does not matter. -/
def Knot.across (k : Knot) (p : Pt) : Float := let d := p - k.p; (d - k.way.smul (d.dot k.way)).len

/-- `s.fine l tol` is the knots `l` of `s`, refined until the cubics between them stay within `tol` of the curve. -/
def Strand.fine (s : Strand) (l : Array Knot) (tol : Float) : Array Knot := Id.run do
  let mut l := l
  for round in [0:9] do
    let mut out := #[l[0]!]
    let mut more := false
    for i in [1:l.size] do
      let a := l[i - 1]!; let b := l[i]!
      match s.on a b 0.5 with
      | some m =>
        if l.size < 5 || m.across (midway a b) > tol then out := out.push m; more := more || round < 8
      | none => pure ()
      out := out.push b
    l := out
    if !more then break
  return l

/-! ### Faces -/

/-- The use of an edge by a surface. It records whether the face points along the surface normal, and whether the edge
runs with the face on its left as seen from outside. -/
structure Use where
  piece : Nat
  skin : Nat
  slot : Nat
  out : Bool
  fwd : Bool
deriving Inhabited

/-- `lookAt s side u v h` checks whether a face lies on the surface `s` near the point with parameters `(u, v)`, and
which way it faces. It is `none` if there is no face there. -/
def lookAt (s : Skin) (side : Pt → Float) (u v h : Float) : Option Bool :=
  if u < 0 || v < 0 || u > 1 || v > 1 then none else
    let p := s.at_ u v
    let n := (s.normal u v).unit.smul h
    let a := side (p + n) < 0; let b := side (p - n) < 0
    if a == b then none else some b

/-- A side test for a surface that leaves whatever lies on one of the surfaces `same` before it to that surface. -/
def leaves (skins : Array Skin) (same : Array Nat) (grids : Nat → Grid) (p : Pt) (size : Float) : Bool :=
  same.any fun i => Id.run do
    let s := skins[i]!
    let near := size * 1e-7
    let g := grids i
    for k in g.tree.get.about p near do
      let c := g.cells[k]!
      if c.holds p then
        for (f, h) in g.starts c p do
          let (u, v) := s.foot p f h
          if (s.at_ u v - p).len < near && u > 0 && v > 0 && u < 1 && v < 1 then return true
    return false

/-- `placeOf so x` is the index of the first of the ascending values `so` that reaches `x`, excluding either end. -/
def placeOf (so : Array Float) (x : Float) : Nat := Id.run do
  for i in [1:so.size - 1] do
    if so[i]! ≥ x then return i
  return so.size - 2

/-- `q.foot p size` is how far `p` is from the piece `q`, with the knot after the nearest point and how far along that
point is from the knot before. -/
def Piece.foot (q : Piece) (p : Pt) (size : Float) : Float × Nat × Float := Id.run do
  let mut d := 1e300; let mut best := 1; let mut along := 0.0
  for i in [1:q.knots.size] do
    let a := (q.knots[i - 1]!).p; let w := (q.knots[i]!).p - a
    let t := max 0 (min 1 ((p - a).dot w / (w.dot w + 1e-300)))
    let e := (p - (a + w.smul t)).len
    if e < d then d := e; best := i; along := t
  -- When the point is close, we refine on the cubic, whose chord may be as far from it as two curves are from each
  -- other.
  if d < size * 1e-3 && best < q.knots.size then
    let a := q.knots[best - 1]!; let b := q.knots[best]!
    let mut t := along
    for _ in [0:6] do
      let h := 1e-4
      let x := cubic a b (max 0 (t - h)); let y := cubic a b (min 1 (t + h))
      let w := y - x
      t := max 0 (min 1 (t + (p - cubic a b t).dot w / (w.dot w + 1e-300) * (min 1 (t + h) - max 0 (t - h))))
    d := (p - cubic a b t).len; along := t
  return (d, best, along)
def Piece.off (q : Piece) (p : Pt) (size : Float) : Float := (q.foot p size).1

/-- `q.has p k tol size` checks whether the knot `k` of the piece `p` lies within `tol` of the piece `q`, at the same
parameters on the surfaces both lie on. Near where a surface passes through itself, two of its curves look the same but
differ in its parameters. -/
def Piece.has (q p : Piece) (k : Knot) (tol size : Float) : Bool :=
  let (d, i, t) := q.foot k.p size
  let a := (q.knots[i - 1]!).par; let b := (q.knots[i]!).par
  d < tol && p.owners.zipIdx.all fun ((j, m) : Nat × Nat) => !q.owners.contains j || q.owners.zipIdx.any fun ((l, n) : Nat × Nat) =>
    l = j && #[0, 1].all fun (c : Nat) => let way := b[2 * n + c]! - a[2 * n + c]!
      (k.par[2 * m + c]! - (a[2 * n + c]! + t * way)).abs ≤ max 1e-3 (0.2 * way.abs)

/-- `p.clear beside at_ reach size` is how close the pieces `beside` that leave the vertices of `p` come to the point
`at_` on it. We do not count those that run along it, nor any further from it than `reach` in the parameters of each
surface they share, since those are on another layer of it. -/
def Piece.clear (p : Piece) (beside : Array Piece) (at_ : Knot) (reach size : Float) : Float := Id.run do
  let mut far := 1e300
  for q in beside do
    if !q.owners.any p.owners.contains then continue
    let (d, i, _) := q.foot at_.p size
    if d > size * 5e-8 && d < far then
      let (a, b) := (q.knots[i - 1]!, q.knots[i]!)
      let wide := (Array.range a.par.size).foldl (init := reach) fun (m : Float) (c : Nat) => max m (b.par[c]! - a.par[c]!).abs
      if (Array.range p.owners.size).any fun (m : Nat) => at_.alike p.owners m a q.owners (reach + wide) then far := d
  return far

/-- For each piece, the other pieces at its vertices and those on one of its surfaces that pass near it. -/
def besides (pieces : Array Piece) (corners : Nat) (size : Float) : Array (Array Piece) := Id.run do
  let mut l : Array (Array Nat) := Array.replicate corners #[]
  for i in [0:pieces.size] do
    let p := pieces[i]!
    l := l.modify p.first (·.push i)
    if p.last != p.first then l := l.modify p.last (·.push i)
  let at_ := l
  -- The boxes reach as far as a look to the side of a piece, and the clearance it keeps.
  let g : Pt := let r := 1e-3 * size; ⟨r, r, r⟩
  let boxes := pieces.map fun p => let (a, b) := boxOf p.knots; (a - g, b + g)
  let all := Boxes.of boxes
  return (pieces.mapIdx fun i p => Task.spawn fun _ => Id.run do
    let mut out := (at_[p.first]! ++ at_[p.last]!).filter (· != i)
    let near := all.meeting boxes[i]!.1 boxes[i]!.2
    for j in p.owners do
      for k in near do
        if k != i && pieces[k]!.owners.contains j && !out.contains k then out := out.push k
    return out.map fun k => pieces[k]!).map Task.get

/-- For each surface on which the piece `p` lies, what is to its left and right at three points. Each side is a face
pointing along the surface normal or against it, or none.

We test the third point only where the first two differ, unless `all` is asked for. The majority then decides, and
otherwise the third is recorded as the first. Two surfaces that cross divide the space around their edge into four, and
the sides of one determine all four. So at the first point we test the first surface for both, and at the second point
the second. -/
def looksOf (skins : Array Skin) (side : Pt → Float) (p : Piece) (size : Float) (same : Array (Array Nat))
    (beside : Array Piece) (grids : Nat → Grid := fun i => skins[i]!.grid 1e300) (all : Bool := false) : Array (Array (Option Bool × Option Bool)) := Id.run do
  let n := p.knots.size
  let mut len : Float := 0
  let mut so : Array Float := #[0]
  for k in [1:n] do len := len + ((p.knots[k]!).p - (p.knots[k - 1]!).p).len; so := so.push len
  let eps : Float := min (5e-4 * size) (0.02 * len)
  -- Two surfaces tangent along the edge separate as the square of the distance from it, and we stay below that.
  let rise := max (2e-11 * size) (eps * eps / size * 0.02)
  let places := #[placeOf so (0.5 * len), placeOf so (0.36 * len), placeOf so (0.66 * len)]
  -- Between two edges that close in on each other there is only so much room.
  let room := places.map fun k => Thunk.mk fun _ => 0.3 * p.clear beside p.knots[k]! 0.01 size
  -- For a surface at a point, `look` determines on its left and on its right whether the points above and below it
  -- there are inside, and whether both sides could be tested.
  let look : Nat → Nat → (Bool × Bool) × (Bool × Bool) × Bool := fun slot i =>
      let j := p.owners[slot]!
      let s := skins[j]!
      let at_ := places[i]!; let room : Float := room[i]!.get
      let k := p.knots[at_]!
      let u := k.par[2 * slot]!; let v := k.par[2 * slot + 1]!
      -- Left in the parameters of the surface is left on the surface, at a fold too, where its two directions coincide.
      -- There we take it perpendicular to the edge. That direction comes from the knots on both sides, each weighted by
      -- its distance. Near a tip the two directions nearly cancel along the edge, and what remains has the wrong sign
      -- if it is only as accurate as one knot to the next.
      let (x, y) := (p.knots[at_ - 1]!, p.knots[at_ + 1]!)
      let more : Float := max 0.015625 (min 64 (((k.p - x.p).len + 1e-300) / ((y.p - k.p).len + 1e-300)))
      let goes := fun (i : Nat) => (y.par[i]! - k.par[i]!) * more + (k.par[i]! - x.par[i]!) / more
      let wu : Float := goes (2 * slot); let wv : Float := goes (2 * slot + 1)
      let (au, av) := s.rates u v; let along := au.smul wu + av.smul wv
      let stretch := (av.len + 1e-12 * size) / (au.len + 1e-12 * size)
      let (a, b) := (-wv * stretch, wu / stretch)
      let back := (au.smul a + av.smul b).dot along / along.dot along
      let (a, b) := (a - back * wu, b - back * wv)
      let much := 1 / ((au.smul a + av.smul b).len + 1e-300)
      let (a, b) := (a * much, b * much)
      -- Near a fold, a short distance in space is a long way in parameters, so we use no more than a fraction of those.
      let eps := min (min eps room) (0.01 / (max a.abs b.abs))
      let rise := max (2e-11 * size) (min rise (eps * eps / size * 0.02))
      let see : Float → Float → (Bool × Bool) × Bool := fun u v =>
        if u < 0 || v < 0 || u > 1 || v > 1 || (!same[j]!.isEmpty && leaves skins same[j]! grids (s.at_ u v) size) then ((false, false), false)
        else
          -- We offset by more than the accuracy of the surface, if the other surfaces of the edge are further away
          -- still.
          let q := s.at_ u v
          let apart := (Array.range p.owners.size).foldl (init := 1e300) fun d i =>
            if i = slot || d < 2e-11 * size then d else
              let o := skins[p.owners[i]!]!
              let (f, g) := o.foot q k.par[2 * i]! k.par[2 * i + 1]!
              min d (o.at_ f g - q).len
          let w := (s.normal u v).unit.smul (if p.owners.size < 2 then rise else max rise (min (lookedAt * size) (0.1 * apart)))
          ((decide (side (q + w) < 0), decide (side (q - w) < 0)), true)
      let (l, is) := see (u + eps * a) (v + eps * b); let (r, is') := see (u - eps * a) (v - eps * b)
      (l, r, is && is')
  -- For two surfaces that cross cleanly there, each continuing to both sides, `other` gives what one determines about
  -- the sides of the other.
  let other : Nat → Nat → Bool × Bool → Bool × Bool → Option ((Bool × Bool) × (Bool × Bool)) := fun slot i l r =>
    let k := p.knots[places[i]!]!; let m := 1 - slot
    let square := fun (m : Nat) => ((skins[p.owners[m]!]!).normal k.par[2 * m]! k.par[2 * m + 1]!).unit
    let a := square slot; let b := square m
    let way := ((p.knots[places[i]! + 1]!).p - (p.knots[places[i]! - 1]!).p).unit
    let (x, y) := (skins[p.owners[m]!]!).step k.par[2 * m]! k.par[2 * m + 1]! (b.cross way)
    let inner := #[(k.par[2 * m]!, x), (k.par[2 * m + 1]!, y)].all fun ((c, d) : Float × Float) =>
      c - eps * d.abs > 1e-6 && c + eps * d.abs < 1 - 1e-6
    if !inner || !((way.dot (a.cross b)).abs > 0.2) then none else
      -- We find whether its left half is above or below the first surface, and whether what is above that half is left
      -- or right of the first.
      let left : Bool := decide (b.dot (a.cross way) > 0); let over : Bool := decide ((b.cross way).dot a > 0)
      let there := fun (left over : Bool) => let x := if left then l else r; if over then x.1 else x.2
      some ((there left over, there (!left) over), (there left (!over), there (!left) (!over)))
  let told := fun (x : Bool × Bool) => if x.1 == x.2 then none else some x.2
  let two := p.owners.size = 2 && !all && p.owners.all fun (j : Nat) => same[j]!.isEmpty
  let here : Nat → Array (Option Bool × Option Bool) := fun i =>
    if !two then (Array.range p.owners.size).map fun slot => let (l, r, _) := look slot i; (told l, told r) else
      let (l, r, is) := look i i
      let (x, y) : (Bool × Bool) × (Bool × Bool) := match (if is then other i i l r else none) with
        | some t => t
        | none => let (x, y, _) := look (1 - i) i; (x, y)
      if i = 0 then #[(told l, told r), (told x, told y)] else #[(told x, told y), (told l, told r)]
  let first := here 0; let second := here 1
  return (Array.range p.owners.size).map fun slot =>
    let x := first[slot]!; let y := second[slot]!
    #[x, y, if x == y && !all then x else let (l, r, _) := look slot 2; (told l, told r)]

def usesOf (skins : Array Skin) (side : Pt → Float) (i : Nat) (p : Piece) (size : Float) (same : Array (Array Nat)) (beside : Array Piece)
    (grids : Nat → Grid := fun i => skins[i]!.grid 1e300) : Array Use × Array Nat := Id.run do
  let mut out : Array Use := #[]; let mut open_ := #[]
  let mut slot := 0
  for l in looksOf skins side p size same beside grids do
    let j := p.owners[slot]!
    -- The majority of the three points decides.
    let x := l[0]!; let y := l[1]!; let z := l[2]!
    let (left, right) := if x == y || x == z then x else if y == z then y else (none, none)
    if !(x == y || x == z || y == z) then open_ := open_.push slot
    if left != right then
      if let some o := left then out := out.push ⟨i, j, slot, o, o⟩
      if let some o := right then out := out.push ⟨i, j, slot, o, !o⟩
    slot := slot + 1
  return (out, open_)

def Use.from_ (pieces : Array Piece) (e : Use) : Nat := let p := pieces[e.piece]!; if e.fwd then p.first else p.last
def Use.to (pieces : Array Piece) (e : Use) : Nat := let p := pieces[e.piece]!; if e.fwd then p.last else p.first

/-- `blind skins p others size grids` checks whether looking beside the edge `p` decides nothing. That happens when,
beside one of its surfaces, another is as close there, all along, as the distance it is tested from. -/
def blind (skins : Array Skin) (p : Piece) (others : Array Nat) (size : Float) (grids : Nat → Grid) : Bool :=
  let n := p.knots.size; let eps := min (5e-4 * size) (0.02 * p.length)
  (Array.range p.owners.size).any fun slot => let s := skins[p.owners[slot]!]!
  #[n / 2, n / 3, 2 * n / 3].all fun i =>
    let k := p.knots[i]!; let u := k.par[2 * slot]!; let v := k.par[2 * slot + 1]!
    let (a, b) := s.step u v ((s.normal u v).unit.cross k.way)
    let eps := min eps (0.01 / (worst #[a, b] + 1e-300))
    #[eps, -eps].any fun e =>
      let (u, v) := (u + e * a, v + e * b)
      u ≥ 0 && v ≥ 0 && u ≤ 1 && v ≤ 1 && others.any fun o => o != p.owners[slot]! &&
        let q := s.at_ u v; let t := skins[o]!
        let c := (grids o).cells.foldl (init := (1e300, 0.0, 0.0)) fun m c => let d := (c.p - q).len; if d < m.1 then (d, c.u, c.v) else m
        let (f, g) := t.foot q c.2.1 c.2.2
        -- Of two surfaces that touch, the gap at half the distance is a quarter as large.
        (t.at_ f g - q).len < 4 * lookedAt * size

/-- The uses of edges, with what looking does not decide settled by what the faces require.

At each vertex, as many edges of a surface arrive as leave. Where they do not, we add the shortest path on over edges
that looking decides nothing about, or remove it if it ran the other way. Each such edge must then have one face on
either side. One that does not gets a surface routed round over other such edges and back, if there is a path. -/
def settled (skins : Array Skin) (pieces : Array Piece) (corners : Nat) (size : Float) (uses : Array Use)
    (open_ : Array (Array Nat)) (grids : Nat → Grid := fun i => skins[i]!.grid 1e300) : Except String (Array Use) := do
  let mut meet : Array (Array Nat) := Array.replicate corners #[]
  for i in [0:pieces.size] do
    let p := pieces[i]!
    meet := meet.modify p.first (·.push i)
    if p.last != p.first then meet := meet.modify p.last (·.push i)
  let at_ := meet
  -- `each` gives the uses of each edge, and `sided` how many more faces run along it than against it.
  let each := fun (uses : Array Use) =>
    uses.foldl (init := (Array.replicate pieces.size #[] : Array (Array Use))) fun l e => l.modify e.piece (·.push e)
  let sided := fun (l : Array Use) => l.foldl (init := (0 : Int)) fun n e => if e.fwd then n + 1 else n - 1
  -- This is computed when first needed, and only once.
  let untold : Array (Thunk Bool) := (Array.range pieces.size).map fun k => Thunk.mk fun _ =>
    let p := pieces[k]!; let near := #[p.first, p.last].flatMap fun c => at_[c]!.flatMap fun i => pieces[i]!.owners
    !open_[k]!.isEmpty || blind skins p (near.foldl (fun l j => if l.contains j then l else l.push j) #[]) size grids
  -- `way` is the shortest path for a surface from a vertex to one that is sought, over edges it may also use.
  let way := fun (uses : Array (Array Use)) (j : Nat) (out : Bool) (start : Nat) (sought : Nat → Bool) => Id.run do
    -- For each vertex reached we record its distance, whether it has been expanded, and the edge and vertex it was
    -- reached from.
    let mut found : Array (Nat × Float × Bool × Use × Nat) := #[(start, 0, false, default, 0)]
    for _ in [0:corners] do
      let mut next : Option Nat := none
      for i in [0:found.size] do
        if !found[i]!.2.2.1 && found[i]!.2.1 < (next.map fun k => found[k]!.2.1).getD 1e300 then next := some i
      let some i := next | return none
      let (c, far, _) := found[i]!
      if sought c then
        let mut l : Array Use := #[]; let mut i := i
        for _ in [0:found.size] do
          if i = 0 then break
          let (_, _, _, e, from_) := found[i]!
          l := l.push e; i := from_
        return some (c, l)
      found := found.modify i fun (c, far, _, x) => (c, far, true, x)
      for k in at_[c]! do
        let p := pieces[k]!; let one := sided uses[k]!
        for slot in [0:p.owners.size] do
          if p.owners[slot]! != j then continue
          for fwd in [true, false] do
            let e : Use := ⟨k, j, slot, out, fwd⟩
            if e.from_ pieces != c || uses[k]!.any (fun f => f.slot = slot && f.out == out && f.fwd == fwd) then continue
            -- We prefer an edge that then has a face on either side over one that does not.
            let far := far + p.length + if (one + if fwd then 1 else -1).natAbs < one.natAbs then 0 else size
            let to := e.to pieces
            let was := found.findIdx? (·.1 = to)
            if (was.map fun i => found[i]!.2.1).getD 1e300 ≤ far || !untold[k]!.get then continue
            match was with
            | some w => found := found.set! w (to, far, false, e, i)
            | none => found := found.push (to, far, false, e, i)
    return none
  let gone := fun (uses : Array Use) (e : Use) =>
    let back := fun (f : Use) => f.piece = e.piece && f.slot = e.slot && f.out == e.out && f.fwd != e.fwd
    if uses.any back then uses.filter (!back ·) else uses.push e
  let mut uses := uses; let mut turned : Array Nat := #[]
  let own := uses.groupByKey fun e => (e.skin, e.out)
  for j in [0:skins.size] do
    for out in [true, false] do
      -- We count how many more of its edges arrive at each vertex than leave it.
      let mut over : Std.HashMap Nat Int := {}
      for e in own.getD (j, out) #[] do
        over := over.alter (e.to pieces) fun n => some (n.getD 0 + 1)
        over := over.alter (e.from_ pieces) fun n => some (n.getD 0 - 1)
      let starts := (over.toArray.filterMap fun (c, n) => if n > 0 then some c else none).qsort (· < ·)
      for start in starts do
        for _ in [0:(over.getD start 0).toNat] do
          let some (c, l) := way (each uses) j out start (fun c => over.getD c 0 < 0) | break
          over := over.alter start fun n => some (n.getD 0 - 1)
          over := over.alter c fun n => some (n.getD 0 + 1)
          uses := l.foldl gone uses; turned := turned ++ l.map (·.piece)
  let odd := fun (uses : Array (Array Use)) => (Array.range pieces.size).filter fun k => sided uses[k]! != 0
  for _ in [0:pieces.size] do
    let own := each uses; let l := odd own
    let better := l.findSome? fun k => Id.run do
      let p := pieces[k]!; let fwd : Bool := sided own[k]! < 0
      for slot in [0:p.owners.size] do
        for out in [true, false] do
          let e : Use := ⟨k, p.owners[slot]!, slot, out, fwd⟩
          if own[k]!.any (fun f => f.slot = slot && f.out == out && f.fwd == fwd) || !untold[k]!.get then continue
          let now := gone uses e
          let some (_, l') := way (each now) e.skin out (e.to pieces) (· = e.from_ pieces) | continue
          -- A face on its own lies to the left of the loop around it.
          let round := l'.push e
          let left := round.foldl (init := (0 : Float)) fun m e => Id.run do
            let l := pieces[e.piece]!.knots.map fun k => (k.par[2 * e.slot]!, k.par[2 * e.slot + 1]!)
            let mut m := m
            for i in [1:l.size] do
              let (a, b) := l[i - 1]!; let (c, d) := l[i]!
              m := m + (if e.fwd == out then 1 else -1) * (a * d - b * c)
            return m
          let alone := round.all fun e => !own[e.piece]!.any fun f => f.slot = e.slot && f.out == out
          if alone && left ≤ 0 then continue
          let now := l'.foldl gone now
          if (odd (each now)).size < l.size then return some (now, #[k] ++ l'.map (·.piece))
      return none
    let some (now, l) := better | break
    uses := now; turned := turned ++ l
  let last := each uses
  for k in turned do
    if sided last[k]! != 0 then
      throw s!"a side that is not told, about {repr (pieces[k]!.knots[pieces[k]!.knots.size / 2]!).p}"
  return uses

structure Face where
  skin : Nat
  out : Bool
  loops : Array (Array Use)
deriving Inhabited

structure Net where
  skins : Array Skin
  pieces : Array Piece
  corners : Array Pt
  faces : Array Face
  size : Float

def trail (pieces : Array Piece) (l : Array Use) : Array (Float × Float) := Id.run do
  let mut out := #[]
  for e in l do
    let k := (pieces[e.piece]!).knots
    let k := if e.fwd then k else k.reverse
    for x in k.pop do out := out.push (x.par[2 * e.slot]!, x.par[2 * e.slot + 1]!)
    -- We add the end too, since at a tip the next edge begins elsewhere.
    if let some x := k.back? then out := out.push (x.par[2 * e.slot]!, x.par[2 * e.slot + 1]!)
  return out

/-- `reachIn pieces s l` is the range the loop `l` covers in the parameters of its surface `s`. Between two knots the
loop may turn back past both, as a parabola does, by less than its midpoint is off theirs. -/
def reachIn (pieces : Array Piece) (s : Skin) (l : Array Use) : (Float × Float) × (Float × Float) :=
  l.foldl (init := ((1, 0), (1, 0))) fun (all : (Float × Float) × (Float × Float)) (e : Use) =>
    let p := pieces[e.piece]!; let i := 2 * e.slot
    (Array.range (p.knots.size - 1)).foldl (init := all) fun ((u, v) : (Float × Float) × (Float × Float)) (k : Nat) =>
      let a := p.knots[k]!; let b := p.knots[k + 1]!
      let (x, y) := ((a.par[i]! + b.par[i]!) / 2, (a.par[i + 1]! + b.par[i + 1]!) / 2)
      -- A point found between the knots may carry only its position.
      let (x, y) : Float × Float := match p.on a b 0.5 with
        | some m => if m.par.size > i + 1 then (m.par[i]!, m.par[i + 1]!) else s.foot m.p x y
        | none => (x, y)
      let wider := fun ((lo, hi) : Float × Float) (a m b : Float) =>
        let bow := (a + b - 2 * m).abs; let past := if 2 * bow > (b - a).abs then bow else 0
        ((min lo (min a b - past), max hi (max a b + past)) : Float × Float)
      (wider u a.par[i]! x b.par[i]!, wider v a.par[i + 1]! y b.par[i + 1]!)

def area (l : Array (Float × Float)) : Float := Id.run do
  let mut s := 0.0
  for i in [0:l.size] do
    let a := l[i]!; let b := l[(i + 1) % l.size]!
    s := s + (a.1 * b.2 - a.2 * b.1)
  return s / 2

def within (l : Array (Float × Float)) (p : Float × Float) : Bool := Id.run do
  let mut odd := false
  for i in [0:l.size] do
    let a := l[i]!; let b := l[(i + 1) % l.size]!
    if (a.2 > p.2) != (b.2 > p.2) then
      if p.1 < a.1 + (p.2 - a.2) / (b.2 - a.2) * (b.1 - a.1) then odd := !odd
  return odd

/-- `facesOf skins pieces j out uses` is the faces of the surface `j`, found from the loops of its edges. Each loop has
its face on the left. -/
def facesOf (skins : Array Skin) (pieces : Array Piece) (j : Nat) (out : Bool) (uses : Array Use) : Except String (Array Face) := do
  let s := skins[j]!
  let from_ := fun (e : Use) => let p := pieces[e.piece]!; if e.fwd then p.first else p.last
  let to := fun (e : Use) => let p := pieces[e.piece]!; if e.fwd then p.last else p.first
  -- We group the uses by the vertex they leave, and track which of them are still unused.
  let starts := (Array.range uses.size).groupByKey fun i => from_ uses[i]!
  let mut left := Array.replicate uses.size true
  let mut loops : Array (Array Use) := #[]
  for n in [0:uses.size] do
    let i := uses.size - 1 - n
    if !left[i]! then continue
    let e0 := uses[i]!
    left := left.set! i false
    let mut l := #[e0]
    for _ in [0:uses.size + 1] do
      let e := l.back!
      let here := (starts.getD (to e) #[]).filter (left[·]!)
      if to e = from_ e0 && here.isEmpty then break
      -- Of the uses leaving here, we take the first one turning round from the way back.
      let k := let p := pieces[e.piece]!; if e.fwd then p.knots.back! else p.knots[0]!
      let n := (s.normal k.par[2 * e.slot]! k.par[2 * e.slot + 1]!).unit
      let n := if out then n else -n
      let back := if e.fwd then -k.way else k.way
      let turn := fun (f : Use) =>
        let p := pieces[f.piece]!
        let d := if f.fwd then (p.knots[0]!).way else -(p.knots.back!).way
        let t := Float.atan2 (-((back.cross d).dot n)) (back.dot d)
        if t < 1e-9 then t + 2 * pi else t
      let mut best : Option (Use × Float) := if to e = from_ e0 then some (e0, turn e0) else none
      for i in here do
        let t := turn uses[i]!
        if t < (best.map (·.2)).getD 1e300 then best := some (uses[i]!, t)
      match best with
      | none => throw s!"a loop is open at {repr k.p} on sheet {j}"
      | some (f, _) =>
        if f.piece = e0.piece && f.fwd = e0.fwd then break
        l := l.push f
        for i in here do
          let g := uses[i]!
          if g.piece = f.piece && g.fwd = f.fwd && g.slot = f.slot then left := left.set! i false
    loops := loops.push l
  let polys := loops.map fun l => let t := trail pieces l; (l, t, (if out then 1 else -1) * area t)
  let outer := polys.filter (·.2.2 > 0)
  let mut faces := outer.map fun (l, t, a) => ((⟨j, out, #[l]⟩ : Face), t, a)
  for (l, t, a) in polys do
    if a > 0 then continue
    let mut best : Option Nat := none
    for i in [0:faces.size] do
      let (_, t', a') := faces[i]!
      if a' > -a && within t' t[t.size / 3]! then
        let least := match best with | some b => (faces[b]!).2.2 | none => 1e300
        if a' < least then best := some i
    match best with
    | some b => faces := faces.modify b fun (f, t, a) => ({ f with loops := f.loops.push l }, t, a)
    | none =>
      let p := pieces[l[0]!.piece]!
      throw s!"a hole in no face of sheet {j}, by {repr p.knots[p.knots.size / 2]!.p}"
  return faces.map (·.1)

/-- `n.third f c` is a third of the integral of `(x - c) · n` over the face `f`, accurate enough to determine its
sign. -/
def Net.third (n : Net) (f : Face) (c : Pt) : Float := Id.run do
  let s := n.skins[f.skin]!
  -- We subsample long sequences of points.
  let polys := f.loops.map fun l => let t := trail n.pieces l; let k := t.size / 300 + 1; (Array.range ((t.size + k - 1) / k)).map fun i => t[i * k]!
  let k := 48
  let mut sum := 0.0
  for i in [0:k] do
    for j in [0:k] do
      let u := (i.real + 0.5) / k.real; let v := (j.real + 0.5) / k.real
      if (polys.foldl (fun b p => b != within p (u, v)) false) then
        sum := sum + (s.at_ u v - c).dot (s.normal u v)
  return (if f.out then 1 else -1) * sum / (3 * (k * k).real)

/-- The surfaces as they are, each one face, oriented to agree with one another along their edges. -/
def wholes (skins : Array Skin) (pieces : Array Piece) : Except String (Array Face) := do
  let mut uses : Array Use := #[]
  for h : i in [0:pieces.size] do
    let p := pieces[i]
    if p.owners.size != 2 then throw s!"a border with {p.owners.size} sheets at it, about {repr (p.knots[p.knots.size / 2]!).p}, of sheet {p.owners[0]!}"
    for slot in [0:p.owners.size] do
      let j := p.owners[slot]!
      let s := skins[j]!
      let k := p.knots[p.knots.size / 2]!
      let u := k.par[2 * slot]!; let v := k.par[2 * slot + 1]!
      let (a, b) := s.step u v ((s.normal u v).unit.cross k.way)
      let e := 1e-6 / (a.abs + b.abs)
      let in_ := fun (x : Float) => x ≥ 0 && x ≤ 1
      uses := uses.push ⟨i, j, slot, true, in_ (u + e * a) && in_ (v + e * b)⟩
  -- Across each edge the two uses run opposite ways, or one surface is flipped.
  let mut on : Array (Array Nat) := Array.replicate skins.size #[]
  for i in [0:uses.size] do on := on.modify uses[i]!.skin (·.push i)
  let mut turned : Array (Option Bool) := Array.replicate skins.size none
  for first in [0:skins.size] do
    if turned[first]!.isSome then continue
    turned := turned.set! first (some true)
    let mut todo := #[first]
    for _ in [0:skins.size] do
      let some j := todo.back? | break
      todo := todo.pop
      let x := turned[j]!.getD true
      for i in on[j]! do
        let a := uses[i]!; let b := uses[i ^^^ 1]!
        if turned[b.skin]!.isNone then
          turned := turned.set! b.skin (some (if a.fwd == b.fwd then !x else x)); todo := todo.push b.skin
  for i in [0:pieces.size] do
    let a := uses[2 * i]!; let b := uses[2 * i + 1]!
    if (a.fwd == b.fwd) == (turned[a.skin]! == turned[b.skin]!) then throw "sheets that have no one side out"
  let faces ← ((Array.range skins.size).map fun j => Task.spawn fun _ =>
    let out := turned[j]!.getD true
    facesOf skins pieces j out (on[j]!.map fun i => let e := uses[i]!; { e with out, fwd := e.fwd == out })).mapM fun t => t.get
  return faces.flatten

/-- For each surface, where the curves it shares with later surfaces begin. These are the points where a border
crosses a surface. -/
def startsOf (edges : Array Strand) (n : Nat) (of_ : Strand → Array (Nat × Knot × Float × Float) := fun t => t.hits ++ t.near) :
    Array (List (Nat × Array Float)) := Id.run do
  let mut starts : Array (List (Nat × Array Float)) := Array.replicate n []
  for t in edges do
    for (c, x, u, v) in of_ t do
      for slot in [0:t.owners.size] do
        let j := t.owners[slot]!
        let (a, b) := (x.par[2 * slot]!, x.par[2 * slot + 1]!)
        if j < c then starts := starts.modify j ((c, #[a, b, u, v]) :: ·)
        else starts := starts.modify c ((j, #[u, v, a, b]) :: ·)
  return starts

/-- `shared a b ga gb size` is the intersection curves of the surfaces `a` and `b`, found from where a border of either
crosses the other, and from inside. -/
def shared (a b : Skin) (ga gb : Grid) (size : Float) : Array Strand :=
  if !meets ga.lo ga.hi gb.lo gb.hi then #[] else
    let skins := #[a, b]; let grids := #[ga, gb]
    let edges := (seams skins size).map fun t => t.cut skins grids size #[]
    crossing 0 1 a b ga gb size ((startsOf edges 2)[0]!.toArray.map (·.2)) ((startsOf edges 2 (·.tips))[0]!.toArray.map (·.2))

/-- `s.cutUp` is the curves of the shape `s` split at all their vertices, together with the vertices, the size of the
shape and, for each surface, the earlier ones that coincide with it. -/
def Shape.cutUp (s : Shape) : Array Piece × Array Pt × Float × Array (Array Nat) := Id.run do
  let skins := s.skins
  let rough := (skins.map fun k => Task.spawn fun _ => k.grid 1e300).map Task.get
  let mut lo := rough[0]!.lo; let mut hi := rough[0]!.hi
  for g in rough do lo := lower lo g.lo; hi := upper hi g.hi
  let size := (hi - lo).len / 1.7320508
  let grids := (skins.map fun k => Task.spawn fun _ => k.grid (size / 16)).map Task.get
  let sheets := sheetsOf grids
  let borders := seams skins size
  let mut same : Array (Array Nat) := Array.replicate skins.size #[]
  let mut cut := borders
  if !s.plain.isWhole then
    let full := (borders.map fun t => Task.spawn fun _ => t.onto skins grids size sheets).map Task.get
    -- These are the borders of one surface alone, also where they lie on another surface that it may only touch there.
    let lonely := (Array.range full.size).filterMap fun i => if borders[i]!.owners.size = 1 then some full[i]! else none
    let passed := passedOf grids lonely
    let edges := (full.map fun t => Task.spawn fun _ => t.cut skins grids size lonely passed).map Task.get
    let starts := (startsOf edges skins.size).map fun l => l.toArray.groupByKey (·.1)
    let tips := (startsOf edges skins.size (·.tips)).map fun l => l.toArray.groupByKey (·.1)
    -- The box around each border reaches further out than a curve beside it can be.
    let reach := Boxes.of (full.map fun e => reachOf e.knots (size * 2e-3))
    let mut jobs := #[]; let mut pairs := #[]
    -- What two flat surfaces have in common can be narrower than `twins` sees. Then a border of one runs inside the other from one vertex to the next.
    -- They have to be one plane there up to rounding, since two that are only near each other bound a thin part or a gap.
    let bounding := (edges.flatMap fun t => t.owners.map (·, t)).groupByKey (·.1)
    let runsIn := fun (i j : Nat) => (bounding.getD i #[]).any fun (_, t) => (Array.range (t.nodes.size - 1)).any fun m =>
      let (a, b) := (t.nodes[m]!, t.nodes[m + 1]!)
      #[a, b].all (fun k => (exactly grids[j]! skins[j]! t.knots[k]!.p size).isSome) &&
        match (if b > a + 1 then some t.knots[(a + b) / 2]! else t.on t.knots[a]! t.knots[b]! 0.5).bind fun k => exactly grids[j]! skins[j]! k.p size with
        | some (u, v) => #[u, v].all fun (c : Float) => c > Tol.corner && c < 1 - Tol.corner
        | none => false
    let parallel := fun (i j : Nat) => match skins[i]!.form, skins[j]!.form with
      | .plane _ x, .plane _ y => (x.unit.cross y.unit).len < Tol.way
      | _, _ => false
    for j in [0:skins.size] do
      let b := grids[j]!
      for i in sheets.meeting b.lo b.hi do
        if i < j then
          let a := grids[i]!
          pairs := pairs.push (i, j, Task.spawn fun _ => twins skins[i]! skins[j]! a b size || twins skins[j]! skins[i]! b a size ||
            parallel i j && (runsIn i j || runsIn j i))
    for (i, j, t) in pairs do
      if t.get then same := same.modify j (·.push i) else
        let l := (starts[i]!.getD j #[]).map (·.2); let l' := (tips[i]!.getD j #[]).map (·.2)
        jobs := jobs.push (Task.spawn fun _ => (crossing i j skins[i]! skins[j]! grids[i]! grids[j]! size l l').map fun t => Task.spawn fun _ =>
          let t := t.cut skins grids size lonely passed
          if t.beside (fun p => (reach.about p 0).map (full[·]!)) skins size then none else some t)
    -- Where a border on one surface crosses another, the intersection curve of those two crosses it too.
    let marks := (edges.flatMap fun t => t.hits.flatMap fun (c, x, u, v) =>
      (Array.range t.owners.size).map fun slot => (t.owners[slot]!, c, x, #[x.par[2 * slot]!, x.par[2 * slot + 1]!], #[u, v])).groupByKey
        fun x => (min x.1 x.2.1, max x.1 x.2.1)
    cut := edges ++ (jobs.map Task.get).flatten.filterMap Task.get
    cut := (cut.map fun t => Task.spawn fun _ => if t.owners.size != 2 then t else
      let (a, b) := (t.owners[0]!, t.owners[1]!)
      (marks.getD (min a b, max a b) #[]).foldl (init := t) fun t (j, _, x, p, q) =>
        t.mark { x with par := if j = a then p ++ q else q ++ p } skins size).map Task.get
    let pals := palsOf same
    let has := fun (l : Array Nat) (j : Nat) => l.contains j || l.any pals[j]!.contains
    -- A vertex of one curve on the path of another that shares a surface with it, or with its twin, is a vertex of that
    -- curve too.
    let met := fun (cut : Array Strand) (from_ : Nat) =>
      let ends := ((cut.extract from_ cut.size).map fun t => Task.spawn fun _ =>
        if t.owners.size < 2 || t.knots.isEmpty then #[] else
          let on := t.owners.extract 0 2 ++ t.hits.map (·.1)
          t.nodes.map fun i => (on, t.owners, t.knots[i]!, t.known skins t.knots[i]! size)).flatMap Task.get
      let places := Boxes.ofPlaces (ends.map fun ((_, _, k, _) : Array Nat × Array Nat × Knot × Float) => k.p)
      let pad : Pt := ⟨size * 1e-3, size * 1e-3, size * 1e-3⟩
      (cut.map fun t => Task.spawn fun _ =>
        let (lo, hi) := boxOf t.knots
        (places.meeting (lo - pad) (hi + pad)).foldl (init := t) fun t i =>
          let (o, own, k, known) := ends[i]!
          -- The vertex must be on some surface both lie on, if there is one, and not on another layer of either.
          let is := fun (x : Knot) =>
            let both := (Array.range own.size).filter fun (m : Nat) => t.owners.contains own[m]!
            both.isEmpty || both.any fun (m : Nat) => k.stays own m x t.owners skins size
          if o.any (has t.owners) then t.met k.p size known is else t).map Task.get
    cut := met cut edges.size
    -- A border no other surface shares may run over several surfaces that together form one face. It passes from one to
    -- the next where it crosses their borders, and that point is a vertex of it and of those borders.
    let laid := ((Array.range edges.size).map fun i => Task.spawn fun _ => Id.run do
      let mut t := cut[i]!
      let mut at_ : Array (Nat × Pt) := #[]
      if t.owners.size != 1 || t.knots.isEmpty then return (t, at_)
      let (lo, hi) := boxOf t.knots
      for j in sheets.meeting lo hi do
        if t.owners.contains j then continue
        let c := t.cutBy skins[j]! grids[j]! size
        if c.nodes.size > t.nodes.size then
          for m in c.nodes do
            let p := (c.knots[m]!).p
            if !t.nodes.any fun n => ((t.knots[n]!).p - p).len < size * 1e-7 then at_ := at_.push (j, p)
          t := c
      return (t, at_)).map Task.get
    let places := laid.flatMap (·.2)
    let boxes := Boxes.ofPlaces (places.map (·.2))
    cut := ((Array.range cut.size).map fun i => Task.spawn fun _ =>
      let t := if i < edges.size then laid[i]!.1 else cut[i]!
      let (lo, hi) := reachOf t.knots (size * 1e-5)
      (boxes.meeting lo hi).foldl (init := t) fun t k =>
        let (j, p) := places[k]!
        if t.owners.contains j then t.met p size (size * 1e-6) else t).map Task.get
    -- This happens where a border lies on two surfaces exactly where those cross.
    let over := edges.filter fun (e : Strand) => e.owners.size > 2
    if same.any (!·.isEmpty) || (cut.extract edges.size cut.size).any (fun (t : Strand) => t.owners.size = 2 &&
        over.any fun (e : Strand) => t.owners.all fun (j : Nat) => e.owners.contains j) then
      -- The intersection of two surfaces along a border of one of them, where the other is its twin, is that border.
      cut := ((Array.range cut.size).map fun i => Task.spawn fun _ =>
        let t := cut[i]!
        if i < borders.size || t.owners.size != 2 then some t else
          -- We also compare parameters, since near a tip two surfaces cross this close to their border and are far from
          -- it on either.
          let places := #[0.21, 0.5, 0.83].map fun (x : Float) => t.knots[(x * (t.knots.size - 1).real).round.toUInt64.toNat]!
          let near := (reach.about places[0]!.p 0).map (edges[·]!)
          if near.any fun (e : Strand) => e.owners.size ≥ 2 && t.owners.all (has e.owners) && places.all fun (k : Knot) =>
            let (far, _, q) := e.off k.p
            far < size * 1e-6 && #[0, 1].all fun (m : Nat) => !e.owners.contains t.owners[m]! || k.alike t.owners m q e.owners 1e-2 then none else some t).filterMap Task.get
      cut := (cut.map fun t => Task.spawn fun _ =>
        (t.owners.flatMap fun j => pals[j]!).foldl (init := t) fun t k => if t.owners.contains k then t else t.cutBy skins[k]! grids[k]! size).map Task.get
      cut := met cut 0
  -- We take each part between two vertices, and its two ends with how accurately they are known.
  let parts := (cut.mapIdx fun m t => Task.spawn fun _ => (Array.range (t.nodes.size - 1)).map fun i =>
    let l := t.knots.extract t.nodes[i]! (t.nodes[i + 1]! + 1)
    (t, l, decide (m < borders.size), #[l[0]!, l.back!].map fun k => (k.p, if m < borders.size then t.knownBorder skins k size else t.known skins k size))).flatMap Task.get
  let ends := parts.flatMap (·.2.2.2)
  let boxes := Boxes.ofPlaces (ends.map (·.1))
  let mut corners : Array Pt := #[]
  -- Each end is at the nearest vertex so far, if that is close enough.
  let mut ids : Array Nat := #[]
  for (p, known) in ends do
    let mut there := corners.size; let mut far := known
    for k in boxes.about p (1.01 * known) do
      if k < ids.size then
        let d := (p - corners[ids[k]!]!).len
        if d < far then far := d; there := ids[k]!
    if there = corners.size then corners := corners.push p
    ids := ids.push there
  -- Each piece comes with whether it is part of a border.
  let mut todo : Array (Bool × Task Piece) := #[]
  for i in [0:parts.size] do
    let (t, l, border, _) := parts[i]!
    let f := ids[2 * i]!; let e := ids[2 * i + 1]!
    let mut length := 0.0
    for k in [1:l.size] do length := length + ((l[k]!).p - (l[k - 1]!).p).len
    if f = e && length < size * 1e-4 then continue
    todo := todo.push (border, Task.spawn fun _ => ⟨t.owners, t.fine l (size * 1e-8), f, e, t.on⟩)
  -- A border may run over several surfaces that together form one face, and then a part of it lies on each.
  let pieces := (todo.map fun ((border, p) : Bool × Task Piece) => if s.plain.isWhole || !border then p else p.map fun p => Id.run do
    let n := p.knots.size - 1
    let l := #[n / 2, n / 3, 2 * n / 3, n / 5, 4 * n / 5].map fun i => (p.knots[i]!).p
    let pad : Pt := ⟨size * 1e-7, size * 1e-7, size * 1e-7⟩
    let mut p := p
    for j in sheets.about l[0]! (size * 2e-7) do
      let g := grids[j]!
      if p.owners.contains j || !meets l[0]! l[0]! (g.lo - pad) (g.hi + pad) then continue
      if l.all fun q => (on g skins[j]! q size).isSome then p := join rough[j]! p j
    return p).map Task.get
  -- A border may also lie on two surfaces exactly where those cross, and is then found again as their intersection. And where a round touches the face
  -- beside it, the surface that ends the round there crosses both along one curve, which is found on the two pairs. The points of either then lie on
  -- the surfaces of both up to rounding.
  -- Pieces found twice, on one of two such surfaces and on the other, are one piece, on all of them.
  let mut out : Array Piece := #[]
  let mut borders : Array Bool := #[]
  let mut between : Std.HashMap (Nat × Nat) (Array Nat) := {}     -- The pieces from one vertex to another.
  let pals := palsOf same
  let twice := same.any (!·.isEmpty) || pieces.any fun (p : Piece) => p.owners.size > 2
  for (p, border, _) in pieces.zip todo do
    let ends := (min p.first p.last, max p.first p.last)
    let placesOf := fun (p : Piece) => #[0.21, 0.5, 0.83].map fun (x : Float) => p.knots[(x * (p.knots.size - 1).real).round.toUInt64.toNat]!
    let places := placesOf p
    let mut found := false
    for i in between.getD ends #[] do
      let q := out[i]!
      -- Two intersections of the same two surfaces are distinct, however close, since where those touch the curves
      -- cross. A piece is a border only if it lies on it as a border lies on a surface. Near a tip the two run together
      -- for a while and are not the same.
      let onOne := p.owners.any fun j => !q.owners.contains j
      if (borders[i]! && twice || onOne) &&
        p.owners.all (fun j => q.owners.contains j || pals[j]!.any q.owners.contains ||
          p.owners.any q.owners.contains && (placesOf q).all (fun x => (exactly grids[j]! skins[j]! x.p size).isSome) &&
            q.owners.all fun l => places.all fun x => (exactly grids[l]! skins[l]! x.p size).isSome) &&
        places.all (fun (x : Knot) => q.has p x (size * if onOne then 1e-6 else 1e-7) size) then
        found := true
        -- We add the surfaces only the second is on, with their parameters at the knots of the first.
        let mut q := q
        for j in p.owners do
          if !q.owners.contains j then q := join rough[j]! q j
        out := out.set! i q
        break
    if !found then
      let i := out.size
      between := between.alter ends fun l => some ((l.getD #[]).push i)
      out := out.push p; borders := borders.push border
  -- A piece on one surface is also on each surface that coincides with it there.
  let all := (out.map fun p => Task.spawn fun _ => Id.run do
    let mut q := p
    for j in p.owners do
      for k in pals[j]! do
        if !q.owners.contains k then
          let m := (q.knots[q.knots.size / 2]!).p
          if (on grids[k]! skins[k]! m size).isSome then q := join rough[k]! q k
    return q).map Task.get
  return (all, corners, size, same)
where
  /-- The parameters of a point that lies on a surface up to rounding: as near as an equation is solved (`solved`). -/
  exactly (g : Grid) (s : Skin) (p : Pt) (size : Float) : Option (Float × Float) :=
    (on g s p size).filter fun (u, v) => (s.at_ u v - p).len ≤ solved * size
  on (g : Grid) (s : Skin) (p : Pt) (size : Float) (sure : Bool := false) : Option (Float × Float) := Id.run do
    let near := size * 1e-7
    -- Off a plane, this is decided quickly.
    if let .plane o z := s.form then
      if ((p - o).dot z.unit).abs > 2 * near then return none
    let mut best : Option Patch := none; let mut far := 1e300
    -- A point known to be on the surface, but slightly off all of these patches, is searched for from the nearest.
    let l := g.tree.get.about p near
    let l : Array Nat := if sure && l.isEmpty then Array.range g.cells.size else l
    for i in l do
      let c := g.cells[i]!
      let d := (c.p - p).len
      if d < far then far := d; best := some c
    let some c := best | return none
    for (f, h) in g.starts c p do
      let (u, v) := s.foot p f h
      if (s.at_ u v - p).len < near then return some (u, v)
    return none
  join (g : Grid) (q : Piece) (k : Nat) : Piece :=
    let s := s.skins[k]!
    let size := 1.0
    { q with
      owners := q.owners.push k
      knots := q.knots.map fun x =>
        let (u, v) := ((on g s x.p (size * 1e3) true).getD (0, 0))
        { x with par := x.par.push u |>.push v } }

/-! ### A part repeated around an axis -/

/-- For a solid made as a part repeated around an axis, `s.onePart` is that part on its own. -/
def Shape.onePart (s : Shape) : Shape :=
  match s.plain, s.skins[s.skins.size - 2]?.map (·.form), s.skins.back?.map (·.form) with
  | .part _, some (Form.plane o a), some (Form.plane _ b) =>
    { s with side := fun p => let d := p - o; let far := max (d.dot a) (d.dot b); if far > 0 then far else max far (s.side p) }
  | _, _, _ => s

/-- `n.joined those` merges each edge selected by `those` that continues through a vertex no other edge reaches with the
edge that continues there. Such a vertex is where some surface with no face around it crosses them. -/
def Net.joined (n : Net) (those : Piece → Bool) : Net := Id.run do
  let mut used := Array.replicate n.pieces.size false
  for f in n.faces do for l in f.loops do for e in l do used := used.set! e.piece true
  let mut ends : Array (Array Nat) := Array.replicate n.corners.size #[]
  for i in [0:n.pieces.size] do
    if used[i]! then
      let p := n.pieces[i]!
      ends := (ends.modify p.first (·.push i)).modify p.last (·.push i)
  let mut pieces := n.pieces
  let mut gone := Array.replicate n.pieces.size false
  for c in [0:ends.size] do
    let #[i, j] := ends[c]! | continue
    let p := pieces[i]!; let q := pieces[j]!
    if i = j || !those p || p.owners != q.owners then continue
    -- The first keeps its direction, so whatever runs along it runs as it did.
    let after : Bool := p.last = c
    let q : Piece := if (if after then q.first else q.last) = c then q else
      { q with knots := q.knots.reverse.map fun (k : Knot) => { k with way := -k.way }, first := q.last, last := q.first }
    let (a, b) := if after then (p, q) else (q, p)
    let x := (a.knots.back!).way; let y := (b.knots[0]!).way
    if !(x.dot y > 0 && (x.cross y).len < 1e-5) then continue
    let on := fun (k l : Knot) (t : Float) =>
      let m := k.p.mix l.p 0.5
      if a.off m n.size ≤ b.off m n.size then a.on k l t else b.on k l t
    pieces := pieces.set! i { owners := p.owners, knots := a.knots.pop ++ b.knots, first := a.first, last := b.last, on }
    gone := gone.set! j true
    ends := ends.modify (if after then b.last else a.first) (·.map fun (k : Nat) => if k = j then i else k)
  return { n with pieces, faces := n.faces.map fun (f : Face) =>
    { f with loops := f.loops.map fun (l : Array Use) => l.filter fun (e : Use) => !gone[e.piece]! } }

/-- `net.goneRound side n` is the part `net` between two flat walls, repeated `n` times around the axis they start from.

The walls are the last two surfaces of the part, and the second is the first rotated by one step. What is computed for
the part is all there is. We drop the faces on the walls, and take each edge on the second wall to be its match on the
first, with the surfaces of both. If an edge has no match, or the solid as `side` gives it is not the same after one
step, there is no such solid, and we refuse. -/
def Net.goneRound (net : Net) (side : Pt → Float) (n : Nat) : Except String Net := do
  let first := net.skins.size - 2; let last := first + 1
  let wall := net.skins[first]!
  -- A surface that crosses an edge on one wall without a face there need not cross it on the other.
  let net := net.joined fun (p : Piece) => p.owners.contains first || p.owners.contains last
  let o := wall.at_ 0 0; let z := (wall.at_ 0 1 - o).unit
  let way := fun ((c, e) : Float × Float) (d : Pt) => let h := z.smul (d.dot z); let x := d - h; h + x.smul c + (z.cross x).smul e
  let put := fun (t : Float × Float) (p : Pt) => o + way t (p - o)
  let back := fun ((c, e) : Float × Float) => (c, -e)
  let turns : Array (Float × Float) := (Array.range n).map fun (k : Nat) => let a := 2 * pi * k.real / n.real; (a.cos, a.sin)
  if n < 2 then throw "a part that goes round once"
  let one := turns[1]!; let near := net.size * 1e-6
  -- We test slightly off every surface that has a face.
  let same := (net.faces.mapIdx fun (i : Nat) (f : Face) => Task.spawn fun _ =>
    let s := net.skins[f.skin]!; let t := turns[1 + i % (n - 1)]!
    (#[(0.31, 0.57), (0.68, 0.23)] : Array (Float × Float)).all fun (u, v) => (#[1e-2, -1e-2] : Array Float).all fun (h : Float) =>
      let p := s.at_ u v + (s.normal u v).unit.smul (h * net.size)
      (side p < 0 : Bool) == (side (put t p) < 0 : Bool)).all fun (t : Task Bool) => t.get
  if !same then throw "a part that goes round, of a solid that is not the same all round"
  let faces := net.faces.filter fun (f : Face) => f.skin < first
  let mut used := Array.replicate net.pieces.size false
  for f in faces do for l in f.loops do for e in l do used := used.set! e.piece true
  let seen := used
  let on := fun (j : Nat) => (Array.range net.pieces.size).filter fun (i : Nat) => seen[i]! && net.pieces[i]!.owners.contains j
  let starts := on first
  -- For each edge on the second wall, `to` records which edge on the first it is and whether that runs the other way.
  -- `corner` does the same for each vertex there.
  let mut to : Array (Option (Nat × Bool)) := Array.replicate net.pieces.size none
  let mut corner : Array (Option Nat) := Array.replicate net.corners.size none
  -- For the edges on the first wall, `more` records what reaches them from the previous part. Each surface comes with
  -- its slot on that edge and its parameters along this one.
  let mut more : Array (Array (Nat × Nat × Array (Float × Float))) := Array.replicate net.pieces.size #[]
  for i in on last do
    let p := net.pieces[i]!
    let m := p.knots[p.knots.size / 2]!
    if p.owners.contains first then throw s!"an edge along the axis a part goes round, about {repr m.p}"
    let at_ := put (back one) m.p; let goes := way (back one) m.way
    let a := put (back one) net.corners[p.first]!; let b := put (back one) net.corners[p.last]!
    let found := starts.findSome? fun (j : Nat) =>
      let q := net.pieces[j]!
      let k := q.knots.foldl (init := q.knots[0]!) fun (k l : Knot) => if (l.p - at_).len < (k.p - at_).len then l else k
      let flip : Bool := k.way.dot goes < 0
      let (c, d) := if flip then (q.last, q.first) else (q.first, q.last)
      if (net.corners[c]! - a).len < near && (net.corners[d]! - b).len < near && q.off at_ net.size < near then some (j, flip, c, d) else none
    let some (j, flip, c, d) := found | throw s!"what comes to one wall of a part does not go on from the other, about {repr m.p}"
    to := to.set! i (some (j, flip))
    corner := (corner.set! p.first (some c)).set! p.last (some d)
    for slot in [0:p.owners.size] do
      let s := p.owners[slot]!
      if s ≥ first then continue
      let pars := net.pieces[j]!.knots.map fun (x : Knot) =>
        let y := put one x.p
        let k := p.knots.foldl (init := p.knots[0]!) fun (k l : Knot) => if (l.p - y).len < (k.p - y).len then l else k
        net.skins[s]!.foot y k.par[2 * slot]! k.par[2 * slot + 1]!
      more := more.modify j (·.push (slot, s, pars))
  -- We build all the parts, indexing each item by its own number and the number of its part. A vertex on the axis is
  -- shared by all.
  let (ns, np, nc) := (net.skins.size, net.pieces.size, net.corners.size)
  let cornerOf := fun (k c : Nat) =>
    if ((net.corners[c]! - o).cross z).len < near then c else match corner[c]! with
      | some d => (k + 1) % n * nc + d
      | none => k * nc + c
  let parts := (Array.range n).zip turns
  let skins : Array Skin := parts.flatMap fun ((_, t) : Nat × Float × Float) => net.skins.map fun (s : Skin) => (⟨fun u v => put t (s.at_ u v), s.form.map (put t)⟩ : Skin)
  let pieces : Array Piece := parts.flatMap fun ((k, t) : Nat × Float × Float) => net.pieces.mapIdx fun (i : Nat) (p : Piece) =>
    if !seen[i]! then p else
      let turned := fun (t : Float × Float) (x : Knot) => { x with p := put t x.p, way := way t x.way }
      { owners := p.owners.map (· + k * ns) ++ more[i]!.map fun ((_, s, _) : Nat × Nat × Array (Float × Float)) => s + (k + n - 1) % n * ns
        knots := p.knots.mapIdx fun (l : Nat) (x : Knot) =>
          { turned t x with par := more[i]!.foldl (init := x.par) fun (a : Array Float) (_, _, pars) => (a.push pars[l]!.1).push pars[l]!.2 }
        first := cornerOf k p.first, last := cornerOf k p.last
        -- Between its knots a piece has its position, and parameters only for its own surfaces.
        on := fun (a b : Knot) (x : Float) => (p.on (turned (back t) a) (turned (back t) b) x).map (turned t) }
  let faces : Array Face := (Array.range n).flatMap fun (k : Nat) => faces.map fun (f : Face) =>
    { skin := f.skin + k * ns, out := f.out, loops := f.loops.map fun (l : Array Use) => l.map fun (e : Use) =>
        match to[e.piece]! with
        | some (j, flip) =>
          let slot := net.pieces[j]!.owners.size + ((more[j]!.findIdx? fun x => x.1 = e.slot).getD 0)
          { e with piece := (k + 1) % n * np + j, skin := e.skin + k * ns, slot, fwd := e.fwd != flip }
        | none => { e with piece := k * np + e.piece, skin := e.skin + k * ns } }
  -- Every edge must have as many faces running one way along it as the other.
  let mut over : Array Int := Array.replicate pieces.size 0
  for f in faces do for l in f.loops do for e in l do over := over.modify e.piece (· + if e.fwd then 1 else -1)
  if let some i := over.findIdx? (· != 0) then
    throw s!"a side open between two parts, about {repr (pieces[i]!.knots[pieces[i]!.knots.size / 2]!).p}"
  return ⟨skins, pieces, parts.flatMap fun ((_, t) : Nat × Float × Float) => net.corners.map (put t), faces, net.size⟩

def Shape.net (s : Shape) : Except String Net := do
  let skins := s.skins
  let (pieces, corners, size, same) := s.cutUp
  if s.plain.isWhole then
    let faces ← wholes skins pieces
    let net : Net := ⟨skins, pieces, corners, faces, size⟩
    let v : Float := (faces.map fun f => Task.spawn fun _ => net.third f (corners[0]?.getD ⟨0, 0, 0⟩)).foldl (fun (v : Float) t => v + t.get) 0
    if v > 0 then return net
    return { net with faces := faces.map fun f => { f with out := !f.out, loops := f.loops.map fun l => (l.map fun e => { e with out := !e.out, fwd := !e.fwd }).reverse } }
  let near := besides pieces corners.size size
  -- Each grid is built when first needed.
  let rough := skins.map fun k => Thunk.mk fun _ => k.grid 1e300
  let grids := fun (i : Nat) => rough[i]!.get
  let side := s.onePart.side
  let uses := ((pieces.mapIdx fun i p => Task.spawn fun _ => usesOf skins side i p size same near[i]! grids).map Task.get)
  let all ← settled skins pieces corners.size size (uses.flatMap (·.1)) (uses.map (·.2)) grids
  let own := all.groupByKey fun e => (e.skin, e.out)
  let faces ← ((Array.range skins.size).flatMap fun j => #[true, false].map fun out => Task.spawn fun _ =>
    facesOf skins pieces j out (own.getD (j, out) #[])).mapM fun t => t.get
  let faces := faces.flatten
  if faces.isEmpty then throw "nothing is left of it"
  let net : Net := ⟨skins, pieces, corners, faces, size⟩
  if let .part n := s.plain then net.goneRound s.side n else return net

/-- `s.about p r` describes what is within `r` of the point `p`, for finding out what went wrong there. -/
def Shape.about (s : Shape) (p : Pt) (r : Float) : String := Id.run do
  let s := s.onePart
  let (pieces, corners, size, same) := s.cutUp
  let mut out := s!"same {(same.mapIdx fun i l => (i, l)).filter fun x => !x.2.isEmpty}\n" ++ s!"size {size}, {s.skins.size} sheets, {pieces.size} pieces, {corners.size} corners\n"
  for i in [0:corners.size] do
    if (corners[i]! - p).len < r then out := out ++ s!"corner {i} {repr corners[i]!}\n"
  for i in [0:s.skins.size] do
    let k := s.skins[i]!
    for c in (k.grid 1e300).cells do
      let (u, v) := k.foot p c.u c.v
      if (k.at_ u v - p).len < 1e-6 * size then
        out := out ++ s!"sheet {i} at {u}, {v}, looking {repr (k.normal u v).unit}: {repr (k.at_ 0 0)} {repr (k.at_ 1 0)} {repr (k.at_ 0 1)} {repr (k.at_ 1 1)}\n"; break
  let near := besides pieces corners.size size
  for i in [0:pieces.size] do
    let e := pieces[i]!
    if e.knots.any fun k => (k.p - p).len < r then
      let u := (usesOf s.skins s.side i e size same near[i]!).1.map fun (u : Use) => (u.skin, u.out, u.fwd)
      out := out ++ s!"{e.owners}: {e.first} {repr e.knots[0]!.p} to {e.last} {repr e.knots.back!.p} of {e.knots.size}: {u} {e.knots[0]!.par} {e.knots.back!.par} {looksOf s.skins s.side e size same near[i]! (all := true)}\n"
  return out

/-! ### Writing STEP -/
open Step (W put ref refs tf)

def frame (o z : Pt) (x : Pt := z.across) : W Nat := do
  let d ← put ("DIRECTION(''," ++ triple z ++ ")")
  let e ← put ("DIRECTION(''," ++ triple x ++ ")")
  put ("AXIS2_PLACEMENT_3D(''," ++ ref (← point o) ++ "," ++ ref d ++ "," ++ ref e ++ ")")

/-- An ellipse, given by its center and its semi-axes. -/
structure Oval where
  o : Pt
  a : Pt
  b : Pt

/-- `e.off p` is how far `p` is from the plane of the ellipse `e` and, approximately, from the ellipse within it. -/
def Oval.off (e : Oval) (p : Pt) : Float :=
  let w := p - e.o; let x := w.dot e.a / e.a.dot e.a; let y := w.dot e.b / e.b.dot e.b
  let slope := (x * x / e.a.dot e.a + y * y / e.b.dot e.b).sqrt
  max (w.dot (e.a.cross e.b).unit).abs ((x * x + y * y - 1).abs / (2 * slope + 1e-300))

/-- `ovalOf l tol` is the ellipse on which the points `l` lie to within `tol`, if they do. It is found from the conic
through five of them. -/
def ovalOf (l : Array Pt) (tol : Float) : Option Oval := do
  let n := l.size
  if n < 6 then none
  let at_ := fun (k : Nat) => l[k * (n - 1) / 5]!
  let o := at_ 0; let x := (at_ 2 - o).unit; let z := ((at_ 2 - o).cross (at_ 4 - o)).unit; let y := z.cross x
  let far := l.foldl (fun m p => max m (p - o).len) 0
  let row := fun (k : Nat) => let w := (at_ k - o).smul (1 / far); let a := w.dot x; let b := w.dot y; #[a * a, a * b, b * b, a, b]
  -- The conic passes through the first point, so it has no constant term, and the rest is free up to scale. We set the
  -- fourth coefficient to 1, or else the fifth.
  let c ← [3, 4].findSome? fun one => (solve ((Array.range 4).map fun k =>
      let r := row (k + 1); ((r.eraseIdxIfInBounds one).push (-r[one]!)))).map fun c => c.insertIdxIfInBounds one 1
  let (a, b, c, d, e) := (c[0]!, c[1]!, c[2]!, c[3]!, c[4]!)
  let det := 4 * a * c - b * b
  if !(det > 0) then none
  let mx := (b * e - 2 * c * d) / det; let my := (b * d - 2 * a * e) / det
  let k := -(d * mx + e * my) / 2       -- What the squared terms equal about the center.
  let t := Float.atan2 b (a - c) / 2
  let half := fun (t : Float) => let u := t.cos; let v := t.sin; (k / (a * u * u + b * u * v + c * v * v)).sqrt * far
  let way := fun (t : Float) => x.smul t.cos + y.smul t.sin
  let (p, q) := (half t, half (t + pi / 2))
  let mid := o + x.smul (mx * far) + y.smul (my * far)
  let oval : Oval := if p ≥ q then ⟨mid, (way t).smul p, (way (t + pi / 2)).smul q⟩ else ⟨mid, (way (t + pi / 2)).smul q, (way t).smul p⟩
  if l.all fun p => oval.off p < tol then some oval else none

/-- `p.along way tol` checks whether the piece `p`, whose knots lie on a curve with direction `way`, also runs along it
between them. Two curves through the same points separate between them by no more than how much their directions differ
there, times how far apart the points are. -/
def Piece.along (p : Piece) (way : Pt → Pt) (tol : Float) : Bool :=
  (Array.range p.knots.size).all fun i =>
    let x := p.knots[i]!
    let far := max (if i = 0 then 0 else (x.p - p.knots[i - 1]!.p).len) (if i + 1 < p.knots.size then (p.knots[i + 1]!.p - x.p).len else 0)
    let w := (way x.p).unit
    w.dot x.way > 0 && (w.cross x.way).len * far < tol

/-- `enough free long turn tol` is how close a curve has to be to an analytic curve with `free` degrees of freedom to be
recognised as it. It is `tol` if a curve that bends as much would be further from it somewhere along its length, by its
next term. A shorter curve is close to some circle whatever it is, and has to be as close as a polynomial would be
fitted to it. -/
def enough (free : Nat) (long turn tol : Float) : Float :=
  let next := if free = 3 then 1 / 27 else 1 / 3000
  if long * turn ^ (free.toFloat - 1) * next > tol then tol else tol * 1e-2

/-- `p.oval tol` is the ellipse along which the edge `p` runs, if it does, with the axis about which it runs
counterclockwise. -/
def Piece.oval (p : Piece) (tol : Float) : Option (Oval × Pt) := do
  let turn := (Array.range (p.knots.size - 1)).foldl (init := 0) fun d i => d + ((p.knots[i + 1]!).way.cross (p.knots[i]!).way).len
  let tol := enough 5 p.length turn tol
  let e ← ovalOf (p.knots.map (·.p)) tol
  let on := fun (x : Pt) => let w := x - e.o
    e.b.smul (w.dot e.a / e.a.dot e.a) - e.a.smul (w.dot e.b / e.b.dot e.b)
  let sign := if (on p.knots[0]!.p).dot p.knots[0]!.way > 0 then 1.0 else -1
  if p.along (fun x => (on x).smul sign) tol then some (e, (e.a.cross e.b).unit.smul sign) else none

/-- `e.arc f` writes the part of the ellipse `e` along which the curve `f` runs as a rational spline, which represents
that part exactly. -/
def Oval.arc (e : Oval) (f : Path) : W Nat := do
  let at_ := fun (t : Float) => let w := f t - e.o; Float.atan2 (w.dot e.b / e.b.dot e.b) (w.dot e.a / e.a.dot e.a)
  -- We measure how far round it goes, in small steps.
  let gone := (Array.range 40).foldl (init := 0.0) fun s i =>
    let d := at_ ((i.real + 1) / 40) - at_ (i.real / 40); s + (if d > pi then d - 2 * pi else if d < -pi then d + 2 * pi else d)
  let n := (gone.abs / (pi / 2) - 1e-9).ceil.toUInt64.toNat
  let h := gone / (2 * n.real); let from_ := at_ 0
  let l := (Array.range (2 * n + 1)).map fun i =>
    let t := from_ + h * i.real; let w := if i % 2 = 0 then 1 else h.cos
    (e.o + (e.a.smul t.cos + e.b.smul t.sin).smul (1 / w), w)
  let poles ← l.mapM fun (p, _) => point p
  let knots := (List.range (n + 1))
  let row := fun (l : List String) => "(" ++ String.intercalate "," l ++ ")"
  put ("(BOUNDED_CURVE()B_SPLINE_CURVE(2," ++ refs poles.toList ++ ",.UNSPECIFIED.,.F.,.F.)B_SPLINE_CURVE_WITH_KNOTS(" ++
    row (knots.map fun i => if i = 0 || i = n then "3" else "2") ++ "," ++ row (knots.map fun i => dec i.real) ++
    ",.UNSPECIFIED.)CURVE()GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_CURVE(" ++ row (l.toList.map fun (_, w) => dec w) ++
    ")REPRESENTATION_ITEM(''))")

/-- `inRow l` joins the curves `l`, each starting where the last ends, into one. -/
def inRow (l : Array Path) : Path := fun t =>
  let x := t * l.size.real; let i := min (l.size - 1) x.floor.toUInt64.toNat; l[i]! (x - i.real)

/-- `writeLine l tol whole` writes out the curves `l` joined into one. Where they run along an ellipse or a circle we
write that, the whole of it if `whole` allows, and otherwise the arc. Elsewhere we write polynomials, or fitted curves
that follow them. -/
def writeLine (l : Array Path) (tol : Float) (whole : Oval → Bool) : W Nat := do
  let all := inRow l
  let poles := l.map (·.poles tol)
  if !poles.all (·.any (·.size = 2)) then
    if let some e := ovalOf ((Array.range 41).map fun i => all (i.real / 40)) tol then
      if !whole e then return ← e.arc all
      let f ← frame e.o (e.a.cross e.b).unit e.a.unit
      return ← if (e.a.len - e.b.len).abs < tol then put ("CIRCLE(''," ++ ref f ++ "," ++ dec e.a.len ++ ")")
        else put ("ELLIPSE(''," ++ ref f ++ "," ++ dec e.a.len ++ "," ++ dec e.b.len ++ ")")
  let parts := (l.zip poles).flatMap fun (f, p) => match p with
    | some p => #[p]
    | none => fit (fun a b t => some (f ((a + (b - a) * t) / 1024))) tol 0 1024
  putChain parts tol

/-- A surface that a line sweeps along a direction `z`, or revolves about the axis `z` through `o`. The flag `like`
records whether the surface's own normal is that of a surface parametrised along the line first, and then along the
direction or around the axis. -/
structure Drawn where
  turned : Bool
  o : Pt
  z : Pt
  line : Path
  like : Bool
  /-- Whether the second parameter of the surface runs along the line. With `lo` and `hi`, the range of it that its face
  covers. -/
  second : Bool := false
  lo : Float := 0
  hi : Float := 1
instance : Inhabited Drawn := ⟨{ turned := false, o := default, z := default, line := fun _ => default, like := false }⟩

/-- `d.flat p` is the point `p` as seen in the profile of the line. For a sweep this is its component perpendicular to
the direction. For a revolution it is its distance from the axis and its height along it. -/
def Drawn.flat (d : Drawn) (p : Pt) : Pt :=
  let w := p - d.o; let h := w.dot d.z; let e := w - d.z.smul h
  if d.turned then ⟨e.len, h, 0⟩ else e
/-- `d.put p` is the inverse of `Drawn.flat`. For a revolved surface it puts the point at the same angle around as the
surface's own line. -/
def Drawn.put (d : Drawn) (p : Pt) : Pt :=
  if d.turned then
    let w := d.line 0.4 - d.o; d.o + (w - d.z.smul (w.dot d.z)).unit.smul p.x + d.z.smul p.y
  else d.o + p

/-- `s.drawn tol` is how the surface `s` is swept or revolved from one of its own parameter lines, if it is. -/
def Skin.drawn (s : Skin) (tol : Float) : Option Drawn := Id.run do
  let steps := (Array.range 49).map fun i => ((i / 7).real / 6, (i % 7).real / 6)
  for other in [false, true] do
    let at_ := fun (u v : Float) => if other then s.at_ v u else s.at_ u v
    let rate := at_ 0.401 0.4 - at_ 0.399 0.4
    let try_ := fun (turned : Bool) (o z : Pt) (across : Pt) => Id.run do
      let d : Drawn := { turned, o, z, line := fun t => at_ t 0, like := (s.normal 0.4 0.4).dot across > 0, second := other }
      return if steps.all fun (u, v) => (d.flat (at_ u v) - d.flat (at_ u 0)).len < tol then some d else none
    let way := (at_ 0.5 1 - at_ 0.5 0).unit
    if let some d := try_ false ⟨0, 0, 0⟩ way (rate.cross way) then return some d
    if let some (c, z, _) := circleOf (at_ 0.5 0) (at_ 0.5 0.3) (at_ 0.5 0.7) tol then
      if let some d := try_ true c z ((z.cross (at_ 0.4 0.4 - c)).cross rate) then return some d
  return none

/-- `d.over pieces f` records how far along the line the face `f` extends. It extends to the end of the line, unless
that end is at a vertex. -/
def Drawn.over (d : Drawn) (pieces : Array Piece) (f : Face) : Drawn :=
  let l := f.loops.flatten.map fun e => (pieces[e.piece]!).knots.map fun k => k.par[2 * e.slot + if d.second then 1 else 0]!
  let least := fun (f : Float → Float) =>
    let x := l.foldl (fun m k => k.foldl (fun m x => min m (f x)) m) 1
    if x > 1e-6 && l.any (fun k => min (f k[0]!) (f k.back!) < x + 1e-9) then x else 0
  { d with lo := least id, hi := 1 - least fun x => 1 - x }

/-- `Drawn.row l tol` is the lines of the surfaces `l`, all swept the same way, each taken once in a chain from end to
end and no further than their faces reach. The line of the first keeps its own direction. It is `none` if the lines do
not form such a chain. -/
def Drawn.row (l : Array Drawn) (tol : Float) : Option (Array Path) := Id.run do
  let a := l[0]!
  let near := fun (p q : Pt) => (p - q).len < tol
  let turn := fun ((f, lo, hi) : Path × Float × Float) => ((fun t => f (1 - t), 1 - hi, 1 - lo) : Path × Float × Float)
  -- The same line, and the next one, have an end near one of its ends.
  let boxes := Boxes.ofPlaces (l.flatMap fun d => #[a.flat (d.line 0), a.flat (d.line 1)])
  let mut lines : Array (Path × Float × Float) := #[]
  let mut which : Array Nat := #[]     -- The line of each surface.
  for d in l do
    let f : Path × Float × Float := (fun t => a.flat (d.line t), d.lo, d.hi)
    let same := fun (g : Path) => #[0.0, 0.3, 0.7, 1].all fun (t : Float) => near (g t) (a.flat (d.line t))
    let near_ := ((boxes.about (a.flat (d.line 0)) (2 * tol)).filter (· / 2 < which.size)).map fun k => which[k / 2]!
    match near_.find? (fun i => same lines[i]!.1), near_.find? (fun i => same (turn lines[i]!).1) with
    | some i, _ => which := which.push i; lines := lines.modify i fun (g, lo, hi) => (g, min lo d.lo, max hi d.hi)
    | _, some i => which := which.push i; lines := lines.modify i fun (g, lo, hi) => (g, min lo (1 - d.hi), max hi (1 - d.lo))
    | none, none => which := which.push lines.size; lines := lines.push f
  -- We chain onward from the end of the first line, and then back from its start.
  let boxes := Boxes.ofPlaces (lines.flatMap fun f => #[f.1 0, f.1 1])
  let mut row := #[lines[0]!]; let mut left := (Array.replicate lines.size true).set! 0 false
  for back in [false, true] do
    for _ in [0:lines.size] do
      let tip := if back then (row[0]!).1 0 else (row.back!).1 1
      let some i := ((boxes.about tip (2 * tol)).map (· / 2)).find? fun i =>
        left[i]! && (near tip ((lines[i]!).1 0) || near tip ((lines[i]!).1 1)) | break
      let f := lines[i]!; left := left.set! i false
      if back then row := #[if near tip (f.1 1) then f else turn f] ++ row
      else row := row.push (if near tip (f.1 0) then f else turn f)
  if left.any id then return none
  let round := near ((row[0]!).1 0) ((row.back!).1 1)
  return some (row.mapIdx fun i (f, lo, hi) =>
    let lo := if i = 0 && !round then lo else 0; let hi := if i + 1 = row.size && !round then hi else 1
    fun t => a.put (f (lo + (hi - lo) * t)))

/-- `s.patched u0 u1 v0 v1 tol` is the part of the surface `s` between two parameter values in each direction, as
splines.

If the surface is polynomial both ways, it uses as few control points as a polynomial needs, and these are the ones it
was made from if the part is all of it. Any other surface is written as splines through it, on patches as small as
needed. -/
def Skin.patched (s : Skin) (u0 u1 v0 v1 tol : Float) : Except String Splined := do
  let lines := (Array.range 7).map fun j => j.real / 6
  -- We take the whole side when the face comes near its end, so that a surface used whole stays as it was made.
  let (u0, v0) := (if u0 < 0.01 then 0 else u0, if v0 < 0.01 then 0 else v0)
  let (u1, v1) := (if u1 > 0.99 then 1 else u1, if v1 > 0.99 then 1 else v1)
  let at_ := fun (u v : Float) => s.at_ (u0 + (u1 - u0) * u) (v0 + (v1 - v0) * v)
  let plain := fun (f : Float → Float → Pt) => (lines.mapM fun v => Path.poles (f · v) tol).map (·.foldl (fun d p => max d (p.size - 1)) 1)
  let whole := match plain at_, plain fun v u => at_ u v with | some d, some e => some (d, e) | _, _ => none
  -- We double the parts until they follow the surface, or get no closer, since then that is as accurately as it is
  -- known.
  let count := fun (f : Float → Float → Pt) => Id.run do
    let off := fun (n : Nat) => lines.foldl (init := 0.0) fun m v => (Array.range n).foldl (init := m) fun m i =>
      max m (strays usual ((spots usual).map fun t => f ((i.real + t) / n.real) v))
    let mut n := 1; let mut far := off 1
    for _ in [0:7] do
      if far < tol then break
      let next := off (2 * n)
      if far < 1e3 * tol && next > far / 4 then break
      n := 2 * n; far := next
    return n
  let (du, dv) := whole.getD (usual, usual)
  let (nu, nv) := if whole.isSome then (1, 1) else (count at_, count fun v u => at_ u v)
  if nu * nv > 8192 then throw "a sheet too crumpled to write"
  let places := fun (d n : Nat) => (Array.range (d * n + 1)).map fun i =>
    if i = d * n then 1 else ((i / d).real + node d (i % d)) / n.real
  let vs := places dv nv
  let pts := (places du nu).map fun u => vs.map (at_ u)
  -- We find control points in one direction, then the other.
  let turn := fun (l : Array Pt) (d n : Nat) =>
    (Array.range n).foldl (fun out i => out ++ (through (l.extract (d * i) (d * i + d + 1))).extract 1 (d + 1)) #[l[0]!]
  let rows := pts.map fun l => turn l dv nv
  return ⟨du, dv, nu, nv, (u0, u1), (v0, v1), (Array.range (dv * nv + 1)).map fun j => turn (rows.map (·[j]!)) du nu⟩

/-! ### Surfaces that form one spline -/

/-- A surface in its position among others, given by which surface it is, how it is oriented there, and its control
points in that orientation. -/
structure Cell where
  skin : Nat
  turn : Turn
  net : Splined
deriving Inhabited

/-- Surfaces side by side in rows with no gaps. Each continues the one before it in its row and the one below it, with
its parameter speed scaled by how much wider its column and taller its row are than theirs. From one column to the next,
all the way up, it may instead continue only smoothly (`Splined.runsOn`). -/
structure Quilt where
  cells : Array (Array Cell)
  wide : Array Float
  high : Array Float
deriving Inhabited

/-- The quilt rotated a quarter turn. -/
def Quilt.quarter (q : Quilt) : Quilt :=
  let n := q.wide.size
  { cells := (Array.range n).map fun (i : Nat) => q.cells.map fun (row : Array Cell) => let c := row[n - 1 - i]!
      (⟨c.skin, c.turn.quarter, c.net.turned ⟨true, false, true⟩⟩ : Cell)
    wide := q.high, high := q.wide.reverse }

/-- The quilt flipped over, its first row becoming the last. -/
def Quilt.over (q : Quilt) : Quilt :=
  { q with
    cells := q.cells.reverse.map fun (row : Array Cell) => row.map fun (c : Cell) =>
      (⟨c.skin, { c.turn with second := !c.turn.second }, c.net.turned ⟨false, false, true⟩⟩ : Cell)
    high := q.high.reverse }

/-- Every orientation the quilt can have. -/
def Quilt.ways (q : Quilt) : Array Quilt :=
  let l := (Array.range 3).foldl (init := #[q]) fun (l : Array Quilt) (_ : Nat) => l.push l.back!.quarter
  l ++ l.map (·.over)

/-- `a.onto b tol` is the quilt `a` joined with `b` after it, if each row of `a` continues into a row of `b` with the
same height relative to the others there as here. -/
def Quilt.onto (a b : Quilt) (tol : Float) : Option Quilt := do
  guard (b.high.size = a.high.size)
  guard ((a.high.zip b.high).all fun ((x, y) : Float × Float) => decide ((y * a.high[0]! - x * b.high[0]!).abs < 1e-7 * x * b.high[0]!))
  let own : Array Nat := a.cells.flatMap fun (row : Array Cell) => row.map (·.skin)
  guard (b.cells.all fun (row : Array Cell) => row.all fun (c : Cell) => !own.contains c.skin)
  let rows := a.cells.zip b.cells
  let fast : Array Float ← rows.mapM fun ((l, r) : Array Cell × Array Cell) => l.back!.net.runsOn (r[0]!).net tol
  let k := a.wide.back! * fast[0]! / b.wide[0]!
  return { cells := rows.map (fun ((l, r) : Array Cell × Array Cell) => l ++ r), wide := a.wide ++ b.wide.map (· * k), high := a.high }

/-- `q.wider next tol` is the quilt `q` with one more column at its end, if there is a surface for every row and at
least one of them is among those wanted. The function `next` gives the surface that continues from the end of one, among
those wanted or among all, and its relative parameter speed. -/
def Quilt.wider (q : Quilt) (next : Bool → Cell → Option (Cell × Float)) (tol : Float) : Option Quilt := do
  let last : Array Cell := q.cells.map fun (row : Array Cell) => row.back!
  let found : Array (Option (Cell × Float)) := last.map (next true)
  guard (found.any fun (f : Option (Cell × Float)) => f.isSome)
  let column : Array (Cell × Float) ← (last.zip found).mapM fun ((c, f) : Cell × Option (Cell × Float)) => f <|> next false c
  let near := fun (x y : Float) => decide ((x - y).abs < 1e-7 * y)
  let k := (column[0]!).2
  guard (column.all fun (x : Cell × Float) => near x.2 k && (column.filter fun (y : Cell × Float) => y.1.skin = x.1.skin).size = 1)
  -- Each new surface must continue the one below it, as the others in its row do.
  guard ((Array.range (column.size - 1)).all fun (r : Nat) =>
    let up := fun (c : Cell) => c.net.turned ⟨true, false, false⟩
    ((up (column[r]!).1).goesOn (up (column[r + 1]!).1) tol).any fun (x : Float) => near x (q.high[r + 1]! / q.high[r]!))
  return { q with cells := q.cells.mapIdx fun (r : Nat) (row : Array Cell) => row.push (column[r]!).1, wide := q.wide.push (q.wide.back! * k) }

/-- The position of a surface in the quilts. -/
structure Home where
  quilt : Nat
  row : Nat
  col : Nat
  turn : Turn
deriving Inhabited

/-- `joined l homes beside tol` joins the quilts `l` end to end as long as one continues into another, and gives the new
position of each surface that had one in them. The function `beside` gives the surfaces that have a side at a given
point. -/
def joined (l : Array Quilt) (homes : Array (Option Home)) (beside : Pt → Array Nat) (tol : Float) : Array Quilt × Array (Option Home) := Id.run do
  let mut left : Array Bool := Array.replicate l.size true
  let mut out : Array Quilt := #[]; let mut now : Array (Option Home) := Array.replicate homes.size none
  for i in [0:l.size] do
    if !left[i]! then continue
    left := left.set! i false
    let mut q := l[i]!; let mut of : Array Nat := #[i]
    let mut still := 0
    for _ in [0:5 * l.size + 5] do
      if still = 4 then break
      let a := q; let free := left
      let found : Option (Nat × Quilt) := (beside (((a.cells[0]!).back!).net.at_ 1 0.5)).findSome? fun (j : Nat) => do
        let h ← homes[j]!
        guard free[h.quilt]!
        let b ← (l[h.quilt]!).ways.findSome? fun (b : Quilt) => a.onto b tol
        return (h.quilt, b)
      match found with
      | some (k, b) => q := b; of := of.push k; left := left.set! k false; still := 0
      | none => q := q.quarter; still := still + 1
    if q.wide.size * q.high.size < 2 then continue
    for r in [0:q.high.size] do
      for c in [0:q.wide.size] do
        let x := (q.cells[r]!)[c]!; let own := of
        if (homes[x.skin]!).any fun (h : Home) => own.contains h.quilt then now := now.set! x.skin (some ⟨out.size, r, c, x.turn⟩)
    out := out.push q
  return (out, now)

/-- `quilts skins wanted tol` puts together those of the surfaces `wanted` that form one spline with others of them, and
gives where each of those surfaces is.

We extend each quilt as far as it continues all along one of its sides, while some of the surfaces it gains are not yet
in another quilt. Then we join end to end the quilts that continue into each other. -/
def quilts (skins : Array Skin) (wanted : Array Nat) (tol : Float) : Array Quilt × Array (Option Home) := Id.run do
  let mut homes : Array (Option Home) := Array.replicate skins.size none
  -- We first look at the midpoints of their sides, with the normals there, since most surfaces have no other surface
  -- continuing from them.
  let sides := (wanted.map fun (j : Nat) => Task.spawn fun _ => (Array.range 4).map fun (side : Nat) =>
    let x := borderPar side 0.5; (((skins[j]!).at_ x[0]! x[1]!, ((skins[j]!).normal x[0]! x[1]!).unit) : Pt × Pt)).map Task.get
  let boxes := Boxes.ofPlaces (sides.flatMap fun (l : Array (Pt × Pt)) => l.map (·.1))
  let beside := sides.mapIdx fun (i : Nat) (l : Array (Pt × Pt)) => l.any fun ((p, m) : Pt × Pt) =>
    (boxes.about p tol).any fun (k : Nat) => k / 4 != i && (m.cross ((sides[k / 4]!)[k % 4]!).2).len < 1e-6
  if !beside.any id then return (#[], homes)
  -- `whole` writes each surface as polynomials. Many patches may follow a surface only as closely as they can, near a
  -- fold or a tip beside its face, and then it is left as it is.
  let whole := fun (j : Nat) => (do
    -- Its neighbours are written in the degree it needs, so we keep that low.
    let s ← ((skins[j]!).patched 0 1 0 1 tol).toOption
    let off := fun (n : Nat) => (Array.range (2 * n)).map fun (i : Nat) => (i.real + 0.47) / (2 * n.real)
    guard (s.nu * s.nv = 1 || (off s.nu).all fun (u : Float) => (off s.nv).all fun (v : Float) => ((skins[j]!).at_ u v - s.at_ u v).len < 10 * tol)
    return s : Option Splined)
  -- These are computed in parallel for those surfaces, and for the rest when first needed.
  let mut nets : Array (Option (Task (Option Splined))) := Array.replicate skins.size none
  for i in [0:wanted.size] do
    let j := wanted[i]!
    if beside[i]! then nets := nets.set! j (some (Task.spawn fun _ => whole j))
  let known := nets
  let net := fun (j : Nat) => match known[j]! with | some t => t.get | none => whole j
  let others := Thunk.mk fun _ =>
    let l := (Array.range skins.size).filter fun (j : Nat) => known[j]!.isNone
    ((l, Boxes.ofPlaces (l.flatMap fun (j : Nat) => (Array.range 4).map fun (side : Nat) => (skins[j]!).border side 0.5)) : Array Nat × Boxes)
  -- `next` gives the surface continuing from the end of one, not in `own`. It looks among those wanted that have no
  -- position yet, or among all.
  let next := fun (homes : Array (Option Home)) (own : Array Nat) (fresh : Bool) (a : Cell) =>
    let place := fun (j : Nat) (t : Turn) (u v : Float) => let (x, y) := t.at_ u v; (skins[j]!).at_ x y
    let ends := #[0.5, 0.0, 1].map fun (v : Float) => ((v, place a.skin a.turn 1 v) : Float × Pt)
    let p := (ends[0]!).2
    let there := fun (l : Array Nat) (b : Boxes) => (b.about p tol).map fun (k : Nat) => l[k / 4]!
    let l := there wanted boxes
    let l := if fresh then l.filter fun (j : Nat) => homes[j]!.isNone else l ++ there others.get.1 others.get.2
    (l.filter fun (j : Nat) => !own.contains j).findSome? fun (j : Nat) => Turn.all.findSome? fun (t : Turn) =>
      if ends.all fun ((v, q) : Float × Pt) => (place j t 0 v - q).len < tol then do
        let s ← net j
        let s := s.turned t
        let k ← a.net.goesOn s tol
        return ((⟨j, t, s⟩, k) : Cell × Float)
      else none
  let mine := wanted.foldl (fun (l : Array Bool) (j : Nat) => l.set! j true) (Array.replicate skins.size false)
  let mut out : Array Quilt := #[]
  for i in [0:wanted.size] do
    let j := wanted[i]!
    if !beside[i]! || homes[j]!.isSome then continue
    let some s := net j | continue
    let mut q : Quilt := ⟨#[#[⟨j, default, s.turned default⟩]], #[1], #[1]⟩
    -- We extend the quilt from its end as far as possible, then from each other side, until it extends from none.
    let mut still := 0
    for _ in [0:5 * wanted.size + 5] do
      if still = 4 then break
      let own := q.cells.flatMap fun (row : Array Cell) => row.map (·.skin)
      match q.wider (next homes own) tol with
      | some w => q := w; still := 0
      | none => q := q.quarter; still := still + 1
    if q.wide.size * q.high.size < 2 then continue
    for r in [0:q.high.size] do
      for c in [0:q.wide.size] do
        let x := (q.cells[r]!)[c]!
        if homes[x.skin]!.isNone && mine[x.skin]! then homes := homes.set! x.skin (some ⟨out.size, r, c, x.turn⟩)
    out := out.push q
  -- Each of the rest gets a quilt of its own.
  for i in [0:wanted.size] do
    let j := wanted[i]!
    if !beside[i]! || homes[j]!.isSome then continue
    let some s := net j | continue
    homes := homes.set! j (some ⟨out.size, 0, 0, default⟩)
    out := out.push ⟨#[#[⟨j, default, s.turned default⟩]], #[1], #[1]⟩
  return joined out homes (fun (p : Pt) => (boxes.about p tol).map fun (k : Nat) => wanted[k / 4]!) tol

/-- `f.reach skins pieces` is as much of its surface as the face `f` lies on, found from the loop around it, plus a
small margin for the loop between its points. -/
def Face.reach (f : Face) (skins : Array Skin) (pieces : Array Piece) : (Float × Float) × (Float × Float) :=
  let (u, v) := reachIn pieces skins[f.skin]! (f.loops[0]!)
  ((max 0 (u.1 - 1e-3), min 1 (u.2 + 1e-3)), (max 0 (v.1 - 1e-3), min 1 (v.2 + 1e-3)))

/-- `p.parts i j a b` checks whether the piece `p` runs, in the parameters of the surface `i`, where that surface ends
and the surface `j` continues it. The two are at the positions `a` and `b` in one quilt. -/
def Piece.parts (p : Piece) (i j : Nat) (a b : Home) : Bool :=
  let on := fun (i : Nat) (a : Home) (off : Float × Float → Float) => (Array.range p.owners.size).any fun (s : Nat) =>
    p.owners[s]! = i && p.knots.all fun (k : Knot) => (off (a.turn.back k.par[2 * s]! k.par[2 * s + 1]!)).abs < 1e-4
  a.quilt = b.quilt &&
    ((a.row = b.row && a.col + 1 = b.col && on i a (1 - ·.1) && on j b (·.1)) ||
     (a.col = b.col && a.row + 1 = b.row && on i a (1 - ·.2) && on j b (·.2)))

def Piece.straight (p : Piece) (tol : Float) : Bool :=
  let a := p.knots[0]!; let b := p.knots.back!; let w := b.p - a.p
  w.len > tol && (p.knots.all fun x => let t := (x.p - a.p).dot w / w.dot w; -1e-9 ≤ t && t ≤ 1 + 1e-9 && (x.p - a.p.mix b.p t).len < tol) && p.along (fun _ => w) tol

/-- `p.lines skins tol` is the parameter lines of its surfaces along which the edge `p` runs, each with where on it the
edge begins and ends. -/
def Piece.lines (p : Piece) (skins : Array Skin) (tol : Float) : Array (Path × Float × Float) :=
  let k := p.knots
  (Array.range (2 * p.owners.size)).filterMap fun i =>
    let s := skins[p.owners[i / 2]!]!
    let c := (k[k.size / 2]!).par[i ^^^ 1]!
    let at_ := fun (t : Float) => if i % 2 = 0 then s.at_ t c else s.at_ c t
    if k.all fun x => (at_ x.par[i]! - x.p).len < tol then some (at_, k[0]!.par[i]!, k.back!.par[i]!) else none

/-- `p.plain skins tol` is the edge `p` as one polynomial, along a parameter line of one of its surfaces where that line
is a polynomial. -/
def Piece.plain (p : Piece) (skins : Array Skin) (tol : Float) : Option (Array Pt) :=
  (p.lines skins tol).foldl (init := none) fun best (f, a, b) =>
    match Path.poles (fun m => f (a + (b - a) * m)) tol, best with
    | some l, some m => some (if l.size < m.size then l else m)
    | l, m => l <|> m

/-- `p.arc skins tol` is the circle along which the edge `p` runs, if it does. Where the edge is part of a parameter
line of its surfaces, we find the circle from the whole line, since for a short arc three nearby points determine the
circle no better than they are known. -/
def Piece.arc (p : Piece) (skins : Array Skin) (tol : Float) : Option (Pt × Pt × Float) :=
  if p.knots.size < 4 then none else
    let lines := (p.lines skins tol).map fun (f, _) => (Array.range 25).map fun i => f (i.real / 24)
    (lines.push (p.knots.map (·.p))).findSome? fun l => do
      let n := l.size - 1
      let (c, z, r) ← circleOf l[0]! l[n / 3]! l[2 * n / 3]! tol
      let long := (Array.range n).foldl (init := 0) fun d i => d + (l[i + 1]! - l[i]!).len
      let tol := enough 3 long (long / r) tol
      let a := p.knots[0]!
      let z := if (z.cross (a.p - c)).dot a.way < 0 then -z else z
      let on := fun (x : Pt) => (Form.ring c z r 0).off x < tol
      guard (l.all on && p.knots.all (on ·.p) && p.along (fun x => z.cross (x - c)) tol)
      return (c, z, r)

/-- `s.lies f tol` checks whether the surface `s` lies within `tol` of the analytic surface `f`, tested at a grid of its
points. -/
def Skin.lies (s : Skin) (f : Form) (tol : Float) : Bool :=
  (Array.range 49).all fun i => f.off (s.at_ ((i / 7).real / 6) ((i % 7).real / 6)) < tol

/-- `s.plainly tol` is how the surface `s` is written out. It is an analytic surface if `s` is within `tol` of one.

Where one of its parameter lines runs round a circle, that circle is about the axis of the surface it lies on. How far
from that axis the other lines go then determines which surface it is. Straight lines give a cylinder or a cone, and
curved ones a torus or a sphere centered on the axis. -/
def Skin.plainly (s : Skin) (tol : Float) : Form :=
  if s.form matches .spline then
    let lines : Array Path := #[fun t => s.at_ t 0.5, fun t => s.at_ 0.5 t]
    let round := lines.flatMap fun f => match circleOf (f 0) (f 0.3) (f 0.7) tol with
      -- A straight line gives a cylinder if the other lines go round a circle, seen along it.
      | none => lines.filterMap fun g =>
        let z := (f 1 - f 0).unit; let flat := fun (t : Float) => g t - z.smul ((g t).dot z)
        (circleOf (flat 0) (flat 0.3) (flat 0.7) tol).map fun (c, _, r) => Form.cyl c z r
      | some (c, z, _) => lines.flatMap fun g =>
        -- We write a point of the line as its distance from the axis and its height along it.
        let turn := fun (t : Float) => let w := g t - c; let h := w.dot z; (⟨(w - z.smul h).len, h, 0⟩ : Pt)
        let a := turn 0; let d := turn 0.7
        -- The cone may continue through its apex.
        #[d.x, -d.x].map (fun x => Form.cone (c + z.smul a.y) z a.x ((x - a.x) / (d.y - a.y))) ++
        match circleOf a (turn 0.3) d tol with
        | none => #[Form.cyl c z a.x]
        | some (m, _, r) => #[Form.ball (c + z.smul m.y) r] ++ #[Form.ring (c + z.smul m.y) z m.x r]
    -- We try a cylinder before a cone that is also one.
    let round := round.filter (· matches .cyl ..) ++ round.filter fun f => !(f matches .cyl ..)
    ((#[Form.plane (s.at_ 0.5 0.5) (s.normal 0.5 0.5).unit] ++ round).find? (s.lies · tol)).getD .spline
  else s.form

/-- `p.chain size tol` is the edge `p` as polynomials that follow the curve itself, as computed between its knots. -/
def Piece.chain (p : Piece) (size tol : Float) : Array (Array Pt) :=
  fit (fun a b t =>
    let i := a.toUInt64.toNat; let j := b.toUInt64.toNat
    let k := p.knots[i]!; let l := p.knots[j]!
    if t == 0 then some k.p else if t == 1 then some l.p else
      let x := (p.on k l t).map (·.p)
      -- The point must not be a point of another curve next to it.
      if j = i + 1 then some (x.getD (cubic k l t)) else x.filter fun x => p.off x size < size * 1e-6) tol 0 (p.knots.size - 1).real

/-- A face as written. It records the faces it is made of, all on one surface, its orientation relative to that
surface's own, and its loops, each edge with whether it runs in its own direction. -/
structure Whole where
  parts : Array Face
  /-- The numbers of those faces. -/
  own : Array Nat
  form : Form
  sense : Bool
  loops : Array (Array (Nat × Bool))
  /-- How the face is swept or revolved, if it is, with the lines that generate it. -/
  drawn : Option (Drawn × Array Path)
  /-- The spline its surfaces form together, if there is more than one. -/
  knitted : Option Knitted
deriving Inhabited

/-- `n.whole tol` is the faces of `n` with adjacent ones that lie on one analytic surface merged, and the edges with
those that continue along one line or circle merged. No edge is left that only divides how the surfaces were made.

Faces on surfaces that form one spline together are merged in the same way, where that takes no more to write than they
do separately and the spline folds over nowhere they are. Past the line where it would fold, the spline passes back
through itself, and a point there is not a single point of it. -/
def Net.whole (n : Net) (tol : Float) : Array Whole × Array Piece × Array (Array (Nat × Bool)) := Id.run do
  let forms := (n.faces.map fun f => Task.spawn fun _ => Id.run do
    let s := n.skins[f.skin]!; let form := s.plainly tol
    let t := trail n.pieces (f.loops[0]!); let (u, v) := t[t.size / 3]!
    let u := max 1e-3 (min 0.999 u); let v := max 1e-3 (min 0.999 v)
    let form := form.half (s.at_ u v)
    -- The outward normal of the analytic surface may not be that of the surface.
    return (form, match form.normal (s.at_ u v) with
      | some m => (m.dot (s.normal u v) > 0) == f.out
      | none => f.out, if form matches .spline then (s.drawn tol).map (·.over n.pieces f) else none)).map Task.get
  -- For each edge we list its uses in the loops, and across all loops, the use after each.
  let mut uses : Array (Nat × Nat × Bool) := #[]
  let mut next := #[]
  for i in [0:n.faces.size] do
    for l in (n.faces[i]!).loops do
      let from_ := uses.size
      for j in [0:l.size] do
        uses := uses.push (i, (l[j]!).piece, (l[j]!).fwd); next := next.push (from_ + (j + 1) % l.size)
  let mut at_ : Array (Array Nat) := Array.replicate n.pieces.size #[]
  for i in [0:uses.size] do at_ := at_.modify (uses[i]!).2.1 (·.push i)
  -- Faces that are neither analytic nor swept become one spline where they form one, and we find the edges between them
  -- in it.
  let (quilts, homes) := quilts n.skins (Id.run do
    let mut seen := Array.replicate n.skins.size false; let mut l : Array Nat := #[]
    for i in [0:n.faces.size] do
      let j := (n.faces[i]!).skin; let (f, _, d) := forms[i]!
      if (f matches .spline) && d.isNone && !seen[j]! then seen := seen.set! j true; l := l.push j
    return l) (tol * 1e-3)
  let home := fun (i : Nat) => homes[(n.faces[i]!).skin]!
  let joints : Array (Option (Nat × Nat)) := at_.mapIdx fun (p : Nat) (l : Array Nat) => do
    guard (l.size = 2)
    let i := (uses[l[0]!]!).1; let j := (uses[l[1]!]!).1
    let a ← home i; let b ← home j
    let f := n.faces[i]!; let g := n.faces[j]!; let q := n.pieces[p]!
    guard ((f.out == a.turn.even) == (g.out == b.turn.even) && (q.parts f.skin g.skin a b || q.parts g.skin f.skin b a))
    return (i, j)
  let pairs := (at_.map fun l => Task.spawn fun _ => if l.size != 2 then none else
    let i := (uses[l[0]!]!).1; let j := (uses[l[1]!]!).1
    let (f, o, d) := forms[i]!; let (g, o', e) := forms[j]!
    -- Two faces merge if the outward normal of one is the other's and they face the same way there.
    let q := n.pieces[(uses[l[0]!]!).2.1]!; let p := (q.knots[q.knots.size / 2]!).p
    let one := match f.normal p, g.normal p with | some a, some b => (a.dot b > 0) == (o == o') | _, _ => false
    if one && (n.skins[(n.faces[j]!).skin]!).lies f (2 * tol) then some (i, j) else
    -- They also merge if they are swept the same way and smooth where they meet.
    let alike := match d, e with
      | some d, some e => d.turned == e.turned && (d.z.cross e.z).len * n.size < tol && (!d.turned || ((e.o - d.o).cross d.z).len < tol)
      | _, _ => false
    let way := fun (i : Nat) => Id.run do
      let f := n.faces[i]!; let slot := (q.owners.findIdx? (· = f.skin)).getD 0
      let x := (q.knots[q.knots.size / 2]!).par
      let m := ((n.skins[f.skin]!).normal x[2 * slot]! x[2 * slot + 1]!).unit
      return if f.out then m else -m
    if alike && (way i).dot (way j) > 0 && ((way i).cross (way j)).len < 1e-7 then some (i, j) else none).filterMap Task.get ++ joints.filterMap id
  let members := fun (group : Array Nat) => (Array.range n.faces.size).groupByKey (group[·]!)
  let row := fun (l : Array Nat) => Drawn.row (l.filterMap fun i => (forms[i]!).2.2) tol
  let group := groups n.faces.size pairs
  -- Faces that form no chain stay as they are.
  let each := members group
  let free := fun (i : Nat) => let (f, _, d) := forms[i]!; (f matches .spline) && d.isNone
  -- `knits` writes the faces of each group on one quilt as one spline, as much of it as they lie on. That spline must
  -- fold over nowhere, and have no more points than the faces take separately plus the edges between them, each counted
  -- as no fewer than the spline has across it.
  let close := tol * 1e-3
  let knits : Array (Option Knitted) := ((Array.range n.faces.size).map fun (i : Nat) => Task.spawn fun _ => (do
    let l := each.getD i #[]
    guard (free i && l.size > 1)
    let own : Array (Home × (Float × Float) × (Float × Float)) ← l.mapM fun (j : Nat) => (home j).map fun (h : Home) =>
      let (u, v) := (n.faces[j]!).reach n.skins n.pieces
      let (a, b) := h.turn.back u.1 v.1; let (c, d) := h.turn.back u.2 v.2
      (h, (min a c, max a c), (min b d, max b d))
    let q := quilts[(own[0]!).1.quilt]!
    let nets := q.cells.map fun (row : Array Cell) => row.map (·.net)
    let span := fun (wide : Array Float) (at_ : Home × (Float × Float) × (Float × Float) → Nat × Float × Float) =>
      own.foldl (init := ((1e300, -1e300) : Float × Float)) fun (lo, hi) (x : Home × (Float × Float) × (Float × Float)) =>
        let (k, a, b) := at_ x; let from_ := (wide.extract 0 k).foldl (· + ·) 0.0
        (min lo (from_ + wide[k]! * a), max hi (from_ + wide[k]! * b))
    let all := laid nets q.wide q.high (span q.wide fun x => (x.1.col, x.2.1)) (span q.high fun x => (x.1.row, x.2.2))
    guard (!all.folds)
    let one := all.knitted close
    let apart := own.foldl (init := 0) fun (m : Nat) ((h, u, v) : Home × (Float × Float) × (Float × Float)) =>
      m + ((laid #[#[(nets[h.row]!)[h.col]!]] #[1] #[1] u v).knitted close).points
    let between := (joints.filter fun (x : Option (Nat × Nat)) => x.any fun ((a, _) : Nat × Nat) => group[a]! == i).size
    guard (one.points ≤ apart + between * (min one.du one.dv + 1))
    return one : Option Knitted)).map Task.get
  let bad := ((Array.range n.faces.size).map fun i => Task.spawn fun _ =>
    group[i]! == i && (if free i then (each.getD i #[]).size > 1 && knits[i]!.isNone
      else (forms[i]!).2.2.isSome && (row (each.getD i #[])).isNone)).map Task.get
  let group := if bad.any id then groups n.faces.size (pairs.filter fun (i, _) => !bad[group[i]!]!) else group
  let each := members group
  let of := fun (i : Nat) => group[(uses[i]!).1]!
  -- A surface swept all the way round along a direction by a profile that is not an ellipse has an end where its lines
  -- begin. The edge there stays, used in both directions. Its parameters have no turns to go by, and whoever reads it
  -- would have to close it themselves.
  let seams := ((Array.range n.faces.size).map fun i => Task.spawn fun _ => (do
    guard (group[i]! = i); let d ← (forms[i]!).2.2; guard !d.turned
    let all := inRow (← row (each.getD i #[]))
    guard ((all 1 - all 0).len < tol && (ovalOf ((Array.range 41).map fun i => all (i.real / 40)) (tol * 1e-3)).isNone)
    return (d, d.flat (all 0)) : Option (Drawn × Pt))).map Task.get
  -- An edge also stays on a surface that is a spline, or on several that form one, where the spline does not continue
  -- over it because it has gone round to where it began.
  let quilted := (Array.range n.faces.size).map fun (i : Nat) => (home i).isSome && (each.getD i #[]).size > 1
  let inner := at_.mapIdx fun p l => l.size = 2 && of l[0]! = of l[1]! && (!free (of l[0]!) || joints[p]!.isSome) &&
    !(seams[of l[0]!]!).any fun ((d, o) : Drawn × Pt) => (n.pieces[p]!).knots.all fun k => (d.flat k.p - o).len < tol
  -- We go around each vertex and skip the edges that are removed.
  let after := fun (i : Nat) => Id.run do
    let mut j := next[i]!
    for _ in [0:uses.size] do
      let p := (uses[j]!).2.1
      if !inner[p]! then break
      j := next[if (at_[p]!)[0]! = j then (at_[p]!)[1]! else (at_[p]!)[0]!]!
    return j
  let mut loops : Array (Array (Array (Nat × Bool))) := Array.replicate n.faces.size #[]
  let mut seen := uses.map fun (_, p, _) => inner[p]!
  for i in [0:uses.size] do
    if seen[i]! then continue
    let mut l := #[]; let mut j := i
    for _ in [0:uses.size] do
      if seen[j]! then break
      seen := seen.set! j true; l := l.push (uses[j]!).2; j := after j
    loops := loops.modify (of i) (·.push l)
  -- Where only two edges meet at a vertex, and they lie on one line or ellipse or join smoothly, the second is merged
  -- into the first. They must be smooth in the parameters of the surfaces they lie on as well, since over a fold of
  -- one, what is smooth in space turns back there. Surfaces in one spline count as one surface, with its parameters.
  let sheet := fun (j : Nat) => (homes[j]!).elim j fun (h : Home) => n.skins.size + h.quilt
  let smooth := fun (i j c : Nat) =>
    let way := fun (i j' : Nat) => Id.run do
      let p := n.pieces[i]!
      let some slot := p.owners.findIdx? (sheet · = j') | return none
      let m := p.knots.size - 1
      let (x, y) := if p.first = c then (p.knots[0]!.par, p.knots[1]!.par) else (p.knots[m]!.par, p.knots[m - 1]!.par)
      let (u, v) := (y[2 * slot]! - x[2 * slot]!, y[2 * slot + 1]! - x[2 * slot + 1]!)
      let (u, v) := (homes[p.owners[slot]!]!).elim (u, v) fun (h : Home) =>
        let q := quilts[h.quilt]!; let (a, b) := h.turn.way u v; (a * q.wide[h.col]!, b * q.high[h.row]!)
      let k := 1 / ((u * u + v * v).sqrt + 1e-300)
      return some (u * k, v * k)
    n.pieces[i]!.owners.all fun j' => match way i (sheet j'), way j (sheet j') with
      | some (a, b), some (c, d) => !(n.skins[j']!.form matches .spline) || a * c + b * d < -0.9
      | _, _ => true
  let mut pieces := n.pieces
  let like := held * n.size
  let plain := fun (p : Piece) => p.straight like || (p.arc n.skins like).isSome || (p.oval like).isSome
  let mut parts := (Array.range pieces.size).map fun i => #[(i, false)]
  let mut ends : Array (Array Nat) := Array.replicate n.corners.size #[]
  for i in [0:pieces.size] do
    if !inner[i]! && !(at_[i]!).isEmpty then
      ends := ends.modify (pieces[i]!).first (·.push i) |>.modify (pieces[i]!).last (·.push i)
  let mut gone := Array.replicate pieces.size false
  let mut turned := gone
  let back := fun (p : Piece) => { p with knots := p.knots.reverse.map fun k => { k with way := -k.way }, first := p.last, last := p.first }
  for c in [0:ends.size] do
    let #[i, j] := ends[c]! | continue
    if i = j || (at_[i]!).size != 2 || (at_[j]!).size != 2 then continue
    let flip := (pieces[i]!).last != c; let flip' := (pieces[j]!).first != c
    let p := if flip then back pieces[i]! else pieces[i]!
    let q := if flip' then back pieces[j]! else pieces[j]!
    let a := (p.knots.back!).way; let b := (q.knots[0]!).way
    -- `endOf` finds which of the pieces merged into one is the one that ends there.
    let endOf := fun (i : Nat) => (parts[i]!.find? fun (k, _) => n.pieces[k]!.first = c || n.pieces[k]!.last = c).elim i (·.1)
    let one : Piece := { owners := #[], knots := p.knots.pop ++ q.knots, first := p.first, last := q.last }
    if !smooth (endOf i) (endOf j) c || !(plain one || (a.dot b > 0 && (a.cross b).len < 1e-7 && !plain p && !plain q)) then continue
    let turn := fun (flip : Bool) (l : Array (Nat × Bool)) => if flip then l.reverse.map fun (k, f) => (k, !f) else l
    parts := parts.set! i (turn flip parts[i]! ++ turn flip' parts[j]!)
    pieces := pieces.set! i one; gone := gone.set! j true
    if flip then turned := turned.modify i (!·)
    ends := ends.modify q.last (·.map fun k => if k = j then i else k)
  let wholes := ((Array.range n.faces.size).map fun i => Task.spawn fun _ => if group[i]! != i then none else
    let l := each.getD i #[]; let (form, sense, drawn) := forms[i]!
    -- The faces have the orientation of their spline if its parameters run round the same way as the surface's.
    let sense := if quilted[i]! then sense == ((home i).map (·.turn.even)).getD true else sense
    some (⟨l.map (n.faces[·]!), l, form, sense,
      (loops[i]!).map fun l => l.filterMap fun (p, fwd) => if gone[p]! then none else some (p, fwd != turned[p]!),
      drawn.bind fun d => (row l).map fun r => (d, r), if quilted[i]! then knits[i]! else none⟩ : Whole)).filterMap Task.get
  return (wholes, pieces, parts)

def Net.body (n : Net) : W (List Nat) := do
  let tol := n.size * 1e-8
  let (wholes, pieces, parts) := n.whole tol
  -- A curve is a line, a circle or an ellipse only to within `held`. Anything further off is another curve.
  let before := n.pieces; let close := tol * 1e-3; let like := held * n.size
  let n := { n with pieces }
  let used := wholes.flatMap fun f => f.loops.flatten.map (·.1)
  let mut marks := Array.replicate n.pieces.size false
  let mut tips := Array.replicate n.corners.size false
  -- We find what each edge runs along, since lines, circles and ellipses are not approximated by polynomials.
  for i in used do marks := marks.set! i true; tips := tips.set! (n.pieces[i]!).first true |>.set! (n.pieces[i]!).last true
  let mut vertices := #[]
  for i in [0:n.corners.size] do
    vertices := vertices.push (← if tips[i]! then do put ("VERTEX_POINT(''," ++ ref (← point n.corners[i]!) ++ ")") else pure 0)
  let drawn := marks
  let lines := (n.pieces.mapIdx fun i p => Task.spawn fun _ =>
    let straight := drawn[i]! && p.straight like
    let arc := if !drawn[i]! || straight then none else p.arc n.skins like
    let oval := if !drawn[i]! || straight || arc.isSome then none else p.oval like
    let polys := if !drawn[i]! || straight || arc.isSome || oval.isSome then #[] else
      parts[i]!.flatMap fun (k, flip) =>
        let q := before[k]!
        let l := match q.plain n.skins close with | some l => #[l] | none => q.chain n.size close
        if flip then (l.map (·.reverse)).reverse else l
    (straight, arc, oval, polys)).map Task.get
  let mut edges := Array.replicate n.pieces.size 0
  for i in [0:n.pieces.size] do
    if marks[i]! then
      let p := n.pieces[i]!
      let k := p.knots
      let k := k.modify 0 fun x => { x with p := n.corners[p.first]! }
      let k := k.modify (k.size - 1) fun x => { x with p := n.corners[p.last]! }
      let (straight, arc, oval, polys) := lines[i]!
      let c ← if straight then do
          let d ← put ("DIRECTION(''," ++ triple (k.back!.p - k[0]!.p).unit ++ ")")
          put ("LINE(''," ++ ref (← point k[0]!.p) ++ "," ++ ref (← put ("VECTOR(''," ++ ref d ++ ",1.)")) ++ ")")
        else match arc, oval with
        | some (c, z, r), _ => put ("CIRCLE(''," ++ ref (← frame c z (k[0]!.p - c).unit) ++ "," ++ dec r ++ ")")
        | none, some (e, z) => put ("ELLIPSE(''," ++ ref (← frame e.o z e.a.unit) ++ "," ++ dec e.a.len ++ "," ++ dec e.b.len ++ ")")
        -- The chain runs right up to the vertices.
        | none, none => putChain (polys.modify 0 (·.set! 0 k[0]!.p) |>.modify (polys.size - 1) fun l => l.set! (l.size - 1) k.back!.p) close
      edges := edges.set! i (← put ("EDGE_CURVE(''," ++ ref vertices[p.first]! ++ "," ++ ref vertices[p.last]! ++ "," ++ ref c ++ ",.T.)"))
  -- `begun` chooses where a loop begins. A reader finds the midpoint of its first edge on the surface, follows that
  -- edge to both its ends, and then each edge from where the last one ended. So where the surface comes back to a point
  -- immediately past the line where it wraps around, and one edge ends there at other parameters than the next starts
  -- from, the loop begins there, and neither edge is reached from the other. Otherwise it begins where the partial
  -- derivatives of the surface are least perpendicular to each other, relative to how perpendicular they are at the
  -- midpoint of the edge after it, which has to be found. There the direction in which a curve sets out is not
  -- determined.
  let begun := fun (f : Whole) (l : Array (Nat × Bool)) => Id.run do
    let uses : Array Use := f.parts.flatMap fun (g : Face) => g.loops.flatten
    -- For each edge we find the surface and its parameters where the edge starts, halfway along it, and where it ends.
    let on := l.map fun ((e, fwd) : Nat × Bool) =>
      let own := if fwd then parts[e]! else (parts[e]!).reverse
      let at_ := fun ((k, flip) : Nat × Bool) (half : Nat) =>
        let q := before[k]!; let fwd := fwd != flip; let m := q.knots.size - 1
        let (j, slot) := ((uses.find? fun (x : Use) => x.piece = k && x.fwd == fwd).map fun (x : Use) => (x.skin, x.slot)).getD (q.owners[0]!, 0)
        -- Halfway is between the two knots next to the middle.
        let x := fun (i : Nat) => (q.knots[if fwd then i else m - i]!).par
        if half = 1 then
          let a := x (m / 2); let b := x ((m + 1) / 2)
          ((j, (a[2 * slot]! + b[2 * slot]!) / 2, (a[2 * slot + 1]! + b[2 * slot + 1]!) / 2) : Nat × Float × Float)
        else
          -- We approach the end from the neighbouring knot along the edge, since a vertex may have the parameters of
          -- only one of its edges.
          let end_ := fun (i : Nat) => q.knots[if fwd == (half == 0) then i else m - i]!
          let a := end_ 1; let b := end_ 0; let s := n.skins[j]!
          let (u, v) := (#[0.5, 0.75, 0.9, 0.97] : Array Float).foldl (init := (a.par[2 * slot]!, a.par[2 * slot + 1]!)) fun ((u, v) : Float × Float) (t : Float) =>
            match q.on a b t with | some (m : Knot) => s.foot m.p u v | none => (u, v)
          let (u, v) := s.foot b.p u v
          (j, u, v)
      ((at_ own[0]! 0, at_ own[own.size / 2]! 1, at_ own.back! 2) : (Nat × Float × Float) × (Nat × Float × Float) × (Nat × Float × Float))
    let apart : Array Float := (Array.range l.size).map fun (i : Nat) =>
      let (j, u, v) := (on[(i + l.size - 1) % l.size]!).2.2; let (j', u', v') := (on[i]!).1
      if j == j' then max (u - u').abs (v - v').abs else 0.0
    let far := (List.range l.size).foldl (init := 0) fun (m i : Nat) => if apart[i]! > apart[m]! then i else m
    if f.drawn.isNone && apart[far]! > 1e-4 then return far
    let square := fun ((j, u, v) : Nat × Float × Float) => let (a, b) := (n.skins[j]!).rates u v; (a.cross b).len / (a.len * b.len + 1e-300)
    let least : Array Float := on.map fun ((a, m, _) : (Nat × Float × Float) × (Nat × Float × Float) × (Nat × Float × Float)) => square a / (square m + 1e-300)
    return (List.range l.size).foldl (init := 0) fun (m i : Nat) => if least[i]! < 0.9 * least[m]! then i else m
  -- We write the faces, and record which of them share edges.
  let mut made : Array (Nat × (Pt → Float) × Array Nat) := #[]
  -- The surfaces to be written as control points are computed in parallel.
  let sheets : Array (Task (Except String Knitted)) := wholes.map fun f => Task.spawn fun _ =>
    if f.drawn.isSome || f.knitted.isSome || !(f.form matches .spline) then throw "" else
      let a := f.parts[0]!; let (u, v) := a.reach n.skins before
      (n.skins[a.skin]!.patched u.1 u.2 v.1 v.2 close).map (·.alone close)
  for (f, sheet) in wholes.zip sheets do
    let a := f.parts[0]!; let s := n.skins[a.skin]!
    let mut bounds : List Nat := []
    for l in f.loops do
      let first := if s.form matches .spline then begun f l else 0
      let l := l.extract first l.size ++ l.extract 0 first
      let o ← Step.loop (l.toList.map fun (e, fwd) => (edges[e]!, fwd))
      bounds := bounds ++ [← put ((if f.loops.size = 1 then "FACE_OUTER_BOUND(''," else "FACE_BOUND(''," ) ++ ref o ++ ",.T.)")]
    -- A point on the axis that a revolved surface comes to within its face is a loop of its own: not every reader closes the face there
    -- without it. A whole sphere or torus has no edge, and gets any of its points.
    let corners := f.loops.flatten.flatMap fun (e, _) => let k := (n.pieces[e]!).knots; #[(k[0]!).p, (k.back!).p]
    let onAxis := match f.drawn with
      | some (d, l) => if !d.turned || l.isEmpty then #[] else
        #[l[0]! 0, l.back! 1].filter fun p => (d.flat p).x < tol && !corners.any fun q => (p - q).len < tol
      | none => #[]
    for p in if bounds.isEmpty && onAxis.isEmpty then #[s.at_ 0 0] else onAxis do
      let v ← put ("VERTEX_POINT(''," ++ ref (← point p) ++ ")")
      bounds := bounds ++ [← put ("FACE_BOUND(''," ++ ref (← put ("VERTEX_LOOP(''," ++ ref v ++ ")")) ++ ",.T.)")]
    let surface ← if let some (d, l) := f.drawn then do
        -- We write a whole ellipse when it is swept along a direction, but when revolved about an axis only if it is
        -- clear of the axis. Otherwise the surface would pass each point twice.
        let c ← writeLine l close fun e => !d.turned || (d.flat e.o).x > e.a.len + tol
        let z ← put ("DIRECTION(''," ++ triple d.z ++ ")")
        if d.turned then put ("SURFACE_OF_REVOLUTION(''," ++ ref c ++ "," ++ ref (← put ("AXIS1_PLACEMENT(''," ++ ref (← point d.o) ++ "," ++ ref z ++ ")")) ++ ")")
        else put ("SURFACE_OF_LINEAR_EXTRUSION(''," ++ ref c ++ "," ++ ref (← put ("VECTOR(''," ++ ref z ++ ",1.)")) ++ ")")
      else match f.form with
      | .spline => (match f.knitted with
        | some k => k.put
        | none => do (← sheet.get.mapError Refusal.ofWhy).put)
      | .plane o z => put ("PLANE(''," ++ ref (← frame o z) ++ ")")
      | .cyl o z r => put ("CYLINDRICAL_SURFACE(''," ++ ref (← frame o z) ++ "," ++ dec r ++ ")")
      | .cone o z r k =>
        let (o, z, k) := if k < 0 then (o, -z, -k) else (o, z, k)
        put ("CONICAL_SURFACE(''," ++ ref (← frame o z) ++ "," ++ dec r ++ "," ++ dec k.atan ++ ")")
      | .ball o r =>
        let (z, x) := poles o (f.loops.flatten.flatMap fun (e, _) => (n.pieces[e]!).knots.map (·.p))
        let way := fun ((x, y, z) : Int × Int × Int) => (⟨Float.ofInt x, Float.ofInt y, Float.ofInt z⟩ : Pt).unit
        put ("SPHERICAL_SURFACE(''," ++ ref (← frame o (way z) (way x)) ++ "," ++ dec r ++ ")")
      | .ring o z R r =>
        let sizes := ref (← frame o z) ++ "," ++ dec R.abs ++ "," ++ dec r
        -- A torus that passes through itself on its axis is its outer part, or its inner part with its center past the
        -- axis.
        if R > r then put ("TOROIDAL_SURFACE(''," ++ sizes ++ ")")
        else put ("DEGENERATE_TOROIDAL_SURFACE(''," ++ sizes ++ "," ++ (if R < 0 then ".F." else ".T.") ++ ")")
    let e ← put ("ADVANCED_FACE(''," ++ refs bounds ++ "," ++ ref surface ++ "," ++ tf (match f.drawn with | some (d, _) => d.like == f.sense | none => f.sense) ++ ")")
    let old := { n with pieces := before }
    made := made.push (e, fun c => f.parts.foldl (fun v g => v + old.third g c) 0, f.loops.flatten.map (·.1))
  let stands := (Array.range edges.size).toList.filterMap fun (e : Nat) => if !marks[e]! then none else
    some (edges[e]!, parts[e]!.toList.map fun ((k, back) : Nat × Bool) =>
      let q := before[k]!; let m := (q.knots[q.knots.size / 2]!).p
      (k, back, (⟨floatRat m.x, floatRat m.y, floatRat m.z⟩ : V3 Rat)))
  let uses := n.faces.toList.zipIdx.flatMap fun ((f, i) : Face × Nat) => f.loops.toList.flatMap fun l => l.toList.map fun x => (x.piece, i, x.fwd)
  let faces := made.toList.zipWith (fun (m : Nat × (Pt → Float) × Array Nat) (f : Whole) => (m.1, f.own.toList)) wholes.toList
  modify fun s => { s with book.sewn := some { faces, edges := stands, uses } }
  -- We group the faces that share an edge.
  let mut first := Array.replicate n.pieces.size made.size
  let mut pairs := #[]
  for i in [0:made.size] do
    for p in (made[i]!).2.2 do
      if first[p]! < made.size then pairs := pairs.push (first[p]!, i) else first := first.set! p i
  let group := groups made.size pairs
  let each := (Array.range made.size).groupByKey (group[·]!)
  let mut solids : Array (Nat × Float) := #[]
  let mut hollows : Array (Nat × Float) := #[]
  for g in [0:made.size] do
    let own := each.getD g #[]
    if own.isEmpty then continue
    -- We integrate about a point on the shell, since from far away a thin part would be lost.
    let a := (wholes[own[0]!]!).parts[0]!
    let c := (n.skins[a.skin]!).at_ 0.5 0.5
    let v := (own.map fun i => Task.spawn fun _ => (made[i]!).2.1 c).foldl (fun s t => s + t.get) 0
    let sh ← put ("CLOSED_SHELL(''," ++ refs (own.toList.map fun i => (made[i]!).1) ++ ")")
    if v > 0 then solids := solids.push (sh, v) else hollows := hollows.push (sh, v)
  if solids.isEmpty then throw "a shell inside out"
  if hollows.size > 0 && solids.size > 1 then refuse .unsupported "hollows among more solids than one"
  if hollows.isEmpty then solids.toList.mapM fun (s, _) => put ("MANIFOLD_SOLID_BREP(''," ++ ref s ++ ")")
  else
    let l ← hollows.mapM fun (h, _) => put ("ORIENTED_CLOSED_SHELL('',*," ++ ref h ++ ",.T.)")
    return [← put ("BREP_WITH_VOIDS(''," ++ ref (solids[0]!).1 ++ "," ++ refs l.toList ++ ")")]

def Shape.step (s : Shape) (name : String) : Except String String := do
  (Step.wrap name (← s.net).body).mapError (·.why)

/-! ### Primitive solids -/

/-- A coordinate frame, given by its origin and its three axes. -/
structure Frame where
  o : Pt := ⟨0, 0, 0⟩
  x : Pt := ⟨1, 0, 0⟩
  y : Pt := ⟨0, 1, 0⟩
  z : Pt := ⟨0, 0, 1⟩
deriving Inhabited
namespace Frame
@[inline] def at_ (f : Frame) (a b c : Float) : Pt := f.o + f.x.smul a + f.y.smul b + f.z.smul c
@[inline] def put (f : Frame) (p : Pt) : Pt := f.at_ p.x p.y p.z
def way (f : Frame) (p : Pt) : Pt := f.x.smul p.x + f.y.smul p.y + f.z.smul p.z
@[inline] def back (f : Frame) (p : Pt) : Pt := let d := p - f.o; ⟨d.dot f.x, d.dot f.y, d.dot f.z⟩
def unway (f : Frame) (d : Pt) : Pt := ⟨d.dot f.x, d.dot f.y, d.dot f.z⟩
/-- `Frame.along o z` is a frame about the axis from `o` along `z`. Its first axis points in no particular direction,
since otherwise whatever starts there would lie on some plane of symmetry. -/
def along (o z : Pt) : Frame :=
  let z := z.unit; let a := z.across; let b := z.cross a
  let x := a.smul 0.7390851 + b.smul (1 - 0.7390851 * 0.7390851).sqrt
  ⟨o, x, z.cross x, z⟩
end Frame

/-- A flat rectangular surface centered at `o`, with half-sides `u` and `w`. -/
def flat (o u w : Pt) : Skin := ⟨fun s t => o + u.smul (2 * s - 1) + w.smul (2 * t - 1), .plane o (u.cross w).unit⟩

def halfSpace (o out : Pt) (reach : Float) : Shape :=
  let n := out.unit; let x := n.across; let y := n.cross x
  ⟨#[flat o (x.smul reach) (y.smul reach)], fun p => (p - o).dot n, false⟩

/-- `boxIn f lo hi` is the box with corners `lo` and `hi` in the frame `f`. -/
def boxIn (f : Frame) (lo hi : Pt) : Shape :=
  let m := (lo + hi).smul 0.5; let h := (hi - lo).smul 0.5
  let face := fun (a b c : Pt) (ha hb hc s : Float) => flat (f.put m + a.smul (s * ha)) (b.smul hb) (c.smul hc)
  ⟨#[face f.x f.y f.z h.x h.y h.z 1, face f.x f.y f.z h.x h.y h.z (-1), face f.y f.z f.x h.y h.z h.x 1,
     face f.y f.z f.x h.y h.z h.x (-1), face f.z f.x f.y h.z h.x h.y 1, face f.z f.x f.y h.z h.x h.y (-1)],
   fun p => let d := f.back p - m; max (d.x.abs - h.x) (max (d.y.abs - h.y) (d.z.abs - h.z)), false⟩

def box (lo hi : Pt) : Shape := boxIn {} lo hi

/-- A segment of a profile in the half-plane `(r, z)` that is revolved. It is a straight segment between two points, or
an arc about a center. Each segment gives one surface per half turn. -/
inductive Turned where
  | line (a b : Float × Float)
  /-- An arc of radius `r` about `c`, from the angle `t0` to the angle `t1`. -/
  | arc (c : Float × Float) (r t0 t1 : Float)
deriving Inhabited

/-- `Turned.over f a b g` is the surface the segment `g` sweeps out from the angle `a` to the angle `b`. -/
def Turned.over (f : Frame) (a b : Float) (g : Turned) : Skin :=
  let spin := fun (r z u : Float) => let t := a + (b - a) * u; f.at_ (r * t.cos) (r * t.sin) z
  match g with
  | .line (r0, z0) (r1, z1) =>
    let form : Form := if z0 == z1 then .plane (f.at_ 0 0 z0) f.z
      else if r0 == r1 then .cyl f.o f.z r0 else .cone (f.at_ 0 0 z0) f.z r0 ((r1 - r0) / (z1 - z0))
    ⟨fun u v => spin (r0 + (r1 - r0) * v) (z0 + (z1 - z0) * v) u, form⟩
  | .arc (c, d) r t0 t1 =>
    let form : Form := if c == 0 then .ball (f.at_ 0 0 d) r else .ring (f.at_ 0 0 d) f.z c r
    ⟨fun u v => let t := t0 + (t1 - t0) * v; spin (c + r * t.cos) (d + r * t.sin) u, form⟩
def Turned.skins (f : Frame) (g : Turned) : Array Skin := #[g.over f 0 pi, g.over f pi (2 * pi)]

/-- `rod a b r` is the cylinder of radius `r` about the axis from `a` to `b`. -/
def rod (a b : Pt) (r : Float) : Shape :=
  let f := Frame.along a (b - a); let h := (b - a).len
  ⟨#[Turned.line (0, 0) (r, 0), .line (r, 0) (r, h), .line (r, h) (0, h)].flatMap (·.skins f),
   fun p => let q := f.back p; max ((q.x * q.x + q.y * q.y).sqrt - r) (max (-q.z) (q.z - h)), false⟩

def ball (o : Pt) (r : Float) : Shape :=
  ⟨(Turned.arc (0, 0) r (-pi / 2) (pi / 2)).skins { o }, fun p => (p - o).len - r, false⟩


/-! ### Curves and surfaces made from them -/

def line (a b : Pt) : Path := fun t => a.mix b t

/-- The Bézier curve with these control points. -/
def bez (l : Array Pt) : Path := fun t => Id.run do
  let mut l := l
  for _ in [1:l.size] do
    l := (Array.range (l.size - 1)).map fun i => (l[i]!).mix l[i + 1]! t
  return l[0]!

/-- `spline d knots l k` is the spline of degree `d` on its knots, using the polynomial of span `k`. It is therefore one
polynomial on each interval between two knots, and beyond. -/
def spline (d : Nat) (knots : Array Float) (l : Array Pt) (k : Nat) : Path := fun t => polar d knots l k (Array.replicate d t)

/-- The Bézier control points of a span of a spline. Each is the blossom of the spline at some copies of one end of the
span and the rest at the other. -/
def spanPoints (d : Nat) (knots : Array Float) (l : Array Pt) (k : Nat) : Array Pt :=
  -- The copies of the end of the span come first.
  (Array.range (d + 1)).map fun (m : Nat) => polar d knots l k (ofTwo d (d - m) knots[k + 1]! knots[k]!)

/-- A span over `0` to `1`, as the coefficients of each power. These are the differences of its control points, times
binomial coefficients. -/
def spanPowers (d : Nat) (knots : Array Float) (l : Array Pt) (k : Nat) : FloatArray := Id.run do
  let mut c := spanPoints d knots l k
  let mut out : Array Pt := #[]
  let mut ways := 1.0
  for m in [0:d + 1] do
    out := out.push ((c[0]!).smul ways)
    c := (Array.range (c.size - 1)).map fun i => c[i + 1]! - c[i]!
    ways := ways * (d - m).real / (m + 1).real
  return floats out

/-- A grid of Bézier control points, row by row, each multiplied by its binomial coefficient. -/
def waysNet (c : Array (Array Pt)) : FloatArray := Id.run do
  let d := c.size - 1; let e := c[0]!.size - 1
  let mut out := FloatArray.empty
  let mut a := 1.0
  for i in [0:d + 1] do
    let mut b := a
    for j in [0:e + 1] do
      let p := (c[i]!)[j]!
      out := ((out.push (b * p.x)).push (b * p.y)).push (b * p.z)
      b := b * (e - j).real / (j + 1).real
    a := a * (d - i).real / (i + 1).real
  return out

/-- The rest of the sum of a Bézier surface at two parameters. The arguments are how many rows remain and how many
points of this row, the index `k` of the next point, the sum of the rows before, and the sum of this row so far. Each
sum has the form `(… (p₀ t' + p₁ t) t' + p₂ t²) …`, with `t'` = 1 - `t`. We keep everything in separate floats, since
this is where most of the time goes. -/
def waysSum (c : FloatArray) (e : Nat) (u u' v v' : Float) (i j k : Nat) (sx sy sz s x y z w : Float) : Pt :=
  match i, j with
  | i, j + 1 =>
    let w := w * v
    waysSum c e u u' v v' i j (k + 3) sx sy sz s (x * v' + w * c.get! k) (y * v' + w * c.get! (k + 1)) (z * v' + w * c.get! (k + 2)) w
  | 0, 0 => ⟨sx * u' + s * x, sy * u' + s * y, sz * u' + s * z⟩
  | i + 1, 0 =>
    waysSum c e u u' v v' i e (k + 3) (sx * u' + s * x) (sy * u' + s * y) (sz * u' + s * z) (s * u) (c.get! k) (c.get! (k + 1)) (c.get! (k + 2)) 1
termination_by (i, j)

/-- The surface with these Bézier control points. -/
def bezier (c : Array (Array Pt)) : Skin :=
  let l := waysNet c
  ⟨at_ l (c.size - 1) (c[0]!.size - 1), .spline⟩
where at_ (c : FloatArray) (d e : Nat) (u v : Float) : Pt :=
  waysSum c e u (1 - u) v (1 - v) d e 3 0 0 0 1 (c.get! 0) (c.get! 1) (c.get! 2) 1

def powersFrom (c : FloatArray) (t x y z : Float) : Nat → Pt
  | 0 => ⟨x, y, z⟩
  | i + 1 => powersFrom c t (x * t + c.get! (3 * i)) (y * t + c.get! (3 * i + 1)) (z * t + c.get! (3 * i + 2)) i
def powers (c : FloatArray) (t : Float) : Pt := powersFrom c t 0 0 0 (c.size / 3)


/-- The non-empty spans of a spline, each over `0` to `1`. -/
def spans (d : Nat) (knots : Array Float) (l : Array Pt) : Array Path :=
  let all := ((Array.range l.size).filter fun k => k ≥ d && knots[k + 1]! > knots[k]!).map (spanPowers d knots l)
  all.map powers

/-- A closed uniform spline through its points, all the way round. -/
def closedSpans (d : Nat) (l : Array Pt) : Array Path :=
  let n := l.size
  let m := l ++ l.extract 0 d
  let m := if m.size < n + d then m ++ l.extract 0 (n + d - m.size) else m
  let knots := (Array.range (n + 2 * d + 1)).map fun i => i.real
  let all := (Array.range n).map fun i => spanPowers d knots m (i + d)
  all.map powers

/-- `f.rate t` is the derivative of the curve `f` at `t`. -/
def Path.rate (f : Path) (t : Float) : Pt :=
  let h := 1e-3
  ((f (t + h) - f (t - h)).smul 8 - (f (t + 2 * h) - f (t - 2 * h))).smul (1 / (12 * h))
/-- The direction to the right of a curve, looking against `z`. For a curve that goes round `z`, it points outward. -/
def Path.out (f : Path) (z : Pt := ⟨0, 0, 1⟩) : Path := fun t => ((f.rate t).cross z).unit
/-- `f.beside d z` is the curve `f` offset by `d` to its right. -/
def Path.beside (f : Path) (d : Float) (z : Pt := ⟨0, 0, 1⟩) : Path := fun t => f t + (f.out z t).smul d

/-- The straight lines between two curves, at equal parameters on each. -/
def ruled (a b : Path) (form : Form := .spline) : Skin := ⟨fun u v => (a u).mix (b u) v, form⟩

/-- `lid c l` is the flat face bounded by the closed sequence of curves `l`, all of it visible from `c`, as one piece
per curve. -/
def lid (c : Pt) (l : Array Path) : Array Skin :=
  let n := Id.run do
    let mut n : Pt := ⟨0, 0, 0⟩
    for f in l do for i in [0:8] do
      n := n + (f (i.real / 8) - c).cross (f ((i + 1).real / 8) - c)
    return n.unit
  l.map fun f => ruled (fun _ => c) f (.plane c n)

/-- `carried f sec middle` is the section `sec` swept along a path, with flat ends. The function `f` gives the frame
along each part of the path, each continuing from the last, and the section is given as curves in the coordinates of
that frame. -/
def carried (f : Array (Float → Frame)) (sec : Array Path) (middle : Pt := ⟨0, 0, 0⟩) : Shape :=
  let walls := f.flatMap fun f => sec.map fun g => (⟨fun u v => (f v).put (g u), .spline⟩ : Skin)
  let end_ := fun (p : Frame) => lid (p.put middle) (sec.map fun g u => p.put (g u))
  ⟨walls ++ end_ (f[0]! 0) ++ end_ (f.back! 1), fun _ => 1, true⟩

/-- The curves of a polygon, and of a circle split into `n` parts. -/
def sides (l : Array Pt) : Array Path := l.mapIdx fun i p => line p l[(i + 1) % l.size]!
def round (r : Float) (n : Nat := 2) (c : Pt := ⟨0, 0, 0⟩) : Array Path :=
  (Array.range n).map fun i t => let a := 2 * pi * (i.real + t) / n.real; c + ⟨r * a.cos, r * a.sin, 0⟩

/-- `under top z` is what lies under a surface over a rectangle, down to the height `z`, in pieces. The pieces are split
as the surface is in each direction, and include the floor. -/
def under (top : Array (Array Skin)) (z : Float) : Array Skin := Id.run do
  let down := fun (p : Pt) => (⟨p.x, p.y, z⟩ : Pt)
  let nu := top.size
  let mut out := #[]
  for i in [0:nu] do
    let row := top[i]!
    for j in [0:row.size] do
      let s := row[j]!
      let o := s.at_ 0.5 0.5
      out := out.push s |>.push ⟨fun u v => down (s.at_ u v), .plane (down o) ⟨0, 0, 1⟩⟩
      let wall := fun (f : Path) =>
        let a := f 0; let d := f 1 - a
        ruled (fun t => down (f t)) f (.plane (down a) (Pt.unit ⟨d.y, -d.x, 0⟩))
      if i = 0 then out := out.push (wall (s.at_ 0 ·))
      if i + 1 = nu then out := out.push (wall (s.at_ 1 ·))
      if j = 0 then out := out.push (wall (s.at_ · 0))
      if j + 1 = row.size then out := out.push (wall (s.at_ · 1))
  return out

/-- The patches of a spline surface in two parameters, one row of them per span of the first. -/
def splineNet (d e : Nat) (us vs : Array Float) (net : Array (Array Pt)) : Array (Array Skin) :=
  let spans := fun (d : Nat) (k : Array Float) (n : Nat) => (Array.range n).filter fun i => i ≥ d && k[i + 1]! > k[i]!
  let rows := (Array.range net[0]!.size).map fun j => net.map fun row => row[j]!
  let all := (spans d us net.size).map fun i =>
    let l := rows.map fun col => spanPoints d us col i
    (spans e vs net[0]!.size).map fun j => (Array.range (d + 1)).map fun m => spanPoints e vs (l.map fun c => c[m]!) j
  all.map fun row => row.map bezier

def clamped (d : Nat) : Array Float := Array.replicate (d + 1) 0 ++ Array.replicate (d + 1) 1
end LeanKernel.Net
