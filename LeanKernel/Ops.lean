/-
What a user of the kernel builds with.
-/
import LeanKernel.Measure
namespace LeanKernel

instance : OfScientific Surd := ⟨fun m s e => Surd.ofRat (OfScientific.ofScientific m s e)⟩

def ratio (a b : Int) : Surd := Surd.ofRat ((a : Rat) / (b : Rat))
/-- The root of a whole number. -/
def root (n : Nat) : Surd := Surd.sqrtRat n

def up (x : Surd) : Rat := (Iv.ofSurd x).hi

namespace Solid

/-- The points with `n · x ≤ d`. -/
def halfSpace (n : P3) (d : Surd) : Solid := prim [(.plane n d, false)] none

/-- The block between two corners. -/
def block (lo hi : P3) : Solid :=
  prim [(.plane (vec 1 0 0) hi.x, false), (.plane (vec 0 1 0) hi.y, false), (.plane (vec 0 0 1) hi.z, false),
    (.plane (vec (-1) 0 0) (-lo.x), false), (.plane (vec 0 (-1) 0) (-lo.y), false),
    (.plane (vec 0 0 (-1)) (-lo.z), false)] (some ((Box.point lo).join (Box.point hi)))

/-- A box about the rounds of radius `r` square to `a` from `p` to `q`. -/
def tubeBox (p q a : P3) (r : Surd) : Box :=
  let b := (Box.point p).join (Box.point q)
  let reach := fun (x : Surd) => Iv.up (up r * Iv.sqrtHi (max 0 (up (1 - x * x / a.dot a))))
  -- (Nothing along an axis the rounds are square to, so that flush ends stay flush.)
  let reach := fun (x : Surd) => if (1 - x * x / a.dot a).isZero then 0 else reach x
  let (x, y, z) := (reach a.x, reach a.y, reach a.z)
  ⟨(b.lo.1 - x, b.lo.2.1 - y, b.lo.2.2 - z), (b.hi.1 + x, b.hi.2.1 + y, b.hi.2.2 + z)⟩

def ball (c : P3) (r : Surd) : Solid :=
  prim [(.sphere c (r * r), false)] (some ((Box.point c).grow (up r)))

/-- A cylinder from `p` to `q`. -/
def cylinder (p q : P3) (r : Surd) : Solid :=
  let a := q - p
  prim [(.cyl p a (r * r), false), (.plane a (a.dot q), false), (.plane (-a) (-(a.dot p)), false)]
    (some (tubeBox p q a r))

/-- A cone from `p`, of radius `r`, to `q`, of radius `s` less than `r`. -/
def frustum (p q : P3) (r s : Surd) : Solid :=
  let a := q - p
  let tip := p + a.smul (r / (r - s))
  prim [(.cone tip (-a) ((r - s) * (r - s) / a.dot a), false), (.plane a (a.dot q), false),
    (.plane (-a) (-(a.dot p)), false)]
    (some (tubeBox p q a r))

def ring (c a : P3) (R r : Surd) : Solid :=
  prim [(.torus c a R r, false)] (some ((Box.point c).grow (up (R + r))))

def unions : List Solid → Solid
  | [] => prim [(.plane (vec 0 0 1) 0, false), (.plane (vec 0 0 (-1)) (-1), false)] none
  | [a] => a
  | a :: rest => a ∪ unions rest

def cuts (a : Solid) (l : List Solid) : Solid := l.foldl (· \ ·) a

/-! ### Flat outlines -/

abbrev P2 := Surd × Surd

/-- Twice the area to the left of `a b` up to `c`. -/
def left (a b c : P2) : Int := ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)).sign

def sides {α : Type} (l : List α) : List (α × α) := l.zip (l.drop 1 ++ l.take 1)

/-- A counter-clockwise outline in convex parts: the whole where it is one, else an ear at a
time. -/
def convexParts : Nat → List P2 → List (List P2)
  | 0, _ => []
  | fuel + 1, l =>
    if l.length < 3 then []
    else if (sides l).all fun (a, b) => l.all fun c => left a b c ≥ 0 then [l]
    else
      let turned := (List.range l.length).map fun k => l.drop k ++ l.take k
      let ear := turned.findSome? fun
        | a :: b :: c :: rest =>
          if left a b c > 0 && rest.all fun p =>
            !(left a b p ≥ 0 && left b c p ≥ 0 && left c a p ≥ 0) then some ([a, b, c], a :: c :: rest) else none
        | _ => none
      match ear with
      | some (t, rest) => t :: convexParts fuel rest
      | none => []

def ccw (l : List P2) : List P2 :=
  let twice := (sides l).foldl (fun acc (a, b) => acc + (a.1 * b.2 - a.2 * b.1)) (0 : Surd)
  if twice.sign < 0 then l.reverse else l

/-- An outline in the plane `z = lo`, drawn up to `z = hi`. -/
def extrude (outline : List P2) (lo hi : Surd) : Solid :=
  unions ((convexParts outline.length (ccw outline)).map fun part =>
    let walls := (sides part).map fun (a, b) =>
      let n := vec (b.2 - a.2) (a.1 - b.1) 0
      (Surf.plane n (n.dot (vec a.1 a.2 0)), false)
    let boxes := part.map fun p => (Box.point (vec p.1 p.2 lo)).join (Box.point (vec p.1 p.2 hi))
    prim (walls ++ [(.plane (vec 0 0 1) hi, false), (.plane (vec 0 0 (-1)) (-lo), false)])
      (match boxes with | b :: rest => some (rest.foldl Box.join b) | [] => none))

/-- An outline of points `(ρ, z)`, `ρ ≥ 0`, turned whole about the z axis. -/
def revolve (outline : List P2) : Solid :=
  let z := vec 0 0 1
  unions ((convexParts outline.length (ccw outline)).map fun part =>
    let walls := (sides part).filterMap fun (a, b) =>
      -- Within: to the left of the side, `α ρ + β z ≤ γ`.
      let α := b.2 - a.2
      let β := a.1 - b.1
      let γ := α * a.1 + β * a.2
      if α.isZero then some (Surf.plane (vec 0 0 β) γ, false)
      else if β.isZero then
        if a.1.isZero then none else some (Surf.cyl (vec 0 0 0) z (a.1 * a.1), α.sign < 0)
      else
        -- (Its apex, and the way its `ρ = (γ - β z) / α` opens.)
        let k := β / α
        some (Surf.cone (vec 0 0 (γ / β)) (vec 0 0 (-k)) (k * k), α.sign < 0)
    let boxes := part.map fun p => (Box.point (vec p.1 p.1 p.2)).join (Box.point (vec (-p.1) (-p.1) p.2))
    prim walls (match boxes with | b :: rest => some (rest.foldl Box.join b) | [] => none))

/-- The part of a solid from `+x` round to the angle of the given cosine and sine, half a turn
at most. -/
def sector (s : Solid) (cos sin : Surd) : Solid :=
  s ∩ prim [(.plane (vec 0 (-1) 0) 0, false), (.plane (vec (-sin) cos 0) 0, false)] none

/-! ### Chamfers, from the solid's own edges -/

/-- A straight edge between two flat faces: its ends, and for each face the way into it square
to the edge, of length one. -/
def flatEdges (b : Brep) : Res (List (P3 × P3 × P3 × P3)) := b.edges.mapM fun e => do
  match e.uses, e.curve, e.ends with
  | [u, v], .line _ way, some (s, t) =>
    let into := fun (u : Use) => do
      let some (.plane n _) := b.surfs[u.surf]? | throw "a chamfer by a face that is not flat"
      let n := if u.out then n else -n
      let w := n.cross (if u.fwd then way else -way)
      return w.smul (← rootOf "an edge's length" (w.dot w)).inv
    return (e.curve.point s, e.curve.point t, ← into u, ← into v)
  | _, _, _ => throw "a chamfer of an edge that is not straight, between two faces"

/-- Every edge of a convex flat-faced solid cut back by `d` along both its faces. Where
`corners`, each corner is cut flat too, through the points `d` from both edges on its faces. -/
def chamferAll (s : Solid) (d : Surd) (corners : Bool) : Res Solid := do
  let b ← Brep.make s
  let edges ← flatEdges b
  let cut := fun (p q r inside : P3) =>
    let n := (q - p).cross (r - p)
    let n := if (n.dot (inside - p)).sign > 0 then -n else n
    halfSpace n (n.dot p)
  let bevels := edges.map fun (p, q, i, j) =>
    cut (p + i.smul d) (q + i.smul d) (p + j.smul d) (p + (i + j).smul (2 * d))
  let s' := bevels.foldl (· ∩ ·) s
  if !corners then return s'
  let points := (edges.flatMap fun (p, q, _, _) => [p, q]).foldl
    (fun acc p => if acc.contains p then acc else p :: acc) ([] : List P3)
  points.foldlM (init := s') fun s' p => do
    -- The edges at the corner, each with its way out and its faces' ways in.
    let at_ := edges.filterMap fun (a, b, i, j) =>
      if a = p then some (b - a, i, j) else if b = p then some (a - b, i, j) else none
    -- On a face with edges along `v` and `w`, in by `i` and `j`: the point `d` from both.
    let marks := (Brep.pairs at_).filterMap fun ((v, i, i'), (w, j, j')) =>
      let n := v.cross w
      let pick := fun (a b : P3) => if (n.dot a).isZero then some a else if (n.dot b).isZero then some b else none
      match pick i i', pick j j' with
      | some i, some j =>
        -- p + x v + y w, where (x v + y w) · i = d and · j = d; v · i = 0 = w · j.
        some (p + v.smul (d / v.dot j) + w.smul (d / w.dot i))
      | _, _ => none
    match marks with
    | a :: b :: c :: rest =>
      let n := (b - a).cross (c - a)
      if !(rest.all fun q => (n.dot (q - a)).isZero) then throw "a corner with no one plane to cut it"
      let into := at_.foldl (fun acc (v, _, _) => acc + v) (vec 0 0 0)
      return s' ∩ cut a b c (a + into)
    | _ => throw "a corner of fewer than three faces"

end Solid
end LeanKernel
