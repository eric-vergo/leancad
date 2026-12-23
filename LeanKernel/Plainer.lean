import LeanKernel.Ops

/-!
# Spline surfaces that are analytic surfaces

In this file we recognize spline surfaces that are analytic surfaces, exactly, from their control points, weights and
knots alone.

An analytic surface contains a spline surface where its polynomial, composed with the spline's two parameters,
vanishes. That composition is a polynomial of known degree in each parameter, so it is enough that it vanishes at one
more point than that degree in each direction, on each span. All the quadrics that contain the surface are then the
solutions of a linear system. If there is only one, and it is a quadric of revolution, it is a surface that the kernel
has.

## Main definitions

* `LeanKernel.Spline`: a rational spline surface.
* `LeanKernel.relation`: the one linear relation among some rows, if there is exactly one.
* `LeanKernel.quadricOf`: a quadric of revolution from its coefficients.
* `LeanKernel.Spline.surf`: the analytic surface that a spline surface lies on.

## Tags

NURBS, spline surface, quadric, torus, de Boor's algorithm
-/

namespace LeanKernel

/-- A rational spline surface, given by its degrees, its knots, and each control point with its weight, one row per
index of the first parameter. -/
structure Spline where
  d : Nat
  e : Nat
  us : Array Rat
  vs : Array Rat
  net : Array (Array (P3 × Surd))

/-- `lifted (p, w)` is the control point `p` times its weight `w`, followed by the weight. -/
def lifted : P3 × Surd → List Surd | (p, w) => [w * p.x, w * p.y, w * p.z, w]

/-- `mixed d ks k t pole` is a spline on its span `k` at parameter `t`, by repeated pairwise blending of its control
points. This is de Boor's algorithm. -/
def mixed (d : Nat) (ks : Array Rat) (k : Nat) (t : Rat) (pole : Nat → List Surd) : List Surd :=
  let own := (Array.range (d + 1)).map fun j => pole (k - d + j)
  let last := (List.range d).foldl (init := own) fun l r => (Array.range (d - r)).map fun j =>
    let i := k - d + r + 1 + j
    let a := (t - ks[i]!) / (ks[i + d - r]! - ks[i]!)
    List.zipWith (fun x y => Surd.ofRat (1 - a) * x + Surd.ofRat a * y) (l[j]!) (l[j + 1]!)
  last[0]!

namespace Spline

def poles (s : Spline) : List (P3 × Surd) := s.net.toList.flatMap (·.toList)

/-- `s.at_ x` is the point of `s` given by a span and a parameter in each direction, times its weight, followed by the
weight. -/
def at_ (s : Spline) : (Nat × Rat) × (Nat × Rat) → List Surd
  | ((k, u), (l, v)) => mixed s.d s.us k u fun i => mixed s.e s.vs l v fun j => lifted ((s.net[i]!)[j]!)

def place (s : Spline) (x : (Nat × Rat) × (Nat × Rat)) : P3 := match s.at_ x with
  | [x, y, z, w] => (vec x y z).smul w.inv
  | _ => vec 0 0 0

/-- `s.grid m` gives enough points for a polynomial of `m` times the surface's degrees. If such a polynomial vanishes at
all of them, it vanishes identically. -/
def grid (s : Spline) (m : Nat) : List ((Nat × Rat) × (Nat × Rat)) :=
  let along := fun (d n : Nat) (ks : Array Rat) =>
    ((List.range n).filter fun k => d ≤ k && ks[k]! < ks[k + 1]!).flatMap fun k =>
      (List.range (m * d + 1)).map fun (i : Nat) => (k, ks[k]! + (ks[k + 1]! - ks[k]!) * mkRat (i : Int) (m * d))
  let across := along s.e (s.net[0]!).size s.vs
  (along s.d s.net.size s.us).flatMap fun x => across.map fun y => (x, y)

end Spline

/-- `relation n l row` gives the `n` coefficients, up to scale, whose weighted sum with each of the rows `row x` of `n`
numbers is zero. It is `none` if there are none, or more than one such. -/
def relation {α : Type} (n : Nat) (l : List α) (row : α → List Surd) : Option (List Surd) :=
  let less := fun (x y : List Surd) (p : Nat) =>
    let k := x.getD p 0
    if k.isZero then x else List.zipWith (fun a b => a - k * b) x y
  -- Each row kept is 1 at a position of its own, where all the others are zero.
  let kept := l.foldl (init := ([] : List (Nat × List Surd))) fun kept x =>
    if kept.length = n then kept else
      let r := kept.foldl (fun r (p, b) => less r b p) (row x)
      match r.findIdx? (!·.isZero) with
      | none => kept
      | some p =>
        let k := (r.getD p 0).inv
        let r := r.map (k * ·)
        (p, r) :: kept.map fun (q, b) => (q, less b r p)
  match (List.range n).filter fun i => kept.all fun (p, _) => p != i with
  | [free] => some ((List.range n).map fun i => match kept.find? (·.1 = i) with
    | some (_, b) => -(b.getD free 0)
    | none => 1)
  | _ => none

/-- The pairwise products of a point's coordinates. -/
def squares : List Surd → List Surd
  | [x, y, z, w] => [x * x, y * y, z * z, x * y, x * z, y * z, x * w, y * w, z * w, w * w]
  | _ => []

/-- `quadricOf l` is the quadric with the coefficients `l` on its `squares`, if it is a quadric of revolution. Apart
from a multiple `k` of `x · x`, its quadratic part is then the square of a single direction, the axis, or zero for a
sphere. -/
def quadricOf (l : List Surd) : Option Surf := do
  let [a, b, c, d, e, f, g, h, i, j] := l | none
  let half := Surd.ofRat (1 / 2)
  let d := d * half
  let e := e * half
  let f := f * half
  let rows := fun (k : Surd) => [vec (a - k) d e, vec d (b - k) f, vec e f (c - k)]
  let k ← ([a, b, c] ++ (if f.isZero then [] else [a - d * e / f])).find? fun k =>
    !k.isZero && (rows k).all fun x => (rows k).all fun y => x.parallel y
  -- Divided by `k`, the quadric is `x · x + (m / n · n) (n · x)² + 2 o · x + j = 0`.
  let o := (vec g h i).smul (half / k)
  let j := j / k
  match (rows k).find? (!·.isZero) with
  | none =>
    let r2 := o.dot o - j
    if r2.sign > 0 then some (.sphere (-o) r2) else none
  | some n =>
    let n := n.smul n.lead.abs.inv
    let n2 := n.dot n
    let m := (a + b + c - 3 * k) / k
    let mid := n.smul (o.dot n / n2) - o
    let p := mid.dot mid - j
    let q := -(2 * o.dot n)
    let s := -(n2 * (1 + m))
    if s.isZero && q.isZero then (if p.sign > 0 then some (.cyl mid n p) else none)
    else if s.sign > 0 && (q * q - 4 * p * s).isZero then some (.cone (mid - n.smul (q / (2 * s))) n (s / n2))
    else some (.quad mid n p q s)

/-- `circled p q s` gives the centre of the circle through `p`, `q` and `s`, and its axis. -/
def circled (p q s : P3) : Option (P3 × P3) :=
  let a := q - p
  let b := s - p
  let n := a.cross b
  if n.isZero then none else
    some (p + ((b.smul (a.dot a) - a.smul (b.dot b)).cross n).smul (2 * n.dot n).inv, n)

namespace Spline

/-- `s.ring` is the torus that the surface `s` lies on, with major radius greater than its tube radius, where the two
parameters of `s` run around the torus. One parameter's circles have the torus's axis, and the other's are its
tube's. -/
def ring (s : Spline) : Option Surf := do
  let ((k, _), (l, _)) ← (s.grid 1).head?
  let third := fun (ks : Array Rat) (k i : Nat) => (k, ks[k]! + (ks[k + 1]! - ks[k]!) * mkRat (i : Int) 3)
  let at_ := fun (i j : Nat) => s.place (third s.us k i, third s.vs l j)
  let (c, a) ← circled (at_ 0 0) (at_ 1 0) (at_ 2 0)
  let (o, b) ← circled (at_ 0 0) (at_ 0 1) (at_ 0 2)
  [(c, a, o), (o, b, c)].findSome? fun (c, a, o) => do
    let c := c + a.smul ((o - c).dot a / a.dot a)
    let w := o - c
    let R ← (w.dot w).sqrt?
    let w := at_ 0 0 - o
    let r ← (w.dot w).sqrt?
    let t := Surf.torus c (a.smul a.lead.abs.inv) R r
    if (R - r).sign > 0 && (s.grid 4).all (fun x => (t.poly (s.place x)).isZero) then some t else none

/-- `s.surf` is the analytic surface that the whole spline surface lies on, if there is one: a plane, a quadric of
revolution, or a torus. -/
def surf (s : Spline) : Option Surf :=
  ((relation 4 s.poles lifted).bind fun
    | [a, b, c, d] => some (.plane (vec a b c) (-d))
    | _ => none) <|>
  (((relation 10 (s.grid 2) fun x => squares (s.at_ x)).bind quadricOf).bind fun
    -- For a cone we take the nappe that its control points are on.
    | .cone c a k2 => [a, -a].findSome? fun a =>
      if s.poles.all fun (p, w) => (w * a.dot (p - c)).sign ≥ 0 then some (.cone c a k2) else none
    | t => some t) <|>
  s.ring

/-- `s.side p` is everything on one side of the analytic surface that the spline lies on, namely the side that `p` is
on. -/
def side (s : Spline) (p : P3) : Res Solid :=
  match s.surf with
  | some t => .ok (.prim [(t, decide (t.side p > 0))] none)
  | none => .error { kind := .unsupported, why := "a spline that is none of the plain surfaces" }

end Spline
end LeanKernel
