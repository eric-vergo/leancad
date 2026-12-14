/-
Spline sheets that are plain surfaces, told from their poles, weights and knots alone, exactly.

A surface holds a sheet where its polynomial, put on the sheet's own two numbers, is nothing: a polynomial
of a known degree in each, so it is enough that it is nothing at one place more than that degree each way,
on each span. All the quadrics that hold a sheet are then what some equations leave. If it is one alone, and
turned about an axis, it is a surface the kernel has.
-/
import LeanKernel.Ops
namespace LeanKernel

/-- A spline sheet with weights: its degrees, its knots, and each pole with its weight, a row of them to
each of the first number. -/
structure Spline where
  d : Nat
  e : Nat
  us : Array Rat
  vs : Array Rat
  net : Array (Array (P3 × Surd))

/-- A pole times its weight, and that. -/
def lifted : P3 × Surd → List Surd | (p, w) => [w * p.x, w * p.y, w * p.z, w]

/-- A spline on its span `k` at a number, by mixing its poles by twos (de Boor). -/
def mixed (d : Nat) (ks : Array Rat) (k : Nat) (t : Rat) (pole : Nat → List Surd) : List Surd :=
  let own := (Array.range (d + 1)).map fun j => pole (k - d + j)
  let last := (List.range d).foldl (init := own) fun l r => (Array.range (d - r)).map fun j =>
    let i := k - d + r + 1 + j
    let a := (t - ks[i]!) / (ks[i + d - r]! - ks[i]!)
    List.zipWith (fun x y => Surd.ofRat (1 - a) * x + Surd.ofRat a * y) (l[j]!) (l[j + 1]!)
  last[0]!

namespace Spline

def poles (s : Spline) : List (P3 × Surd) := s.net.toList.flatMap (·.toList)

/-- A place by a span each way and a number in it: times its weight, and that. -/
def at_ (s : Spline) : (Nat × Rat) × (Nat × Rat) → List Surd
  | ((k, u), (l, v)) => mixed s.d s.us k u fun i => mixed s.e s.vs l v fun j => lifted ((s.net[i]!)[j]!)

def place (s : Spline) (x : (Nat × Rat) × (Nat × Rat)) : P3 := match s.at_ x with
  | [x, y, z, w] => (vec x y z).smul w.inv
  | _ => vec 0 0 0

/-- Places enough for a polynomial of `m` times the sheet's degrees: where it is nothing at all of them it is nothing. -/
def grid (s : Spline) (m : Nat) : List ((Nat × Rat) × (Nat × Rat)) :=
  let along := fun (d n : Nat) (ks : Array Rat) =>
    ((List.range n).filter fun k => d ≤ k && ks[k]! < ks[k + 1]!).flatMap fun k =>
      (List.range (m * d + 1)).map fun (i : Nat) => (k, ks[k]! + (ks[k + 1]! - ks[k]!) * mkRat (i : Int) (m * d))
  let across := along s.e (s.net[0]!).size s.vs
  (along s.d s.net.size s.us).flatMap fun x => across.map fun y => (x, y)

end Spline

/-- The `n` numbers, up to their size, that each of some rows of as many adds up to nothing with: none if there are
none, or more than one such. -/
def relation {α : Type} (n : Nat) (l : List α) (row : α → List Surd) : Option (List Surd) :=
  let less := fun (x y : List Surd) (p : Nat) =>
    let k := x.getD p 0
    if k.isZero then x else List.zipWith (fun a b => a - k * b) x y
  -- (Each row kept is 1 at a place of its own, where all the others are nothing.)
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

/-- The products by twos of a place's numbers. -/
def squares : List Surd → List Surd
  | [x, y, z, w] => [x * x, y * y, z * z, x * y, x * z, y * z, x * w, y * w, z * w, w * w]
  | _ => []

/-- The quadric with these numbers to its `squares`, if it is one turned about an axis: but for a multiple `k` of `x · x`
its squares are then those of one way alone, which is the axis's, or nothing, of a ball. -/
def quadricOf (l : List Surd) : Option Surf := do
  let [a, b, c, d, e, f, g, h, i, j] := l | none
  let half := Surd.ofRat (1 / 2)
  let d := d * half
  let e := e * half
  let f := f * half
  let rows := fun (k : Surd) => [vec (a - k) d e, vec d (b - k) f, vec e f (c - k)]
  let k ← ([a, b, c] ++ (if f.isZero then [] else [a - d * e / f])).find? fun k =>
    !k.isZero && (rows k).all fun x => (rows k).all fun y => x.parallel y
  -- `x · x + (m / n · n) (n · x)² + 2 o · x + j = 0`, all over `k`.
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

/-- The middle of the circle through three places, and its axis. -/
def circled (p q s : P3) : Option (P3 × P3) :=
  let a := q - p
  let b := s - p
  let n := a.cross b
  if n.isZero then none else
    some (p + ((b.smul (a.dot a) - a.smul (b.dot b)).cross n).smul (2 * n.dot n).inv, n)

namespace Spline

/-- The ring that is wider than its tube a sheet lies on, where its two numbers go round and about it: one's circle has the
ring's axis, and the other's is its tube's. -/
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

/-- The plain surface all of a sheet lies on, if it is one: a plane, a quadric turned about an axis, or a ring. -/
def surf (s : Spline) : Option Surf :=
  ((relation 4 s.poles lifted).bind fun
    | [a, b, c, d] => some (.plane (vec a b c) (-d))
    | _ => none) <|>
  (((relation 10 (s.grid 2) fun x => squares (s.at_ x)).bind quadricOf).bind fun
    -- (Of a cone the half its poles are on.)
    | .cone c a k2 => [a, -a].findSome? fun a =>
      if s.poles.all fun (p, w) => (w * a.dot (p - c)).sign ≥ 0 then some (.cone c a k2) else none
    | t => some t) <|>
  s.ring

/-- All that is on the one side of the surface a sheet lies on: the side a place is on. -/
def side (s : Spline) (p : P3) : Res Solid :=
  match s.surf with
  | some t => .ok (.prim [(t, decide (t.side p > 0))] none)
  | none => .error "a spline that is none of the plain surfaces"

end Spline
end LeanKernel
