import LeanKernel.Trace

/-!
# Curves as polynomials

In this file we approximate a curve by polynomials: the fewest pieces of the lowest degree that approximate it to
within a tolerance. A curve that is a polynomial comes out as exactly that polynomial.

## Main definitions

* `LeanKernel.Net.Pt`: a point or a vector in floating point.
* `LeanKernel.Net.polesOf`: the Bézier control points of the lowest degree that approximates a curve.
* `LeanKernel.Net.fit`: a curve as polynomial pieces.

## Tags

polynomial, Bézier curve, interpolation, approximation, degree
-/

namespace LeanKernel.Net
open scoped FloatConst

/-- A point or a vector. -/
structure Pt where
  x : Float
  y : Float
  z : Float
deriving Inhabited, Repr

namespace Pt
@[inline] def add (a b : Pt) : Pt := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
@[inline] def sub (a b : Pt) : Pt := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
instance : Add Pt := ⟨add⟩
instance : Sub Pt := ⟨sub⟩
@[inline] def smul (a : Pt) (k : Float) : Pt := ⟨a.x * k, a.y * k, a.z * k⟩
instance : Neg Pt := ⟨fun a => a.smul (-1)⟩
@[inline] def dot (a b : Pt) : Float := a.x * b.x + a.y * b.y + a.z * b.z
@[inline] def cross (a b : Pt) : Pt := ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
@[inline] def len (a : Pt) : Float := (a.dot a).sqrt
def unit (a : Pt) : Pt := let l := a.len; if l == 0 then a else a.smul (1 / l)
def mix (a b : Pt) (t : Float) : Pt := a.smul (1 - t) + b.smul t
def across (a : Pt) : Pt :=
  let x := a.cross ⟨1, 0, 0⟩; let y := a.cross ⟨0, 1, 0⟩
  (if x.len ≥ y.len then x else y).unit
def get (a : Pt) (i : Nat) : Float := if i = 0 then a.x else if i = 1 then a.y else a.z
end Pt

def pi : Float := 3.141592653589793

abbrev Path := Float → Pt

/-- `solve m` solves the `n` linear equations in `n` unknowns given by the rows of `m`, each with its right-hand side
last. -/
def solve (m : Array (Array Float)) : Option (Array Float) := Id.run do
  let n := m.size
  let mut m := m
  for i in [0:n] do
    let mut k := i
    for j in [i + 1:n] do if (m[j]!)[i]!.abs > (m[k]!)[i]!.abs then k := j
    if !((m[k]!)[i]!.abs > 1e-13) then return none
    m := m.swapIfInBounds i k
    for j in [i + 1:n] do
      let f := (m[j]!)[i]! / (m[i]!)[i]!
      if f != 0 then
        let r := m[i]!
        m := m.modify j fun q => Id.run do
          let mut q := q
          for c in [i:n + 1] do q := q.set! c (q[c]! - f * r[c]!)
          return q
  let mut x := Array.replicate n 0.0
  for i' in [0:n] do
    let i := n - 1 - i'
    let mut s := (m[i]!)[n]!
    for c in [i + 1:n] do s := s - (m[i]!)[c]! * x[c]!
    x := x.set! i (s / (m[i]!)[i]!)
  return some x

/-- `f.part a b` is the part of the curve `f` from `a` to `b`, reparametrized over 0 to 1. -/
def Path.part (f : Path) (a b : Float) : Path := fun t => f (a + (b - a) * t)

/-- `highest` is the highest degree of polynomial that a curve or surface is recognized as, and `usual` is the degree of
a polynomial that approximates another curve. -/
def highest : Nat := 15
def usual : Nat := 10

/-- `node d i` is the `i`th point where a polynomial of degree `d` is made to interpolate a curve. The points are closer
together toward the ends, where the polynomial would deviate the most. -/
def node (d i : Nat) : Float := (1 - (pi * i.real / d.real).cos) / 2
/-- The points where the polynomial's deviation is then checked. -/
def checks : Array Float := #[0.03, 0.17, 0.41, 0.59, 0.83, 0.97]
def spots (d : Nat) : Array Float := (Array.range (d + 1)).map (node d) ++ checks

def blendFrom (l : Array Pt) (w : Array Float) (i : Nat) (x y z : Float) : Nat → Pt
  | 0 => ⟨x, y, z⟩
  | n + 1 => let p := l[i]!; let k := w[i]!; blendFrom l w (i + 1) (x + p.x * k) (y + p.y * k) (z + p.z * k) n
def blend (l : Array Pt) (w : Array Float) : Pt := blendFrom l w 0 0 0 0 w.size

/-- `weights d t` gives the weight of each of a polynomial's values at its nodes in its value at `t`, by Lagrange's
formula. -/
def weights (d : Nat) (t : Float) : Array Float :=
  let x := (Array.range (d + 1)).map (node d)
  (Array.range (d + 1)).map fun (a : Nat) => (Array.range (d + 1)).foldl
    (fun (w : Float) (b : Nat) => if b = a then w else w * ((t - x[b]!) / (x[a]! - x[b]!))) 1

/-- For each degree and each lower one, the weights of the node values of the degree at the sample points of the lower
degree. -/
def lowered : Array (Thunk (Array (Array (Array Float)))) := (Array.range (highest + 1)).map fun (d : Nat) => Thunk.mk fun _ =>
  (Array.range d).map fun (e : Nat) => (spots e).map (weights d)

/-- For each degree, the matrices taking the values at the nodes to the Bézier control points, and to the values at the
check points. -/
def tables : Array (Array (Array Float) × Array (Array Float)) := (Array.range (highest + 1)).map fun d =>
  let choose := fun (k : Nat) => (List.range k).foldl (fun c i => c * (d - i).real / (i + 1).real) 1
  let basis := (Array.range (d + 1)).map fun i => let t := node d i
    (Array.range (d + 1)).map fun k => choose k * t.pow k.real * (1 - t).pow (d - k).real
  let cols := (Array.range (d + 1)).map fun c => (solve (basis.mapIdx fun r row => row.push (if r = c then 1 else 0))).getD #[]
  ((Array.range (d + 1)).map fun r => cols.map (·[r]!), checks.map (weights d))

/-- `through l` gives the Bézier control points of the polynomial with the values `l` at its nodes. -/
def through (l : Array Pt) : Array Pt :=
  (tables[l.size - 1]!).1.mapIdx fun r w => if r = 0 then l[0]! else if r = l.size - 1 then l.back! else blend l w

/-- `strays d l` is how far a curve, given by its values `l` at the sample points of degree `d`, deviates from the
polynomial of that degree. -/
def strays (d : Nat) (l : Array Pt) : Float :=
  (tables[d]!).2.zipIdx.foldl (fun m (w, i) => max m (blend l w - l[d + 1 + i]!).len) 0

/-- `polesOf d l tol` gives the Bézier control points of a curve given at the sample points of degree `d`, if a
polynomial of that degree approximates it to within `tol`. These are the control points of the lowest degree that
does. -/
def polesOf (d : Nat) (l : Array Pt) (tol : Float) : Option (Array Pt) :=
  if !(strays d l < tol) then none else
    let all := (lowered[d]!).get
    let at_ := fun (e : Nat) => (all[e]!).map (blend l)
    let e := ((List.range (d - 1)).map (· + 1)).find? fun e => strays e (at_ e) < tol
    some (through (match e with | some e => (at_ e).extract 0 (e + 1) | none => l.extract 0 (d + 1)))

def Path.poles (f : Path) (tol : Float) (d : Nat := highest) : Option (Array Pt) := polesOf d ((spots d).map f) tol

/-- `fit f tol a b` is a curve as polynomial pieces, each starting where the last ends. It is one piece if that piece
approximates the curve, and otherwise the pieces of its halves. `f a b` is the part between two parameters,
reparametrized from 0 to 1, where it exists. Parts are split at integers, and a part that contains none is not
split. -/
def fit (f : Float → Float → Float → Option Pt) (tol a b : Float) : Array (Array Pt) := go 30 a b
where
  go : Nat → Float → Float → Array (Array Pt)
  | fuel, a, b =>
    let l := (spots usual).mapM (f a b)
    match l.bind (polesOf usual · tol), fuel with
    | some p, _ => #[p]
    | none, fuel + 1 =>
      let m := ((a + b) / 2).round
      if a < m && m < b then go fuel a m ++ go fuel m b else own l
    | none, 0 => own l
  own (l : Option (Array Pt)) : Array (Array Pt) := match l with | some l => #[through (l.extract 0 (usual + 1))] | none => #[]

end LeanKernel.Net
