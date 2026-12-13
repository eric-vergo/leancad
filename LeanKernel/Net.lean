/-
Solids bounded by sheets of any kind.

Where a boundary is none of the surfaces the exact kernel knows, a solid is given by two things:
whether a point is in it, and sheets its boundary is on, each a map of the unit square. Every
curve two sheets share is followed, and cut where a third passes it. A piece of one bounds a face
where the solid is on one side of the sheet just left of it and not just right. So the rule is the
exact kernel's (`Brep`), but all in floating point: nothing here is exact, and nothing proved.

Sheets join along their borders: two with one border in common share an edge. A crossing is
looked for from each pair of small patches whose boxes meet, so one smaller than a patch can be
missed, and two sheets that touch without crossing are refused or missed.
-/
import LeanKernel.Step
namespace LeanKernel.Net

open scoped FloatConst

/-- A point or a way. -/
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

/-- What a sheet is written as: splines, if it is none of the plain surfaces. -/
inductive Form where
  | spline
  | plane (o z : Pt)
  | cyl (o z : Pt) (r : Float)
  /-- the radius at `o`, and how it grows along `z` -/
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

/-- The way out of a plain surface as STEP has it. -/
def Form.normal (f : Form) (p : Pt) : Option Pt := match f with
  | .spline => none
  | .plane _ z => some z
  | .cyl o z _ => let w := p - o; some (w - z.smul (w.dot z)).unit
  | .cone o z _ k => let w := p - o; some ((w - z.smul (w.dot z)).unit - z.smul k).unit
  | .ball o _ => some (p - o).unit
  | .ring o z R _ => let w := p - o; let e := (w - z.smul (w.dot z)).unit; some (w - e.smul R).unit

/-- A sheet: a map of the unit square. -/
structure Skin where
  at_ : Float → Float → Pt
  form : Form := .spline
instance : Inhabited Skin := ⟨⟨fun _ _ => default, .spline⟩⟩

def Skin.rates (s : Skin) (u v : Float) : Pt × Pt :=
  let h := 1e-5
  ((s.at_ (u + h) v - s.at_ (u - h) v).smul (0.5 / h), (s.at_ u (v + h) - s.at_ u (v - h)).smul (0.5 / h))
/-- Square to a sheet; at a tip, what it comes to there. -/
def Skin.normal (s : Skin) (u v : Float) : Pt :=
  let (a, b) := s.rates u v
  let n := a.cross b
  if n.dot n > 1e-18 * (a.dot a) * (a.dot a) + 1e-18 * (b.dot b) * (b.dot b) then n else
    -- (From four places on the way in, by the cubic through them.)
    let at_ := fun (k : Float) => let h := 2e-3 * k; let (a, b) := s.rates (u + (0.5 - u) * h) (v + (0.5 - v) * h); (a.cross b).unit
    (at_ 1).smul 4 - (at_ 2).smul 6 + (at_ 3).smul 4 - at_ 4

/-- A sheet moved along its normals. -/
def Skin.moved (s : Skin) (d : Float) : Skin :=
  let way := fun (u v : Float) =>
    -- (Over longer steps and to the fourth power of them: what is made of this is followed closely.)
    let h := 1e-3
    let rate := fun (f : Float → Pt) => (f h - f (-h)).smul 8 - (f (2 * h) - f (-2 * h))
    let a := rate fun t => s.at_ (u + t) v; let b := rate fun t => s.at_ u (v + t)
    let n := a.cross b
    if n.dot n > 1e-12 * (a.dot a) * (a.dot a) + 1e-12 * (b.dot b) * (b.dot b) then n.unit else (s.normal u v).unit
  ⟨fun u v => s.at_ u v + (way u v).smul d, .spline⟩

/-- A solid: below zero within it, and the sheets its boundary is on. -/
structure Shape where
  skins : Array Skin
  side : Pt → Float
  /-- whether the sheets are its boundary as they are, whole, each joined to others all round -/
  plain : Bool := false
instance : Inhabited Shape := ⟨⟨#[], fun _ => 1, false⟩⟩

def lower (a b : Pt) : Pt := ⟨min a.x b.x, min a.y b.y, min a.z b.z⟩
def upper (a b : Pt) : Pt := ⟨max a.x b.x, max a.y b.y, max a.z b.z⟩
@[inline] def meets (alo ahi blo bhi : Pt) : Bool :=
  alo.x ≤ bhi.x && blo.x ≤ ahi.x && alo.y ≤ bhi.y && blo.y ≤ ahi.y && alo.z ≤ bhi.z && blo.z ≤ ahi.z

namespace Shape
def union (a b : Shape) : Shape := ⟨a.skins ++ b.skins, fun p => min (a.side p) (b.side p), false⟩
/-- Those of some sheets that come near the box others are in. -/
def nearTo (l others : Array Skin) : Array Skin :=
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
  match (others.map box).toList with
  | [] => l
  | (a, b) :: rest =>
    let (lo, hi) := rest.foldl (fun (a, b) (c, d) => (lower a c, upper b d)) (a, b)
    l.filter fun s => let (a, b) := box s; meets a b lo hi
def inter (a b : Shape) : Shape := ⟨nearTo a.skins b.skins ++ nearTo b.skins a.skins, fun p => max (a.side p) (b.side p), false⟩
def diff (a b : Shape) : Shape := ⟨a.skins ++ nearTo b.skins a.skins, fun p => max (a.side p) (-(b.side p)), false⟩
instance : Union Shape := ⟨union⟩
instance : Inter Shape := ⟨inter⟩
instance : SDiff Shape := ⟨diff⟩
end Shape

/-! ### Roots -/

/-- Equations in as many unknowns, each row with its right side last. -/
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

def worst (f : Array Float) : Float := f.foldl (fun m x => if x.abs > m then x.abs else if x.isNaN then 1e300 else m) 0

/-- Where as many functions as numbers are all zero, from near there. None where it goes farther
off than `reach`. -/
def root (f : Array Float → Array Float) (x0 : Array Float) (reach : Float) (tol : Float) : Option (Array Float) := Id.run do
  let n := x0.size
  let mut x := x0
  let mut y := f x
  let mut jac : Array (Array Float) := #[]
  let mut was := 1e300
  for step in [0:24] do
    let off := worst y
    if off < tol * 1e-3 then return some x
    if off < tol && off ≥ was * 0.5 then return some x
    -- (The same rates are kept as long as they serve.)
    if step = 0 || off > was * 0.1 then
      let h := 1e-6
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

/-- A point of a curve: where, which way, and at what numbers of each sheet it is on. -/
structure Knot where
  p : Pt
  way : Pt
  par : Array Float
deriving Inhabited

structure Strand where
  owners : Array Nat
  knots : Array Knot
  /-- which of them are corners -/
  nodes : Array Nat := #[]
  /-- the one half way between two -/
  mid : Knot → Knot → Option Knot
  /-- between two, where the curve passes a sheet, from a place near there -/
  pass : Knot → Knot → Float → Skin → Float → Float → Option (Knot × Float × Float)
  /-- the sheets it passes, each with where, and the numbers there -/
  hits : Array (Nat × Knot × Float × Float) := #[]
  /-- those by a corner it has already -/
  near : Array (Nat × Knot × Float × Float) := #[]
instance : Inhabited Strand := ⟨⟨#[], #[], #[], fun _ _ => none, fun _ _ _ _ _ _ => none, #[], #[]⟩⟩

/-- A small part of a sheet, for finding places. -/
structure Patch where
  u : Float
  v : Float
  p : Pt
  lo : Pt
  hi : Pt
  /-- square to it across its corners -/
  n : Pt
  /-- from how far below to how far above the plane through `p` it goes -/
  low : Float
  high : Float
  /-- its corners and the middles of its sides -/
  q : Array Pt
deriving Inhabited

/-- A sheet cut in `nu` by `nv` patches. -/
structure Grid where
  nu : Nat
  nv : Nat
  cells : Array Patch
  lo : Pt
  hi : Pt
deriving Inhabited

def Skin.grid (s : Skin) (fine : Float) : Grid := Id.run do
  -- As many as keep each within `fine`, or turning little.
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
  let mut cells := #[]
  let big : Pt := ⟨1e300, 1e300, 1e300⟩
  let mut lo := big; let mut hi := -big
  for i in [0:nu] do
    for j in [0:nv] do
      let mut a := big; let mut b := -big
      for k in [0:3] do
        for l in [0:3] do
          let p := (pts[2 * i + k]!)[2 * j + l]!
          a := lower a p; b := upper b p
      -- (What bulges between.)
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
      cells := cells.push ⟨(i.real + 0.5) / nu.real, (j.real + 0.5) / nv.real, m, a, b, n, low - more, high + more, q⟩
  return ⟨nu, nv, cells, lo, hi⟩

/-- Whether a patch may reach the layer another is in. -/
def Patch.reaches (c d : Patch) : Bool := Id.run do
  let mut lo := (c.p - d.p).dot d.n; let mut hi := lo
  for p in c.q do let h := (p - d.p).dot d.n; lo := min lo h; hi := max hi h
  let more := (c.high - c.low) * 0.5
  return lo - more ≤ d.high && hi + more ≥ d.low

def both (a b : Skin) (x : Array Float) : Pt := a.at_ x[0]! x[1]! - b.at_ x[2]! x[3]!

/-- The way two sheets cross at numbers of each; of no length where they touch. -/
def wayAt (a b : Skin) (x : Array Float) : Pt :=
  let n := (a.normal x[0]! x[1]!).unit; let m := (b.normal x[2]! x[3]!).unit
  n.cross m

/-- The point of both sheets in a plane across the curve: at each step, where their two planes
and that one meet. -/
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
    -- The place `p + d` with `d` square to `n`, on the other's plane and the one across.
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

/-- A step along a sheet, in its numbers. -/
def Skin.step (s : Skin) (u v : Float) (d : Pt) : Float × Float :=
  let (a, b) := s.rates u v
  let n := a.cross b; let k := 1 / (n.dot n)
  ((d.cross b).dot n * k, (a.cross d).dot n * k)

/-- The numbers of the point of a sheet nearest a place, from some near there. -/
def Skin.foot (s : Skin) (p : Pt) (u v : Float) : Float × Float := Id.run do
  let mut u := u; let mut v := v
  for _ in [0:40] do
    let (a, b) := s.step u v (p - s.at_ u v)
    if !(a.abs + b.abs < 1e3) then return (u, v)
    let k := min 1 (0.1 / (max a.abs b.abs + 1e-300))
    u := max 0 (min 1 (u + k * a)); v := max 0 (min 1 (v + k * b))
    if a.abs + b.abs < 1e-14 then break
  return (u, v)

/-- Whether a border of one of two sheets lies on the other about a place. -/
def liesOn (a b : Skin) (x : Array Float) (side : Nat) (edge size : Float) : Bool :=
  let (s, t, u, v, f, g) := if side < 2 then (a, b, x[0]!, x[1]!, x[2]!, x[3]!) else (b, a, x[2]!, x[3]!, x[0]!, x[1]!)
  #[0.06, -0.06].any fun d =>
    let p := if side % 2 = 0 then s.at_ edge (v + d) else s.at_ (u + d) edge
    let (f, g) := t.foot p f g
    (t.at_ f g - p).len < size * 1e-8

/-- Where two sheets cross so flatly that a border is come to anywhere about a place, and a corner of
one that is on the other is right there, it is that corner. -/
def atCorner (a b : Skin) (n : Knot) (size : Float) : Knot := Id.run do
  if (wayAt a b n.par).len > 1e-4 then return n
  for (one, two, i, j) in #[(a, b, 0, 2), (b, a, 2, 0)] do
    for (u, v) in #[(0.0, 0.0), (0, 1), (1, 0), (1, 1)] do
      let p := one.at_ u v
      if (p - n.p).len < size * 2e-3 then
        let (f, g) := two.foot p n.par[j]! n.par[j + 1]!
        if (two.at_ f g - p).len < size * 1e-9 then
          return { n with p, par := if i = 0 then #[u, v, f, g] else #[f, g, u, v] }
  return n

/-- A curve brought to a border on which its two sheets lie along each other: any place of that is
on both, so where the curve comes to it is told by its last places short of it. -/
def arrive (a : Skin) (out : Array Knot) (side : Nat) (edge : Float) (way : Pt) : Array Knot :=
  let l := out.extract (out.size - min 4 out.size) out.size
  let at_ : Nat → Float := fun j => Id.run do
    let mut q := l.map fun k => k.par[j]!
    for r in [1:l.size] do
      for i in [0:l.size - r] do
        let s := (l[i]!).par[side]!; let t := (l[i + r]!).par[side]!
        q := q.set! i (((edge - t) * q[i]! + (s - edge) * q[i + 1]!) / (s - t))
    return max 0.0 (min 1.0 q[0]!)
  let f := (Array.range 4).map at_
  out.push { p := a.at_ f[0]! f[1]!, way, par := f }

/-- The curve two sheets share, followed from a point to a border or round to where it began. -/
def follow (a b : Skin) (x0 : Array Float) (sign : Float) (size : Float) : Array Knot × Bool := Id.run do
  let tol := size * 1e-11
  let w0 := (wayAt a b x0).unit.smul sign
  let start : Knot := ⟨a.at_ x0[0]! x0[1]!, w0, x0⟩
  let mut out : Array Knot := #[start]
  let mut h := size / 100
  let mut gone := 0.0
  let mut most := 0.0     -- the most the two cross at
  for _ in [0:6000] do
    let k := out.back!
    let x := k.par
    let (da, db) := a.step x[0]! x[1]! k.way
    let (dc, dd) := b.step x[2]! x[3]! k.way
    -- (No step is much longer than a narrow sheet is wide.)
    h := min h (max (1.5 / (worst #[da, db, dc, dd] + 1e-300)) (size * 1e-6))
    let next := #[x[0]! + h * da, x[1]! + h * db, x[2]! + h * dc, x[3]! + h * dd]
    let reach := 0.2 + 3 * h * worst #[da, db, dc, dd]
    let got := onBoth a b next (k.p + k.way.smul h) k.way reach tol
    let mut ok := false
    if h < size * 1e-8 then return (out, false)
    match got with
    | none => h := h / 2
    | some y =>
      let outside := fun (y : Array Float) => (List.range 4).filter fun i => y[i]! < 0 || y[i]! > 1
      let over := outside y
      let n := knotOf a b y k.way
      let turn := n.way.dot k.way
      if turn < 0.98 || ((n.p - k.p).unit.dot k.way) < 0.99 then h := h / 2
      else if over.isEmpty then
        -- Round?
        let d := start.p - k.p
        let along := d.dot k.way
        if gone > 3 * h && out.size > 3 && along > 0 && along ≤ h * 1.0001 && d.len < 1.5 * h &&
            (d - k.way.smul along).len < 0.2 * h && start.way.dot n.way > 0.9 then
          let close := (List.range 4).all fun i => (x0[i]! - x[i]!).abs < 0.25
          if close then return (out.push { start with way := start.way }, true)
        let cross := (wayAt a b y).len
        most := max most cross
        if most > 1e-3 && cross < 1e-5 then
          let off := fun (i : Nat) => min y[i]! (1 - y[i]!)
          let i := (List.range 4).foldl (fun i j => if off j < off i then j else i) 0
          let edge := if y[i]! < 0.5 then 0.0 else 1.0
          if off i < 0.02 && liesOn a b y i edge size then return (arrive a (out.push n) i edge k.way, false)
        out := out.push n; gone := gone + h; ok := true
        if turn > 0.998 then h := min (h * 1.6) (size / 20)
      else
        -- The border it comes to first.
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
            if z.all (fun c => c ≥ -1e-9 && c ≤ 1 + 1e-9) && along > -1e-7 * size && along < 1.5 * h then
              if (best.map (·.2)).getD 1e300 > along then best := some ({ n with par := f.map fun c => max 0 (min 1 c) }, along); side := i
          | none => pure ()
        match best with
        | some (n, along) =>
          if most > 1e-3 && (wayAt a b n.par).len < 1e-5 && out.size > 1 && liesOn a b n.par side (if y[side]! < 0 then 0.0 else 1.0) size then
            let edge := if y[side]! < 0 then 0.0 else 1.0
            if (x[side]! - edge).abs > 4e-3 && h > size * 1e-5 then h := h / 2; continue
            return (arrive a out side edge k.way, false)
          let n := atCorner a b n size
          if along > 1e-7 * size || out.size = 1 then out := out.push n
          else out := out.pop.push n
          return (out, false)
        | none => h := h / 2
    if ok then continue
  return (out, false)

/-- Where a row of knots passes a point, nearly. -/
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

def crossing (ia ib : Nat) (a b : Skin) (ga gb : Grid) (size : Float)
    (starts : Array (Array Float)) : Array Strand := Id.run do
  let mut out : Array Strand := #[]
  if !meets ga.lo ga.hi gb.lo gb.hi then return out
  let tol := size * 2e-12
  let mid := fun (k l : Knot) =>
    let d := l.p - k.p
    (onBoth a b (k.par.zipWith (fun s t => (s + t) / 2) l.par) ((k.p + l.p).smul 0.5) d.unit 0.5 tol).map fun x => knotOf a b x d
  let pass := fun (k l : Knot) (t : Float) (s : Skin) (u v : Float) =>
    let x := (k.par.zipWith (fun s e => s + t * (e - s)) l.par) ++ #[u, v]
    (root (fun x => let p := a.at_ x[0]! x[1]!; let d := p - b.at_ x[2]! x[3]!; let e := p - s.at_ x[4]! x[5]!
      #[d.x, d.y, d.z, e.x, e.y, e.z]) x 0.5 tol).map fun x => (knotOf a b (x.extract 0 4) (l.p - k.p), x[4]!, x[5]!)
  -- From where one's border passes the other: every one with ends has them there.
  for y in starts do
    let w := wayAt a b y
    if w.len < 1e-5 then continue
    -- (On a border of each they are side by side there, and the border is the curve.)
    let edge := fun (t : Float) => t < 1e-6 || t > 1 - 1e-6
    let one := edge y[0]! || edge y[1]!; let two := edge y[2]! || edge y[3]!
    if one == two then continue
    let p := a.at_ y[0]! y[1]!
    if out.any fun s => (s.knots[0]!.p - p).len < size * 1e-6 || (s.knots.back!.p - p).len < size * 1e-6 then continue
    let w := w.unit
    let (da, db) := a.step y[0]! y[1]! w; let (dc, dd) := b.step y[2]! y[3]! w
    let d := #[da, db, dc, dd]
    let in_ := fun (sign : Float) => (List.range 4).all fun i =>
      (y[i]! > 1e-9 || sign * d[i]! > 0) && (y[i]! < 1 - 1e-9 || sign * d[i]! < 0)
    let sign := if in_ 1 then 1.0 else if in_ (-1) then -1.0 else 0.0
    if sign == 0 then continue
    let (all, _) := follow a b y sign size
    if all.size < 2 || (all.back!.p - p).len < size * 1e-6 && all.size < 4 then continue
    out := out.push { owners := #[ia, ib], knots := all, nodes := #[0, all.size - 1], mid, pass }
  let near := gb.cells.filter fun c => meets c.lo c.hi ga.lo ga.hi
  for c in ga.cells do
    if meets c.lo c.hi gb.lo gb.hi then
      for d in near do
        if meets c.lo c.hi d.lo d.hi && c.reaches d && d.reaches c then
          let x := #[c.u, c.v, d.u, d.v]
          let w := wayAt a b x
          if w.len < 1e-9 then continue
          let some y := onBoth a b x ((c.p + d.p).smul 0.5) w.unit (3 / (min (min ga.nu ga.nv) (min gb.nu gb.nv)).real) tol | continue
          if (y[0]! - c.u).abs * ga.nu.real > 1 || (y[1]! - c.v).abs * ga.nv.real > 1 ||
            (y[2]! - d.u).abs * gb.nu.real > 1 || (y[3]! - d.v).abs * gb.nv.real > 1 then continue
          -- (Where they share a border they are side by side.)
          if y.any fun t => t < 1e-6 || t > 1 - 1e-6 then continue
          let w := wayAt a b y
          if w.len < 1e-4 then continue
          let p := a.at_ y[0]! y[1]!
          if out.any fun s => holds s.knots p (size * 1e-6) then continue
          let (up, round) := follow a b y 1 size
          let all ← if round then pure up else
            let (down, _) := follow a b y (-1) size
            pure ((down.reverse.pop.map fun k => { k with way := -k.way }) ++ up)
          if all.size < 2 then continue
          out := out.push { owners := #[ia, ib], knots := all, nodes := #[0, all.size - 1], mid, pass }
  return out

/-- A border of a sheet: the side it is at, `0` and `1` of the first number and then the second. -/
def Skin.border (s : Skin) (side : Nat) (t : Float) : Pt :=
  match side with | 0 => s.at_ 0 t | 1 => s.at_ 1 t | 2 => s.at_ t 0 | _ => s.at_ t 1
def borderPar (side : Nat) (t : Float) : Array Float :=
  match side with | 0 => #[0, t] | 1 => #[1, t] | 2 => #[t, 0] | _ => #[t, 1]

/-- A part of a sheet's border, with places along it. -/
structure Rim where
  skin : Nat
  side : Nat
  a : Float
  b : Float
  pts : Array Pt
deriving Inhabited

def Rim.at_ (r : Rim) (skins : Array Skin) (t : Float) : Pt := (skins[r.skin]!).border r.side (r.a + (r.b - r.a) * t)

/-- The number on a curve nearest a point, from one near there. -/
def nearest (f : Path) (p : Pt) (t : Float) : Float := Id.run do
  let mut x := t
  for _ in [0:30] do
    let h := 1e-6
    let d := (f (x + h) - f (x - h)).smul (0.5 / h)
    let g := 1e-4; let m := f x
    let bend := (f (x + g) + f (x - g) - m.smul 2).smul (1 / (g * g))
    -- (With how it bends, else from far outside a tight bend the steps grow.)
    let k := d.dot d; let k' := k - (p - m).dot bend
    let e := (p - m).dot d / (if k' > 0.05 * k then k' else k)
    if !e.isFinite then return x
    x := max 0 (min 1 (x + max (-0.1) (min 0.1 e)))
    if e.abs < 1e-14 then break
  return x

/-- Every border, cut where another ends on it, so that two are the same all along or nowhere. -/
def rims (skins : Array Skin) (near : Float) : Array Rim := Id.run do
  let n := 32
  let make := fun (i side : Nat) (a b : Float) =>
    (⟨i, side, a, b, (Array.range (n + 1)).map fun k => (skins[i]!).border side (a + (b - a) * k.real / n.real)⟩ : Rim)
  let mut all : Array Rim := #[]
  for i in [0:skins.size] do
    for side in [0:4] do
      let r := make i side 0 1
      -- (One that is a point is none.)
      if r.pts.any fun p => (p - r.pts[0]!).len > 10 * near then all := all.push r
  let mut ends : Array Pt := #[]
  for r in all do
    for p in #[r.pts[0]!, r.pts[n]!] do
      if !ends.any fun q => (p - q).len < near then ends := ends.push p
  let mut out := #[]
  for r in all do
    let mut lo := r.pts[0]!; let mut hi := lo
    for p in r.pts do lo := lower lo p; hi := upper hi p
    let mut step := near
    for k in [1:n + 1] do step := max step (r.pts[k]! - r.pts[k - 1]!).len
    let g : Pt := ⟨step, step, step⟩
    let mut cuts : Array Float := #[]
    for p in ends do
      if !meets p p (lo - g) (hi + g) then continue
      let mut best := 0; let mut far := 1e300
      for k in [0:n + 1] do
        let d := (r.pts[k]! - p).len
        if d < far then far := d; best := k
      if far > step then continue
      let t := nearest ((skins[r.skin]!).border r.side) p (best.real / n.real)
      let q := r.at_ skins t
      if (q - p).len < near && (q - r.pts[0]!).len > 2 * near && (q - r.pts[n]!).len > 2 * near then
        if !cuts.any fun x => (r.at_ skins x - q).len < 2 * near then cuts := cuts.push t
    if cuts.isEmpty then out := out.push r
    else
      let l := (#[0.0] ++ cuts ++ #[1.0]).qsort (· < ·)
      for k in [1:l.size] do out := out.push (make r.skin r.side l[k - 1]! l[k]!)
  return out

/-- The borders of all sheets, those that are one curve as one. -/
def seams (skins : Array Skin) (size : Float) : Array Strand := Id.run do
  let near := size * 1e-7
  let todo := rims skins near
  let mut used := Array.replicate todo.size false
  let mut out := #[]
  for a in [0:todo.size] do
    if used[a]! then continue
    let r := todo[a]!
    let l := (Array.range 9).map fun k => r.pts[4 * k]!
    let curve : Path := r.at_ skins
    let side := r.side
    -- Of each that shares it, the number at each of its own.
    let mut own : Array (Nat × Nat × (Float → Float)) := #[(r.skin, side, fun t => r.a + (r.b - r.a) * t)]
    for b in [a + 1:todo.size] do
      if used[b]! then continue
      let q := todo[b]!
      let m := (Array.range 9).map fun k => q.pts[4 * k]!
      let fwd := (m[0]! - l[0]!).len < near && (m[8]! - l[8]!).len < near
      let back := (m[0]! - l[8]!).len < near && (m[8]! - l[0]!).len < near
      if !fwd && !back then continue
      let full := fun (t : Float) => q.a + (q.b - q.a) * t
      -- (One that begins where it ends can be either way.)
      let same := fun (flip : Bool) => (Array.range 9).all fun k => (m[if flip then 8 - k else k]! - l[k]!).len < near * 0.1
      if fwd && same false then own := own.push (q.skin, q.side, full); used := used.set! b true
      else if back && same true then own := own.push (q.skin, q.side, fun t => full (1 - t)); used := used.set! b true
      else
        -- The same curve at other numbers.
        let other : Path := q.at_ skins
        let find := fun (flip : Bool) (t : Float) =>
          let p := curve t
          -- (From the place of its own nearest.)
          let x := Id.run do
            let mut best := if flip then 1 - t else t; let mut far := (other best - p).len
            for k in [0:33] do
              let d := (q.pts[k]! - p).len
              if d < 0.5 * far then far := d; best := k.real / 32
            return best
          nearest other p x
        for flip in [false, true] do
          if !used[b]! && (if flip then back else fwd) then
            if (Array.range 9).all fun k => let t := k.real / 8; (other (find flip t) - curve t).len < near then
              own := own.push (q.skin, q.side, fun t => full (find flip t)); used := used.set! b true
    let wide := r.b - r.a
    let knot := fun (t : Float) =>
      let h := 1e-5
      let lo := max 0 (t - h); let hi := min 1 (t + h)
      (⟨curve t, (curve hi - curve lo).unit, own.foldl (fun acc (_, side, f) => acc ++ borderPar side (f t)) #[]⟩ : Knot)
    let num := fun (k : Knot) => ((if side < 2 then k.par[1]! else k.par[0]!) - r.a) / wide
    let mid := fun (k l : Knot) => some (knot ((num k + num l) / 2))
    let pass := fun (k l : Knot) (t : Float) (s : Skin) (u v : Float) =>
      let t0 := num k + t * (num l - num k)
      (root (fun x => let d := curve x[0]! - s.at_ x[1]! x[2]!; #[d.x, d.y, d.z]) #[t0, u, v] 0.5 (size * 1e-10)).map
        fun x => (knot x[0]!, x[1]!, x[2]!)
    -- (Thick enough that none of it is passed over.)
    out := out.push { owners := own.map (·.1), knots := (Array.range 33).map fun k => knot (k.real / 32), nodes := #[0, 32], mid, pass }
  return out

/-- A border that lies on a sheet it bounds not, all along, is one of its curves too. -/
def Strand.onto (s : Strand) (skins : Array Skin) (grids : Array Grid) (size : Float) : Strand := Id.run do
  let near := size * 1e-7
  let mut s := s
  let n := s.knots.size - 1
  let l := #[n / 2, n / 3, 0, n, 1, n - 1, n / 5, 2 * n / 3, 4 * n / 5].map fun i => (s.knots[i]!).p
  for j in [0:skins.size] do
    if s.owners.contains j then continue
    let g := grids[j]!; let k := skins[j]!
    let pad : Pt := ⟨near, near, near⟩
    if !meets l[0]! l[0]! (g.lo - pad) (g.hi + pad) then continue
    let find := fun (p : Pt) => Id.run do
      let mut best : Option (Float × Float) := none
      for c in g.cells do
        if meets p p (c.lo - pad) (c.hi + pad) then
          let (u, v) := k.foot p c.u c.v
          if (k.at_ u v - p).len < near then best := some (u, v); break
      return best
    if !(l.all fun p => (find p).isSome) then continue
    let add := fun (x : Knot) => match find x.p with
      | some (u, v) => { x with par := x.par.push u |>.push v }
      | none => { x with par := x.par.push 0 |>.push 0 }
    let old := s
    s := { s with
      owners := s.owners.push j
      knots := s.knots.map add
      mid := fun a b => (old.mid a b).map add
      pass := fun a b t q u v => (old.pass a b t q u v).map fun (x, u, v) => (add x, u, v) }
  return s

/-- The cubic half way between two knots. -/
def midway (a b : Knot) : Pt :=
  (a.p + b.p).smul 0.5 + (a.way - b.way).smul ((b.p - a.p).len / 8)

/-- The numbers of the point of a sheet nearest a place, which may be some way past its borders. -/
def Skin.footOut (s : Skin) (p : Pt) (u v : Float) : Float × Float := Id.run do
  let mut u := u; let mut v := v
  for _ in [0:40] do
    let (a, b) := s.step u v (p - s.at_ u v)
    if !(a.abs + b.abs < 1e3) then return (u, v)
    let k := min 1 (0.1 / (max a.abs b.abs + 1e-300))
    u := max (-0.5) (min 1.5 (u + k * a)); v := max (-0.5) (min 1.5 (v + k * b))
    if a.abs + b.abs < 1e-13 then break
  return (u, v)

/-- Cut where it passes any other sheet. -/
def Strand.cut (s : Strand) (skins : Array Skin) (grids : Array Grid) (size : Float) (lonely : Array Strand) : Strand := Id.run do
  let near := size * 1e-6
  let ends := s.nodes.map fun i => (s.knots[i]!).p
  -- For each step, the corners in it with how far along.
  let mut more : Array (Array (Float × Knot)) := Array.replicate s.knots.size #[]
  let mut seen := ends
  let mut hits := #[]
  -- Over a border no other sheet has, which may run along a face it only touches, what passes is
  -- told by a fence that stands on it.
  let mut fenced : Array Nat := #[]
  let mut also := #[]
  -- What it and each of its steps lie within.
  let boxes := (Array.range s.knots.size).map fun i =>
    if i = 0 then (default, default, 0.0) else
      let a := s.knots[i - 1]!; let b := s.knots[i]!
      let bulge := (midway a b - (a.p + b.p).smul 0.5).len * 1.5 + near
      let r : Pt := ⟨bulge, bulge, bulge⟩
      (lower a.p b.p - r, upper a.p b.p + r, bulge)
  let whole := (boxes.extract 1 boxes.size).foldl (fun (a, b) (c, d, _) => (lower a c, upper b d)) (s.knots[0]!.p, s.knots[0]!.p)
  for f in lonely do
    let j := f.owners[0]!
    if s.owners.contains j then continue
    let about := f.knots.foldl (fun (a, b) k => (lower a k.p, upper b k.p)) (f.knots[0]!.p, f.knots[0]!.p)
    let g := (about.2 - about.1).len * 0.5; let g : Pt := ⟨g, g, g⟩
    if !meets whole.1 whole.2 (about.1 - g) (about.2 + g) then continue
    -- (Its own steps, those that may be met.)
    let theirs := (Array.range f.knots.size).filterMap fun m =>
      if m = 0 then none else
        let x := f.knots[m - 1]!; let y := f.knots[m]!
        let w := (midway x y - (x.p + y.p).smul 0.5).len * 1.5
        let pad : Pt := ⟨w, w, w⟩
        let lo := lower x.p y.p - pad; let hi := upper x.p y.p + pad
        if meets whole.1 whole.2 lo hi then some (x, y, lo, hi) else none
    if theirs.isEmpty then continue
    let k := skins[j]!
    for i in [1:s.knots.size] do
      let a := s.knots[i - 1]!; let b := s.knots[i]!
      let d := b.p - a.p; let h := d.len
      let (from_, to, r) := boxes[i]!
      for (x, y, lo, hi) in theirs do
        if !meets from_ to lo hi then continue
        -- The numbers of the sheet go evenly along its border.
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
        hits := hits.push (j, z, max 0 (min 1 u), max 0 (min 1 v))
        seen := seen.push z.p
        more := more.modify i (·.push (along, z))
  for j in [0:skins.size] do
    if s.owners.contains j then continue
    let g := grids[j]!; let k := skins[j]!
    if !meets whole.1 whole.2 g.lo g.hi then continue
    let cells := g.cells.filter fun c => meets whole.1 whole.2 c.lo c.hi
    if cells.isEmpty then continue
    for i in [1:s.knots.size] do
      let (lo, hi, bulge) := boxes[i]!
      if !meets lo hi g.lo g.hi then continue
      let a := s.knots[i - 1]!; let b := s.knots[i]!
      let d := b.p - a.p; let h := d.len
      for c in cells do
        if !meets lo hi c.lo c.hi then continue
        -- Where the chord meets the patch's plane.
        let (su, sv) := k.rates c.u c.v
        let n := su.cross sv
        let dn := d.dot n
        let t := if dn.abs < 1e-9 * h * n.len then 0.5 else (c.p - a.p).dot n / dn
        -- (Less sure the more it goes along the patch, which leaves its plane by so much.)
        let slack := max c.low.abs c.high.abs * n.len / (dn.abs + 1e-300)
        if t < -0.5 - slack || t > 1.5 + slack then continue
        let t := if t < -0.5 || t > 1.5 then max 0 (min 1 t) else t
        let q := a.p + d.smul t - c.p
        let nn := 1 / (n.dot n)
        let u := (q.cross sv).dot n * nn; let v := (su.cross q).dot n * nn
        if u.abs * g.nu.real > 1.2 || v.abs * g.nv.real > 1.2 then continue
        let t := max 0 (min 1 t)
        let some (x, u, v) := s.pass a b t k (c.u + u) (c.v + v) | continue
        if u < -1e-8 || v < -1e-8 || u > 1 + 1e-8 || v > 1 + 1e-8 then continue
        let along := (x.p - a.p).dot d / (h * h)
        if along < -1e-6 || along > 1 + 1e-6 || (x.p - a.p - d.smul along).len > 2 * bulge then continue
        -- (Where it only grazes the sheet the place is known the less.)
        let sin := (x.way.dot (k.normal u v).unit).abs
        if sin < 1e-2 && fenced.contains j then continue
        -- (One that runs along it passes it nowhere, though every place would do.)
        if sin < 1e-4 && #[a.p, b.p].all (fun q => let (u, v) := k.footOut q u v; (k.at_ u v - q).len < size * 1e-8) then continue
        let blur := min ((if sin < 1e-6 then 1e-3 else 1e-4) * size) (max near (size * 3e-8 / (sin + 1e-9)))
        if seen.any fun p => (p - x.p).len < blur then
          -- (By a corner that is there already: with one sheet's passing another's may begin all the same.)
          if !(hits.any fun (i, y, _, _) => i = j && (y.p - x.p).len < blur) && !seen.any fun p => (p - x.p).len < size * 3e-8 then also := also.push (j, x, max 0 (min 1 u), max 0 (min 1 v))
          continue
        hits := hits.push (j, x, max 0 (min 1 u), max 0 (min 1 v))
        seen := seen.push x.p
        more := more.modify i (·.push (along, x))
  let mut knots : Array Knot := #[]
  let mut nodes : Array Nat := #[]
  for i in [0:s.knots.size] do
    for (_, x) in (more[i]!).qsort (fun a b => a.1 < b.1) do
      -- (One at a knot takes its place.)
      if !knots.isEmpty && (knots.back!.p - x.p).len < near && !nodes.contains (knots.size - 1) then knots := knots.pop
      nodes := nodes.push knots.size; knots := knots.push x
    let k := s.knots[i]!
    let isNode := s.nodes.contains i
    if !isNode && !knots.isEmpty && (knots.back!.p - k.p).len < near then continue
    if isNode then nodes := nodes.push knots.size
    knots := knots.push k
  return { s with knots, nodes, hits := s.hits ++ hits, near := s.near ++ also }

/-- Whether two sheets are on one surface somewhere: at some place of the first on the second, and
all about it (those that only touch, along a line it may be, part again off it). -/
def twins (a b : Skin) (ga gb : Grid) (size : Float) : Bool := Id.run do
  if !meets ga.lo ga.hi gb.lo gb.hi then return false
  let near := size * 1e-7
  let pad : Pt := ⟨near, near, near⟩
  let du := 0.3 / ga.nu.real; let dv := 0.3 / ga.nv.real
  -- The patches of the second each with how it looks there.
  let theirs := (gb.cells.filter fun d => meets d.lo d.hi (ga.lo - pad) (ga.hi + pad)).map fun d => (d, (b.normal d.u d.v).unit)
  for c in ga.cells do
    if !meets c.lo c.hi (gb.lo - pad) (gb.hi + pad) then continue
    let mine := (a.normal c.u c.v).unit
    let l := theirs.filter fun (d, n) => meets c.lo c.hi (d.lo - pad) (d.hi + pad) && (n.cross mine).len < 0.6
    if l.isEmpty then continue
    for (i, j) in #[(0.0, 0.0), (1, 1), (1, -1), (-1, 1), (-1, -1), (1, 0), (-1, 0), (0, 1), (0, -1)] do
      let u0 := c.u + i * du; let v0 := c.v + j * dv
      let p := a.at_ u0 v0
      if !meets p p (gb.lo - pad) (gb.hi + pad) then continue
      for (d, _) in l do
        if !meets p p (d.lo - pad) (d.hi + pad) then continue
        let (u, v) := b.foot p d.u d.v
        if (b.at_ u v - p).len < near && ((b.normal u v).unit.cross (a.normal u0 v0).unit).len < 1e-5 then
          let on := fun (x : Float × Float) =>
            let q := a.at_ (u0 + x.1 * du) (v0 + x.2 * dv)
            let (u, v) := b.footOut q u v
            (b.at_ u v - q).len < near
          if #[(1.0, 0.0), (-1, 0), (0, 1), (0, -1)].all on then return true
          break
  return false

/-- A curve on one of two such sheets, cut where it passes the other's borders. -/
def Strand.cutBy (s : Strand) (k : Skin) (g : Grid) (size : Float) : Strand := Id.run do
  let near := size * 1e-7
  -- The other's numbers along it, none where it is off that surface.
  let foot := fun (p : Pt) => Id.run do
    let mut best := g.cells[0]!; let mut far := 1e300
    for c in g.cells do
      let d := (c.p - p).len
      if d < far then far := d; best := c
    let (u, v) := k.footOut p best.u best.v
    if (k.at_ u v - p).len < near then return some (u, v) else return none
  let l := s.knots.map fun x => foot x.p
  let mut knots : Array Knot := #[s.knots[0]!]
  let mut nodes : Array Nat := #[0]
  for i in [1:s.knots.size] do
    let mut found : Array (Float × Knot) := #[]
    if let (some p, some q) := (l[i - 1]!, l[i]!) then
      for (f, other) in #[((fun (p : Float × Float) => p.1), (fun (p : Float × Float) => p.2)), (fun p => p.1 - 1, fun p => p.2),
          (fun p => p.2, fun p => p.1), (fun p => p.2 - 1, fun p => p.1)] do
        if (f p < -1e-8 && f q > 1e-8) || (f p > 1e-8 && f q < -1e-8) then
          let mut a := s.knots[i - 1]!; let mut b := s.knots[i]!
          let mut last := p; let mut x := 0.0; let mut y := 1.0
          for _ in [0:50] do
            let some m := s.mid a b | break
            let (u, v) := k.footOut m.p last.1 last.2
            last := (u, v)
            if (f last < 0) == (f p < 0) then a := m; x := (x + y) / 2 else b := m; y := (x + y) / 2
          if other last > -1e-8 && other last < 1 + 1e-8 then found := found.push (x, b)
    for (_, x) in found.qsort (fun a b => a.1 < b.1) do
      if (x.p - knots.back!.p).len < near * 10 then
        if !nodes.contains (knots.size - 1) then nodes := nodes.push (knots.size - 1)
      else nodes := nodes.push knots.size; knots := knots.push x
    let x := s.knots[i]!
    let isNode := s.nodes.contains i
    if !found.isEmpty && (x.p - knots.back!.p).len < near * 10 then
      if isNode then knots := knots.pop.push x
      continue
    if isNode then nodes := nodes.push knots.size
    knots := knots.push x
  return { s with knots, nodes }

/-- A corner put on a curve, if it is on it and is none yet. -/
def Strand.mark (s : Strand) (x : Knot) (size : Float) : Strand := Id.run do
  if s.nodes.any fun i => ((s.knots[i]!).p - x.p).len < size * 1e-5 then return s
  for i in [1:s.knots.size] do
    let a := s.knots[i - 1]!; let b := s.knots[i]!
    if holds #[a, b] x.p (size * 1e-6) && (x.p - a.p).dot (b.p - a.p) ≥ 0 && (x.p - b.p).dot (b.p - a.p) ≤ 0 then
      let way := if x.way.len == 0 then (b.p - a.p).unit else a.way.mix b.way (min 1 ((x.p - a.p).len / (b.p - a.p).len))
      let x := { x with way := way.unit }
      return { s with
        knots := s.knots.extract 0 i ++ #[x] ++ s.knots.extract i s.knots.size
        nodes := s.nodes.filter (· < i) ++ #[i] ++ (s.nodes.filter (· ≥ i)).map (· + 1) }
  return s

/-- How far a place is from a curve, where that is not far, with the place there and the knot after it. -/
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
    let some m := s.mid a b | break
    if (p - m.p).dot m.way * ((b.p - a.p).dot m.way) > 0 then a := m else b := m
    far := gap a b
  return (far, at_, a)

/-- A curve with a corner where another comes to its inside. -/
def Strand.met (s : Strand) (p : Pt) (size : Float) : Strand :=
  if s.nodes.any fun i => ((s.knots[i]!).p - p).len < size * 1e-5 then s else
    let (far, i, x) := s.off p
    if far > size * 1e-6 || (x.p - p).len > size * 1e-6 then s else
    if (x.p - (s.knots[i - 1]!).p).len < size * 1e-9 then { s with nodes := (s.nodes.push (i - 1)).qsort (· < ·) } else
    { s with
      knots := s.knots.extract 0 i ++ #[x] ++ s.knots.extract i s.knots.size
      nodes := s.nodes.filter (· < i) ++ #[i] ++ (s.nodes.filter (· ≥ i)).map (· + 1) }

/-- A part of a curve between two corners. -/
structure Piece where
  owners : Array Nat
  knots : Array Knot
  first : Nat
  last : Nat
deriving Inhabited

/-- Its knots made as many as keep the cubics between them on the curve. -/
def Strand.fine (s : Strand) (l : Array Knot) (tol : Float) : Array Knot := Id.run do
  let mut l := l
  for round in [0:9] do
    let mut out := #[l[0]!]
    let mut more := false
    for i in [1:l.size] do
      let a := l[i - 1]!; let b := l[i]!
      match s.mid a b with
      | some m =>
        if l.size < 5 || (m.p - midway a b).len > tol then out := out.push m; more := more || round < 8
      | none => pure ()
      out := out.push b
    l := out
    if !more then break
  return l

/-! ### Faces -/

/-- A sheet's part of an edge: whether the face looks along its normal, and whether the edge runs
with the face on its left as seen from outside. -/
structure Use where
  piece : Nat
  skin : Nat
  slot : Nat
  out : Bool
  fwd : Bool
deriving Inhabited

/-- Whether a face is on a sheet about a place, and which way it looks. -/
def lookAt (s : Skin) (side : Pt → Float) (u v h : Float) : Option Bool :=
  if u < 0 || v < 0 || u > 1 || v > 1 then none else
    let p := s.at_ u v
    let n := (s.normal u v).unit.smul h
    let a := side (p + n) < 0; let b := side (p - n) < 0
    if a == b then none else some b

/-- A sheet's side test that leaves what lies on one of the sheets before it to that one. -/
def leaves (skins : Array Skin) (same : Array Nat) (grids : Nat → Grid) (p : Pt) (size : Float) : Bool :=
  same.any fun i => Id.run do
    let s := skins[i]!
    let near := size * 1e-7
    for c in (grids i).cells do
      if meets p p (c.lo - ⟨near, near, near⟩) (c.hi + ⟨near, near, near⟩) then
        let (u, v) := s.foot p c.u c.v
        if (s.at_ u v - p).len < near && u > 0 && v > 0 && u < 1 && v < 1 then return true
    return false

/-- The first of some rising numbers that is so much, not at either end. -/
def placeOf (so : Array Float) (x : Float) : Nat := Id.run do
  for i in [1:so.size - 1] do
    if so[i]! ≥ x then return i
  return so.size - 2

/-- The cubic between two knots. -/
def cubic (a b : Knot) (t : Float) : Pt :=
  let l := (b.p - a.p).len; let s := 1 - t
  a.p.smul (s * s * (1 + 2 * t)) + b.p.smul (t * t * (3 - 2 * t)) + a.way.smul (l * t * s * s) - b.way.smul (l * t * t * s)

/-- How near a place on one piece the others that leave its corners come, those that run along it not counted. -/
def Piece.clear (p : Piece) (beside : Array Piece) (at_ : Pt) (size : Float) : Float := Id.run do
  let mut far := 1e300
  for q in beside do
    if !q.owners.any p.owners.contains then continue
    let mut d := 1e300; let mut best := 1; let mut along := 0.0
    for i in [1:q.knots.size] do
      let a := (q.knots[i - 1]!).p; let w := (q.knots[i]!).p - a
      let t := max 0 (min 1 ((at_ - a).dot w / (w.dot w + 1e-300)))
      let e := (at_ - (a + w.smul t)).len
      if e < d then d := e; best := i; along := t
    -- (Near by, from the cubic, whose chord may be as far from it as two curves are.)
    if d < size * 1e-3 && best < q.knots.size then
      let a := q.knots[best - 1]!; let b := q.knots[best]!
      let mut t := along
      for _ in [0:6] do
        let h := 1e-4
        let x := cubic a b (max 0 (t - h)); let y := cubic a b (min 1 (t + h))
        let w := y - x
        t := max 0 (min 1 (t + (at_ - cubic a b t).dot w / (w.dot w + 1e-300) * (min 1 (t + h) - max 0 (t - h))))
      d := (at_ - cubic a b t).len
    if d > size * 5e-8 then far := min far d
  return far

/-- The pieces at each piece's corners but itself. -/
def besides (pieces : Array Piece) (corners : Nat) : Array (Array Piece) := Id.run do
  let mut l : Array (Array Nat) := Array.replicate corners #[]
  for i in [0:pieces.size] do
    let p := pieces[i]!
    l := l.modify p.first (·.push i)
    if p.last != p.first then l := l.modify p.last (·.push i)
  let at_ := l
  return pieces.mapIdx fun i p => ((at_[p.first]! ++ at_[p.last]!).filter (· != i)).map fun k => pieces[k]!

/-- For each sheet a piece is on, what is to its left and right at three places: a face looking
along the sheet's normal or against it, or none. -/
def looksOf (skins : Array Skin) (side : Pt → Float) (p : Piece) (size : Float) (same : Array (Array Nat))
    (beside : Array Piece) : Array (Array (Option Bool × Option Bool)) := Id.run do
  let n := p.knots.size
  let mut len : Float := 0
  let mut so : Array Float := #[0]
  for k in [1:n] do len := len + ((p.knots[k]!).p - (p.knots[k - 1]!).p).len; so := so.push len
  let eps : Float := min (5e-4 * size) (0.02 * len)
  -- (Two that touch along the edge part by the square of the way off it: less than that.)
  let rise := max (2e-11 * size) (eps * eps / size * 0.02)
  let places := #[placeOf so (0.5 * len), placeOf so (0.36 * len), placeOf so (0.66 * len)]
  -- (Between two edges that close on each other there is but so much room.)
  let room := places.map fun k => 0.3 * p.clear beside (p.knots[k]!).p size
  return (Array.range p.owners.size).map fun slot =>
    let j := p.owners[slot]!
    let s := skins[j]!
    (places.zip room).map fun (at_, room) =>
      let k := p.knots[at_]!
      let u := k.par[2 * slot]!; let v := k.par[2 * slot + 1]!
      let d := (s.normal u v).unit.cross k.way
      let (a, b) := s.step u v d
      -- (By a fold of the sheet little of space is much of its numbers: no more than a part of those.)
      let eps := min (min eps room) (0.01 / (max a.abs b.abs))
      let rise := max (2e-11 * size) (min rise (eps * eps / size * 0.02))
      let see := fun (u v : Float) =>
        if !same[j]!.isEmpty && u ≥ 0 && v ≥ 0 && u ≤ 1 && v ≤ 1 && leaves skins same[j]! (fun i => skins[i]!.grid 1e300) (s.at_ u v) size then none
        else lookAt s side u v rise
      (see (u + eps * a) (v + eps * b), see (u - eps * a) (v - eps * b))

def usesOf (skins : Array Skin) (side : Pt → Float) (i : Nat) (p : Piece) (size : Float) (same : Array (Array Nat)) (beside : Array Piece) : Except String (Array Use) := do
  let mut out : Array Use := #[]
  let mut slot := 0
  for l in looksOf skins side p size same beside do
    let j := p.owners[slot]!
    -- (By most of the three places.)
    let x := l[0]!; let y := l[1]!; let z := l[2]!
    if !(x == y || x == z || y == z) then throw s!"a side that is not told, about {repr (p.knots[p.knots.size / 2]!).p}"
    let (left, right) := if x == y || x == z then x else y
    if left != right then
      if let some o := left then out := out.push ⟨i, j, slot, o, o⟩
      if let some o := right then out := out.push ⟨i, j, slot, o, !o⟩
    slot := slot + 1
  return out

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
    -- (The end too: at a tip the next begins elsewhere.)
    if let some x := k.back? then out := out.push (x.par[2 * e.slot]!, x.par[2 * e.slot + 1]!)
  return out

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

/-- The loops of one sheet's edges, each face's on its left, and the faces they bound. -/
def facesOf (skins : Array Skin) (pieces : Array Piece) (j : Nat) (out : Bool) (uses : Array Use) : Except String (Array Face) := do
  let s := skins[j]!
  let from_ := fun (e : Use) => let p := pieces[e.piece]!; if e.fwd then p.first else p.last
  let to := fun (e : Use) => let p := pieces[e.piece]!; if e.fwd then p.last else p.first
  let mut left := uses
  let mut loops : Array (Array Use) := #[]
  for _ in [0:uses.size] do
    let some e0 := left.back? | break
    left := left.pop
    let mut l := #[e0]
    for _ in [0:uses.size + 1] do
      let e := l.back!
      if to e = from_ e0 && !(left.any fun f => from_ f = to e) then break
      -- Of those that go on from here, the first round from the way back.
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
      for f in left do
        if from_ f = to e then
          let t := turn f
          if t < (best.map (·.2)).getD 1e300 then best := some (f, t)
      match best with
      | none => throw s!"a loop is open at {repr k.p} on sheet {j}"
      | some (f, _) =>
        if f.piece = e0.piece && f.fwd = e0.fwd then break
        l := l.push f
        left := left.filter fun g => !(g.piece = f.piece && g.fwd = f.fwd && g.slot = f.slot)
    loops := loops.push l
  let polys := loops.map fun l => let t := trail pieces l; (l, t, (if out then 1 else -1) * area t)
  let outer := polys.filter (·.2.2 > 0)
  let mut faces := outer.map fun (l, t, a) => ((⟨j, out, #[l]⟩ : Face), t, a)
  for (l, t, a) in polys do
    if a > 0 then continue
    let mut best : Option Nat := none
    for i in [0:faces.size] do
      let (_, t', a') := faces[i]!
      if within t' t[t.size / 3]! && a' > -a then
        let least := match best with | some b => (faces[b]!).2.2 | none => 1e300
        if a' < least then best := some i
    match best with
    | some b => faces := faces.modify b fun (f, t, a) => ({ f with loops := f.loops.push l }, t, a)
    | none => throw s!"a hole in no face of sheet {j}"
  return faces.map (·.1)

/-- Near enough to tell its sign: a third of the integral of `(x - c) · n` over a face. -/
def Net.third (n : Net) (f : Face) (c : Pt) : Float := Id.run do
  let s := n.skins[f.skin]!
  -- (Of long rows of points, some.)
  let polys := f.loops.map fun l => let t := trail n.pieces l; let k := t.size / 300 + 1; (Array.range ((t.size + k - 1) / k)).map fun i => t[i * k]!
  let k := 48
  let mut sum := 0.0
  for i in [0:k] do
    for j in [0:k] do
      let u := (i.real + 0.5) / k.real; let v := (j.real + 0.5) / k.real
      if (polys.foldl (fun b p => b != within p (u, v)) false) then
        sum := sum + (s.at_ u v - c).dot (s.normal u v)
  return (if f.out then 1 else -1) * sum / (3 * (k * k).real)

/-- The sheets as they are, each a face: turned to agree with one another along their edges. -/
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
  -- Over each edge the two go opposite ways, or one is turned over.
  let mut turned : Array (Option Bool) := Array.replicate skins.size none
  for first in [0:skins.size] do
    if turned[first]!.isSome then continue
    turned := turned.set! first (some true)
    for _ in [0:skins.size] do
      let mut moved := false
      for i in [0:pieces.size] do
        let a := uses[2 * i]!; let b := uses[2 * i + 1]!
        match turned[a.skin]!, turned[b.skin]! with
        | some x, none => turned := turned.set! b.skin (some (if a.fwd == b.fwd then !x else x)); moved := true
        | none, some x => turned := turned.set! a.skin (some (if a.fwd == b.fwd then !x else x)); moved := true
        | some x, some y => if (a.fwd == b.fwd) == (x == y) then throw "sheets that have no one side out"
        | none, none => pure ()
      if !moved then break
  let mut faces := #[]
  for j in [0:skins.size] do
    let out := turned[j]!.getD true
    let own := (uses.filter (·.skin = j)).map fun e => { e with out, fwd := e.fwd == out }
    faces := faces ++ (← facesOf skins pieces j out own)
  return faces

/-- For each sheet where the curves two sheets after it share with it begin: at what passes a border. -/
def startsOf (edges : Array Strand) (n : Nat) : Array (List (Nat × Array Float)) := Id.run do
  let mut starts : Array (List (Nat × Array Float)) := Array.replicate n []
  for t in edges do
    for (c, x, u, v) in t.hits ++ t.near do
      for slot in [0:t.owners.size] do
        let j := t.owners[slot]!
        let (a, b) := (x.par[2 * slot]!, x.par[2 * slot + 1]!)
        if j < c then starts := starts.modify j ((c, #[a, b, u, v]) :: ·)
        else starts := starts.modify c ((j, #[u, v, a, b]) :: ·)
  return starts

/-- The curves two sheets share, from where a border of either passes the other and from inside. -/
def shared (a b : Skin) (ga gb : Grid) (size : Float) : Array Strand :=
  if !meets ga.lo ga.hi gb.lo gb.hi then #[] else
    let skins := #[a, b]; let grids := #[ga, gb]
    let edges := (seams skins size).map fun t => t.cut skins grids size #[]
    crossing 0 1 a b ga gb size ((startsOf edges 2)[0]!.toArray.map (·.2))

/-- The curves of a shape cut at all their corners, the corners, its size, and for each sheet those
before it that are on one surface with it. -/
def Shape.cutUp (s : Shape) : Array Piece × Array Pt × Float × Array (Array Nat) := Id.run do
  let skins := s.skins
  let rough := skins.map fun k => k.grid 1e300
  let mut lo := rough[0]!.lo; let mut hi := rough[0]!.hi
  for g in rough do lo := lower lo g.lo; hi := upper hi g.hi
  let size := (hi - lo).len / 1.7320508
  let grids := skins.map fun k => k.grid (size / 16)
  let borders := seams skins size
  let mut same : Array (Array Nat) := Array.replicate skins.size #[]
  let mut cut := borders
  if !s.plain then
    let on := (borders.map fun t => Task.spawn fun _ => t.onto skins grids size).map Task.get
    -- (Those of one sheet alone, also where they lie on another that it may only touch there.)
    let lonely := (Array.range on.size).filterMap fun i => if borders[i]!.owners.size = 1 then some on[i]! else none
    let edges := (on.map fun t => Task.spawn fun _ => t.cut skins grids size lonely).map Task.get
    let starts := startsOf edges skins.size
    let mut jobs := #[]; let mut pairs := #[]
    for j in [0:skins.size] do
      for i in [0:j] do
        let a := grids[i]!; let b := grids[j]!
        if meets a.lo a.hi b.lo b.hi then
          pairs := pairs.push (i, j, Task.spawn fun _ => twins skins[i]! skins[j]! a b size || twins skins[j]! skins[i]! b a size)
    for (i, j, t) in pairs do
      if t.get then same := same.modify j (·.push i) else
        let l := (starts[i]!.filter (·.1 = j)).toArray.map (·.2)
        jobs := jobs.push (Task.spawn fun _ => (crossing i j skins[i]! skins[j]! grids[i]! grids[j]! size l).map fun t => Task.spawn fun _ => t.cut skins grids size lonely)
    cut := edges ++ ((jobs.map Task.get).flatten.map Task.get)
    -- Where a border on a sheet passes another, so does the curve those two share.
    let marks := edges.flatMap fun t => t.hits.flatMap fun (c, x, u, v) =>
      (Array.range t.owners.size).map fun slot => (t.owners[slot]!, c, x, #[x.par[2 * slot]!, x.par[2 * slot + 1]!], #[u, v])
    cut := cut.map fun t => if t.owners.size != 2 then t else
      let (a, b) := (t.owners[0]!, t.owners[1]!)
      marks.foldl (init := t) fun t (j, c, x, p, q) =>
        if j = a && c = b then t.mark { x with par := p ++ q } size
        else if j = b && c = a then t.mark { x with par := q ++ p } size else t
    let pals := (Array.range skins.size).map fun j => same[j]! ++ (Array.range skins.size).filter fun k => same[k]!.contains j
    let has := fun (l : Array Nat) (j : Nat) => l.contains j || l.any pals[j]!.contains
    -- A corner of one curve on the way of another that is on a sheet with it, or on its twin, is one of that too.
    let met := fun (cut : Array Strand) (from_ : Nat) =>
      let ends := (cut.extract from_ cut.size).flatMap fun t =>
        if t.owners.size < 2 || t.knots.isEmpty then #[] else t.nodes.map fun i => (t.owners.extract 0 2 ++ t.hits.map (·.1), (t.knots[i]!).p)
      (cut.map fun t =>
        Task.spawn fun _ => Id.run do
          let pad : Pt := ⟨size * 1e-3, size * 1e-3, size * 1e-3⟩
          let mut lo := (t.knots[0]!).p; let mut hi := lo
          for k in t.knots do lo := lower lo k.p; hi := upper hi k.p
          let mut t := t
          for (o, p) in ends do
            if meets p p (lo - pad) (hi + pad) && o.any (has t.owners) then t := t.met p size
          return t).map Task.get
    cut := met cut edges.size
    if same.any (!·.isEmpty) then
      -- (What two cross in along a border of one of them, the other its twin, is that border.)
      cut := (Array.range cut.size).filterMap fun i =>
        let t := cut[i]!
        if i < edges.size || t.owners.size != 2 then some t else
          let places := #[0.21, 0.5, 0.83].map fun (x : Float) => (t.knots[(x * (t.knots.size - 1).real).round.toUInt64.toNat]!).p
          if edges.any fun e => e.owners.size ≥ 2 && t.owners.all (has e.owners) && places.all fun p => (e.off p).1 < size * 1e-6 then none else some t
      cut := (cut.map fun t => Task.spawn fun _ =>
        (t.owners.flatMap fun j => pals[j]!).foldl (init := t) fun t k => if t.owners.contains k then t else t.cutBy skins[k]! grids[k]! size).map Task.get
      cut := met cut 0
  let mut corners : Array Pt := #[]
  let mut todo : Array (Task Piece) := #[]
  for t in cut do
    for i in [1:t.nodes.size] do
      let a := t.nodes[i - 1]!; let b := t.nodes[i]!
      let l := t.knots.extract a (b + 1)
      let mut ids : Array Nat := #[]
      for k in #[l[0]!, l.back!] do
        let p := k.p
        -- (Where a crossing ends is known the less the flatter the two cross.)
        let short := t.owners.size = 2 && t.hits.isEmpty
        let there := match corners.findIdx? fun q => (p - q).len < size * 1e-6 with
          | some k => some k
          | none => if short then corners.findIdx? fun q => (p - q).len < size * 1e-5 else none
        match there with
        | some k => ids := ids.push k
        | none => ids := ids.push corners.size; corners := corners.push p
      let (f, e) := (ids[0]!, ids[1]!)
      let mut length := 0.0
      for k in [1:l.size] do length := length + ((l[k]!).p - (l[k - 1]!).p).len
      if f = e && length < size * 1e-4 then continue
      todo := todo.push (Task.spawn fun _ => ⟨t.owners, t.fine l (size * 1e-8), f, e⟩)
  let pieces := todo.map Task.get
  -- A border no other sheet has may run over some that are together one face: a part of it on each.
  let pieces := if s.plain then pieces else (pieces.map fun p => if p.owners.size != 1 then .pure p else Task.spawn fun _ => Id.run do
    let n := p.knots.size - 1
    let l := #[n / 2, n / 3, 2 * n / 3, n / 5, 4 * n / 5].map fun i => (p.knots[i]!).p
    let pad : Pt := ⟨size * 1e-7, size * 1e-7, size * 1e-7⟩
    let mut p := p
    for j in [0:skins.size] do
      let g := grids[j]!
      if p.owners.contains j || !meets l[0]! l[0]! (g.lo - pad) (g.hi + pad) then continue
      if l.all fun q => (on g skins[j]! q size).isSome then p := join p j
    return p).map Task.get
  if !same.any (!·.isEmpty) then return (pieces, corners, size, same)
  -- Pieces found twice, on one of two such sheets and on the other, are one, on all of them.
  let mut out : Array Piece := #[]
  let half := fun (p : Piece) => Id.run do
    let mut len := 0.0
    for k in [1:p.knots.size] do len := len + ((p.knots[k]!).p - (p.knots[k - 1]!).p).len
    let mut go := 0.0
    for k in [1:p.knots.size] do
      let a := p.knots[k - 1]!; let b := p.knots[k]!; let h := (b.p - a.p).len
      if go + h ≥ len / 2 then return a.p.mix b.p ((len / 2 - go) / h)
      go := go + h
    return p.knots[0]!.p
  let mut halves : Array Pt := #[]
  let pals := (Array.range skins.size).map fun j => same[j]! ++ (Array.range skins.size).filter fun k => same[k]!.contains j
  for p in pieces do
    let h := half p
    let mut found := false
    for i in [0:out.size] do
      let q := out[i]!
      if ((q.first = p.first && q.last = p.last) || (q.first = p.last && q.last = p.first)) && (halves[i]! - h).len < size * 1e-4 &&
          p.owners.all (fun j => q.owners.contains j || pals[j]!.any q.owners.contains) then
        found := true
        -- (Those only the second is on, with their numbers at the first's knots.)
        let mut q := q
        for j in p.owners do
          if !q.owners.contains j then q := join q j
        out := out.set! i q
        break
    if !found then out := out.push p; halves := halves.push h
  -- And one on a sheet is on each that is on one surface with it there.
  for i in [0:out.size] do
    for j in (out[i]!).owners do
      for k in pals[j]! do
        let q := out[i]!
        if !q.owners.contains k then
          let m := (q.knots[q.knots.size / 2]!).p
          if (on grids[k]! skins[k]! m size).isSome then out := out.set! i (join q k)
  return (out, corners, size, same)
where
  on (g : Grid) (s : Skin) (p : Pt) (size : Float) : Option (Float × Float) := Id.run do
    let near := size * 1e-7
    let mut best : Option Patch := none; let mut far := 1e300
    for c in g.cells do
      let d := (c.p - p).len
      if d < far then far := d; best := some c
    let some c := best | return none
    let (u, v) := s.foot p c.u c.v
    if (s.at_ u v - p).len < near then return some (u, v) else return none
  join (q : Piece) (k : Nat) : Piece :=
    let s := s.skins[k]!
    let size := 1.0
    let g := s.grid 1e300
    { q with
      owners := q.owners.push k
      knots := q.knots.map fun x =>
        let (u, v) := ((on g s x.p (size * 1e3)).getD (0, 0))
        { x with par := x.par.push u |>.push v } }

def Shape.net (s : Shape) : Except String Net := do
  let skins := s.skins
  let (pieces, corners, size, same) := s.cutUp
  if s.plain then
    let faces ← wholes skins pieces
    let net : Net := ⟨skins, pieces, corners, faces, size⟩
    let v := faces.foldl (fun v f => v + net.third f (corners[0]?.getD ⟨0, 0, 0⟩)) 0
    if v > 0 then return net
    return { net with faces := faces.map fun f => { f with out := !f.out, loops := f.loops.map fun l => (l.map fun e => { e with out := !e.out, fwd := !e.fwd }).reverse } }
  let near := besides pieces corners.size
  let uses := ((pieces.mapIdx fun i p => Task.spawn fun _ => usesOf skins s.side i p size same near[i]!).map Task.get)
  let uses ← uses.mapM id
  let all := uses.flatten
  let mut faces := #[]
  for j in [0:skins.size] do
    for out in [true, false] do
      let own := all.filter fun e => e.skin = j && e.out == out
      if !own.isEmpty then faces := faces ++ (← facesOf skins pieces j out own)
  if faces.isEmpty then throw "nothing is left of it"
  return ⟨skins, pieces, corners, faces, size⟩

/-- What there is about a place, for finding what went wrong there. -/
def Shape.about (s : Shape) (p : Pt) (r : Float) : String := Id.run do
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
  let near := besides pieces corners.size
  for i in [0:pieces.size] do
    let e := pieces[i]!
    if e.knots.any fun k => (k.p - p).len < r then
      let u := match usesOf s.skins s.side i e size same near[i]! with
        | .ok l => toString (l.map fun (u : Use) => (u.skin, u.out, u.fwd))
        | .error w => w
      out := out ++ s!"{e.owners}: {e.first} {repr e.knots[0]!.p} to {e.last} {repr e.knots.back!.p} of {e.knots.size}: {u} {e.knots[0]!.par} {e.knots.back!.par} {looksOf s.skins s.side e size same near[i]!}\n"
  return out

/-! ### Written as STEP -/
open Step (W put ref refs tf)

/-- A number in decimals, to 10⁻¹³. -/
def dec (x : Float) : String :=
  let a := x.abs
  if a ≥ 1e5 || x.isNaN then Step.real (Iv.ofRat (floatRat x)) else
    let n := (a * 1e13).round.toUInt64.toNat
    let part := toString (n % 10000000000000)
    (if x < 0 && n > 0 then "-" else "") ++ toString (n / 10000000000000) ++ "." ++ "".pushn '0' (13 - part.length) ++ part

def triple (p : Pt) : String := "(" ++ dec p.x ++ "," ++ dec p.y ++ "," ++ dec p.z ++ ")"
def point (p : Pt) : W Nat := put ("CARTESIAN_POINT(''," ++ triple p ++ ")")
def frame (o z : Pt) : W Nat := do
  let x := z.across
  let d ← put ("DIRECTION(''," ++ triple z ++ ")")
  let e ← put ("DIRECTION(''," ++ triple x ++ ")")
  put ("AXIS2_PLACEMENT_3D(''," ++ ref (← point o) ++ "," ++ ref d ++ "," ++ ref e ++ ")")

/-- The numbers that take the values of a polynomial at `0, 1/d, …, 1` to its Bézier heights. -/
def bezier (d : Nat) : Array (Array Float) := Id.run do
  let choose := fun (n k : Nat) => Id.run do
    let mut c := 1.0
    for i in [0:k] do c := c * (n - i).real / (i + 1).real
    return c
  let basis := (Array.range (d + 1)).map fun i =>
    let t := i.real / d.real
    (Array.range (d + 1)).map fun k => choose d k * t.pow k.real * (1 - t).pow (d - k).real
  let cols := (Array.range (d + 1)).map fun c =>
    (solve (basis.mapIdx fun r row => row.push (if r = c then 1 else 0))).getD #[]
  return (Array.range (d + 1)).map fun r => cols.map (·[r]!)

/-- Splines through a sheet, of degree five on patches as small as it takes, over the part of it
between two numbers each way. -/
def patches (s : Skin) (u0 u1 v0 v1 tol : Float) : W Nat := do
  let at_ := fun (u v : Float) => s.at_ (u0 + (u1 - u0) * u) (v0 + (v1 - v0) * v)
  let d := 5
  let m := bezier d
  -- How far off a row of curves is with so many parts.
  let off := fun (f : Float → Float → Pt) (n : Nat) => Id.run do
    let mut bad := 0.0
    for j in [0:7] do
      let v := j.real / 6
      for i in [0:n] do
        let l := (Array.range (d + 1)).map fun k => f ((i.real + k.real / d.real) / n.real) v
        for t in #[0.09, 0.5, 0.91] do
          -- (Lagrange's.)
          let mut p : Pt := ⟨0, 0, 0⟩
          for a in [0:d + 1] do
            let mut w := 1.0
            for b in [0:d + 1] do if b != a then w := w * (t * d.real - b.real) / (a.real - b.real)
            p := p + (l[a]!).smul w
          bad := max bad (p - f ((i.real + t) / n.real) v).len
    return bad
  let count := fun (f : Float → Float → Pt) => Id.run do
    let mut n := 1
    for _ in [0:7] do
      if off f n < tol then break
      n := 2 * n
    return n
  let nu := count at_; let nv := count fun v u => at_ u v
  if nu * nv > 8192 then throw "a sheet too crumpled to write"
  let pts := (Array.range (d * nu + 1)).map fun i => (Array.range (d * nv + 1)).map fun j =>
    at_ (i.real / (d * nu).real) (j.real / (d * nv).real)
  -- Heights one way, then the other.
  let turn := fun (l : Array Pt) (n : Nat) => Id.run do
    let mut out := l
    for i in [0:n] do
      for r in [1:d] do
        let mut p : Pt := ⟨0, 0, 0⟩
        for c in [0:d + 1] do p := p + (l[d * i + c]!).smul (m[r]!)[c]!
        out := out.set! (d * i + r) p
    return out
  let rows := pts.map fun l => turn l nv
  let cols := (Array.range (d * nv + 1)).map fun j => turn (rows.map (·[j]!)) nu
  let mut net : Array String := #[]
  for i in [0:d * nu + 1] do
    let mut l := #[]
    for j in [0:d * nv + 1] do l := l.push (← point (cols[j]!)[i]!)
    net := net.push (refs l.toList)
  let knots := fun (n : Nat) (a b : Float) =>
    ("(" ++ String.intercalate "," ((List.range (n + 1)).map fun i => if i = 0 || i = n then "6" else "5") ++ ")",
     "(" ++ String.intercalate "," ((List.range (n + 1)).map fun i => dec (a + (b - a) * i.real / n.real)) ++ ")")
  let (mu, ku) := knots nu u0 u1; let (mv, kv) := knots nv v0 v1
  put ("B_SPLINE_SURFACE_WITH_KNOTS('',5,5,(" ++ String.intercalate "," net.toList ++
    "),.UNSPECIFIED.,.F.,.F.,.F.," ++ mu ++ "," ++ mv ++ "," ++ ku ++ "," ++ kv ++ ",.UNSPECIFIED.)")

def Net.body (n : Net) : W (List Nat) := do
  let vertices ← n.corners.mapM fun p => do put ("VERTEX_POINT(''," ++ ref (← point p) ++ ")")
  let used := (n.faces.flatMap fun f => f.loops.flatten.map (·.piece))
  let mut marks := Array.replicate n.pieces.size false
  for i in used do marks := marks.set! i true
  let mut edges := Array.replicate n.pieces.size 0
  for i in [0:n.pieces.size] do
    if marks[i]! then
      let p := n.pieces[i]!
      let k := p.knots
      let k := k.modify 0 fun x => { x with p := n.corners[p.first]! }
      let k := k.modify (k.size - 1) fun x => { x with p := n.corners[p.last]! }
      let mut poles := #[k[0]!.p]; let mut ts := #[0.0]
      for j in [1:k.size] do
        let a := k[j - 1]!; let b := k[j]!
        let h := (b.p - a.p).len
        poles := poles.push (a.p + a.way.smul (h / 3)) |>.push (b.p - b.way.smul (h / 3))
        ts := ts.push (ts.back! + h)
      poles := poles.push k.back!.p
      let l ← poles.mapM point
      let c ← put ("B_SPLINE_CURVE_WITH_KNOTS('',3," ++ refs l.toList ++ ",.UNSPECIFIED.,.F.,.F.,(" ++
        String.intercalate "," ((List.range ts.size).map fun i => if i = 0 || i = ts.size - 1 then "4" else "2") ++ "),(" ++
        String.intercalate "," (ts.toList.map dec) ++ "),.UNSPECIFIED.)")
      edges := edges.set! i (← put ("EDGE_CURVE(''," ++ ref vertices[p.first]! ++ "," ++ ref vertices[p.last]! ++ "," ++ ref c ++ ",.T.)"))
  -- Faces, and those that share an edge together.
  let mut made : Array (Nat × (Pt → Float) × Array Nat) := #[]
  for f in n.faces do
    let s := n.skins[f.skin]!
    let mut bounds : List Nat := []
    for l in f.loops do
      let o ← Step.loop (l.toList.map fun e => (edges[e.piece]!, e.fwd))
      bounds := bounds ++ [← put ((if bounds.isEmpty then "FACE_OUTER_BOUND(''," else "FACE_BOUND(''," ) ++ ref o ++ ",.T.)")]
    let t := trail n.pieces (f.loops[0]!)
    let surface ← match s.form with
      | .spline =>
        let lo := fun (g : Float × Float → Float) => max 0 ((t.foldl (fun m x => min m (g x)) 1) - 1e-3)
        let hi := fun (g : Float × Float → Float) => min 1 ((t.foldl (fun m x => max m (g x)) 0) + 1e-3)
        patches s (lo (·.1)) (hi (·.1)) (lo (·.2)) (hi (·.2)) (n.size * 1e-8)
      | .plane o z => put ("PLANE(''," ++ ref (← frame o z) ++ ")")
      | .cyl o z r => put ("CYLINDRICAL_SURFACE(''," ++ ref (← frame o z) ++ "," ++ dec r ++ ")")
      | .cone o z r k =>
        let (o, z, k) := if k < 0 then (o, -z, -k) else (o, z, k)
        put ("CONICAL_SURFACE(''," ++ ref (← frame o z) ++ "," ++ dec r ++ "," ++ dec k.atan ++ ")")
      | .ball o r => put ("SPHERICAL_SURFACE(''," ++ ref (← frame o ⟨0, 0, 1⟩) ++ "," ++ dec r ++ ")")
      | .ring o z R r => put ("TOROIDAL_SURFACE(''," ++ ref (← frame o z) ++ "," ++ dec R ++ "," ++ dec r ++ ")")
    -- (The plain ones' own way out may not be the sheet's.)
    let (u, v) := t[t.size / 3]!
    let u := max 1e-3 (min 0.999 u); let v := max 1e-3 (min 0.999 v)
    let sense := match s.form.normal (s.at_ u v) with
      | some m => (m.dot (s.normal u v) > 0) == f.out
      | none => f.out
    let e ← put ("ADVANCED_FACE(''," ++ refs bounds ++ "," ++ ref surface ++ "," ++ tf sense ++ ")")
    made := made.push (e, n.third f, f.loops.flatten.map (·.piece))
  let mut group := Array.range made.size
  for _ in [0:made.size] do
    let mut moved := false
    let mut least := Array.replicate n.pieces.size made.size
    for i in [0:made.size] do
      for p in (made[i]!).2.2 do least := least.modify p (min group[i]!)
    for i in [0:made.size] do
      for p in (made[i]!).2.2 do
        if least[p]! < group[i]! then group := group.set! i least[p]!; moved := true
    if !moved then break
  let mut solids : Array (Nat × Float) := #[]
  let mut hollows : Array (Nat × Float) := #[]
  for g in [0:made.size] do
    let own := (Array.range made.size).filter fun i => group[i]! = g
    if own.isEmpty then continue
    -- (About a place on it: from far off what is thin would be lost.)
    let c := ((made[own[0]!]!).2.2[0]?.map fun p => ((n.pieces[p]!).knots[0]!).p).getD ⟨0, 0, 0⟩
    let v := own.foldl (fun s i => s + (made[i]!).2.1 c) 0
    let sh ← put ("CLOSED_SHELL(''," ++ refs (own.toList.map fun i => (made[i]!).1) ++ ")")
    if v > 0 then solids := solids.push (sh, v) else hollows := hollows.push (sh, v)
  if solids.isEmpty then throw "a shell inside out"
  if hollows.size > 0 && solids.size > 1 then throw "hollows among more solids than one"
  if hollows.isEmpty then solids.toList.mapM fun (s, _) => put ("MANIFOLD_SOLID_BREP(''," ++ ref s ++ ")")
  else
    let l ← hollows.mapM fun (h, _) => put ("ORIENTED_CLOSED_SHELL('',*," ++ ref h ++ ",.T.)")
    return [← put ("BREP_WITH_VOIDS(''," ++ ref (solids[0]!).1 ++ "," ++ refs l.toList ++ ")")]

def Shape.step (s : Shape) (name : String) : Except String String := do
  Step.wrap name (← s.net).body

/-! ### Plain solids -/

/-- A frame: where from, and its three ways. -/
structure Frame where
  o : Pt := ⟨0, 0, 0⟩
  x : Pt := ⟨1, 0, 0⟩
  y : Pt := ⟨0, 1, 0⟩
  z : Pt := ⟨0, 0, 1⟩
deriving Inhabited
namespace Frame
def at_ (f : Frame) (a b c : Float) : Pt := f.o + f.x.smul a + f.y.smul b + f.z.smul c
def put (f : Frame) (p : Pt) : Pt := f.at_ p.x p.y p.z
def way (f : Frame) (p : Pt) : Pt := f.x.smul p.x + f.y.smul p.y + f.z.smul p.z
def back (f : Frame) (p : Pt) : Pt := let d := p - f.o; ⟨d.dot f.x, d.dot f.y, d.dot f.z⟩
def unway (f : Frame) (d : Pt) : Pt := ⟨d.dot f.x, d.dot f.y, d.dot f.z⟩
/-- About an axis from `o` along `z`. (Its first way is none in particular, as what begins there
would lie on some plane of symmetry else.) -/
def along (o z : Pt) : Frame :=
  let z := z.unit; let a := z.across; let b := z.cross a
  let x := a.smul 0.7390851 + b.smul (1 - 0.7390851 * 0.7390851).sqrt
  ⟨o, x, z.cross x, z⟩
end Frame

/-- A flat sheet about `o`, of half sides `u` and `w`. -/
def flat (o u w : Pt) : Skin := ⟨fun s t => o + u.smul (2 * s - 1) + w.smul (2 * t - 1), .plane o (u.cross w).unit⟩

def halfSpace (o out : Pt) (reach : Float) : Shape :=
  let n := out.unit; let x := n.across; let y := n.cross x
  ⟨#[flat o (x.smul reach) (y.smul reach)], fun p => (p - o).dot n, false⟩

/-- A box in a frame. -/
def boxIn (f : Frame) (lo hi : Pt) : Shape :=
  let m := (lo + hi).smul 0.5; let h := (hi - lo).smul 0.5
  let face := fun (a b c : Pt) (ha hb hc s : Float) => flat (f.put m + a.smul (s * ha)) (b.smul hb) (c.smul hc)
  ⟨#[face f.x f.y f.z h.x h.y h.z 1, face f.x f.y f.z h.x h.y h.z (-1), face f.y f.z f.x h.y h.z h.x 1,
     face f.y f.z f.x h.y h.z h.x (-1), face f.z f.x f.y h.z h.x h.y 1, face f.z f.x f.y h.z h.x h.y (-1)],
   fun p => let d := f.back p - m; max (d.x.abs - h.x) (max (d.y.abs - h.y) (d.z.abs - h.z)), false⟩

def box (lo hi : Pt) : Shape := boxIn {} lo hi

/-- What a row of points in the half plane `(r, z)` turns into: straight between them, or round a
middle. Each step is a sheet to each half turn. -/
inductive Turned where
  | line (a b : Float × Float)
  /-- round `c`, from one angle to another -/
  | arc (c : Float × Float) (r t0 t1 : Float)

def Turned.skins (f : Frame) (g : Turned) : Array Skin :=
  #[0.0, 1.0].map fun half =>
    let spin := fun (r z u : Float) => let t := pi * (u + half); f.at_ (r * t.cos) (r * t.sin) z
    match g with
    | .line (r0, z0) (r1, z1) =>
      let form : Form := if z0 == z1 then .plane (f.at_ 0 0 z0) f.z
        else if r0 == r1 then .cyl f.o f.z r0 else .cone (f.at_ 0 0 z0) f.z r0 ((r1 - r0) / (z1 - z0))
      ⟨fun u v => spin (r0 + (r1 - r0) * v) (z0 + (z1 - z0) * v) u, form⟩
    | .arc (c, d) r t0 t1 =>
      let form : Form := if c == 0 then .ball (f.at_ 0 0 d) r else .ring (f.at_ 0 0 d) f.z c r
      ⟨fun u v => let t := t0 + (t1 - t0) * v; spin (c + r * t.cos) (d + r * t.sin) u, form⟩

/-- A cylinder about an axis from one end to the other. -/
def rod (a b : Pt) (r : Float) : Shape :=
  let f := Frame.along a (b - a); let h := (b - a).len
  ⟨#[Turned.line (0, 0) (r, 0), .line (r, 0) (r, h), .line (r, h) (0, h)].flatMap (·.skins f),
   fun p => let q := f.back p; max ((q.x * q.x + q.y * q.y).sqrt - r) (max (-q.z) (q.z - h)), false⟩

def ball (o : Pt) (r : Float) : Shape :=
  ⟨(Turned.arc (0, 0) r (-pi / 2) (pi / 2)).skins { o }, fun p => (p - o).len - r, false⟩


/-! ### Curves and sheets of them -/

def line (a b : Pt) : Path := fun t => a.mix b t

/-- The curve of Bézier's with these points. -/
def bez (l : Array Pt) : Path := fun t => Id.run do
  let mut l := l
  for _ in [1:l.size] do
    l := (Array.range (l.size - 1)).map fun i => (l[i]!).mix l[i + 1]! t
  return l[0]!

/-- The spline of degree `d` on its knots, by the span `k` holds (so that it is one polynomial on
each part between two knots, and beyond). -/
def spline (d : Nat) (knots : Array Float) (l : Array Pt) (k : Nat) : Path := fun t => Id.run do
  let mut q := (Array.range (d + 1)).map fun j => l[j + k - d]!
  for r in [1:d + 1] do
    for j' in [0:d + 1 - r] do
      let j := d - j'
      let a := knots[j + k - d]!; let b := knots[j + 1 + k - r]!
      q := q.set! j ((q[j - 1]!).mix q[j]! ((t - a) / (b - a)))
  return q[d]!

/-- The points of Bézier's of a span of a spline: each is the spline's own at so many of the one end
and the rest of the other. -/
def spanPoints (d : Nat) (knots : Array Float) (l : Array Pt) (k : Nat) : Array Pt := Id.run do
  let a := knots[k]!; let b := knots[k + 1]!
  let mut c : Array Pt := #[]
  for m in [0:d + 1] do
    let mut q := (Array.range (d + 1)).map fun j => l[j + k - d]!
    for r in [1:d + 1] do
      let t := if r ≤ m then b else a
      for j' in [0:d + 1 - r] do
        let j := d - j'
        let s := knots[j + k - d]!; let e := knots[j + 1 + k - r]!
        q := q.set! j ((q[j - 1]!).mix q[j]! ((t - s) / (e - s)))
    c := c.push q[d]!
  return c

/-- A span over 0 to 1, as the numbers by each power: the differences of those, times how many ways. -/
def spanPowers (d : Nat) (knots : Array Float) (l : Array Pt) (k : Nat) : Array Pt := Id.run do
  let mut c := spanPoints d knots l k
  let mut out : Array Pt := #[]
  let mut ways := 1.0
  for m in [0:d + 1] do
    out := out.push ((c[0]!).smul ways)
    c := (Array.range (c.size - 1)).map fun i => c[i + 1]! - c[i]!
    ways := ways * (d - m).real / (m + 1).real
  return out

/-- Bernstein's polynomials of a degree. -/
def shares (d : Nat) (t : Float) : Array Float := Id.run do
  let mut w : Array Float := Array.replicate (d + 1) 1
  let mut x := 1.0
  for m in [1:d + 1] do
    x := x * t * (d + 1 - m).real / m.real
    w := w.set! m x
  let mut y := 1.0
  for m in [1:d + 1] do
    y := y * (1 - t)
    w := w.modify (d - m) (· * y)
  return w

/-- The sheet with these points of Bézier's. -/
def bezierNet (c : Array (Array Pt)) (u v : Float) : Pt := Id.run do
  let a := shares (c.size - 1) u; let b := shares (c[0]!.size - 1) v
  let mut x := 0.0; let mut y := 0.0; let mut z := 0.0
  for i in [0:a.size] do
    let row := c[i]!; let s := a[i]!
    for j in [0:b.size] do
      let p := row[j]!; let k := s * b[j]!
      x := x + k * p.x; y := y + k * p.y; z := z + k * p.z
  return ⟨x, y, z⟩

def powersFrom (c : Array Pt) (t x y z : Float) : Nat → Pt
  | 0 => ⟨x, y, z⟩
  | i + 1 => let q := c[i]!; powersFrom c t (x * t + q.x) (y * t + q.y) (z * t + q.z) i
def powers (c : Array Pt) (t : Float) : Pt := powersFrom c t 0 0 0 c.size

/-- A part of a curve, over the whole of 0 to 1. -/
def Path.part (f : Path) (a b : Float) : Path := fun t => f (a + (b - a) * t)

/-- The spans of a spline that are not empty, each from 0 to 1. -/
def spans (d : Nat) (knots : Array Float) (l : Array Pt) : Array Path :=
  let all := ((Array.range l.size).filter fun k => k ≥ d && knots[k + 1]! > knots[k]!).map (spanPowers d knots l)
  all.map powers

/-- A closed even spline through its points round. -/
def closedSpans (d : Nat) (l : Array Pt) : Array Path :=
  let n := l.size
  let m := l ++ l.extract 0 d
  let m := if m.size < n + d then m ++ l.extract 0 (n + d - m.size) else m
  let knots := (Array.range (n + 2 * d + 1)).map fun i => i.real
  let all := (Array.range n).map fun i => spanPowers d knots m (i + d)
  all.map powers

/-- How a curve goes at a number. -/
def Path.rate (f : Path) (t : Float) : Pt :=
  let h := 1e-3
  ((f (t + h) - f (t - h)).smul 8 - (f (t + 2 * h) - f (t - 2 * h))).smul (1 / (12 * h))
/-- The way to the right of a curve, looking against `z`: out, from one that goes round it. -/
def Path.out (f : Path) (z : Pt := ⟨0, 0, 1⟩) : Path := fun t => ((f.rate t).cross z).unit
/-- The curve that far to the right of it. -/
def Path.beside (f : Path) (d : Float) (z : Pt := ⟨0, 0, 1⟩) : Path := fun t => f t + (f.out z t).smul d

/-- The straight lines between two curves, at the same numbers of each. -/
def ruled (a b : Path) (form : Form := .spline) : Skin := ⟨fun u v => (a u).mix (b u) v, form⟩

/-- A flat face a closed row of curves bounds, all of which is seen from `c`, as a part to each. -/
def lid (c : Pt) (l : Array Path) : Array Skin :=
  let n := Id.run do
    let mut n : Pt := ⟨0, 0, 0⟩
    for f in l do for i in [0:8] do
      n := n + (f (i.real / 8) - c).cross (f ((i + 1).real / 8) - c)
    return n.unit
  l.map fun f => ruled (fun _ => c) f (.plane c n)

/-- A section carried along a path: `f` the place for each part of it, the next going on from the
last, and the section of curves in the numbers of that place. Flat ends. -/
def carried (f : Array (Float → Frame)) (sec : Array Path) (middle : Pt := ⟨0, 0, 0⟩) : Shape :=
  let walls := f.flatMap fun f => sec.map fun g => (⟨fun u v => (f v).put (g u), .spline⟩ : Skin)
  let end_ := fun (p : Frame) => lid (p.put middle) (sec.map fun g u => p.put (g u))
  ⟨walls ++ end_ (f[0]! 0) ++ end_ (f.back! 1), fun _ => 1, true⟩

/-- The curves of a polygon, and of a circle in as many parts. -/
def sides (l : Array Pt) : Array Path := l.mapIdx fun i p => line p l[(i + 1) % l.size]!
def round (r : Float) (n : Nat := 2) (c : Pt := ⟨0, 0, 0⟩) : Array Path :=
  (Array.range n).map fun i t => let a := 2 * pi * (i.real + t) / n.real; c + ⟨r * a.cos, r * a.sin, 0⟩

/-- What is under a sheet over a rectangle, in parts: the sheet's own cuts each way, and the floor. -/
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

/-- The sheets of a spline of two numbers, a row of them to each span of the first. -/
def splineNet (d e : Nat) (us vs : Array Float) (net : Array (Array Pt)) : Array (Array Skin) :=
  let spans := fun (d : Nat) (k : Array Float) (n : Nat) => (Array.range n).filter fun i => i ≥ d && k[i + 1]! > k[i]!
  let rows := (Array.range net[0]!.size).map fun j => net.map fun row => row[j]!
  let all := (spans d us net.size).map fun i =>
    let l := rows.map fun col => spanPoints d us col i
    (spans e vs net[0]!.size).map fun j => (Array.range (d + 1)).map fun m => spanPoints e vs (l.map fun c => c[m]!) j
  all.map fun row => row.map fun c => ⟨bezierNet c, .spline⟩

def clamped (d : Nat) : Array Float := Array.replicate (d + 1) 0 ++ Array.replicate (d + 1) 1
end LeanKernel.Net
