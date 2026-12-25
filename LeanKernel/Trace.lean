import LeanKernel.Refusal
import LeanKernel.Tol

/-!
# Traced intersection curves

In this file we trace the intersection curves of two surfaces that are not lines, circles or ellipses.

Such a curve is represented by its definition, the set of points the two surfaces share. We trace it
along one of them using that surface's own lines or circles, one for each `u`. On each of these
fibres, the other surface gives a polynomial whose roots are the points of the curve there. The curve
turns back, crosses itself or ends only where two roots merge or one disappears, and between two such
values of `u` each root continues on its own as a smooth arc. The arcs are therefore found from the
roots of the polynomials, and no loop is missed for falling between two steps, except one smaller
than what is searched for between them.

## Main definitions

* `Held`: a surface's polynomial with its coefficients as floats.
* `allRoots`: all complex roots of a polynomial, by Aberth's method.
* `Fibre`, `Surf.sheet`: a surface as a family of lines or circles.
* `Fibre.hits`: the roots of the other surface's polynomial on a fibre.
* `Arc`: an arc two surfaces share, as cubics between knots.
* `arcsOf`, `traced`: the arcs two surfaces share in a box.
* `Arc.meets`: where an arc meets a surface.

## Implementation notes

The numbers here are floating point. The points of an arc are accurate to about 10⁻¹², and the
cubics between them to about 10⁻⁹. Which pieces are edges is determined as for every curve, by the
sides of the surfaces around them.

## Tags

intersection curve, surface intersection, tracing, fibre, polynomial roots, Aberth's method
-/

namespace LeanKernel

/-- A small natural number as a float. We avoid `Nat.toFloat`, which parses `2 ^ 53` from its digits on every call. -/
@[inline] def _root_.Nat.real (n : Nat) : Float := n.toUInt64.toFloat

namespace FloatConst
@[inline] scoped instance (priority := high) smallWhole {n : Nat} : OfNat Float n := ⟨n.real⟩
/-- Decimal literals here become floats at compile time. Otherwise each would be computed from
arbitrary-size integers every time it is evaluated. -/
scoped macro_rules
  | `($n:scientific) => do
    let some (m, neg, e) := n.raw.isScientificLit? | Lean.Macro.throwUnsupported
    let bits := (Float.ofScientific m neg e).toBits.toNat
    `((Float.ofBits $(Lean.quote bits) : Float))
end FloatConst

open scoped FloatConst

/-! ### Numbers -/

/-- The rational `q` as a float close to it. It only proposes numbers, and nothing is claimed of how close it is. Lean's kernel can
compute it: it uses no operation on floats that has no definition in Lean, as scaling by a power of two has none. -/
def Rat.float (q : Rat) : Float :=
  -- A machine word is rounded to a float at once, and a longer number bit by bit, which takes far longer. So of a number of up to
  -- 127 bits we take the first 64, the last of them set where anything but zeros follows, so that they are rounded the same
  -- way, and then a power of two, which is exact.
  let word := fun (n : Nat) => n.toUInt64.toFloat
  let nearest := fun (n : Nat) => if n < 2 ^ 64 then word n else
    let k := n.log2 - 63
    let m := n >>> k
    word (if m <<< k = n then m else m ||| 1) * word (1 <<< k)
  -- We truncate to 120 bits, since a float may not hold either part in full.
  let cut := fun (n : Nat) => let k := n.log2; if k ≤ 120 then (nearest n, (0 : Int)) else (nearest (n >>> (k - 120)), (k - 120 : Int))
  let (n, i) := cut q.num.natAbs
  let (d, j) := cut q.den
  -- A power of two from its bits. Two of them reach as far as a float does, and one of a number of this size is exact.
  let two := fun (e : Int) => Float.ofBits (((min 1023 (max (-1022) e) + 1023).toNat <<< 52).toUInt64)
  let e := i - j
  let x := if e = 0 then n / d else n / d * two (e / 2) * two (e - e / 2)
  if q.num < 0 then -x else x

def Surd.float : Surd → Float
  | .flat x => x.terms.foldl (fun acc (n, q) => acc + Rat.float q * (Rat.float n).sqrt) 0
  | .ext a b r => a.float + b.float * r.float.sqrt

/-- The rational value of a float, read from its bits. It only proposes numbers, and nothing is claimed of it. As `Rat.float`, Lean's
kernel can compute it. -/
def floatRat (x : Float) : Rat :=
  if x == 0 || !x.isFinite then 0 else
    -- The last 52 bits are the digits after a leading 1, and the bits before them are the power of two. Where those are 0 there is no
    -- leading 1. The digits taken as a whole number, the power is 1075 too high.
    let bits := x.abs.toBits.toNat
    let e := bits >>> 52
    let n := if e = 0 then bits else bits % 2 ^ 52 + 2 ^ 52
    let e := max e 1
    let q : Rat := if e ≥ 1075 then ((n * 2 ^ (e - 1075) : Nat) : Rat) else mkRat n (2 ^ (1075 - e))
    if x < 0 then -q else q

instance : Arith Float := { of := Surd.float }
abbrev F3 := V3 Float
def F3.len (a : F3) : Float := (V3.dot a a).sqrt
def F3.unit (a : F3) : F3 := V3.smul (1 / F3.len a) a
def P3.float (p : P3) : F3 := V3.of p
def F3.exact (p : F3) : P3 := ⟨Surd.ofRat (floatRat p.x), Surd.ofRat (floatRat p.y), Surd.ofRat (floatRat p.z)⟩

/-- The jet `c₀ + c₁ ε + c₂ ε²`, with float coefficients. -/
structure JetF where
  c0 : Float
  c1 : Float
  c2 : Float
deriving Inhabited

instance : Arith JetF where
  add a b := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩
  sub a b := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩
  mul a b := ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0, a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩
  of c := ⟨Surd.float c, 0, 0⟩

def alongF (p d e : F3) : V3 JetF := ⟨⟨p.x, d.x, e.x⟩, ⟨p.y, d.y, e.y⟩, ⟨p.z, d.z, e.z⟩⟩

/-- A surface's polynomial with its coefficients as floats, computed once however many points it is evaluated at. Throughout,
`w` is the point relative to `c`. -/
inductive Held where
  /-- The polynomial `n · p - d`. -/
  | flat (n : F3) (d : Float)
  /-- The polynomial `w · w - k (a · w)² - r`. -/
  | round (c a : F3) (k r : Float)
  /-- The polynomial `(w · w + e)² - f (w · w - k (a · w)²)`. -/
  | ring (c a : F3) (e f k : Float)
  /-- The polynomial `w · w - k h² - q h - p`, where `h = j (a · w)`. -/
  | quad (c a : F3) (j k q p : Float)
  /-- The polynomial `x² + y² + g z² - e`, or `z - x y` when `saddle` holds, where `x = i (u · w)`, `y = j (v · w)` and
  `z = k (t · w)`. -/
  | axes (c u v t : F3) (i j k g e : Float) (saddle : Bool)
  /-- A surface defined by the offset of an ellipse, with its numbers kept as they are. -/
  | husk (s : Surf)

def Surf.held (s : Surf) : Held :=
  match s with
  | .plane n d => .flat (P3.float n) (Surd.float d)
  | .sphere c r2 => .round (P3.float c) ⟨0, 0, 0⟩ 0 (Surd.float r2)
  | .cyl c a r2 => .round (P3.float c) (P3.float a) (Surd.float (1 / a.dot a)) (Surd.float r2)
  | .cone c a k2 => .round (P3.float c) (P3.float a) (Surd.float ((1 + k2) / a.dot a)) 0
  | .torus c a R r =>
    .ring (P3.float c) (P3.float a) (Surd.float (R * R - r * r)) (Surd.float (4 * R * R)) (Surd.float (1 / a.dot a))
  | .quad c a p q s =>
    .quad (P3.float c) (P3.float a) (Surd.float (1 / a.dot a)) (Surd.float (a.dot a + s)) (Surd.float q) (Surd.float p)
  | .tube c u w =>
    let a := u.cross w
    let m := w.cross a
    let n := a.cross u
    .axes (P3.float c) (P3.float m) (P3.float n) ⟨0, 0, 0⟩ (Surd.float (1 / u.dot m)) (Surd.float (1 / w.dot n)) 0 1 1 false
  | .trough c u w =>
    -- We write `x² - y` as `z - x y` with `-y`, `x` and `-x`.
    let a := u.cross w
    let m := P3.float (w.cross a); let n := P3.float (a.cross u); let i := Surd.float (1 / u.dot (w.cross a))
    .axes (P3.float c) m (m.smul (-1)) (n.smul (-1)) i i (Surd.float (1 / w.dot (a.cross u))) 1 1 true
  | .horn c u w m =>
    let k := Surd.float (1 / u.dot (w.cross m))
    .axes (P3.float c) (P3.float (w.cross m)) (P3.float (m.cross u)) (P3.float (u.cross w)) k k k (-1) 0 false
  | .egg c u v w => .axes (P3.float c) (P3.float u) (P3.float v) (P3.float w)
      (Surd.float (1 / u.dot u)) (Surd.float (1 / v.dot v)) (Surd.float (1 / w.dot w)) 1 1 false
  | .husk .. | .plate .. | .eave .. | .bead .. | .spun .. | .lathe .. | .wall .. => .husk s
  | .saddle c u v w =>
    let k := Surd.float (1 / u.dot (v.cross w))
    .axes (P3.float c) (P3.float (v.cross w)) (P3.float (w.cross u)) (P3.float (u.cross v)) k k k 1 1 true

/-- The polynomial `Surf.poly`, evaluated in floats or their jets. -/
def Held.poly {α : Type} [Arith α] (of : Float → α) (s : Held) (p : V3 α) : α :=
  let all := fun (a : F3) => (⟨of a.x, of a.y, of a.z⟩ : V3 α)
  match s with
  | .flat n d => (all n).dot p - of d
  | .round c a k r =>
    let w := p - all c
    let h := (all a).dot w
    w.dot w - of k * (h * h) - of r
  | .ring c a e f k =>
    let w := p - all c
    let h := (all a).dot w
    let w2 := w.dot w
    let s := w2 + of e
    s * s - of f * (w2 - of k * (h * h))
  | .quad c a j k q r =>
    let w := p - all c
    let h := of j * (all a).dot w
    w.dot w - of k * (h * h) - of q * h - of r
  | .husk s => s.poly p
  | .axes c u v t i j k g e saddle =>
    let w := p - all c
    let x := of i * (all u).dot w
    let y := of j * (all v).dot w
    let z := of k * (all t).dot w
    if saddle then z - x * y else x * x + y * y + of g * (z * z) - of e

def Held.at_ (s : Held) (p : F3) : Float := s.poly (α := Float) id p

def Held.grad (s : Held) (p : F3) : F3 :=
  let o : F3 := ⟨0, 0, 0⟩
  let of := fun (d : F3) => (s.poly (α := JetF) (fun c => ⟨c, 0, 0⟩) (alongF p d o)).c1
  ⟨of ⟨1, 0, 0⟩, of ⟨0, 1, 0⟩, of ⟨0, 0, 1⟩⟩

/-- Approximately how far the point `p` is from the surface `s`, positive outside it. -/
def Held.away (s : Held) (p : F3) : Float :=
  let f := s.at_ p
  let g := F3.len (s.grad p)
  if f.abs ≤ 1e-30 then 0 else if g ≤ 1e-12 then f else f / g

def Surf.gradF (s : Surf) (p : F3) : F3 := s.held.grad p

/-! ### Roots -/

abbrev Cx := Float × Float
def Cx.div (a b : Cx) : Cx :=
  let d := b.1 * b.1 + b.2 * b.2
  ((a.1 * b.1 + a.2 * b.2) / d, (a.2 * b.1 - a.1 * b.2) / d)
def Cx.add (a b : Cx) : Cx := (a.1 + b.1, a.2 + b.2)
def Cx.abs (a : Cx) : Float := (a.1 * a.1 + a.2 * a.2).sqrt

/-- The value at `x + y i` of the polynomial with the leading coefficient 1 and the `n` others `cx + cy i`, from the constant term
up, and that of its derivative, by Horner's rule from the value `f + g i` and the derivative `d + e i` so far. -/
def horner (cx cy : FloatArray) (x y f g d e : Float) (n : Nat) : Cx × Cx :=
  match n with
  | 0 => ((f, g), (d, e))
  | k + 1 =>
    horner cx cy x y (f * x - g * y + cx.get! k) (f * y + g * x + cy.get! k) (d * x - e * y + f) (d * y + e * x + g) k

/-- The sum of `1 / (x + y i - z)` over the first `n` numbers `z` of `zx + zy i`, but for the one with the number `i` and those
that are `x + y i` itself, added to `sx + sy i`. -/
def pushes (zx zy : FloatArray) (x y sx sy : Float) (i n : Nat) (j : Nat := 0) : Cx :=
  if j < n then
    let u := x - zx.get! j
    let v := y - zy.get! j
    let q := u * u + v * v
    if j ≠ i && q.sqrt > 0 then pushes zx zy x y (sx + (1 * u + 0 * v) / q) (sy + (0 * u - 1 * v) / q) i n (j + 1)
    else pushes zx zy x y sx sy i n (j + 1)
  else (sx, sy)
termination_by n - j

/-- All complex roots of a polynomial, given by its coefficients from the constant term up, found by Aberth's method. -/
def allRoots (given_ : Array Cx) : Array Cx := Id.run do
  let size := given_.foldl (fun (m : Float) x => max m (Cx.abs x)) 0
  let mut cut := given_
  for _ in [0:given_.size] do if cut.size > 1 && Cx.abs cut.back! ≤ 1e-13 * size then cut := cut.pop
  let n := cut.size - 1
  if n = 0 then return #[]
  let lead := cut.back!
  let c := cut.map (Cx.div · lead)
  let reach : Float := 1 + c.pop.foldl (fun (m : Float) x => max m (Cx.abs x)) 0
  let sizes : Float := (Array.range n).foldl (fun (m : Float) i => max m ((Cx.abs c[i]!).pow (1 / (n - i).real))) 0
  let reach := min reach (2.0 * sizes + 1e-300)
  -- The parts of a number are kept apart from here on, so that compiled code allocates none.
  let re := fun (l : Array Cx) => l.foldl (fun (a : FloatArray) x => a.push x.1) .empty
  let im := fun (l : Array Cx) => l.foldl (fun (a : FloatArray) x => a.push x.2) .empty
  let (cx, cy) := (re c, im c)
  let start := (Array.range n).map fun i =>
    let t := 0.4 + 6.283185307179586 * i.real / n.real
    ((0.6 * reach * t.cos, 0.6 * reach * t.sin) : Cx)
  let mut zx := re start
  let mut zy := im start
  for _ in [0:80] do
    let mut moved := 0.0
    for i in [0:n] do
      let x := zx.get! i
      let y := zy.get! i
      let ((f, g), (d, e)) := horner cx cy x y 1 0 0 0 n
      if (f * f + g * g).sqrt == 0 then continue
      let q := f * f + g * g
      let (sx, sy) := pushes zx zy x y 0 0 i n
      let wx := (d * f + e * g) / q - sx
      let wy := (e * f - d * g) / q - sy
      let q := wx * wx + wy * wy
      let stepx := (1 * wx + 0 * wy) / q
      let stepy := (0 * wx - 1 * wy) / q
      if stepx.isFinite && stepy.isFinite then
        zx := zx.set! i (x - stepx)
        zy := zy.set! i (y - stepy)
        moved := max moved ((stepx * stepx + stepy * stepy).sqrt / (1e-300 + reach))
    if moved < 1e-16 then break
  return (Array.range n).map fun i => (zx.get! i, zy.get! i)

/-! ### A surface as a family of lines or circles -/

/-- One of the lines or circles a surface is made of. -/
inductive Fibre where
  | line (p v : F3) (lo hi : Float)
  | ring (c e f : F3)
deriving Inhabited

def Fibre.at_ : Fibre → Float → F3
  | .line p v .., t => p + v.smul t
  | .ring c e f, t => c + e.smul t.cos + f.smul t.sin

/-- A root of the other surface's polynomial on a fibre. We record its position, how far off the real axis
it lies, and whether it is two roots merged into one. -/
structure Hit where
  v : Float
  off : Float
  twin : Bool
deriving Inhabited

def tau : Float := 6.283185307179586

/-- Every root on the fibre `g` of a function `f` of degree `deg` in the point's coordinates, with a
complex pair counted as one. Two roots within `near` of each other are taken as twins. -/
def Fibre.hits (g : Fibre) (f : F3 → Float) (deg : Nat) (near : Float := 1e-7) : Array Hit := Id.run do
  let mut found : Array Hit := #[]
  match g with
  | .line _ _ lo hi =>
    let xs := (Array.range (deg + 1)).map fun i => (3.141592653589793 * (i.real + 0.5) / (deg + 1).real).cos
    -- From the values of `f` at `deg + 1` points within `h` of `m`, we find the roots, in multiples of `h` from `m`.
    let about : Float → Float → Array Cx := fun m h => Id.run do
      -- We use Newton's divided differences, then convert to the power basis.
      let mut d : Array Float := xs.map fun x => f (g.at_ (m + h * x))
      for k in [1:deg + 1] do
        for i' in [0:deg + 1 - k] do
          let i := deg - i'
          d := d.set! i ((d[i]! - d[i - 1]!) / (xs[i]! - xs[i - k]!))
      let mut c : Array Float := #[d[deg]!]
      for k' in [0:deg] do
        let k := deg - 1 - k'
        -- c ← c (x - xₖ) + dₖ
        let mut e := (Array.replicate (c.size + 1) 0.0)
        for i in [0:c.size] do
          e := e.set! (i + 1) (e[i + 1]! + c[i]!)
          e := e.set! i (e[i]! - xs[k]! * c[i]!)
        c := e.set! 0 (e[0]! + d[k]!)
      return allRoots (c.map fun x => (x, 0))
    let wide := (hi - lo) / 2
    let mut m := (lo + hi) / 2
    let mut h := wide
    let mut roots := about m h
    -- Where all the roots lie close together, as on a slender solid, values from far away cannot separate them, since
    -- those values are larger by a power of the distance. We therefore search for the roots again from where they are. The
    -- new window is never so small that the rounding error of `f`, some 10⁻¹⁶ of its value far away, stops being small
    -- next to its values. Two roots that touch therefore stay touching.
    let least := wide * 32 * (1e-16 : Float).pow (1 / deg.real)
    for _ in [0:4] do
      if roots.size < 2 then break
      let a := roots.foldl (fun (x : Float) z => min x (z.1 - z.2.abs)) 1e300
      let b := roots.foldl (fun (x : Float) z => max x (z.1 + z.2.abs)) (-1e300)
      let next := max least (h * (b - a) * 0.625)
      if !(next < h * 0.078125) then break
      m := m + h * (a + b) / 2
      h := next
      roots := about m h
    for z in roots do
      if z.2 ≥ -1e-18 || h * z.2.abs < near * wide then found := found.push ⟨m + h * z.1, h * z.2.abs, false⟩
  | .ring .. =>
    -- On `z = cos + i sin` the function is a polynomial divided by a power of `z`.
    let n := 2 * deg + 1
    let vals := (Array.range n).map fun i => f (g.at_ (tau * i.real / n.real))
    let coef := (Array.range n).map fun k' => Id.run do
      let k := k'.real - deg.real
      let mut s : Cx := (0, 0)
      for i in [0:n] do
        let t := tau * i.real * k / n.real
        s := Cx.add s (vals[i]! * t.cos, -(vals[i]! * t.sin))
      return s
    for z in allRoots coef do
      let r := Cx.abs z
      -- We keep one of each pair of a root and its reflection across the circle.
      if r > 0 && (r ≥ 1 || 1 - r < near) then
        let t := Float.atan2 z.2 z.1
        found := found.push ⟨if t < 0 then t + tau else t, r.log.abs, false⟩
  -- Twins are two real roots, or a complex pair, so close that we cannot decide which of the two they are.
  let l := found.qsort fun a b => a.v < b.v
  let mut out : Array Hit := #[]
  for x in l do
    match out.back? with
    | some y =>
      if x.off < near && y.off < near && (x.v - y.v).abs < 4 * near then
        out := out.set! (out.size - 1) ⟨(x.v + y.v) / 2, 0, true⟩
      else out := out.push x
    | none => out := out.push x
  return out

/-- The fibres of a surface for `u` from `lo` to `hi`, and whether they go round. -/
structure Chart where
  fibre : Float → Fibre
  lo : Float
  hi : Float
deriving Inhabited

/-- Two unit directions perpendicular to `a` and to each other. -/
def frameF (a : F3) : F3 × F3 :=
  let x := V3.cross a ⟨1, 0, 0⟩
  let y := V3.cross a ⟨0, 1, 0⟩
  let e := F3.unit (if F3.len x ≥ F3.len y then x else y)
  (e, V3.cross a e)

def Surf.sheet (s : Surf) (b : Box) : Chart :=
  let lo : F3 := ⟨Rat.float b.lo.1, Rat.float b.lo.2.1, Rat.float b.lo.2.2⟩
  let hi : F3 := ⟨Rat.float b.hi.1, Rat.float b.hi.2.1, Rat.float b.hi.2.2⟩
  let m := (lo + hi).smul 0.5
  let h := F3.len (hi - lo) * 0.5 * 1.01 + 1e-3
  let line := fun (p v : F3) => let t := (m - p).dot v; Fibre.line p v (t - h) (t + h)
  -- The angle starts at an arbitrary offset.
  let off := 0.7390851
  match s with
  | .cyl c a r2 =>
    let a := F3.unit (P3.float a); let (e, f) := frameF a; let c := P3.float c; let r := (Surd.float r2).sqrt
    ⟨fun u => line (c + e.smul (r * (u + off).cos) + f.smul (r * (u + off).sin)) a, 0, tau⟩
  | .tube c u w =>
    let c := P3.float c; let e := P3.float u; let f := P3.float w; let a := F3.unit (e.cross f)
    ⟨fun t => line (c + e.smul (t + off).cos + f.smul (t + off).sin) a, 0, tau⟩
  | .trough c u w =>
    -- The fibres go no further along than where `t u`, or `t² w`, goes out of reach.
    let c := P3.float c; let e := P3.float u; let f := P3.float w; let n := e.cross f
    let x := n.cross f; let at_ := (m - c).dot x / e.dot x; let k := h * F3.len x / (e.dot x).abs
    ⟨fun t => line (c + e.smul t + f.smul (t * t)) (F3.unit n), at_ - k, at_ + k⟩
  | .wall c v w b =>
    let c := P3.float c; let v := P3.float v; let w := P3.float w; let b := Surd.float b; let n := v.cross w
    -- The fibres go no further along than where `t² v` goes out of reach.
    let k := (h + F3.len (m - c)) * F3.len w / F3.len n
    ⟨fun t => line (c + v.smul (t * t) + w.smul (t * (t * t + b))) (F3.unit n), -k.sqrt, k.sqrt⟩
  | .cone c a k2 =>
    let a := F3.unit (P3.float a); let (e, f) := frameF a; let c := P3.float c; let k := (Surd.float k2).sqrt
    ⟨fun u =>
      let v := F3.unit (a + e.smul (k * (u + off).cos) + f.smul (k * (u + off).sin))
      match line c v with
      | .line p v lo hi => .line p v (max lo 0) (max hi 1e-6)
      | g => g, 0, tau⟩
  | .torus c a R r =>
    let a := F3.unit (P3.float a); let (e, f) := frameF a; let c := P3.float c
    let R := Surd.float R; let r := Surd.float r
    let ring := fun u => let k := R + r * u.cos; Fibre.ring (c + a.smul (r * u.sin)) (e.smul k) (f.smul k)
    if R > r then ⟨fun u => ring (u + off), 0, tau⟩
    else let stop := (max (-1) (min 1 (-(R / r)))).acos; ⟨ring, -stop, stop⟩
  | .quad c a p q s =>
    let len := F3.len (P3.float a); let a := P3.float a; let (e, f) := frameF (F3.unit a); let c := P3.float c
    let p := Surd.float p; let q := Surd.float q; let s := Surd.float s
    let h := h / len
    let at_ := (m - c).dot a / (len * len)
    let ring := fun u => let k := (max 0 (p + q * u + s * u * u)).sqrt; Fibre.ring (c + a.smul u) (e.smul k) (f.smul k)
    -- We take fibres only where there is any of the surface. The ends of a spheroid are drawn together, as those of a
    -- sphere are.
    let disc := q * q - 4 * p * s
    if s < 0 && disc > 0 then
      let o := -(q / (2 * s)); let k := disc.sqrt / (2 * s.abs)
      ⟨fun t => ring (o + k * t.sin), -tau / 4, tau / 4⟩
    else ⟨ring, at_ - h, at_ + h⟩
  | .horn c u w m =>
    let (c, u, w, m) := (P3.float c, P3.float u, P3.float w, P3.float m)
    ⟨fun t => line c (F3.unit (m + u.smul (t + off).cos + w.smul (t + off).sin)), 0, tau⟩
  -- This surface is never traced; see `curvesOf`.
  | .spun c .. | .lathe c .. => ⟨fun _ => .ring (P3.float c) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩, 0, 0⟩
  | .bead c u w a outer =>
    let (c, u, w, a) := (P3.float c, P3.float u, P3.float w, P3.float a)
    ⟨fun t =>
      let out := (F3.unit (u.smul (t.cos / u.dot u) + w.smul (t.sin / w.dot w))).smul (if outer then F3.len a else -F3.len a)
      .ring (c + u.smul t.cos + w.smul t.sin + out) out a, 0, tau⟩
  | .eave c u w a =>
    let (c, u, w, a) := (P3.float c, P3.float u, P3.float w, P3.float a)
    ⟨fun t =>
      let p := c + u.smul t.cos + w.smul t.sin
      let out := F3.unit (u.smul (t.cos / u.dot u) + w.smul (t.sin / w.dot w))
      line p (F3.unit (a - out.smul (F3.len u))), 0, tau⟩
  | .plate c u w s =>
    -- The fibres go around it, from the center of one flat side over the rim to the center of the other.
    let (c, u, w) := (P3.float c, P3.float u, P3.float w)
    let up := (F3.unit (u.cross w)).smul (Surd.float s * F3.len u)
    ⟨fun t => let k := min 1 (t.cos * 2); .ring (c + up.smul (if t > 0 then 1 else -1)) (u.smul k) (w.smul k), -tau / 4, tau / 4⟩
  | .husk c u v w long s =>
    let (c, u, v, w) := (P3.float c, P3.float u, P3.float v, P3.float w)
    let (a, b) := (F3.len u, F3.len w); let d := Surd.float s * (if long then b else a)
    ⟨fun t =>
      let n := ((t.cos / a) ^ 2 + (t.sin / b) ^ 2).sqrt
      let k := t.cos * (1 + d / (a * a * n))
      .ring (c + w.smul (t.sin * (1 + d / (b * b * n)))) (u.smul k) (v.smul k), -tau / 4, tau / 4⟩
  | .sphere c r2 =>
    let a := F3.unit ⟨0.3127, 0.4519, 0.8351⟩; let (e, f) := frameF a; let c := P3.float c; let r := (Surd.float r2).sqrt
    ⟨fun u => .ring (c + a.smul (r * u.sin)) (e.smul (r * u.cos)) (f.smul (r * u.cos)), -tau / 4, tau / 4⟩
  | .egg c u v w =>
    -- These are the fibres of a sphere, stretched.
    let a := F3.unit ⟨0.3127, 0.4519, 0.8351⟩; let (e, f) := frameF a
    let (x, y, z) := (P3.float u, P3.float v, P3.float w)
    let way := fun (p : F3) => x.smul p.x + y.smul p.y + z.smul p.z
    ⟨fun t => .ring (P3.float c + (way a).smul t.sin) ((way e).smul t.cos) ((way f).smul t.cos), -tau / 4, tau / 4⟩
  | .saddle c u v w =>
    let (c, u, v, w) := (P3.float c, P3.float u, P3.float v, P3.float w)
    let n := v.cross w; let k := 1 / u.dot n; let at_ := k * (m - c).dot n; let k := h * (k * F3.len n).abs
    ⟨fun t => line (c + u.smul t) (F3.unit (v + w.smul t)), at_ - k, at_ + k⟩
  | .plane n d =>
    let n' := P3.float n; let l := F3.len n'; let n' := n'.smul (1 / l); let d := Surd.float d / l
    let (e, f) := frameF n'
    let v := F3.unit (e.smul 0.8191 + f.smul 0.5736); let w := n'.cross v
    let o := m - n'.smul (m.dot n' - d)
    ⟨fun u => line (o + w.smul u) v, -h, h⟩

def Surf.degree : Surf → Nat
  | .plane .. => 1 | .torus .. => 4 | _ => 2

/-! ### The arcs -/

/-- An arc two surfaces share, given by its points at `0, 1, …, n` with its tangent there per unit
step. Between two points it is the cubic through both. -/
structure Arc where
  a : Surf
  b : Surf
  knots : List (P3 × P3)
deriving BEq, DecidableEq, Repr, Inhabited

/-- The pattern of real roots on a fibre, which records how many there are and whether each is single or a twin. -/
def signature (l : Array Hit) : List Bool := l.toList.map (·.twin)

def real (near : Float) (g : Fibre) (l : Array Hit) : Array Hit :=
  l.filter fun x => x.off < near && match g with | .line _ _ lo hi => lo ≤ x.v && x.v ≤ hi | _ => true

/-- How close two roots are to merging, either a complex pair to becoming real or two real ones to
each other. -/
def strain (g : Fibre) (l : Array Hit) : Float := Id.run do
  let mut m := 1e9
  for x in l do
    if !x.twin && x.off > 0 then m := min m (x.off + (if x.off < 1e-7 then 1e9 else 0))
  let r := l.filter (·.off < 1e-7)
  for i in [1:r.size] do m := min m (r[i]!.v - r[i - 1]!.v)
  match g with
  | .ring .. => if r.size > 1 then m := min m (r[0]!.v + tau - r.back!.v)
  | _ => pure ()
  return m

/-- The point where a function `f` with a single minimum between `a` and `b` is least. -/
def lowest (f : Float → Float) (a b : Float) : Float := Id.run do
  let k := 0.6180339887498949
  let mut a := a; let mut b := b
  let mut x := b - k * (b - a); let mut y := a + k * (b - a)
  let mut fx := f x; let mut fy := f y
  for _ in [0:60] do
    if fx < fy then b := y; y := x; fy := fx; x := b - k * (b - a); fx := f x
    else a := x; x := y; fx := fy; y := a + k * (b - a); fy := f y
  return (a + b) / 2

/-- The tangents of a smooth sequence of points at `0, 1, …`, each computed from the five points around it. -/
def slopes (p : Array F3) : Array F3 :=
  let n := p.size
  (Array.range n).map fun i =>
    if n < 5 then (p[min (n - 1) (i + 1)]! - p[i - 1]!).smul (1 / (min (n - 1) (i + 1) - (i - 1)).real)
    else
      let i0 := min (i - 2) (n - 5)
      let w : List Float := match i - i0 with
        | 0 => [-25, 48, -36, 16, -3]
        | 1 => [-3, -10, 18, -6, 1]
        | 2 => [1, -8, 0, 8, -1]
        | 3 => [-1, 6, -18, 10, 3]
        | _ => [3, -16, 36, -48, 25]
      (w.zipIdx.foldl (fun (acc : F3) (k, j) => acc + (p[i0 + j]!).smul k) ⟨0, 0, 0⟩).smul (1 / 12)

def cubic (p v q w : F3) (t : Float) : F3 :=
  let t2 := t * t; let t3 := t2 * t
  p.smul (2 * t3 - 3 * t2 + 1) + v.smul (t3 - 2 * t2 + t) + q.smul (3 * t2 - 2 * t3) + w.smul (t3 - t2)

/-- The arcs that the surfaces `s` and `t` share in the box `b`, traced along the fibres of `s`. Any arc may continue out of
the box. Where a fibre has no root to be the next point of an arc, there is no telling where the arc goes, and it is
refused. So is an arc that is still off one of the surfaces, within the box, when its points are at their closest. -/
def arcsOf (s t : Surf) (b : Box) : Res (List Arc) := do
  let sheet := s.sheet b
  let deg := t.degree
  let (own, other) := (s.held, t.held)
  let f := fun (p : F3) => other.at_ p
  let near := 1e-7
  let all : Float → Fibre × Array Hit := fun u => let g := sheet.fibre u; (g, g.hits f deg near)
  let sig : Float → List Bool := fun u => let (g, l) := all u; signature (real near g l)
  let tight : Float → Float := fun u => let (g, l) := all u; strain g l
  let n := 360
  let us := (Array.range (n + 1)).map fun i => sheet.lo + (sheet.hi - sheet.lo) * i.real / n.real
  let mut stops : Array Float := #[]
  -- Where two roots come closest, they may touch between two samples.
  let ts := us.map tight
  for i in [1:n] do
    if ts[i]! ≤ ts[i - 1]! && ts[i]! ≤ ts[i + 1]! && ts[i]! < 0.5 then
      let u := lowest tight us[i - 1]! us[i + 1]!
      stops := stops.push u
  let wide := sheet.hi - sheet.lo
  -- Where they do touch, what lies beside the point may be a loop of any size, so we sample ever closer to it on both
  -- sides.
  let beside := (stops.filter fun u => tight u < 1e-4 || (sig u).any id).flatMap fun u => (Array.range 20).flatMap fun k =>
    let d := wide / n.real * (0.4 : Float).pow (k + 1).real
    #[u - d, u + d]
  let marks := ((us ++ stops ++ beside.filter fun u => sheet.lo < u && u < sheet.hi).qsort (· < ·))
  let mut cuts : Array Float := #[sheet.lo]
  -- A near miss also splits the arcs, so that each has densely spaced points there.
  for u in stops do if tight u < 0.05 || (sig (u - 1e-9 * wide)) != sig u then cuts := cuts.push u
  -- A pattern is found once for each place, since finding the roots is most of the work.
  let sigs := marks.map sig
  for i in [1:marks.size] do
    -- Where the pattern of roots changes, we bisect, and again in what remains.
    let mut todo := [((marks[i - 1]!, sigs[i - 1]!), (marks[i]!, sigs[i]!))]
    for _ in [0:400] do
      match todo with
      | [] => break
      | ((a, sa), (b, sb)) :: rest =>
        todo := rest
        if sa != sb then
          if b - a ≤ 1e-15 * wide then cuts := cuts.push ((a + b) / 2)
          else
            let m := (a + b) / 2
            if m ≤ a || m ≥ b then cuts := cuts.push m else
              let sm := sig m
              todo := ((a, sa), (m, sm)) :: ((m, sm), (b, sb)) :: todo
  let sorted := (cuts.push sheet.hi).qsort (· < ·)
  let mut ends : Array Float := #[]
  for u in sorted do
    match ends.back? with
    | some w =>
      -- Two roots that cross each other merge slightly before and after the crossing. We take them to meet at one place,
      -- the middle.
      if u - w < 1e-5 * wide && (sig ((u + w) / 2)).any id then ends := ends.set! (ends.size - 1) ((u + w) / 2)
      else if u - w > 1e-9 * wide then ends := ends.push u
    | none => ends := ends.push u
  -- Whether the cubics through the points `pts` are within `bound` of both surfaces halfway between them, on the steps that
  -- `counts` keeps. A place that is no number is not.
  let follows := fun (pts : Array F3) bound (counts : F3 → F3 → Bool) =>
    let w := slopes pts
    (List.range (pts.size - 1)).all fun j =>
      let p := cubic pts[j]! w[j]! pts[j + 1]! w[j + 1]! 0.5
      ((own.away p).abs < bound && (other.away p).abs < bound) || !counts pts[j]! pts[j + 1]!
  -- Nothing depends on an arc outside the box.
  let reaches := fun (p q : F3) => (((Box.point p.exact).join (Box.point q.exact)).meet b).isSome
  let mut out : List Arc := []
  for i in [1:ends.size] do
    let a := ends[i - 1]!; let b := ends[i]!
    let (g, l) := all ((a + b) / 2)
    let count := (real near g l).size
    let place := fun (m j : Nat) => (a + b) / 2 - (b - a) / 2 * (3.141592653589793 * j.real / m.real).cos
    -- The fibres for `16 · 2ⁱ` steps, each found at most once: the arcs beside each other share them, and every second one
    -- for twice as many steps is one for these.
    let rows := (List.range 6).foldl (init := #[(Array.range 17).map fun j => Thunk.mk fun _ => all (place 16 j)]) fun rows _ =>
      let row := rows.back!
      let m := 2 * (row.size - 1)
      rows.push ((Array.range (m + 1)).map fun j => if j % 2 = 0 then row[j / 2]! else Thunk.mk fun _ => all (place m j))
    for k in [0:count] do
      -- The points on the fibres `fibres`, or `none` where one has no root.
      let sample := fun (fibres : Array (Thunk (Fibre × Array Hit))) => show Option (Array F3) from do
        let m := fibres.size - 1
        let mut pts : Array F3 := #[]
        -- From the middle outward, each root is the one nearest to where the last three point, by their parabola. The
        -- samples get quadratically closer toward an end, where a linear guess would overshoot onto the other root that
        -- converges there.
        let v0 := (real near g l)[k]!.v
        let far : Float → Float → Float := fun x y => match g with
          | .ring .. => let d := (x - y).abs; let d := d - tau * (d / tau).floor; min d (tau - d)
          | _ => (x - y).abs
        let unwrap : Float → Float → Float := fun x y => match g with
          | .ring .. => x - tau * ((x - y) / tau).round
          | _ => x
        let walk := fun (js : List Nat) => show Option (Array F3) from do
          let mut row : Array F3 := #[]
          let mut last := v0; let mut before := v0; let mut third := v0; let mut known := 0
          for j in js do
            let (g', l') := fibres[j]!.get
            let guess := if known = 0 then last else if known = 1 then 2 * last - before else 3 * (last - before) + third
            let edge := j = 0 || j = m
            let pool := l'.filter fun x => x.off < (if edge then 1e-3 else 1e-5)
            let pool := if pool.isEmpty then l' else pool
            let mut best ← pool[0]?
            for x in pool do if far x.v guess < far best.v guess then best := x
            third := before; before := last; last := unwrap best.v last; known := known + 1
            if edge then
              -- Two roots that merge there are one point.
              let twins := pool.filter fun x => far x.v last < 3e-6
              last := twins.foldl (fun acc x => acc + (unwrap x.v last - last)) 0 / twins.size.real + last
            row := row.push (g'.at_ last)
          return row
        let h := m / 2
        let up ← walk ((List.range (m - h)).map (· + h + 1))
        let down ← walk ((List.range h).reverse)
        pts := down.reverse ++ #[(sheet.fibre ((a + b) / 2)).at_ v0] ++ up
        return pts
      let traced := fun (fibres : Array (Thunk (Fibre × Array Hit))) => match sample fibres with
        | some pts => (.ok pts : Res (Array F3))
        | none => refuse .undecided s!"where {s.told} and {t.told} cross is lost on the way along it" [.surf s, .surf t]
      let mut pts ← traced rows[0]!
      for fibres in rows.toList.tail do
        -- Double the count until the cubics stay on both surfaces between the points.
        if follows pts 2e-9 (fun _ _ => true) then break
        pts ← traced fibres
      if !follows pts Tol.corner reaches then
        refuse .undecided s!"where a {s.kind} and a {t.kind} cross is not followed closely enough" [.surf s, .surf t]
      let w := slopes pts
      out := ⟨s, t, (pts.zip w).toList.map fun (p, v) => (p.exact, v.exact)⟩ :: out
  return out

/-- The rank that decides which of two surfaces is traced along its own lines or circles. We prefer one
that the other meets in few points, and with no end or apex of its own where possible. -/
def Surf.rank : Surf → Nat
  | .cyl .. => 0 | .tube .. | .trough .. | .wall .. => 0 | .torus .. => 2 | .quad .. => 3 | .cone .. | .horn .. => 1 | .sphere .. => 4 | .plane .. => 5 | .egg .. => 4 | .saddle .. => 6 | .husk .. | .plate .. => 4 | .eave .. => 1 | .bead .. | .spun .. | .lathe .. => 2

def traced (s t : Surf) (b : Box) : Res (List Arc) :=
  let first : Bool := match s, t with
    | .cyl _ _ r, .cyl _ _ r' => decide ((r' - r).sign ≥ 0)
    | _, _ => decide (s.rank ≤ t.rank)
  if first then arcsOf s t b else arcsOf t s b

namespace Arc
def size (g : Arc) : Nat := g.knots.length - 1

/-- The point at fraction `t` from the first of two knots to the second, and the tangent there. -/
def amid (a b : F3 × F3) (t : Float) : F3 × F3 :=
  let (p, v) := a; let (q, w) := b
  (cubic p v q w t,
    p.smul (6 * t * t - 6 * t) + v.smul (3 * t * t - 4 * t + 1) + q.smul (6 * t - 6 * t * t) + w.smul (3 * t * t - 2 * t))

/-- The point of the arc at a parameter `s` from 0 to `size`, and its tangent there. -/
def at_ (g : Arc) (s : Float) : F3 × F3 :=
  let i := min (g.size - 1) s.floor.toUInt64.toNat
  match g.knots.drop i with
  | (p, v) :: (q, w) :: _ => amid (P3.float p, P3.float v) (P3.float q, P3.float w) (s - i.real)
  | (p, v) :: _ => (P3.float p, P3.float v)
  | [] => (⟨0, 0, 0⟩, ⟨0, 0, 0⟩)

/-- `g.wayAt s` is the derivative of the arc `g` at the parameter `s`, between 0 and `size`, exactly as its cubics
give it there. -/
def wayAt (g : Arc) (s : Surd) : Res P3 := do
  let some x := s.rat? | refuse .undecided "a place on an arc that is not told by a fraction"
  let i := min (g.size - 1) x.floor.toNat
  let t := Surd.ofRat (x - i)
  match g.knots.drop i with
  | (p, v) :: (q, w) :: _ =>
    return p.smul (6 * t * t - 6 * t) + v.smul (3 * t * t - 4 * t + 1) + q.smul (6 * t - 6 * t * t) + w.smul (3 * t * t - 2 * t)
  | (_, v) :: _ => return v
  | [] => refuse .unsupported "an arc with no knots"

/-- The knots of `g` as floats, computed once for evaluating many points of it or meeting many surfaces. -/
def floats (g : Arc) : Array (F3 × F3) := (g.knots.map fun (p, v) => (P3.float p, P3.float v)).toArray

/-- The point on both surfaces in the plane through `m` perpendicular to `w`, found from the nearby point `start`. Where the
iteration leads away from `start`, as near a point where the surfaces touch, the result is `start` itself. -/
def settle (a b : Held) (start m w : F3) (near : Float) : F3 := Id.run do
  let mut x := start; let mut was := 1e300
  for _ in [0:16] do
    let n := a.grad x; let k := b.grad x
    let d := ((k.cross w).smul (-(a.at_ x)) + (w.cross n).smul (-(b.at_ x)) + (n.cross k).smul ((m - x).dot w)).smul (1 / n.dot (k.cross w))
    let off := F3.len d
    if !(F3.len (x + d - start) < near) then return start
    -- The iteration has come as close as it gets.
    if off ≥ was * 0.5 then return x
    x := x + d; was := off
  return x

/-- At fraction `t` between the parameters `a` and `b`, the point on both surfaces in the plane there perpendicular to the
chord between the ends. It is the point of the cubics, settled onto both surfaces. -/
def on (g : Arc) (a b t : Float) : F3 := Id.run do
  let (p, v) := g.at_ a; let (q, w) := g.at_ b; let near := 1e-5 * F3.len (q - p)
  let (one, two) := (g.a.held, g.b.held)
  let p := settle one two p p (F3.unit v) near; let q := settle one two q q (F3.unit w) near
  if t == 0 then return p
  if t == 1 then return q
  let w := F3.unit (q - p); let m := p + (q - p).smul t
  let mut s := a + (b - a) * t
  for _ in [0:8] do
    let (x, v) := g.at_ s
    s := max a (min b (s + (m - x).dot w / v.dot w))
  return settle one two (g.at_ s).1 m w near

/-- The piece of `g` from the parameter `a` to `b`, as its own points and tangents. -/
def part (g : Arc) (a b : Float) : List (F3 × F3) :=
  let inner := (List.range (g.size + 1)).filter fun i => i.real > a + 1e-6 && i.real < b - 1e-6
  let at_ := a :: inner.map Nat.real ++ [b]
  -- Each with the steps before and after it, since they differ in length at the ends.
  at_.map g.at_

/-- Whether every knot of an arc is taken to lie on the surface `s`. -/
def liesOn (s : Surf) (knots : Array (F3 × F3)) : Bool :=
  let held := s.held
  knots.all fun (p, _) => (held.away p).abs < 3e-8

/-- The parameters where `g` meets the surface `s`, not counting its own ends. The result is `none` if `g` lies on the
surface. -/
def meets (g : Arc) (s : Surf) (knots : Array (F3 × F3) := g.floats) : Option (List Float) := Id.run do
  if liesOn s knots then return none
  let held := s.held
  let at_ := fun (x : Float) =>
    let i := min (knots.size - 2) x.floor.toUInt64.toNat
    (amid knots[i]! knots[i + 1]! (x - i.real)).1
  let pts := knots.map (·.1)
  let ds := pts.map held.away
  let f := fun (x : Float) => held.away (at_ x)
  let mut out : List Float := []
  let n := g.size
  -- What lies on the surface all the way from an end belongs to that end, since the arc sets out along the surface there.
  let on := fun (d : Float) => d.abs < 3e-9
  for i in [(ds.takeWhile on).size:n - (ds.reverse.takeWhile on).size] do
    let a := ds[i]!; let b := ds[i + 1]!
    if i > 0 && a.abs < 3e-9 then out := i.real :: out
    else if (a < 0 && b > 0) || (a > 0 && b < 0) then
      let mut lo := i.real; let mut hi := lo + 1
      for _ in [0:60] do
        let m := (lo + hi) / 2
        if (f m < 0) = (a < 0) then lo := m else hi := m
      out := (lo + hi) / 2 :: out
    -- A tangency.
    if i > 0 && a.abs ≤ b.abs && a.abs ≤ ds[i - 1]!.abs && a.abs < 1e-3 then
      let x := lowest (fun x => (f x).abs) (i.real - 1) (i.real + 1)
      if (f x).abs < 1e-8 then out := x :: out
  -- We keep none at its ends, and no two at one point.
  let p0 := pts[0]!; let p1 := pts.back!
  let l := (out.toArray.qsort (· < ·)).toList.filter fun x => let p := at_ x; F3.len (p - p0) > 1e-6 && F3.len (p - p1) > 1e-6
  return some (l.foldr (fun x acc => match acc with
    | y :: _ => if F3.len (at_ x - at_ y) < 1e-6 then acc else x :: acc
    | [] => [x]) [])

def box (g : Arc) : Box :=
  let l := g.knots.map fun (p, _) => Box.point p
  (match l with | b :: rest => rest.foldl Box.join b | [] => ⟨(0, 0, 0), (0, 0, 0)⟩).grow (1 / 1000)
end Arc

end LeanKernel
