import LeanKernel.Integral
import LeanKernel.Brep

/-!
# Bézier pieces against surfaces

In this file we decide whether a rational Bézier piece, of a curve or of a surface, lies within a given distance of a
surface. The polynomial of the surface along the piece is a polynomial in the parameters, whose coefficients we enclose.
Bounds of the coefficients bound it over the whole piece, so nothing here is decided by sampling.

A polynomial of degree `n` is held by the coefficients `aᵢ` of `Σ aᵢ (1 - t)ⁿ⁻ⁱ tⁱ`, without its binomials, so that the
coefficients of a product are the convolution of those of its factors.

## Main definitions

* `Bez`: a polynomial, given by its coefficients.
* `Fine`: an enclosure to a fixed number of bits, for the coefficients.
* `Patch`: a rational Bézier piece of a curve or a surface.
* `Patch.holds`: whether a piece is shown at once to lie near a surface.
* `Patch.lies`: whether pieces lie near a surface, by halving them.
* `Patch.comes`: whether pieces come near a point.
* `Patch.steady`: whether a piece of a curve does not turn back, as its control polygon keeps to its chord.

## Tags

Bézier, Bernstein polynomial, enclosure, distance, surface, B-spline
-/

namespace LeanKernel

/-- `Bez α` is a polynomial with coefficients in `α`. -/
structure Bez (α : Type) where
  c : List α
deriving Inhabited

namespace Bez
variable {α : Type} [Add α] [Mul α]

def plus : List α → List α → List α
  | a :: l, b :: m => (a + b) :: plus l m
  | [], m => m
  | l, [] => l

def times : List α → List α → List α
  | [], _ => []
  | [a], m => m.map (a * ·)
  | a :: l, m => match m.map (a * ·) with
    | [] => []
    | x :: xs => x :: plus xs (times l m)

instance : Add (Bez α) := ⟨fun a b => ⟨plus a.c b.c⟩⟩
instance : Mul (Bez α) := ⟨fun a b => ⟨times a.c b.c⟩⟩

/-- `binomials n` are the binomial coefficients of `n`. -/
def binomials (n : Nat) : List Nat := (List.range n).foldl (fun l _ => times [1, 1] l) [1]
end Bez

/-- `Fine` is an enclosure in integer multiples of a power of two. -/
def Fine := Fix
instance : Inhabited Fine := ⟨⟨0, 0⟩⟩

namespace Fine
/-- The coefficients are kept to this many bits after the binary point. A number in a file has 17 places, or 57 bits,
and the products of a surface's polynomial need the rest, so that what is lost to rounding is no part of a distance. -/
def bits : Nat := 160
def ofIv (x : Iv) : Fine := Fix.ofIv bits x
def ofRat (x : Rat) : Fine := Fix.ofRat bits x
def iv (x : Fine) : Iv := Fix.toIv bits x
instance : Add Fine := ⟨fun x y => (⟨x.lo + y.lo, x.hi + y.hi⟩ : Fix)⟩
instance : Neg Fine := ⟨fun x => (⟨-x.hi, -x.lo⟩ : Fix)⟩
/-- The product, as from `Fix.mul`. Most coefficients have a sign, and then the two products that count are known. -/
def mul (x y : Fine) : Fine :=
  let of := fun (a b c d : Int) => (⟨(a * b) >>> bits, Fix.up (c * d) bits⟩ : Fix)
  if 0 ≤ x.lo then
    if 0 ≤ y.lo then of x.lo y.lo x.hi y.hi else if y.hi ≤ 0 then of x.hi y.lo x.lo y.hi else Fix.mul bits x y
  else if x.hi ≤ 0 then
    if 0 ≤ y.lo then of x.lo y.hi x.hi y.lo else if y.hi ≤ 0 then of x.hi y.hi x.lo y.lo else Fix.mul bits x y
  else Fix.mul bits x y
instance : Mul Fine := ⟨mul⟩
/-- `x` times a whole number, which is exact. -/
def many (n : Nat) (x : Fine) : Fine := (⟨n * x.lo, n * x.hi⟩ : Fix)
def half (x y : Fine) : Fine := (⟨(x.lo + y.lo) >>> 1, Fix.up (x.hi + y.hi) 1⟩ : Fix)
end Fine

/-- A polynomial in the two parameters of a piece. -/
abbrev Grid := Bez (Bez Fine)

/-- `Weighed` is the quotient of a polynomial by the `k`th power of a piece's weight. -/
structure Weighed where
  num : Grid
  k : Nat

/-- `a.raised w n` is the numerator of `a` over the `n`th power of the weight `w`. -/
def Weighed.raised (w : Grid) (a : Weighed) (n : Nat) : Grid := (List.range (n - a.k)).foldl (fun g _ => w * g) a.num

-- Passed explicitly where it is needed and never found by instance search, so it stays semireducible.
set_option warn.classDefReducibility false in
/-- The arithmetic of quotients by powers of the weight `w`. -/
def Weighed.arith (w : Grid) : Arith Weighed where
  add a b := let n := max a.k b.k; ⟨a.raised w n + b.raised w n, n⟩
  sub a b := let n := max a.k b.k; ⟨a.raised w n + ⟨(b.raised w n).c.map fun r => ⟨r.c.map fun x => -x⟩⟩, n⟩
  mul a b := ⟨a.num * b.num, a.k + b.k⟩
  of c := ⟨⟨[⟨[Fine.ofIv (Iv.ofSurd c Fine.bits)]⟩]⟩, 0⟩

def Iv.mid (x : Iv) : Rat := (x.lo + x.hi) / 2
/-- `x.over` is the reciprocal of the positive enclosure `x`. -/
def Iv.over (x : Iv) : Iv := ⟨down x.hi⁻¹, up x.lo⁻¹⟩
def V3.mid (p : V3 Iv) : V3 Rat := ⟨p.x.mid, p.y.mid, p.z.mid⟩
/-- The enclosure that holds the one point `p`. -/
def V3.iv (p : V3 Rat) : V3 Iv := ⟨.ofRat p.x, .ofRat p.y, .ofRat p.z⟩
/-- `v.long` encloses the length of `v`. -/
def V3.long (v : V3 Iv) : Iv := Iv.sqrtOfSquare (v.dot v)

/-- `s.gradOver b` encloses the gradient of the polynomial of `s` over the box `b`, which is rounded outward first. -/
def Surf.gradOver (s : Surf) (b : V3 Iv) : V3 Iv :=
  let o := Iv.ofRat 0; let i := Iv.ofRat 1
  let wide := fun (x : Iv) => (⟨Iv.down x.lo, Iv.up x.hi⟩ : Iv)
  (s.poly (⟨⟨wide b.x, ⟨i, o, o⟩⟩, ⟨wide b.y, ⟨o, i, o⟩⟩, ⟨wide b.z, ⟨o, o, i⟩⟩⟩ : V3 Brep.Slope)).d

/-- `s.onSheet b` holds only if every zero of the polynomial of `s` in the box `b` is a point of the surface `s`. The
polynomial of some surfaces has others: a cone's has its other nappe, and a torus's that crosses itself its inner side. -/
def Surf.onSheet (s : Surf) (b : V3 Iv) : Bool :=
  let above := fun (x : Iv) => x.signOf == some 1
  let below := fun (x : Iv) => x.signOf == some (-1)
  let apart := fun (p q : Iv) => below p && above q || above p && below q
  match s with
  | .cone c a _ => above ((V3.of a).dot (b - V3.of c))
  | .torus c _ R r => (if R.sign > 0 then above else below) (Surf.twice c R r b)
  | .spun c a q => let (p, q, _) := Surf.turning a q (b - V3.of c); apart p q
  -- Where `k` is positive, the point where `x` is `-k` is a zero apart from the cubic.
  | .wall c v w k => k.sign ≤ 0 || above ((Surf.flat v w (b - V3.of c)).1 + Iv.ofSurd k)
  | .lathe c a o v w k =>
    let (p, q, r2, x, x0) := Surf.lathed a o v w k (b - V3.of c)
    apart p q && (k.sign ≤ 0 || above (x * Iv.sqrtOfSquare r2 + x0 + Iv.ofSurd k))
  | .husk c u v w long s =>
    let (_, o, c2, c1, _) := Surf.husked u v w long s (b - V3.of c)
    (if s.sign < 0 then below o else above o) && (above c2 || above c1)
  | .eave c u w a =>
    let ((_, o, c2, c1, _), z) := Surf.eaved u w a (b - V3.of c)
    (above z && below o || below z && above o) && (above c2 || above c1)
  | .plate c u w s =>
    let ((_, o, c2, c1, _), e) := Surf.plated u w s (b - V3.of c)
    below o || above o && above e && (above c2 || above c1)
  | .bead .. => false
  | _ => true

/-- The least and the greatest size of what the enclosure `x` holds. The least is below zero where `x` holds zero in its midst. -/
def Iv.size (x : Iv) : Rat × Rat := (max x.lo (-x.hi), max x.hi (-x.lo))

namespace Surf

/-- `pinched v w g` is a bound such that `|V| ≤ v` where the product of `V` and a number in `w` is no larger, if there is one. That
number is off `V` by one in `g` at most. -/
def pinched (v : Rat) (w g : Iv) : Option Rat :=
  if w.size.1 > 0 then some (v * w.size.1) else let x := v - g.size.2; if x > 0 then some (x * x) else none

/-- `fromAxis a w` encloses the distance from the axis through the origin along `a`, for the points in the box `w`. -/
def fromAxis (a : P3) (w : V3 Iv) : Iv :=
  let h := (V3.of a).dot w
  Iv.sqrtOfSquare (w.dot w - Iv.ofSurd (1 / a.dot a) * (h * h))

/-- The box `w` with `d` more on each side, and with the direction `a`, along which functions are differentiated. -/
def sloped (a : P3) (w : V3 Iv) (d : Rat) : V3 Brep.Slope :=
  let one := fun (x : Iv) (a : Surd) => (⟨⟨Iv.down (x.lo - d), Iv.up (x.hi + d)⟩, ⟨Iv.ofSurd a, .ofRat 0, .ofRat 0⟩⟩ : Brep.Slope)
  ⟨one w.x a.x, one w.y a.y, one w.z a.z⟩

/-- `turnedPinch a w d p q p' q'` is the bound of `pinch` for a curve turned about `a`, which is where `q + p ρ` is zero. The numbers
`p'` and `q'` are the rates of `p` and `q` along `a`. -/
def turnedPinch (a : P3) (w : V3 Iv) (d : Rat) (p q p' q' : Iv) : Option Rat :=
  let ρ := fromAxis a w
  let m := (q' + p' * ρ).size.1 / (V3.of a : V3 Iv).long.hi
  if m > 0 then pinched (m * d) (q - p * ρ) (p * ρ * .ofRat 2) else none

/-- `s.pinch d b` is a bound such that every point of the box `b` where the polynomial of `s` is no larger is within `d` of
`s`, if there is one that needs no gradient of the polynomial. It is for a surface that comes to a point or crosses itself
where it meets its axis, as the gradient is zero there.

On a cone the polynomial is `ρ² - k² h²`, and `(ρ - k |h|)²` is no larger. For a torus, and for a turned conic or cubic, the
polynomial is a product `V W` of which `V` alone is zero on the surface, and `W` is `V` and a multiple of `ρ`, the distance
from the axis. So `V` is small where the product is and `W` is not, or where both the product and `ρ` are.
* For a torus, `V` is `D² - r²` with the distance `D` from the tube's centre, and `|D - r|` is at most `|V| / r`. Where the tube
  meets the axis, `√(r² - R²)` from the middle of the torus, the surface ends, and beyond it may be as far as `|V| / √(r² - R²)`.
* For a turned curve `V` is `q + p ρ`, and moving along the axis changes it at a rate of at least `m`. -/
def pinch (s : Surf) (d : Rat) (b : V3 Iv) : Option Rat :=
  let long := fun (v : P3) => (V3.of v : V3 Iv).long
  match s with
  | .cone c a k2 =>
    -- Just behind the apex, it is the apex that is near.
    let h := (V3.of a).dot (b - V3.of c)
    let k := 1 + (Iv.ofSurd k2).hi
    if h.lo ≥ -(d * (long a).lo / (2 * (1 + k))) then some ((d / 2) * (d / 2)) else none
  | .horn _ u w _ => let k := d / ((long u).hi + (long w).hi); some (k * k)
  | .quad _ _ p q k => if k.sign > 0 && (q * q - 4 * p * k).isZero then some (d * d) else none
  | .torus c a R r =>
    let g := Iv.ofSurd (2 * R) * fromAxis a (b - V3.of c)
    let k := twice c R r b
    let v := (if (R - r).sign ≥ 0 then Iv.ofSurd r else Iv.sqrtOfSquare (.ofSurd (r * r - R * R))).lo * d
    -- `twice` is `V + 2 R ρ`, and has the sign of `R` where the point is nearer to the tube's own side.
    let outer := if R.sign > 0 then k.lo > 0 else k.hi < 0
    if outer then pinched v (k + g) g else pinched v ⟨0, 0⟩ (g + g)
  | .spun c a f =>
    let w := b - V3.of c
    let (p, q, _) := turning a f w
    let (p', q', _) := turning a f (sloped a w d)
    turnedPinch a w d p q p'.d.x q'.d.x
  | .lathe c a o v u k =>
    let w := b - V3.of c
    let (p, q, _) := lathed a o v u k w
    let (p', q', _, x, x0) := lathed a o v u k (sloped a w d)
    -- Where `k` is positive, the point where `x` is `-k` is a zero apart from the cubic.
    if k.sign > 0 && (x.at_ * fromAxis a w + x0.at_ + Iv.ofSurd k).lo ≤ 0 then none else turnedPinch a w d p q p'.d.x q'.d.x
  | _ => none

end Surf

/-- A point of space with its weight, by which its coordinates are multiplied. -/
structure Pole where
  x : Fine
  y : Fine
  z : Fine
  w : Fine
deriving Inhabited

namespace Pole
def half (p q : Pole) : Pole := ⟨p.x.half q.x, p.y.half q.y, p.z.half q.z, p.w.half q.w⟩
/-- The point `p` with the weight `w`. -/
def of (p : V3 Iv) (w : Iv := .ofRat 1) : Pole := ⟨.ofIv (p.x * w), .ofIv (p.y * w), .ofIv (p.z * w), .ofIv w⟩
/-- The point itself, if its weight is positive. -/
def place (p : Pole) : V3 Iv :=
  let w := p.w.iv
  if w.lo = 1 && w.hi = 1 then ⟨p.x.iv, p.y.iv, p.z.iv⟩ else
    let k := Iv.over w; ⟨p.x.iv.mul k Fine.bits, p.y.iv.mul k Fine.bits, p.z.iv.mul k Fine.bits⟩
end Pole

/-- A `Patch` is a rational Bézier piece, given by its control points in rows along the second parameter. In a piece of a
curve each row is one point. -/
structure Patch where
  net : List (List Pole)
deriving Inhabited

namespace Patch

/-- A piece of a curve. -/
def curve (l : List Pole) : Patch := ⟨l.map ([·])⟩

/-- `sound p` holds when the piece `p` has points, as many in each row, all of positive weight. -/
def sound (p : Patch) : Bool :=
  match p.net with
  | r :: _ => !r.isEmpty && p.net.all fun s => s.length = r.length && s.all fun q => q.w.lo > 0
  | [] => false

/-- `cut mid l` is the two halves of the Bézier piece with the control points `l`, by **de Casteljau's algorithm**. -/
def cut {α : Type} (mid : α → α → α) (l : List α) : List α × List α := go l.length l [] []
where go : Nat → List α → List α → List α → List α × List α
  | 0, _, a, b => (a.reverse, b)
  | n + 1, l, a, b => go n (List.zipWith mid l (l.drop 1)) (l.take 1 ++ a) (l.drop (l.length - 1) ++ b)

/-- The smallest box about the control points, which holds the piece. -/
def box (p : Patch) : V3 Iv :=
  match p.net.flatten.map Pole.place with
  | q :: l =>
    let join := fun (a b : Iv) => (⟨min a.lo b.lo, max a.hi b.hi⟩ : Iv)
    l.foldl (fun a b => ⟨join a.x b.x, join a.y b.y, join a.z b.z⟩) q
  | [] => default

def first (p : Patch) : Pole := (p.net.headD []).headD default
def last (p : Patch) : Pole := (p.net.getLastD []).getLastD default

/-- The two halves of the piece `p`, across the parameter along which it is longer. -/
def halves (p : Patch) : Patch × Patch :=
  -- A curve has only one direction to cut. Compare the corner distances only for a surface.
  let longer := fun (_ : Unit) =>
    let far := fun (a b : Pole) => let d := b.place - a.place; (d.dot d).mid
    let along := far p.first ((p.net.getLastD []).headD default) +
      far ((p.net.headD []).getLastD default) p.last
    let across := far p.first ((p.net.headD []).getLastD default) +
      far ((p.net.getLastD []).headD default) p.last
    along ≥ across
  if (p.net.headD []).length < 2 || (p.net.length ≥ 2 && longer ()) then
    let (a, b) := cut (List.zipWith Pole.half) p.net; (⟨a⟩, ⟨b⟩)
  else let l := p.net.map (cut Pole.half); (⟨l.map (·.1)⟩, ⟨l.map (·.2)⟩)

/-- `p.table f` is the polynomial with the values `f` at the control points of `p`. -/
def table (p : Patch) (f : Pole → Fine) : Grid :=
  let n := Bez.binomials (p.net.length - 1); let m := Bez.binomials ((p.net.headD []).length - 1)
  ⟨(p.net.zip n).map fun (r, i) => ⟨(r.zip m).map fun (q, j) => (f q).many (i * j)⟩⟩

/-- `p.along s` is the polynomial of the surface `s` along the piece `p`, with the weight that it is divided by. -/
def along (p : Patch) (s : Surf) : Weighed × Grid :=
  let w := p.table (·.w)
  (@Surf.poly Weighed (Weighed.arith w) s ⟨⟨p.table (·.x), 1⟩, ⟨p.table (·.y), 1⟩, ⟨p.table (·.z), 1⟩⟩, w)

/-- `small w f e` holds only if `f` is within `±e` over the whole piece whose weight is `w`. -/
def small (w : Grid) (f : Weighed) (e : Rat) : Bool :=
  let e : Fine := (⟨(e * (2 ^ Fine.bits : Nat)).floor, (e * (2 ^ Fine.bits : Nat)).floor⟩ : Fix)
  let one : Weighed := ⟨⟨[⟨[Fine.ofRat 1]⟩]⟩, 0⟩
  let w := one.raised w f.k
  f.num.c.length = w.c.length && (f.num.c.zip w.c).all fun (a, b) => a.c.length = b.c.length && (a.c.zip b.c).all fun (x, y) =>
    let y := e * y; x.hi ≤ y.lo && -y.lo ≤ x.lo

def grown (b : V3 Iv) (d : Rat) : V3 Iv :=
  let one := fun (x : Iv) => (⟨x.lo - d, x.hi + d⟩ : Iv); ⟨one b.x, one b.y, one b.z⟩

/-- `p.holds s d` holds only if every point of the piece `p` is within `d` of the surface `s`.

Over the box of the piece, and `d` further on each side, the polynomial `f` of `s` rises along some direction `e` at a rate
of at least `m`. Where `|f| ≤ m d`, it is therefore zero no more than `d` away. Where that shows nothing, `Surf.pinch` may. -/
def holds (p : Patch) (s : Surf) (d : Rat) : Bool :=
  let box := p.box
  let b := grown box d
  let g := s.gradOver b
  let e := V3.iv g.mid
  let m := g.dot e
  let bound := if m.lo > 0 && s.onSheet b then some (m.lo * d / (V3.long e).hi) else s.pinch d box
  match bound with
  | some e => let (f, w) := p.along s; small w f e
  | none => false

/-- `off s d q` holds only if the point `q` is further than `d` from the surface `s`: a whole box about it is on one side. The box is
rounded outward first, as the polynomial has the digits of its corners many times over. -/
def off (s : Surf) (d : Rat) (q : Pole) : Bool :=
  let b := grown q.place d
  let wide := fun (x : Iv) => (⟨Iv.down x.lo, Iv.up x.hi⟩ : Iv)
  (s.sideIv ⟨wide b.x, wide b.y, wide b.z⟩).isSome

/-- The work of a step of `lies`: about how many products of coefficients the polynomial of `s` along `p` takes, and as many again as a
polynomial of the least degree for the gradient over the box. -/
def work (p : Patch) (s : Surf) : Nat :=
  let degree := match s with
    | .plane .. => 1
    | .sphere .. | .cyl .. | .cone .. | .quad .. | .tube .. | .trough .. | .horn .. | .egg .. => 2
    | .saddle .. | .wall .. => 3
    | .torus .. | .spun .. => 4
    | .lathe .. => 6
    | .husk .. | .bead .. | .eave .. | .plate .. => 8
  -- The factors of the last products have half the degree of their product.
  let size := fun (n : Nat) => degree * (n - 1) / 2 + 1
  (size p.net.length * size (p.net.headD []).length) ^ 2 + 100

/-- `measured s` holds for the surfaces that `holds` may show a piece to be near to. The polynomials of the others have a degree
that would take a time of their own, and their gradients are zero along the ellipse that these surfaces follow. -/
def measured : Surf → Bool | .bead .. | .eave .. | .plate .. => false | _ => true

/-- The longest side of the given interval box. -/
private def width (b : V3 Iv) : Rat :=
  max (b.x.hi - b.x.lo) (max (b.y.hi - b.y.lo) (b.z.hi - b.z.lo))

/-- The longest side of the box of `p`. -/
def wide (p : Patch) : Rat := width p.box

/-- `lies s d n l work` is `some true` only if every point of the pieces `l` is within `d` of the surface `s`, and `some false`
only if one of their points is further away. We halve the pieces until each is decided, or so much shorter than `d` that a box
about it is no larger than one about a point, in at most `n` steps, and with as much work at most as `work` says. These are limits on
time alone. With it comes the work that is left. -/
def lies (s : Surf) (d : Rat) (n : Nat) (l : List Patch) (work : Nat) : Option Bool × Nat :=
  go (if measured s then n else 0) l true work
where
  far (p : Patch) : Bool := off s d p.first || off s d p.last
  go : Nat → List Patch → Bool → Nat → Option Bool × Nat
  | _, [], told, w => (if told then some true else none, w)
  | 0, l, _, w => (if l.any far then some false else none, w)
  | n + 1, p :: l, told, w =>
    let k := p.work s
    if w < k then (if (p :: l).any far then some false else none, 0)
    else if p.holds s d then go n l told (w - k)
    else if far p then (some false, w - k)
    else if p.wide ≤ d / 16 then go n l false (w - k)
    else let (a, b) := p.halves; go n (a :: b :: l) told (w - k)

/-- `comes q d n l` is `some true` only if one of the pieces `l` has a point within `d` of the point `q`, and `some false`
only if none has. It takes at most `n` steps. -/
def comes (q : V3 Iv) (d : Rat) (n : Nat) (l : List Patch) (told : Bool := true) : Option Bool :=
  let within := fun (p : Pole) => (p.place - q).long.hi ≤ d
  match n, l with
  | _, [] => if told then some false else none
  | 0, _ => none
  | n + 1, p :: l =>
    if within p.first || within p.last then some true else
      let original := p.box
      let b := grown original d
      let apart := fun (x y : Iv) => x.hi < y.lo || y.hi < x.lo
      if apart b.x q.x || apart b.y q.y || apart b.z q.z then comes q d n l told
      else if width original ≤ d / 2 then comes q d n l false
      else let (a, b) := p.halves; comes q d n (a :: b :: l) told

/-- `beyond o e d n l` is the part of the pieces `l` where `e · (x - o)` is positive, but for what is within `d` of where it is
zero, or not reached in `n` steps. -/
def beyond (o e : V3 Iv) (d : Rat) : Nat → List Patch → List Patch
  | _, [] => []
  | 0, _ => []
  | n + 1, p :: l =>
    let x := e.dot (p.box - o)
    if x.lo ≥ 0 then p :: beyond o e d n l
    else if x.hi ≤ 0 || p.wide ≤ d then beyond o e d n l
    else let (a, b) := p.halves; beyond o e d n (a :: b :: l)

/-- The control points of a piece of a curve. -/
def places (p : Patch) : List (V3 Iv) := p.net.map fun r => (r.headD default).place

/-- `slight k v w` holds only if the cosine of the angle between the vectors `v` and `w` is at least `k`, or one of them is zero. -/
def slight (k : Rat) (v w : V3 Iv) : Bool :=
  let x := (v.dot w).lo
  x ≥ 0 && x * x ≥ k * k * ((v.dot v).hi * (w.dot w).hi)

/-- The way from the start of the piece `p` to its end. -/
def chord (p : Patch) : V3 Iv := (p.places.getLastD default) - p.places.headD default

/-- `p.steady` holds only if each leg of the control polygon of the piece `p` is within 29° of its chord, where the cosine is 7/8. The curve
then has a part of its speed along the chord throughout: it does not turn back, and is at most 8/7 times as long as the chord. Where two such
pieces follow each other without a corner, their chords are less than 60° apart. -/
def steady (p : Patch) : Bool :=
  let c := p.chord
  (c.dot c).lo > 0 && (p.places.zip (p.places.drop 1)).all fun (a, b) => slight (mkRat 7 8) (b - a) c

/-- The parts of the piece `p`, halved at most `n` times over until each is `steady` or no wider than `m`. -/
def parts (m : Rat) : Nat → Patch → List Patch
  | 0, p => [p]
  | n + 1, p => if p.steady || p.wide ≤ m then [p] else let (a, b) := p.halves; parts m n a ++ parts m n b

/-- `crosses s t m n l` holds only if the surfaces `s` and `t` meet at an angle everywhere along the pieces `l`, and the chord of each piece
wider than `m` leads the same way along the curve in which they meet, which is the way `way` if that is given. So the pieces do not lead back,
however slight the angle is and however far beside each other two ways may then be. -/
def crosses (s t : Surf) (m : Rat) (way : Option Bool) : Nat → List Patch → Bool
  | _, [] => true
  | 0, _ => false
  | n + 1, p :: l =>
    let b := p.box
    let w := (s.gradOver b).cross (t.gradOver b)
    let halved := fun (_ : Unit) => let (a, b) := p.halves; crosses s t m way n (a :: b :: l)
    if (w.dot ((V3.iv (s.gradOver b).mid).cross (V3.iv (t.gradOver b).mid))).lo > 0 then
      if p.wide ≤ m then crosses s t m way n l
      else
        let x := p.chord.dot w
        if x.lo > 0 || x.hi < 0 then way.getD (x.lo > 0) == (x.lo > 0 : Bool) && crosses s t m (some (x.lo > 0)) n l else halved ()
    else halved ()

end Patch
end LeanKernel
