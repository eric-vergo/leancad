import LeanKernel.Extent
import LeanKernel.Fit

/-!
# Whether a curve lies on a surface that is given by control points

In this file we show that a Bézier piece of a curve is within a distance of a patch of a surface, where neither has an equation to put
the other into. We look for a path in the parameters of the patch that goes along with the curve. How it is found, in floating point,
does not matter. What counts is that the difference of the curve and the patch along that path is a quotient of polynomials, and
its Bernstein coefficients bound it from end to end (`Upon.holds`).

A surface that a curve sweeps out, along a direction or about an axis, is patches too.

## Main definitions

* `Patch.drawn`, `Patch.turned`: the patches that a piece of a curve sweeps out.
* `Upon.holds`: whether a curve is near a patch along a path.
* `Upon.lies`: whether pieces of a curve are near patches.

## Tags

Bézier patch, composition, Bernstein polynomial, Gauss–Newton method, parameter curve
-/

namespace LeanKernel

namespace Patch

/-- The patch that the piece `p` of a curve sweeps out from `-far` to `far` times the vector `v`. -/
def drawn (v : V3 Iv) (far : Rat) (p : Patch) : Patch :=
  let to := fun (q : Pole) (t : Rat) =>
    let on := fun (x : Fine) (y : Iv) => x + q.w * .ofIv (y * .ofRat t)
    (⟨on q.x v.x, on q.y v.y, on q.z v.z, q.w⟩ : Pole)
  ⟨p.net.map fun r => r.flatMap fun q => [to q (-far), to q far]⟩

/-- The four patches, each a quarter of a turn, that the piece `p` of a curve sweeps out about the line through `o` along `z`, a
vector of length one. -/
def turned (o z : V3 Iv) (p : Patch) : List Patch :=
  let neg := fun (v : V3 Fine) => (⟨-v.x, -v.y, -v.z⟩ : V3 Fine)
  let one := fun (q : Pole) =>
    let (o, z) := (V3.mk (Fine.ofIv o.x) (.ofIv o.y) (.ofIv o.z), V3.mk (Fine.ofIv z.x) (.ofIv z.y) (.ofIv z.z))
    -- All is multiplied by the weight.
    let from_ := (⟨q.x + -(q.w * o.x), q.y + -(q.w * o.y), q.z + -(q.w * o.z)⟩ : V3 Fine)
    let h := z.x * from_.x + z.y * from_.y + z.z * from_.z
    let up := (⟨h * z.x, h * z.y, h * z.z⟩ : V3 Fine)
    let a := (⟨from_.x + -up.x, from_.y + -up.y, from_.z + -up.z⟩ : V3 Fine)
    let b := (⟨z.y * a.z + -(z.z * a.y), z.z * a.x + -(z.x * a.z), z.x * a.y + -(z.y * a.x)⟩ : V3 Fine)
    let c := (⟨q.w * o.x + up.x, q.w * o.y + up.y, q.w * o.z + up.z⟩ : V3 Fine)
    [(a, b), (b, neg a), (neg a, neg b), (neg b, a)].map fun (a, b) =>
      -- The quarter is `((1 - t²) a + 2 t b) / (1 + t²)`, and these are its control points.
      let to := fun (f : V3 Fine → Fine) => (f c + f a, f c + f a + f b, (f c).many 2 + (f b).many 2)
      let (x, y, z) := (to (·.x), to (·.y), to (·.z))
      ([⟨x.1, y.1, z.1, q.w⟩, ⟨x.2.1, y.2.1, z.2.1, q.w⟩, ⟨x.2.2, y.2.2, z.2.2, q.w.many 2⟩] : List Pole)
  let all := p.net.map fun r => one (r.headD default)
  (List.range 4).map fun k => ⟨all.map (·.getD k [])⟩

end Patch

namespace Upon

/-- A polynomial in one parameter, by its Bernstein coefficients times the binomial coefficients. -/
private abbrev Poly := Bez Fine

/-- The Bernstein polynomials of degree `n` at the polynomial `u`, where `u'` is `1 - u`. -/
private def powers (n : Nat) (u u' : Poly) : List Poly :=
  let up := fun (x : Poly) => (List.range n).foldl (init := [(⟨[.ofRat 1]⟩ : Poly)]) fun l _ => l ++ [l.getLastD default * x]
  ((List.zipWith (· * ·) (up u) (up u').reverse).zip (Bez.binomials n)).map fun (x, k) => ⟨x.c.map (Fine.many k)⟩

/-- `holds c p u v e` holds only if each point of the piece `c` of a curve is within `e`, in each coordinate, of the point of the patch `p`
at the parameters `u` and `v`. These are polynomials of the parameter of `c`, given by Bernstein coefficients from 0 to 1. -/
def holds (c p : Patch) (u v : List Rat) (e : Rat) : Bool :=
  let poly := fun (l : List Rat) => (⟨(l.zip (Bez.binomials (l.length - 1))).map fun (x, k) => (Fine.ofRat x).many k⟩ : Poly)
  let both := fun (n : Nat) (l : List Rat) => powers n (poly l) (poly (l.map (1 - ·)))
  let us := both (p.net.length - 1) u
  let vs := both ((p.net.headD []).length - 1) v
  let sum := fun (l : List Poly) => l.tail.foldl (· + ·) (l.headD ⟨[]⟩)
  -- The patch along the path, and the curve, each a coordinate times the weight.
  let on := fun (f : Pole → Fine) => sum (List.zipWith (fun (x : Poly) r => x * sum (List.zipWith (fun (y : Poly) q => ⟨y.c.map (f q * ·)⟩) vs r)) us p.net)
  let of := fun (f : Pole → Fine) => (⟨(c.net.zip (Bez.binomials (c.net.length - 1))).map fun (r, k) => (f (r.headD default)).many k⟩ : Poly)
  let (w, w') := (on (·.w), of (·.w))
  let most := (w * w').c.map (Fine.ofRat e * ·)
  c.sound && p.sound && (u ++ v).all (fun x => 0 ≤ x && x ≤ 1) && [Pole.x, Pole.y, Pole.z].all fun f =>
    let l := (of f * w + ⟨(on f * w').c.map (- ·)⟩).c
    l.length = most.length && (l.zip most).all fun (x, y) => x.hi ≤ y.lo && -y.lo ≤ x.lo

/-! ### The path, in floating point -/

open scoped FloatConst

/-- A patch with its box and its control points in floating point, each four numbers. -/
structure Piece where
  patch : Patch
  box : V3 Iv
  du : Nat
  dv : Nat
  poles : FloatArray

private def float (x : Fine) : Float := Rat.float x.iv.mid

def Piece.of (p : Patch) : Piece :=
  ⟨p, p.box, p.net.length - 1, (p.net.headD []).length - 1,
    p.net.flatten.foldl (fun a q => (((a.push (float q.x)).push (float q.y)).push (float q.z)).push (float q.w)) .empty⟩

/-- The Bernstein polynomials of degree `n` at `t`, and their derivatives. -/
private def bernstein (n : Nat) (t : Float) : FloatArray × FloatArray := Id.run do
  let mut b : FloatArray := .mk #[1]
  let mut d : FloatArray := .mk #[0]
  for m in [0:n] do
    let below := fun (i : Nat) => if i = 0 then 0 else b.get! (i - 1)
    let here := fun (i : Nat) => if i ≤ m then b.get! i else 0
    if m + 1 = n then d := .mk ((Array.range (n + 1)).map fun i => n.real * (below i - here i))
    b := .mk ((Array.range (m + 2)).map fun i => (1 - t) * here i + t * below i)
  return (b, d)

/-- The point of a patch at `(u, v)` with its two derivatives. -/
private def Piece.at_ (s : Piece) (u v : Float) : F3 × F3 × F3 := Id.run do
  let (a, a') := bernstein s.du u
  let (b, b') := bernstein s.dv v
  let mut l : FloatArray := .mk (Array.replicate 12 0)
  for i in [0:s.du + 1] do
    for j in [0:s.dv + 1] do
      let k := 4 * (i * (s.dv + 1) + j)
      let (x, y, z) := (a.get! i * b.get! j, a'.get! i * b.get! j, a.get! i * b'.get! j)
      for m in [0:4] do
        let q := s.poles.get! (k + m)
        l := l.set! m (l.get! m + x * q)
        l := l.set! (4 + m) (l.get! (4 + m) + y * q)
        l := l.set! (8 + m) (l.get! (8 + m) + z * q)
  let w := 1 / l.get! 3
  let p : F3 := ⟨l.get! 0 * w, l.get! 1 * w, l.get! 2 * w⟩
  let rate := fun (k : Nat) => (⟨(l.get! k - p.x * l.get! (k + 3)) * w, (l.get! (k + 1) - p.y * l.get! (k + 3)) * w,
    (l.get! (k + 2) - p.z * l.get! (k + 3)) * w⟩ : F3)
  return (p, rate 4, rate 8)

private def apart (p q : F3) : Float := F3.len (p - q)

/-- The parameters of the point of a patch nearest to `q`, by the **Gauss–Newton method** from `(u, v)`, which stays within the patch. It goes
on as long as it comes nearer, or to as many steps as a float has digits. -/
private def Piece.foot (s : Piece) (q : F3) (u v : Float) : Float × Float := Id.run do
  let in_ := fun (x : Float) => max 0 (min 1 x)
  let mut u := u
  let mut v := v
  let mut now := s.at_ u v
  for _ in [0:53] do
    let (p, a, b) := now
    let r := q - p
    let (aa, ab, bb, ar, br) := (a.dot a, a.dot b, b.dot b, a.dot r, b.dot r)
    let det := aa * bb - ab * ab
    -- Where the patch comes to a point or an end of it is in the way, one parameter does it.
    let onlyU := (in_ (u + ar / aa), v); let onlyV := (u, in_ (v + br / bb))
    let full := (u + (ar * bb - br * ab) / det, v + (br * aa - ar * ab) / det)
    let ways := [(in_ full.1, in_ full.2), onlyU, onlyV].filter fun (x, y) => !x.isNaN && !y.isNaN
    let mut best := (u, v, now)
    for (x, y) in ways do
      let next := s.at_ x y
      if apart next.1 q < apart best.2.2.1 q then best := (x, y, next)
    if !(apart best.2.2.1 q < apart p q) then break
    (u, v, now) := best
  return (u, v)

/-- The parameters of a point of the patch within `e` of `q`, if one is found. The search begins at the nearest of points across the
patch, two for each degree and one more, since a polynomial has no more turns than that. Where that leads nowhere it begins at the next one:
a side of the patch may be one point, and then only some of the ways from there lead to `q`. -/
private def Piece.find (s : Piece) (q : F3) (e : Float) : Option (Float × Float) :=
  let l := fun (n : Nat) => (List.range (2 * n + 1)).map fun i => i.real / (2 * n).real
  let all := (l s.du).flatMap fun u => (l s.dv).map fun v => (apart (s.at_ u v).1 q, u, v)
  ((all.mergeSort fun a b => a.1 ≤ b.1).take (2 * max s.du s.dv + 1)).findSome? fun (_, u, v) =>
    let (u, v) := s.foot q u v
    if apart (s.at_ u v).1 q ≤ e then some (u, v) else none

/-- The point of a piece of a curve at `t`. -/
private def Piece.point (c : Piece) (t : Float) : F3 := (c.at_ t 0).1

/-- The highest degree of a path. The work of `holds` goes up with the square of it, and the number of pieces that a curve is cut into
goes down with the root of one more than it, which for the nine digits of a file's accuracy (`Reread.accuracy`) is least about here. -/
private def degree : Nat := 7

/-- A path in the parameters of the patch `s` along the piece `c`, by the points nearest to some of its points, for a distance of `e`: a half of
it for those points and a quarter for the path between them along each parameter. The path has the lowest degree that does. -/
private def path (c s : Piece) (e : Float) : Option (List Rat × List Rat) := do
  let ts := Net.spots degree
  let start ← s.find (c.point (1 / 2)) (e / 2)
  -- Each point is found from the one before it, from the middle out.
  let order := (Array.range ts.size).qsort fun i j => ts[i]! < ts[j]!
  let (low, high) := order.partition fun i => ts[i]! < 1 / 2
  let walk := fun (l : Array Nat) => (l.foldl (init := (start, ([] : List (Nat × Float × Float)))) fun (from_, all) i =>
    let x := s.foot (c.point ts[i]!) from_.1 from_.2; (x, (i, x) :: all)).2
  let found := walk low.reverse ++ walk high
  let at_ ← (Array.range ts.size).mapM fun i => (found.find? (·.1 = i)).map (·.2)
  guard ((Array.range ts.size).all fun i => apart (s.at_ at_[i]!.1 at_[i]!.2).1 (c.point ts[i]!) ≤ e / 2)
  let rates := at_.map fun (u, v) => let (_, a, b) := s.at_ u v; (F3.len a, F3.len b)
  let along := fun (f : Float × Float → Float) => do
    let tol := e / 4 / rates.foldl (fun m x => max m (f x)) 0
    let l := at_.map f
    let (lo, hi) := (l.foldl min 1, l.foldl max 0)
    if hi - lo < tol then return [floatRat ((lo + hi) / 2)]
    let l ← Net.polesOf degree (l.map fun x => ⟨x, 0, 0⟩) tol
    return l.toList.map fun p => floatRat (max 0 (min 1 p.x))
  return (← along (·.1), ← along (·.2))

/-- How far the piece `c`, which begins on the patch `s`, goes on before it leaves it by `e`, if it does. We halve the way as often as a float
has digits. -/
private def until_ (c s : Piece) (e : Float) : Option Float := do
  let start ← s.find (c.point 0) e
  let on := fun (t : Float) (from_ : Float × Float) =>
    let q := c.point t; let (u, v) := s.foot q from_.1 from_.2
    if apart (s.at_ u v).1 q ≤ e then some (u, v) else none
  guard ((on 1 start).isNone)
  let (t, _, _) := (List.range 53).foldl (init := ((0 : Float), (1 : Float), start)) fun (a, b, from_) _ =>
    let m := (a + b) / 2
    match on m from_ with | some x => (m, b, x) | none => (a, m, from_)
  guard (0 < t)
  return t

/-- The piece `p` of a curve cut in two at `t`. -/
private def cutAt (t : Rat) (p : Patch) : Patch × Patch :=
  let (x, y) := (Fine.ofRat (1 - t), Fine.ofRat t)
  let mix := fun (a b : Pole) => (⟨x * a.x + y * b.x, x * a.y + y * b.y, x * a.z + y * b.z, x * a.w + y * b.w⟩ : Pole)
  let (a, b) := Patch.cut (List.zipWith mix) p.net
  (⟨a⟩, ⟨b⟩)

/-- About how many products of coefficients `holds` takes for the piece `c` and the patch `s`, on a path of the degrees `j` and `k`. -/
private def work (c s : Piece) (j k : Nat) : Nat :=
  let (m, n) := (j * s.du + 1, k * s.dv + 1)
  4 * (s.du + 1) * n * (s.dv + 1 + m) + 6 * (c.du + 1) * (m + n)

/-- `lies l d c work` is `some true` only if every point of the pieces `c` of a curve is within `d` of one of the patches `l`, and `some false`
only if a point is further from all of them. The pieces are cut where they leave a patch, and halved, until each is near one. It takes as much work at most as
`work` says, and gives back what is left. -/
def lies (l : List Piece) (d : Rat) (c : List Patch) (work : Nat) : Option Bool × Nat :=
  go work (c.map (·, l)) work
where
  /-- A distance in space is no more than `7/4` times the greatest in a coordinate. -/
  e : Rat := d * mkRat 4 7
  go : Nat → List (Patch × List Piece) → Nat → Option Bool × Nat
    | _, [], w => (some true, w)
    | 0, _, _ => (none, 0)
    | n + 1, (p, near) :: rest, w =>
      let c := Piece.of p
      let b := Patch.grown c.box d
      let clear := fun (x y : Iv) => x.hi < y.lo || y.hi < x.lo
      let near := near.filter fun s => !(clear b.x s.box.x || clear b.y s.box.y || clear b.z s.box.z)
      if near.isEmpty then (some false, w) else
      let on := near.findSome? fun s => (path c s (Rat.float e)).map (s, ·)
      let cost := 100 * near.length + (on.map fun (s, u, v) => Upon.work c s (u.length - 1) (v.length - 1)).getD 0
      if w < cost then (none, 0)
      else if on.any fun (s, u, v) => holds p s.patch u v e then go n rest (w - cost)
      else if p.wide ≤ d / 16 then (none, w - cost)
      else
        let on := near.filterMap (until_ c · (Rat.float e / 4))
        let (x, y) := if on.isEmpty then p.halves else cutAt (floatRat (on.foldl max 0)) p
        go n ((x, near) :: (y, near) :: rest) (w - cost)

end Upon
end LeanKernel
