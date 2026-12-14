/-
Sheets side by side as one spline.

Two polynomials that meet along a whole side, where the one goes on as the other came and as many times as fast all along
it, are one spline with a knot there: the parts between its knots are as long as that many times. So are rows and columns of
them, and the points of it are those of the polynomials, gone in by at its knots (`blossom`): nothing is fitted anew. Each
knot is there as few times as keeps every polynomial what it was, which is asked of what comes out.

A ball's sheet along a wall whose curvature jumps is smooth over that place, but goes on there as many times as fast on one
side of the ball and as many others on the other: there are no numbers for which that is one ratio. Such are one spline as
well, with that knot there as often as its degree, where its numbers have a kink and it has none.

What is written of them is as much as is used, and by as few points as follow it: those polynomials were made each for itself,
so over a part or over more of them others may do with fewer (`thinned`). Where none do with fewer they stay as they are.
-/
import LeanKernel.Step
namespace LeanKernel.Net
open Step (W put ref refs)
open scoped FloatConst

/-- A sheet as a spline: its degrees, how many parts it has each way, from which number to which, and its points. -/
structure Splined where
  du : Nat
  dv : Nat
  nu : Nat
  nv : Nat
  us : Float × Float
  vs : Float × Float
  cols : Array (Array Pt)
deriving Inhabited

/-! ### How a sheet lies in its place -/

/-- A way a sheet can be turned in a place: each number of that forwards or back, and then the one for the other. -/
structure Turn where
  swap : Bool
  first : Bool
  second : Bool
deriving Inhabited

namespace Turn
def all : Array Turn := (Array.range 8).map fun (i : Nat) => ⟨decide (i / 4 = 1), decide (i % 2 = 1), decide (i / 2 % 2 = 1)⟩

/-- From the numbers of the place to the sheet's own. -/
def at_ (t : Turn) (u v : Float) : Float × Float :=
  let a := if t.first then 1 - u else u; let b := if t.second then 1 - v else v
  if t.swap then (b, a) else (a, b)
/-- And back. -/
def back (t : Turn) (x y : Float) : Float × Float :=
  let (a, b) := if t.swap then (y, x) else (x, y)
  (if t.first then 1 - a else a, if t.second then 1 - b else b)
/-- A way in the sheet's own numbers, as it goes in the place. -/
def way (t : Turn) (x y : Float) : Float × Float :=
  let (a, b) := if t.swap then (y, x) else (x, y)
  (if t.first then -a else a, if t.second then -b else b)
/-- Whether a sheet so turned looks the way it did. -/
def even (t : Turn) : Bool := (t.swap != t.first) == t.second
/-- The place itself turned a quarter round: its first number goes the way its second did. -/
def quarter (t : Turn) : Turn := ⟨!t.swap, t.second, !t.first⟩
end Turn

def Splined.turned (s : Splined) (t : Turn) : Splined :=
  let (du, dv, nu, nv) := if t.swap then (s.dv, s.du, s.nv, s.nu) else (s.du, s.dv, s.nu, s.nv)
  let m := du * nu; let n := dv * nv
  { du, dv, nu, nv, us := (0, 1), vs := (0, 1)
    cols := (Array.range (n + 1)).map fun (j : Nat) => (Array.range (m + 1)).map fun (i : Nat) =>
      let a := if t.first then m - i else i; let b := if t.second then n - j else j
      if t.swap then (s.cols[a]!)[b]! else (s.cols[b]!)[a]! }

/-- The place of it at two numbers from 0 to 1. -/
def Splined.at_ (s : Splined) (u v : Float) : Pt :=
  let part := fun (n : Nat) (x : Float) => let i := min (n - 1) (x * n.real).floor.toUInt64.toNat; ((i, x * n.real - i.real) : Nat × Float)
  let (i, x) := part s.nu u; let (j, y) := part s.nv v
  blossom ((s.cols.extract (s.dv * j) (s.dv * j + s.dv + 1)).map fun (l : Array Pt) =>
    blossom (l.extract (s.du * i) (s.du * i + s.du + 1)) 0 1 (Array.replicate s.du x)) 0 1 (Array.replicate s.dv y)

/-! ### Where one goes on as another -/

/-- Where a sheet ends by its first number (or begins), at one of its second: the place, and how fast it goes on there. -/
def Splined.brim (s : Splined) (last : Bool) (v : Float) : Pt × Pt :=
  let q := min (s.nv - 1) (v * s.nv.real).floor.toUInt64.toNat
  let at_ := fun (i : Nat) => blossom ((s.cols.extract (s.dv * q) (s.dv * q + s.dv + 1)).map fun (l : Array Pt) => l[i]!) 0 1
    (Array.replicate s.dv (v * s.nv.real - q.real))
  let m := s.du * s.nu; let i := if last then m - 1 else 0
  let a := at_ i; let b := at_ (i + 1)
  (if last then b else a, (b - a).smul m.real)

/-- How near the rates of one that is told to within `tol` are: those of a polynomial of degree `d` to within `2 d²` as much,
Markov's bound. -/
def Splined.known (s : Splined) (tol : Float) : Float := 2 * tol * (s.du * s.du * s.nu).real

/-- How many times as fast one sheet goes on where the first number of another ends, if it goes on as that came, at the same
places, that many times as fast all along: told at more places than two polynomials can have in common and be two. -/
def Splined.goesOn (a b : Splined) (tol : Float) : Option Float :=
  let n := (highest + 1) * max a.nv b.nv
  let l := (Array.range (n + 1)).map fun (i : Nat) => let v := i.real / n.real; (a.brim true v, b.brim false v)
  let (xy, xx, fast) := l.foldl (init := ((0, 0, 0) : Float × Float × Float)) fun (xy, xx, fast) ((_, x), (_, y)) =>
    (xy + x.dot y, xx + x.dot x, max fast y.len)
  let k := xy / xx
  let off := 1e-7 * fast + k * a.known tol + b.known tol
  -- (One may come to rest there, and then that says nothing.)
  if k > 1e-6 && k < 1e6 && fast > 1e3 * off && l.all (fun ((p, x), (q, y)) => (p - q).len < tol && (y - x.smul k).len < off) then some k
  else none

/-- The way a sheet's end goes there, by its second number. -/
def Splined.along (s : Splined) (last : Bool) (v : Float) : Pt :=
  let q := min (s.nv - 1) (v * s.nv.real).floor.toUInt64.toNat
  let i := if last then s.du * s.nu else 0
  let l : Array Pt := (s.cols.extract (s.dv * q) (s.dv * q + s.dv + 1)).map fun (c : Array Pt) => c[i]!
  let at_ := Array.replicate (s.dv - 1) (v * s.nv.real - q.real)
  (blossom (l.extract 1 (s.dv + 1)) 0 1 at_ - blossom (l.extract 0 s.dv) 0 1 at_).unit

/-- The same of one that only runs on smoothly, in the same planes along its end as that came in, on to the other side of it:
how many times as fast it does on the whole. (The way along the end and the two over it are in one plane where a polynomial of
less than three times their degree is nought: told at more places than it can be so and be another. No end that is a point
or where one of them comes to rest is told so.) -/
def Splined.runsOn (a b : Splined) (tol : Float) : Option Float :=
  let n := 3 * (highest + 1) * max a.nv b.nv
  let offA := a.known tol; let offB := b.known tol
  -- The two rates square to the end, where they are one way.
  let at_ : Nat → Option (Pt × Pt) := fun (i : Nat) =>
    let v := i.real / n.real
    let (p, x) := a.brim true v; let (q, y) := b.brim false v; let w := a.along true v
    let x := x - w.smul (x.dot w); let y := y - w.smul (y.dot w)
    if (p - q).len < tol && w.len > 0.5 && x.dot y > 0 && x.len > 1e3 * offA && y.len > 1e3 * offB &&
      (x.cross y).len < 1e-7 * x.len * y.len + offA * y.len + offB * x.len then some (x, y) else none
  ((Array.range (n + 1)).mapM at_).map fun (l : Array (Pt × Pt)) =>
    let (xy, xx) := l.foldl (init := ((0, 0) : Float × Float)) fun (xy, xx) (x, y) => (xy + x.dot y, xx + x.dot x)
    xy / xx

/-! ### One spline of many polynomials -/

/-- What a spline comes to for as many numbers as its degree, by the span `k` of its knots: at one number so many times, the
place there. -/
def polar (d : Nat) (knots : Array Float) (l : Array Pt) (k : Nat) (at_ : Array Float) : Pt := Id.run do
  let mut q := (Array.range (d + 1)).map fun (j : Nat) => l[j + k - d]!
  for r in [1:d + 1] do
    for j' in [0:d + 1 - r] do
      let j := d - j'
      let a := knots[j + k - d]!; let b := knots[j + 1 + k - r]!
      q := q.set! j ((q[j - 1]!).mix q[j]! ((at_[r - 1]! - a) / (b - a)))
  return q[d]!

/-- So many of one number and the rest of another. -/
def ofTwo (d j : Nat) (a b : Float) : Array Float := Array.replicate (d - j) a ++ Array.replicate j b

/-- The points of `n` polynomials in a row, as those of `m` times as many of degree `e`. -/
def refined (d n e m : Nat) (l : Array Pt) : Array (Array Pt) :=
  (Array.range (n * m)).map fun (k : Nat) =>
    let i := k / m; let part := l.extract (d * i) (d * i + d + 1)
    raised e (if m = 1 then part else (Array.range (d + 1)).map fun (j : Nat) =>
      blossom part 0 1 (ofTwo d j ((k % m).real / m.real) ((k % m + 1).real / m.real)))

/-- Rows of polynomials of degree `d`, in each row from where the last ends and all over the parts between the same numbers,
as splines on one row of knots: how many times that has each of the numbers, as few as can be, and the points of each row. -/
def knit (d : Nat) (ts : Array Float) (rows : Array (Array (Array Pt))) (tol : Float) : Array Nat × Array (Array Pt) := Id.run do
  let n := ts.size - 1
  if n = 1 then return (#[d + 1, d + 1], rows.map fun (l : Array (Array Pt)) => l[0]!)
  -- Less by one for each rate that goes on over it: told from the longer part over to the shorter, as the other way what is
  -- not known of it would grow.
  let mut times := (Array.range (n + 1)).map fun (k : Nat) => if k = 0 || k = n then d + 1 else
    let a := ts[k - 1]!; let b := ts[k]!; let c := ts[k + 1]!
    let same := fun (j : Nat) => rows.all fun (l : Array (Array Pt)) =>
      let p := l[k - 1]!; let q := l[k]!
      let w := if c - b ≤ b - a then blossom p a b (ofTwo d j b c) - q[j]! else blossom q b c (ofTwo d j b a) - p[d - j]!
      w.len < tol
    d - (((List.range d).map (· + 1)).takeWhile same).length
  let mut out : Array (Array Pt) := #[]
  for _ in [0:n + 1] do
    let now := times
    let knots := (Array.range (n + 1)).flatMap fun (k : Nat) => Array.replicate now[k]! ts[k]!
    -- Each point from the part, of those it is told by, that its numbers are the least far out of.
    let from_ := (Array.range (knots.size - d - 1)).map fun (i : Nat) =>
      let at_ := knots.extract (i + 1) (i + d + 1)
      let (k, _) := (Array.range n).foldl (init := ((0, 1e300) : Nat × Float)) fun (best : Nat × Float) (k : Nat) =>
        let a := ts[k]!; let b := ts[k + 1]!
        if a < knots[i]! || b > knots[i + d + 1]! then best else
          let far := max (a - at_[0]!) (at_.back! - b) / (b - a)
          if far < best.2 then (k, far) else best
      (k, at_)
    let points := rows.map fun (l : Array (Array Pt)) => from_.map fun ((k, at_) : Nat × Array Float) => blossom l[k]! ts[k]! ts[k + 1]! at_
    out := points
    -- Every polynomial is to come out of it as it went in. (One between knots that are there as often as they can be does.)
    let wrong := (Array.range n).filter fun (k : Nat) =>
      let span := (Array.range (k + 1)).foldl (fun (m j : Nat) => m + now[j]!) 0 - 1
      (now[k]! < d || now[k + 1]! < d) && (points.zip rows).any fun ((p, l) : Array Pt × Array (Array Pt)) => (Array.range (d + 1)).any fun (j : Nat) =>
        !((polar d knots p span (ofTwo d j ts[k]! ts[k + 1]!) - (l[k]!)[j]!).len < tol)
    if wrong.isEmpty then break
    times := wrong.foldl (init := times) fun (t : Array Nat) (k : Nat) => (t.modify k (max d)).modify (k + 1) (max d)
  return (times, out)

/-- The part between two of a row of numbers that one is in, and how far on in it, from 0 to 1. -/
def partOf (ts : Array Float) (x : Float) : Nat × Float :=
  let k := ((List.range (ts.size - 2)).find? fun (k : Nat) => x < ts[k + 1]!).getD (ts.size - 2)
  (k, (x - ts[k]!) / (ts[k + 1]! - ts[k]!))

/-- As much of rows of polynomials as lies between two numbers. (All of a part that this comes near the end of, and no less of
one than that.) -/
def cropped (d : Nat) (ts : Array Float) (rows : Array (Array (Array Pt))) (lo hi : Float) : Array Float × Array (Array (Array Pt)) :=
  let near := fun (k : Nat) => 0.01 * (ts[k + 1]! - ts[k]!)
  -- (Not those it only comes up to.)
  let on := (Array.range (ts.size - 1)).filter fun (k : Nat) => ts[k + 1]! - lo > 1e-6 * near k && hi - ts[k]! > 1e-6 * near k
  let a := fun (k : Nat) => if lo < ts[k]! + near k then ts[k]! else min lo (ts[k + 1]! - near k)
  let b := fun (k : Nat) => if hi > ts[k + 1]! - near k then ts[k + 1]! else max hi (ts[k]! + near k)
  ((on.map a).push (b on.back!), rows.map fun (l : Array (Array Pt)) => on.map fun (k : Nat) =>
    if a k == ts[k]! && b k == ts[k + 1]! then l[k]! else
      (Array.range (d + 1)).map fun (j : Nat) => blossom l[k]! ts[k]! ts[k + 1]! (ofTwo d j (a k) (b k)))

/-- How much of each of its points a polynomial of degree `d` has at a number from 0 to 1. -/
def portions (d : Nat) (t : Float) : Array Float :=
  (List.range d).foldl (init := #[1.0]) fun (w : Array Float) (_ : Nat) => (Array.range (w.size + 1)).map fun (j : Nat) =>
    (if j < w.size then (1 - t) * w[j]! else 0) + (if j = 0 then 0 else t * w[j - 1]!)

/-- Rows of polynomials of degree `e` by others of degree `d`, all over parts between the same numbers, that follow them to
within `tol`: each on over as many of their parts as one can, or over half of what none can follow. None if that takes `most`
or more. -/
def fewer (e : Nat) (ts : Array Float) (rows : Array (Array (Array Pt))) (d : Nat) (tol : Float) (most : Nat) :
    Option (Array Float × Array (Array (Array Pt))) := do
  -- The one between two numbers in each row, if they all follow: asked in each of the parts it is over.
  let one : Float → Float → Option (Array (Array Pt)) := fun (a b : Float) =>
    let spot := fun (t : Float) => let (k, x) := partOf ts t; ((k, portions e x) : Nat × Array Float)
    let nodes := (Array.range (d + 1)).map fun (i : Nat) => spot (a + (b - a) * node d i)
    let cuts := (#[a] ++ ts.filter fun (t : Float) => decide (a < t && t < b)).push b
    let asked := (Array.range (cuts.size - 1)).flatMap fun (i : Nat) => checks.map fun (x : Float) =>
      let t := cuts[i]! + (cuts[i + 1]! - cuts[i]!) * x
      ((spot t, weights d ((t - a) / (b - a))) : (Nat × Array Float) × Array Float)
    rows.mapM fun (l : Array (Array Pt)) =>
      let at_ := fun ((k, w) : Nat × Array Float) => blend l[k]! w
      let p := nodes.map at_
      if asked.all fun ((x, w) : (Nat × Array Float) × Array Float) => decide ((blend p w - at_ x).len < tol) then some (through p) else none
  let mut at_ : Array Float := #[ts[0]!]
  let mut out : Array (Array (Array Pt)) := #[]
  let mut left : List Float := (ts.extract 1 ts.size).toList
  for _ in [0:8 * most + 8] do
    let b :: rest := left | break
    let a := at_.back!
    guard (out.size + 1 < most)
    match one a b with
    | none =>
      let m := (a + b) / 2; let (k, _) := partOf ts m
      guard (out.size + 2 < most && (b - a) * 64 > ts[k + 1]! - ts[k]!)
      left := m :: left
    | some p =>
      -- (Twice as many more each time as long as it goes, and then half as many.)
      let mut p := p; let mut far := 0; let mut step := 1; let mut up := true
      for _ in [0:64] do
        if step = 0 then break
        match (if far + step ≤ rest.length then one a rest[far + step - 1]! else none) with
        | some q => p := q; far := far + step; step := if up then 2 * step else step / 2
        | none => up := false; step := step / 2
      at_ := at_.push (if far = 0 then b else rest[far - 1]!); out := out.push p; left := rest.drop far
  guard left.isEmpty
  return (at_, (Array.range rows.size).map fun (r : Nat) => out.map fun (p : Array (Array Pt)) => p[r]!)

/-- Rows of polynomials as splines on one row of knots, by as few points as follow them to within `tol`: their own, each knot
there as few times as can be, or those of whatever usual degree does with fewer: whoever reads it looks for a place from a few of
each part, and a higher degree has too few parts for that. The degree, the knots, how many times each, the points. -/
def thinned (d : Nat) (ts : Array Float) (rows : Array (Array (Array Pt))) (tol : Float) : Nat × Array Float × Array Nat × Array (Array Pt) :=
  let own := knit d ts rows tol
  let (_, best) := (List.range usual).foldl (init := (((own.2[0]!).size - 1, none) : Nat × Option (Nat × Array Float × Array (Array (Array Pt)))))
    fun ((least, best) : Nat × Option (Nat × Array Float × Array (Array (Array Pt)))) (i : Nat) =>
      let e := usual - i
      match fewer d ts rows e tol ((least + e - 1) / e) with
      | some (t, l) => (e * (t.size - 1), some (e, t, l))
      | none => (least, best)
  match best with
  | some (e, t, l) => let (m, p) := knit e t l tol; (e, t, m, p)
  | none => (d, ts, own.1, own.2)

/-! ### Polynomials in rows and columns -/

/-- Polynomials side by side: their degrees, the numbers they are between each way, and the lines of points along each row, one
for each point the other way, of each of them all of them. -/
structure Laid where
  du : Nat
  dv : Nat
  us : Array Float
  vs : Array Float
  lines : Array (Array (Array Pt))
deriving Inhabited

/-- Lines of polynomials one way, `e + 1` to each part the other way, as lines that way. -/
def otherWay (e : Nat) (lines : Array (Array (Array Pt))) : Array (Array (Array Pt)) :=
  let l := lines[0]!
  (Array.range l.size).flatMap fun (k : Nat) => (Array.range (l[k]!).size).map fun (i : Nat) =>
    (Array.range (lines.size / (e + 1))).map fun (p : Nat) => (Array.range (e + 1)).map fun (j : Nat) => ((lines[p * (e + 1) + j]!)[k]!)[i]!

/-- Sheets side by side in rows, each over as much of its numbers as its column is wide and its row is high: as much of them as
lies between some numbers each way. -/
def laid (cells : Array (Array Splined)) (wide high : Array Float) (u v : Float × Float) : Laid :=
  let most := fun (f : Splined → Nat) (l : Array Splined) => l.foldl (fun (m : Nat) (s : Splined) => max m (f s)) 1
  let du := most (·.du) cells.flatten; let dv := most (·.dv) cells.flatten
  -- (As many parts in each column and each row as the one of its sheets with the most has: twice as many, or four times …)
  let nu := (Array.range wide.size).map fun (c : Nat) => most (·.nu) (cells.map fun (row : Array Splined) => row[c]!)
  let nv := cells.map (most (·.nv))
  let numbers := fun (l : Array Float) (n : Array Nat) => (Array.range l.size).foldl (init := #[0.0]) fun (out : Array Float) (i : Nat) =>
    out ++ (Array.range n[i]!).map fun (k : Nat) => out.back! + l[i]! * (k + 1).real / n[i]!.real
  let lines := cells.mapIdx fun (r : Nat) (row : Array Splined) =>
    let strips := row.mapIdx fun (c : Nat) (s : Splined) =>
      let up := (Array.range (s.du * s.nu + 1)).map fun (i : Nat) =>
        (refined s.dv s.nv dv (nv[r]! / s.nv) (s.cols.map fun (l : Array Pt) => l[i]!)).flatten
      (Array.range (nv[r]! * (dv + 1))).map fun (j : Nat) => refined s.du s.nu du (nu[c]! / s.nu) (up.map fun (l : Array Pt) => l[j]!)
    (Array.range (nv[r]! * (dv + 1))).map fun (j : Nat) => strips.flatMap fun (s : Array (Array (Array Pt))) => s[j]!
  let (us, lines) := cropped du (numbers wide nu) lines.flatten u.1 u.2
  let (vs, up) := cropped dv (numbers high nv) (otherWay dv lines) v.1 v.2
  ⟨du, dv, us, vs, otherWay du up⟩

/-- The way square to them at a place. -/
def Laid.look (s : Laid) (u v : Float) : Pt :=
  let (k, x) := partOf s.us u; let (p, y) := partOf s.vs v
  let net : Array (Array Pt) := (Array.range (s.dv + 1)).map fun (j : Nat) => (s.lines[p * (s.dv + 1) + j]!)[k]!
  let rate := fun (l : Array Pt) (t : Float) =>
    let at_ := Array.replicate (l.size - 2) t
    blossom (l.extract 1 l.size) 0 1 at_ - blossom (l.extract 0 (l.size - 1)) 0 1 at_
  ((blossom (net.map fun (l : Array Pt) => rate l x) 0 1 (Array.replicate s.dv y)).cross
    (rate (net.map fun (l : Array Pt) => blossom l 0 1 (Array.replicate s.du x)) y)).unit

/-- Whether they turn over: look opposite ways at two places side by side, and still do at ever nearer ones between those, where
what is only bent looks one way at last. -/
def Laid.folds (s : Laid) : Bool :=
  let spots := fun (t : Array Float) => (Array.range (t.size - 1)).flatMap fun (k : Nat) => (Array.range 4).map fun (i : Nat) =>
    t[k]! + (t[k + 1]! - t[k]!) * (i.real + 0.5) / 4
  let us := spots s.us; let vs := spots s.vs
  let looks := us.map fun (u : Float) => vs.map fun (v : Float) => s.look u v
  let over : Nat × Nat → Nat × Nat → Bool := fun (i, j) (k, l) => Id.run do
    let mut a := (looks[i]!)[j]!; let mut b := (looks[k]!)[l]!
    let mut p : Float × Float := (us[i]!, vs[j]!); let mut q : Float × Float := (us[k]!, vs[l]!)
    for _ in [0:20] do
      if !(a.dot b < 0) then return false
      let m : Float × Float := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
      let c := s.look m.1 m.2
      if a.dot c < c.dot b then q := m; b := c
      else p := m; a := c
    return decide (a.dot b < 0)
  (Array.range us.size).any fun (i : Nat) => (Array.range vs.size).any fun (j : Nat) =>
    (i + 1 < us.size && over (i, j) (i + 1, j)) || (j + 1 < vs.size && over (i, j) (i, j + 1))

/-- A spline both ways: its degrees, its knots with how many times each is there, and its points. -/
structure Knitted where
  du : Nat
  dv : Nat
  mu : Array Nat
  mv : Array Nat
  us : Array Float
  vs : Array Float
  net : Array (Array Pt)
deriving Inhabited

/-- How many points it has. -/
def Knitted.points (s : Knitted) : Nat := s.net.size * (s.net[0]!).size

/-- Them as one, by as few points as follow them. -/
def Laid.knitted (s : Laid) (tol : Float) : Knitted :=
  let (du, us, mu, lines) := thinned s.du s.us s.lines tol
  let (dv, vs, mv, net) := thinned s.dv s.vs ((Array.range (lines[0]!).size).map fun (i : Nat) => (Array.range (s.vs.size - 1)).map fun (p : Nat) =>
    (Array.range (s.dv + 1)).map fun (j : Nat) => (lines[p * (s.dv + 1) + j]!)[i]!) tol
  ⟨du, dv, mu, mv, us, vs, net⟩

/-- A sheet by itself. -/
def Splined.alone (s : Splined) (tol : Float) : Knitted :=
  let k := (laid #[#[s]] #[1] #[1] (0, 1) (0, 1)).knitted tol
  let on := fun ((a, b) : Float × Float) (t : Array Float) => t.map fun (x : Float) => a + (b - a) * x
  { k with us := on s.us k.us, vs := on s.vs k.vs }

/-! ### Written -/

/-- With numbers no further from each other than one. -/
def Knitted.put (s : Knitted) : W Nat := do
  let row := fun (l : Array String) => "(" ++ String.intercalate "," l.toList ++ ")"
  let mut net : Array String := #[]
  for l in s.net do net := net.push (refs (← l.mapM point).toList)
  let fast : Float := 1.0 / max (s.us.back! - s.us[0]!) (s.vs.back! - s.vs[0]!)
  let knots := fun (m : Array Nat) (t : Array Float) =>
    let l := (m.zip t).filter fun (x : Nat × Float) => x.1 > 0
    (row (l.map fun (x : Nat × Float) => toString x.1), row (l.map fun (x : Nat × Float) => dec ((x.2 - t[0]!) * fast)))
  let (mu, ku) := knots s.mu s.us; let (mv, kv) := knots s.mv s.vs
  Step.put ("B_SPLINE_SURFACE_WITH_KNOTS(''," ++ toString s.du ++ "," ++ toString s.dv ++ "," ++ row net ++
    ",.UNSPECIFIED.,.F.,.F.,.F.," ++ mu ++ "," ++ mv ++ "," ++ ku ++ "," ++ kv ++ ",.UNSPECIFIED.)")

end LeanKernel.Net
