import LeanKernel.Solid

/-!
# Whether the parts of a recipe lie in their boxes

A part of a recipe can carry a box, and the boundary of the recipe is built with each part looked for in its own box alone.
So the boundary is that of the recipe only where cutting each part to its box changes nothing. Boxes are given by hand
and by operations, and nothing forces them to hold the parts. In this file we test it, and give the boundary boxes that do.

A part that is not shown to lie in its box gets a larger one that is shown to hold it. What is taken away from a solid matters only in that
solid, so where no larger box is shown either, the part is looked for in the box of the solid that it is taken from or intersected with. That can
take longer and changes no point.

The test asks for each face of the box whether a single surface, one with the planes that end it, or the half-spaces together keep
the part on its inner side. All of that is exact, so a box that its part touches is shown to hold it.

## Main definitions

* `LeanKernel.Solid.inBox`: whether the sides of a part keep it in a box.
* `LeanKernel.Solid.owned`: a recipe where each part with a box has one that is shown to hold what matters of it, or none.

## Tags

bounding box, recipe, half-space, linear programming
-/

namespace LeanKernel
namespace Solid

/-- Whether the half-spaces `rows`, each `n · x ≤ d`, are shown to keep the coordinate `c` at most `h`, by a sum of three
of them or fewer. The coordinate `u` is eliminated from them. Of what is left, the half-spaces that bound `w` most tightly from above and
from below where `c` is `h`, and at a tie just past it, decide it. -/
def capped (c u w : P3 → Surd) (h : Surd) (rows : List (P3 × Surd)) : Bool :=
  let l := eliminate u rows
  let low := fun (r : P3 × Surd) => (c r.1).sign > 0 && (h * c r.1 - r.2).sign ≥ 0
  -- What a row leaves for `w` at `h`, and how fast it takes that away past it, for a coefficient of `w` of size one.
  let of := fun (r : P3 × Surd) => let k := (w r.1).abs.inv; ((r.2 - c r.1 * h) * k, c r.1 * k, r)
  let tight := fun (l : List (P3 × Surd)) => match l.map of with
    | [] => none
    | x :: rest => some (rest.foldl (fun (x y : Surd × Surd × P3 × Surd) =>
        let s := (y.1 - x.1).sign
        if s < 0 || s = 0 && (y.2.1 - x.2.1).sign > 0 then y else x) x).2.2
  l.any (fun r => (w r.1).isZero && low r) ||
    match tight (l.filter fun r => (w r.1).sign > 0), tight (l.filter fun r => (w r.1).sign < 0) with
    | some a, some b => (eliminate w [a, b]).any low
    | _, _ => false

/-- Whether the inside of the surface `s` is shown to lie where `e · x ≤ h`. The half-spaces `halves` are those of the planes beside it, of which those
across the axis of a surface end it.

In a direction across its axis a surface reaches as far as its section does: a circle as far as its radius, an ellipse as far as the root of the squares of what its
two half-axes reach, and a surface at a distance from another one as much farther. -/
def underBy (halves : List (P3 × Surd)) (e : P3) (h : Surd) (s : Surf) : Bool :=
  let ee := e.dot e
  let sq := fun (x : P3) => e.dot x * e.dot x
  -- Whether `t ≥ √p`, and whether `t ≥ √p + √q`.
  let over := fun (t p : Surd) => t.sign ≥ 0 && (t * t - p).sign ≥ 0
  let over2 := fun (t p q : Surd) => let d := t * t - p - q; t.sign ≥ 0 && d.sign ≥ 0 && (d * d - 4 * p * q).sign ≥ 0
  -- The least and the greatest height `a · (x - c)` that the planes across the axis `a` allow.
  let ends := fun (c a : P3) =>
    let l := halves.filterMap fun (n, d) =>
      if (n.cross a).isZero then let k := n.dot a / a.dot a; some (k, (d - n.dot c) / k) else none
    let least := fun (l : List Surd) => (fun x => l.foldl (fun x y => if y.lt x then y else x) x) <$> l.head?
    let greatest := fun (l : List Surd) => (fun x => l.foldl (fun x y => if x.lt y then y else x) x) <$> l.head?
    (greatest ((l.filter (·.1.sign < 0)).map (·.2)), least ((l.filter (·.1.sign > 0)).map (·.2)))
  match s with
  | .sphere c r2 => over (h - e.dot c) (r2 * ee)
  | .torus c a R r => over2 (h - e.dot c) (R * R * (ee - sq a / a.dot a)) (r * r * ee)
  | .egg c u v w => over (h - e.dot c) (sq u + sq v + sq w)
  | .husk c u v w long s =>
    ((u.dot v).isZero && !v.isZero || (e.dot (u.cross w)).isZero) &&
      over2 (h - e.dot c) (sq u + sq v + sq w) (if s.sign ≤ 0 then 0 else s * s * (if long then w.dot w else u.dot u) * ee)
  | .plate c u w s => over2 (h - e.dot c) (sq u + sq w) (s * s * u.dot u * ee)
  | .cyl c a r2 =>
    let (t, k) := (h - e.dot c, e.dot a)
    let q := r2 * (ee - k * k / a.dot a)
    if k.isZero then over t q else
      match ends c a with
      | (some lo, some hi) => [lo, hi].all fun s => over (t - k * s / a.dot a) q
      | _ => false
  | .tube c u w => (e.dot (u.cross w)).isZero && over (h - e.dot c) (sq u + sq w)
  | .cone c a k2 =>
    let (t, k) := (h - e.dot c, e.dot a)
    let q := k2 * (ee * a.dot a - k * k)
    match ends c a with
    | (lo, some hi) => [lo.getD 0, hi].all fun s => if s.sign ≤ 0 then t.sign ≥ 0 else over (t * a.dot a / s - k) q
    | _ => false
  | .eave c u w a =>
    -- Below its ellipse it is as much farther out all round as `u` is long, for each length of `a`, and above it nowhere farther out.
    let (t, k) := (h - e.dot c, e.dot a)
    match ends c a with
    | (some lo, hi) => (hi.isSome || k.sign ≤ 0) && [lo, hi.getD 0].all fun s =>
      let z := s / a.dot a
      over2 (t - k * z) (sq u + sq w) (if z.sign ≥ 0 then 0 else z * z * u.dot u * (ee - k * k / a.dot a))
    | _ => false
  | .quad c a p q s =>
    -- About its middle, at the height `m`, it is an ellipsoid of revolution, where `s` is below zero.
    let (k, m) := (e.dot a, q / (-2 * s))
    s.sign < 0 && over (h - e.dot c - k * m) ((p + q * q / (-4 * s)) * (ee - k * k / a.dot a + k * k / (-s)))
  | .trough c u w =>
    let (t, x, y) := (h - e.dot c, e.dot u, e.dot w)
    (e.dot (u.cross w)).isZero && if y.sign < 0 then (t * (-4 * y) - x * x).sign ≥ 0 else x.isZero && y.isZero && t.sign ≥ 0
  | _ => false

/-- The multiples `k` of the half-space `n · x ≤ d` that `keptUnder` takes off the direction `e`, for the sides `sides`. The first leaves of `e` what lies in the plane:
where the plane passes through the axis of a surface, as the planes at the ends of an arc do, that is the direction of the arc's end. The others
leave the direction square to a cylinder, round or parabolic, where the plane crosses it along two lines. So the bound is exact where a part ends at such an edge. -/
def rates (sides : List (Surf × Bool)) (e n : P3) (d : Surd) : List Surd :=
  e.dot n / n.dot n :: sides.flatMap fun (s, _) => match s with
    | .trough c u w =>
      let (x, y, z) := (n.dot u, n.dot w, d - n.dot c)
      -- The plane crosses it at the points `c + t u + t² w` where `y t² + x t = z`.
      let ends := if y.isZero then [z / x] else match (x * x + 4 * y * z).sqrt? with
        | some r => [(r - x) / (2 * y), (-r - x) / (2 * y)]
        | none => []
      ends.map fun t => (e.dot u + 2 * t * e.dot w) / (x + 2 * t * y)
    | .cyl c a r2 =>
      let v := a.cross n
      let (nn, vv, z) := (n.dot n, v.dot v, d - n.dot c)
      -- The plane crosses it at the points `c + z / nn n ± t v`, where `t² vv = r2 - z² / nn`, and is beside its axis.
      if !(n.dot a).isZero then [] else match ((r2 - z * z / nn) / vv).sqrt? with
        | some t => if t.isZero then [] else
          let l := e.dot v * z / (t * vv)
          [(e.dot n - l) / nn, (e.dot n + l) / nn]
        | none => []
    | _ => []

/-- Whether the sides `sides` of a part are shown to keep it where `e · x ≤ h`, for a unit vector `e` along a coordinate axis. The coordinate `c` is
`e · x`, and `u` and `w` are the two others. It is shown by one half-space alone, by one surface with the planes across it (`underBy`), by one that
also a half-space beside its axis cuts, or by the half-spaces together (`capped`). It is exact, so that a part is also shown to be kept there where it
touches that plane.

Where a half-space `n · x ≤ d` cuts a surface, the part reaches along `e` at most as far as `k d` and as the surface reaches along `e - k n`, for any `k` that is
not below zero, of which we try a few (`rates`). -/
def keptUnder (sides : List (Surf × Bool)) (e : P3) (c u w : P3 → Surd) (h : Rat) : Bool :=
  let sides := ended sides
  let halves := halvesOf sides
  let h := Surd.ofRat h
  let one := fun (e : P3) (h : Surd) => sides.any fun (s, flip) => !flip && underBy halves e h s
  halves.any (fun (n, d) => (u n).isZero && (w n).isZero && (c n).sign > 0 && (h * c n - d).sign ≥ 0) || one e h ||
    halves.any (fun (n, d) => (rates sides e n d).any fun k => k.fits && k.sign > 0 && one (e + n.smul (-k)) (h - k * d)) || capped c u w h halves

/-- `b.faces f` is the box whose six faces `f` gives, or none if it gives none for one of them. It is asked with a unit vector out of the face, the coordinates of a
vector along that and along the two other axes, and how far out along it a box lies. -/
def _root_.LeanKernel.Box.faces (f : P3 → (P3 → Surd) → (P3 → Surd) → (P3 → Surd) → (Box → Rat) → Option Rat) : Option Box := do
  let zero : Surd := 0
  return ⟨(-(← f ⟨-1, zero, zero⟩ (fun n => -n.x) V3.y V3.z fun b => -b.lo.1),
      -(← f ⟨zero, -1, zero⟩ (fun n => -n.y) V3.z V3.x fun b => -b.lo.2.1),
      -(← f ⟨zero, zero, -1⟩ (fun n => -n.z) V3.x V3.y fun b => -b.lo.2.2)),
    (← f ⟨1, zero, zero⟩ V3.x V3.y V3.z fun b => b.hi.1,
      ← f ⟨zero, 1, zero⟩ V3.y V3.z V3.x fun b => b.hi.2.1,
      ← f ⟨zero, zero, 1⟩ V3.z V3.x V3.y fun b => b.hi.2.2)⟩

/-- Whether the sides `sides` of a part are shown to keep it in the box `b` (`keptUnder`). -/
def inBox (sides : List (Surf × Bool)) (b : Box) : Bool :=
  (Box.faces fun e c u w out => if keptUnder sides e c u w (out b) then some (out b) else none).isSome

/-- `ownBox about sides b` is a box shown to hold what lies in the box `about` of the part of the sides `sides`, near the box `b`. Each face
of `b` stays where it is if the part is shown to end there (`keptUnder`), or else moves out, by a sixteenth of the longest side of `b` at first and then by
twice as much each time, up to four of them. If the part is not shown to end by then, the face is that of `about`, and if there is none, there is no box.

A part ends just outside its box where that was read from a curve traced in floating point. It ends farther out where a surface goes on round it and
another one ends it, as half a ring that a cone cuts off, and it is not shown to end where the solid that it is taken from ends it. -/
def ownBox (about : Option Box) (sides : List (Surf × Bool)) (b : Box) : Option Box :=
  let long := max (b.hi.1 - b.lo.1) (max (b.hi.2.1 - b.lo.2.1) (b.hi.2.2 - b.lo.2.2))
  Box.faces fun e c u w out =>
    ([0, 1 / 16, 1 / 8, 1 / 4, 1 / 2, 1, 2, 4].map fun k => out b + k * long).find? (keptUnder sides e c u w) <|> about.map out

/-- `s.ownedIn about` is the recipe `s` where each part with a box has one that is shown to hold what lies in the box `about` of it, or none.
What is taken away from a solid matters only in that solid, and one of two parts that are intersected only in the other, so it is asked in a box
of that one. -/
def ownedIn (about : Option Box) : Solid → Solid
  | prim sides box => prim sides (box.bind (ownBox about sides))
  | union a b => union (a.ownedIn about) (b.ownedIn about)
  | inter a b =>
    if a.boxes.isEmpty then let b := b.ownedIn about; inter (a.ownedIn (b.extent.or about)) b
    else let a := a.ownedIn about; inter a (b.ownedIn (a.extent.or about))
  | diff a b => let a := a.ownedIn about; diff a (b.ownedIn (a.extent.or about))
  | refused why => refused why
  | note n s => note n (s.ownedIn about)

/-- `s.owned` is the recipe `s` where each part with a box has one that is shown to hold what matters of it, or none. -/
def owned (s : Solid) : Solid := s.ownedIn none

end Solid
end LeanKernel
