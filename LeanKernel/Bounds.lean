import LeanKernel.Solid

/-!
# Bounds on the volume of a solid

In this file we compute two numbers that a solid's volume lies between, for any recipe. We use the recipe alone,
without computing the boundary.

We decide that a box is entirely inside or entirely outside the solid by enclosures of the surfaces' polynomials over
it. Otherwise each polynomial is linear over the box up to a bounded remainder, the fraction of a box in a half-space is
exact, and the recipe combines the fractions. A box that leaves too much undecided is halved.

That the volume of the part of a solid inside a box lies between the two numbers is proved in
`proofs/Proofs/Bounds.lean`, for every recipe whose numbers are well formed (`Surf.fits`). For the whole solid it is
proved where, besides, the boxes that the recipe gives its parts contain them, which nothing here tests. So the tests can
check a measure computed from the boundary against them.

## Main definitions

* `LeanKernel.halfShare`: the fraction of a box in a half-space.
* `LeanKernel.Box.share`: bounds on the fraction of a box inside a surface.
* `LeanKernel.Solid.bounds`: bounds on the volume of the part of a solid inside a box.
* `LeanKernel.Solid.volumeBetweenUnchecked`, `LeanKernel.Solid.volumeBetween`: bounds on the volume of a solid, the
  second where the kernel does not refuse its recipe for what it is.

## Tags

volume, bounds, enclosure, half-space, bisection
-/

namespace LeanKernel

def Box.volume (b : Box) : Rat := (b.hi.1 - b.lo.1) * (b.hi.2.1 - b.lo.2.1) * (b.hi.2.2 - b.lo.2.2)

/-! ### The part of a box a surface cuts off -/

/-- A quantity at a point `d` of a box, written as `mid + x d₁ + y d₂ + z d₃` to within `off`. Each coordinate of `d`
runs from -1 to 1 between opposite faces of the box. -/
structure Linear where
  mid : Rat
  x : Rat
  y : Rat
  z : Rat
  off : Rat
deriving Repr

namespace Linear

def abs (q : Rat) : Rat := if q < 0 then -q else q

/-- `a.reach` is the most that the linear terms of `a` can move it away from `mid`. -/
def reach (a : Linear) : Rat := abs a.x + abs a.y + abs a.z

instance : Arith Linear where
  add a b := ⟨a.mid + b.mid, a.x + b.x, a.y + b.y, a.z + b.z, a.off + b.off⟩
  sub a b := ⟨a.mid - b.mid, a.x - b.x, a.y - b.y, a.z - b.z, a.off + b.off⟩
  mul a b := ⟨a.mid * b.mid, a.mid * b.x + b.mid * a.x, a.mid * b.y + b.mid * a.y, a.mid * b.z + b.mid * a.z,
    a.reach * b.reach + (abs a.mid + a.reach) * b.off + (abs b.mid + b.reach) * a.off + a.off * b.off⟩
  of a := let i := Iv.ofSurd a; ⟨(i.lo + i.hi) / 2, 0, 0, 0, (i.hi - i.lo) / 2⟩

end Linear

/-- `halfShare x y z t` is the fraction of a box where `x d₁ + y d₂ + z d₃ ≤ t`, with each `d` running from -1 to 1
across the box and no slope zero. It is the double integral of the length along one axis, each integral being a
difference between the values at two ends. -/
def halfShare (x y z t : Rat) : Rat :=
  let cube := fun (t : Rat) => let t := max t 0; t * t * t / 6
  let along := fun (f : Rat → Rat) (a t : Rat) => (f (t + a) - f (t - a)) / a
  along (along (along cube z) y) x t / 8

/-- `s.plain p` holds when the side of the surface `s` is the sign of its polynomial throughout the box `p`. This fails
where the box may reach a cone's other nappe or the part of a torus that its tube covers twice, and it is never assumed
for the surfaces defined by an ellipse's offset. -/
def Surf.plain (s : Surf) (p : V3 Iv) : Bool :=
  match s with
  | .cone c a _ => ((V3.of a).dot (p - V3.of c) : Iv).lo ≥ 0
  | .torus c _ R r => R.sign > 0 && (Surf.twice c R r p : Iv).lo ≥ 0
  | .husk .. | .plate .. | .eave .. | .bead .. | .spun .. | .lathe .. | .wall .. => false
  | _ => true

/-- `b.share s flip` gives lower and upper bounds on the fraction of the box `b` that is inside the surface `s`, or
outside it if `flip`. -/
def Box.share (b : Box) (s : Surf) (flip : Bool) : Option (Rat × Rat) :=
  if !s.plain b.ivs then none else
    let half := fun (lo hi : Rat) => ((lo + hi) / 2, (hi - lo) / 2)
    let (x, u) := half b.lo.1 b.hi.1; let (y, v) := half b.lo.2.1 b.hi.2.1; let (z, w) := half b.lo.2.2 b.hi.2.2
    let f : Linear := s.poly ⟨⟨x, u, 0, 0, 0⟩, ⟨y, 0, v, 0, 0⟩, ⟨z, 0, 0, w, 0⟩⟩
    if f.reach = 0 then none else
      -- Where `f` has zero slope along an axis, we give it a slope so small that it makes no difference.
      let little := f.reach / (2 ^ 40 : Nat)
      let slope := fun (a : Rat) => if a = 0 then little else a
      let share := halfShare (slope f.x) (slope f.y) (slope f.z)
      let (lo, hi) := (share (-f.mid - f.off - 3 * little), share (-f.mid + f.off + 3 * little))
      some (if flip then (1 - hi, 1 - lo) else (lo, hi))

namespace Solid

/-- `allOver p s` determines what the recipe `s` is throughout the box `p`. It is either entirely inside or entirely
outside, or otherwise a recipe equal to `s` there, without the surfaces already decided. -/
def allOver (p : V3 Iv) : Solid → Bool ⊕ Solid
  | prim sides b => match sideways sides with
    | none => .inl false
    | some [] => .inl true
    | some l => .inr (prim l b)
  | union a b => match allOver p a, allOver p b with
    | .inl true, _ | _, .inl true => .inl true
    | .inl false, x | x, .inl false => x
    | .inr a, .inr b => .inr (union a b)
  | inter a b => match allOver p a, allOver p b with
    | .inl false, _ | _, .inl false => .inl false
    | .inl true, x | x, .inl true => x
    | .inr a, .inr b => .inr (inter a b)
  | diff a b => match allOver p a, allOver p b with
    | .inl false, _ | _, .inl true => .inl false
    | x, .inl false => x
    | .inl true, .inr b => .inr (diff (prim [] none) b)
    | .inr a, .inr b => .inr (diff a b)
  | refused _ => .inl false
  | note _ s => allOver p s
where
  /-- The sides not yet decided. It is `none` where the box is outside one of them. -/
  sideways : List (Surf × Bool) → Option (List (Surf × Bool))
    | [] => some []
    | (s, flip) :: rest => match s.sideIv p with
      | some w => if w = flip then none else sideways rest
      | none => (sideways rest).map ((s, flip) :: ·)

/-- Bounds on the fraction of a box inside both of two sets, from the bounds for each. The fraction is no more than
either, and no less than the amount by which their sum exceeds the whole. -/
protected def both (a b : Rat × Rat) : Rat × Rat := (max 0 (a.1 + b.1 - 1), min a.2 b.2)

/-- Bounds on the fraction outside a set. -/
protected def rest (a : Rat × Rat) : Rat × Rat := (1 - a.2, 1 - a.1)

/-- `shares b s` gives lower and upper bounds on the fraction of the box `b` inside the solid `s`, from the fraction
inside each surface. -/
def shares (b : Box) : Solid → Rat × Rat
  | .prim sides _ => sides.foldr (fun (s, flip) q => Solid.both ((b.share s flip).getD (0, 1)) q) (1, 1)
  | .union x y => Solid.rest (Solid.both (Solid.rest (shares b x)) (Solid.rest (shares b y)))
  | .inter x y => Solid.both (shares b x) (shares b y)
  | .diff x y => Solid.both (shares b x) (Solid.rest (shares b y))
  | .refused _ => (0, 0)
  | .note _ s => shares b s

/-- `bounds fine n s b` gives lower and upper bounds on the volume of the part of the solid `s` inside the box `b`. The
box is halved at most `n` times, and not further once the undecided volume is at most `fine`. So the boxes are small
where surfaces intersect, along a curve, and larger where only one surface passes. -/
def bounds (fine : Rat) : Nat → Solid → Box → Rat × Rat
  | n, s, b => match allOver b.ivs s with
    | .inl true => (b.volume, b.volume)
    | .inl false => (0, 0)
    | .inr s =>
      let (lo, hi) := shares b s
      let (lo, hi) := (b.volume * lo, b.volume * hi)
      if hi - lo ≤ fine then (lo, hi) else
      match n with
      | 0 => (lo, hi)
      | n + 1 => match b.halves with
        | [x, y] => let u := bounds fine n s x; let v := bounds fine n s y; (u.1 + v.1, u.2 + v.2)
        | _ => (lo, hi)

/-- `s.volumeBetweenUnchecked n` gives lower and upper bounds on the volume of `s`, where its recipe gives a bounding
box, whatever the parts and surfaces of `s` are. Boxes are halved until each leaves no more than $2^{-n}$ of the whole
undecided. -/
def volumeBetweenUnchecked (s : Solid) (n : Nat) : Option (Rat × Rat) := do
  let b ← s.extent
  if b.lo.1 ≤ b.hi.1 && b.lo.2.1 ≤ b.hi.2.1 && b.lo.2.2 ≤ b.hi.2.2 then some (s.bounds (b.volume / (2 ^ n : Nat)) n b) else none

/-- `s.volumeBetween n` gives lower and upper bounds on the volume of `s` (`volumeBetweenUnchecked`). It gives none
where a part of `s` is refused, or bounded by a surface that is not proper or has a number that is not well formed
(`Solid.no`), as the report of `s` is refused then. -/
def volumeBetween (s : Solid) (n : Nat) : Option (Rat × Rat) :=
  if s.no.isSome then none else s.volumeBetweenUnchecked n

end Solid
end LeanKernel
