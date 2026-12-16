/-
Two numbers a solid's volume lies between, for any recipe: by the recipe alone, with no boundary found.

A box is told to be all in the solid or all out of it by enclosures of the surfaces' polynomials over it. Else each
polynomial is a linear one over it but for a bounded rest, what a half space has of a box is exact, and the recipe puts
the shares together. What leaves too much open is halved. That the volume is between the two is proved
(`proofs/Proofs/Bounds.lean`), for every recipe, so this is also what the measures made from the boundary are held against.
-/
import LeanKernel.Solid
namespace LeanKernel

def Box.volume (b : Box) : Rat := (b.hi.1 - b.lo.1) * (b.hi.2.1 - b.lo.2.1) * (b.hi.2.2 - b.lo.2.2)

/-! ### What a surface cuts off a box -/

/-- What a number comes to at a place `d` of a box, each of `d` from -1 to 1 between its sides: `mid + x d₁ + y d₂ + z d₃`,
and no more than `off` from that. -/
structure Linear where
  mid : Rat
  x : Rat
  y : Rat
  z : Rat
  off : Rat
deriving Repr

namespace Linear

def abs (q : Rat) : Rat := if q < 0 then -q else q

/-- How far at most it is from its middle by its slopes. -/
def reach (a : Linear) : Rat := abs a.x + abs a.y + abs a.z

instance : Arith Linear where
  add a b := ⟨a.mid + b.mid, a.x + b.x, a.y + b.y, a.z + b.z, a.off + b.off⟩
  sub a b := ⟨a.mid - b.mid, a.x - b.x, a.y - b.y, a.z - b.z, a.off + b.off⟩
  mul a b := ⟨a.mid * b.mid, a.mid * b.x + b.mid * a.x, a.mid * b.y + b.mid * a.y, a.mid * b.z + b.mid * a.z,
    a.reach * b.reach + (abs a.mid + a.reach) * b.off + (abs b.mid + b.reach) * a.off + a.off * b.off⟩
  of a := let i := Iv.ofSurd a; ⟨(i.lo + i.hi) / 2, 0, 0, 0, (i.hi - i.lo) / 2⟩

end Linear

/-- The share of a box where `x d₁ + y d₂ + z d₃ ≤ t`, each `d` from -1 to 1 across it and no slope nothing: the integral of
the integral of the length along one side, each of which is a difference between two ends. -/
def halfShare (x y z t : Rat) : Rat :=
  let cube := fun (t : Rat) => let t := max t 0; t * t * t / 6
  let along := fun (f : Rat → Rat) (a t : Rat) => (f (t + a) - f (t - a)) / a
  along (along (along cube z) y) x t / 8

/-- Whether a surface's side is the sign of its polynomial all over a box: not where a cone's other half, or what of a ring
is within it, may be, nor taken to be so of what is told by an ellipse's parallel. -/
def Surf.plain (s : Surf) (p : V3 Iv) : Bool :=
  match s with
  | .cone c a _ => ((V3.of a).dot (p - V3.of c) : Iv).lo ≥ 0
  | .torus c _ R r => R.sign > 0 && (Surf.twice c R r p : Iv).lo ≥ 0
  | .husk .. | .plate .. | .eave .. | .bead .. | .spun .. | .lathe .. | .wall .. => false
  | _ => true

/-- No more and no less than the share of a box that is within a surface, or out of it if `flip`. -/
def Box.share (b : Box) (s : Surf) (flip : Bool) : Option (Rat × Rat) :=
  if !s.plain b.ivs then none else
    let half := fun (lo hi : Rat) => ((lo + hi) / 2, (hi - lo) / 2)
    let (x, u) := half b.lo.1 b.hi.1; let (y, v) := half b.lo.2.1 b.hi.2.1; let (z, w) := half b.lo.2.2 b.hi.2.2
    let f : Linear := s.poly ⟨⟨x, u, 0, 0, 0⟩, ⟨y, 0, v, 0, 0⟩, ⟨z, 0, 0, w, 0⟩⟩
    if f.reach = 0 then none else
      -- (Where it does not slope along a side it is taken to by so little that it counts for nothing.)
      let little := f.reach / (2 ^ 40 : Nat)
      let slope := fun (a : Rat) => if a = 0 then little else a
      let share := halfShare (slope f.x) (slope f.y) (slope f.z)
      let (lo, hi) := (share (-f.mid - f.off - 3 * little), share (-f.mid + f.off + 3 * little))
      some (if flip then (1 - hi, 1 - lo) else (lo, hi))

namespace Solid

/-- What a recipe is all over a box: in it or out of it, or else a recipe alike there, without what is told. -/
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
where
  /-- The sides not told; none where the box is out of one. -/
  sideways : List (Surf × Bool) → Option (List (Surf × Bool))
    | [] => some []
    | (s, flip) :: rest => match s.sideIv p with
      | some w => if w = flip then none else sideways rest
      | none => (sideways rest).map ((s, flip) :: ·)

/-- The share of a box that two things have both, by the share that each has: no more than either, and no less than what
they come to over the whole. -/
def both (a b : Rat × Rat) : Rat × Rat := (max 0 (a.1 + b.1 - 1), min a.2 b.2)

/-- The share that is not in a thing. -/
def rest (a : Rat × Rat) : Rat × Rat := (1 - a.2, 1 - a.1)

/-- No more and no less than the share of a box that a solid has, by what each surface has of it. -/
def shares (b : Box) : Solid → Rat × Rat
  | .prim sides _ => sides.foldr (fun (s, flip) q => both ((b.share s flip).getD (0, 1)) q) (1, 1)
  | .union x y => rest (both (rest (shares b x)) (rest (shares b y)))
  | .inter x y => both (shares b x) (shares b y)
  | .diff x y => both (shares b x) (rest (shares b y))
  | .refused _ => (0, 0)

/-- No more and no less than the volume of what of a solid is in a box, which is halved `n` times at most: and not again
where what is not told is no more than a volume `fine`. So the boxes are small where surfaces meet, along a line, and
larger where one is alone. -/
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

/-- No more and no less than a solid's volume, where its recipe tells a box: halved until a box leaves no more than
2⁻ⁿ of the whole open. -/
def volumeBetween (s : Solid) (n : Nat) : Option (Rat × Rat) := do
  let b ← s.extent
  if b.lo.1 ≤ b.hi.1 && b.lo.2.1 ≤ b.hi.2.1 && b.lo.2.2 ≤ b.hi.2.2 then some (s.bounds (b.volume / (2 ^ n : Nat)) n b) else none

end Solid
end LeanKernel
