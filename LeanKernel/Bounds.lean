/-
Two numbers a solid's volume lies between, for any recipe: by the recipe alone, with no boundary found.

A box is told to be all in the solid or all out of it by enclosures of the surfaces' polynomials over it, or
else is halved. What is not told when the halving ends is between nothing and the whole of it. That the volume
is between the two is proved (`proofs/Proofs/Bounds.lean`), for every recipe, so this is also what the measures
made from the boundary are held against.
-/
import LeanKernel.Solid
namespace LeanKernel

def Box.volume (b : Box) : Rat := (b.hi.1 - b.lo.1) * (b.hi.2.1 - b.lo.2.1) * (b.hi.2.2 - b.lo.2.2)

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

/-- No more and no less than the volume of what of a solid is in a box, which is halved `n` times at most. -/
def bounds : Nat → Solid → Box → Rat × Rat
  | n, s, b => match allOver b.ivs s with
    | .inl true => (b.volume, b.volume)
    | .inl false => (0, 0)
    | .inr s => match n with
      | 0 => (0, b.volume)
      | n + 1 => match b.halves with
        | [x, y] => let u := bounds n s x; let v := bounds n s y; (u.1 + v.1, u.2 + v.2)
        | _ => (0, b.volume)

end Solid
end LeanKernel
