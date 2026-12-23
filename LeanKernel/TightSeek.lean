import LeanKernel.Bounds
import LeanKernel.Held

/-!
# A box for a solid whose recipe gives none

Some recipes give no box, or one that does not hold the solid. In this file we look for a box that may: we start from a cube as
large as the coefficients of the surfaces suggest, halve it until the signs of the surfaces tell where the recipe is empty, and take
the box about what is left. If that reaches the sides of the cube, a larger cube is tried, and else the same is done again in the
smaller box, until it stays about as large as it was.

Nothing is claimed of the box that is found. Whoever uses it first shows that the solid lies in it (`Held.Plan`).

## Main definitions

* `LeanKernel.Tight.Seek`: a search for a box, which can be stopped after any step.

## Tags

bounding box, bisection
-/

namespace LeanKernel
namespace Tight

/-- The number of the highest binary digit of the size of an enclosure, or `none` for that of zero. -/
def digits (x : Iv) : Option Int :=
  let r : Rat := max x.hi (-x.lo)
  if r ≤ 0 then none else some ((r.num.natAbs.log2 : Int) - r.den.log2)

/-- A number `k` so that beyond `2ᵏ` the terms of the highest degree of a polynomial are likely to be larger than the others. -/
def reach (p : Cube Iv) : Int :=
  let l := p.terms.filterMap fun (i, j, k, x) => (digits x).map (i + j + k, ·)
  let deg := l.foldl (fun n t => max n t.1) 0
  let top := l.foldl (fun (m : Option Int) t => if t.1 = deg then some (max t.2 (m.getD t.2)) else m) none
  l.foldl (fun m t => if t.1 < deg then max m ((t.2 - top.getD 0) / ((deg - t.1 : Nat) : Int) + 1) else m) (-64)

/-- The cube about the origin whose sides are `2ᵏ` away from it. -/
def cube (k : Int) : Box :=
  let r : Rat := if k ≥ 0 then ((2 ^ k.toNat : Nat) : Rat) else mkRat 1 (2 ^ (-k).toNat)
  ⟨(-r, -r, -r), (r, r, r)⟩

/-- A part of a box, how often it may still be halved, and what is left of the recipe there. -/
structure Piece where
  box : Box
  deep : Nat
  tree : Tree
  sheets : Array (Option Sheet)
deriving Inhabited

/-- The two halves of a piece along its longest side. -/
def Piece.halves (x : Piece) : List Piece :=
  let (a, b) := (x.box.lo, x.box.hi)
  let (u, v, w) := (b.1 - a.1, b.2.1 - a.2.1, b.2.2 - a.2.2)
  let axis := if u ≥ v && u ≥ w then 0 else if v ≥ w then 1 else 2
  let mid := if axis = 0 then (a.1 + b.1) / 2 else if axis = 1 then (a.2.1 + b.2.1) / 2 else (a.2.2 + b.2.2) / 2
  let set := fun (p : Rat × Rat × Rat) => if axis = 0 then (mid, p.2) else if axis = 1 then (p.1, mid, p.2.2) else (p.1, p.2.1, mid)
  let half := one / 2
  let part := fun (box : Box) (m : Int) => (⟨box, x.deep - 1, x.tree, x.sheets.map (·.map (·.moved axis m half))⟩ : Piece)
  [part ⟨a, set b⟩ (-half), part ⟨set a, b⟩ half]

/-- A search for a box that holds the solid `s`. -/
structure Seek where
  s : Solid
  /-- The box that is looked through. -/
  room : Box
  /-- How often a larger one may still be tried, or `none` where the solid is likely to lie in this one. -/
  grows : Option Nat
  /-- How many more boxes may be looked through. -/
  turns : Nat
  /-- How many more pieces of this one may be looked at. The rest counts as filled. -/
  left : Nat
  pieces : List Piece
  /-- The box about the pieces that are not known to be empty. -/
  hull : Option Box
  /-- The first such box that was smaller than the one looked through. -/
  first : Option Box := none
deriving Inhabited

namespace Seek

/-- How many pieces of one box are looked at. -/
def most : Nat := 4000

/-- How many steps the search takes at most. -/
def limit : Nat := 25000

/-- The search in the box `b`. -/
def through (s : Solid) (b : Box) (grows : Option Nat) (turns : Nat) : Seek :=
  let (tree, surfs) := treeOf s #[]
  let p := across b
  { s, room := b, grows, turns, left := most, pieces := [⟨b, 12, tree, surfs.map fun s => some (Surf.sheet s p)⟩], hull := none }

/-- The start of the search. -/
def start (s : Solid) : Seek :=
  let p := across ⟨(-1, -1, -1), (1, 1, 1)⟩
  let k := (treeOf s #[]).2.foldl (fun k s => (Surf.parts s p).2.foldl (fun k q => max k (reach q)) k) (-64)
  through s (cube (min 64 (k + 1))) (some 2) 6

/-- Whether the box `a` has a side in common with a side of the box `b`. -/
def touches (a b : Box) : Bool :=
  a.lo.1 == b.lo.1 || a.lo.2.1 == b.lo.2.1 || a.lo.2.2 == b.lo.2.2 || a.hi.1 == b.hi.1 || a.hi.2.1 == b.hi.2.1 || a.hi.2.2 == b.hi.2.2

/-- A box eight times as large about the same place. -/
def larger (b : Box) : Box :=
  let f := fun (x y : Rat) => (9 * x - 7 * y) / 2
  ⟨(f b.lo.1 b.hi.1, f b.lo.2.1 b.hi.2.1, f b.lo.2.2 b.hi.2.2), (f b.hi.1 b.lo.1, f b.hi.2.1 b.lo.2.1, f b.hi.2.2 b.lo.2.2)⟩

/-- One step of the search, or the boxes that are found: the smallest, and a larger one, for which it can be easier to show that the
solid lies in it. -/
def step (t : Seek) : Seek ⊕ List Box := match t.pieces with
  | x :: rest =>
    if t.hull.any (Held.Plan.inside x.box ·) then .inl { t with pieces := rest } else
      let fill := { t with left := t.left - 1, pieces := rest, hull := some (t.hull.elim x.box (Box.join x.box)) }
      if t.left = 0 then .inl fill else
        let (tree, sheets) := told x.tree x.sheets
        match tree with
        | .all false => .inl { t with left := t.left - 1, pieces := rest }
        | .all true => .inl fill
        | _ => .inl <| if x.deep = 0 then fill else { t with left := t.left - 1, pieces := Piece.halves { x with tree, sheets } ++ rest }
  | [] => match t.turns, t.hull with
    | 0, h => .inr (if t.grows.isSome then [] else h.toList ++ t.first.toList)
    | n + 1, h =>
      let grow := match t.grows with
        | some (k + 1) => .inl (through t.s (larger t.room) (some k) n)
        | _ => .inr []
      match h with
      | none => grow
      | some h =>
        if t.grows.isSome && touches h t.room then grow
        else if 2 * h.volume ≤ t.room.volume then .inl { through t.s h none n with first := t.first.or (some h) }
        else .inr (h :: t.first.toList)

end Seek
end Tight
end LeanKernel
