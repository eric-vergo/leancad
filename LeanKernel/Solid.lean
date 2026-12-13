/-
Solids as recipes: what is within given surfaces, joined, cut and met.
-/
import LeanKernel.Curve
namespace LeanKernel

inductive Solid where
  /-- The points within every surface, or out of those marked `true`; the box holds it all. -/
  | prim (sides : List (Surf × Bool)) (box : Option Box)
  | union (a b : Solid)
  | inter (a b : Solid)
  | diff (a b : Solid)
deriving Repr, Inhabited

namespace Solid

instance : Union Solid := ⟨union⟩
instance : Inter Solid := ⟨inter⟩
instance : SDiff Solid := ⟨diff⟩

/-- Whether the recipe holds a point. -/
def holds : Solid → P3 → Bool
  | prim sides _, p => sides.all fun (s, flip) => if flip then s.side p ≥ 0 else s.side p ≤ 0
  | union a b, p => a.holds p || b.holds p
  | inter a b, p => a.holds p && b.holds p
  | diff a b, p => a.holds p && !b.holds p

end Solid

/-- A recipe over numbered surfaces: `lit i flip` is within surface `i`, or out of it. -/
inductive Rule where
  | lit (i : Nat) (flip : Bool)
  | all (l : List (Nat × Bool))
  | or (a b : Rule)
  | and (a b : Rule)
  | but (a b : Rule)
deriving Repr, Inhabited

def Rule.eval (within : Nat → Bool) : Rule → Bool
  | lit i flip => within i != flip
  | all l => l.all fun (i, flip) => within i != flip
  | or a b => a.eval within || b.eval within
  | and a b => a.eval within && b.eval within
  | but a b => a.eval within && !b.eval within

/-- The different surfaces of a recipe, each with a box out of which its side never matters
(none where there is no such box). -/
abbrev Table := List (Surf × Option Box)

/-- A surface's number in the table and whether it faces the other way, the table grown by it
where it is new. -/
def Table.put (s : Surf) (box : Option Box) : Table → Table × Nat × Bool
  | [] => ([(s, box)], 0, false)
  | (t, b) :: rest =>
    match t.same s with
    | some flip =>
      let b := match b, box with
        | some b, some c => some (b.join c)
        | _, _ => none
      ((t, b) :: rest, 0, flip)
    | none =>
      let (rest, i, flip) := put s box rest
      ((t, b) :: rest, i + 1, flip)

def Solid.number (tab : Table) : Solid → Table × Rule
  | .prim sides box =>
    let (tab, l) := sides.foldl (fun (acc : Table × List (Nat × Bool)) (s, flip) =>
      let (tab, i, turned) := acc.1.put s box
      (tab, (i, flip != turned) :: acc.2)) (tab, [])
    (tab, .all l)
  | .union a b => let (tab, x) := a.number tab; let (tab, y) := b.number tab; (tab, .or x y)
  | .inter a b => let (tab, x) := a.number tab; let (tab, y) := b.number tab; (tab, .and x y)
  | .diff a b => let (tab, x) := a.number tab; let (tab, y) := b.number tab; (tab, .but x y)

end LeanKernel
