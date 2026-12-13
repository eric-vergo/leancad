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

/-- The different surfaces of a recipe, each with the places in which its side can matter. -/
abbrev Table := List (Surf × List Place)

/-- A surface's number in the table and whether it faces the other way, the table grown by it
where it is new. -/
def Table.put (s : Surf) (at_ : Option Place) : Table → Table × Nat × Bool
  | [] => ([(s.short, at_.toList)], 0, false)
  | (t, l) :: rest =>
    match t.same s with
    | some flip => ((t, l ++ at_.toList.filter (!l.contains ·)) :: rest, 0, flip)
    | none =>
      let (rest, i, flip) := put s at_ rest
      ((t, l) :: rest, i + 1, flip)

/-- A place that holds all of a recipe. -/
def Solid.place : Solid → Option Place
  | .prim sides box => (⟨none, []⟩ : Place).meet ⟨box, sides.filterMap fun (s, flip) => match s with
    | .plane n d => some (if flip then Place.half (-n) (-d) else Place.half n d)
    | _ => none⟩
  | .union a b => match a.place, b.place with
    | some ⟨some x, _⟩, some ⟨some y, _⟩ => some ⟨some (x.join y), []⟩
    | none, p => p
    | p, none => p
    | _, _ => some ⟨none, []⟩
  | .inter a b => do (← a.place).meet (← b.place)
  | .diff a _ => a.place

/-- The recipe over its numbered surfaces. Outside of `limit` it does not matter: what is met
with another matters in the other only, and what is cut in what it is cut from. -/
def Solid.number (limit : Option Place) (tab : Table) : Solid → Table × Rule
  | .prim sides box =>
    let own := do (← limit).meet (← (Solid.prim sides box).place)
    let (tab, l) := sides.foldl (fun (acc : Table × List (Nat × Bool)) (s, flip) =>
      let (tab, i, turned) := acc.1.put s own
      (tab, (i, flip != turned) :: acc.2)) (tab, [])
    (tab, .all l)
  | .union a b => let (tab, x) := a.number limit tab; let (tab, y) := b.number limit tab; (tab, .or x y)
  | .inter a b =>
    let (tab, x) := a.number (do (← limit).meet (← b.place)) tab
    let (tab, y) := b.number (do (← limit).meet (← a.place)) tab
    (tab, .and x y)
  | .diff a b =>
    let (tab, x) := a.number limit tab
    let (tab, y) := b.number (do (← limit).meet (← a.place)) tab
    (tab, .but x y)

end LeanKernel
