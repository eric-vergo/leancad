import LeanKernel.Bounds
import LeanKernel.TightPoly

/-!
# Where a part lies, seen from a tool

In this file we tell whether a tool goes through a part, or leaves it whole on one side, with no boundary built.

A tool goes through a part where one point is inside both, and another inside the part and outside the tool. We look for the two
among the middles of cells, into which the box of the part is halved. A point counts only where the sides of the surfaces that
matter are told strictly, so that a ball around it lies the same way, and the volume in common is not zero.

That a part has nothing in common with the tool, or nothing outside of it, is shown by the cells: throughout each, the recipe of
what they have in common, or of what is left, is shown to be empty. A surface that the part and the tool share is one surface
in both recipes, so a tool that touches the part in a face of its own is told too. Where the two touch otherwise, cells do not tell, and
the answer is none.

Everything is computed in whole numbers of a fixed length (`Tight.Poly`), so that a small cell costs no more than a large one.

## Main definitions

* `LeanKernel.Solid.Seen`: how a part lies to a tool.
* `LeanKernel.Solid.seenBy`: how a part is shown to lie to a tool.

## Tags

interval, box, split, inside, outside
-/

namespace LeanKernel.Solid

open Tight

/-- How a part lies to a tool: all of it inside, all of it outside, or with some volume on either side. -/
inductive Seen where
  | within
  | clear
  | through
deriving BEq, DecidableEq, Repr, Inhabited

/-- What is known of a surface near the middle of a cell. Only strict signs decide. -/
def _root_.LeanKernel.Tight.Sheet.middle (s : Sheet) : Known :=
  let l := (s.polys.map fun p => let c := p.at_ 0 0 0; (c - p.off, c + p.off)).toArray
  s.kind.known (fun i => (l[i]?.getD (0, 0)).2 < 0) fun i => 0 < (l[i]?.getD (0, 0)).1

/-- The polynomials of a surface that still matter where `known` is known of it. -/
def _root_.LeanKernel.Tight.Sheet.telling (s : Sheet) (known : Known) : Sheet := match known with
  | .sheet i flip => match s.polys[i]? with
    | some p => ⟨.plain, [if flip then p.neg else p]⟩
    | none => s
  | _ => s

/-- A cell: its sizes, the polynomials of the surfaces over it, and the recipes of what the part has inside the tool and outside of
it. A recipe that is `all false` is not looked for there. -/
private structure Spot where
  size : Rat × Rat × Rat
  sheets : Array (Option Sheet)
  into : Tree
  out : Tree

/-- The recipe `t` with the surfaces left out whose side is told by `l`, in the order of their numbers. -/
private def leftOf (t : Tree) (l : Array Known) : Tree :=
  t.cut fun i => match l[i]? with | some (.decided inside) => some inside | _ => none

/-- The cell with the surfaces that are told throughout it left out of the recipes, and of the others the polynomials that still matter. -/
private def Spot.told (x : Spot) : Spot :=
  let known : Array Known := x.sheets.map fun s => (s.map Sheet.known).getD .unknown
  let into := (leftOf x.into known).lean
  let out := (leftOf x.out known).lean
  let used := Tree.used.go out into.used
  { x with into, out, sheets := x.sheets.mapIdx fun i s => if used.contains i then s.map (·.telling (known[i]?.getD .unknown)) else none }

/-- Whether the recipe `t` holds all about some point near the middle of the cell. -/
private def Spot.holds (x : Spot) (t : Tree) : Bool :=
  match t with
  | .all inside => inside
  | t => match leftOf t (x.sheets.map fun s => (s.map Sheet.middle).getD .unknown) with
    | .all inside => inside
    | _ => false

/-- `seek n budget into out l` is how the part lies to the tool, with what the cells `l` have of it left to be told. `into` is whether some
point was found inside the part and the tool, and `out` whether one was found inside the part and outside the tool. The cells are halved
at most `n` times, and at most `budget` of them are looked at. -/
private def seek : Nat → Nat → Bool → Bool → List Spot → Option Seen
  | 0, _, _, _, _ => none
  | n + 1, budget, into, out, l =>
    if budget < l.length then none else
    let l := l.map Spot.told
    let into := into || l.any fun x => x.holds x.into
    let out := out || l.any fun x => x.holds x.out
    if into && out then some .through else
    -- What was found is looked for no more.
    let left := (l.map fun x => { x with into := if into then .all false else x.into, out := if out then .all false else x.out }).filter
      fun x => x.into != .all false || x.out != .all false
    if left.isEmpty then (if into then some .within else if out then some .clear else none) else
    seek n (budget - l.length) into out (left.flatMap fun x =>
      (halves x.size x.sheets).map fun (size, sheets) => { x with size, sheets })

/-- The recipe `t` over surfaces with other numbers, `g i` in the place of `i`, and with the two sides swapped where that says so. -/
private def renamed (g : Nat → Nat × Bool) : Tree → Tree
  | .all inside => .all inside
  | .lit i flip => let (j, turned) := g i; .lit j (flip != turned)
  | .both a b => .both (renamed g a) (renamed g b)
  | .either a b => .either (renamed g a) (renamed g b)
  | .but a b => .but (renamed g a) (renamed g b)

/-- The plane `t` as the plane `s`, if it is the same one: whether the two have their insides on different sides. -/
private def samePlane : Surf → Surf → Option Bool
  | .plane n d, .plane m e =>
    if n.parallel m && (d * n.dot m - e * n.dot n).isZero then some ((n.dot m).sign < 0) else none
  | _, _ => none

/-- `s.seenBy tool box` is how the part `s`, which lies in `box`, lies to the solid `tool`, or none where `cells` cells do not tell. A
part of no volume is not told, nor is one that `tool` touches with no volume in common, unless the faces that touch are on one plane. -/
def seenBy (s tool : Solid) (box : Box) (cells : Nat := 4096) : Option Seen :=
  if !box.solid then none else
  let (part, surfs) := treeOf s #[]
  let (tool, surfs) := treeOf tool surfs
  -- A plane that is written in several ways is one surface.
  let first := surfs.mapIdx fun i s => ((surfs.toList.take i).zipIdx.findSome? fun (t, j) => (samePlane t s).map (j, ·)).getD (i, false)
  let as := renamed fun i => first[i]?.getD (i, false)
  let (part, tool) := (as part, as tool)
  let p := across box
  seek 64 cells false false [{
    size := (box.hi.1 - box.lo.1, box.hi.2.1 - box.lo.2.1, box.hi.2.2 - box.lo.2.2)
    sheets := surfs.map fun s => some (Tight.Surf.sheet s p)
    into := part.both' tool, out := part.but' tool }]

end LeanKernel.Solid
