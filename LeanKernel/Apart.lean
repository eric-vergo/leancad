import LeanKernel.Bounds

/-!
# Where a part lies, seen from a tool

In this file we tell from boxes alone whether a tool goes through a part, or leaves it whole on one side. The box of the
part is halved until each box is told, so no boundary is built. Where the two only touch, or nearly do, boxes do not tell,
and the answer is none.

## Main definitions

* `LeanKernel.Solid.Seen`: how a part lies to a tool.
* `LeanKernel.Solid.seenBy`: how a part is shown to lie to a tool.

## Tags

interval, box, split, inside, outside
-/

namespace LeanKernel.Solid

/-- How a part lies to a tool: all of it inside, all of it outside, or with some volume on either side. -/
inductive Seen where
  | within
  | clear
  | through
deriving BEq, DecidableEq, Repr, Inhabited

/-- A box, with what the part and the tool are throughout it: a recipe, or whether the box is inside where that is told. -/
private structure Spot where
  box : Box
  part : Solid
  tool : Bool ⊕ Solid

/-- Whether the tool is told to be `side` throughout the box: inside for `true`. -/
private def Spot.isAll (x : Spot) (side : Bool) : Bool := match x.tool with
  | .inl w => w == side
  | .inr _ => false

/-- The spot with what its box tells, or none where the part has nothing in it. The recipe of a part that fills the box is empty. -/
private def Spot.told (x : Spot) : Option (Spot × Bool) :=
  let tool := match x.tool with
    | .inl w => .inl w
    | .inr t => t.allOver x.box.ivs
  match x.part.allOver x.box.ivs with
  | .inl false => none
  | .inl true => some ({ x with part := prim [] none, tool }, true)
  | .inr s => some ({ x with part := s, tool }, false)

/-- `seek n budget into out l` is how the part lies to the tool, with what the boxes `l` have of it left to be told. `into` is whether some box
was found that the part fills and that is inside the tool, and `out` whether one was found that is outside it. The boxes are halved at most `n`
times, and at most `budget` of them are looked at. -/
private def seek : Nat → Nat → Bool → Bool → List Spot → Option Seen
  | 0, _, _, _, _ => none
  | n + 1, budget, into, out, l =>
    if budget < l.length then none else
    let told := l.filterMap Spot.told
    let into := into || told.any fun (x, full) => full && x.isAll true
    let out := out || told.any fun (x, full) => full && x.isAll false
    if into && out then some .through else
    let left := (told.map (·.1)).filter fun x => !(into && x.isAll true) && !(out && x.isAll false)
    if !into && left.all (·.isAll false) then some .clear else
    if !out && left.all (·.isAll true) then some .within else
    seek n (budget - l.length) into out (left.flatMap fun x => x.box.halves.map fun b => { x with box := b })

/-- A small box about the middle of each cell of a grid of `n` cells each way in `b`. -/
private def spots (n : Nat) (b : Box) : List Box :=
  let at_ := fun (i : Nat) (lo hi : Rat) =>
    let c := lo + (hi - lo) * mkRat (2 * i + 1) (2 * n)
    let d := (hi - lo) * mkRat 1 (64 * n)
    (c - d, c + d)
  (List.range (n * n * n)).map fun i =>
    let x := at_ (i % n) b.lo.1 b.hi.1
    let y := at_ (i / n % n) b.lo.2.1 b.hi.2.1
    let z := at_ (i / (n * n)) b.lo.2.2 b.hi.2.2
    ⟨(x.1, y.1, z.1), (x.2, y.2, z.2)⟩

/-- Whether one of the boxes `l` is filled by the part and inside the tool, and whether one is filled by the part and outside it. The rest
is not looked at once both are found. -/
private def glance (part tool : Solid) (into out : Bool) : List Box → Bool × Bool
  | [] => (into, out)
  | b :: l =>
    if into && out then (into, out) else
    match Spot.told ⟨b, part, .inr tool⟩ with
    | some (x, true) => glance part tool (into || x.isAll true) (out || x.isAll false) l
    | _ => glance part tool into out l

/-- `s.seenBy tool box` is how the part `s`, which has some volume and lies in `box`, lies to the solid `tool`, or none where
4096 boxes do not tell. Small boxes on two grids are looked at first, which is mostly enough for a tool that goes through the part. A
part that `tool` touches with no volume in common, and not from afar, is not told. -/
def seenBy (s tool : Solid) (box : Box) : Option Seen :=
  match glance s tool false false (spots 4 box ++ spots 8 box) with
  | (true, true) => some .through
  | (into, out) => seek 64 4096 into out [⟨box, s, .inr tool⟩]

end LeanKernel.Solid
