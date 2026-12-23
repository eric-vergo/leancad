import LeanKernel.TightPoly

/-!
# Whether a solid lies in a box

In this file we show, from the recipe alone, that a solid has no point outside a given box made a sixteenth larger on each
side. A recipe carries boxes for its parts, some of them given by hand, and nothing forces them to hold the parts.

In coordinates that run from -1 to 1 across the larger box, one coordinate is the largest in size at any point outside. With
`x = ± 1 / t`, `y = u / t`, `z = v / t` for `t` from 0 to 1 and `u`, `v` from -1 to 1, a polynomial of degree `n` times `tⁿ` is
a polynomial in `t`, `u` and `v` with the same coefficients in another order, and with the same sign where `t` is positive. So
the outside of the box is six cells. They are halved until the surfaces' signs show each part to be outside the recipe.

At `t = 0`, infinitely far out, only the terms of the highest degree are left. A paraboloid has none of these along its axis,
so that no cell at its end is ever decided. With `z = v / t²` instead, the squares of `x` and `y` count as much as `z` does, and
it is decided at once. So each axis gets a weight, and where equal weights do not decide a recipe, others are tried.

The parts are tried one by one first, as fewer surfaces need fewer cells. A union lies in the box if both its parts do, an
intersection if one of them does, and a difference if its first part does.

That the answer `true` is right is proved (`Solid.heldBy_spec`).

## Main definitions

* `LeanKernel.Solid.heldBy`: whether a solid is shown to lie in a box made larger.
* `LeanKernel.Held.Plan`: a search for that, which can be stopped after any cell.

## Tags

bounding box, enclosure, projective space, bisection
-/

namespace LeanKernel
namespace Held
open Tight

/-- A part of the outside of a box, and what is left of the recipe there. -/
structure Item where
  tree : Tree
  sheets : Array (Option Sheet)
deriving Inhabited

/-- How many numbers the polynomials of a list of parts hold. -/
def numbers (l : Array (Option Sheet)) : Nat := l.foldl (fun n s => n + (s.map Sheet.numbers).getD 0) 0

/-- A coefficient of `far`: that of `tᵉ`, where the other two coordinates bring `others` powers of `1 / t` with them. It is the
coefficient `f i` of the power `i = (deg - e - others) / w` of the coordinate along the axis, or zero where that is not whole. -/
@[inline] def placed (neg : Bool) (deg w e others : Nat) (f : Nat → Iv) : Iv :=
  if e + others ≤ deg && (deg - e - others) % w = 0 then
    let i := (deg - e - others) / w
    if neg && i % 2 = 1 then -f i else f i
  else Cube.zero

/-- The largest power of `1 / t` in a polynomial, where each coordinate is a multiple of `1 / tʷ` with its own weight `w` from `ws`. -/
def degree (ws : Nat × Nat × Nat) (p : Cube Iv) : Nat :=
  p.terms.foldl (fun n (i, j, k, _) => max n (i * ws.1 + j * ws.2.1 + k * ws.2.2)) 0

/-- `far ws a neg p` is `tⁿ p` for a power `tⁿ` that clears the denominators, where each coordinate is `u / tʷ` with its own weight
`w` from `ws`, and the one along the axis `a` has 1 for `u`, or -1 if `neg`. The coordinate `t` takes the place of that one. The
weights are not zero. -/
def far (ws : Nat × Nat × Nat) (a : Nat) (neg : Bool) (p : Cube Iv) : Cube Iv :=
  let deg := degree ws p
  .build (max deg p.n) fun i j k =>
    if a = 0 then placed neg deg ws.1 i (j * ws.2.1 + k * ws.2.2) (p.got · j k)
    else if a = 1 then placed neg deg ws.2.1 j (i * ws.1 + k * ws.2.2) (p.got i · k)
    else placed neg deg ws.2.2 k (i * ws.1 + j * ws.2.1) (p.got i j ·)

/-- The outside of the box `b` made larger as six cells, for the recipe `s` and the weights `ws`. -/
def outside (ws : Nat × Nat × Nat) (s : Solid) (b : Box) : List Item :=
  let (tree, surfs) := treeOf s #[]
  let p := across b.widened
  let all := surfs.map fun s => Surf.parts s p
  let half := one / 2
  [0, 1, 2].flatMap fun a => [false, true].map fun neg =>
    ⟨tree, all.map fun (k, l) => some (Sheet.moved ⟨k, l.map fun q => .ofCube (far ws a neg q)⟩ a half half)⟩

/-- The axis along which the undecided polynomials change most, by the sizes of their coefficients. -/
def steepest (x : Item) : Nat := Id.run do
  let mut u : Int := 0; let mut v : Int := 0; let mut w : Int := 0
  for i in x.tree.used do
    for p in (x.sheets[i]!.getD default).polys do
      for i in [0:p.n + 1] do for j in [0:p.n + 1] do for k in [0:p.n + 1] do
        let c := size (p.at_ i j k)
        if i > 0 then u := u + c
        if j > 0 then v := v + c
        if k > 0 then w := w + c
  return if u ≥ v && u ≥ w then 0 else if v ≥ w then 1 else 2

/-- Whether a surface can have terms of a lower degree bound it where those of the highest degree do not. -/
def bends : Surf → Bool
  | .quad .. | .trough .. | .wall .. | .saddle .. | .spun .. | .lathe .. => true
  | _ => false

/-- Weights for the three axes: a parabola, or a cubic curve, along one of them or two. -/
def weights : List (Nat × Nat × Nat) :=
  [(1, 1, 2), (1, 2, 1), (2, 1, 1), (1, 2, 2), (2, 1, 2), (2, 2, 1), (1, 1, 3), (1, 3, 1), (3, 1, 1)]

/-- A search for a point of the recipe `s` outside the box `b` made larger. -/
structure Look where
  s : Solid
  b : Box
  /-- How many cells may be looked at for each choice of weights. -/
  work : Nat
  /-- How many are left for this one. -/
  left : Nat
  /-- The weights to try, those in use first. -/
  ws : List (Nat × Nat × Nat)
  /-- The cells to look at next, and those after them. It is `none` before the first is cut out. -/
  cells : Option (List Item × List Item) := none
  /-- How many numbers these cells hold. -/
  numbers : Nat := 0
deriving Inhabited

/-- What is left to do to show that a solid lies in the box made larger. -/
inductive Plan where
  /-- It is shown. -/
  | yes
  /-- It is not shown. If `beyond`, a part of space outside the box is in the solid. -/
  | no (beyond : Bool)
  | look (l : Look)
  | both (p q : Plan)
  /-- Either of the two shows it. The second is over the whole of what the first is about. -/
  | either (p q : Plan)
deriving Inhabited

/-- The share of its size by which a box is made larger on each side before it is shown to hold the solid. -/
def room : Rat := 1 / 8

/-- A box about `b` with room to spare: it takes far fewer cells to show that a solid lies in this one. -/
def roomy (b : Box) : Box :=
  let f := fun (x y : Rat) => (x - room * (y - x), y + room * (y - x))
  let (u, v, w) := (f b.lo.1 b.hi.1, f b.lo.2.1 b.hi.2.1, f b.lo.2.2 b.hi.2.2)
  ⟨(u.1, v.1, w.1), (u.2, v.2, w.2)⟩

namespace Plan

/-- A search for a point of the recipe `s` outside the box `b` made larger, with `work` cells for each choice of weights. -/
def begin (work : Nat) (s : Solid) (b : Box) : Plan :=
  .look { s, b, work, left := work, ws := (1, 1, 1) :: if (treeOf s #[]).2.any bends then weights else [] }

/-- Whether the box `a` is inside the box `b`. -/
def inside (a b : Box) : Bool :=
  b.lo.1 ≤ a.lo.1 && b.lo.2.1 ≤ a.lo.2.1 && b.lo.2.2 ≤ a.lo.2.2 && a.hi.1 ≤ b.hi.1 && a.hi.2.1 ≤ b.hi.2.1 && a.hi.2.2 ≤ b.hi.2.2

/-- As `begin`, but first in the recipe's own extent, with room to spare if it can be, where that is inside `b`: made larger, it is then inside `b` made larger. -/
def alone (work : Nat) (b : Box) (s : Solid) : Plan :=
  match s.extent with
  | some o =>
    let o := if inside (roomy o) b then roomy o else o
    if o.solid && o != b && inside o b then .either (begin (work / 2) s o) (begin work s b) else begin work s b
  | none => begin work s b

/-- By the parts of the recipe. -/
def parts (work : Nat) (b : Box) : Solid → Plan
  | .prim l o => alone work b (.prim l o)
  | .refused _ => .yes
  | .note _ s => parts work b s
  | .union x y => .both (parts work b x) (parts work b y)
  | .inter x y => .either (parts work b x) (.either (parts work b y) (alone work b (.inter x y)))
  | .diff x y => .either (parts work b x) (alone work b (.diff x y))

/-- By the parts of the recipe, each with a quarter of `work`, and then all at once. -/
def of (work : Nat) (s : Solid) (b : Box) : Plan := if b.solid then .either (parts (work / 4) b s) (begin work s b) else .no false

/-- One cell more: whether the recipe is empty in it, all of it, or neither, in which case the cell is halved. -/
def looked (l : Look) : Plan :=
  match l.cells, l.ws with
  | _, [] => .no false
  | none, w :: _ =>
    let start := outside w l.s l.b
    .look { l with cells := some (start, []), numbers := start.foldl (fun n x => n + Held.numbers x.sheets) 0 }
  | some ([], []), _ => .yes
  | some ([], next), _ => .look { l with cells := some (next, []) }
  | some (x :: now, next), _ :: ws =>
    match l.left with
    | 0 => .look { l with ws, left := l.work, cells := none, numbers := 0 }
    | left + 1 =>
      let rest := l.numbers - Held.numbers x.sheets
      let (tree, sheets) := told x.tree x.sheets
      match tree with
      | .all false => .look { l with left, cells := some (now, next), numbers := rest }
      | .all true => .no true
      | _ =>
        let y : Item := ⟨tree, sheets⟩
        let axis := steepest y
        let half := one / 2
        let part := fun (m : Int) => (⟨tree, sheets.map (·.map (·.moved axis m half))⟩ : Item)
        .look { l with left, cells := some (now, part (-half) :: part half :: next), numbers := rest + 2 * Held.numbers sheets }

/-- One step of the search. -/
def step : Plan → Plan
  | .yes => .yes
  | .no x => .no x
  | .look l => looked l
  | .both .yes q => q
  | .both (.no x) _ => .no x
  | .both p q => .both p.step q
  | .either .yes _ => .yes
  | .either (.no _) q => q
  | .either p q => .either p.step q

/-- As many steps, or fewer if that decides it. -/
def advance : Nat → Plan → Plan
  | 0, p => p
  | n + 1, p => match p with
    | .yes => .yes
    | .no x => .no x
    | p => p.step.advance n

/-- How many numbers the cells kept hold. -/
def held : Plan → Nat
  | .yes | .no _ => 0
  | .look l => l.numbers
  | .both p q | .either p q => p.held + q.held

end Plan
end Held

/-- Whether the solid `s` is shown to have no point outside the box `b` made larger by a sixteenth of its size on each side
(`Box.widened`), with `work` cells for one search and at most four times as many in all. The box can be any box. The answer `false`
says only that it is not shown. -/
def Solid.heldBy (work : Nat) (s : Solid) (b : Box) : Bool :=
  s.no.isNone && match (Held.Plan.of work s b).advance (4 * work) with
    | .yes => true
    | _ => false

end LeanKernel
