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
  /-- What was asked for is no solid, and why: nothing made with it is one either. -/
  | refused (why : String)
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
  | refused _, _ => false

/-! ### Placing -/

/-- The recipe with each surface and box changed. -/
def mapped (f : Surf → Res (Surf × Bool)) (g : Box → Box) : Solid → Res Solid
  | prim sides box => do
    return prim (← sides.mapM fun (s, flip) => do let (t, turn) ← f s; return (t, flip != turn)) (box.map g)
  | union a b => do return union (← a.mapped f g) (← b.mapped f g)
  | inter a b => do return inter (← a.mapped f g) (← b.mapped f g)
  | diff a b => do return diff (← a.mapped f g) (← b.mapped f g)
  | refused why => throw why

/-- `x·i + y·j + z·k` -/
def _root_.LeanKernel.V3.way {α : Type} [Arith α] (i j k v : V3 α) : V3 α := i.smul v.x + j.smul v.y + k.smul v.z

/-- A surface carried by a frame of three ways of one length `l`, square to each other, `l2` its square. -/
def _root_.LeanKernel.Surf.placed (s : Surf) (o i j k : P3) (l2 l : Surd) : Surf :=
  let way := V3.way i j k
  let at_ := fun (p : P3) => o + way p
  match s with
  | .plane n d => let m := way n; .plane m (d * l2 + m.dot o)
  | .sphere c r2 => .sphere (at_ c) (r2 * l2)
  | .cyl c a r2 => .cyl (at_ c) (way a) (r2 * l2)
  | .cone c a k2 => .cone (at_ c) (way a) k2
  | .torus c a R r => .torus (at_ c) (way a) (R * l) (r * l)
  | .quad c a p q s => .quad (at_ c) (way a) (p * l2) (q * l2) (s * l2)
  | .tube c u w => .tube (at_ c) (way u) (way w)
  | .trough c u w => .trough (at_ c) (way u) (way w)
  | .wall c v w b => .wall (at_ c) (way v) (way w) b
  | .horn c u w m => .horn (at_ c) (way u) (way w) (way m)
  | .egg c u v w => .egg (at_ c) (way u) (way v) (way w)
  | .husk c u v w long s => .husk (at_ c) (way u) (way v) (way w) long s
  | .plate c u w s => .plate (at_ c) (way u) (way w) s
  | .eave c u w a => .eave (at_ c) (way u) (way w) (way a)
  | .bead c u w a outer => .bead (at_ c) (way u) (way w) (way a) outer
  | .spun c a q => .spun (at_ c) (way a) ⟨q.xx, q.xy * l, q.yy * l2, q.x * l, q.y * l2, q.o * l2⟩
  -- (Its heights are of its axis, which is as much longer.)
  | .lathe c a o v w b => .lathe (at_ c) (way a) (o.1 * l, o.2) (v.1 * l, v.2) (w.1 * l, w.2) b
  | .saddle c u v w => .saddle (at_ c) (way u) (way v) (way w)

/-- `(x, y, z)` carried to `o + x·i + y·j + z·k`: `i`, `j`, `k` of one length, square to each
other. Their length scales the solid. -/
def placed (s : Solid) (o i j k : P3) : Res Solid := do
  let l2 := i.dot i
  if j.dot j != l2 || k.dot k != l2 || !(i.dot j).isZero || !(j.dot k).isZero || !(k.dot i).isZero then
    throw "placed by a frame that is not square"
  let l ← rootOf "a frame's length" l2
  let box := fun (b : Box) =>
    let v := b.ivs
    let of := fun (o x y z : Surd) => Iv.ofSurd o + v.x * Iv.ofSurd x + v.y * Iv.ofSurd y + v.z * Iv.ofSurd z
    let x := of o.x i.x j.x k.x
    let y := of o.y i.y j.y k.y
    let z := of o.z i.z j.z k.z
    (⟨(x.lo, y.lo, z.lo), (x.hi, y.hi, z.hi)⟩ : Box)
  s.mapped (fun s => .ok (s.placed o i j k l2 l, false)) box

def moved (s : Solid) (o : P3) : Res Solid := s.placed o (vec 1 0 0) (vec 0 1 0) (vec 0 0 1)
def scaled (s : Solid) (k : Surd) : Res Solid := s.placed (vec 0 0 0) (vec k 0 0) (vec 0 k 0) (vec 0 0 k)

/-- A box that holds it, where those of its parts tell one: of a union, only where both are held. -/
def extent : Solid → Option Box
  | .prim _ b => b
  | .union a b => do return (← a.extent).join (← b.extent)
  | .inter a b => a.extent <|> b.extent
  | .diff a _ => a.extent
  | .refused _ => none

/-- The boxes of its parts that have one. They tell how large a thing it is of, and may not hold it. -/
def boxes : Solid → List Box
  | .prim _ b => b.toList
  | .union a b | .inter a b | .diff a b => a.boxes ++ b.boxes
  | .refused _ => []

/-- Why it is no solid, if any part of it was refused. -/
def no : Solid → Option String
  | .prim .. => none
  | .union a b | .inter a b | .diff a b => a.no <|> b.no
  | .refused why => some why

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
  | .refused _ => none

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
  | .refused _ => (tab, .all [])

end LeanKernel
