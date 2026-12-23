import LeanKernel.LoftBody

/-!
# Smooth lofts joined to solids, cut by them and intersected with them

In this file we define `Loft.Built`: a loft as one part among solids, combined by union, difference and intersection.
A point is told to be inside, outside, or near the boundary, by exact signs for the solids and by enclosures for the
loft.

## Main definitions

* `LeanKernel.Loft.Built`: the recipe.
* `LeanKernel.Loft.Built.placed`: a recipe that is moved and turned.
* `LeanKernel.Loft.Built.place`: where a point is.

## Tags

loft, boolean operation
-/

namespace LeanKernel.Loft

/-- A frame of three perpendicular directions of length one, in which a loft stands: its outlines' planes are along `i`
and `j`, and its heights go along `k`. -/
structure Seat where
  o : P3 := vec 0 0 0
  i : P3 := vec 1 0 0
  j : P3 := vec 0 1 0
  k : P3 := vec 0 0 1
deriving Repr, Inhabited, BEq

/-- A recipe with lofts and solids. -/
inductive Built where
  | solid (s : Solid)
  | loft (t : Loft) (seat : Seat)
  | union (a b : Built)
  | inter (a b : Built)
  | diff (a b : Built)
  /-- What was asked for is no solid, for the reason `why`. Nothing built from it is one either. -/
  | refused (why : Refusal)

instance : Coe Solid Built := ⟨.solid⟩
instance : Coe Loft Built := ⟨fun t => .loft t {}⟩
instance : Union Built := ⟨.union⟩
instance : Inter Built := ⟨.inter⟩
instance : SDiff Built := ⟨.diff⟩

/-- The loft `t` by itself as such a recipe. -/
def built (t : Loft) : Built := .loft t {}

/-- What `Loft.through` gives as a recipe: the loft, or the reason why there is none. -/
def _root_.LeanKernel.Res.built (t : Res Loft) : Built := match t with
  | .ok t => t.built
  | .error why => .refused why

instance : Coe (Res Loft) Built := ⟨Res.built⟩

namespace Built

/-- The recipe moved by `m`, which is a frame. -/
def carried (m : Seat) : Built → Built
  | .solid s => match s.placed m.o m.i m.j m.k with
    | .ok s => .solid s
    | .error why => .refused why
  | .loft t f =>
    let way := fun (v : P3) => V3.smul v.x m.i + V3.smul v.y m.j + V3.smul v.z m.k
    .loft t { o := m.o + way f.o, i := way f.i, j := way f.j, k := way f.k }
  | .union a b => .union (a.carried m) (b.carried m)
  | .inter a b => .inter (a.carried m) (b.carried m)
  | .diff a b => .diff (a.carried m) (b.carried m)
  | .refused why => .refused why

/-- `b.placed o i j k` is the recipe `b` with `(x, y, z)` mapped to `o + x·i + y·j + z·k`, where `i`, `j` and `k` are
perpendicular, of length one and right-handed. -/
def placed (b : Built) (o : P3) (i : P3 := vec 1 0 0) (j : P3 := vec 0 1 0) (k : P3 := vec 0 0 1) : Built :=
  if [i, j, k].any (fun v => !(v.dot v - 1).isZero) || [i.dot j, j.dot k, k.dot i].any (!·.isZero) || ((i.cross j).dot k).sign ≤ 0 then
    .refused { kind := .invalid, why := "a loft placed by three directions that are not perpendicular, of length one and right-handed",
               operands := [.point i, .point j, .point k] }
  else b.carried { o, i, j, k }

/-! ### Whether a point is inside -/

/-- Where a point is with respect to an intersection. -/
def _root_.LeanKernel.Loft.Spot.both : Spot → Spot → Spot
  | .outside, _ | _, .outside => .outside
  | .inside, x | x, .inside => x
  | .near, .near => .near

/-- Where a point is with respect to the complement. -/
def _root_.LeanKernel.Loft.Spot.not : Spot → Spot
  | .outside => .inside
  | .inside => .outside
  | .near => .near

/-- Where the point `p` is with respect to a solid. A point on one of its surfaces is `near`, unless the other surfaces
decide it. -/
def spotIn (p : P3) : Solid → Spot
  | .prim l _ => l.foldl (init := .inside) fun x (s, flip) =>
    let v := s.side p
    let y : Spot := if v = 0 then .near else if v < 0 then .inside else .outside
    x.both (if flip then y.not else y)
  | .union a b => ((spotIn p a).not.both (spotIn p b).not).not
  | .inter a b => (spotIn p a).both (spotIn p b)
  | .diff a b => (spotIn p a).both (spotIn p b).not
  | .refused _ => .near
  | .note _ s => spotIn p s

/-- Where the point `p` is. It is `near` wherever that is not told: on the surface or close to it, and in what is refused. On a surface between two parts that are joined there it is `near`, too. -/
def place (p : P3) : Built → Spot
  | .solid s => spotIn p s
  | .loft t f => let d := p - f.o; t.placeAt (d.dot f.i) (d.dot f.j) (Iv.ofSurd (d.dot f.k) 200)
  | .union a b => ((a.place p).not.both (b.place p).not).not
  | .inter a b => (a.place p).both (b.place p)
  | .diff a b => (a.place p).both (b.place p).not
  | .refused _ => .near

/-! ### The parts -/

/-- The lofts in the recipe. -/
def lofts : Built → List (Loft × Seat)
  | .solid _ | .refused _ => []
  | .loft t f => [(t, f)]
  | .union a b | .inter a b | .diff a b => a.lofts ++ b.lofts

/-- Why the recipe is not a solid, if a part of it is not one. -/
def no : Built → Option Refusal
  | .solid s => s.no
  | .loft .. => none
  | .refused why => some why
  | .union a b | .inter a b | .diff a b => a.no <|> b.no

/-- The recipe with nothing in place of each loft. It is `none` where nothing is left. -/
def without : Built → Option Solid
  | .solid s => some s
  | .loft .. | .refused _ => none
  | .union a b => match a.without, b.without with
    | some a, some b => some (a.union b)
    | a, b => a <|> b
  | .inter a b => do return .inter (← a.without) (← b.without)
  | .diff a b => do
    let a ← a.without
    return match b.without with
      | some b => .diff a b
      | none => a

end Built
end LeanKernel.Loft
