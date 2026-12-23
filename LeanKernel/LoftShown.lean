import LeanKernel.LoftBuilt
import LeanKernel.LoftDraw

/-!
# Triangles, pictures and files of lofts joined to solids

In this file a recipe with lofts and solids (`Loft.Built`) is made into a solid of `Net`, whose faces are found from the
curves in which its surfaces meet, and from there into triangles, a picture and a STEP file. All of it is in floating
point, and approximate.

The solids may be bounded by planes, spheres, circular cylinders and cones, and ring tori. Others are refused.

## Main definitions

* `LeanKernel.Loft.Built.shape`: the recipe as a solid with surfaces of any kind.
* `LeanKernel.Loft.Built.mesh`, `LeanKernel.Loft.Built.picture`, `LeanKernel.Loft.Built.step`.

## Tags

loft, boolean operation, mesh, picture, STEP
-/

namespace LeanKernel.Loft
open Net (Pt Mesh Turned pi)
open scoped FloatConst

namespace Built

/-- A box between two corners in floating point. -/
abbrev Room := Pt × Pt

def pt (p : P3) : Pt := let p := P3.float p; ⟨p.x, p.y, p.z⟩

/-- The box is made larger by a share of its size, which is no round number, so that nothing ends just on it. -/
def grown (r : Room) (by_ : Float := 0.0731) : Room := let g := ((r.2 - r.1).len) * by_; (r.1 - ⟨g, g, g⟩, r.2 + ⟨g, g, g⟩)

def meet (a b : Room) : Room := (Net.upper a.1 b.1, Net.lower a.2 b.2)
def join (a b : Room) : Room := (Net.lower a.1 b.1, Net.upper a.2 b.2)

def roomOf (b : Box) : Room :=
  let f := fun (p : Rat × Rat × Rat) => (⟨Rat.float p.1, Rat.float p.2.1, Rat.float p.2.2⟩ : Pt)
  (f b.lo, f b.hi)

/-- The frame that a loft stands in, in floating point. -/
def _root_.LeanKernel.Loft.Seat.frame (s : Seat) : Net.Frame := ⟨pt s.o, pt s.i, pt s.j, pt s.k⟩

/-- A box about the recipe, or `none` where it may go on without end. -/
def room : Built → Option Room
  | .solid s => s.extent.map roomOf
  | .loft t f =>
    let l := (t.mesh 6).points.map f.frame.put
    -- The points of the skin between those looked at stay within a share of its size.
    some (grown (l.foldl Net.lower l[0]!, l.foldl Net.upper l[0]!) 0.02)
  | .union a b => do return join (← a.room) (← b.room)
  | .inter a b => match a.room, b.room with
    | some a, some b => some (meet a b)
    | a, b => a <|> b
  | .diff a _ => a.room
  | .refused _ => none

/-- The surfaces of a solid's recipe, each with the box that it is needed in. -/
def _root_.LeanKernel.Solid.sheets (all : Room) : Solid → List (Surf × Room)
  | .prim l b => l.map fun (s, _) => (s, match b with | some b => meet (grown (roomOf b)) all | none => all)
  | .union a b | .inter a b | .diff a b => a.sheets all ++ b.sheets all
  | .refused _ => []
  | .note _ s => s.sheets all

/-- The surface `s` as maps of the unit square, as far as it is in the box. -/
def skins (s : Surf) (r : Room) : Res (Array Net.Skin) := do
  let corners : Array Pt := (Array.range 8).map fun i =>
    ⟨if i % 2 == 0 then r.1.x else r.2.x, if i / 2 % 2 == 0 then r.1.y else r.2.y, if i / 4 == 0 then r.1.z else r.2.z⟩
  let range := fun (o w : Pt) =>
    let l := corners.map fun p => (p - o).dot w
    (l.foldl min l[0]!, l.foldl max l[0]!)
  match s with
  | .plane n d =>
    let n' := pt n; let z := n'.unit
    let c := (r.1 + r.2).smul 0.5
    let o := c - z.smul (c.dot z - Surd.float d / n'.len)
    let round := #[(⟨1, 0, 0⟩ : Pt), ⟨0, 1, 0⟩, ⟨0, 0, 1⟩]
    let u := if round.any fun e => (z.dot e).abs > 0.999999 then
      (if z.x.abs > 0.5 then ⟨0, 1, 0⟩ else if z.y.abs > 0.5 then ⟨0, 0, 1⟩ else ⟨1, 0, 0⟩) else z.across
    let w := z.cross u
    let (a, b) := range o u; let (e, f) := range o w
    let g := (r.2 - r.1).len * 0.0173
    return #[Net.flat (o + u.smul ((a + b) / 2) + w.smul ((e + f) / 2)) (u.smul ((b - a) / 2 + g)) (w.smul ((f - e) / 2 + 1.17 * g))]
  | .sphere c r2 =>
    return Turned.skins (Net.Frame.along (pt c) ⟨0.37, 0.61, 0.7⟩) (.arc (0, 0) (Surd.float r2).sqrt (-pi / 2) (pi / 2))
  | .cyl c a r2 =>
    let f := Net.Frame.along (pt c) (pt a); let k := (Surd.float r2).sqrt
    let (lo, hi) := range f.o f.z
    return Turned.skins f (.line (k, lo) (k, hi))
  | .cone c a k2 =>
    let f := Net.Frame.along (pt c) (pt a); let k := (Surd.float k2).sqrt
    let (_, hi) := range f.o f.z
    if hi ≤ 0 then return #[]
    return Turned.skins f (.line (0, 0) (k * hi, hi))
  | .torus c a R k =>
    if (R - k).sign ≤ 0 then refuse .unsupported "the triangles of a loft with a torus that meets its own axis" [.surf s]
    let f := Net.Frame.along (pt c) (pt a); let (R, k) := (Surd.float R, Surd.float k)
    return #[Turned.arc (R, 0) k 0.3 (0.3 + pi), .arc (R, 0) k (0.3 + pi) (0.3 + 2 * pi)].flatMap (·.skins f)
  | _ => refuse .unsupported s!"the triangles of a loft with {s.told}" [.surf s]

/-- About how far a point is outside the surface, or inside it where this is below zero. -/
def awayFrom (s : Surf) : Pt → Float :=
  let h := s.held
  let away := fun (p : Pt) => h.away ⟨p.x, p.y, p.z⟩
  match s with
  | .cone c a _ => let c := pt c; let a := (pt a).unit; fun p => max (away p) (-((p - c).dot a))
  | _ => away

/-- About how far a point is outside a solid. -/
def awayOf : Solid → Pt → Float
  | .prim l _ =>
    let l := (l.map fun (s, flip) => (awayFrom s, flip)).toArray
    fun p => l.foldl (init := -1e300) fun m (f, flip) => max m (if flip then -(f p) else f p)
  | .union a b => let f := awayOf a; let g := awayOf b; fun p => min (f p) (g p)
  | .inter a b => let f := awayOf a; let g := awayOf b; fun p => max (f p) (g p)
  | .diff a b => let f := awayOf a; let g := awayOf b; fun p => max (f p) (-(g p))
  | .refused _ => fun _ => 1
  | .note _ s => awayOf s

/-- The sheets of the lofts, and whether a point is outside the recipe. -/
def parts : Built → Array Net.Skin × (Pt → Float)
  | .solid s => (#[], awayOf s)
  | .loft t f =>
    let f := f.frame; let s := t.shape
    (s.skins.map fun k => { at_ := fun u v => f.put (k.at_ u v), form := k.form.map f.put }, fun p => s.side (f.back p))
  | .union a b => let (x, f) := a.parts; let (y, g) := b.parts; (x ++ y, fun p => min (f p) (g p))
  | .inter a b => let (x, f) := a.parts; let (y, g) := b.parts; (x ++ y, fun p => max (f p) (g p))
  | .diff a b => let (x, f) := a.parts; let (y, g) := b.parts; (x ++ y, fun p => max (f p) (-(g p)))
  | .refused _ => (#[], fun _ => 1)

/-- The surfaces of the solids in the recipe. -/
def sheets (all : Room) : Built → List (Surf × Room)
  | .solid s => s.sheets all
  | .loft .. | .refused _ => []
  | .union a b | .inter a b | .diff a b => a.sheets all ++ b.sheets all

/-- The recipe as a solid of `Net`. -/
def shape (b : Built) : Res Net.Shape := do
  if let some why := b.no then throwThe Refusal why
  let some all := b.room | refuse .unsupported "the triangles of a recipe that goes on without end"
  let all := grown all
  -- A surface that two parts have in common is there once.
  let l := (b.sheets all).foldl (init := (#[] : Array (Surf × Room))) fun l (s, r) =>
    if r.1.x > r.2.x || r.1.y > r.2.y || r.1.z > r.2.z then l else
      match l.findIdx? fun x => (s.same x.1).isSome with
      | some i => l.modify i fun (t, q) => (t, join q r)
      | none => l.push (s, r)
  let (own, side) := b.parts
  let more ← l.mapM fun (s, r) => skins s r
  return { skins := own ++ more.flatten, side }

/-- Whether the surface `k` is seen to bound the solid: whether, at one of the points looked at, the solid is on one side of it only. -/
def bounds (side : Pt → Float) (size : Float) (k : Net.Skin) : Bool :=
  (List.range 40).any fun i => (List.range 40).any fun j =>
    let (u, v) := ((i.toFloat + 0.47) / 40, (j.toFloat + 0.53) / 40)
    let (p, n) := (k.at_ u v, (k.normal u v).unit.smul (size * Tol.corner))
    (side (p + n) < 0) != (side (p - n) < 0)

/-- What `f` makes of the recipe's solid. Where a tool is just as wide as the end of a loft, nothing is left of that end but its border, on which
no face can be found. So where `f` fails, it is tried once more without the surfaces that are not seen to bound the solid. If one of them was needed
after all, the faces do not close up. -/
def making {α : Type} (b : Built) (f : Net.Shape → Except String α) : Res α := do
  let s ← b.shape
  let why ← match f s with
    | .ok x => return x
    | .error why => pure why
  let some r := b.room | refuse .undecided s!"the faces of a loft with solids: {why}"
  let left := s.skins.filter (bounds s.side (r.2 - r.1).len)
  if !left.isEmpty && left.size < s.skins.size then
    if let .ok x := f { s with skins := left } then return x
  refuse .undecided s!"the faces of a loft with solids: {why}"

/-- `b.mesh fine` is the recipe in triangles that stay within about `fine` of its size from its surface. -/
def mesh (b : Built) (fine : Float := 1 / 2000) : Res Mesh := do
  b.making fun s => do
    let m ← s.net >>= (·.mesh fine)
    if m.closed then return m else throw "the triangles do not close up"

/-- A picture of the recipe along `way` (`Net.Mesh.picture`). -/
def picture (b : Built) (way : P3) (size : Nat) (lines : Bool := true) : Res ByteArray := do (← b.mesh).picture way size lines

/-- The recipe as a STEP file. -/
def step (b : Built) (name : String) : Res String := b.making (·.step name)

end Built
end LeanKernel.Loft
