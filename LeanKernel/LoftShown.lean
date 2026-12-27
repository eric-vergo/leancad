import LeanKernel.ApproxShape
import LeanKernel.LoftDraw

/-!
# Triangles, pictures and files of lofts joined to solids

In this file a recipe with lofts and solids (`Loft.Built`) is made into a solid of `Net`, whose faces are found from the
curves in which its surfaces meet, and from there into triangles, a picture and a STEP file. All of it is in floating
point, and approximate.

The solids may be bounded by planes, spheres, circular cylinders and cones, and ring tori. Others are refused. Threads, pipes,
smooth outlines and gears (`Approx`) are parts of a recipe as lofts are.

A volume is told for a recipe in floating point only where two computations of it agree. One is that of the triangles. The other
is a formula where the recipe is a single thread, pipe, smooth outline or gear, and else a count of evenly spread points.

## Main definitions

* `LeanKernel.Loft.Built.shape`: the recipe as a solid with surfaces of any kind.
* `LeanKernel.Loft.Built.mesh`, `LeanKernel.Loft.Built.picture`, `LeanKernel.Loft.Built.step`.
* `LeanKernel.Loft.Built.faces`: its triangles with the names of the faces they are on.
* `LeanKernel.Loft.Built.approximateVolume`: its volume in floating point.

## Tags

loft, thread, pipe, boolean operation, mesh, picture, STEP, approximate volume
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

/-- The points of a sheet between which it stays within a small share of its size. -/
def looked (k : Net.Skin) : Array Pt :=
  (Array.range 33).flatMap fun i => (Array.range 33).map fun j => k.at_ (i.toFloat / 32) (j.toFloat / 32)

/-- A box about the recipe, or `none` where it may go on without end. -/
def room : Built → Option Room
  | .solid s => s.extent.map roomOf
  | .loft t f =>
    let l := (t.mesh 6).points.map f.frame.put
    -- The points of the skin between those looked at stay within a share of its size.
    some (grown (l.foldl Net.lower l[0]!, l.foldl Net.upper l[0]!) 0.02)
  | .approx t f _ => do
    let (l, _) ← (t.sheets f.frame).toOption
    let l := l.flatMap fun (_, k) => looked k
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

/-- The name `t` of a face of the feature `f`. -/
def nameIn (f t : String) : String := if f.isEmpty then t else s!"{f}.{t}"

/-- The sheets of the lofts, and of the shapes in floating point with the names of their faces, and
about how far a point is outside the recipe. -/
def parts : Built → Res (Array (Net.Skin × List String) × (Pt → Float))
  | .solid s => return (#[], awayOf s)
  | .loft t f =>
    let f := f.frame; let s := t.shape
    return (s.skins.map fun k => ({ at_ := fun u v => f.put (k.at_ u v), form := k.form.map f.put }, []), fun p => s.side (f.back p))
  | .approx t f name => do
    let (l, side, _) ← t.sheets f.frame
    return (l.map fun (n, k) => (k, [nameIn name n]), side)
  | .union a b => do let (x, f) ← a.parts; let (y, g) ← b.parts; return (x ++ y, fun p => min (f p) (g p))
  | .inter a b => do let (x, f) ← a.parts; let (y, g) ← b.parts; return (x ++ y, fun p => max (f p) (g p))
  | .diff a b => do let (x, f) ← a.parts; let (y, g) ← b.parts; return (x ++ y, fun p => max (f p) (-(g p)))
  | .refused why => throwThe Refusal why

/-- The surfaces of the solids in the recipe. -/
def sheets (all : Room) : Built → List (Surf × Room)
  | .solid s => s.sheets all
  | .loft .. | .approx .. | .refused _ => []
  | .union a b | .inter a b | .diff a b => a.sheets all ++ b.sheets all

/-- The surfaces of the solids in the recipe with the names of the faces on them. -/
def solidTags : Built → List (Surf × List String)
  | .solid s => s.surfTags
  | .loft .. | .approx .. | .refused _ => []
  | .union a b | .inter a b | .diff a b => a.solidTags ++ b.solidTags

/-- The recipe as a solid of `Net`, and the names of the faces on each of its sheets. -/
def named (b : Built) : Res (Net.Shape × Array (List String)) := do
  if let some why := b.no then throwThe Refusal why
  let (own, side) ← b.parts
  -- The sheets of one shape are its whole boundary, and need not be cut by each other.
  if let .approx t f _ := b then return (← t.shape f.frame, own.map (·.2))
  let some all := b.room | refuse .unsupported "the triangles of a recipe that goes on without end"
  let all := grown all
  -- A surface that two parts have in common is there once.
  let l := (b.sheets all).foldl (init := (#[] : Array (Surf × Room))) fun l (s, r) =>
    if r.1.x > r.2.x || r.1.y > r.2.y || r.1.z > r.2.z then l else
      match l.findIdx? fun x => (s.same x.1).isSome with
      | some i => l.modify i fun (t, q) => (t, join q r)
      | none => l.push (s, r)
  let tags := b.solidTags
  let more ← l.mapM fun (s, r) => return (← skins s r).map (·, s.tagsIn tags)
  let all := own ++ more.flatten
  return ({ skins := all.map (·.1), side }, all.map (·.2))

/-- The recipe as a solid of `Net`. -/
def shape (b : Built) : Res Net.Shape := return (← b.named).1

/-- Whether the surface `k` is seen to bound the solid: whether, at one of the points looked at, the solid is on one side of it only. -/
def bounds (side : Pt → Float) (size : Float) (k : Net.Skin) : Bool :=
  (List.range 40).any fun i => (List.range 40).any fun j =>
    let (u, v) := ((i.toFloat + 0.47) / 40, (j.toFloat + 0.53) / 40)
    let (p, n) := (k.at_ u v, (k.normal u v).unit.smul (size * Tol.corner))
    (side (p + n) < 0) != (side (p - n) < 0)

/-- What the triangles and the files of `b` are called in a refusal. -/
def what (b : Built) : String :=
  match b.approximations, b.lofts with
  | [], _ => "a loft with solids"
  | (t, _) :: _, _ => match b with
    | .approx .. => t.told
    | _ => s!"a part with {t.told} in it"

/-- The sentence for a recipe whose faces could not be worked out, for the reason `why`. -/
def unmade (b : Built) (why : String) : String :=
  if b.approximations.isEmpty then s!"the faces of {b.what}: {why}" else
    s!"the faces of {b.what} could not be worked out: no closed border was found around one of them. This happens where surfaces nearly touch, or meet \
      at a very small angle; a slightly different size or place often helps ({why})"

/-- What `f` makes of the recipe's solid and the names of its sheets. Where a tool is just as wide as the end of a loft, nothing is left of that end but its border, on which
no face can be found. So where `f` fails, it is tried once more without the surfaces that are not seen to bound the solid. If one of them was needed
after all, the faces do not close up. -/
def makingNamed {α : Type} (b : Built) (f : Net.Shape → Array (List String) → Except String α) : Res α := do
  let (s, names) ← b.named
  let why ← match f s names with
    | .ok x => return x
    | .error why => pure why
  let some r := b.room | refuse .undecided (b.unmade why)
  let left := (s.skins.zip names).filter fun (k, _) => bounds s.side (r.2 - r.1).len k
  if !left.isEmpty && left.size < s.skins.size then
    if let .ok x := f { s with skins := left.map (·.1) } (left.map (·.2)) then return x
  refuse .undecided (b.unmade why)

/-- What `f` makes of the recipe's solid (`makingNamed`). -/
def making {α : Type} (b : Built) (f : Net.Shape → Except String α) : Res α := b.makingNamed fun s _ => f s

/-- `b.faces fine` is the recipe in triangles that stay within about `fine` of its size from its surface, and for each of the
faces `Mesh.faces` its names, of which there are none where nothing named it. -/
def faces (b : Built) (fine : Float := 1 / 2000) : Res (Mesh × Array (List String)) := do
  b.makingNamed fun s names => do
    let m ← s.net >>= (·.mesh fine)
    if m.closed then return (m, m.faces.map fun (k, _) => names.getD k []) else throw "the triangles do not close up"

/-- `b.mesh fine` is the recipe in triangles that stay within about `fine` of its size from its surface. -/
def mesh (b : Built) (fine : Float := 1 / 2000) : Res Mesh := return (← b.faces fine).1

/-- A volume in floating point: `value`, and `check`, a second computation of it, which `how` tells of. The two are no further apart
than the share `within` of the value. That is no bound on the volume. -/
structure Volume where
  value : Float
  check : Float
  within : Rat
  how : String

/-- How many decimals the volume is told with: about four figures of it, or the whole number and one decimal. -/
def Volume.digits (v : Volume) : Nat := if v.value ≥ 100 then 1 else if v.value ≥ 1 then 3 else Approx.digits v.value + 2

/-- The volume in a sentence, with the word approximate. -/
def Volume.told (v : Volume) : String :=
  let said := fun (x : Float) => Iv.decimalOf (floatRat x) v.digits
  s!"approximate volume {said v.value} ({v.how} {said v.check}; they agree within {Iv.decimalOf (v.within * 100) 1} %)"

/-- How much of the box of the recipe is inside it, from a count of `2 ^ 18` evenly spread points, as a volume. -/
def counted (b : Built) : Res Float := do
  let (_, side) ← b.parts
  let some (lo, hi) := b.room | refuse .unsupported "the volume of a recipe that goes on without end"
  let d := hi - lo
  -- The three shares of the sequence are the powers of the inverse of the number with x⁴ = x + 1.
  let g : Float := 1.2207440846057596
  let (a, b, c) := (1 / g, 1 / (g * g), 1 / (g * g * g))
  let share := fun (x : Float) => x - x.floor
  let each := 4096
  let counts := ((Array.range 64).map fun k => Task.spawn fun _ => Id.run do
    let mut n := 0
    for i in [k * each:(k + 1) * each] do
      let i := i.toFloat + 1
      if side (lo + ⟨d.x * share (0.5 + a * i), d.y * share (0.5 + b * i), d.z * share (0.5 + c * i)⟩) < 0 then n := n + 1
    return n).map Task.get
  return d.x * d.y * d.z * (counts.foldl (· + ·) 0).toFloat / (64 * each).toFloat

/-- The approximate volume of the recipe, with finer triangles where the first ones are too coarse to agree. It is refused where two computations of it do not agree: within half a percent of a formula, or
within one percent of a count of points. -/
def approximateVolume (b : Built) : Res Volume := do
  let other ← match b with
    | .approx t .. => t.formula
    | _ => b.counted
  let mut last := 0.0
  for fine in ([1 / 8000, 1 / 40000] : List Float) do
    let m := (← b.mesh fine).volume
    last := m
    let (value, check, within, how) := match b with
      | .approx .. => (other, m, mkRat 1 200, "the triangles give")
      | _ => (m, other, mkRat 1 100, "a count of points gives")
    if value > 0 && (value - check).abs ≤ Rat.float within * value then return { value, check, within, how }
  refuse .undecided s!"the volume of {b.what}: two approximate computations of it do not agree, {Iv.decimalOf (floatRat other) 4} and {Iv.decimalOf (floatRat last) 4}"

/-- A picture of the recipe along `way` (`Net.Mesh.picture`). -/
def picture (b : Built) (way : P3) (size : Nat) (lines : Bool := true) : Res ByteArray := do (← b.mesh).picture way size lines

/-- The recipe as a STEP file. -/
def step (b : Built) (name : String) : Res String := b.making (·.step name)

end Built
end LeanKernel.Loft
