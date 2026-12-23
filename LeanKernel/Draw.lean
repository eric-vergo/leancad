import LeanKernel.Ops
import LeanKernel.Trace

/-!
# Pictures of solids

In this file we draw a solid as a picture: an orthographic view, with one line of sight per pixel.

Along such a line each surface is inside or outside between consecutive roots of its polynomial there. A recipe is
inside on intervals that the recipe itself builds from its surfaces' intervals. What is seen is the first point where
one of these intervals starts. No boundary is computed and no mesh is made. It is all in floating point, which is fine
for a picture.

## Main definitions

* `LeanKernel.Draw.Spans`: the parts of a line inside something.
* `LeanKernel.Draw.Sight.spans`: the parts of a line inside a recipe.
* `LeanKernel.Draw.png`: a PNG file.
* `LeanKernel.Solid.picture`: a picture of a solid.

## Tags

picture, ray casting, orthographic view, PNG
-/

namespace LeanKernel
open scoped FloatConst

namespace Draw

/-- A point on a line of sight where it enters or leaves, together with the surface there, if any. -/
abbrev End := Float × Option Held
/-- The parts of a line inside something, as disjoint intervals in order. -/
abbrev Spans := List (End × End)

def far : Float := 1 / 0
def all : Spans := [((-far, none), (far, none))]

/-- `both l m` is the intersection of `l` and `m`, where the line is in neither list's complement. -/
partial def both : Spans → Spans → Spans
  | (a, b) :: l, (c, d) :: m =>
    let lo := if a.1 < c.1 then c else a
    let (hi, rest) := if b.1 < d.1 then (b, both l ((c, d) :: m)) else (d, both ((a, b) :: l) m)
    if lo.1 < hi.1 then (lo, hi) :: rest else rest
  | _, _ => []

def out (l : Spans) : Spans :=
  let rec go (from_ : End) : Spans → Spans
    | (a, b) :: l => if from_.1 < a.1 then (from_, a) :: go b l else go b l
    | [] => if from_.1 < far then [(from_, (far, none))] else []
  go (-far, none) l

/-- `under s c b a` is where `c + b t + a t²` is no more than zero. -/
def under (s : Held) (c b a : Float) : Spans :=
  let at_ := fun (t : Float) => (t, some s)
  if a == 0 then
    if b == 0 then if c ≤ 0 then all else []
    else if b > 0 then [((-far, none), at_ (-c / b))] else [(at_ (-c / b), (far, none))]
  else
    let disc := b * b - 4 * a * c
    if disc ≤ 0 then if a > 0 then [] else all else
      -- We compute the roots this way so that neither is a difference of two nearly equal numbers.
      let q := -(b + (if b < 0 then -1 else 1) * disc.sqrt) / 2
      let (x, y) := (q / a, c / q)
      let (x, y) := if x < y then (x, y) else (y, x)
      if a > 0 then [(at_ x, at_ y)] else [((-far, none), at_ x), (at_ y, (far, none))]

/-- The part of the picture that a box covers, given by its centre there and its half-extents across and up. -/
structure Frame where
  x : Float
  y : Float
  wide : Float
  high : Float

def Frame.of (right up : F3) (b : Box) : Frame :=
  let at_ := fun (p : Rat × Rat × Rat) => (⟨Rat.float p.1, Rat.float p.2.1, Rat.float p.2.2⟩ : F3)
  let half := (at_ b.hi - at_ b.lo).smul 0.5
  let middle := at_ b.lo + half
  let reach := fun (v : F3) => half.x * v.x.abs + half.y * v.y.abs + half.z * v.z.abs
  ⟨middle.dot right, middle.dot up, reach right, reach up⟩

/-- A recipe with its surfaces' coefficients as floats, computed once for all lines, together with the part of the
picture that each primitive covers. -/
inductive Sight where
  | prim (l : List (Surf × Held × Bool)) (frame : Option Frame)
  | union (a b : Sight)
  | inter (a b : Sight)
  | diff (a b : Sight)

def Sight.of (right up : F3) : Solid → Res Sight
  | .prim l b => .ok (.prim (l.map fun (s, flip) => (s, s.held, flip)) (b.map (Frame.of right up)))
  | .union a b => do return .union (← of right up a) (← of right up b)
  | .inter a b => do return .inter (← of right up a) (← of right up b)
  | .diff a b => do return .diff (← of right up a) (← of right up b)
  | .refused why => .error why
  | .note _ s => of right up s

/-- A polynomial in the parameter along a line, with its coefficients from the constant term up. -/
structure Along where
  c : Array Float

instance : Arith Along where
  add a b := ⟨(Array.range (max a.c.size b.c.size)).map fun i => a.c.getD i 0 + b.c.getD i 0⟩
  sub a b := ⟨(Array.range (max a.c.size b.c.size)).map fun i => a.c.getD i 0 - b.c.getD i 0⟩
  mul a b := ⟨(Array.range (a.c.size + b.c.size - 1)).map fun i =>
    (List.range (i + 1)).foldl (fun (acc : Float) j => acc + a.c.getD j 0 * b.c.getD (i - j) 0) 0⟩
  of x := ⟨#[Surd.float x]⟩

/-- `within s h p d` is where the line `p + t d` is inside the surface `s`. Where the surface is of degree two, we find
this from its quadratic. Otherwise its roots split the line, complex roots included at the point where they come
nearest to it. We classify each interval at its midpoint, so that one split too many does no harm. -/
def within (s : Surf) (h : Held) (p d : F3) : Spans :=
  let square := fun (_ : Unit) =>
    let j := h.poly (α := JetF) (fun c => ⟨c, 0, 0⟩) (alongF p d ⟨0, 0, 0⟩)
    under h j.c0 j.c1 j.c2
  match s with
  | .torus .. | .husk .. | .plate .. | .eave .. | .bead .. | .spun .. | .lathe .. | .wall .. =>
    let f : Along := h.poly (fun c => ⟨#[c]⟩) ⟨⟨#[p.x, d.x]⟩, ⟨#[p.y, d.y]⟩, ⟨#[p.z, d.z]⟩⟩
    let ts := ((allRoots (f.c.map (·, 0))).map (·.1)).qsort (· < ·) |>.toList
    let side := fun (t : Float) => s.side (F3.exact (p + d.smul t)) ≤ 0
    let ends := ts.map fun t => ((t, some h) : End)
    let mids := match ts.head?, ts.getLast? with
      | some a, some b => [a - 1] ++ (ts.zip (ts.drop 1)).map (fun (a, b) => (a + b) / 2) ++ [b + 1]
      | _, _ => [0]
    ((((-far, none) :: ends).zip (ends ++ [(far, none)])).zip mids).foldr (init := []) fun (span, m) (acc : Spans) =>
      if !side m then acc else match acc with
        | (a, b) :: rest => if a.1 == span.2.1 then (span.1, b) :: rest else span :: acc
        | [] => [span]
  -- For a cone we take the nappe that opens in the direction of its axis.
  | .cone c a _ => both (square ()) (under h (-((p - P3.float c).dot (P3.float a))) (-(d.dot (P3.float a))) 0)
  | _ => square ()

/-- `s.narrowed w` is the part of the recipe `s` that may be visible in the region `w` of the picture, if any. -/
def Sight.narrowed (w : Frame) : Sight → Option Sight
  | s@(.prim _ frame) =>
    if frame.any fun f => (w.x - f.x).abs > w.wide + f.wide || (w.y - f.y).abs > w.high + f.high then none else some s
  | .union a b => match a.narrowed w, b.narrowed w with
    | some a, some b => some (.union a b)
    | a, b => a <|> b
  | .inter a b => do return .inter (← a.narrowed w) (← b.narrowed w)
  | .diff a b => do
    let a ← a.narrowed w
    return match b.narrowed w with
      | some b => .diff a b
      | none => a

/-- `s.spans p d` is where the line `p + t d` is inside the recipe `s`. -/
def Sight.spans (p d : F3) : Sight → Spans
  | .prim l _ => l.foldl (fun acc (s, h, flip) => if acc.isEmpty then acc else
      both acc (let w := within s h p d; if flip then out w else w)) all
  | .union a b => out (both (out (a.spans p d)) (out (b.spans p d)))
  | .inter a b => let l := a.spans p d; if l.isEmpty then l else both l (b.spans p d)
  | .diff a b => let l := a.spans p d; if l.isEmpty then l else both l (out (b.spans p d))

/-- `across none_ frame one s i n acc` applies `one` to each of `n` pixels of a row from `i` on, with the part of the
recipe that may be visible there. It works by bisection, so that whatever is far away is skipped for many pixels at
once. -/
partial def across {α : Type} (none_ : α) (frame : Nat → Nat → Frame) (one : Nat → Sight → α) (s : Sight) (i n : Nat) (acc : Array α) : Array α :=
  match s.narrowed (frame i n) with
  | none => acc ++ Array.replicate n none_
  | some s => if n ≤ 1 then acc.push (one i s) else across none_ frame one s (i + n / 2) (n - n / 2) (across none_ frame one s i (n / 2) acc)

/-! ### A picture as a file -/

def crcTable : Array UInt32 := (Array.range 256).map fun n =>
  (List.range 8).foldl (fun (c : UInt32) _ => if c &&& 1 == 1 then (0xEDB88320 : UInt32) ^^^ (c >>> 1) else c >>> 1) n.toUInt32
def crc (b : ByteArray) : UInt32 :=
  b.foldl (fun (c : UInt32) x => crcTable[((c ^^^ x.toUInt32) &&& 255).toNat]! ^^^ (c >>> 8)) (0xFFFFFFFF : UInt32) ^^^ (0xFFFFFFFF : UInt32)
def adler (b : ByteArray) : UInt32 :=
  let (x, y) := b.foldl (fun ((x, y) : UInt32 × UInt32) c => let x := (x + c.toUInt32) % 65521; (x, (y + x) % 65521)) (1, 0)
  (y <<< 16) ||| x
def four (n : UInt32) : ByteArray := ⟨#[(n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]⟩

/-- `png width height colours at_` is a PNG with one byte per pixel. Each byte is an
index into the palette `colours`, and the palette's first entry is transparent. -/
def png (width height : Nat) (colours : Array (UInt8 × UInt8 × UInt8)) (at_ : ByteArray) : ByteArray :=
  let part := fun (name : String) (data : ByteArray) => four data.size.toUInt32 ++ (name.toUTF8 ++ data) ++ four (crc (name.toUTF8 ++ data))
  let rows := (List.range height).foldl (fun acc y => (acc.push 0) ++ at_.extract (y * width) ((y + 1) * width)) ByteArray.empty
  -- We store the data uncompressed, in blocks of at most 65535 bytes, the most that one block holds.
  let n := (rows.size + 65534) / 65535
  let blocks := (List.range n).foldl (init := (⟨#[0x78, 0x01]⟩ : ByteArray)) fun acc i =>
    let b := rows.extract (i * 65535) ((i + 1) * 65535)
    let k := b.size.toUInt16
    acc ++ ⟨#[if i + 1 = n then 1 else 0, k.toUInt8, (k >>> 8).toUInt8, (~~~k).toUInt8, ((~~~k) >>> 8).toUInt8]⟩ ++ b
  ⟨#[137, 80, 78, 71, 13, 10, 26, 10]⟩ ++ part "IHDR" (four width.toUInt32 ++ four height.toUInt32 ++ ⟨#[8, 3, 0, 0, 0]⟩)
    ++ part "PLTE" ⟨colours.flatMap fun (r, g, b) => #[r, g, b]⟩ ++ part "tRNS" ⟨#[0]⟩ ++ part "IDAT" (blocks ++ four (adler rows)) ++ part "IEND" .empty

end Draw

/-- `s.picture way size` is the solid `s` viewed orthographically along `way`, with `z` up, as a PNG of `size` pixels
each way. Its planar faces are blue and its curved ones gold, each lighter the more it faces the light and the nearer
it is. It also returns the approximate volume of `s`, from how much of the lines of sight lies inside it. A recipe that
`Brep.make` refuses for what it is, one with a part refused or not proper (`Solid.no`), or one not shown to have an end
(`Solid.bounded`), is refused with the same reason (`Brep.checked`). -/
def Solid.picture (s : Solid) (way : P3) (size : Nat) : Res (ByteArray × Float) := Res.during "picture" do
  Brep.checked s
  let some box := s.extent | refuse .unsupported "a solid that tells no box is not drawn"
  let d := F3.unit (P3.float way)
  if (way.cross (vec 0 0 1)).isZero then refuse .unsupported "a picture from straight above"
  let right := F3.unit (d.cross ⟨0, 0, 1⟩)
  let up := right.cross d
  let sight ← Draw.Sight.of right up s
  let frame := Draw.Frame.of right up box
  -- This is the same along the view direction: how far away the box's centre is, and its half-depth about that.
  let depth := Draw.Frame.of d up box
  let wide := max frame.wide frame.high
  let light := F3.unit (up.smul 2 - d.smul 2 - right)
  let step := 2 * wide / size.real
  -- Each pixel takes four lines. For each line that hits the solid we record the shade and whether the surface is
  -- curved, and for every line we record how much of it is inside.
  let rows := (Array.range size).map fun j => Task.spawn fun _ => Draw.across ((0 : UInt8), (0 : Float))
      (fun i n => ⟨frame.x + (i.real + n.real / 2) * step - wide, frame.y + wide - (j.real + 0.5) * step, n.real * step / 2, step / 2⟩)
      (s := sight) (i := 0) (n := size) (acc := #[]) fun i sight => Id.run do
    let mut seen : List (Float × Bool) := []
    let mut inside : Float := 0
    for (x, y) in ([(0.25, 0.25), (0.75, 0.25), (0.25, 0.75), (0.75, 0.75)] : List (Float × Float)) do
      let x := frame.x + (i.real + x) * step - wide
      let y := frame.y + wide - (j.real + y) * step
      let p := right.smul x + up.smul y + d.smul depth.x
      let l := sight.spans p d
      inside := l.foldl (fun acc (a, b) => acc + (b.1 - a.1)) inside
      if let ((t, some h), _) :: _ := l then
        let g := h.grad (p + d.smul t)
        let n := F3.unit (if g.dot d > 0 then g.smul (-1) else g)
        seen := ((0.2 + 0.8 * max 0 (n.dot light)) * (0.75 - 0.25 * t / depth.wide), !(h matches .flat ..)) :: seen
    let curved := (seen.filter (·.2)).length * 2 > seen.length
    let shade := (seen.foldl (fun (acc : Float) x => acc + x.1) 0) / (max 1 seen.length.real)
    let place : UInt8 := if seen.length < 2 then 0 else (if curved then 128 else 1) + (126 * min 1 (max 0 shade)).toUInt8
    return (place, inside * step * step / 4)
  let rows := rows.map (·.get)
  let mix := fun (a b : Float × Float × Float) (t : Float) =>
    ((a.1 + (b.1 - a.1) * t).toUInt8, (a.2.1 + (b.2.1 - a.2.1) * t).toUInt8, (a.2.2 + (b.2.2 - a.2.2) * t).toUInt8)
  let ramp := fun (a b : Float × Float × Float) => (Array.range 127).map fun i => mix a b (i.real / 126)
  let colours := #[(0, 0, 0)] ++ ramp (8, 14, 40) (170, 215, 255) ++ ramp (50, 20, 0) (255, 205, 90)
  return (Draw.png size size colours ⟨rows.flatMap (·.map (·.1))⟩, rows.foldl (fun acc r => r.foldl (fun acc x => acc + x.2) acc) 0)

end LeanKernel
