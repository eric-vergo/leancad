import LeanKernel.Own
import LeanKernel.TightPoly
import Std.Data.HashMap

/-!
# Boundary representation

In this file we convert a recipe into its boundary: faces on surfaces, each bounded by edges that lie on its surface.

We split every intersection curve of two surfaces where a third surface meets it. No surface changes sign along a
segment between two splits, so one point of the segment classifies all of it. On each surface that contains the
point, the boundary lies to its left, to its right, on both sides or on neither, and the segment is an edge where the
two sides differ. This is the one decision per segment of `cadrs/lean/BRep/Trim.lean`. The sides are decided at a
point an arbitrarily small step off the edge, from the signs of exact jets.

## Main definitions

* `Use`: how an edge bounds a face.
* `Edge`: a segment of an intersection curve, with the faces it bounds.
* `Brep`: a boundary, given by its surfaces, its edges and its faces with no edges.
* `Brep.narrowed`: the curves of the pairs of surfaces, each only where both surfaces of its pair may bound the solid.
* `Brep.shared`: the curves of all pairs of surfaces, one that three or more surfaces have in common only once.
* `Brep.assemble`: the boundary of a recipe over a table of surfaces, from the curves of each pair of them.
* `Brep.scaledBack`: a boundary built at another size, at the size of its solid.
* `Brep.make`: the boundary of a recipe, or the reason it is refused.
* `Brep.makeUnbounded`: the boundary of a part the kernel builds, without the test that it has an end.
* `Brep.Memo`: what `curvesOf` gave for pairs of surfaces with their regions, kept from one boundary to the next.
* `Brep.makeWith`: the boundary of a recipe, as `Brep.make` gives it, with the curves found in a memo where it holds
  them.
* `Brep.closed`: whether every edge has as many faces on one side as on the other.

## Tags

B-rep, boundary, face, edge, vertex, intersection curve, jet
-/

namespace LeanKernel

open scoped Quick

/-- A `Use` records how an edge bounds a face. It gives the face's surface `surf`, whether the face points out of
that surface (`out`), and whether the edge runs in the curve's direction with the face on its left, seen from outside
(`fwd`). -/
structure Use where
  surf : Nat
  out : Bool
  fwd : Bool
deriving BEq, Repr, Inhabited

/-- Equality of the three fields decides equality of the uses, with no step along an equation
(`Quick.ratEq`). -/
instance : DecidableEq Use := fun a b =>
  decidable_of_iff (a.surf = b.surf ∧ a.out = b.out ∧ a.fwd = b.fwd) (by cases a; cases b; simp)

/-- An `Edge` is a segment of a curve between two points, or the whole circle when there are no end points. -/
structure Edge where
  curve : Curve
  ends : Option (Curve.At × Curve.At)
  uses : List Use
  /-- The positions of the edge's ends when these are known only approximately. They are the vertices the edge
  shares with other edges. -/
  tips : Option (P3 × P3) := none
deriving Repr, Inhabited

structure Brep where
  surfs : List Surf
  edges : List Edge
  /-- The whole surfaces that are faces with no edges, such as spheres and tori. -/
  whole : List (Nat × Bool)
  /-- How the boundary was found from the recipe. It is `approximate` where floating point decided any part of it: where
  a curve was traced, whether or not any of it became an edge, where a vertex that no root gives was placed at a nearby
  rational off one of its surfaces, and where vertices were moved to others by their distance (`settled`,
  `Edge.tips`). As `make` gives it, it is no more exact than the mark of any note in the recipe (`Solid.exactness`).
  It does not cover how the numbers of the recipe were found where no note says so, as by `degrees`. -/
  exactness : Exactness
deriving Repr, Inhabited

/-- `insertBy lt x l` inserts `x` into the list `l`, sorted by the exact comparison `lt`, keeping equal elements
only once. -/
def insertBy {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: rest => if lt x y then x :: y :: rest else if lt y x then y :: insertBy lt x rest else y :: rest

def sortBy {α : Type} (lt : α → α → Bool) (l : List α) : List α := l.foldr (insertBy lt) []

/-- `turnLt a b` is whether the angle `a` comes before the angle `b`, going from $0$ up to a full turn. Angles are
given as pairs $(\cos θ, \sin θ)$. -/
def turnLt (a b : Surd × Surd) : Bool :=
  let half := fun (a : Surd × Surd) =>
    let s := a.2.sign
    if s > 0 || s = 0 && a.1.sign > 0 then 0 else 1
  let x := half a; let y := half b
  if x ≠ y then x < y else (a.1 * b.2 - a.2 * b.1).sign > 0

/-- `turnLt? a b` is the comparison `turnLt` on interval enclosures of the angles. It is `none` where the
enclosures do not decide it. -/
def turnLt? (a b : Iv × Iv) : Option Bool := do
  let sign := fun (x : Iv) => if x.lo > 0 then some true else if x.hi < 0 then some false else none
  let x ← sign a.2; let y ← sign b.2
  if x ≠ y then return x else sign (a.1 * b.2 - a.2 * b.1)

/-- `spots n` is a list of rational points on the unit circle, free of `√`, with `n` points in each of the eight
octants. -/
def spots (n : Nat) : List (Surd × Surd) :=
  ((List.range n).map fun k =>
    let t : Rat := mkRat ((2 * k + 1 : Nat) : Int) (2 * n)
    let d := 1 + t * t
    let c := (1 - t * t) / d
    let s := 2 * t / d
    [(c, s), (s, c), (-c, s), (-s, c), (c, -s), (s, -c), (-c, -s), (-s, -c)]).flatten.map
      fun (c, s) => (Surd.ofRat c, Surd.ofRat s)

/-- `between a b` is a direction strictly between the angles `a` and `b`, going counter-clockwise from `a` to
`b`. -/
def between (a b : Surd × Surd) : Option (Surd × Surd) :=
  let to := turnFrom a b
  let whole := to.2.isZero && to.1.sign > 0
  let about := fun (a : Surd × Surd) => (Iv.ofSurd a.1, Iv.ofSurd a.2)
  let near := about a; let stop := about to
  let inside := fun (m : Surd × Surd) =>
    let x := turnFrom near (about m)
    (!x.2.hasZero || turnLt (1, 0) (turnFrom a m)) && (whole || (turnLt? x stop).getD (turnLt (turnFrom a m) to))
  -- This is a direction roughly half way, for a span of less than half a turn.
  let half : Option (Surd × Surd) := if to.2.sign ≤ 0 then none else
    let x := near.1 + Iv.ofSurd b.1; let y := near.2 + Iv.ofSurd b.2
    let len := Iv.sqrtHi ((x * x + y * y).hi)
    let at_ := fun (x y : Rat) =>
      let t := y / (len + x)
      let t := mkRat (t * (10 ^ 30 : Nat)).floor (10 ^ 30)
      let d := 1 + t * t
      ((1 - t * t) / d, 2 * t / d)
    let (c, s) := if x.lo ≥ 0 then at_ x.lo y.lo else let (c, s) := at_ (-x.lo) (-y.lo); (-c, -s)
    let m := (Surd.ofRat c, Surd.ofRat s)
    if inside m then some m else none
  if half.isSome && !((spots 1 ++ spots 2 ++ spots 4).any inside) then half else
  [1, 2, 4, 16, 64, 1024].findSome? fun n => (spots n).find? inside

/-- `amid a b` is a number strictly between `a` and `b`, near their midpoint. It has only as many digits as it takes
to separate it from both, so that computations there stay as short as possible. -/
def amid (a b : Surd) : Surd :=
  let m := (a + b) * Surd.ofRat (1 / 2)
  -- We round to a grid whose step is at most a quarter of the gap between them.
  let wide := (Iv.ofSurd (b - a)).lo
  let k : Nat := if 0 < wide then (1 / wide).ceil.toNat.log2 + 3 else 0
  let q := Surd.ofRat (mkRat ((Iv.ofSurd m).lo * (2 ^ k : Nat)).floor (2 ^ k))
  if Surd.lt a q && Surd.lt q b then q else m

namespace Brep

/-- A `Room` is a `Place` with its planes converted to interval enclosures once, for testing against many boxes. -/
structure Room where
  box : Option Box
  planes : List (V3 Iv × Iv)

def Room.of (a : Place) : Room := ⟨a.box, a.planes.map fun (n, d) => (V3.of n, Iv.ofSurd d)⟩
/-- `a.meets b` is whether the box `b` may overlap the room `a`. -/
def Room.meets (a : Room) (b : Box) : Bool :=
  (a.box.all fun x => (b.meet x).isSome) && !a.planes.any fun (n, d) => (n.dot b.ivs - d).lo > 0

/-- `pieces g reach` covers the curve `g` by short segments, given by their bounding boxes. A line is covered only as
far as the places `reach` extend, if they have boxes, and a closed curve all the way round. The number of segments
affects only how much is found to be out of the way, and nothing about the solid. It is `none` for a traced curve. -/
def pieces (g : Curve) (reach : List Place) : Option (List Box) :=
  let n := 16
  -- The corners are rounded outward to few digits, since many polynomials are evaluated over each segment.
  let box := fun (x y z : Iv) => (⟨(Iv.down x.lo 24, Iv.down y.lo 24, Iv.down z.lo 24), (Iv.up x.hi 24, Iv.up y.hi 24, Iv.up z.hi 24)⟩ : Box)
  -- We merge overlapping spans into one, since many places may share a stretch.
  let merged := fun (spans : List Iv) =>
    (sortBy (fun (s t : Iv) => s.lo < t.lo || s.lo = t.lo && s.hi < t.hi) spans).foldl (init := ([] : List Iv)) fun l t => match l with
      | s :: l => if t.lo ≤ s.hi then ⟨s.lo, max s.hi t.hi⟩ :: l else t :: s :: l
      | [] => [t]
  let parts := fun (n : Nat) (t : Iv) => (List.range n).map fun (i : Nat) =>
    let at_ := fun (i : Nat) => t.lo + (t.hi - t.lo) * mkRat i n
    (⟨at_ i, at_ (i + 1)⟩ : Iv)
  match g, g.frame? with
  | .line p v, _ => do
    let boxes ← reach.mapM (·.box)
    let (p, v) := ((V3.of p : V3 Iv), (V3.of v : V3 Iv))
    let spans := boxes.filterMap fun b =>
      let b := b.ivs
      let spans := [(p.x, v.x, b.x), (p.y, v.y, b.y), (p.z, v.z, b.z)].filterMap fun (p, v, b) =>
        if v.hasZero then none else some ((b - p) * ⟨1 / v.hi, 1 / v.lo⟩)
      match spans with
      | [] => none
      | t :: more =>
        let t := more.foldl (fun (s t : Iv) => ⟨max s.lo t.lo, min s.hi t.hi⟩) t
        if t.hi < t.lo then none else some t
    return (merged spans).flatMap fun t => (parts n t).map fun t => box (p.x + v.x * t) (p.y + v.y * t) (p.z + v.z * t)
  | .bow c u w back, _ => do
    let boxes ← reach.mapM (·.box)
    -- These are the coordinates along `u` and along `w` of a point in its plane, measured from `c`. They are `t`,
    -- and `t²` or `t⁻¹`.
    let m := u.cross w
    let along := fun (u w : P3) => let n := m.cross w; ((V3.of (n.smul (n.dot u).inv) : V3 Iv), Iv.ofSurd (n.dot c / n.dot u))
    let (a, b) := (along u w, along w u)
    let (c, u, w) := ((V3.of c : V3 Iv), (V3.of u : V3 Iv), (V3.of w : V3 Iv))
    let at_ := fun (t s : Iv) => box (c.x + u.x * t + w.x * s) (c.y + u.y * t + w.y * s) (c.z + u.z * t + w.z * s)
    let over := fun (t : Iv) => (⟨1 / t.hi, 1 / t.lo⟩ : Iv)
    let spans := boxes.filterMap fun x =>
      let (t, s) := (a.1.dot x.ivs - a.2, b.1.dot x.ivs - b.2)
      if !back then (if s.hi < 0 then none else some t) else
        if t.hi ≤ 0 || s.hi ≤ 0 then none else
          let t : Iv := ⟨max t.lo (1 / s.hi), if s.lo > 0 then min t.hi (1 / s.lo) else t.hi⟩
          if t.hi < t.lo then none else some t
    -- Below 1, where its vertex is, the branch runs along the other asymptote, so we split it in even steps of
    -- `t⁻¹`.
    return (merged spans).flatMap fun t =>
      if !back then (parts n t).map fun t =>
        let s := t * t
        at_ t ⟨if t.hasZero then 0 else max 0 s.lo, s.hi⟩
      else (if t.lo < 1 then (parts n (over ⟨t.lo, min t.hi 1⟩)).map fun s => at_ (over s) s else []) ++
        (if t.hi > 1 then (parts n ⟨max t.lo 1, t.hi⟩).map fun t => at_ t (over t) else [])
  | .crossed _ _ a, _ =>
    -- For each step about the axis, as for a closed curve, and on each root, we bound the offset from the mean by the
    -- radicand.
    let of : Surd → Iv := Iv.ofSurd
    let (m0, mx, my, xx, yy, xy) := a.mean
    some <| (List.range n).flatMap fun (i : Nat) =>
      let t : Iv := ⟨mkRat (2 * i : Nat) n - 1, mkRat (2 * i + 2 : Nat) n - 1⟩
      let far := max (t.lo * t.lo) (t.hi * t.hi)
      let close := if t.hasZero then 0 else min (t.lo * t.lo) (t.hi * t.hi)
      let cos : Iv := ⟨(1 - far) / (1 + far), (1 - close) / (1 + close)⟩
      let sin : Iv := ⟨2 * t.lo / (1 + t.lo * t.lo), 2 * t.hi / (1 + t.hi * t.hi)⟩
      [(cos, sin), (-cos, -sin)].flatMap fun (x, y) =>
        let m := of m0 + of mx * x + of my * y + of xx * x * x + of yy * y * y + of xy * x * y
        let roots : List Iv := match a.root with
          | none => [⟨0, 0⟩]
          | some (p, q, r) =>
            let d := of p * x * x + of q * x + of r
            if d.hi < 0 then [] else let w := Iv.sqrtHi d.hi; let v := if d.lo > 0 then Iv.sqrtLo d.lo else 0; [⟨v, w⟩, ⟨-w, -v⟩]
        roots.map fun w =>
          let z := m + w
          let v : V3 Iv := V3.of a.c + match a.flare with
            | none => (V3.of a.e).smul x + (V3.of a.f).smul y + (V3.of a.k).smul z
            | some h => ((V3.of a.e).smul x + (V3.of a.f).smul y + (V3.of a.k).smul (of h)).smul z
          box v.x v.y v.z
  | .tubed _ _ a, _ =>
    -- For each step round the tube, as for a closed curve, the radicand bounds the offset on each root.
    some <| (List.range n).flatMap fun (i : Nat) =>
      let t : Iv := ⟨mkRat (2 * i : Nat) n - 1, mkRat (2 * i + 2 : Nat) n - 1⟩
      let far := max (t.lo * t.lo) (t.hi * t.hi)
      let close := if t.hasZero then 0 else min (t.lo * t.lo) (t.hi * t.hi)
      let cos : Iv := ⟨(1 - far) / (1 + far), (1 - close) / (1 + close)⟩
      let sin : Iv := ⟨2 * t.lo / (1 + t.lo * t.lo), 2 * t.hi / (1 + t.hi * t.hi)⟩
      [(cos, sin), (-cos, -sin)].flatMap fun (x, y) => a.boxesAt x y
  | _, some (c, u, w) =>
    let (c, u, w) := ((V3.of c : V3 Iv), (V3.of u : V3 Iv), (V3.of w : V3 Iv))
    some <| (List.range n).flatMap fun (i : Nat) =>
      -- We parametrise half a turn by `t`, the tangent of the half angle, from -1 to 1. The cosine falls as `t`
      -- moves away from zero, and the sine increases with `t` throughout.
      let t : Iv := ⟨mkRat (2 * i : Nat) n - 1, mkRat (2 * i + 2 : Nat) n - 1⟩
      let far := max (t.lo * t.lo) (t.hi * t.hi)
      let close := if t.hasZero then 0 else min (t.lo * t.lo) (t.hi * t.hi)
      let cos : Iv := ⟨(1 - far) / (1 + far), (1 - close) / (1 + close)⟩
      let sin : Iv := ⟨2 * t.lo / (1 + t.lo * t.lo), 2 * t.hi / (1 + t.hi * t.hi)⟩
      [(cos, sin), (-cos, -sin)].map fun (x, y) =>
        box (c.x + u.x * x + w.x * y) (c.y + u.y * x + w.y * y) (c.z + u.z * x + w.z * y)
  | .cube c v w b, _ => do
    -- The square `t²` is the coordinate along `v` of a point in its plane.
    let boxes ← reach.mapM (·.box)
    let m := (v.cross w).cross w
    let m := m.smul (m.dot v).inv
    let (along, off) := ((V3.of m : V3 Iv), Iv.ofSurd (m.dot c))
    let spans := boxes.filterMap fun x =>
      let s := along.dot x.ivs - off
      if s.hi < 0 then none else some (⟨-Iv.sqrtHi s.hi, Iv.sqrtHi s.hi⟩ : Iv)
    let (c, v, w, b) := ((V3.of c : V3 Iv), (V3.of v : V3 Iv), (V3.of w : V3 Iv), Iv.ofSurd b)
    return (merged spans).flatMap fun t => (parts n t).map fun t =>
      let s := t * t
      let s : Iv := ⟨if t.hasZero then 0 else max 0 s.lo, s.hi⟩
      let z := t * (s + b)
      box (c.x + v.x * s + w.x * z) (c.y + v.y * s + w.y * z) (c.z + v.z * s + w.z * z)
  | _, none => none

/-- `tell within r` evaluates the rule `r` from as few surface sides as decide it. Each side is queried with
`within` only where the earlier ones leave the result open. -/
def tell (within : Nat → Option Bool) : Rule → Option Bool
  | .lit i flip => (within i).map fun (x : Bool) => x != flip
  | .all l => all l
  | .or a b => match tell within a with
    | some true => some true
    | x => match tell within b with
      | some true => some true
      | some false => x
      | none => none
  | .and a b => match tell within a with
    | some false => some false
    | x => match tell within b with
      | some false => some false
      | some true => x
      | none => none
  | .but a b => match tell within a with
    | some false => some false
    | x => match tell within b with
      | some true => some false
      | some false => x
      | none => none
where
  all : List (Nat × Bool) → Option Bool
    | [] => some true
    | (i, flip) :: rest => match within i with
      | some x => if x != flip then all rest else some false
      | none => match all rest with
        | some false => some false
        | _ => none

/-- `settle rule within n` evaluates `rule` where the sides of some of the `n` surfaces are undecided. It returns a
result only if every choice of those sides agrees. -/
def settle (rule : Rule) (within : Nat → Option Bool) (n : Nat) : Option Bool :=
  (tell within rule).orElse fun _ =>
  let unknown := (List.range n).filter fun i => (within i).isNone
  let rec go : List Nat → (Nat → Bool) → Option Bool
    | [], f => some (rule.eval f)
    | i :: rest, f =>
      match go rest (fun j => if j = i then true else f j),
        go rest (fun j => if j = i then false else f j) with
      | some a, some b => if a = b then some a else none
      | _, _ => none
  if unknown.length > 6 then none else go unknown fun i => (within i).getD false

/-- `idle rule within n i` is whether `rule` is shown to give the same result on either side of surface `i`,
whatever sides are taken for the undecided surfaces. -/
def idle (rule : Rule) (within : Nat → Option Bool) (n i : Nat) : Bool :=
  if (within i).isSome then true else
    let unknown := (List.range n).filter fun j => j ≠ i && (within j).isNone
    let rec go : List Nat → (Nat → Bool) → Bool
      | [], f => rule.eval (fun j => if j = i then true else f j) = rule.eval (fun j => if j = i then false else f j)
      | k :: rest, f => go rest (fun j => if j = k then true else f j) && go rest (fun j => if j = k then false else f j)
    unknown.length ≤ 6 && go unknown fun j => (within j).getD false

/-- `apart tab rule l turn planes budget b` is whether the surfaces `l` are shown to share no relevant point in the
box `b` of a place. We bisect the box, as in the search of `lean/BRep/Search.lean` in cadrs. A box is cleared where
the enclosure of any one surface's polynomial over it has no zero, where it lies beyond a plane, where one of the
surfaces `turn` bounds nothing anywhere in it, or where all but one of `holders` bound nothing there. In the last case
no edge runs along the curve they share. At most `budget` boxes are examined. -/
def apart (tab : List Surf) (rule : Rule) (l turn : List Surf) (planes : List (P3 × Surd)) (budget : Nat) (b : Box)
    (holders : List Surf := []) : Bool :=
  let n := tab.length
  let turn := tab.zipIdx.filterMap fun (s, i) => if turn.contains s then some i else none
  let holders := tab.zipIdx.filterMap fun (s, i) => if holders.contains s then some i else none
  let rec go : Nat → Nat → Array (Option Bool) → Box → Option Nat
    | 0, _, _, _ => none
    | _, 0, _, _ => none
    | fuel + 1, left + 1, known, b =>
      let p := b.ivs
      if l.any (fun s => !(s.poly p).hasZero) || planes.any (fun (n, d) => ((Surf.plane n d).poly p).lo > 0) then some left
      else
        let known := ((known.toList.zip tab).map fun
          | (none, s) => s.sideIv p
          | (k, _) => k).toArray
        let rests := idle rule (fun i => (known[i]?).join) n
        if turn.any rests || (holders.length ≥ 2 && (holders.filter fun i => !rests i).length ≤ 1) then some left
        else b.halves.foldl (fun left b => left.bind fun left => go fuel left known b) (some left)
  (go 40 budget (Array.replicate n none) b).isSome

/-- `faceAt rule n i within` determines whether surface `i` is the boundary when the other surfaces' sides are as
`within` gives them. It is `some none` if it is not the boundary, `some (some true)` if it is, with the solid inside
it, and `some (some false)` if it is, with the solid outside it. It is `none` where the sides do not decide this. -/
def faceAt (rule : Rule) (n i : Nat) (within : Nat → Option Bool) : Option (Option Bool) :=
  match settle rule (fun j => if j = i then some true else within j) n, settle rule (fun j => if j = i then some false else within j) n with
  | some a, some b => some (if a = b then none else some a)
  -- The result may depend on an undecided side, and on that alone. Then it is the same on either side of this one.
  | _, _ => if idle rule (fun j => if j = i then none else within j) n i then some none else none

def told (s : Int) : Option Bool := if s < 0 then some true else if s > 0 then some false else none

def byTwos {α : Type} : List α → List (List α)
  | x :: y :: rest => [x, y] :: byTwos rest
  | l => l.map ([·])

/-- `surfsTold l` names the surfaces `l` in words: the first two, and how many more there are. -/
def surfsTold : List Surf → String
  | [] => "no surface"
  | [a] => a.told
  | [a, b] => s!"{a.told} and {b.told}"
  | a :: b :: rest => s!"{a.told}, {b.told} and {rest.length} more"

/-- `partsTold about` says which surfaces the operands `about` are, and at which point. -/
def partsTold (about : List Refusal.Operand) : String :=
  let l := about.filterMap fun | .surf s => some s | _ => none
  let at_ := (about.findSome? fun | .point p => some s!", at {p}" | _ => none).getD ""
  (if l.isEmpty then "" else s!": {surfsTold l}") ++ at_

/-- `closeTold about` is the sentence that refuses surfaces that touch too closely, about the operands `about`. -/
def closeTold (about : List Refusal.Operand) : String :=
  s!"two surfaces touch too closely to be told apart{partsTold about}; move one, so that they overlap or are clear of each other"

/-- `byWedge about before l` pairs up the faces around a segment so that only solid lies between the two faces of
each pair. The segment is then an edge once per pair, with a face on either side. A pair that is one face continuing
across is not an edge. Where faces meet too closely to be paired, it refuses about the operands `about`.

The predicate `before o x y` is whether face `x` comes before `y`, going round the edge's direction from `o`.
In this order the solid starts at a face the edge runs backwards along and ends at the next. Where the order is
undecided, the faces form one edge if there are only two. -/
def byWedge {α : Type} (about : List Refusal.Operand) (before : α → α → α → Bool) (l : List (Use × α)) : Res (List Use) := do
  let goesOn := fun (u v : Use) => u.surf == v.surf && u.out == v.out
  let round : List Use := match l with
    | (_, o) :: _ :: _ :: _ => (sortBy (fun x y => before o x.2 y.2) l).map (·.1)
    | _ => []
  let twos := byTwos (match round with | u :: rest => if u.fwd then rest ++ [u] else round | [] => [])
  if round.length = l.length && twos.all (fun (l : List Use) => match l with | [u, v] => !u.fwd && v.fwd | _ => false) then
    let key := fun (l : List Use) => (l.map fun u => 2 * u.surf + u.out.toNat).headD 0
    return (sortBy (fun a b => key a < key b) (twos.filter fun (l : List Use) => match l with | [u, v] => !goesOn u v | _ => true)).flatten
  let bent := (l.map (·.1)).filter fun u => (l.filter fun v => goesOn u v.1).length < 2
  if bent.length > 2 then refuse .tooClose s!"faces that meet along an edge too closely to be told apart{partsTold about}" about
  return bent

/-- `usesAt tab rule on p way` is how a segment bounds the faces around it, decided at the point `p` on it, where
it runs in the direction `way`. -/
def usesAt (tab : List Surf) (rule : Rule) (on : List Nat) (p way : P3) : Res (List Use) := do
  let n := tab.length
  -- We drop each surface whose polynomial is zero there but whose own side is not, such as a cone's other nappe.
  let on := on.filter fun i => ((tab[i]?).map (·.side p)) = some 0
  -- Each side is computed when first asked for, by an enclosure where that is enough.
  let about : V3 Iv := V3.of p
  let far : Array (Thunk (Option Bool)) := (tab.zipIdx.map fun ((s, i) : Surf × Nat) =>
    Thunk.mk fun _ => if on.contains i then none else (s.sideIv about).orElse fun _ => told (s.side p)).toArray
  -- A refusal here is about the surfaces through the point, and the point.
  let touched := (on.filterMap (tab[·]?)).map .surf ++ [.point p]
  let uses ← on.mapM fun i => do
    let some s := tab[i]? | refuse .unsupported "an edge on a surface that is not listed"
    let d := (s.grad p).cross way
    let at_ := fun (d : P3) =>
      let q := s.step p d
      -- Each side is computed once, however often the rule needs it.
      let near : List (Nat × Option Bool) := (on.filter (· ≠ i)).filterMap fun j => (tab[j]?).map fun t => (j, told (t.sideJet q))
      faceAt rule n i fun j => match near.lookup j with
        | some side => side
        | none => (far[j]?).bind fun (t : Thunk (Option Bool)) => t.get
    match at_ d, at_ (-d) with
    | some l, some r =>
      -- The vector `d` points to the left of the curve's direction, seen from outside the surface.
      return (match l with | some out => [((⟨i, out, out⟩ : Use), s, d)] | none => []) ++
        (match r with | some out => [(⟨i, out, !out⟩, s, -d)] | none => [])
    | _, _ =>
      refuse .tooClose (closeTold touched) touched
  byWedge touched (fun (_, o) (s, a) (t, b) =>
    let turn := fun (a : P3) => (o.dot a, (o.cross a).dot way)
    -- Where they start out in the same direction, we order them by which side of `b`'s surface the other curves
    -- toward.
    turnLt (turn a) (turn b) ||
      (!turnLt (turn b) (turn a) && t.sideJet (s.step p a) * ((t.grad p).dot (way.cross b)).sign < 0)) uses.flatten

/-- Whether the interval sides of surfaces away from the curve decide the recipe
without asking about any surface through the curve. -/
def noUse (tab : List Surf) (rule : Rule) (on : List Nat) (p : P3) : Bool :=
  let about : V3 Iv := V3.of p
  let far : Array (Thunk (Option Bool)) := (tab.zipIdx.map fun ((s, i) : Surf × Nat) =>
    Thunk.mk fun _ => if on.contains i then none else s.sideIv about).toArray
  (tell (fun i => (far[i]?).bind (·.get)) rule).isSome

/-- The face uses at an exact sample. Away from lines, test first whether
the sides of the other surfaces already exclude a boundary. -/
def guardedUsesAt (g : Curve) (tab : List Surf) (rule : Rule) (on : List Nat)
    (p way : P3) : Res (List Use) :=
  if !(g matches .line ..) && noUse tab rule on p then .ok []
  else usesAt tab rule on p way

/-- `sideNear s t p d` is the side of surface `t` reached by a step from `p` along `d`, kept on `s`. It is computed
in floats. -/
def sideNear (s t : Surf) (p d : F3) : Int :=
  let g := s.gradF p
  let bend := ((s.poly (alongF p d ⟨0, 0, 0⟩)).c2 : Float)
  let f : JetF := t.poly (alongF p d (g.smul (-(bend / g.dot g))))
  let size := F3.len (t.gradF p)
  let v : Int := if f.c1.abs > Tol.way * size then (if f.c1 > 0 then 1 else -1)
    else if f.c2.abs > Tol.way * size then (if f.c2 > 0 then 1 else -1) else 0
  match t with
  | .spun c a q =>
    let (x, y, _) := Surf.turning (α := Float) a q (p - P3.float c)
    if x * y > 0 then (if x > 0 then 1 else -1) else if x > 0 then -v else v
  | .lathe c a o g k b =>
    let (x, y, _) := Surf.lathed (α := Float) a o g k b (p - P3.float c)
    if x * y > 0 then (if x > 0 then 1 else -1) else if x > 0 then -v else v
  | .torus c _ R r =>
    let k := Surf.twice (α := Float) c R r p
    if R.sign < 0 then (if k < 0 then -v else 1) else if k < 0 then -1 else v
  | _ => v

/-- `outward s p` is the outward normal of the surface `s` at a point `p` close to it. -/
def outward (s : Surf) (p : F3) : F3 :=
  match s with
  | .torus _ _ R _ | .husk _ _ _ _ _ R => if R.sign < 0 then (s.gradF p).smul (-1) else s.gradF p
  | .spun c a q => if (Surf.turning (α := Float) a q (p - P3.float c)).1 > 0 then (s.gradF p).smul (-1) else s.gradF p
  | .lathe c a o g k b => if (Surf.lathed (α := Float) a o g k b (p - P3.float c)).1 > 0 then (s.gradF p).smul (-1) else s.gradF p
  | .eave c _ _ a => if (p - P3.float c).dot (P3.float a) > 0 then (s.gradF p).smul (-1) else s.gradF p
  | _ => s.gradF p

/-- `ownSheet s p` is whether a point `p` close to the zero set of the polynomial of `s` lies on the surface itself.
It is false on the part of the zero set that bounds nothing, such as a cone's other nappe, or the inner part of a
torus that crosses its axis. -/
def ownSheet (s : Surf) (p : F3) : Bool :=
  match s with
  | .cone c a _ => (p - P3.float c).dot (P3.float a) ≥ 0
  | .spun c a q => let (x, y, _) := Surf.turning (α := Float) a q (p - P3.float c); x * y ≤ 0
  | .lathe c a o g k b => let (x, y, _) := Surf.lathed (α := Float) a o g k b (p - P3.float c); x * y ≤ 0
  | .torus c _ R r => (Surf.twice (α := Float) c R r p ≥ 0) == (R.sign > 0)
  | _ => true

/-- `usesNear tab rule on p way` is `usesAt` for a segment known only approximately, computed in floats. We take it
as given that the segment lies on the surfaces `on`. For each of the others among them, only the side that a step
off the segment reaches counts. -/
def usesNear (tab : List Surf) (rule : Rule) (on : List Nat) (p way : F3) : Res (List Use) := do
  let n := tab.length
  let on := on.filter fun i => (tab[i]?).any (ownSheet · p)
  let here := F3.exact p
  let far : Array (Thunk (Option Bool)) := (tab.zipIdx.map fun ((s, i) : Surf × Nat) =>
    Thunk.mk fun _ => if on.contains i then none else told (s.side here)).toArray
  let touched := (on.filterMap (tab[·]?)).map .surf ++ [.point here]
  let uses ← on.mapM fun i => do
    let some s := tab[i]? | refuse .unsupported "an edge on a surface that is not listed"
    let d := F3.unit ((outward s p).cross way)
    let at_ := fun (d : F3) => faceAt rule n i fun j =>
      if on.contains j then (tab[j]?).bind fun t => told (sideNear s t p d)
      else (far[j]?).bind fun (t : Thunk (Option Bool)) => t.get
    match at_ d, at_ (d.smul (-1)) with
    | some l, some r =>
      return (match l with | some out => [((⟨i, out, out⟩ : Use), s, d)] | none => []) ++
        (match r with | some out => [(⟨i, out, !out⟩, s, d.smul (-1))] | none => [])
    | _, _ => refuse .tooClose (closeTold touched) touched
  byWedge touched (fun (_, o) (s, a) (t, b) =>
    -- Adding any amount of a full turn or more keeps their order.
    let turn := fun (a : F3) => let x := ((o.cross a).dot way).atan2 (o.dot a); if x < -Tol.way then x + 7 else x
    let by_ := turn b - turn a
    if by_.abs > Tol.way then by_ > 0 else
      let g := (outward t p).dot (way.cross b)
      sideNear s t p a * (if g < 0 then -1 else 1) < 0) uses.flatten

/-- `nearly p q` holds when two vertices found in different ways are close enough to count as one, where nothing else
decides it. -/
def nearly (p q : P3) : Bool := F3.len (P3.float p - P3.float q) < Tol.corner

/-- The points of a surface at which its polynomial has no gradient though the surface goes on: a cone's apex, and where a torus
reaches its axis. -/
def _root_.LeanKernel.Surf.tips : Surf → List P3
  | .cone c .. | .horn c .. => [c]
  | .quad c a p q s => if s.sign > 0 && (q * q - 4 * p * s).isZero then [c - a.smul (q / (2 * s))] else []
  | .torus c a R r =>
    if (R - r).sign > 0 then [] else
      -- Where the roots are not found, no trace is told to be nothing.
      match rootOf "where a torus meets its axis" ((r * r - R * R) / a.dot a) with
      | .ok h => [c + a.smul h, c - a.smul h]
      | .error _ => []
  | _ => []

/-- `ownsBox s b` is whether the zero set of the polynomial of `s` is the surface itself everywhere in the box `b` (`ownSheet`), as
far as intervals tell. -/
def ownsBox (s : Surf) (b : Box) : Bool :=
  let p : V3 Iv := b.ivs
  let above := fun (x : Iv) => decide ((0 : Rat) < x.lo)
  match s with
  | .cone c a _ => above ((p - V3.of c).dot (V3.of a))
  | .spun c a q => let (x, y, _) := Surf.turning (α := Iv) a q (p - V3.of c); above (-(x * y))
  | .lathe c a o g k b => let (x, y, _) := Surf.lathed (α := Iv) a o g k b (p - V3.of c); above (-(x * y))
  | .torus c _ R r =>
    (R - r).sign > 0 || (let x := Surf.twice (α := Iv) c R r p; above (if R.sign > 0 then x else -x))
  | _ => true

/-- `ownsNear s knots` is whether a curve through the points `knots`, along which the polynomial of `s` is zero, runs on the
surface itself anywhere but at its tips, where its sheets meet. -/
def ownsNear (s : Surf) (knots : Array (F3 × F3)) : Bool :=
  let tips := s.tips.map P3.float
  knots.any fun (p, _) => ownSheet s p && !tips.any fun q => F3.len (p - q) < Tol.corner

/-- Whether the arc `g`, traced in the box `b`, is no more than a tip (`Surf.tips`) of one of its two surfaces that lies on the
other, to within rounding. There the tracer finds arcs even where the surfaces share that one point alone, and such an arc bounds
nothing. Near the tip the one surface is a cone to first order and the other is a cone or a plane, so what they have in common are
lines from the tip, and an arc that is really there is not short beside the box. -/
def _root_.LeanKernel.Arc.isTip (g : Arc) (b : Box) : Bool :=
  let size := F3.len (P3.float (vec (Surd.ofRat (b.hi.1 - b.lo.1)) (Surd.ofRat (b.hi.2.1 - b.lo.2.1)) (Surd.ofRat (b.hi.2.2 - b.lo.2.2))))
  let shared := (g.a.tips.filter fun p => g.b.side p == 0) ++ g.b.tips.filter fun p => g.a.side p == 0
  shared.any fun p => g.knots.all fun (q, _) => F3.len (P3.float q - P3.float p) < Tol.corner * size

/-- A `Slope` is an enclosure of a value over a box, together with its rate of increase along each axis there. -/
structure Slope where
  at_ : Iv
  d : V3 Iv

instance : Arith Slope where
  add a b := ⟨a.at_ + b.at_, a.d + b.d⟩
  sub a b := ⟨a.at_ - b.at_, a.d - b.d⟩
  mul a b := ⟨a.at_ * b.at_, a.d.smul b.at_ + b.d.smul a.at_⟩
  of a := ⟨Iv.ofSurd a, ⟨Iv.ofRat 0, Iv.ofRat 0, Iv.ofRat 0⟩⟩

/-- `alone l b` is whether some three of the surfaces `l` have at most one common point in the box `b`. This holds
when their gradients are never coplanar there, wherever in the box each is taken. -/
def alone (l : List Surf) (b : Box) : Bool :=
  let v := b.ivs; let o := Iv.ofRat 0; let i := Iv.ofRat 1
  let up := l.map fun s => (s.poly (⟨⟨v.x, ⟨i, o, o⟩⟩, ⟨v.y, ⟨o, i, o⟩⟩, ⟨v.z, ⟨o, o, i⟩⟩⟩ : V3 Slope)).d
  up.any fun x => up.any fun y => up.any fun z => !(x.dot (y.cross z)).hasZero

/-- `joined l` is the list `l` of consecutive segments of one curve, with neighbours that have the same uses merged
into one. -/
def joined : List (Curve.At × Curve.At × List Use) → List (Curve.At × Curve.At × List Use)
  | [] => []
  | (a, b, u) :: rest =>
    match joined rest with
    | (b', c, v) :: more => if b == b' && u = v then (a, c, u) :: more else (a, b, u) :: (b', c, v) :: more
    | [] => [(a, b, u)]

/-- `rule.tree` is the recipe `rule` as one from which decided surfaces can be left out (`Tight.Tree.cut`). -/
def _root_.LeanKernel.Rule.tree : Rule → Tight.Tree
  | .lit i flip => .lit i flip
  | .all l => l.foldr (fun (i, flip) t => (Tight.Tree.lit i flip).both' t) (.all true)
  | .or a b => a.tree.either' b.tree
  | .and a b => a.tree.both' b.tree
  | .but a b => a.tree.but' b.tree

/-- `t.table l full` is the values of the recipe `t` for every choice of the sides of the surfaces `l`, as the bits of a number:
bit `x` is its value where the surface `l[k]` has the point inside if bit `k` of `x` is set. All these bits are set in `full`. -/
def _root_.LeanKernel.Tight.Tree.table (l : Array Nat) (full : Nat) : Tight.Tree → Nat
  | .all x => if x then full else 0
  | .lit i flip =>
    let k := (l.idxOf? i).getD 0
    let without := full / (2 ^ 2 ^ k + 1)
    if flip then without else without <<< (2 ^ k)
  | .both a b => a.table l full &&& b.table l full
  | .either a b => a.table l full ||| b.table l full
  | .but a b => a.table l full &&& (full ^^^ b.table l full)

/-- The surfaces of the recipe `t` whose side makes a difference to it for some choice of the sides of the others. It is all its
surfaces where there are more than 12, as a value is worked out for every choice. -/
def _root_.LeanKernel.Tight.Tree.bearing (t : Tight.Tree) : List Nat :=
  let l := t.used
  if l.length > 12 then l else
    let full := 2 ^ 2 ^ l.length - 1
    let values := t.table l.toArray full
    (l.zipIdx.filter fun (_, k) => ((values >>> 2 ^ k) ^^^ values) &&& (full / (2 ^ 2 ^ k + 1)) != 0).map (·.1)

/-- Whether the table `tab` has so few surfaces that no look at the parts of the solid is worth it: their curves are few or
found at once, and Lean's kernel can compute the boundary of such a solid only without one. -/
def fewSurfs (tab : Table) : Bool := tab.length < 10 || tab.countP (!·.1 matches .plane ..) < 3

/-- A `Cell` is a box and the surfaces that may bound the solid in it, as the bits of a number: bit `i` for the surface `i` of
the table. -/
structure Cell where
  box : Box
  surfs : Nat

/-- `cells surfs rule work b` is the parts of the box `b` in which `least` or more of the surfaces `surfs` may bound the solid, two
unless it is given, from halving `b` up to `3 + deep` times. In the rest of `b` they are shown not to, as in `bearing`, so no edge
runs there. It is `none` where that takes more than `work` numbers in the polynomials of all cells together, and at once where
halving `b` as many as `deep` times would. -/
def cells (surfs : List Surf) (rule : Rule) (work : Nat) (b : Box) (least : Nat := 2) (deep : Nat := 12) : Option (List Cell) :=
  let half := Tight.one / 2
  let halves := fun (b : Box) (sheets : Array (Option Tight.Sheet)) =>
    let (x, y, z) := (b.hi.1 - b.lo.1, b.hi.2.1 - b.lo.2.1, b.hi.2.2 - b.lo.2.2)
    let a := if x ≥ y && x ≥ z then 0 else if y ≥ z then 1 else 2
    let mid := fun (lo hi : Rat) => (lo + hi) / 2
    let lower : Box := match a with
      | 0 => ⟨b.lo, (mid b.lo.1 b.hi.1, b.hi.2)⟩
      | 1 => ⟨b.lo, (b.hi.1, mid b.lo.2.1 b.hi.2.1, b.hi.2.2)⟩
      | _ => ⟨b.lo, (b.hi.1, b.hi.2.1, mid b.lo.2.2 b.hi.2.2)⟩
    let upper : Box := match a with
      | 0 => ⟨(mid b.lo.1 b.hi.1, b.lo.2), b.hi⟩
      | 1 => ⟨(b.lo.1, mid b.lo.2.1 b.hi.2.1, b.lo.2.2), b.hi⟩
      | _ => ⟨(b.lo.1, b.lo.2.1, mid b.lo.2.2 b.hi.2.2), b.hi⟩
    [(lower, -half), (upper, half)].map fun (b, m) => (b, sheets.map fun s => s.map (·.moved a m half))
  let weight := fun (sheets : Array (Option Tight.Sheet)) => sheets.foldl (fun n s => n + (s.map (·.numbers)).getD 0) 0
  let rec go : Nat → Tight.Tree → Box × Array (Option Tight.Sheet) → Nat × List Cell → Nat × List Cell
    | deep, tree, (b, sheets), (work, found) =>
      if work = 0 then (work, found) else
      let (tree, sheets) := Tight.told tree sheets
      let left := tree.bearing
      if left.length < least then (work, found) else
      match deep with
      | 0 => (work, ⟨b, left.foldl (fun n i => n ||| 1 <<< i) 0⟩ :: found)
      | deep + 1 => (halves b sheets).foldl (fun found cell => go deep tree cell found) (work - 2 * weight sheets, found)
  let p := Tight.across b
  let whole := (b, (surfs.map fun s => some (Tight.Surf.sheet s p)).toArray)
  if work < 2 ^ deep * weight whole.2 then none else
  -- Eight parts of the box are looked at side by side.
  let parts := (List.range 3).foldl (fun l _ => l.flatMap fun (b, sheets) => halves b sheets) [whole]
  let found := (parts.map fun cell => Task.spawn fun _ => go deep rule.tree cell (work / 8 + 1, [])).map Task.get
  if found.any (·.1 = 0) then none else some (found.flatMap (·.2))

/-- `edgesOf tab rooms rule g more reach` is the list of edges of the curve `g`, together with the vertices known
only approximately, and the places where a surface meets the curve, whether or not a face changes there. The curve is also
split where the surfaces `more` meet it, since two curves of one pair of surfaces can cross where no third surface passes.

With `parts`, found by `cells`, only the surfaces that may bound the solid beside the curve are looked at: those of the parts the
curve may run through in which two or more surfaces that hold it may bound the solid. No end of an edge is lost, nor any place where
another edge comes to it. The sides decided in a part are decided strictly and on its walls too, so they hold a little beyond them,
and near such a place in the part a surface left out there makes no difference to the solid. -/
def edgesOf (tab : Table) (rooms : List (List Room)) (rule : Rule) (g : Curve) (more : List Surf) (reach : List Place)
    (parts : List Cell := []) :
    Res (List Edge × List (P3 × List Surf) × List Curve.At) := do
  let usesAt := fun surfs rule on p way =>
    (guardedUsesAt g surfs rule on p way).mapError (·.reworded (s!"{·}, on the {g}"))
  let usesNear := fun surfs rule on p way => (usesNear surfs rule on p way).mapError (·.reworded (s!"{·}, on the {g}"))
  let surfs := tab.map (·.1)
  let knots := g.floats
  -- Only the places the curve reaches matter. A line reaches a box where `p - x` is parallel to `v` for some `x`
  -- in it.
  let own : Place := ⟨g.box?, []⟩
  let line := match g with | .line p v => some ((V3.of p : V3 Iv), (V3.of v : V3 Iv)) | _ => none
  let past := fun (b : Box) => match line with
    | some (p, v) => let w := (p - b.ivs).cross v; !(w.x.hasZero && w.y.hasZero && w.z.hasZero)
    | none => false
  -- A surface matters only on those segments that reach it where both surfaces intersecting in the curve matter,
  -- since nothing starts or ends elsewhere. A surface the curve may lie on is kept.
  let all := pieces g reach
  let reach := reach.map Room.of
  let touches := fun (s : Surf) (b : Box) => (s.poly b.ivs).hasZero
  let held := (all.getD []).filter fun b => reach.any (·.meets b)
  if all.isSome && held.isEmpty then return ([], [], [])
  let bearing : Option Nat := if parts.isEmpty then none else all.map fun all =>
    let holding := surfs.zipIdx.foldl (fun n (s, i) => if all.all (touches s) then n ||| 1 <<< i else n) 0
    parts.foldl (init := 0) fun n c =>
      let both := c.surfs &&& holding
      if both &&& (both - 1) != 0 && held.any fun b => (b.meet c.box).isSome then n ||| c.surfs else n
  if bearing == some 0 then return ([], [], [])
  let seen := (tab.zip rooms).zipIdx.filterMap fun (((s, l), rooms), i) =>
    if bearing.any fun n => !n.testBit i then none else
    let l := l.filterMap fun (a : Place) => if a.box.any past then none else own.meet a
    if l.isEmpty || all.any fun all => !(held.any fun b => touches s b && rooms.any (·.meets b)) && !all.all (touches s) then none
    else some (s, l, i)
  -- These are the surfaces the curve lies on, computed once.
  let holders := Thunk.mk fun _ => surfs.filter fun t => (all.all fun all => all.all (touches t)) &&
    (match g.meets t knots with | .ok none => true | _ => false) && (t matches .cone .. || knots.all fun (p, _) => ownSheet t p)
  let near := fun (s : Surf) (l : List Place) => do
    match g.meetsTold s knots with
    | .ok m => return (m, false)
    | .error why =>
      -- Where a surface the curve lies on intersects this one in planar curves, the curve meets it in their planes.
      -- The curve may lie on a cone's other nappe, where that cone's own curves tell nothing of it, so we take both.
      let found := holders.get.findSome? fun t =>
        let sheets := match t with | .cone c a k2 => [t, .cone c (-a) k2] | t => [t]
        match sheets.mapM fun t => (crossings t s).toOption.join with
        | some l => do
          let flats ← l.flatten.mapM fun h => h.frame?.map fun (c, u, w) => let n := u.cross w; Surf.plane n (n.dot c)
          let m ← flats.mapM fun f => (g.meetsTold f).toOption.join
          some (m.flatten.filter fun a => (s.poly (g.point a.1)).isZero)
        | _ => none
      if let some m := found then return (some m, false)
      -- Where no root gives the position, we find it approximately.
      match (l.map (·.box)).mapM id with
      | some (b :: rest) =>
        let m ← (g.meetsNear s (rest.foldl Box.join b)).mapError (·.about [.surf s])
        return (m, m.isSome)
      | _ => throwThe Refusal ((why.reworded (s!"{·} [{g} / {s.told}]")).about [.surf s])
  let met ← seen.mapM fun (s, l, i) => do return (i, s, ← near s l)
  -- On a crossing given by two roots, each surface that meets the curve at a vertex gives a root of a polynomial of its
  -- own there. We place the vertices of all of them together, by their numbers, so that one vertex is one angle.
  let met ← match g.branched? with
    | some (sa, sb, { backs := some backs, .. }) => do
      let placed ← (Curve.turnPlaces backs (met.flatMap fun (_, _, m, _) => m.getD [])).mapError (·.about [.surf sa, .surf sb])
      let (met, _) := (met.mapM fun (i, s, m, rough) => do
        let some l := m | return (i, s, m, rough)
        let rest ← getModify (·.drop l.length)
        return (i, s, some ((rest.zip l).map fun (a, _, n) => (a, n)), rough) : StateM (List Curve.At) _).run placed
      pure met
    | _ => pure met
  let rough := (met.filterMap fun (_, _, m, rough) => if rough then m else none).flatten
  let cutters := met.filterMap fun (_, s, m, _) => m.map fun m => (s, m.map (·.1))
  let met := met.map fun (i, s, m, rough) => (i, s, if rough then some [] else m)
  let on := met.filterMap fun (i, _, m) => if m.isNone then some i else none
  let cuts := (met.filterMap fun (_, _, m) => m).flatten
  let cuts := cuts ++ ((← more.mapM fun (s : Surf) => (g.meets s knots).mapError (·.about [.surf s])).filterMap id).flatten.map (·, none)
  -- A vertex that no root determines gives way to one determined by roots, or to an earlier one, where the two
  -- coincide. We decide this by their numbers, and only on a traced curve, which has none, by distance.
  let same := fun (x y : Curve.At × Option (Bool × Num)) => match x.2, y.2 with
    | some (far, a), some (far', b) => far == far' && a.cmp b = 0
    | _, _ => nearly (g.point x.1) (g.point y.1)
  let sure := if rough.isEmpty then [] else cuts.map fun (x, _) => (x, match g with | .traced _ => none | _ => some x.num)
  let rough := (rough.foldl (fun acc x => if sure.any (same x) || acc.any (same x) then acc else x :: acc) []).map (·.1)
  let cuts := cuts.map (·.1) ++ rough
  -- Each vertex comes with the surfaces that meet there, which are those the curve lies on and those that cut it.
  let along := on.filterMap (surfs[·]?)
  let through := fun (x : Curve.At) => (along ++ met.filterMap fun (_, s, _) => if (cutters.any fun (t, l) => t == s && l.contains x) then some s else none)
  -- A vertex that no root gives and at which no segment of the curve ends that is an edge is no part of the boundary. Such a
  -- place is a rational as close as a float to where the surfaces meet, so its order among the others is certain where they
  -- are further off than that.
  let closer := fun (x y : Curve.At) =>
    let small := fun (a b : Surd) => (Iv.ofSurd (a - b)).lo < mkRat 1 (2 ^ 48) && -mkRat 1 (2 ^ 48) < (Iv.ofSurd (a - b)).hi
    match x, y with
    | .t a, .t b => small a b
    | .turn a b, .turn c d => small a c && small b d
    | _, _ => true
  let loose := fun (parts : List (Curve.At × Curve.At × List Use)) =>
    (rough.filter fun x => (parts.any fun (a, b, u) => !u.isEmpty && (a == x || b == x)) ||
      (cuts.filter (· != x)).any (closer x)).map fun x => (g.point x, through x)
  let tips := met.filterMap fun (_, s, m) =>
    match m, s, g with
    | none, .cone c _ _, .line p v | none, .horn c _ _ _, .line p v => some (Curve.At.t (v.dot (c - p) / v.dot v))
    | _, _, _ => none
  -- Out of reach of every pair of surfaces intersecting in it, there is nothing to evaluate.
  let use := fun (t : Curve.At) =>
    let p := g.point t
    let i := (V3.of p : V3 Iv)
    if reach.any (·.meets ⟨(i.x.lo, i.y.lo, i.z.lo), (i.x.hi, i.y.hi, i.z.hi)⟩) then usesAt surfs rule on p (g.way t) else return []
  match g with
  | .line .. | .bow .. | .cube .. =>
    let ts := sortBy Surd.lt ((cuts ++ tips).filterMap fun | .t t => some t | _ => none)
    match ts, ts.getLast? with
    | first :: rest, some last =>
      let back := g matches .bow _ _ _ true
      if !((← use (.t (if back then first / 2 else first - 1))).isEmpty && (← use (.t (last + 1))).isEmpty) then
        refuse .unclosed "the solid goes on past the box given to a part of it, or without end; give a box that holds the part, or none"
      let parts ← (ts.zip rest).mapM fun (a, b) => do
        return (Curve.At.t a, Curve.At.t b, ← use (.t (amid a b)))
      return ((joined parts).filterMap fun (a, b, u) => if u.isEmpty then none else some ⟨g, some (a, b), u, none⟩, loose parts, cuts)
    | _, _ =>
      if !(← use (.t 1)).isEmpty then refuse .unclosed "the solid goes on past the box given to a part of it, or without end; give a box that holds the part, or none"
      return ([], [], [])
  | .crossed .. | .tubed .. =>
    let some (_, _, a) := g.branched? | return ([], [], [])
    if on.length < 2 then return ([], [], [])
    let some backs := a.backs | refuse .noRoot "where a crossing's roots are one is no square root"
    let same := fun (x y : Turn) => (x.1 - y.1).isZero && (x.2 - y.2).isZero
    -- Its vertices: where it is cut, on the root it is on there; where the roots coincide, whether it turns back or
    -- crosses there, on both roots; and on a loop with none of those, at one angle of it.
    let cut := cuts.filterMap fun | .on c s h _ => some ((c, s), if backs.any (same (c, s) ·.1) then none else some h) | _ => none
    let loops : List (Turn × Option Bool) :=
      if !backs.isEmpty || !(a.one || (a.under 1 0).1.sign > 0) then [] else
        ((if a.one then [true] else [true, false]).filter fun h => !cut.any (·.2 == some h)).map fun h => ((1, 0), some h)
    let corners := (cut ++ backs.map (fun (x : Turn × Bool) => (x.1, (none : Option Bool))) ++ loops).foldl (fun (acc : List (Turn × Option Bool)) (t, h) =>
      if acc.any fun (t', h') => same t t' && h == h' then acc else acc ++ [(t, h)]) []
    -- From each vertex, every direction in which the curve leaves it: along a root, and on one side where the roots
    -- coincide there.
    let leaves := corners.flatMap fun (t, h) => match h with
      | some r => [(t, r, (none : Option Bool))]
      | none =>
        if backs.any fun (t', cross) => cross && same t t' then [(t, true, some true), (t, false, some false)]
        else let r : Bool := decide ((a.under t.1 t.2).2.sign > 0); [(t, r, some r)]
    let parts ← leaves.mapM fun (t, r, side) => do
      let some (t', h') := Along.next corners t r | refuse .unsupported "a crossing's piece that comes to no corner"
      let some (m : Turn) := (if r then between t t' else between t' t) | refuse .undecided "no place found between two corners of a crossing"
      let (some p, some way) := (a.point m.1 m.2 r, a.way m.1 m.2 r) | refuse .unsupported "a crossing that is not there between two corners"
      let i := (V3.of p : V3 Iv)
      -- On a cone, only the part beyond its apex in the direction it opens belongs to it. A piece at the apex or on the
      -- other nappe belongs to no face.
      let u ← if !a.sheet p then pure [] else if reach.any (·.meets ⟨(i.x.lo, i.y.lo, i.z.lo), (i.x.hi, i.y.hi, i.z.hi)⟩) then usesAt surfs rule on p way else pure []
      return (Curve.At.on t.1 t.2 r side, Curve.At.on t'.1 t'.2 r (if h'.isNone then some (!r) else none), (u : List Use))
    let l : List Edge := parts.filterMap fun (x, y, u) => if u.isEmpty then none else some ⟨g, some (x, y), u, none⟩
    -- Each end, with the surfaces that meet there.
    let at_ := fun (x : Curve.At) => along ++ met.filterMap fun (_, s, _) =>
      if cutters.any fun (t, l) => t == s && l.any (g.point · == g.point x) then some s else none
    return (l, l.flatMap fun e => (e.ends.map fun (x, y) => [x, y].map fun x => (g.point x, at_ x)).getD [], [])
  | .traced h =>
    if on.length < 2 then return ([], [], [])
    let ts := cuts.filterMap fun | .t t => some (Surd.float t) | _ => none
    let ts := ((0 :: h.size.toFloat :: ts).toArray.qsort (· < ·)).toList
    -- Cuts by several surfaces at one vertex count as one cut.
    let one := fun (a b : Float) => b - a < 1 && F3.len ((h.at_ a).1 - (h.at_ b).1) < Tol.corner
    let ts := (ts.foldl (fun acc t => match acc with
      | a :: rest => if one a t then (if t == h.size.toFloat && !rest.isEmpty then t :: rest else acc) else t :: acc
      | [] => [t]) []).reverse
    let parts ← (ts.zip (ts.drop 1)).mapM fun (a, b) => do
      let m := (a + b) / 2
      let m := if m.round > a && m.round < b then m.round else m
      let (p, w) := h.at_ m
      let uses ← usesNear surfs rule on p (F3.unit w)
      return (Curve.At.t (Surd.ofRat (floatRat a)), Curve.At.t (Surd.ofRat (floatRat b)), uses)
    let l : List Edge := (joined parts).filterMap fun (a, b, u) => if u.isEmpty then none else some ⟨g, some (a, b), u, none⟩
    return (l, l.flatMap fun e => (e.ends.map fun (a, b) => [a, b].map fun x => (g.point x, through x)).getD [], [])
  | .circle .. | .ellipse .. | .beside .. =>
    let ts := sortBy turnLt (cuts.filterMap fun | .turn c s => some (c, s) | _ => none)
    match ts with
    | [] =>
      let u ← use (.turn 1 0)
      return (if u.isEmpty then [] else [⟨g, none, u, none⟩], [], [])
    | first :: rest =>
      let parts ← (ts.zip (rest ++ [first])).mapM fun (a, b) => do
        let some m := between a b | refuse .undecided "no place found between two cuts of a circle"
        return (Curve.At.turn a.1 a.2, Curve.At.turn b.1 b.2, ← use (.turn m.1 m.2))
      let loose := loose parts
      match joined parts with
      | [(_, _, u)] => return (if u.isEmpty then [] else [⟨g, none, u, none⟩], [], cuts)
      | (a, b, u) :: more =>
        -- The last segment continues into the first where their uses match.
        let parts := match more.getLast? with
          | some (c, _, v) => if u = v then (c, b, u) :: more.dropLast else (a, b, u) :: more
          | none => (a, b, u) :: more
        return (parts.filterMap fun (a, b, u) => if u.isEmpty then none else some ⟨g, some (a, b), u, none⟩, loose, cuts)
      | [] => return ([], [], [])

/-- Whether `s` and `t` are one quadric, however each is written, as a ball and an ellipsoid of three equal axes are. The
values of a polynomial of degree at most two at the ten points here determine it, so two of them have one zero set, and
one is a multiple of the other, where these values are in proportion. This says nothing of surfaces of a higher degree. -/
def oneQuadric (s t : Surf) : Bool :=
  let at_ := ([(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0), (1, 0, 1), (0, 1, 1)] :
    List (Surd × Surd × Surd)).map fun (x, y, z) => vec x y z
  s.second && t.second &&
    let l := at_.map fun p => (s.poly p, t.poly p)
    match l.find? fun (x, _) => !x.isZero with
    | some (a, b) => !b.isZero && l.all fun (x, y) => (x * b - y * a).isZero
    | none => false

/-- The width of the box `b`: its second longest side, since what is long in one direction alone is as fine as it is thin. -/
def _root_.LeanKernel.Box.width (b : Box) : Rat :=
  let (x, y, z) := (b.hi.1 - b.lo.1, b.hi.2.1 - b.lo.2.1, b.hi.2.2 - b.lo.2.2)
  max (min x y) (min (max x y) z)

/-- `curvesOf tab rule a b` is the list of intersection curves of the surfaces `a` and `b`, in the places where the
sides of both can matter. Each place of `a` and `b` alone holds its surface (`Place.holds`), so only planes that come together are looked at
again. The curves depend on `a` and `b` alone: `tab` and `rule` are not read. It also gives whether
they were traced in floating point (`traced`), which holds even where nothing was found, unless the surfaces are shown
to be apart there. -/
def curvesOf (_tab : List Surf) (_rule : Rule) (a b : Surf × List Place) :
    Res (List (Curve × List Surf × List Place) × Bool) := do
  let places := a.2.flatMap fun p => b.2.filterMap fun q => (p.meet q).filter fun r =>
    !r.box.any Box.flat && [(a.1, p), (b.1, q)].all fun (s, own) =>
      -- No part of a surface lies in a box that is entirely inside or entirely outside it.
      r.box.all (fun b => (s.sideIv b.ivs).isNone) && (r.planes = own.planes || r.holds s)
  if places.isEmpty then return ([], false)
  let found := crossings a.1 b.1
  match found with
  | .ok (some l) =>
    -- Each curve comes with the planes of the other curves it may cross.
    let flats := l.map fun g => g.frame?.map fun (c, u, w) => let n := u.cross w; Surf.plane n (n.dot c)
    let all := flats.filterMap id
    -- In one plane, circles are split by each other's spheres.
    let rounds := l.filterMap fun | .circle c _ _ _ r2 => some (Surf.sphere c r2) | _ => none
    return ((l.zip flats).map fun (g, own) => match own with
      | none =>
        -- Lines are split by each other, where they intersect.
        let across := l.filterMap fun h => match g, h with
          | .line p v, .line q w =>
            let n := v.cross w
            if n.isZero || !(n.dot (q - p)).isZero then none else let n := n.cross w; some (Surf.plane n (n.dot q))
          | _, _ => none
        (g, across, places)
      | some own => (g, all.filter (fun p => (p.same own).isNone) ++
          (if all.all fun p => (p.same own).isSome then rounds.filter fun b => (g.meets b).toOption.any (·.isSome) else []), places),
      false)
  | _ =>
    let why := match found with
      | .error e => e
      | _ => { kind := .unsupported, why := "they cross in no line, circle or ellipse" }
    let places := places.filter fun p => !p.bare
    if places.isEmpty then return ([], false)
    -- Tracing a spheroid's parallel is not shown to find all of it, and finding nothing does not mean nothing is
    -- there.
    if [a.1, b.1].any (· matches .husk .. | .plate .. | .eave .. | .bead .. | .spun .. | .lathe ..) then
      refuse .unsupported s!"{a.1.told} and {b.1.told}: where they cross is not told" [.surf a.1, .surf b.1]
    if oneQuadric a.1 b.1 then refuse .tooClose s!"{a.1.told} and {b.1.told} are one surface, written in two ways; write it with the same numbers in both places" [.surf a.1, .surf b.1]
    -- A cylinder and a quadric, or a cone and a sphere, meet in a curve that is represented exactly.
    match (Surf.crossed a.1 b.1).map (a.1, b.1, ·) <|> (Surf.crossed b.1 a.1).map (b.1, a.1, ·) with
    | .ok (s, t, al) => return ([(.crossed s t al, [], places)], false)
    | .error _ =>
    -- A torus and a plane, or a surface about an axis parallel to the torus's, meet in a curve that is represented
    -- exactly round the torus's tube. So do two tori that a plane mirrors, besides the circle where they touch.
    match (Surf.ringed a.1 b.1).map (a.1, b.1, ·) <|> (Surf.ringed b.1 a.1).map (b.1, a.1, ·) with
    | .ok (s, t, al) =>
      let some (m, n, flat) := s.mirrored t | return ([(.tubed s t al, [], places)], false)
      let .torus _ _ _ r := s | return ([(.tubed s t al, [], places)], false)
      -- Each of the two comes with the plane of the other, where they cross.
      return ([(← Curve.mkCircle m n (r * r), [flat], places), (.tubed s t al, [.plane n (n.dot m)], places)], false)
    | .error _ =>
    -- A torus lies in a box of its own, which stands in where a part has none.
    let own := [a.1, b.1].findSome? fun | .torus c _ R r => some (⟨some ((Box.point c).grow (Iv.ofSurd (R.abs + r)).hi), []⟩ : Place) | _ => none
    let places := match own with
      | some own => places.filterMap fun (p : Place) => if p.box.isSome then some p else p.meet own
      | none => places
    if places.isEmpty then return ([], false)
    match places.mapM (·.box) with
    | some (box :: rest) =>
      let all := rest.foldl Box.join box
      -- Beside a far larger part, a crossing can be finer than what is told apart here, and would be taken for none.
      -- But a place is as thin where the boxes of two parts side by side only touch, and there the surfaces are apart.
      if 0 < all.width && Rat.float all.width < Tol.short then
        if apart [] (.all []) [a.1, b.1] [] [] 4096 all then return ([], false)
        refuse .tooClose s!"a {a.1.kind} and a {b.1.kind} meet in a place too small beside the whole solid to tell where they cross; make them overlap by more, or not at all"
          [.surf a.1, .surf b.1]
      let arcs ← traced a.1 b.1 all
      let arcs := arcs.filter fun g => !g.isTip all && (box :: rest).any fun b => (b.meet g.box).isSome
      -- That nothing was found is certain where the surfaces are shown to be apart.
      if arcs.isEmpty && (box :: rest).all (apart [] (.all []) [a.1, b.1] [] [] 4096) then return ([], false)
      return (arcs.map fun g => (.traced g, [], places), true)
    | _ => throwThe Refusal ((why.reworded (s!"{a.1.told} and {b.1.told}: {·}")).about [.surf a.1, .surf b.1])

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: rest => rest.map (x, ·) ++ pairs rest

/-- A face with no edges is a whole surface, such as a sphere or torus, and one point of it decides it.
`wholeAt surfs rule i s places` is whether the surface `s`, numbered `i`, is such a face, and if so, which way it
faces. The surface can matter only in `places`. A turned cubic or conic can close on its axis, and a parallel of
an elliptic cylinder can lack its rims. Omit such a surface only if the recipe cannot use it anywhere in its places.
A sample outside a cut cannot decide this. -/
def wholeAt (surfs : List Surf) (rule : Rule) (i : Nat) (s : Surf) (places : List Place := [⟨none, []⟩]) :
    Res (Option Bool) := do
  let unsupported := fun (why : String) => do
    if places.all fun p => p.flat || p.box.any (apart surfs rule [s] [s] p.planes 4096) then
      return (none : Option Bool)
    refuse .unsupported why [.surf s]
  let points ← match s with
    | .sphere c r2 => do
      -- We take circles in three directions, since one may lie along another surface.
      let l ← [vec 0 0 1, vec 1 0 0, vec 2 2 1].mapM fun a => Curve.mkCircle c a r2
      pure (l.flatMap fun g => (spots 2).map fun (x, y) => g.point (.turn x y))
    | .torus c a R r => do
      let g ← Curve.mkCircle c a 1
      let k := (← rootOf "a torus's axis" (a.dot a)).inv
      -- Even a lemon too narrow to reach any of the other directions contains the equator
      -- of radius `R + r`, which is positive for every proper torus.
      pure ((spots 2 ++ spots 64 ++ [(1, 0)]).filterMap fun (x, y) =>
        let rho := R + r * x
        if rho.sign > 0 then some (c + (g.point (.turn x y) - c).smul rho + a.smul (k * r * y)) else none)
    | .egg c u v w =>
      let l : List (Rat × Rat × Rat) := [(3/5, 4/5, 0), (2/3, 2/3, 1/3), (-2/7, 3/7, 6/7), (1/9, -4/9, 8/9), (-6/11, -2/11, -9/11), (2/15, 14/15, -1/3)]
      pure (l.map fun (x, y, z) => c + u.smul (Surd.ofRat x) + v.smul (Surd.ofRat y) + w.smul (Surd.ofRat z))
    | .plate c u w s => do
      let up := u.cross w
      pure [c + up.smul (s * (← rootOf "a plate's half axis" (u.dot u / up.dot up)))]
    | .husk c u v w long s => do
      if v.isZero then return ← unsupported "an elliptic cylinder's parallel with no edges is not measured"
      -- We sample it around its middle.
      let r := (← rootOf "a spheroid's radius" (u.dot u)) + s * (← rootOf "a spheroid's half axis" (if long then w.dot w else u.dot u))
      let g ← Curve.mkCircle c w (r * r)
      pure ((spots 2).map fun (x, y) => g.point (.turn x y))
    | .quad c a p q s => do
      -- Only a quadric closed at both ends, a spheroid, has no edges. We sample it around its middle.
      if s.sign ≥ 0 then return none else
        let h := -(q / (2 * s))
        let g ← Curve.mkCircle (c + a.smul h) a (p + q * h + s * h * h)
        pure ((spots 2).map fun (x, y) => g.point (.turn x y))
    | .spun c a q => do
      if q.crossesAxis then
        return ← unsupported "a turned conic's face that reaches its axis is not measured"
      -- Only a revolved ellipse has no edges otherwise. We sample it around its profile.
      if (4 * q.xx * q.yy - q.xy * q.xy).sign ≤ 0 then return none else
        let .circle _ _ u w _ ← Curve.mkCircle c a 1 | return ← unsupported "a turned conic has no profile"
        let (g, _) ← Surf.profile c a q u
        pure ((spots 2 ++ spots 64).filterMap fun (x, y) =>
          let d := g.point (.turn x y) - c
          let rho := d.dot u
          if rho.sign > 0 then some (c + (d - u.smul rho) + (u.smul (3 / 5) + w.smul (4 / 5)).smul rho) else none)
    | .lathe .. => return ← unsupported "a turned cubic's face with no edges is not measured"
    -- Planes, cylinders, saddles and cones have no bounded face without edges.
    | .plane .. | .cyl .. | .tube .. | .trough .. | .wall .. | .saddle .. | .cone .. | .horn .. => return none
    | .eave .. | .bead .. => return none
  match points.findSome? fun p =>
    faceAt rule surfs.length i fun j => ((surfs[j]?).map fun t => told (t.side p)).join with
  | some f => return f
  | none => return ← unsupported s!"no clear point found on a {s.kind}"

/-- `latheApart surfs rule i s edges` is whether a part of the turned cubic `s`, numbered `i`, that closes on the axis at both
of its ends and has none of the boundary's `edges` on it is a face, and if so, which way it faces.

A turned cubic has other parts, which can have edges while this one has none. It is the only surface here that can: every other
kind is of one piece, or its pieces are without end each. A cubic
crosses the axis at no more than three places, and is on the side of positive distances between two of them at most once, so
there is one such part or none. As no edge is on it, one point of it decides it. -/
def latheApart (surfs : List Surf) (rule : Rule) (i : Nat) (s : Surf) (edges : List Edge) : Res (Option Bool) := do
  let .lathe c a o v w b := s | return none
  let rho := Poly.trim [o.1, b * w.1, v.1, w.1]
  -- Where these places are no roots, nothing measures the face.
  let .ok poles := solved (rho.degree + 1) rho | return none
  let poles := sortBy Surd.lt poles
  let some (x, y) := (poles.zip (poles.drop 1)).find? fun (x, y) => (rho.eval ((x + y) / 2)).sign > 0 | return none
  let on ← (edges.filter fun e => e.uses.any (·.surf = i)).mapM fun e => do
    let .circle m _ _ _ r2 := e.curve | return none
    return Surf.latheAt o v w b (← rootOf "a turned cubic's circle" r2) (a.dot (m - c) / a.dot a)
  let some on := on.mapM id | refuse .unsupported "a turned cubic with a part that closes, and an edge that is not told to be off it" [.surf s]
  if on.any fun t => x.lt t && t.lt y then return none
  let g ← Curve.mkCircle c a 1
  let points := ([(1, 2), (1, 3), (2, 5)] : List (Rat × Rat)).flatMap fun (k, n) =>
    let t := x + (y - x) * Surd.ofRat (k / n)
    let h := o.2 + t * (b * w.2 + t * (v.2 + t * w.2))
    (spots 2).map fun (co, si) => c + (g.point (.turn co si) - c).smul (rho.eval t) + a.smul h
  match points.findSome? fun p => faceAt rule surfs.length i fun j => ((surfs[j]?).map fun t => told (t.side p)).join with
  | some f => return f
  | none => refuse .unsupported s!"no clear point found on a {s.kind}" [.surf s]

/-- `between' a b` is a list of some directions between the angles `a` and `b`. -/
def between' (a b : Surd × Surd) : List (Surd × Surd) :=
  match between a b with
  | none => []
  | some m => m :: ((between a m).toList ++ (between m b).toList)

/-- A `Spot` is a vertex with the data that distinguishes most vertices, and the surfaces that meet there if it is
known only approximately. -/
structure Spot where
  p : P3
  box : Box
  at_ : F3
  loose : Option (List Surf) := none

def Spot.same (a b : Spot) : Bool := (a.box.meet b.box).isSome && a.p == b.p

/-- `settled edges loose` is the list `edges` with each approximately known vertex moved to where other edges meet
it. That is an exactly known vertex if there is one there. -/
def settled (edges : List Edge) (loose : List (P3 × List Surf)) : List Edge :=
  if loose.isEmpty then edges else
    let spot := fun (p : P3) => (⟨p, Box.point p, P3.float p, none⟩ : Spot)
    let rough := loose.map fun (p, l) => { spot p with loose := some l }
    let spot := fun (p : P3) => let s := spot p; { s with loose := (rough.find? s.same).bind (·.loose) }
    -- Two vertices are one where the surfaces meeting at both have only one common point around them, however far
    -- apart the two came out. Where surfaces touch at the vertex, or a traced curve closes on itself, that never
    -- holds, and only their distance decides. Then it is not proved that they are one.
    let one := fun (p q : Spot) =>
      F3.len (p.at_ - q.at_) < Tol.corner ||
        let on := q.loose.getD []
        let shared := match p.loose with | none => on.filter (·.side p.p = 0) | some l => l.filter on.contains
        -- Each is no further from its true vertex than the two are apart, or a smaller gap would separate them.
        let b := p.box.join q.box
        shared.length ≥ 3 && alone shared (b.grow (max (b.hi.1 - b.lo.1) (max (b.hi.2.1 - b.lo.2.1) (b.hi.2.2 - b.lo.2.2))))
    let ends := edges.map fun e => (e, e.ends.map fun (a, b) => (spot (e.curve.point a), spot (e.curve.point b)))
    let sure := (ends.flatMap fun (_, l) => (l.map fun (p, q) => [p, q]).getD []).filter (·.loose.isNone)
    let homes := rough.foldl (fun acc p => if acc.any (one · p) then acc else acc ++ [p]) sure
    let home := fun (p : Spot) => if p.loose.isNone then p else (homes.find? (one · p)).getD p
    ends.map fun (e, l) => match l with
      | none => e
      | some (p, q) =>
        let (p', q') := (home p, home q)
        if p.same p' && q.same q' then e else { e with tips := some (p'.p, q'.p) }

/-- The places `l` on the curve of the edge `e` that lie within `e`, in order. On a whole circle they start at the first. An edge
that ends where it starts goes all the way round, and one on a crossing stays on one of its two roots. -/
def inside (e : Edge) (l : List Curve.At) : List Curve.At :=
  let turn := fun | Curve.At.turn x y | .on x y _ _ => (x, y) | .t t => (t, 0)
  let inOrder := fun (a : Surd × Surd) (l : List Curve.At) =>
    sortBy (fun x y => turnLt (turnFrom a (turn x)) (turnFrom a (turn y))) l
  match e.ends, l with
  | some (.t a, .t b), l => sortBy (fun x y => (turn x).1.lt (turn y).1) (l.filter fun x => a.lt (turn x).1 && (turn x).1.lt b)
  | some (a, b), l =>
    let beside := fun x => match a, x with | .on _ _ h _, .on _ _ k _ => h == k | _, _ => true
    inOrder (turn a) (l.filter fun x => beside x && turn x != turn a && turn x != turn b &&
      (turn a == turn b || turnLt (turnFrom (turn a) (turn x)) (turnFrom (turn a) (turn b))))
  | none, x :: rest => inOrder (turn x) (x :: rest)
  | none, [] => []

/-- `cutAt e l` is the edge `e` split at those places of `l` that lie within it. A whole circle cut at one place is also cut
at the opposite one. Where `e` has its ends moved (`settled`), its outer parts keep them, and a place at one of them is none
within `e`. -/
def cutAt (e : Edge) (l : List Curve.At) : List Edge :=
  let l := l.filter fun x => e.tips.all fun (p, q) => let r := e.curve.point x; !nearly p r && !nearly q r
  let l := (inside e l).foldr (fun x l => if l.head? == some x then l else x :: l) []
  if l.isEmpty then [e] else
    let cuts := match e.ends, l with
      | some (a, b), l => [a] ++ l ++ [b]
      | none, [.turn c s] => [.turn c s, .turn (-c) (-s), .turn c s]
      | none, l => l ++ l.take 1
    let tips := fun (i : Nat) (a b : Curve.At) => e.tips.bind fun (p, q) =>
      let first := i == 0; let last := i + 2 == cuts.length
      if first || last then some (if first then p else e.curve.point a, if last then q else e.curve.point b) else none
    (cuts.zip (cuts.drop 1)).zipIdx.map fun ((a, b), i) => { e with ends := some (a, b), tips := tips i a b }

/-- `e.middle` is the parameter of the middle of the edge `e`, or of a point between its ends elsewhere than on a line: the
point that `pick` is asked about. Its ends lie on other edges too. Only where no number is found between them, as where a
crossing's roots there are no square roots or a traced curve closes, is it an end. -/
def _root_.LeanKernel.Edge.middle (e : Edge) : Curve.At :=
  let half := Surd.ofRat (1 / 2)
  match e.curve, e.ends with
  | .line .., none => .t 0
  -- A traced edge can run on past where its closed curve starts.
  | .traced _, some (.t x, .t y) => .t (if x.lt y then (x + y) * half else x)
  | _, some (.t x, .t y) => .t ((x + y) * half)
  | _, some (.turn x y, .turn x' y') =>
    ((LeanKernel.between (x, y) (x', y')).map fun ((c, s) : Surd × Surd) => Curve.At.turn c s).getD (.turn x y)
  | g, some (.on x y high side, .on x' y' _ _) =>
    -- A crossing's edge goes counter-clockwise along the higher root, and back along the lower.
    let mid := do
      let (_, _, a) ← g.branched?
      let (c, s) ← if high then LeanKernel.between (x, y) (x', y') else LeanKernel.between (x', y') (x, y)
      let _ ← a.point c s high
      return Curve.At.on c s high none
    mid.getD (.on x y high side)
  | _, some (x, _) => x
  | _, none => .turn 1 0

/-- `e.mark` is the point of the edge `e` that `pick` is asked about. -/
def _root_.LeanKernel.Edge.mark (e : Edge) : P3 := e.curve.point e.middle

/-- `e.corners` is the list of vertices the edge `e` runs between. -/
def _root_.LeanKernel.Edge.corners (e : Edge) : List P3 :=
  match e.tips, e.ends with
  | some (a, b), _ => [a, b]
  | _, some (a, b) => [e.curve.point a, e.curve.point b]
  | _, _ => []

/-- `healed fuel l` is the list `l` of edges where faces touch, each listed twice, minus those that separate
nothing. Where one face lies on both sides of such an edge and is still in one piece, because no path along its other
edges leads round, the face continues across the line. The two faces beyond it then meet in a single edge, unless
they too are one continuing face. -/
def healed : Nat → List Edge → List Edge
  | 0, l => l
  | fuel + 1, l =>
    let isOf := fun (u v : Use) => u.surf == v.surf && u.out == v.out
    let parts := fun (e : Edge) (u : Use) =>
      let others := (l.filter fun d => d.uses.any (isOf u) && !(d.curve == e.curve && d.ends == e.ends)).map Edge.corners
      let reach := others.foldl (init := e.corners.take 1) fun got _ =>
        (others.filter (·.any got.contains)).foldl (fun got c => got ++ c.filter (!got.contains ·)) got
      (e.corners.drop 1).all reach.contains
    let twice := l.zipIdx.findSome? fun (e, i) => (l.zipIdx.drop (i + 1)).findSome? fun (d, j) =>
      if d.curve == e.curve && d.ends == e.ends then
        (e.uses.find? fun u => d.uses.contains { u with fwd := !u.fwd } && !parts e u).map (i, j, e, d, ·)
      else none
    match twice with
    | none => l
    | some (i, j, e, d, u) =>
      let left := (e.uses ++ d.uses).filter (!isOf u ·)
      let rest := (l.zipIdx.filter fun (_, k) => k != i && k != j).map (·.1)
      healed fuel (match left with | [a, b] => if isOf a b then rest else { e with uses := left } :: rest | _ => rest)

/-- What `curvesOf` finds for a pair of surfaces: a curve, the surfaces that split it besides those of the recipe, and the
places where it matters. -/
abbrev Found := Curve × List Surf × List Place

/-- The two surfaces that the curve `g` is given by, and whether `g` is all they share: not where it was traced, since a
trace covers the places of its pair alone. A curve that is given by itself, such as a line or a circle, has none. -/
def _root_.LeanKernel.Curve.pair? : Curve → Option (Surf × Surf × Bool)
  | .crossed s t _ | .tubed s t _ => some (s, t, true)
  | .traced g => some (g.a, g.b, false)
  | _ => none

/-- `shared surfs l` is the list `l` of curves with each curve that three or more surfaces have in common kept once.

A line, a circle or a conic is the same curve whichever pair of surfaces gives it, and comes here once. A crossing and a
traced curve are given by their pair, and more than one pair can find the same one, each in the places where its own two
surfaces matter. One pair keeps it, in the places of all of them: the first that has it whole, and else the first that
traced it, which then traces it again there. A pair that found nothing keeps nothing, whatever surfaces it is of. -/
def shared (surfs : List Surf) (l : List Found) : Res (List Found) := do
  let number := fun (s : Surf) => (surfs.findIdx? (· == s)).getD surfs.length
  let pairOf := fun (g : Curve) => g.pair?.map fun (s, t, whole) =>
    let (i, j) := (number s, number t)
    ((if whole then 0 else 1, min i j, max i j) : Nat × Nat × Nat)
  let sooner := fun (x y : Nat × Nat × Nat) => x.1 < y.1 || x.1 = y.1 && (x.2.1 < y.2.1 || x.2.1 = y.2.1 && x.2.2 < y.2.2)
  let owners := (l.filterMap (pairOf ·.1)).eraseDups
  if owners.length < 2 then return l
  -- The pair that keeps the curve `g`: the first of those whose two surfaces both hold it.
  let keeper := fun (g : Curve) (reach : List Place) => (pairOf g).map fun own =>
    let rivals := owners.filter (sooner · own)
    if rivals.isEmpty then own else
    let all := pieces g reach
    let knots := g.floats
    -- The pieces of a crossing where it bounds something. On a cone it does so on the nappe that it opens to alone
    -- (`Along.branched`, `Tubed.branched`), so that the opposite cone does not hold it. Where no piece is told to be on a surface,
    -- both pairs keep the curve, and the boundary does not close.
    let opens := match g with
      | .crossed _ _ a => a.flare.map fun _ => (a.c, a.k)
      | .tubed _ (.cone o b _) _ => some (o, b)
      | _ => none
    let real := (all.getD []).filter fun b => opens.all fun (o, k) => decide ((0 : Rat) < ((b.ivs - V3.of o).dot (V3.of k) : Iv).lo)
    let holds := ((rivals.flatMap fun (_, i, j) => [i, j]).eraseDups.filter fun i => i = own.2.1 || i = own.2.2 ||
      (surfs[i]?).any fun s => (all.all fun all => all.all fun b => (s.poly b.ivs).hasZero) &&
        match g with
        | .traced _ => ownsNear s knots && Arc.liesOn s knots
        | _ => real.any (ownsBox s) && match g.meets s knots with | .ok none => true | _ => false)
    (rivals.filter fun (_, i, j) => holds.contains i && holds.contains j).foldl (fun x y => if sooner y x then y else x) own
  let kept := (l.map fun x => (x, Task.spawn fun _ => keeper x.1 x.2.2)).map fun (x, k) => (x, k.get)
  let given := kept.filterMap fun ((g, _, reach), k) => if k == pairOf g then none else k.map (·, reach)
  if given.isEmpty then return l
  let mine := kept.filterMap fun (x, k) => if k == pairOf x.1 then some (x, k) else none
  -- What the keeping pair is given besides its own places.
  let more := fun (k : Nat × Nat × Nat) (own : List Place) =>
    ((given.filter (·.1 == k)).flatMap (·.2)).eraseDups.filter (!own.contains ·)
  let ownOf := fun (k : Nat × Nat × Nat) => ((l.filter fun (g, _, _) => pairOf g == some k).flatMap (·.2.2)).eraseDups
  let fresh := (given.map (·.1)).eraseDups.filter fun k => k.1 = 1 && !(more k (ownOf k)).isEmpty
  let again ← fresh.mapM fun k => do
    let (some s, some t) := (surfs[k.2.1]?, surfs[k.2.2]?) | refuse .unsupported "a traced curve of no two surfaces"
    -- Places that other pairs give need not hold this one's surfaces. `curvesOf` looks at the second again, whose own place has no planes.
    let (found, _) ← curvesOf surfs (.all []) (s, (ownOf k ++ more k (ownOf k)).filter (·.holds s)) (t, [⟨none, []⟩])
    -- Another pair may still come before this one on a curve that only the new places show.
    return found.filter fun (g, _, reach) => keeper g reach == some k
  let still := mine.filter fun (_, k) => k.all (!fresh.contains ·)
  -- A curve given away has to be kept.
  if let some (k, _) := given.find? fun (k, _) => !fresh.contains k && !still.any (·.2 == some k) then
    refuse .tooClose "surfaces that share a curve too closely to tell which of them hold it" ([surfs[k.2.1]?, surfs[k.2.2]?].filterMap (·.map .surf))
  return (still.map fun ((g, l, reach), k) => (g, l, reach ++ (k.map (more · reach)).getD [])) ++ again.flatten

/-- A place on an edge where another edge of its faces may come to it: the point, a box around it, the direction in which the
edge goes on from it, its curvature there (`Curve.bend`), and the edge's faces. At an end of the edge that direction leads into
it, and `stop` holds. Elsewhere the edge goes on both ways. The edge is the one numbered `edge`. -/
structure Tip where
  edge : Nat
  p : P3
  box : Box
  way : P3
  bend : Thunk (Option P3)
  uses : List Use
  stop : Bool

/-- The place `x` on the edge `e`, which is numbered `i`. It is an end of it if `stop` holds, and its last end if `back` does. -/
def Tip.at_ (i : Nat) (e : Edge) (stop back : Bool) (x : Curve.At) : Tip :=
  let p := e.curve.point x
  let d := e.curve.way x
  ⟨i, p, Box.point p, if back then -d else d, Thunk.mk fun _ => e.curve.bend x, e.uses, stop⟩

/-- `pinches surfs tips i e l` is the places within the edge `e`, numbered `i`, at which one of its faces is pinched, as another
edge of that face comes to it there from the side of `e` on which the face lies. The other edge may end there, or touch `e` and
go on. The face may be in two parts there, which have only the point in common, so it is a vertex. An edge that comes from the
other side belongs to a body that touches `e` from outside.

Here `l` is the places within `e` where a surface meets its curve, and `tips` the places on all the edges. An edge that touches
`e` is on the side to which it curves more. Where that does not tell the two apart, the flag returned holds, and the number of
parts of the face is not known. -/
def pinches (surfs : List Surf) (tips : List Tip) (i : Nat) (e : Edge) (l : List Curve.At) : List Curve.At × Bool :=
  let isOf := fun (u v : Use) => u.surf == v.surf && u.out == v.out
  let reach := match e.curve, e.ends with
    | .line .., some (a, b) => some ((Box.point (e.curve.point a)).join (Box.point (e.curve.point b)))
    | _, _ => none
  let on := e.uses.filterMap (surfs[·.surf]?)
  let own := l.map fun x => let p := e.curve.point x; (x, p, Box.point p)
  let found := tips.filterMap fun t => do
    let shared := e.uses.filter fun u => t.uses.any (isOf u)
    if t.edge = i || shared.isEmpty || !reach.all (fun r => (r.meet t.box).isSome) || on.any (fun s => (s.sideIv t.box.ivs).isSome) then none
    let x ← ((own.find? fun (_, p, b) => (b.meet t.box).isSome && p == t.p).map (·.1)).orElse fun _ =>
      if t.stop then e.curve.at? t.p else none
    -- Two edges can lie apart on one curve, as two arcs of a circle do.
    if (inside e [x]).isEmpty then none
    let way := e.curve.way x
    let along := (way.cross t.way).isZero
    -- Edges that go on through one point in two directions are of two bodies that cross there in no more than it.
    if !t.stop && !along then none
    let sides := shared.filterMap fun u => (surfs[u.surf]?).map fun s =>
      -- Seen from outside, a face lies to the left of its edges.
      let left := let d := (s.grad t.p).cross way; if u.out == u.fwd then d else -d
      if !along then some (left.dot t.way).sign else if left.isZero then none else do
        let k := (left.dot ((← t.bend.get) - (← e.curve.bend x))).sign
        if k = 0 then none else some k
    return (x, sides.any (· == some 1), sides.any (·.isNone))
  ((found.filter (·.2.1)).map (·.1), found.any fun (_, sure, unsure) => unsure && !sure)

/-- `narrowed tab rule asked met` is the curves `met` of the pairs `asked` of surfaces of the table `tab`, each only in those
parts of the solid where both surfaces of its pair may bound it (`cells`), since an edge between their faces runs nowhere else.
Most curves of a solid with many surfaces have no such part and are left out. A crossing or a traced curve that has one keeps
its places, which more than one pair may share (`shared`). With them come the parts, or none where it does not look. -/
def narrowed (tab : Table) (rule : Rule) (asked : List ((Surf × List Place) × (Surf × List Place))) (met : List (List Found)) :
    List Found × List Cell :=
  let surfs := tab.map (·.1)
  -- Conics are soon compared with every surface, and a single crossing can take longer than this whole look. So it is taken
  -- wherever there is one, with a bound that grows with their number.
  let long := (met.map fun l => l.countP (·.1.pair?.isSome)).sum
  let parts := if long = 0 || fewSurfs tab then none else match (tab.flatMap fun (_, l) => l.map (·.box)).mapM id with
    | some (b :: rest) => cells surfs rule (2 ^ 16 * long * surfs.length) (rest.foldl Box.join b)
    | _ => none
  match parts with
  | none => (met.flatten, [])
  | some parts =>
    -- The parts where each surface may bound the solid, so that not all are gone through for each pair.
    let ofSurf := ((List.range surfs.length).map fun i => parts.filter (·.surfs.testBit i)).toArray
    -- The surfaces of a pair are the table's own, so how they are written tells them, with no look at their numbers.
    let find := fun (s : Surf) => surfs.findIdx? (decide <| · = s)
    let left := (asked.zip met).flatMap fun ((a, b), l) =>
      if l.isEmpty then [] else match find a.1, find b.1 with
      | some i, some j =>
        let own := (((ofSurf[i]?).getD []).filter (·.surfs.testBit j)).map (·.box)
        l.filterMap fun (g, more, reach) =>
          if g.pair?.isSome then
            if g.box?.all fun x => own.any fun b => (b.meet x).isSome then some (g, more, reach) else none
          else
            let rooms := reach.map Room.of
            let here := own.filter fun b => rooms.any (·.meets b)
            if here.isEmpty then none else some (g, more, here.map fun b => ⟨some b, []⟩)
      | _, _ => l
    (left, parts)

namespace Pairs

/-- A pair of surfaces together with the places where each one can matter. -/
abbrev Pair := (Surf × List Place) × (Surf × List Place)

/-- The same pair with the list of intersections of their places. -/
abbrev Test := Surf × Surf × List Place

/-- Two table indices checked together in a common box. -/
abbrev Job := Nat × Nat

/-- A shared search's remaining cell allowance and the cost of projecting it onto one pair. -/
structure Cost where
  spare : Nat
  spent : Job → Nat

/-- Propagate signs as in `apart`. -/
def update (tab : List Surf) (known : Array (Option Bool)) (b : Box) : Array (Option Bool) :=
  let p := b.ivs
  ((known.toList.zip tab).map fun
    | (none, s) => s.sideIv p
    | (k, _) => k).toArray

/-- A decided side, or one missing from the reduced rule with at most six other undecided sides. -/
def still (n : Nat) (tree : Tight.Tree) (known : Array (Option Bool)) : Nat → Bool :=
  let within := fun i => (known[i]?).join
  let unknown := (List.range n).filter fun i => (within i).isNone
  let used := (tree.cut within).used
  fun i => (within i).isSome ||
    (!used.contains i && (unknown.filter fun j => j != i).length ≤ 6)

/-- Visit a box once for all active pairs. The two children get the same unresolved
pairs and the same signs. Each such pair pays for both child searches. -/
def visit (tab : List Surf) (tree : Tight.Tree) :
    Nat → Nat → Array (Option Bool) → Box → List Job → Option Cost
  | 0, _, _, _, _ | _, 0, _, _, _ => none
  | fuel + 1, cap + 1, known, b, jobs => do
    let known := update tab known b
    let quiet := still tab.length tree known
    let next := jobs.filter fun (i, j) => !(quiet i || quiet j)
    if next.isEmpty then return ⟨cap, fun _ => 1⟩
    let [l, r] := b.halves | none
    let x ← visit tab tree fuel cap known l next
    let y ← visit tab tree fuel x.spare known r next
    return ⟨y.spare, fun j => if next.contains j then 1 + x.spent j + y.spent j else 1⟩

/-- The indices consulted by `apart` for a surface pair. -/
def turns (tab turn : List Surf) : List Nat :=
  tab.zipIdx.filterMap fun (s, i) => if turn.contains s then some i else none

/-- The box of the unique common place, if any. -/
def single : Test → Option Box
  | (_, _, [p]) => p.box
  | _ => none

/-- The indices of the two surfaces of a test whose only common place has just this box. -/
def job? (tab : List Surf) (box : Box) (x : Test) : Option Job := do
  guard (single x = some box)
  let [i, j] := turns tab [x.1, x.2.1] | none
  return (i, j)

/-- Share the search only across single places spanning the common box.
A pair counts as decided only within the 4096 cells that `quiet` allows for a place (`marked`). -/
def marks? (tab : List Surf) (rule : Rule) (todo : List Test) : Option (Box × List Job × Cost) := do
  let b :: bs := todo.filterMap single | none
  let box := bs.foldl Box.join b
  let jobs := todo.filterMap (job? tab box)
  -- Spend at most two per-place allowances on the batch. Require at least twice
  -- that many pairs and cap the work for their membership tests at each node.
  if jobs.length < 4 || jobs.length > 128 then none else
    let cost ← visit tab rule.tree 40 8192 (Array.replicate tab.length none) box jobs
    return (box, jobs, cost)

/-- Whether a shared search covered this test within the per-place budget. -/
def marked (tab : List Surf) (box : Box) (jobs : List Job) (cost : Cost) (x : Test) : Bool :=
  (job? tab box x).any fun j => jobs.contains j && cost.spent j ≤ 4096

/-- Pairs still needing a check after the analytic intersection tests. -/
def ready : Pair → Bool
  | ((a, _), (b, _)) =>
    !(crossings a b matches .ok (some _)) && !(Surf.crossed a b matches .ok _) &&
    !(Surf.crossed b a matches .ok _) && !(Surf.ringed a b matches .ok _) &&
    !(Surf.ringed b a matches .ok _)

/-- The places common to the two surfaces. -/
def test : Pair → Test
  | ((a, l), (b, m)) => (a, b, l.flatMap fun p => m.filterMap p.meet)

/-- Every common place has a box in which the two surfaces give no edge. -/
def quiet (tab : List Surf) (rule : Rule) (x : Test) : Bool :=
  x.2.2.all fun p => p.box.any (Brep.apart tab rule [x.1, x.2.1] [x.1, x.2.1] p.planes 4096)

/-- Whether to collect meetings before trying each pair separately. Even if all
pairs need a test, this limits collection to 1,024 × 8 × 8 place intersections.
The table bound also limits the signs examined at each shared node. -/
def fits (tab : List Surf) (left : List Pair) : Bool :=
  (tab.drop 128).isEmpty && (left.drop 1024).isEmpty &&
    left.all fun ((_, l), (_, m)) => (l.drop 8).isEmpty && (m.drop 8).isEmpty

/-- Try a shared certificate for eligible pairs, then `quiet` for each miss. -/
def batched (tab : List Surf) (rule : Rule) (left : List Pair) : Bool :=
  let todo := (left.filter ready).map test
  match marks? tab rule todo with
  | none => todo.any fun x => !quiet tab rule x
  | some (box, jobs, cost) => todo.any fun x => !(marked tab box jobs cost x || quiet tab rule x)

/-- Whether any remaining pair lacks a certificate of irrelevance. Large inputs are
tested pair by pair, up to the first one that lacks it, without materialising all meetings first. -/
def floats (tab : List Surf) (rule : Rule) (left : List Pair) : Bool :=
  if fits tab left then batched tab rule left
  else left.any fun p => ready p && !quiet tab rule (test p)

end Pairs

/-- `assemble tab rule asked left met` is the boundary of the recipe over the surfaces of the table `tab` that `rule` gives, where
`met` is what `curvesOf` gives for each of the pairs `asked`, in order. The table's other pairs are `left`: no edge lies on
their curves (`tabled`). -/
def assemble (tab : Table) (rule : Rule) (asked left : List ((Surf × List Place) × (Surf × List Place)))
    (met : List (List (Curve × List Surf × List Place) × Bool)) : Res Brep := do
  let surfs := tab.map (·.1)
  -- One circle is given as an ellipse by a surface with elliptic sections, and as a circle by others.
  let (curves, parts) := narrowed tab rule asked (met.map (·.1))
  let curves := curves.map fun (g, l) => (g.rounded, l)
  -- We keep each curve once. Their enclosures usually show that two curves are distinct.
  let curves := (curves.map fun g => let k := g.1.key; ((k, k.2.map (Iv.ofSurd ·)), g)).foldl (init := []) fun acc (k, g) =>
    let same := fun (j : (Option Arc × List Surd) × List Iv) => (j.2.zip k.2).all (fun (a, b) => (a - b).hasZero) && j.1 == k.1
    if acc.any (same ·.1) then acc.map fun (j, h) => (j, if same j then (h.1, h.2.1 ++ g.2.1, h.2.2 ++ g.2.2) else h) else (k, g) :: acc
  let rooms := tab.map (·.2.map Room.of)
  let found ← ((← shared surfs (curves.map (·.2))).map fun (g, more, reach) =>
    Task.spawn fun _ => edgesOf tab rooms rule g more reach parts).mapM Task.get
  -- A vertex that no root gives is placed at a nearby rational, within the interval that isolates its root. It is
  -- exact where it lies on every surface through it, as it then is that root. Only the others are moved to where
  -- other edges meet them: two exact vertices are two, however near.
  let rough := (found.flatMap (·.2.1)).filter fun (p, on) => on.isEmpty || on.any fun s => !(s.poly p).isZero
  let edges := settled (found.flatMap (·.1)) rough
  let places := (edges.zip (found.flatMap fun (l, _, m) => l.map fun _ => m)).map fun (e, m) =>
    (e, inside e m)
  -- Where an edge with more than two faces ends on another edge of one of those faces, that edge belongs to two
  -- bodies, or to one body that touches itself there, and we split it.
  let many := (edges.filter (·.uses.length > 2)).flatMap fun f =>
    ((f.ends.map fun (a, b) => [f.curve.point a, f.curve.point b]).getD []).map (·, f.uses)
  -- Where a face is pinched at an end of another of its edges, or where another touches it, the edge has a vertex too.
  let tips := places.zipIdx.flatMap fun ((e, l), i) =>
    ((e.ends.map fun (a, b) => [Tip.at_ i e true false a, Tip.at_ i e true true b]).getD []) ++ l.map (Tip.at_ i e false false)
  let split := (places.zipIdx.map fun ((e, l), i) => Task.spawn fun _ =>
    let (pinched, unsure) := pinches surfs tips i e l
    let more := many.filterMap fun ((p, l) : P3 × List Use) =>
      if l.any fun u => e.uses.any fun v => u.surf == v.surf && u.out == v.out then e.curve.at? p else none
    -- Two rims of a face that meet at one point do not divide it, so a whole circle with one such place stays whole.
    let one := (inside e pinched).eraseDups.length < 2
    (cutAt e (if e.ends.isNone && more.isEmpty && one then [] else pinched ++ more), unsure)).map Task.get
  let edges := split.flatMap (·.1)
  -- An edge where more than two faces meet becomes one edge per pair of them.
  let edges := edges.flatMap fun e => (byTwos e.uses).map fun l => { e with uses := l }
  let edges := if many.isEmpty then edges else healed edges.length edges
  let bare := tab.zipIdx.filter fun (_, i) => !edges.any fun e => e.uses.any (·.surf = i)
  let whole ← bare.filterMapM fun ((s, places), i) => do
    return (← wholeAt surfs rule i s places).map (i, ·)
  let apart ← (tab.zipIdx.filter fun (_, i) => !bare.any (·.2 = i)).filterMapM fun ((s, _), i) => do
    return (← latheApart surfs rule i s edges).map (i, ·)
  -- Where a vertex is not exact, or floats moved it (`settled`), the boundary is approximate. So it is where two edges of a
  -- face touch, and which side of each the other is on is not told. Two surfaces whose curves were traced count unless it is
  -- shown that nowhere both of them bound the solid, so that no edge lies on such a curve. A pair that was left out counts as one
  -- that was traced, if it would have been, unless the closer look that the traced ones get shows the same.
  let idlePair := fun ((a, b) : (Surf × List Place) × (Surf × List Place)) =>
    (a.2.flatMap fun p => b.2.filterMap p.meet).all fun p => p.box.any (Brep.apart surfs rule [a.1, b.1] [a.1, b.1] p.planes 4096)
  let floats := split.any (·.2) || !rough.isEmpty || (edges.any fun e => e.curve matches .traced _ || e.tips.isSome) ||
    ((asked.zip met).any fun (p, _, traced) => traced && !idlePair p) ||
    Pairs.floats surfs rule left
  return ⟨surfs, edges, whole ++ apart, if floats then .approximate else .exact⟩

/-- `bearing surfs rule work b` is the numbers of the surfaces of `surfs` that may bound the solid somewhere in the box `b`, and
the pairs of numbers of those that may do so at one place, the smaller first. All others are shown not to: in each cell of the box
either their sides are decided, or the recipe does not depend on them (`Tight.told`).

A cell is halved no further where only one surface is left or where all that is left is known already. Surfaces that touch are never
told apart by halving, and the polynomials of some surfaces are large. So the cells are halved a few times first, then more often,
as long as that takes no more than `work` numbers in the polynomials of all cells together for each pair of surfaces: the more
pairs, the more there is to leave out. The answer is that of the last round that was finished. -/
def bearing (surfs : List Surf) (rule : Rule) (work : Nat) (b : Box) : List Nat × List (Nat × Nat) :=
  let weight := fun (sheets : Array (Option Tight.Sheet)) => sheets.foldl (fun n s => n + (s.map (·.numbers)).getD 0) 0
  -- What is found in a cell halved up to `deep` times, added to what is known, with what is left of the work.
  let rec go : Nat → Tight.Tree → (Rat × Rat × Rat) × Array (Option Tight.Sheet) → Nat × List Nat × List (Nat × Nat) →
      Nat × List Nat × List (Nat × Nat)
    | deep, tree, (size, sheets), (work, ones, twos) =>
      if work = 0 then (work, ones, twos) else
      let (tree, sheets) := Tight.told tree sheets
      let left := tree.used.mergeSort
      let ones' := left.filter (!ones.contains ·)
      let twos' := (pairs left).filter (!twos.contains ·)
      if ones'.isEmpty && twos'.isEmpty then (work, ones, twos) else
      match deep with
      | 0 => (work, ones' ++ ones, twos' ++ twos)
      | deep + 1 =>
        if left.length ≤ 1 then (work, ones' ++ ones, twos) else
        (Tight.halves size sheets).foldl (fun found cell => go deep tree cell found) (work - 2 * weight sheets, ones, twos)
  -- Eight parts of the box are looked at side by side.
  let p := Tight.across b
  let whole := ((b.hi.1 - b.lo.1, b.hi.2.1 - b.lo.2.1, b.hi.2.2 - b.lo.2.2),
    (surfs.map fun s => some (Tight.Surf.sheet s p)).toArray)
  let cells := (List.range 3).foldl (fun l _ => l.flatMap fun (size, sheets) => Tight.halves size sheets) [whole]
  let round := fun (deep work : Nat) =>
    let found := (cells.map fun cell => Task.spawn fun _ => go deep rule.tree cell (work / 8, [], [])).map Task.get
    found.foldl (fun (left, ones, twos) (n, o, t) =>
      (min left n, o.filter (!ones.contains ·) ++ ones, t.filter (!twos.contains ·) ++ twos)) (work, [], [])
  let numbers := List.range surfs.length
  let all := pairs numbers
  let rec more : List Nat → List Nat × List (Nat × Nat) → List Nat × List (Nat × Nat)
    | [], known => known
    | deep :: rest, known =>
      match round deep (work * all.length) with
      | (0, _, _) => known
      | (_, found) => more rest found
  more [3, 9, 15, 21] (numbers, all)

/-- `tabled solid` is the recipe `solid` over its numbered surfaces, as `Solid.number` gives it with no limit, the pairs of these
whose curves are looked for, and the pairs that are left out.

A surface that is shown to bound nothing in the solid's extent (`bearing`) has no regions left, so that it has no curve to find
and splits no edge. A tool that is closed off far outside what it cuts has several. A pair of surfaces that are shown to bound the
solid nowhere together is left out, as no edge lies on their curves. The chord that cuts off the cap of an arc in a turned outline
is of this kind beside the surfaces of another tool.

Where there are fewer than ten surfaces, or fewer than three that are no planes, no pair is left out: their curves are few or found
at once, and Lean's kernel can compute the boundary of such a solid only without this look at its parts. -/
def tabled (solid : Solid) :
    Table × Rule × List ((Surf × List Place) × (Surf × List Place)) × List ((Surf × List Place) × (Surf × List Place)) :=
  let (tab, rule) := solid.number (some ⟨none, []⟩) []
  -- What each surface's own regions tell is found once, and not for each pair.
  let held := List.map fun ((s, l) : Surf × List Place) => (s, l.filter (·.holds s))
  match if fewSurfs tab then none else solid.extent with
  | none => (tab, rule, pairs (held tab), [])
  | some b =>
    let (ones, twos) := bearing (tab.map (·.1)) rule 16384 b
    let tab := tab.zipIdx.map fun ((s, l), i) => (s, if ones.contains i then l else [])
    let of := fun (tab : Table) (asked : Bool) =>
      ((pairs tab.zipIdx).filter fun ((_, i), (_, j)) => twos.contains (i, j) == asked).map fun ((a, _), (b, _)) => (a, b)
    (tab, rule, of (held tab) true, of tab false)

/-- `makeAs solid` is the boundary of the recipe `solid`, built at its own size. -/
def makeAs (solid : Solid) : Res Brep := do
  let (tab, rule, asked, left) := tabled solid
  let surfs := tab.map (·.1)
  let met ← (asked.map fun (a, b) => Task.spawn fun _ => curvesOf surfs rule a b).mapM Task.get
  assemble tab rule asked left met

/-- `binade size` is the power of two `k` with `k ≤ size < 2k`. -/
def binade (size : Rat) : Rat :=
  let e := (size.num.toNat.log2 : Int) - size.den.log2
  let k : Rat := (2 : Rat) ^ e
  if size < k then k / 2 else k

/-- `b.scaledBack k` is the boundary `b` of a solid scaled by `1 / k`, scaled by `k` back to that solid's own size. -/
def scaledBack (b : Brep) (k : Rat) : Res Brep := do
  let up := fun (p : P3) => p.smul (Surd.ofRat k)
  let surf := fun (s : Surf) => do
    match ← (Solid.prim [(s, false)] none).scaled (Surd.ofRat k) with
    | .prim [(s, _)] _ => return s
    | _ => refuse .unsupported "a surface that is not one surface when it is scaled"
  let curve := fun (g : Curve) => (do match g with
    | .line p v => return .line (up p) (up v)
    | .circle c a u w r2 => return .circle (up c) a (up u) (up w) (r2 * Surd.ofRat (k * k))
    | .ellipse c u w => return .ellipse (up c) (up u) (up w)
    | .beside c u w s => return .beside (up c) (up u) (up w) s
    | .bow c u w back => return .bow (up c) (up u) (up w) back
    | .cube c v w b => return .cube (up c) (up v) (up w) b
    | .crossed s t _ => do let (s, t) := (← surf s, ← surf t); return .crossed s t (← Surf.crossed s t)
    | .tubed s t _ => do let (s, t) := (← surf s, ← surf t); return .tubed s t (← Surf.ringed s t)
    | .traced g => return .traced ⟨← surf g.a, ← surf g.b, g.knots.map fun (p, v) => (up p, up v)⟩ : Res Curve)
  return ⟨← b.surfs.mapM surf,
    ← b.edges.mapM fun e => do
      return { e with curve := ← curve e.curve, tips := e.tips.map fun (p, q) => (up p, up q) },
    b.whole, b.exactness⟩

/-- `makeSized s` is the boundary of the recipe `s`, or the reason this kernel does not build it, with the exactness
of how it was found. It reads no note's mark, so it is meant for a recipe without notes: `make` gives the boundary of
any recipe, and lowers its mark to that of the notes.

We build it at one fixed size, whatever its own, by scaling by a power of two, which is exact, and then scale it
back. So what is decided in floating point is decided relative to the size of the solid, and a scaled copy of a solid
gives the same solid. -/
def makeSized (s : Solid) : Res Brep := do
  if let some why := s.no then throwThe Refusal why
  let b :: more := s.boxes | makeAs s
  let b := more.foldl Box.join b
  let k := binade (max (b.hi.1 - b.lo.1) (max (b.hi.2.1 - b.lo.2.1) (b.hi.2.2 - b.lo.2.2))) / 16
  if k ≤ 0 || k = 1 then return ← makeAs s
  (← (makeAs (← s.scaled (Surd.ofRat (1 / k)))).mapError (·.atSize (Surd.ofRat k) s)).scaledBack k

/-- `endless s` is the refusal of the recipe `s`, which is not shown to have an end (`Solid.bounded`), about the surfaces
of the parts it finds no end for (`Solid.endlessSurfs`). -/
def endless (s : Solid) : Refusal :=
  let l := s.endlessSurfs
  let part := if l.isEmpty then "" else s!": no end is found for the part bounded by {surfsTold l}"
  { kind := .unclosed, why := s!"the solid is not shown to have an end{part}; cut it off, for instance by `∩` with a block",
    operands := l.map .surf }

/-- `makeScaled s` is the boundary of the recipe `s` (`makeSized`), built with boxes that are shown to hold what matters of its parts
(`Solid.owned`), so that no part is cut short by its box. Where the kernel builds no boundary with those, it is built with the boxes that `s` gives, and is then no
more exact than `approximate`, since nothing shows that they hold the parts. -/
def makeScaled (s : Solid) : Res Brep :=
  let t := s.owned
  if t.boxes = s.boxes then makeSized s else
    match if t.bounded then makeSized t else .error default with
    | .ok b => .ok b
    | .error _ => (makeSized s).map fun b => { b with exactness := b.exactness.min .approximate }

/-- `checked s` refuses the recipe `s` where a part of it is refused or bounded by a surface that is not proper
(`Solid.no`), and, as `unclosed`, where it is not shown to have an end (`Solid.bounded`), about the surfaces of the
parts it finds no end for (`Solid.endlessSurfs`). -/
def checked (s : Solid) : Res Unit := do
  if let some why := s.no then throwThe Refusal why
  unless s.bounded do throwThe Refusal (endless s)

/-- `makeUnbounded s` is the boundary of the recipe `s`, as `make` builds it, without its test that `s` has an end
(`Solid.bounded`). It is for the kernel's own calls on a part it builds, which may go on without end, as the part
that `Solid.boxed` finds a box for does. -/
def makeUnbounded (s : Solid) : Res Brep := do
  let b ← makeScaled s.bare
  return { b with exactness := b.exactness.min s.exactness }

/-- `make s` is the boundary of the recipe `s`, or the reason this kernel does not build it. A recipe that is not shown
to have an end (`Solid.bounded`) is refused, as `unclosed` (`checked`). The notes in `s` change nothing but its
exactness, which is the least of how it was found (`makeScaled`) and of the mark of every note in `s`
(`Solid.exactness`). -/
def make (s : Solid) : Res Brep := do
  checked s
  makeUnbounded s

/-! ### A memo of the curves -/

/-- What `curvesOf` gives. -/
abbrev Curves := Res (List (Curve × List Surf × List Place) × Bool)

/-- Two surfaces as a table holds them, each with its regions: all that `curvesOf` reads. Keys are equal only where they
are written alike, number for number, since `curvesOf` writes its curves from its arguments as they are written. -/
structure Memo.Key where
  a : Surf × List Place
  b : Surf × List Place
deriving DecidableEq

section Hash

/-! The surfaces and numbers of a key get no `Hashable` instance of their own: their `==` compares numbers however
they are written, and a hash by how they are written would not agree with it. -/

/-- A hash of a rational number, from its numerator and denominator. -/
private def hashRat (q : Rat) : UInt64 := mixHash (hash q.num) (hash q.den)

/-- A hash of a number by how it is written: its terms, and for a root, its parts. -/
private def hashSurd : Surd → UInt64
  | .flat x => x.terms.foldl (fun h (n, q) => mixHash h (mixHash (hash n) (hashRat q))) 11
  | .ext a b r => mixHash (hashSurd a) (mixHash (hashSurd b) (hashSurd r))

/-- A hash of a point by how its coordinates are written. -/
private def hashP3 (p : P3) : UInt64 := mixHash (hashSurd p.x) (mixHash (hashSurd p.y) (hashSurd p.z))

/-- A hash of a region by how its box and its planes are written. -/
private def hashPlace (p : Place) : UInt64 :=
  let box := (p.box.map fun b => [b.lo.1, b.lo.2.1, b.lo.2.2, b.hi.1, b.hi.2.1, b.hi.2.2].foldl
    (fun h q => mixHash h (hashRat q)) 3).getD 5
  p.planes.foldl (fun h (n, d) => mixHash h (mixHash (hashP3 n) (hashSurd d))) box

/-- A hash of a surface with its regions: the surface's kind and where it is placed (`Surf.frame`), and its regions. -/
private def hashSide (s : Surf × List Place) : UInt64 :=
  let (o, l) := s.1.frame
  let surf := l.foldl (fun h v => mixHash h (hashP3 v)) (mixHash (hash s.1.kind) (hashP3 o))
  s.2.foldl (fun h p => mixHash h (hashPlace p)) surf

/-- A key hashes by how its surfaces and regions are written, so keys that are equal, compared by structure, hash
alike. -/
instance : Hashable Memo.Key := ⟨fun k => mixHash (hashSide k.a) (hashSide k.b)⟩

end Hash

/-- A memo of `curvesOf`, which a caller keeps from one boundary to the next: what it gave for each key, with the number
of the step that last read or wrote it, the latest the largest. It keeps at most `limit` answers, and drops those that
were read or written longest ago first. -/
structure Memo where
  /-- How many answers it keeps at most. -/
  limit : Nat
  /-- The answers, each with the step that last read or wrote it. -/
  map : Std.HashMap Memo.Key (Nat × Curves) := {}
  /-- The number of steps so far. -/
  step : Nat := 0

/-- `m.Sound` holds when each answer of the memo `m` is what `curvesOf` gives for its key. -/
def Memo.Sound (m : Memo) : Prop :=
  ∀ (k : Memo.Key) (n : Nat) (v : Curves), m.map[k]? = some (n, v) → v = curvesOf [] (.all []) k.a k.b

/-- `m.keep l` is the memo `m` with the answers `l`, in order, each read or written at a new step. Where it then holds
more than `m.limit` answers, those of the earliest steps are dropped. -/
def Memo.keep (m : Memo) (l : List (Memo.Key × Curves)) : Memo :=
  let (map, step) := l.foldl (fun (map, step) (k, v) => (map.insert k (step, v), step + 1)) (m.map, m.step)
  if map.size ≤ m.limit then { m with map, step } else
    -- Each answer has a step of its own, so exactly `limit` of them are at or after the `limit`-th latest.
    let last := ((map.toList.map (·.2.1)).mergeSort (· ≥ ·))[m.limit - 1]?.getD step
    { m with map := map.filter fun _ (n, _) => m.limit > 0 && n ≥ last, step }

/-- `m.find surfs rule k` is a task that gives what `curvesOf surfs rule` gives for the key `k`: the answer of the memo
`m` where it has one, and else a new task that finds it. -/
def Memo.find (m : Memo) (surfs : List Surf) (rule : Rule) (k : Memo.Key) : Task Curves :=
  match m.map[k]? with
  | some (_, v) => .pure v
  | none => Task.spawn fun _ => curvesOf surfs rule k.a k.b

/-- `makeAsWith m solid` is `makeAs solid`, with what `curvesOf` gives read from the memo `m` where it has it, and the
memo with what this boundary needed. -/
def makeAsWith (m : Memo) (solid : Solid) : Res (Brep × Memo) := do
  let (tab, rule, asked, left) := tabled solid
  let surfs := tab.map (·.1)
  let keys := asked.map fun (a, b) => (⟨a, b⟩ : Memo.Key)
  -- As in `makeAs`, the first pair that is refused, in order, gives the refusal.
  let met ← (keys.map (m.find surfs rule)).mapM Task.get
  return (← assemble tab rule asked left met, m.keep (keys.zip (met.map .ok)))

/-- `makeSizedWith m s` is `makeSized s`, built as `makeAsWith` builds it, with the memo it gives. -/
def makeSizedWith (m : Memo) (s : Solid) : Res (Brep × Memo) := do
  if let some why := s.no then throwThe Refusal why
  let b :: more := s.boxes | makeAsWith m s
  let b := more.foldl Box.join b
  let k := binade (max (b.hi.1 - b.lo.1) (max (b.hi.2.1 - b.lo.2.1) (b.hi.2.2 - b.lo.2.2))) / 16
  if k ≤ 0 || k = 1 then return ← makeAsWith m s
  let (b, m) ← (makeAsWith m (← s.scaled (Surd.ofRat (1 / k)))).mapError (·.atSize (Surd.ofRat k) s)
  return (← b.scaledBack k, m)

/-- `makeScaledWith m s` is `makeScaled s`, built as `makeAsWith` builds it, with the memo it gives. -/
def makeScaledWith (m : Memo) (s : Solid) : Res (Brep × Memo) :=
  let t := s.owned
  if t.boxes = s.boxes then makeSizedWith m s else
    match if t.bounded then makeSizedWith m t else .error default with
    | .ok b => .ok b
    | .error _ => (makeSizedWith m s).map fun (b, m) => ({ b with exactness := b.exactness.min .approximate }, m)

/-- `makeWith m s` is `make s`, with the curves of pairs of surfaces that the memo `m` holds read from it rather than
found again, and the memo with the curves this boundary needed. The memo's keys are the surfaces and regions at the
size the boundary is built at, after `make` scales the recipe. -/
def makeWith (m : Memo) (s : Solid) : Res (Brep × Memo) := do
  checked s
  let (b, m) ← makeScaledWith m s.bare
  return ({ b with exactness := b.exactness.min s.exactness }, m)

/-- `b.closed` is whether every edge of `b` has as many faces on one side as on the other. -/
def closed (b : Brep) : Bool :=
  b.edges.all fun e => 2 * (e.uses.filter (·.fwd)).length = e.uses.length

end Brep
end LeanKernel
