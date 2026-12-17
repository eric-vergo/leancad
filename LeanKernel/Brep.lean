/-
A recipe made into its boundary: faces on surfaces, each bounded by edges that lie on it.

Every curve two surfaces cross in is cut where a third meets it. Along a piece between two
cuts no surface changes sides, so one point of it tells the piece: on each surface that holds
it, the boundary is there to its left, to its right, both or neither, and it is an edge where
the two differ. (`cadrs/lean/BRep/Trim.lean`: one decision a piece.) The sides are told at a
point a step off the edge as small as one likes, by the signs of exact jets.
-/
import LeanKernel.Solid
namespace LeanKernel

/-- An edge's part in a face: the face's surface, whether the face looks out of that surface,
and whether the edge runs the curve's way with the face on its left, seen from outside. -/
structure Use where
  surf : Nat
  out : Bool
  fwd : Bool
deriving BEq, DecidableEq, Repr, Inhabited

/-- A piece of a curve between two places; a whole circle where there are none. -/
structure Edge where
  curve : Curve
  ends : Option (Curve.At × Curve.At)
  uses : List Use
  /-- Where its ends are, if they are known only nearly: the corners they share with others. -/
  tips : Option (P3 × P3) := none
deriving Repr, Inhabited

structure Brep where
  surfs : List Surf
  edges : List Edge
  /-- The whole surfaces that are faces, with no edge: balls and rings. -/
  whole : List (Nat × Bool)
deriving Repr, Inhabited

/-- Put in order by an exact test, equal ones once. -/
def insertBy {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: rest => if lt x y then x :: y :: rest else if lt y x then y :: insertBy lt x rest else y :: rest

def sortBy {α : Type} (lt : α → α → Bool) (l : List α) : List α := l.foldr (insertBy lt) []

/-- Turns in order from 0 up to a whole one. -/
def turnLt (a b : Surd × Surd) : Bool :=
  let half := fun (a : Surd × Surd) =>
    let s := a.2.sign
    if s > 0 || s = 0 && a.1.sign > 0 then 0 else 1
  let x := half a; let y := half b
  if x ≠ y then x < y else (a.1 * b.2 - a.2 * b.1).sign > 0

/-- The same of enclosures, where they tell it. -/
def turnLt? (a b : Iv × Iv) : Option Bool := do
  let sign := fun (x : Iv) => if x.lo > 0 then some true else if x.hi < 0 then some false else none
  let x ← sign a.2; let y ← sign b.2
  if x ≠ y then return x else sign (a.1 * b.2 - a.2 * b.1)

/-- Rational places round a circle, `√`-free: `n` of them to each of eight parts. -/
def spots (n : Nat) : List (Surd × Surd) :=
  ((List.range n).map fun k =>
    let t : Rat := mkRat ((2 * k + 1 : Nat) : Int) (2 * n)
    let d := 1 + t * t
    let c := (1 - t * t) / d
    let s := 2 * t / d
    [(c, s), (s, c), (-c, s), (-s, c), (c, -s), (s, -c), (-c, -s), (-s, -c)]).flatten.map
      fun (c, s) => (Surd.ofRat c, Surd.ofRat s)

/-- A place strictly between two turns, going up from `a` to `b`. -/
def between (a b : Surd × Surd) : Option (Surd × Surd) :=
  let to := turnFrom a b
  let whole := to.2.isZero && to.1.sign > 0
  let about := fun (a : Surd × Surd) => (Iv.ofSurd a.1, Iv.ofSurd a.2)
  let near := about a; let stop := about to
  let inside := fun (m : Surd × Surd) =>
    let x := turnFrom near (about m)
    (!x.2.hasZero || turnLt (1, 0) (turnFrom a m)) && (whole || (turnLt? x stop).getD (turnLt (turnFrom a m) to))
  -- (About half way, where it is less than half a turn.)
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

/-- A number strictly between two, about half way, in as few digits as tell it from both: what is worked out there is
no longer than it must be. -/
def amid (a b : Surd) : Surd :=
  let m := (a + b) * Surd.ofRat (1 / 2)
  -- (Steps of no more than a quarter of what is between them.)
  let wide := (Iv.ofSurd (b - a)).lo
  let k : Nat := if 0 < wide then (1 / wide).ceil.toNat.log2 + 3 else 0
  let q := Surd.ofRat (mkRat ((Iv.ofSurd m).lo * (2 ^ k : Nat)).floor (2 ^ k))
  if Surd.lt a q && Surd.lt q b then q else m

namespace Brep

/-- A place with its planes as enclosures, made once: what is asked of many boxes. -/
structure Room where
  box : Option Box
  planes : List (V3 Iv × Iv)

def Room.of (a : Place) : Room := ⟨a.box, a.planes.map fun (n, d) => (V3.of n, Iv.ofSurd d)⟩
/-- Whether a box may have something of it. -/
def Room.meets (a : Room) (b : Box) : Bool :=
  (a.box.all fun x => (b.meet x).isSome) && !a.planes.any fun (n, d) => (n.dot b.ivs - d).lo > 0

/-- A curve by short pieces, a box about each: a line no further than some places go, if those have boxes, and a closed
curve all round. (How many there are tells only how much is found to be out of the way, and nothing of the solid.) None of
one followed. -/
def pieces (g : Curve) (reach : List Place) : Option (List Box) :=
  let n := 16
  let box := fun (x y z : Iv) => (⟨(x.lo, y.lo, z.lo), (x.hi, y.hi, z.hi)⟩ : Box)
  -- (Those that run into one another as one: many places may share a stretch.)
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
    -- (How far along `u`, and along `w`, a place in its plane is from `c`: `t`, and `t²` or `t⁻¹`.)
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
    -- (Below one, where its vertex is, it runs along the other asymptote, by even steps of `t⁻¹`.)
    return (merged spans).flatMap fun t =>
      if !back then (parts n t).map fun t =>
        let s := t * t
        at_ t ⟨if t.hasZero then 0 else max 0 s.lo, s.hi⟩
      else (if t.lo < 1 then (parts n (over ⟨t.lo, min t.hi 1⟩)).map fun s => at_ (over s) s else []) ++
        (if t.hi > 1 then (parts n ⟨max t.lo 1, t.hi⟩).map fun t => at_ t (over t) else [])
  | .crossed _ _ a, _ =>
    -- (Each step about the axis, as for a closed curve, on each root: how far from the mean it is, by what is under the root.)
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
  | _, some (c, u, w) =>
    let (c, u, w) := ((V3.of c : V3 Iv), (V3.of u : V3 Iv), (V3.of w : V3 Iv))
    some <| (List.range n).flatMap fun (i : Nat) =>
      -- Half a turn is told by the tangent `t` of half its angle, from -1 to 1: the cosine falls as `t` goes from zero, and
      -- the sine rises with `t` all the way.
      let t : Iv := ⟨mkRat (2 * i : Nat) n - 1, mkRat (2 * i + 2 : Nat) n - 1⟩
      let far := max (t.lo * t.lo) (t.hi * t.hi)
      let close := if t.hasZero then 0 else min (t.lo * t.lo) (t.hi * t.hi)
      let cos : Iv := ⟨(1 - far) / (1 + far), (1 - close) / (1 + close)⟩
      let sin : Iv := ⟨2 * t.lo / (1 + t.lo * t.lo), 2 * t.hi / (1 + t.hi * t.hi)⟩
      [(cos, sin), (-cos, -sin)].map fun (x, y) =>
        box (c.x + u.x * x + w.x * y) (c.y + u.y * x + w.y * y) (c.z + u.z * x + w.z * y)
  | .cube c v w b, _ => do
    -- (`t²` is how far along `v` a place in its plane is.)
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

/-- What a recipe says by as few of the sides as tell it: each is asked for only where those before it leave it open. -/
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

/-- What a recipe says where some sides are not told: an answer only if all ways agree. -/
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

/-- Whether the recipe is shown to say the same on either side of surface `i`, whichever sides of
the surfaces not told are taken. -/
def idle (rule : Rule) (within : Nat → Option Bool) (n i : Nat) : Bool :=
  if (within i).isSome then true else
    let unknown := (List.range n).filter fun j => j ≠ i && (within j).isNone
    let rec go : List Nat → (Nat → Bool) → Bool
      | [], f => rule.eval (fun j => if j = i then true else f j) = rule.eval (fun j => if j = i then false else f j)
      | k :: rest, f => go rest (fun j => if j = k then true else f j) && go rest (fun j => if j = k then false else f j)
    unknown.length ≤ 6 && go unknown fun j => (within j).getD false

/-- Whether some surfaces are shown to share no point that matters in a place, by halving its
box: the search of `lean/BRep/Search.lean` in cadrs. A box is cleared where the enclosure over
it of any one's polynomial has no zero, where it is beyond a plane, or where one of the surfaces `turn`
bounds nothing all over it, or all but one of `holders` bound nothing there (so that no edge runs
along the curve they share). `budget` boxes are looked at at most. -/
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
        let known := ((known.toList.zip tab).map fun (k, s) => k.or (s.sideIv p)).toArray
        let rests := idle rule (fun i => (known[i]?).join) n
        if turn.any rests || (holders.length ≥ 2 && (holders.filter fun i => !rests i).length ≤ 1) then some left
        else b.halves.foldl (fun left b => left.bind fun left => go fuel left known b) (some left)
  (go 40 budget (Array.replicate n none) b).isSome

/-- Whether surface `i` is the boundary where the others' sides are as given: not at all, or
with the solid within it (`some true`) or out of it. -/
def faceAt (rule : Rule) (n i : Nat) (within : Nat → Option Bool) : Option (Option Bool) :=
  match settle rule (fun j => if j = i then some true else within j) n, settle rule (fun j => if j = i then some false else within j) n with
  | some a, some b => some (if a = b then none else some a)
  -- (It may go by a side not told, and by that alone: the same on either side of this one.)
  | _, _ => if idle rule (fun j => if j = i then none else within j) n i then some none else none

def told (s : Int) : Option Bool := if s < 0 then some true else if s > 0 then some false else none

def byTwos {α : Type} : List α → List (List α)
  | x :: y :: rest => [x, y] :: byTwos rest
  | l => l.map ([·])

/-- The faces about a piece by twos, each two with nothing but solid between them: so that it can be an edge
once for each two, with a face on either side. Two that are one face going on are no edge. `before o x y` is
whether the face `x` is come to before `y`, going round the edge's way from `o`. (So the solid begins at a face
the edge runs back along and ends at the next.) Where that is not told they are one edge if there are but two. -/
def byWedge {α : Type} (before : α → α → α → Bool) (l : List (Use × α)) : Res (List Use) := do
  let goesOn := fun (u v : Use) => u.surf == v.surf && u.out == v.out
  let round : List Use := match l with
    | (_, o) :: _ :: _ :: _ => (sortBy (fun x y => before o x.2 y.2) l).map (·.1)
    | _ => []
  let twos := byTwos (match round with | u :: rest => if u.fwd then rest ++ [u] else round | [] => [])
  if round.length = l.length && twos.all (fun (l : List Use) => match l with | [u, v] => !u.fwd && v.fwd | _ => false) then
    let key := fun (l : List Use) => (l.map fun u => 2 * u.surf + u.out.toNat).headD 0
    return (sortBy (fun a b => key a < key b) (twos.filter fun (l : List Use) => match l with | [u, v] => !goesOn u v | _ => true)).flatten
  let bent := (l.map (·.1)).filter fun u => (l.filter fun v => goesOn u v.1).length < 2
  if bent.length > 2 then throw "faces that meet along an edge too closely to be told apart"
  return bent

/-- A piece's part in the faces about it, told at a point of it. -/
def usesAt (tab : List Surf) (rule : Rule) (on : List Nat) (p way : P3) : Res (List Use) := do
  let n := tab.length
  -- (Not on one whose polynomial is zero there but not its own side: a cone's other half.)
  let on := on.filter fun i => ((tab[i]?).map (·.side p)) = some 0
  -- (Each told once it is asked for: by an enclosure, where that is enough.)
  let about : V3 Iv := V3.of p
  let far : Array (Thunk (Option Bool)) := (tab.zipIdx.map fun ((s, i) : Surf × Nat) =>
    Thunk.mk fun _ => if on.contains i then none else (s.sideIv about).orElse fun _ => told (s.side p)).toArray
  let uses ← on.mapM fun i => do
    let some s := tab[i]? | throw "no such surface"
    let d := (s.grad p).cross way
    let at_ := fun (d : P3) =>
      let q := s.step p d
      -- (Each told once, however often the recipe asks for it.)
      let near : List (Nat × Option Bool) := (on.filter (· ≠ i)).filterMap fun j => (tab[j]?).map fun t => (j, told (t.sideJet q))
      faceAt rule n i fun j => match near.lookup j with
        | some side => side
        | none => (far[j]?).bind fun (t : Thunk (Option Bool)) => t.get
    match at_ d, at_ (-d) with
    | some l, some r =>
      -- (`d` is to the left of the curve's way seen from out of the surface.)
      return (match l with | some out => [((⟨i, out, out⟩ : Use), s, d)] | none => []) ++
        (match r with | some out => [(⟨i, out, !out⟩, s, -d)] | none => [])
    | _, _ => throw s!"two surfaces touch too closely to be told apart, about {p}"
  byWedge (fun (_, o) (s, a) (t, b) =>
    let turn := fun (a : P3) => (o.dot a, (o.cross a).dot way)
    -- (Where they set out alike, by which side of `b`'s surface the other bends to.)
    turnLt (turn a) (turn b) ||
      (!turnLt (turn b) (turn a) && t.sideJet (s.step p a) * ((t.grad p).dot (way.cross b)).sign < 0)) uses.flatten

/-- Which side of the surface `t` a step from `p` along `d` comes to, kept on `s`, in floats. -/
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

/-- The way out of a surface at a point nearly on it. -/
def outward (s : Surf) (p : F3) : F3 :=
  match s with
  | .torus _ _ R _ | .husk _ _ _ _ _ R => if R.sign < 0 then (s.gradF p).smul (-1) else s.gradF p
  | .spun c a q => if (Surf.turning (α := Float) a q (p - P3.float c)).1 > 0 then (s.gradF p).smul (-1) else s.gradF p
  | .lathe c a o g k b => if (Surf.lathed (α := Float) a o g k b (p - P3.float c)).1 > 0 then (s.gradF p).smul (-1) else s.gradF p
  | .eave c _ _ a => if (p - P3.float c).dot (P3.float a) > 0 then (s.gradF p).smul (-1) else s.gradF p
  | _ => s.gradF p

/-- Whether a point nearly where a surface's polynomial is zero is by the surface itself, and not by the part of its zeros
that bounds nothing: a cone's other half, or what of a ring that crosses its axis is within it. -/
def ownSheet (s : Surf) (p : F3) : Bool :=
  match s with
  | .cone c a _ => (p - P3.float c).dot (P3.float a) ≥ 0
  | .spun c a q => let (x, y, _) := Surf.turning (α := Float) a q (p - P3.float c); x * y ≤ 0
  | .lathe c a o g k b => let (x, y, _) := Surf.lathed (α := Float) a o g k b (p - P3.float c); x * y ≤ 0
  | .torus c _ R r => (Surf.twice (α := Float) c R r p ≥ 0) == (R.sign > 0)
  | _ => true

/-- The same of a piece known only nearly, in floats: that it is on the surfaces `on` is taken as
said, and of each other of them only which way it leaves it counts. -/
def usesNear (tab : List Surf) (rule : Rule) (on : List Nat) (p way : F3) : Res (List Use) := do
  let n := tab.length
  let on := on.filter fun i => (tab[i]?).any (ownSheet · p)
  let here := F3.exact p
  let far : Array (Thunk (Option Bool)) := (tab.zipIdx.map fun ((s, i) : Surf × Nat) =>
    Thunk.mk fun _ => if on.contains i then none else told (s.side here)).toArray
  let uses ← on.mapM fun i => do
    let some s := tab[i]? | throw "no such surface"
    let d := F3.unit ((outward s p).cross way)
    let at_ := fun (d : F3) => faceAt rule n i fun j =>
      if on.contains j then (tab[j]?).bind fun t => told (sideNear s t p d)
      else (far[j]?).bind fun (t : Thunk (Option Bool)) => t.get
    match at_ d, at_ (d.smul (-1)) with
    | some l, some r =>
      return (match l with | some out => [((⟨i, out, out⟩ : Use), s, d)] | none => []) ++
        (match r with | some out => [(⟨i, out, !out⟩, s, d.smul (-1))] | none => [])
    | _, _ => throw s!"two surfaces touch too closely to be told apart, about {repr p}"
  byWedge (fun (_, o) (s, a) (t, b) =>
    -- (Any number of a whole turn or more keeps their order.)
    let turn := fun (a : F3) => let x := ((o.cross a).dot way).atan2 (o.dot a); if x < -Tol.way then x + 7 else x
    let by_ := turn b - turn a
    if by_.abs > Tol.way then by_ > 0 else
      let g := (outward t p).dot (way.cross b)
      sideNear s t p a * (if g < 0 then -1 else 1) < 0) uses.flatten

/-- Whether two corners found in different ways are one, where nothing else tells. -/
def nearly (p q : P3) : Bool := F3.len (P3.float p - P3.float q) < Tol.corner

/-- A number all over a box, and how fast it goes up there along each way. -/
structure Slope where
  at_ : Iv
  d : V3 Iv

instance : Arith Slope where
  add a b := ⟨a.at_ + b.at_, a.d + b.d⟩
  sub a b := ⟨a.at_ - b.at_, a.d - b.d⟩
  mul a b := ⟨a.at_ * b.at_, a.d.smul b.at_ + b.d.smul a.at_⟩
  of a := ⟨Iv.ofSurd a, ⟨Iv.ofRat 0, Iv.ofRat 0, Iv.ofRat 0⟩⟩

/-- Whether some three of these surfaces have no more than one point in common in a box: their ways up are never in
one plane there, wherever in it each is taken. -/
def alone (l : List Surf) (b : Box) : Bool :=
  let v := b.ivs; let o := Iv.ofRat 0; let i := Iv.ofRat 1
  let up := l.map fun s => (s.poly (⟨⟨v.x, ⟨i, o, o⟩⟩, ⟨v.y, ⟨o, i, o⟩⟩, ⟨v.z, ⟨o, o, i⟩⟩⟩ : V3 Slope)).d
  up.any fun x => up.any fun y => up.any fun z => !(x.dot (y.cross z)).hasZero

/-- Pieces of one curve in turn, those that go on alike made one. -/
def joined : List (Curve.At × Curve.At × List Use) → List (Curve.At × Curve.At × List Use)
  | [] => []
  | (a, b, u) :: rest =>
    match joined rest with
    | (b', c, v) :: more => if b == b' && u = v then (a, c, u) :: more else (a, b, u) :: (b', c, v) :: more
    | [] => [(a, b, u)]

/-- The edges of one curve. It is cut also where `more` meet it: where two of one pair's curves
cross each other no third surface need pass. With them, the corners that are known only nearly. -/
def edgesOf (tab : Table) (rooms : List (List Room)) (rule : Rule) (g : Curve) (more : List Surf) (reach : List Place) : Res (List Edge × List (P3 × List Surf)) := do
  let usesAt := fun surfs rule on p way => (usesAt surfs rule on p way).mapError (s!"{·}, on the {g}")
  let usesNear := fun surfs rule on p way => (usesNear surfs rule on p way).mapError (s!"{·}, on the {g}")
  let surfs := tab.map (·.1)
  let knots := g.floats
  -- (Only the places the curve reaches tell. A line reaches a box where, for some `x` of that, `p - x` is along `v`.)
  let own : Place := ⟨g.box?, []⟩
  let line := match g with | .line p v => some ((V3.of p : V3 Iv), (V3.of v : V3 Iv)) | _ => none
  let past := fun (b : Box) => match line with
    | some (p, v) => let w := (p - b.ivs).cross v; !(w.x.hasZero && w.y.hasZero && w.z.hasZero)
    | none => false
  -- (And a surface only on such pieces of it as come to it where two others that cross in it both matter: nothing begins or
  -- ends elsewhere. One the curve may lie on is kept.)
  let all := pieces g reach
  let reach := reach.map Room.of
  let held := (all.getD []).filter fun b => reach.any (·.meets b)
  let touches := fun (s : Surf) (b : Box) => (s.poly b.ivs).hasZero
  let seen := (tab.zip rooms).zipIdx.filterMap fun (((s, l), rooms), i) =>
    let l := l.filterMap fun (a : Place) => if a.box.any past then none else own.meet a
    if l.isEmpty || all.any fun all => !(held.any fun b => touches s b && rooms.any (·.meets b)) && !all.all (touches s) then none
    else some (s, l, i)
  -- (Those it lies on, asked for once.)
  let holders := Thunk.mk fun _ => surfs.filter fun t => (all.all fun all => all.all (touches t)) &&
    match g.meets t knots with | .ok none => true | _ => false
  let near := fun (s : Surf) (l : List Place) => do
    match g.meets s knots with
    | .ok m => return (m.map (·.map (·, none)), false)
    | .error why =>
      -- Where a surface it lies on crosses this one in flat curves, it meets it in their planes.
      let found := holders.get.findSome? fun t => match crossings t s with
        | .ok (some l) => do
          let flats ← l.mapM fun h => h.frame?.map fun (c, u, w) => let n := u.cross w; Surf.plane n (n.dot c)
          let m ← flats.mapM fun f => (g.meets f).toOption.join
          some (m.flatten.filter fun a => (s.poly (g.point a)).isZero)
        | _ => none
      if let some m := found then return (some (m.map (·, none)), false)
      -- No root says where: then nearly.
      match (l.map (·.box)).mapM id with
      | some (b :: rest) => let m ← g.meetsNear s (rest.foldl Box.join b); return (m, m.isSome)
      | _ => throw s!"{why} [{g} / {s.told}]"
  let met ← seen.mapM fun (s, l, i) => do return (i, s, ← near s l)
  let rough := (met.filterMap fun (_, _, m, rough) => if rough then m else none).flatten
  let cutters := met.filterMap fun (_, s, m, _) => m.map fun m => (s, m.map (·.1))
  let met := met.map fun (i, s, m, rough) => (i, s, if rough then some [] else m)
  let on := met.filterMap fun (i, _, m) => if m.isNone then some i else none
  let cuts := (met.filterMap fun (_, _, m) => m).flatten
  let cuts := cuts ++ ((← more.mapM fun (s : Surf) => g.meets s knots).filterMap id).flatten.map (·, none)
  -- (A corner no root tells is left to one that is told by roots, or to one before it, where the two are one: which is
  -- told by their numbers. Only on a followed curve, which has none, is it told by how near they are.)
  let same := fun (x y : Curve.At × Option (Bool × Num)) => match x.2, y.2 with
    | some (far, a), some (far', b) => far == far' && a.cmp b = 0
    | _, _ => nearly (g.point x.1) (g.point y.1)
  let sure := if rough.isEmpty then [] else cuts.map fun (x, _) => (x, match g with | .traced _ => none | _ => some x.num)
  let rough := (rough.foldl (fun acc x => if sure.any (same x) || acc.any (same x) then acc else x :: acc) []).map (·.1)
  let cuts := cuts.map (·.1) ++ rough
  -- (Each with the surfaces that meet there: those the curve lies on, and what cuts it.)
  let along := on.filterMap (surfs[·]?)
  let through := fun (x : Curve.At) => (along ++ met.filterMap fun (_, s, _) => if (cutters.any fun (t, l) => t == s && l.contains x) then some s else none)
  let loose := rough.map fun x => (g.point x, through x)
  let tips := met.filterMap fun (_, s, m) =>
    match m, s, g with
    | none, .cone c _ _, .line p v | none, .horn c _ _ _, .line p v => some (Curve.At.t (v.dot (c - p) / v.dot v))
    | _, _, _ => none
  -- (Out of reach of any two that cross in it there is nothing to ask.)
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
        throw "the solid goes on without end"
      let parts ← (ts.zip rest).mapM fun (a, b) => do
        return (Curve.At.t a, Curve.At.t b, ← use (.t (amid a b)))
      return ((joined parts).filterMap fun (a, b, u) => if u.isEmpty then none else some ⟨g, some (a, b), u, none⟩, loose)
    | _, _ =>
      if !(← use (.t 1)).isEmpty then throw "the solid goes on without end"
      return ([], [])
  | .crossed sa sb a =>
    let number := fun (s : Surf) => surfs.findIdx? (· == s)
    let own := [number sa, number sb].filterMap id
    if !((on.take 2).all own.contains) || on.length < 2 then return ([], [])
    let some backs := a.backs | throw "where a crossing's roots are one is no square root"
    let same := fun (x y : Turn) => (x.1 - y.1).isZero && (x.2 - y.2).isZero
    -- (Its corners: where it is cut, on the root it is on there; where the roots are one, turning back or crossing, on both; and on
    -- a loop with none of those, at a turn of it.)
    let cut := cuts.filterMap fun | .on c s h _ => some ((c, s), if backs.any (same (c, s) ·.1) then none else some h) | _ => none
    let loops : List (Turn × Option Bool) :=
      if !backs.isEmpty then [] else if a.root.isNone then [((1, 0), some true)]
      else if ((a.under 1 0).1.sign > 0) then [((1, 0), some true), ((1, 0), some false)] else []
    let corners := (cut ++ backs.map (fun (x : Turn × Bool) => (x.1, (none : Option Bool))) ++ loops).foldl (fun (acc : List (Turn × Option Bool)) (t, h) =>
      if acc.any fun (t', h') => same t t' && h == h' then acc else acc ++ [(t, h)]) []
    -- (From each, every way it leaves: along a root, on one side where the roots are one there.)
    let leaves := corners.flatMap fun (t, h) => match h with
      | some r => [(t, r, (none : Option Bool))]
      | none =>
        if backs.any fun (t', cross) => cross && same t t' then [(t, true, some true), (t, false, some false)]
        else let r : Bool := decide ((a.under t.1 t.2).2.sign > 0); [(t, r, some r)]
    let parts ← leaves.mapM fun (t, r, side) => do
      let some (t', h') := Along.next corners t r | throw "a crossing's piece that comes to no corner"
      let some (m : Turn) := (if r then between t t' else between t' t) | throw "no place found between two corners of a crossing"
      let (some p, some way) := (a.at m.1 m.2 r, a.way m.1 m.2 r) | throw "a crossing that is not there between two corners"
      let i := (V3.of p : V3 Iv)
      -- (On a cone, only what is out from its apex the way it opens is of it: a piece at the apex or on its other half is none.)
      let sheet : Bool := a.flare.isNone || decide (((p - a.c).dot a.k).sign > 0)
      let u ← if !sheet then pure [] else if reach.any (·.meets ⟨(i.x.lo, i.y.lo, i.z.lo), (i.x.hi, i.y.hi, i.z.hi)⟩) then usesAt surfs rule on p way else pure []
      return (Curve.At.on t.1 t.2 r side, Curve.At.on t'.1 t'.2 r (if h'.isNone then some (!r) else none), (u : List Use))
    let l : List Edge := parts.filterMap fun (x, y, u) => if u.isEmpty then none else some ⟨g, some (x, y), u, none⟩
    -- (Each end with the surfaces that meet there.)
    let at_ := fun (x : Curve.At) => along ++ met.filterMap fun (_, s, _) =>
      if cutters.any fun (t, l) => t == s && l.any (g.point · == g.point x) then some s else none
    return (l, l.flatMap fun e => (e.ends.map fun (x, y) => [x, y].map fun x => (g.point x, at_ x)).getD [])
  | .traced h =>
    let number := fun (s : Surf) => surfs.findIdx? (· == s)
    let own := [number h.a, number h.b].filterMap id
    -- (Where three share it, it is followed once.)
    if !((on.take 2).all own.contains) || on.length < 2 then return ([], [])
    let ts := cuts.filterMap fun | .t t => some (Surd.float t) | _ => none
    let ts := ((0 :: h.size.toFloat :: ts).toArray.qsort (· < ·)).toList
    -- (Cuts by several at one corner are one cut.)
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
    return (l, l.flatMap fun e => (e.ends.map fun (a, b) => [a, b].map fun x => (g.point x, through x)).getD [])
  | .circle .. | .ellipse .. | .beside .. =>
    let ts := sortBy turnLt (cuts.filterMap fun | .turn c s => some (c, s) | _ => none)
    match ts with
    | [] =>
      let u ← use (.turn 1 0)
      return (if u.isEmpty then [] else [⟨g, none, u, none⟩], [])
    | first :: rest =>
      let parts ← (ts.zip (rest ++ [first])).mapM fun (a, b) => do
        let some m := between a b | throw "no place found between two cuts of a circle"
        return (Curve.At.turn a.1 a.2, Curve.At.turn b.1 b.2, ← use (.turn m.1 m.2))
      match joined parts with
      | [(_, _, u)] => return (if u.isEmpty then [] else [⟨g, none, u, none⟩], [])
      | (a, b, u) :: more =>
        -- (The last goes on into the first where they are alike.)
        let parts := match more.getLast? with
          | some (c, _, v) => if u = v then (c, b, u) :: more.dropLast else (a, b, u) :: more
          | none => (a, b, u) :: more
        return (parts.filterMap fun (a, b, u) => if u.isEmpty then none else some ⟨g, some (a, b), u, none⟩, loose)
      | [] => return ([], [])

/-- The curves of two surfaces, where both their sides can matter. -/
def curvesOf (tab : List Surf) (rule : Rule) (a b : Surf × List Place) : Res (List (Curve × List Surf × List Place)) := do
  let places := (a.2.flatMap fun p => b.2.filterMap p.meet).filter fun p => !p.flat &&
    [a.1, b.1].all fun s =>
      -- (Nothing of a surface is in a box that is all within it or all out of it.)
      p.box.all (fun b => (s.sideIv b.ivs).isNone) && match s with
        | .plane n d => p.opens n d
        | _ => true
  if places.isEmpty then return []
  let found := crossings a.1 b.1
  match found with
  | .ok (some l) =>
    -- (Each with the planes of the others it may cross.)
    let flats := l.map fun g => g.frame?.map fun (c, u, w) => let n := u.cross w; Surf.plane n (n.dot c)
    let all := flats.filterMap id
    -- (In one plane, circles are cut by each other's balls.)
    let rounds := l.filterMap fun | .circle c _ _ _ r2 => some (Surf.sphere c r2) | _ => none
    return (l.zip flats).map fun (g, own) => match own with
      | none =>
        -- (And lines by each other, where they cross.)
        let across := l.filterMap fun h => match g, h with
          | .line p v, .line q w =>
            let n := v.cross w
            if n.isZero || !(n.dot (q - p)).isZero then none else let n := n.cross w; some (Surf.plane n (n.dot q))
          | _, _ => none
        (g, across, places)
      | some own => (g, all.filter (fun p => (p.same own).isNone) ++
          (if all.all fun p => (p.same own).isSome then rounds.filter fun b => (g.meets b).toOption.any (·.isSome) else []), places)
  | _ =>
    let why := match found with
      | .error e => e
      | _ => "they cross in no line, circle or ellipse"
    let places := places.filter fun p => !p.bare
    if places.isEmpty then return []
    -- (What is followed of a spheroid's parallel is not shown to be all there is, and finding nothing is not that nothing is there.)
    if [a.1, b.1].any (· matches .husk .. | .plate .. | .eave .. | .bead .. | .spun .. | .lathe ..) then throw s!"{a.1.told} and {b.1.told}: where they cross is not told"
    -- (A cylinder and a surface of the second degree, or a cone and a ball, cross in a curve that is told exactly.)
    match (Surf.crossed a.1 b.1).map (a.1, b.1, ·) <|> (Surf.crossed b.1 a.1).map (b.1, a.1, ·) with
    | .ok (s, t, al) => return [(.crossed s t al, [], places)]
    | .error _ =>
    match places.mapM (·.box) with
    | some (box :: rest) =>
      let arcs := traced a.1 b.1 (rest.foldl Box.join box)
      return (arcs.filter fun g => (box :: rest).any fun b => (b.meet g.box).isSome).map fun g => (.traced g, [], places)
    | _ => throw s!"{a.1.told} and {b.1.told}: {why}"

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: rest => rest.map (x, ·) ++ pairs rest

/-- A face with no edge is a whole ball or ring: one point of it tells. -/
def wholeAt (surfs : List Surf) (rule : Rule) (i : Nat) (s : Surf) : Res (Option Bool) := do
  let points ← match s with
    | .sphere c r2 => do
      -- (Round three ways, as one may lie along another surface.)
      let l ← [vec 0 0 1, vec 1 0 0, vec 2 2 1].mapM fun a => Curve.mkCircle c a r2
      pure (l.flatMap fun g => (spots 2).map fun (x, y) => g.point (.turn x y))
    | .torus c a R r => do
      let g ← Curve.mkCircle c a 1
      let k := (← rootOf "a torus's axis" (a.dot a)).inv
      pure ((spots 2 ++ spots 64).filterMap fun (x, y) =>
        let rho := R + r * x
        if rho.sign > 0 then some (c + (g.point (.turn x y) - c).smul rho + a.smul (k * r * y)) else none)
    | .egg c u v w =>
      let l : List (Rat × Rat × Rat) := [(3/5, 4/5, 0), (2/3, 2/3, 1/3), (-2/7, 3/7, 6/7), (1/9, -4/9, 8/9), (-6/11, -2/11, -9/11), (2/15, 14/15, -1/3)]
      pure (l.map fun (x, y, z) => c + u.smul (Surd.ofRat x) + v.smul (Surd.ofRat y) + w.smul (Surd.ofRat z))
    | .plate c u w s => do
      let up := u.cross w
      pure [c + up.smul (s * (← rootOf "a plate's half axis" (u.dot u / up.dot up)))]
    | .husk c u v w long s => do
      if v.isZero then return none
      -- (Round its middle.)
      let r := (← rootOf "a spheroid's radius" (u.dot u)) + s * (← rootOf "a spheroid's half axis" (if long then w.dot w else u.dot u))
      let g ← Curve.mkCircle c w (r * r)
      pure ((spots 2).map fun (x, y) => g.point (.turn x y))
    | .quad c a p q s => do
      -- (Only one closed at both ends has no edge: a spheroid, about its middle.)
      if s.sign ≥ 0 then pure [] else
        let h := -(q / (2 * s))
        let g ← Curve.mkCircle (c + a.smul h) a (p + q * h + s * h * h)
        pure ((spots 2).map fun (x, y) => g.point (.turn x y))
    | .spun c a q => do
      -- (Only an ellipse's has none, about its section.)
      if (4 * q.xx * q.yy - q.xy * q.xy).sign ≤ 0 then pure [] else
        let .circle _ _ u w _ ← Curve.mkCircle c a 1 | return none
        let (g, _) ← Surf.profile c a q u
        pure ((spots 2 ++ spots 64).filterMap fun (x, y) =>
          let d := g.point (.turn x y) - c
          let rho := d.dot u
          if rho.sign > 0 then some (c + (d - u.smul rho) + (u.smul (3 / 5) + w.smul (4 / 5)).smul rho) else none)
    | _ => pure []
  match points.findSome? fun p =>
    faceAt rule surfs.length i fun j => ((surfs[j]?).map fun t => told (t.side p)).join with
  | some f => return f
  | none => if points.isEmpty then return none else throw s!"no clear point found on a {s.kind}"

/-- Some places between two turns. -/
def between' (a b : Surd × Surd) : List (Surd × Surd) :=
  match between a b with
  | none => []
  | some m => m :: ((between a m).toList ++ (between m b).toList)

/-- A corner with what tells most of them apart, and the surfaces that meet there if it is known only nearly. -/
structure Spot where
  p : P3
  box : Box
  at_ : F3
  loose : Option (List Surf) := none

def Spot.same (a b : Spot) : Bool := (a.box.meet b.box).isSome && a.p == b.p

/-- The edges with each corner that is known only nearly put where others meet it: at one known
exactly if there is one there. -/
def settled (edges : List Edge) (loose : List (P3 × List Surf)) : List Edge :=
  if loose.isEmpty then edges else
    let spot := fun (p : P3) => (⟨p, Box.point p, P3.float p, none⟩ : Spot)
    let rough := loose.map fun (p, l) => { spot p with loose := some l }
    let spot := fun (p : P3) => let s := spot p; { s with loose := (rough.find? s.same).bind (·.loose) }
    -- (One where the surfaces that meet at both have but one point in common about them, however far apart they came out.
    -- Where surfaces touch at the corner, or a followed curve comes round to itself, that is never so, and how near the
    -- two are is all that tells: it is not shown that they are one.)
    let one := fun (p q : Spot) =>
      F3.len (p.at_ - q.at_) < Tol.corner ||
        let on := q.loose.getD []
        let shared := match p.loose with | none => on.filter (·.side p.p = 0) | some l => l.filter on.contains
        -- (Each is no further from the corner it stands for than the two are apart, or they would be told apart by less.)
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

/-- An edge cut at those of some points that are within it. -/
def cutAt (e : Edge) (l : List P3) : List Edge :=
  let turn := fun | Curve.At.turn x y | .on x y _ _ => (x, y) | .t t => (t, 0)
  let l := if e.tips.isSome then [] else l.filterMap e.curve.at?
  let inOrder := fun (a : Surd × Surd) (l : List Curve.At) =>
    sortBy (fun x y => turnLt (turnFrom a (turn x)) (turnFrom a (turn y))) l
  let cuts : List Curve.At := match e.ends, l with
    | some (.t a, .t b), l =>
      [.t a] ++ sortBy (fun x y => (turn x).1.lt (turn y).1) (l.filter fun x => a.lt (turn x).1 && (turn x).1.lt b) ++ [.t b]
    | some (a, b), l =>
      let within := fun x => x != a && x != b && turnLt (turnFrom (turn a) (turn x)) (turnFrom (turn a) (turn b))
      [a] ++ inOrder (turn a) (l.filter within) ++ [b]
    -- (A whole circle cut at one place is cut at the other end of it too.)
    | none, x :: rest =>
      let (c, s) := turn x
      let l := inOrder (c, s) (x :: rest)
      let l := if l.length = 1 then [x, .turn (-c) (-s)] else l
      l ++ l.take 1
    | none, [] => []
  if cuts.length ≤ 2 then [e] else (cuts.zip (cuts.drop 1)).map fun (a, b) => { e with ends := some (a, b) }

/-- The corners an edge runs between. -/
def _root_.LeanKernel.Edge.corners (e : Edge) : List P3 :=
  match e.tips, e.ends with
  | some (a, b), _ => [a, b]
  | _, some (a, b) => [e.curve.point a, e.curve.point b]
  | _, _ => []

/-- Edges where faces touch, each there twice, less those that part nothing: where one face is on both sides and
is still of one piece, for no way leads round along its other edges, it goes on over the line, and the two
faces beyond it meet in one edge, if they are not one that goes on as well. -/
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

/-- The boundary of a recipe at the size it is. -/
def makeAs (solid : Solid) : Res Brep := do
  let (tab, rule) := solid.number (some ⟨none, []⟩) []
  let surfs := tab.map (·.1)
  let curves := (← ((pairs tab).map fun (a, b) => Task.spawn fun _ => curvesOf surfs rule a b).mapM Task.get).flatten
  -- (Each once. That two are not one their enclosures tell mostly.)
  let curves := (curves.map fun g => let k := g.1.key; ((k, k.2.map (Iv.ofSurd ·)), g)).foldl (init := []) fun acc (k, g) =>
    let same := fun (j : (Option Arc × List Surd) × List Iv) => (j.2.zip k.2).all (fun (a, b) => (a - b).hasZero) && j.1 == k.1
    if acc.any (same ·.1) then acc.map fun (j, h) => (j, if same j then (h.1, h.2.1 ++ g.2.1, h.2.2 ++ g.2.2) else h) else (k, g) :: acc
  let rooms := tab.map (·.2.map Room.of)
  let found ← (curves.map fun (_, g, more, reach) => Task.spawn fun _ => edgesOf tab rooms rule g more reach).mapM Task.get
  let edges := settled (found.flatMap (·.1)) (found.flatMap (·.2))
  -- Where an edge of more faces than two ends on another of one of them, that one is of two bodies, or of one
  -- that meets itself there: it is cut.
  let many := (edges.filter (·.uses.length > 2)).flatMap fun f =>
    ((f.ends.map fun (a, b) => [f.curve.point a, f.curve.point b]).getD []).map (·, f.uses)
  let edges := if many.isEmpty then edges else edges.flatMap fun e =>
    cutAt e ((many.filter fun (_, l) => l.any fun u => e.uses.any fun v => u.surf == v.surf && u.out == v.out).map (·.1))
  -- (An edge that more than two faces meet along is as many as there are twos of them.)
  let edges := edges.flatMap fun e => (byTwos e.uses).map fun l => { e with uses := l }
  let edges := if many.isEmpty then edges else healed edges.length edges
  let bare := surfs.zipIdx.filter fun (_, i) => !edges.any fun e => e.uses.any (·.surf = i)
  let whole ← bare.filterMapM fun (s, i) => do return (← wholeAt surfs rule i s).map (i, ·)
  return ⟨surfs, edges, whole⟩

/-- The power of two that a size is from one up to two times of. -/
def binade (size : Rat) : Rat :=
  let e := (size.num.toNat.log2 : Int) - size.den.log2
  let k : Rat := (2 : Rat) ^ e
  if size < k then k / 2 else k

/-- The boundary of a recipe, or why this kernel does not make it. It is made at one size whatever its own, by a power
of two, which is exact, and put back: so what is told in floating point is told by how large a thing is beside the solid,
and a solid made larger or smaller is the same solid. -/
def make (s : Solid) : Res Brep := do
  if let some why := s.no then throw why
  let b :: more := s.boxes | makeAs s
  let b := more.foldl Box.join b
  let k := binade (max (b.hi.1 - b.lo.1) (max (b.hi.2.1 - b.lo.2.1) (b.hi.2.2 - b.lo.2.2))) / 16
  if k ≤ 0 || k = 1 then return ← makeAs s
  let b ← makeAs (← s.scaled (Surd.ofRat (1 / k)))
  let up := fun (p : P3) => p.smul (Surd.ofRat k)
  let surf := fun (s : Surf) => do
    match ← (Solid.prim [(s, false)] none).scaled (Surd.ofRat k) with
    | .prim [(s, _)] _ => return s
    | _ => throw "a surface scaled"
  let curve := fun (g : Curve) => (do match g with
    | .line p v => return .line (up p) (up v)
    | .circle c a u w r2 => return .circle (up c) a (up u) (up w) (r2 * Surd.ofRat (k * k))
    | .ellipse c u w => return .ellipse (up c) (up u) (up w)
    | .beside c u w s => return .beside (up c) (up u) (up w) s
    | .bow c u w back => return .bow (up c) (up u) (up w) back
    | .cube c v w b => return .cube (up c) (up v) (up w) b
    | .crossed s t _ => do let (s, t) := (← surf s, ← surf t); return .crossed s t (← Surf.crossed s t)
    | .traced g => return .traced ⟨← surf g.a, ← surf g.b, g.knots.map fun (p, v) => (up p, up v)⟩ : Res Curve)
  return ⟨← b.surfs.mapM surf,
    ← b.edges.mapM fun e => do
      return { e with curve := ← curve e.curve, tips := e.tips.map fun (p, q) => (up p, up q) },
    b.whole⟩

/-- Every edge has as many faces on its one side as on its other. -/
def closed (b : Brep) : Bool :=
  b.edges.all fun e => 2 * (e.uses.filter (·.fwd)).length = e.uses.length

end Brep
end LeanKernel
