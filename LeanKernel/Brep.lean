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

/-- The turn from `a` to `b`. -/
def turnFrom (a b : Surd × Surd) : Surd × Surd :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 - a.2 * b.1)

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
  -- (About half way, where it is less than half a turn.)
  let half : Option (Surd × Surd) := if to.2.sign ≤ 0 then none else
    let x := Iv.ofSurd (a.1 + b.1); let y := Iv.ofSurd (a.2 + b.2)
    let len := Iv.sqrtHi ((x * x + y * y).hi)
    let at_ := fun (x y : Rat) =>
      let t := y / (len + x)
      let t := mkRat (t * (10 ^ 30 : Nat)).floor (10 ^ 30)
      let d := 1 + t * t
      ((1 - t * t) / d, 2 * t / d)
    let (c, s) := if x.lo ≥ 0 then at_ x.lo y.lo else let (c, s) := at_ (-x.lo) (-y.lo); (-c, -s)
    let m := (Surd.ofRat c, Surd.ofRat s)
    let z := turnFrom a m
    if turnLt (1, 0) z && turnLt z to then some m else none
  if half.isSome && !((spots 1 ++ spots 2 ++ spots 4).any fun m => let x := turnFrom a m; turnLt (1, 0) x && turnLt x to) then half else
  [1, 2, 4, 16, 64, 1024].findSome? fun n => (spots n).find? fun m =>
    let x := turnFrom a m
    !(x.2.isZero && x.1.sign > 0) && (whole || turnLt x to)

namespace Brep

/-- What a recipe says where some sides are not told: an answer only if all ways agree. -/
def settle (rule : Rule) (within : Nat → Option Bool) (n : Nat) : Option Bool :=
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
def faceAt (rule : Rule) (n i : Nat) (within : Nat → Option Bool) : Option (Option Bool) := do
  let a ← settle rule (fun j => if j = i then some true else within j) n
  let b ← settle rule (fun j => if j = i then some false else within j) n
  return if a = b then none else some a

def told (s : Int) : Option Bool := if s < 0 then some true else if s > 0 then some false else none

/-- A piece's part in the faces about it, told at a point of it. -/
def usesAt (tab : List Surf) (rule : Rule) (on : List Nat) (p way : P3) : Res (List Use) := do
  let n := tab.length
  -- (Not on one whose polynomial is zero there but not its own side: a cone's other half.)
  let on := on.filter fun i => ((tab[i]?).map (·.side p)) = some 0
  let far := tab.zipIdx.map fun (s, i) => if on.contains i then none else told (s.side p)
  let uses ← on.mapM fun i => do
    let some s := tab[i]? | throw "no such surface"
    let d := (s.grad p).cross way
    let at_ := fun (d : P3) =>
      let q := s.step p d
      faceAt rule n i fun j =>
        if on.contains j then (tab[j]?).bind fun t => told (t.sideJet q) else (far[j]?).join
    match at_ d, at_ (-d) with
    | some l, some r =>
      -- (`d` is to the left of the curve's way seen from out of the surface.)
      return if l = r then [] else
        (match l with | some out => [⟨i, out, out⟩] | none => []) ++
        (match r with | some out => [⟨i, out, !out⟩] | none => [])
    | _, _ => throw s!"two surfaces touch too closely to be told apart, about {p}"
  return uses.flatten

/-- Pieces of one curve in turn, those that go on alike made one. -/
def joined : List (Curve.At × Curve.At × List Use) → List (Curve.At × Curve.At × List Use)
  | [] => []
  | (a, b, u) :: rest =>
    match joined rest with
    | (b', c, v) :: more => if b = b' && u = v then (a, c, u) :: more else (a, b, u) :: (b', c, v) :: more
    | [] => [(a, b, u)]

/-- The edges of one curve. It is cut also where `more` meet it: where two of one pair's curves
cross each other no third surface need pass. -/
def edgesOf (tab : Table) (rule : Rule) (g : Curve) (more : List Surf) : Res (List Edge) := do
  let surfs := tab.map (·.1)
  -- (Only the places the curve reaches tell.)
  let own : Place := ⟨g.box?, []⟩
  let seen := tab.zipIdx.filterMap fun ((s, l), i) =>
    let l := l.filterMap own.meet
    if l.isEmpty then none else some (s, l, i)
  let near := fun (s : Surf) (l : List Place) => do
    match g.meets s with
    | .ok m => return m
    | .error why =>
      let holders := surfs.filter fun t => match g.meets t with | .ok none => true | _ => false
      -- Where a surface it lies on crosses this one in flat curves, it meets it in their planes.
      let found := holders.findSome? fun t => match crossings t s with
        | .ok (some l) => do
          let flats ← l.mapM fun h => h.frame?.map fun (c, u, w) => let n := u.cross w; Surf.plane n (n.dot c)
          let m ← flats.mapM fun f => (g.meets f).toOption.join
          some (m.flatten.filter fun a => (s.poly (g.point a)).isZero)
        | _ => none
      if let some m := found then return some m
      -- (Not found, but they may be shown not to meet.)
      if l.all fun p => p.flat || (match p.box with
        | some box => apart surfs rule (s :: holders) [s] p.planes 4000 box holders
        | none => false) then return some [] else throw s!"{why} [{g} / {s.told}]"
  let met ← seen.mapM fun (s, l, i) => do return (i, s, ← near s l)
  let on := met.filterMap fun (i, _, m) => if m.isNone then some i else none
  let cuts := (met.filterMap fun (_, _, m) => m).flatten
  let cuts := cuts ++ ((← more.mapM g.meets).filterMap id).flatten
  let tips := met.filterMap fun (_, s, m) =>
    match m, s, g with
    | none, .cone c _ _, .line p v => some (Curve.At.t (v.dot (c - p) / v.dot v))
    | _, _, _ => none
  match g with
  | .line .. =>
    let ts := sortBy Surd.lt ((cuts ++ tips).filterMap fun | .t t => some t | _ => none)
    let use := fun t => usesAt surfs rule on (g.point (.t t)) (g.way (.t t))
    match ts, ts.getLast? with
    | first :: rest, some last =>
      if !((← use (first - 1)).isEmpty && (← use (last + 1)).isEmpty) then
        throw "the solid goes on without end"
      let parts ← (ts.zip rest).mapM fun (a, b) => do
        return (Curve.At.t a, Curve.At.t b, ← use ((a + b) * Surd.ofRat (1 / 2)))
      return (joined parts).filterMap fun (a, b, u) => if u.isEmpty then none else some ⟨g, some (a, b), u⟩
    | _, _ =>
      if !(← use 0).isEmpty then throw "the solid goes on without end"
      return []
  | .circle .. | .ellipse .. =>
    let ts := sortBy turnLt (cuts.filterMap fun | .turn c s => some (c, s) | _ => none)
    let use := fun (m : Surd × Surd) =>
      let p := Curve.At.turn m.1 m.2
      usesAt surfs rule on (g.point p) (g.way p)
    match ts with
    | [] =>
      let u ← use (1, 0)
      return if u.isEmpty then [] else [⟨g, none, u⟩]
    | first :: rest =>
      let parts ← (ts.zip (rest ++ [first])).mapM fun (a, b) => do
        let some m := between a b | throw "no place found between two cuts of a circle"
        return (Curve.At.turn a.1 a.2, Curve.At.turn b.1 b.2, ← use m)
      match joined parts with
      | [(_, _, u)] => return if u.isEmpty then [] else [⟨g, none, u⟩]
      | (a, b, u) :: more =>
        -- (The last goes on into the first where they are alike.)
        let parts := match more.getLast? with
          | some (c, _, v) => if u = v then (c, b, u) :: more.dropLast else (a, b, u) :: more
          | none => (a, b, u) :: more
        return parts.filterMap fun (a, b, u) => if u.isEmpty then none else some ⟨g, some (a, b), u⟩
      | [] => return []

/-- The curves of two surfaces, where both their sides can matter. -/
def curvesOf (tab : List Surf) (rule : Rule) (a b : Surf × List Place) : Res (List (Curve × List Surf)) := do
  let places := (a.2.flatMap fun p => b.2.filterMap p.meet).filter fun p => !p.flat &&
    [a.1, b.1].all fun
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
      | none => (g, [])
      | some own => (g, all.filter (fun p => (p.same own).isNone) ++
          (if all.all fun p => (p.same own).isSome then rounds.filter fun b => (g.meets b).toOption.any (·.isSome) else []))
  | _ =>
    let why := match found with
      | .error e => e
      | _ => "they cross in no line, circle or ellipse"
    if places.all fun p => (match p.box with
      | some box => apart tab rule [a.1, b.1] [a.1, b.1] p.planes 20000 box
      | none => false) then return []
    throw s!"{a.1.told} and {b.1.told}: {why}"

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
    | .quad c a p q s => do
      -- (Only one closed at both ends has no edge: a spheroid, about its middle.)
      if s.sign ≥ 0 then pure [] else
        let h := -(q / (2 * s))
        let g ← Curve.mkCircle (c + a.smul h) a (p + q * h + s * h * h)
        pure ((spots 2).map fun (x, y) => g.point (.turn x y))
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

/-- The boundary of a recipe, or why this kernel does not make it. -/
def make (solid : Solid) : Res Brep := do
  let (tab, rule) := solid.number (some ⟨none, []⟩) []
  let surfs := tab.map (·.1)
  let curves := (← (pairs tab).mapM fun (a, b) => curvesOf surfs rule a b).flatten
  let curves := curves.foldl (init := ([] : List (Curve × List Surf))) fun acc g =>
    if acc.any (g.1.same ·.1) then acc.map (fun h => if g.1.same h.1 then (h.1, h.2 ++ g.2) else h) else g :: acc
  let edges := (← curves.mapM fun (g, more) => edgesOf tab rule g more).flatten
  let bare := surfs.zipIdx.filter fun (_, i) => !edges.any fun e => e.uses.any (·.surf = i)
  let whole ← bare.filterMapM fun (s, i) => do return (← wholeAt surfs rule i s).map (i, ·)
  return ⟨surfs, edges, whole⟩

/-- Every edge has as many faces on its one side as on its other. -/
def closed (b : Brep) : Bool :=
  b.edges.all fun e => 2 * (e.uses.filter (·.fwd)).length = e.uses.length

end Brep
end LeanKernel
