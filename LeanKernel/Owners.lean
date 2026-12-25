import LeanKernel.Edit

/-!
# Which part of a recipe a face comes from

In this file we find the names of the faces at each edge of a boundary, and of each face. A surface can be written in
several parts of a recipe, and a part whose own shape reaches a point need not bound the solid there: another part may
cover it, or it may have been cut away. So we look at two points beside the edge, one just inside of the solid and one just
outside, and go through the recipe with both. A part gives its name where it holds the first and not the second, and
where that is so for each union, intersection and difference around it too, the other way round in what is cut away. The two
points are off the edge by an arbitrarily small amount (`Surf.sideJet`), so no size of a neighbour matters.

Along an edge, parts can end and others begin that are flush with them. We look within each piece into which the surfaces
of the parts there cut the edge (`Edge.middles`).

Where that is not told, as beside a curve that was followed in floating point, a name is only a possible one, and is kept
apart (`Naming.maybe`), so that nothing is picked by it.

## Main definitions

* `LeanKernel.Naming`: the names of a face at an edge.
* `LeanKernel.Brep.edgeNaming`: the names of the faces at each edge, and those that they may have.
* `LeanKernel.Brep.edgeNames`, `LeanKernel.Brep.faceNames`: the names of the faces at each edge, and of each face.
* `LeanKernel.Solid.facesCalled`: the faces that a recipe has for one name.

## Tags

name, face, edge, provenance
-/

namespace LeanKernel

/-- The names of a face at an edge: those that are shown, and those that it may have besides. -/
structure Naming where
  sure : List String := []
  maybe : List String := []
deriving BEq, Repr, Inhabited

/-- Every name of `n`, also those that are not shown. -/
def Naming.all (n : Naming) : List String := n.sure ++ n.maybe

/-- The names of several stretches of one face. A name that is shown on one of them is shown. -/
def Naming.join (l : List Naming) : Naming :=
  let sure := (l.flatMap (·.sure)).eraseDups
  { sure, maybe := ((l.flatMap (·.maybe)).eraseDups).filter (!sure.contains ·) }

/-- What a part of a recipe is beside a face: whether it holds the point just inside of the solid there, and the one just
outside, where that is told, and the names that it gives the face. -/
structure Beside where
  inner : Option Bool
  outer : Option Bool
  names : Naming := {}
deriving Repr, Inhabited

namespace Beside

/-- Whether both of two things hold, where that is told. -/
def both : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- What is left of space where the part `x` is taken out. Its faces are the same, the other way round. -/
def outside (x : Beside) : Beside := { x with inner := x.inner.map not, outer := x.outer.map not }

/-- What `x` and `y` have in common. The face is one of `x` where `x` changes from the inner point to the outer one as the
whole does. Where that is not told, its names are only possible ones. -/
def meet (x y : Beside) : Beside :=
  let (i, o) := (both x.inner y.inner, both x.outer y.outer)
  let given := fun (c : Beside) => match i, o, c.inner, c.outer with
    | some i, some o, some i', some o' => if i != o && i == i' && o == o' then c.names else {}
    | some i, some o, _, _ => if i != o then { maybe := c.names.all } else {}
    | _, _, some i', some o' => if i' != o' then { maybe := c.names.all } else {}
    | _, _, _, _ => { maybe := c.names.all }
  { inner := i, outer := o, names := .join [given x, given y] }

/-- What `x` and `y` make together. -/
def join (x y : Beside) : Beside := (x.outside.meet y.outside).outside

end Beside

namespace Solid

/-- `givenBy t out far side tags around s` is what the recipe `s`, in notes with the names `tags` and `around`, is beside the
face on the surface `t` with `out` (`Use.out`), at a place that `far` tells to be outside of a box, and `side` to be inside of a
surface other than `t`. -/
def givenBy (t : Surf) (out : Bool) (far : Box → Bool) (side : Surf → Option Bool) (tags : List String)
    (around : List (Surf × List String)) : Solid → Beside
  | prim sides box =>
    if box.any far then ⟨some false, some false, {}⟩ else
    let holds := sides.map fun (u, flip) => match t.same u with
      | some opposite => let inside := (out != opposite) != flip; (some inside, some !inside)
      | none => let told := (side u).map (· != flip); (told, told)
    let (i, o) := holds.foldl (init := (some true, some true)) fun (i, o) (i', o') => (Beside.both i i', Beside.both o o')
    let own := (tags ++ t.tagsIn around).eraseDups
    ⟨i, o, match i, o with
      | some i, some o => if i == o then {} else { sure := own }
      | _, _ => { maybe := own }⟩
  | union a b => (givenBy t out far side tags around a).join (givenBy t out far side tags around b)
  | inter a b => (givenBy t out far side tags around a).meet (givenBy t out far side tags around b)
  | diff a b => (givenBy t out far side tags around a).meet (givenBy t out far side tags around b).outside
  | refused _ => ⟨some false, some false, {}⟩
  | note n s =>
    if n.named then givenBy t out far side [] n.sides s else givenBy t out far side (tags ++ n.tags) (around ++ n.sides) s

/-- `s.near box` is the surfaces of the parts of the recipe `s` that may reach into `box`, or of all where there is none. -/
def near? (box : Option Box) : Solid → List Surf
  | prim sides b => match box, b with
    | some x, some y => if (x.meet y).isSome then sides.map (·.1) else []
    | _, _ => sides.map (·.1)
  | union a b | inter a b | diff a b => near? box a ++ near? box b
  | refused _ => []
  | note _ s => near? box s

/-- `s.facesCalled a` is the surfaces that the recipe `s` gives the name `a`, each once, whichever side of it the parts are
on: what is cut out of an outline has its top in the plane of the outline's. Where there are several, the name does not tell
one face, whichever of them the boundary shows. -/
def facesCalled (s : Solid) (a : String) : List Surf :=
  (go [] [] s).foldl (fun l t => if l.any fun u => (t.same u).isSome then l else l ++ [t]) []
where
  go (tags : List String) (around : List (Surf × List String)) : Solid → List Surf
    | prim sides _ => (sides.map (·.1)).filter fun t => tags.contains a || (t.tagsIn around).contains a
    | union x y | inter x y | diff x y => go tags around x ++ go tags around y
    | refused _ => []
    | note n s => if n.named then go [] n.sides s else go (tags ++ n.tags) (around ++ n.sides) s

end Solid

/-- A box around the edge `e`, where its curve is a line or a circle. -/
def Edge.box? (e : Edge) : Option Box :=
  match e.curve, e.ends with
  | .line .., some (x, y) => some ((Box.point (e.curve.point x)).join (.point (e.curve.point y)))
  | .circle c _ _ _ r2, _ => some ((Box.point c).grow (Iv.sqrtOfSquare (.ofSurd r2)).hi)
  | _, _ => none

/-- `t.sideBeside q` is whether the point `q`, which a curve found in floating point gave, is inside the surface `t`. It is
not told where `q` is so near to `t` that rounding could decide it. -/
def Surf.sideBeside (t : Surf) (q : P3) : Option Bool :=
  let slope := (P3.float (t.grad q)).len
  if (Surd.float (t.poly q)).abs > Tol.corner * (1 + (P3.float q).len) * slope && slope > 0 then Brep.told (t.side q) else none

namespace Brep

/-- `b.namingAt s e u x` is the names of the face that the edge `e` uses as `u`, right beside the edge's point at `x`. -/
def namingAt (b : Brep) (s : Solid) (e : Edge) (u : Use) (x : Curve.At) : Naming :=
  match b.surfs[u.surf]? with
  | none => {}
  | some t =>
    let p := e.curve.point x
    let way := e.curve.way x
    -- The direction from the edge into the face (`usesAt`).
    let d := (t.grad p).cross way
    let d := if u.fwd == u.out then d else -d
    let at_ := Box.point p
    let exactly := e.tips.isNone && e.uses.all fun u => (b.surfs[u.surf]?).any (·.side p = 0)
    let far := fun (box : Box) => ((if exactly then at_ else at_.grow (1 / 1000)).meet box).isNone
    let side : Surf → Option Bool :=
      if exactly then
        let about : V3 Iv := V3.of p
        let q := t.step p d
        fun r => (r.sideIv about) <|> told (r.side p) <|> told (r.sideJet q)
      else
        let (p, d) := (P3.float p, P3.float d)
        let q := (p + d.smul (Tol.short * (1 + p.len) / d.len)).exact
        fun r => r.sideBeside q
    (Solid.givenBy t u.out far side [] [] s).names

/-- `b.edgeNaming s` is, for each edge of the boundary `b` of `s`, in the order of `Brep.edges`, the names of each face
that meets there, in the order of `Edge.uses`. A face has the names of all the parts that bound the solid there, along the
whole edge. -/
def edgeNaming (b : Brep) (s : Solid) : List (List Naming) :=
  let givers := b.faceSides.map fun (i, out) => ((i, out), (b.surfs[i]?).elim [] fun t => s.givers t out)
  b.edges.map fun e =>
    let places : Thunk (List Curve.At × Bool) := Thunk.mk fun _ =>
      let cuts := s.near? e.box?
      match e.middles cuts with
      | .ok l => (l, true)
      | .error _ => match e.middles (cuts.filter fun t => (e.curve.meets t).toBool) with
        | .ok l => (l, false)
        | .error _ => ([e.middle], false)
    e.uses.map fun u => match (givers.lookup (u.surf, u.out)).getD [] with
      | [] => {}
      -- With one part to choose from, or with the same names on all, there is nothing to find.
      | [l] => { sure := l }
      | l =>
        let (at_, whole) := places.get
        let found := Naming.join (at_.map (b.namingAt s e u))
        if whole then found else .join [found, { maybe := l.flatten.eraseDups }]

/-- `b.edgeNames s` is, for each edge of the boundary `b` of `s`, in the order of `Brep.edges`, the names of each face
that meets there, in the order of `Edge.uses`, as far as they are shown. -/
def edgeNames (b : Brep) (s : Solid) : List (List (List String)) := (b.edgeNaming s).map (·.map (·.sure))

/-- `b.faceNaming s names` is the names of each face of the boundary `b` of `s`, in the order of `Brep.faceSides`: those that
it has at its edges, which are `names` (`edgeNaming`), or, for a face without edges, those of the part whose side it is. -/
def faceNaming (b : Brep) (s : Solid) (names : List (List Naming)) : List Naming :=
  let at_ := (b.edges.zip names).flatMap fun (e, l) => e.uses.zip l
  b.faceSides.map fun (i, out) =>
    match (at_.filter fun (u, _) => u.surf = i && u.out = out).map (·.2) with
    | [] => match (b.surfs[i]?).elim [] fun t => s.givers t out with
      | [l] => { sure := l }
      | l => { maybe := l.flatten.eraseDups }
    | l => .join l

/-- `b.faceNames s` is the names of each face of the boundary `b` of `s`, in the order of `Brep.faceSides`, as far as they
are shown. -/
def faceNames (b : Brep) (s : Solid) : List (List String) := (b.faceNaming s (b.edgeNaming s)).map (·.sure)

end Brep
end LeanKernel
