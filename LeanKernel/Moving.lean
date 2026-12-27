import LeanKernel.Copies

/-!
# Parts and bodies moved, turned and copied

In this file we define the features that put a whole part, or bodies of it, in another place: a shift by a vector or by a
distance along a direction, a turn about an axis, and a copy in the new place beside the original:

    def post : Res Solid := feature do return block (vec 0 0 0) (vec 2 2 6)
    def moved : Res Solid := feature do (← post).translated (.along (vec 0 1 0) 5)
    def leaning : Res Solid := feature do (← moved).rotated .x 30
    def pair : Res Bodies := feature do (← post).duplicated (.vector (vec 10 0 0))

What is moved keeps the names of its faces and bodies, so a later feature that picks one of them follows the move. Where the
original stays, the other one is the copy `2` of it, named as a pattern of two copies names it (`Solid.numberedBy`,
`Bodies.copied`): the face `post.top` of it is `pair.2.post.top`.

A shift is exact. A turn is as exact as the cosine and sine of its angle (`Angle.ofDegrees`), and the part is marked so. Whether a body that
is moved without a copy runs into another one is not looked at (`Bodies.overlaps`). A copy that overlaps a body is refused, as in a pattern.

## Main definitions

* `LeanKernel.Shift`: a shift, by a vector or along a direction.
* `LeanKernel.Shift.copy`, `LeanKernel.Axis.turn`: the frames of a shift and of a turn.
* `LeanKernel.Solid.translated`, `LeanKernel.Solid.translatedApart`, `LeanKernel.Bodies.translated`: a part or bodies shifted.
* `LeanKernel.Solid.rotated`, `LeanKernel.Solid.rotatedApart`, `LeanKernel.Bodies.rotated`: the same for a turn.
* `LeanKernel.Solid.duplicated`, `LeanKernel.Bodies.duplicated` and those with `Around`: a copy as a body beside the original.

## Tags

move, shift, turn, rotate, copy, body
-/

namespace LeanKernel

/-- A shift of space. -/
inductive Shift where
  /-- By the vector `v`. -/
  | vector (v : P3)
  /-- By `distance` along `dir`, whose length does not matter. A distance below zero goes the other way. -/
  | along (dir : P3) (distance : Surd)
deriving Repr, Inhabited

/-- `t.copy` is what the shift `t` makes, as the copy `2`. It is refused for a direction of no length. -/
def Shift.copy : Shift → Res Copy
  | vector v => return { number := "2", o := v }
  | along dir distance => do
    if dir.isZero then refuse .invalid "a move along no direction: one of its three numbers has to differ from 0" [.point dir]
    return { number := "2", o := dir.smul (distance / (← rootOf "the length of the direction of a move" (dir.dot dir))) }

/-- `a.turn angle` is what the turn about the axis `a` by `angle`, in degrees, makes, as the copy `2`. It is refused for an axis of no
direction. -/
def Axis.turn (a : Axis) (angle : Rat) : Res Copy := do
  if a.dir.isZero then
    refuse .invalid "a turn about an axis of no direction: one of its three numbers has to differ from 0" [.point a.dir]
  Pattern.turn a (Angle.ofDegrees angle) "2"

/-- Whether the copy `c` is where the original is. -/
def Copy.still (c : Copy) : Bool :=
  c.o.isZero && (c.i - vec 1 0 0).isZero && (c.j - vec 0 1 0).isZero && (c.k - vec 0 0 1).isZero

/-- The refusal of a copy that is where the original is. -/
def Copy.refuseStill (c : Copy) : Res Unit := do
  if c.still then
    refuse .invalid "the copy would be where the original is: give a distance or an angle that moves it, or keep no original"

/-- `s.putAt c keep` is the part `s` in the place of the copy `c`, with the names that it has. With `keep` it is `s` joined to that copy,
which the feature `name` makes. -/
def Solid.putAt (s : Solid) (c : Copy) (keep : Bool) (name : String) : Res Solid := do
  if !keep then c.place s else
    c.refuseStill
    return s ∪ (← c.place (s.numberedBy name c.number false))

/-- `b.putBeside c only name` is `b` with the copies in the place `c` of the bodies that `only` names, or of all of them where it names none,
as bodies of their own that the feature `name` makes. They are named as those of a pattern (`Bodies.copied`), also where such a name is taken
(`Bodies.issued`), and refused where one overlaps another body. -/
def Bodies.putBeside (b : Bodies) (c : Copy) (only : List String) (name : String) : Res Bodies := do
  b.refuseUnknown only
  c.refuseStill
  let l ← b.list.mapM fun x => do
    if !only.isEmpty && !only.contains x.name then return [(x, false)]
    let under := if x.name.isEmpty then name else s!"{x.name}.{name}"
    let copy := (Body.of s!"{under}.{c.number}" (← c.place (x.solid.numberedBy name c.number false)), true)
    return [if x.name.isEmpty then (Body.of s!"{under}.1" x.solid, true) else (x, false), copy]
  return ⟨← apart (distinguish b.names l.flatten)⟩

/-- `b.putAt c only keep name` is `b` with the bodies that `only` names, or all of them where it names none, in the place of the copy `c`, with
the names that they have. With `keep` the bodies stay and the copies are bodies beside them. -/
def Bodies.putAt (b : Bodies) (c : Copy) (only : List String) (keep : Bool) (name : String) : Res Bodies :=
  if keep then b.putBeside c only name else b.onEach (if only.isEmpty then b.names else only) (c.place ·)

namespace Solid

/-- `s.translated to` is the part `s` shifted by `to`, with the names of its faces. With `keep` it is `s` joined to that copy of it. -/
protected def translated (s : Solid) (to : Shift) (keep : Bool := false)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid := Res.during "translated" do
  s.putAt (← to.copy) keep name

/-- `s.translatedApart to` is the part `s` and its copy shifted by `to` as two bodies, `f.1` and `f.2` by the feature `f`. -/
protected def translatedApart (s : Solid) (to : Shift)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "translatedApart" do
  (Bodies.mk [.of "" s]).putBeside (← to.copy) [] name

/-- `s.rotated axis angle` is the part `s` turned about `axis` by `angle`, in degrees, with the names of its faces. With `keep` it is `s`
joined to that copy of it. An angle whose cosine and sine square roots do not give is rounded and marked so. -/
protected def rotated (s : Solid) (axis : Axis) (angle : Rat) (keep : Bool := false)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Solid := Res.during "rotated" do
  s.putAt (← axis.turn angle) keep name

/-- `s.rotatedApart axis angle` is the part `s` and its copy turned about `axis` as two bodies, `f.1` and `f.2` by the feature `f`. -/
protected def rotatedApart (s : Solid) (axis : Axis) (angle : Rat)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "rotatedApart" do
  (Bodies.mk [.of "" s]).putBeside (← axis.turn angle) [] name

/-- `s.duplicated to` is the part `s` and a copy of it shifted by `to`, as the bodies `f.1` and `f.2` by the feature `f`. -/
protected def duplicated (s : Solid) (to : Shift)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "duplicated" do
  (Bodies.mk [.of "" s]).putBeside (← to.copy) [] name

/-- `s.duplicatedAround axis angle` is the part `s` and a copy of it turned about `axis`, as the bodies `f.1` and `f.2` by the feature `f`. -/
protected def duplicatedAround (s : Solid) (axis : Axis) (angle : Rat)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "duplicatedAround" do
  (Bodies.mk [.of "" s]).putBeside (← axis.turn angle) [] name

end Solid

namespace Bodies

/-- `b.translated to only` is `b` with the bodies that `only` names, or all of them where it names none, shifted by `to`. They keep their names.
With `keep` they stay, and their copies are bodies beside them: that of the body `b` by the feature `f` is `b.f.2`. -/
protected def translated (b : Bodies) (to : Shift) (only : List String := []) (keep : Bool := false)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "translated" do
  b.putAt (← to.copy) only keep name

/-- `b.rotated axis angle only` is `b` with the bodies that `only` names, or all of them where it names none, turned about `axis` by `angle`, in
degrees. The names are as for `Bodies.translated`. -/
protected def rotated (b : Bodies) (axis : Axis) (angle : Rat) (only : List String := []) (keep : Bool := false)
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "rotated" do
  b.putAt (← axis.turn angle) only keep name

/-- `b.duplicated to only` is `b` with copies, shifted by `to`, of the bodies that `only` names, or of all of them where it names none. The copy
of the body `b` by the feature `f` is `b.f.2`. -/
protected def duplicated (b : Bodies) (to : Shift) (only : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "duplicated" do
  b.putBeside (← to.copy) only name

/-- `b.duplicatedAround axis angle only` is `b` with copies, turned about `axis`, of the bodies that `only` names, or of all of them where it
names none. -/
protected def duplicatedAround (b : Bodies) (axis : Axis) (angle : Rat) (only : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) : Res Bodies := Res.during "duplicatedAround" do
  b.putBeside (← axis.turn angle) only name

end Bodies
end LeanKernel
