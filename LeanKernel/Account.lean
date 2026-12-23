import LeanKernel.Checked
import LeanKernel.Step
import LeanKernel.Tight

/-!
# What is known of a solid, also where it has no exact measure

A solid's report (`Solid.report`) holds a volume in closed form, so it is refused where a face has none, as one along a curve
round a torus's tube. The boundary is found all the same, with its faces, edges and vertices, and `Solid.volumeWithin` bounds
the volume from the recipe alone. In this file we give what is known in that case too: the counts with their mark, the measures or
the reason why there are none, and the bounds.

Only a missing method for a measure (`Refusal.Kind.unsupported`, from a face) leaves the counts standing. Where the edges found do not
bound a face, or a sign is not decided, there is no account, as there is no report.

The mark is about the counts and the measures. The bounds are not computed from the boundary, and have no mark.

## Main definitions

* `LeanKernel.Account`: the counts of a boundary, with its measures where it has them.
* `LeanKernel.Brep.account`: the account of a boundary.
* `LeanKernel.Account.beside`: an account whose volume is compared with bounds.
* `LeanKernel.Solid.account`: the account of a recipe, with the bounds on its volume.

## Tags

report, volume, bounds, torus, face
-/

namespace LeanKernel

/-- What is known of a solid from its boundary. -/
structure Account where
  /-- The volume and, where it is known, the area, or the reason why there is neither. -/
  measures : Res (Val × Option Val)
  /-- The number of faces of each kind of surface, `none` where it is not told. -/
  faces : Option (List (String × Int))
  edges : Nat
  vertices : Nat
  /-- How the measures that are there and the counts were obtained from the recipe. -/
  exactness : Exactness

/-- How many parts the face `f` has that is not measured, and how that is known. A loop bounds one part. How several
loops share the parts is found in floating point (`Step.partsNear`), and on a torus it is not told. -/
def Face.partsUnmeasured (f : Face) : Res (Option Int × Exactness) := do
  if f.loops.length ≤ 1 then return (some 1, .exact)
  if f.surf matches .torus .. then return (none, .exact)
  return (some (← Step.partsOf f).length, .approximate)

/-- The account of the boundary `b`: its report, or its counts alone where only the measure of a face is missing. -/
def Brep.account (b : Brep) : Res Account := do
  match b.measure with
  | .ok r => return ⟨.ok (r.volume, r.area), some r.faces, r.edges, r.vertices, r.exactness⟩
  | .error why =>
    if why.kind != .unsupported then .error why
    let faces ← b.faces
    -- Each face that is measured passes the test of its own, whatever stands in the way of another one.
    let parts ← faces.mapM fun f => (do
      let (n, mark) ← match f.bounded with
        | .ok p => pure (some p.parts, .exact)
        | .error why => if why.kind == .unsupported then f.partsUnmeasured else .error why
      return (n.map (f.surf.kind, ·), mark) : Res (Option (String × Int) × Exactness))
    let faces? := (parts.mapM fun (p : Option (String × Int) × Exactness) => p.1).map kindsOf
    -- A mark for parts found in floating point is for their number, and so goes where that is not told.
    let mark := if faces?.isSome then parts.foldl (fun m p => m.min p.2) b.exactness else b.exactness
    return ⟨.error why, faces?, b.edges.length, (b.vertices faces).length, mark⟩

/-- The account `a` with its volume compared with the bounds `w`. An exact or rounded volume shown to lie outside them is a
contradiction, and the account is refused. An approximate one is left out, with the area, which comes from the same boundary. -/
def Account.beside (a : Account) (w : Tight.Answer) : Res Account := do
  let .ok (v, _) := a.measures | return a
  let e := v.enclose
  if v.against e w.lo != some (-1) && v.against e w.hi != some 1 then return a
  if a.exactness != .approximate then
    refuse .contradicted "the volume found lies outside the bounds that the kernel computes from this recipe: this is a defect of the kernel"
      [.measure v, .number (Surd.ofRat w.lo), .number (Surd.ofRat w.hi)]
  return { a with measures := refuse .undecided "the approximate volume found lies outside its bounds" }

/-- What is known of the recipe `s`, whose boundary is `b`: the account of `b`, and the bounds on its volume that
`s.volumeWithin ask` gives, or the reason why there are none, compared with each other (`Account.beside`). A boundary can take
far longer to build than to measure, so a caller that also draws the solid or writes it as STEP builds it once, by
`Brep.make s`, and gives it to this, to `Brep.step` and to its drawing. -/
def Brep.accountOf (b : Brep) (s : Solid) (ask : Tight.Ask := {}) : Res (Account × Res Tight.Answer) := do
  let a ← b.account
  let w := s.volumeWithin ask
  return (← match w with | .ok w => a.beside w | .error _ => pure a, w)

/-- What is known of the recipe `s`, by a boundary built for it (`Brep.accountOf`). -/
def Solid.account (s : Solid) (ask : Tight.Ask := {}) : Res (Account × Res Tight.Answer) := do
  (← Brep.make s).accountOf s ask

end LeanKernel
