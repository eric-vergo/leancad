import Lean
import Proofs.Bodies
import Proofs.BodyNames
import Proofs.Copies
import Proofs.Joining
import Proofs.Marks
import Proofs.Moving
import Proofs.Parting
import Proofs.Repeats
import Proofs.Resized
import Proofs.Setback
import Proofs.Threading.Marks
import Proofs.Across

/-!
# Every operation that reads a boundary, and the statement of its mark

What an operation makes from the boundary of a solid must be no more exact than that boundary. `Proofs/Marks.lean`
states and proves this one operation at a time. In this file we find every function of the kernel that builds a
boundary, or is given one, and gives a recipe, and check that each is listed with the statement about its mark. A new
operation that is not listed does not build here.

A function is found where its value reaches, through the functions of the kernel, one that gives a `Brep`, or where it
takes a `Brep`, and its result type holds a `Solid`, itself or in a structure of the kernel. A statement counts for a
function where it names it and the mark of a boundary, `Brep.exactness`. A function that is given only the faces of a
boundary, or its edges, is not found: such are the steps of the operations.

## Main definitions

* `LeanKernel.Census.marked`: the functions with a proved statement of their mark.
* `LeanKernel.Census.stated`: those whose statement is not proved, with the statement.
* `LeanKernel.Census.steps`: those that are a step of one of these, or of another step.
* `LeanKernel.Census.choosing`: those that only choose by a boundary among recipes that are not made from it, each with a
  theorem that says which these are.
* `LeanKernel.Census.faults`: what the lists lack, or say wrongly. An error is given for each.

## Tags

exactness, mark, boundary
-/

open Lean Meta

namespace LeanKernel.Census

/-- The functions whose mark is proved, each with the theorem. -/
def marked : List (Name × Name) := [
  (``Solid.bevelledEdges, ``Spec.bevelledEdgesMark_holds), (``Solid.chamferedOn, ``Spec.chamferedOnMark_holds),
  (``Solid.filletedEdgesOnce, ``Spec.filletedEdgesOnceMark_holds), (``Solid.filletedEdges, ``Spec.filletedEdgesMark_holds),
  (``Solid.filletedOn, ``Spec.filletedOnMark_holds),
  (``Solid.filletedOnEach, ``Spec.filletedOnEachMark_holds), (``Solid.shelledOn, ``Spec.shelledOnMark_holds),
  (``Solid.draftedOn, ``Spec.draftedOnMark_holds), (``Solid.drilledOn, ``Spec.drilledOnMark_holds),
  (``Bodies.drilledOn, ``Spec.drilledOnBodies_holds),
  (``Solid.bevelledEach, ``Spec.bevelledEachMark_holds), (``Solid.bevelled, ``Spec.bevelledMark_holds),
  (``Solid.bevelledTo, ``Spec.bevelledToMark_holds), (``Solid.blended, ``Spec.blendedMark_holds),
  (``Solid.filletedOnce, ``Spec.filletedOnceMark_holds), (``Solid.filleted, ``Spec.filletedMark_holds),
  (``Solid.easedEdges, ``Spec.easedEdgesMark_holds), (``Solid.easedOn, ``Spec.easedOnMark_holds),
  (``Solid.eased, ``Spec.easedMark_holds), (``Solid.edited, ``Spec.editedMark_holds),
  (``Solid.drafted, ``Spec.draftedMark_holds), (``Solid.rounded, ``Spec.roundedMark_holds),
  (``Solid.near, ``Spec.nearMark_holds), (``Solid.passedOver, ``Spec.passedOverMark_holds),
  (``Solid.grownRod, ``Spec.grownRodMark_holds),
  (``Solid.grown, ``Spec.grownMark_holds), (``Solid.shrunk, ``Spec.shrunkMark_holds),
  (``Solid.hollowed, ``Spec.hollowedMark_holds), (``Solid.wrapped, ``Spec.wrappedMark_holds),
  (``Solid.boxed, ``Spec.boxedMark_holds), (``Solid.sharply, ``Spec.sharplyMark_holds),
  (``Solid.shell, ``Spec.shellMark_holds), (``Solid.fromFaces, ``Spec.fromFacesMark_holds),
  (``Solid.Sheet.thickened, ``Spec.thickenedMark_holds), (``Solid.draftedBy, ``Spec.draftedByMark_holds),
  (``Solid.unite, ``Spec.uniteMark_holds), (``Solid.setbackOn, ``Spec.setbackOnMark_holds),
  (``Solid.setback, ``Spec.setbackMark_holds), (``Solid.offsetBy, ``Spec.offsetByMark_holds),
  (``Solid.threaded, ``Spec.threadedMark_holds), (``Solid.tapped, ``Spec.tappedMark_holds),
  (``Solid.roundedRuns, ``Spec.roundedRunsMark_holds), (``Solid.roundedBy, ``Spec.roundedByMark_holds),
  (``Solid.filletedAcross, ``Spec.filletedAcrossMark_holds), (``Solid.filletedOver, ``Spec.filletedOverMark_holds)]

/-- The functions whose mark is stated and not proved, each with the statement. `Tests.lean` tests
them on one approximate and one exact boundary (`markOps`). -/
def stated : List (Name × Name) := [(``Solid.opened, ``Spec.openedMark), (``Solid.filled, ``Spec.filledMark)]

/-- The steps of a function above, or of an earlier step here. The function above marks what it makes from them. -/
def steps : List (Name × Name) := [
  (``Solid.replacing, ``Solid.drafted), (``Solid.fromFaces.look, ``Solid.fromFaces),
  (``Solid.edited.replaced, ``Solid.edited), (``Solid.edited.described, ``Solid.edited.replaced),
  (``Solid.edited.kept, ``Solid.edited.described), (``Solid.edited.still, ``Solid.edited.kept), (``Solid.edited.swapped, ``Solid.edited.kept),
  (``Solid.edited.passed, ``Solid.edited.replaced), (``Solid.swept, ``Solid.edited.passed), (``Solid.swept.over, ``Solid.swept),
  (``Solid.walled, ``Solid.shelledOn), (``Solid.sharplyByParts, ``Solid.sharply),
  (``Solid.sharplyByParts.go, ``Solid.sharplyByParts), (``Solid.Corner.piece, ``Solid.bevelledEdges),
  (``Solid.Corner.between, ``Solid.Corner.piece), (``Solid.Corner.run, ``Solid.rounded),
  (``Solid.setBack, ``Solid.setbackOn), (``Solid.setBy, ``Solid.setBack),
  (``Solid.sidesMoved, ``Solid.setBy), (``Solid.keepingNames, ``Solid.setBy), (``Solid.overFaces, ``Solid.setBack),
  (``Solid.Rest.region, ``Solid.roundedRuns)]

/-- The functions that read a boundary only to choose, or keep it beside the recipe it is of, and put nothing of it into a
recipe, or hand a solid on to a function above, each with the theorem that says what recipes they give. -/
def choosing : List (Name × Name) := [
  (``Bodies.resolve, ``Spec.resolveRecipes_holds),
  (``Bodies.distinguish, ``Spec.distinguishRecipes_holds),
  (``Bodies.cutList, ``Spec.cutListRecipes_holds),
  (``Bodies.splitMask, ``Spec.splitMaskRuns_holds),
  (``Bodies.splitStep, ``Spec.splitStepRuns_holds),
  (``Bodies.split, ``Spec.splitBodies_holds), (``Solid.split, ``Spec.solidSplitBodies_holds),
  (``Bodies.onEach, ``Spec.onEachBodies_holds), (``Bodies.on, ``Spec.onBodies_holds),
  (``Bodies.splitAs, ``Spec.splitAsBodies_holds), (``Body.cut, ``Spec.cutBody_holds),
  (``Body.marked, ``Spec.markedBody_holds), (``Bodies.splitEach, ``Spec.splitEachBodies_holds), (``Solid.splitEach, ``Spec.splitEachSolid_holds),
  (``Body.halves, ``Spec.halvesOf_holds), (``Body.of, ``Spec.bodyOf_holds),
  (``Res.whole, ``Spec.wholeBody_holds), (``instCoeResSolidBodies, ``Spec.wholeBody_holds),
  (``instInhabitedBody, ``Spec.noBody_holds), (``instNamedBodies, ``Spec.calledBodies_holds),
  (``Bodies.apart, ``Spec.apartBodies_holds), (``Bodies.copied, ``Spec.copiedBodies_holds), (``Bodies.mirrored, ``Spec.mirroredBodies_holds),
  (``Solid.copiedApart, ``Spec.copiedApartBodies_holds), (``Solid.mirroredApart, ``Spec.mirroredApartBodies_holds),
  (``Solid.apartAlong, ``Spec.apartAlongBodies_holds), (``Solid.apartAround, ``Spec.apartAroundBodies_holds),
  (``Bodies.copiedAlong, ``Spec.copiedAlongBodies_holds), (``Bodies.copiedAround, ``Spec.copiedAroundBodies_holds),
  (``Bodies.putBeside, ``Spec.putBesideBodies_holds), (``Bodies.putAt, ``Spec.putAtBodies_holds),
  (``Solid.translatedApart, ``Spec.translatedApartBodies_holds), (``Bodies.translated, ``Spec.translatedBodies_holds),
  (``Solid.rotatedApart, ``Spec.rotatedApartBodies_holds), (``Bodies.rotated, ``Spec.rotatedBodies_holds),
  (``Solid.duplicated, ``Spec.duplicatedSolid_holds), (``Bodies.duplicated, ``Spec.duplicatedBodies_holds),
  (``Solid.duplicatedAround, ``Spec.duplicatedAroundSolid_holds),
  (``Bodies.duplicatedAround, ``Spec.duplicatedAroundBodies_holds),
  (``Bodies.scaledAbout, ``Spec.scaledAboutBodies_holds), (``Bodies.offsetBy, ``Spec.offsetByBodies_holds),
  (``Solid.bodies, ``Spec.oneBody_holds), (``Loft.Built.bodies, ``Spec.oneBuilt_holds), (``Body.ofAny, ``Spec.anyBody_holds),
  (``Body.ofBuilt, ``Spec.builtBody_holds), (``Bodies.beside, ``Spec.besideBodies_holds),
  (``Loft.Built.filletedOn, ``Spec.roundBuilt_holds), (``Loft.Built.easedOn, ``Spec.easedBuilt_holds),
  (``Loft.Built.chamferedOn, ``Spec.chamferBuilt_holds),
  (``Loft.Built.shelledOn, ``Spec.shellBuilt_holds), (``Loft.Built.draftedOn, ``Spec.draftBuilt_holds),
  (``Loft.Built.split, ``Spec.splitBuilt_holds),
  (``Bodies.met, ``Spec.metBodies_holds), (``Bodies.cutBy, ``Spec.cutByBodies_holds), (``Bodies.keptIn, ``Spec.keptInBodies_holds),
  (``Bodies.joinTo, ``Spec.joinToBodies_holds), (``Bodies.withBody, ``Spec.withBodyBodies_holds),
  (``Solid.withBody, ``Spec.withBodySolid_holds), (``Loft.Built.withBody, ``Spec.builtWithBody_holds),
  (``Solid.drilled, ``Spec.drilledRecipe_holds),
  (``Bodies.cutByEach, ``Spec.cutByEachBodies_holds), (``Bodies.drilled, ``Spec.drilledBodies_holds),
  (``Body.setback, ``Spec.setbackBody_holds), (``Bodies.setback, ``Spec.setbackBodies_holds),
  (``Solid.repeated, ``Spec.repeatedRecipe_holds), (``Solid.repeatedAround, ``Spec.repeatedAroundRecipe_holds),
  (``Solid.repeatedAlong, ``Spec.repeatedAlongRecipe_holds), (``Bodies.repeatedAlong, ``Spec.repeatedAlongBodies_holds),
  (``Solid.repeatedSixWays, ``Spec.repeatedSixWaysRecipe_holds), (``Bodies.repeated, ``Spec.repeatedBodies_holds),
  (``Bodies.repeatedAround, ``Spec.repeatedAroundBodies_holds), (``Bodies.repeatedSixWays, ``Spec.repeatedSixWaysBodies_holds)]

/-- Whether the module `m` is one of the kernel's. -/
def ofKernel (m : Name) : Bool := (`LeanKernel).isPrefixOf m

/-- Whether the constant `n` is one of the kernel's. -/
def inKernel (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i => ofKernel env.header.moduleNames[i]!

/-- The type `goal` and the types of the kernel that hold it: those with a constructor that takes it or another of
them. -/
partial def holding (env : Environment) (goal : Name) : NameSet := Id.run do
  let mine := env.constants.fold (init := #[]) fun (l : Array (Name × Array Name)) n c =>
    match c with
    | .ctorInfo c => if inKernel env n then l.push (c.induct, c.type.getUsedConstants.filter (· != c.induct)) else l
    | _ => l
  let mut found : NameSet := ({} : NameSet).insert goal
  let mut more := true
  while more do
    more := false
    for (n, used) in mine do
      if !found.contains n && used.any found.contains then
        found := found.insert n
        more := true
  return found

/-- The functions of the kernel whose value reaches one of `goals`. -/
partial def reaching (env : Environment) (goals : List Name) : NameSet := Id.run do
  let mine := env.constants.fold (init := #[]) fun (l : Array (Name × Array Name)) n c =>
    if inKernel env n then
      -- The value of a `partial` function is that of its unsafe copy.
      let c := (env.find? (Compiler.mkUnsafeRecName n)).getD c
      match c.value? (allowOpaque := true) with
      | some v => l.push (n, v.getUsedConstants)
      | none => l
    else l
  let mut found : NameSet := goals.foldl (·.insert ·) {}
  let mut more := true
  while more do
    more := false
    for (n, used) in mine do
      if !found.contains n && used.any found.contains then
        found := found.insert n
        more := true
  return found

/-- The functions that read a boundary and give a recipe. -/
def readers : MetaM (List Name) := do
  let env ← getEnv
  let solids := holding env ``Solid
  let mut makers := []
  let mut givers := []
  for (n, c) in env.constants.map₁ do
    if !inKernel env n || c.value?.isNone then continue
    let (given, gives) ← forallTelescopeReducing c.type fun xs t => do
      let given ← xs.anyM fun x => return (← inferType x).getUsedConstants.contains ``Brep
      return (given, (← whnfR t).getUsedConstants)
    if gives.contains ``Brep then makers := n :: makers
    if !n.isInternalDetail && gives.any solids.contains then givers := (n, given) :: givers
  let found := reaching env makers
  return ((givers.filter fun (n, given) => given || found.contains n).map (·.1)).mergeSort (toString · ≤ toString ·)

/-- What is wrong with the lists: a function that reads a boundary and is on none, one that is listed and reads none, and
a statement that is not there, not proved where it should be, or about another function. -/
def faults : MetaM (List MessageData) := do
  let env ← getEnv
  let found ← readers
  let listed := (marked ++ stated ++ steps ++ choosing).map (·.1)
  let names := fun (statement f : Name) => ((env.find? statement).bind (·.value?)).any (·.getUsedConstants.contains f)
  let states := fun (statement f : Name) => names statement f && names statement ``Brep.exactness
  let missing := (found.filter (!listed.contains ·)).map fun n => m!"{n} reads a boundary and is not listed with a statement of its mark"
  let extra := (listed.filter (!found.contains ·)).map fun n => m!"{n} is listed and reads no boundary"
  let unproved := marked.filterMap fun (f, thm) =>
    let right := match env.find? thm with
      | some (.thmInfo t) => match t.type with | .const s _ => states s f | _ => false
      | _ => false
    if right then none else some m!"{thm} is no theorem that bounds the mark of {f} by a boundary's"
  let untold := choosing.filterMap fun (f, thm) =>
    let right := match env.find? thm with
      | some (.thmInfo t) => match t.type with | .const s _ => names s f | _ => false
      | _ => false
    if right then none else some m!"{thm} is no theorem about what {f} gives"
  let unstated := stated.filterMap fun (f, s) => if states s f then none else some m!"{s} does not state the mark of {f}"
  let loose := steps.zipIdx.filterMap fun ((f, g), i) =>
    if (marked ++ stated ++ steps.take i).any (·.1 == g) && names g f then none else some m!"{f} is no step of {g}, or {g} is not listed"
  return missing ++ extra ++ unproved ++ untold ++ unstated ++ loose

run_meta do for m in ← faults do logError m

end LeanKernel.Census
