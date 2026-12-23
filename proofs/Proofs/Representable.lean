import Proofs.RepresentsHolds
import Proofs.ToSurd

/-!
# Recipes found by instance search

In this file we give instances of `Representable` for sets written in Mathlib's words, so that Lean
finds the recipe of `Metric.closedBall (0 : Space) 1`, with the proof that it is this ball, by
instance search. The numbers and points of the recipe are read off the expression by the classes of
`Proofs/ToSurd.lean`, and so are the side conditions, such as a radius above zero.

Two kinds of condition are not found by their form. That points do not lie in one plane is a
computation of the kernel (`Solid.solidly`), which instance search does not run, and the order of
two numbers can need the exact comparison, as for `0 < √2 - 1`. Both can be given as an instance
of `Fact`, and the tactic `represent` finds the recipe with both, by `decide +kernel`.

There is no instance for an intersection or a difference as it stands: only the closure of its
interior is always represented. For two convex sets with an inner point in common the intersection
is represented by `Solid.Represents.inter_of_convex`.

A recipe is not reported on here, and an instance does not say that the kernel measures it.

## Main definitions

* `LeanKernel.Representable.ofBall`, `ofBox`, `ofCylinder`, `ofFrustum`, `ofCone`, `ofHull`,
  `ofTorus`: the recipe of a member of a family, from proofs of its conditions.
* `represent`: a tactic for a goal `Representable A`.
* `recipe% A`: the recipe of `A`, in a form that can be evaluated.

## Tags

type class, recipe, closed ball, box, convex hull, cylinder, cone, torus
-/

open Metric Set MeasureTheory

namespace LeanKernel

namespace Representable

section Families

variable (c p q a : Space) (r s R : ℝ) (u v : Fin 3 → ℝ) (l : Set Space)

/-- The recipe of a closed ball. -/
@[instance_reducible]
def ofBall [ToPoint c] [ToSurd r] (h : 0 < r) : Representable (closedBall c r) where
  recipe := .ball (ToPoint.point c) (ToSurd.surd r)
  represents := by
    have := Spec.ballRepresents_holds (ToPoint.point c) (ToSurd.surd r) ToPoint.fit ToSurd.fit
      (by rwa [ToSurd.val_eq])
    rwa [ToPoint.toSpace_eq, ToSurd.val_eq] at this

/-- The recipe of a box. -/
@[instance_reducible]
def ofBox [ToCoords u] [ToCoords v] (h : ∀ i, u i < v i) :
    Representable ((WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Icc u v) where
  recipe := .block (ToCoords.point u) (ToCoords.point v)
  represents := by
    have := Spec.boxRepresents_holds (ToCoords.point u) (ToCoords.point v) ToCoords.fit
      ToCoords.fit (by rwa [ToCoords.toSpace_eq, ToCoords.toSpace_eq])
    rwa [ToCoords.toSpace_eq, ToCoords.toSpace_eq] at this

/-- The recipe of a cylinder. -/
@[instance_reducible]
def ofCylinder [ToPoint p] [ToPoint q] [ToSurd r] (h : p ≠ q) (hr : 0 < r) :
    Representable (solidCylinder p q r) where
  recipe := .cylinder (ToPoint.point p) (ToPoint.point q) (ToSurd.surd r)
  represents := by
    have := Spec.cylinderRepresents_holds (ToPoint.point p) (ToPoint.point q) (ToSurd.surd r)
      ToPoint.fit ToPoint.fit ToSurd.fit (by rwa [ToPoint.toSpace_eq, ToPoint.toSpace_eq])
      (by rwa [ToSurd.val_eq])
    rwa [ToPoint.toSpace_eq, ToPoint.toSpace_eq, ToSurd.val_eq] at this

/-- The recipe of a truncated cone. -/
@[instance_reducible]
def ofFrustum [ToPoint p] [ToPoint q] [ToSurd r] [ToSurd s] (h : p ≠ q) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hrs : 0 < r + s) : Representable (solidFrustum p q r s) where
  recipe := .frustum (ToPoint.point p) (ToPoint.point q) (ToSurd.surd r) (ToSurd.surd s)
  represents := by
    have := Spec.frustumRepresents_holds (ToPoint.point p) (ToPoint.point q) (ToSurd.surd r)
      (ToSurd.surd s) ToPoint.fit ToPoint.fit ToSurd.fit ToSurd.fit
      (by rwa [ToPoint.toSpace_eq, ToPoint.toSpace_eq]) (by rwa [ToSurd.val_eq])
      (by rwa [ToSurd.val_eq]) (by rwa [ToSurd.val_eq, ToSurd.val_eq])
    rwa [ToPoint.toSpace_eq, ToPoint.toSpace_eq, ToSurd.val_eq, ToSurd.val_eq] at this

/-- The recipe of a cone with its apex. -/
@[instance_reducible]
def ofCone [ToPoint p] [ToPoint q] [ToSurd r] (h : p ≠ q) (hr : 0 < r) :
    Representable (solidCone p q r) :=
  ofFrustum p q r 0 h hr.le le_rfl (by rwa [add_zero])

/-- The recipe of the convex hull of a finite set of points. -/
@[instance_reducible]
def ofHull [ToPoints l] (h : Solid.solidly (ToPoints.points l) = true) :
    Representable (convexHull ℝ l) where
  recipe := .hull (ToPoints.points l)
  represents := by
    have := Spec.hullRepresents_holds (ToPoints.points l) ToPoints.fit h
    rwa [ToPoints.image_eq] at this

/-- The recipe of a torus. -/
@[instance_reducible]
def ofTorus [ToPoint c] [ToPoint a] [ToSurd R] [ToSurd r] (ha : a ≠ 0) (hR : 0 < R)
    (hr : 0 < r) : Representable (solidTorus c a R r) where
  recipe := .ring (ToPoint.point c) (ToPoint.point a) (ToSurd.surd R) (ToSurd.surd r)
  represents := by
    have := Spec.torusRepresents_holds (ToPoint.point c) (ToPoint.point a) (ToSurd.surd R)
      (ToSurd.surd r) ToPoint.fit ToPoint.fit ToSurd.fit ToSurd.fit
      (by rwa [ToPoint.toSpace_eq]) (by rwa [ToSurd.val_eq]) (by rwa [ToSurd.val_eq])
    rwa [ToPoint.toSpace_eq, ToPoint.toSpace_eq, ToSurd.val_eq, ToSurd.val_eq] at this

/-! ### Instances -/

instance [ToPoint c] [ToSurd r] [h : IsLess 0 r] : Representable (closedBall c r) :=
  ofBall c r h.lt

instance (x y z x' y' z' : ℝ) [ToSurd x] [ToSurd y] [ToSurd z] [ToSurd x'] [ToSurd y'] [ToSurd z']
    [hx : IsLess x x'] [hy : IsLess y y'] [hz : IsLess z z'] :
    Representable ((WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Icc ![x, y, z] ![x', y', z']) :=
  ofBox _ _ fun i => by
    fin_cases i
    exacts [hx.lt, hy.lt, hz.lt]

instance : Representable ((WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Icc 0 1) :=
  ofBox _ _ fun _ => one_pos

instance (x y z : ℝ) [ToSurd x] [ToSurd y] [ToSurd z] [hx : IsLess 0 x] [hy : IsLess 0 y]
    [hz : IsLess 0 z] : Representable ((WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Icc 0 ![x, y, z]) :=
  ofBox _ _ fun i => by
    fin_cases i
    exacts [hx.lt, hy.lt, hz.lt]

instance [ToPoint p] [ToPoint q] [ToSurd r] [h : Apart p q] [hr : IsLess 0 r] :
    Representable (solidCylinder p q r) := ofCylinder p q r h.ne hr.lt

instance [ToPoint p] [ToPoint q] [ToSurd r] [ToSurd s] [h : Apart p q] [hr : IsLess 0 r]
    [hs : IsLess 0 s] : Representable (solidFrustum p q r s) :=
  ofFrustum p q r s h.ne hr.lt.le hs.lt.le (add_pos hr.lt hs.lt)

instance [ToPoint p] [ToPoint q] [ToSurd r] [h : Apart p q] [hr : IsLess 0 r] :
    Representable (solidCone p q r) := ofCone p q r h.ne hr.lt

instance [ToPoints l] [h : Fact (Solid.solidly (ToPoints.points l) = true)] :
    Representable (convexHull ℝ l) := ofHull l h.out

instance [ToPoint c] [ToPoint a] [ToSurd R] [ToSurd r] [ha : Apart a 0] [hR : IsLess 0 R]
    [hr : IsLess 0 r] : Representable (solidTorus c a R r) := ofTorus c a r R ha.ne hR.lt hr.lt

end Families

section Booleans

variable (A B : Set Space) [Representable A] [Representable B]

instance instUnion : Representable (A ∪ B) :=
  ⟨recipe A ∪ recipe B, Spec.unionRepresents_holds _ _ _ _ represents represents⟩

instance instInter : Representable (closure (interior (A ∩ B))) :=
  ⟨recipe A ∩ recipe B, Spec.interRepresents_holds _ _ _ _ represents represents⟩

instance instDiff : Representable (closure (interior (A \ B))) :=
  ⟨recipe A \ recipe B, Spec.diffRepresents_holds _ _ _ _ represents represents⟩

end Booleans

end Representable

/-- `represent` closes a goal `Representable A`. It tries instance search, and then goes by the form
of `A`. For a member of a family, the kernel's exact arithmetic decides the side conditions, by
`decide +kernel`. A union, a regularized intersection or a regularized difference is taken apart. -/
syntax "represent" : tactic

open Lean Elab Tactic in
elab_rules : tactic | `(tactic| represent) => withMainContext do
  let goal ← Meta.whnfR (← getMainTarget)
  unless goal.isAppOfArity ``Representable 1 do
    throwError "represent: the goal is not of the form `Representable A`"
  if let some inst ← Meta.synthInstance? goal then
    closeMainGoal `represent inst
    return
  let set := goal.appArg!.consumeMData
  let head := set.getAppFn.constName?
  if head = some ``Metric.closedBall then
    evalTactic (← `(tactic| exact Representable.ofBall _ _ (isLess_of_surd (by decide +kernel)).lt))
  else if head = some ``Set.preimage then
    evalTactic (← `(tactic| exact Representable.ofBox _ _
      (forall_lt_of_coords (by decide +kernel))))
  else if head = some ``solidCylinder then
    evalTactic (← `(tactic| exact Representable.ofCylinder _ _ _
      (apart_of_point (by decide +kernel)).ne (isLess_of_surd (by decide +kernel)).lt))
  else if head = some ``solidFrustum then
    evalTactic (← `(tactic| exact Representable.ofFrustum _ _ _ _
      (apart_of_point (by decide +kernel)).ne (le_of_surd (by decide +kernel))
      (le_of_surd (by decide +kernel)) (isLess_of_surd (by decide +kernel)).lt))
  else if head = some ``solidCone then
    evalTactic (← `(tactic| exact Representable.ofCone _ _ _
      (apart_of_point (by decide +kernel)).ne (isLess_of_surd (by decide +kernel)).lt))
  else if head = some ``solidTorus then
    evalTactic (← `(tactic| exact Representable.ofTorus _ _ _ _
      (apart_of_point (by decide +kernel)).ne (isLess_of_surd (by decide +kernel)).lt
      (isLess_of_surd (by decide +kernel)).lt))
  else if head = some ``Max.max then
    evalTactic (← `(tactic| refine @Representable.instUnion _ _ ?_ ?_ <;> represent))
  else if head = some ``closure then
    evalTactic (← `(tactic| first
      | refine @Representable.instInter _ _ ?_ ?_
      | refine @Representable.instDiff _ _ ?_ ?_))
    evalTactic (← `(tactic| all_goals represent))
  else if set.getAppFn.isConstOf ``DFunLike.coe then
    evalTactic (← `(tactic| exact Representable.ofHull _ (by decide +kernel)))
  else
    throwError "represent: no family of sets that recipes represent has the form of{indentExpr set}"

open Lean Elab Term in
/-- `recipe% A` is the recipe of the set `A` that instance search or `represent` finds, written out
in the kernel's numbers. No real number is left in it, so it can be evaluated, which
`Representable.recipe A` cannot be where `A` is written with one that Lean does not compute, such as
`√2`. It is `Representable.recipe A` by definition. -/
elab "recipe% " A:term:max : term => do
  let inst ← elabTerm (← `((by represent : Representable $A))) none
  synthesizeSyntheticMVarsNoPostponing
  let inst ← instantiateMVars inst
  let type ← instantiateMVars (← Meta.inferType inst)
  let e := mkApp2 (mkConst ``Representable.recipe) type.appArg! inst
  Meta.withTransparency .instances (Meta.reduce e)

end LeanKernel
