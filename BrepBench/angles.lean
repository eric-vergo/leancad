import Lean
import BrepBench

/-!
# Which cases take a rounded angle

`degrees` replaces an angle that square roots do not express by a nearby one, and a recipe that takes such an angle
describes a solid near the one meant. A recipe that takes it as an `Angle` is marked so by the operation it is given
to, and one that takes it as a plain number marks itself (`Solid.withMark`). This file finds the cases that take one in
the recipes, for the test program to check that each reports `rounded` from the kernel alone.

## Main definitions

* `BrepBench.roundedIn`: whether a term takes an angle that `degrees` rounds.
* `BrepBench.casesIn`: the cases in the elaborated list of them.
* `BrepBench.foundRounded`: the cases whose recipes take one.

## Tags

angle, degrees, rounding
-/

namespace BrepBench

/-- Whether `degrees` rounds the angle `a`, in degrees. -/
def roundsAngle (a : Rat) : Bool := LeanKernel.degreesExactness a != .exact

open Lean Meta Elab Term in
/-- `elementsOf l` is the elements of the list `l` where it is written out, or is `List.range n` for a closed `n`. -/
partial def elementsOf (l : Expr) : TermElabM (Option (List Expr)) := do
  match l.getAppFn, l.getAppArgs with
  | .const ``List.nil _, _ => return some []
  | .const ``List.cons _, #[_, x, rest] => return (← elementsOf rest).map (x :: ·)
  | .const ``List.range _, #[n] =>
    if n.hasLooseBVars || n.hasFVar || n.hasMVar then return none
    return some ((List.range (← unsafe evalExpr Nat (mkConst ``Nat) n)).map mkNatLit)
  | _, _ => return none

open Lean Meta Elab Term in
/-- `roundedIn fuel e` is whether the term `e` takes an angle that `degrees` rounds. It looks through the bench's own
definitions that `e` uses, with their arguments put in, for every angle given to `degrees`, `Angle.ofDegrees`,
`tanDeg` or `acosDeg`, and through `List.map` and `List.flatMap` over each element of a list written out. An angle
that is not a closed term there counts as rounded, and so does all of `e` when looking through it takes more than
`fuel` steps. -/
partial def roundedIn (fuel : IO.Ref Nat) (e : Expr) : TermElabM Bool := do
  let left ← fuel.modifyGet fun n => (n, n - 1)
  if left = 0 then return true
  match e with
  | .app .. | .const .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isLambda then return ← roundedIn fuel e.headBeta
    if let .const n us := fn then
      if (n == ``List.map || n == ``List.flatMap) && args.size == 4 then
        if let some xs ← elementsOf args[3]! then
          return ← xs.anyM fun x => roundedIn fuel (args[2]!.beta #[x])
      if n == ``LeanKernel.acosDeg then return true
      if n == ``LeanKernel.degrees || n == ``LeanKernel.Angle.ofDegrees || n == ``LeanKernel.tanDeg then
        let some a := args[0]? | return true
        if a.hasLooseBVars || a.hasFVar || a.hasMVar then return true
        if ← unsafe evalExpr Bool (mkConst ``Bool) (mkApp (mkConst ``BrepBench.roundsAngle) a) then return true
        return ← (args.extract 1).anyM (roundedIn fuel)
      if n.getRoot == `BrepBench then
        if let some (.opaqueInfo _) := (← getEnv).find? n then return true
        if let some v := ((← getEnv).find? n).bind (·.value?) then
          return ← roundedIn fuel ((v.instantiateLevelParams ((← getConstInfo n).levelParams) us).beta args)
    if fn.isConst then args.anyM (roundedIn fuel)
    else return (← roundedIn fuel fn) || (← args.anyM (roundedIn fuel))
  | .lam _ _ b _ | .forallE _ _ b _ | .mdata _ b | .proj _ _ b => roundedIn fuel b
  | .letE _ _ v b _ => roundedIn fuel (b.instantiate1 v)
  | _ => return false

open Lean in
/-- The name and the recipe of each `Case.mk` in `e`. -/
def casesIn (e : Expr) : List (String × Expr) := Id.run do
  let mut out := []
  let mut todo := [e]
  while !todo.isEmpty do
    let x := todo.head!
    todo := todo.tail!
    if x.isAppOfArity ``Case.mk 4 then
      if let .lit (.strVal name) := x.getArg! 0 then out := out ++ [(name, x.getArg! 1)]
    else match x with
      | .app f a => todo := f :: a :: todo
      | .letE _ _ v b _ => todo := v :: b :: todo
      | .mdata _ b | .lam _ _ b _ => todo := b :: todo
      | _ => pure ()
  return out

open Lean Elab Term in
/-- `rounded_cases%` is the list of the names of the cases of `BrepBench.all` whose `solid` takes an angle that
`degrees` rounds (`roundedIn`). -/
elab "rounded_cases%" : term => do
  let some v := ((← getEnv).find? ``BrepBench.all).bind (·.value?) | throwError "no list of cases"
  let mut names := #[]
  for (name, solid) in casesIn v do
    if ← roundedIn (← IO.mkRef 1000000) solid then names := names.push name
  return toExpr names.toList

/-- The cases whose recipes take an angle that `degrees` rounds, found in the recipes. -/
def foundRounded : List String := rounded_cases%

end BrepBench
