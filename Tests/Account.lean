import BrepBench
import LeanKernel.Account

/-!
# Tests of what is known of a solid without an exact measure

In this file we collect the tests of `Solid.account` and of what it is made of.

* A ring cut by planes, bars, a ball and a cone: there is no report, and the account has the counts, the reason and bounds that hold
  the volume, which was integrated by slices apart from the kernel. Where a plane cuts the ring in two, the bounds of the halves
  hold the whole between them.
* A case of brep-bench with fillets that meet along a curve of a torus, which is approximate: its bounds hold the volume found. That
  the bounds of the others do is tested in `Tests/Tight.lean`.
* A solid with a report has an account that says the same, a wrong volume beside bounds is refused or left out, and a boundary that
  does not close has no account.

## Tags

report, volume, bounds, torus, test
-/

open LeanKernel LeanKernel.Solid

namespace AccountTests

/-- The ring of radii 4 and 1 about `z`. -/
def tube : Solid := ring (vec 0 0 0) (vec 0 0 1) 4 1
def upTo (d : Rat) : Solid := tube ∩ halfSpace (vec 1 0 0) (Surd.ofRat d)

/-- Solids with a face that has no exact measure: the number of faces of each kind, `none` where it is not told, the numbers of edges
and vertices, the mark, and the volume to twelve digits. -/
def unmeasured : List (String × Solid × Option (List (String × Int)) × Nat × Nat × Exactness × Rat) := [
  ("a ring cut through its tube", upTo 4, some [("torus", 1), ("plane", 1)], 2, 2, .exact, 73.1380765074),
  ("a ring cut through its hole", upTo 1, none, 2, 2, .exact, 45.8325541712),
  ("a ring less a bar through its tube off its middle", tube \ Solid.cylinder (vec 4 1 (-2)) (vec 4 1 2) 1,
    some [("torus", 1), ("cylinder", 1)], 2, 2, .exact, 73.7710284586),
  ("a ring less a ball on its tube", tube \ ball (vec 4 0 1) 1, some [("torus", 1), ("sphere", 1)], 2, 2, .exact, 77.2629808029),
  ("a ring less a cone through its tube", tube \ Solid.frustum (vec 4 0 (-2)) (vec 4 0 2) 2 0, none, 4, 4, .exact, 73.7322019668)]

/-- Less work than is spent by default: the bounds of a ring are wide either way. -/
def few : Tight.Ask := { cells := 1000 }

/-- What is wrong with the account of a solid of `unmeasured`, if anything. -/
def unmeasuredWrong (s : Solid) (faces : Option (List (String × Int))) (edges vertices : Nat) (mark : Exactness) (v : Rat) : Option String :=
  match s.report, s.account few with
  | .ok _, _ => some "there is a report"
  | _, .error why => some s!"there is no account: {why}"
  | .error _, .ok (a, w) =>
    if a.measures.toOption.isSome then some "the account has measures" else
    if a.faces != faces then some s!"the faces are {a.faces}" else
    if (a.edges, a.vertices, a.exactness) != (edges, vertices, mark) then some s!"{a.edges} edges and {a.vertices} vertices, {a.exactness}" else
    match w with
    | .error why => some s!"there are no bounds: {why}"
    | .ok w =>
      let off := mkRat 1 (10 ^ 9)
      if w.hi < v - off || v + off < w.lo then some s!"{w.told} does not hold the volume" else none

/-- What is wrong with the account of the case `name` of brep-bench, whose measures are approximate, if anything. An account leaves
out a volume shown to lie outside the bounds. -/
def approximateWrong (name : String) : Option String :=
  match BrepBench.all.find? (·.name == name) with
  | none => some "there is no such case"
  | some c => match (c.solid ()).bind (·.account) with
    | .error why => some s!"there is no account: {why}"
    | .ok (_, .error why) => some s!"there are no bounds: {why}"
    | .ok (a, .ok w) =>
      if a.exactness != .approximate then some s!"it is {a.exactness}"
      else if a.measures.toOption.isNone then some s!"{w.told} does not hold the volume found"
      else if (w.hi - w.lo) * 1000 > w.lo then some s!"the bounds are wide: {w.told}" else none

/-- The checks of single functions. -/
def checks : List (String × Bool) :=
  let unit := block (vec 0 0 0) (vec 1 1 1)
  let sameFile := fun (recipe boundary description : String) =>
    let a := recipe.splitOn "\n"
    let b := boundary.splitOn "\n"
    a[2]? == some s!"FILE_DESCRIPTION(('{description}'),'2;1');" &&
      b[2]? == some "FILE_DESCRIPTION(('compared with its boundary within 1.E-7'),'2;1');" &&
      a.eraseIdx 2 == b.eraseIdx 2
  let known := fun (mark : Exactness) => (⟨.ok (1, some 6), some [("plane", 6)], 12, 8, mark⟩ : Account)
  let around := fun (lo hi : Rat) => (⟨lo, hi, true, 1⟩ : Tight.Answer)
  let kind := fun (a : Res Account) => match a with | .error why => some why.kind | .ok _ => none
  [("a block has the account of its report", match unit.report, unit.account with
      | .ok r, .ok (a, .ok w) => a.measures.toOption == some (r.volume, r.area) && a.faces == some r.faces && a.exactness == .exact &&
        (a.edges, a.vertices) == (12, 8) && w.lo ≤ 1 && 1 ≤ w.hi
      | _, _ => false),
   ("the bounds of a ring's halves hold the ring", match (upTo 1).account few, (tube \ halfSpace (vec 1 0 0) 1).account few, tube.report with
      | .ok (_, .ok x), .ok (_, .ok y), .ok r => let v := r.volume.enclose; x.lo + y.lo ≤ v.hi && v.lo ≤ x.hi + y.hi
      | _, _, _ => false),
   ("a volume on a bound is kept", ((known .exact).beside (around 1 2)).toOption.any (·.measures.toOption.isSome)),
   ("an exact and a rounded volume outside the bounds are contradictions",
     [Exactness.exact, .rounded].all fun m => kind ((known m).beside (around 2 3)) == some .contradicted &&
       kind ((known m).beside (around 0 (1 / 2))) == some .contradicted),
   ("an approximate volume outside the bounds is left out, and the counts are not",
     ((known .approximate).beside (around 2 3)).toOption.any fun a => a.measures.toOption.isNone && a.edges == 12),
   ("a boundary that does not close has no account", match Brep.make unit with
      | .ok b => kind ({ b with edges := b.edges.drop 1 } : Brep).account == some .unclosed
      | .error _ => false),
   ("one boundary gives the same account and geometry with its own description",
     [(upTo 4, "not checked: volume not confirmed from the recipe"),
      (unit, "checked against its solid within 1.E-7")].all fun (s, description) =>
      match Brep.make s, s.account few, s.step "part" with
      | .ok b, .ok (a, w), .ok file => (b.accountOf s few).toOption.any (fun (a', w') =>
          toString (repr a'.faces) == toString (repr a.faces) && (a'.edges, a'.vertices, a'.exactness) == (a.edges, a.vertices, a.exactness) &&
            w'.toOption.map (·.told) == w.toOption.map (·.told) && w.toOption.isSome) &&
          (b.step "part").toOption.any (fun t => sameFile file t description)
      | _, _, _ => false),
   ("a refused part has no account", (Solid.refused { kind := .invalid, why := "no" }).account.toOption.isNone)]

/-- Runs the tests, and gives how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let start ← IO.monoMsNow
  let mut failed := 0
  let wrong := unmeasured.map (fun (name, s, f, e, v, m, x) => (name, fun () => unmeasuredWrong s f e v m x)) ++
    ["fillet/square-boss-root-mixed-corners"].map (fun name => (name, fun () => approximateWrong name)) ++
    checks.map fun (name, ok) => (name, fun () => if ok then none else some "not so")
  for (name, why) in wrong do
    if let some why := why () then
      failed := failed + 1
      say s!"FAILED account of {name}: {why}"
  say s!"{wrong.length} checks of solids without an exact measure ({((← IO.monoMsNow) - start) / 1000} s)"
  return failed

end AccountTests
