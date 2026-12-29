import LeanKernel.Step

/-! # The volume needed for a STEP file's claim about a recipe -/

open LeanKernel Solid

namespace StepVolumeTests

/-- The cone and cylinder share a crossing with the sphere. The cylindrical face is open at one end. -/
private def broken : Solid :=
  let sphere := ball (vec 4 0 0) (sqrt 10)
  let cone := frustum (vec 0 0 5) (vec 0 0 0) 5 0
  let rod := cylinder (vec 2 0 (-5)) (vec 2 0 5) 1
  (cone ∩ sphere) ∪ (rod ∩ sphere)

private def cube := block (vec 8 0 0) (vec 9 1 1)

private def tube := ring (vec 0 0 0) (vec 0 0 1) 4 1 ∩ halfSpace (vec 1 0 0) 4

private def says (file : Res String) (description : String) : Bool :=
  file.toOption.any fun t => (t.splitOn "\n")[2]? == some s!"FILE_DESCRIPTION(('{description}'),'2;1');"

private def refuses {α : Type} (result : Res α) (kind : Refusal.Kind) : Bool :=
  match result with
  | .error why => why.kind == kind
  | .ok _ => false

private def bothOrders (a b : Solid) (test : Res String → Bool) : Bool :=
  test (Solid.steps [a, b] "pair") && test (Solid.steps [b, a] "pair")

/-- The first group exercises the writers. The last group supplies reports or
intervals directly to cover comparisons the ordinary recipes need not reach. -/
private def checks : List (String × (Unit → Bool)) :=
  let confirmed := "checked against its solid within 1.E-7"
  let missing := "not checked: volume not confirmed from the recipe"
  let empty := cube \ cube
  let invalid := ball (vec 0 0 0) 0
  let outside := prim [(.sphere (vec 0 0 0) 1, true)] (some ⟨(-1, -1, -1), (1, 1, 1)⟩)
  let report := fun (v a : Val) => some (⟨v, some a, [], 0, 0, .exact⟩ : Report)
  let unavailable : Res Tight.Answer := refuse .undecided "no bounds"
  let wide : Res Tight.Answer := .ok ⟨0, 10, false, 1⟩
  let thin := Val.acos (Surd.ofRat (1 / 3)) - Val.acos (Surd.ofRat (1 / 3 + mkRat 1 (10 ^ 600)))
  [("a measured cube", fun _ => says (cube.step "cube") confirmed),
   ("two measured cubes", fun _ =>
      bothOrders cube (block (vec 11 0 0) (vec 12 1 1)) (says · confirmed)),
   ("no closed form", fun _ => refuses tube.report .unsupported && says (tube.step "one") missing),
   ("one missing report among two", fun _ => bothOrders cube tube (says · missing)),
   ("a boundary without its recipe", fun _ =>
      says ((Brep.make cube).bind (·.step "boundary")) "compared with its boundary within 1.E-7"),
   ("a face open at one end", fun _ => refuses broken.report .unclosed &&
      refuses (broken.step "one") .unclosed && refuses ((Brep.make broken).bind (·.step "one")) .unclosed),
   ("an open face and no closed form", fun _ => bothOrders tube broken (refuses · .unclosed)),
   ("the outside of a ball in its own box", fun _ =>
      outside.report.toOption.any (fun r => r.volume.sign? == some (-1)) &&
      refuses (outside.step "one") .contradicted && bothOrders tube outside (refuses · .contradicted)),
   ("failed construction", fun _ => refuses (invalid.step "one") .invalid &&
      bothOrders tube invalid (refuses · .invalid)),
   ("no bodies", fun _ => refuses (Solid.steps [] "none") .invalid && refuses (Step.fileChecked "none" []) .invalid),
   ("an empty solid", fun _ => refuses (empty.step "none") .invalid && bothOrders cube empty (refuses · .invalid)),
   ("a missing boundary beside a body", fun _ =>
      match Brep.make cube, Brep.make empty with
      | .ok b, .ok e => e.edges.isEmpty && e.whole.isEmpty && refuses (e.step "empty") .invalid &&
          refuses (Step.fileChecked "pair" [b, e]) .invalid && refuses (Step.fileChecked "pair" [e, b]) .invalid
      | _, _ => false),
   ("a missing edge", fun _ => (Brep.make cube).toOption.any fun b =>
      refuses (Step.fileChecked "open" [{ b with edges := b.edges.drop 1 }]) .unclosed),
   ("a conflicting boundary volume", fun _ =>
      let twice := block (vec 8 0 0) (vec 10 1 1)
      refuses ((Brep.make twice).bind (Step.volumeConfirmed cube)) .contradicted),
   ("negative signs without bounds", fun _ =>
      refuses (Step.volumeAgrees (report (-1) 6) unavailable) .contradicted &&
      refuses (Step.volumeAgrees (report 1 (-6)) unavailable) .contradicted),
   ("unavailable and loose bounds", fun _ =>
      (Step.volumeAgrees (report 1 6) unavailable).toOption == some false &&
      (Step.volumeAgrees (report 1 6) wide).toOption == some true),
   ("hard bounds error even without a report", fun _ =>
      refuses (Step.volumeAgrees none (refuse .invalid "bad recipe")) .invalid),
   ("undecided comparison or area sign", fun _ => thin.sign?.isNone &&
      (Step.volumeAgrees (report thin 6) wide).toOption == some false &&
      (Step.volumeAgrees (report 1 thin) wide).toOption == some false)]

/-- Run the STEP description checks. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (name, test) in checks do
    unless test () do
      failed := failed + 1
      say s!"FAILED STEP volume: {name}"
  say s!"{checks.length} STEP volume checks, {failed} failed"
  return failed

end StepVolumeTests
