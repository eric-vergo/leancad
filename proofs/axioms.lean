import Lean

/-!
# Axiom check

Run `lake env lean --run axioms.lean` after building the proofs. It fails if anything in `Proofs/` depends on more
than Lean's three standard axioms, as an unfinished proof (`sorryAx`) does, and one that trusts the compiler: a tactic of
LeanCert that takes `native_decide` leaves an axiom of its own for each use.

Folders given as arguments are checked in place of `Proofs/`: after `lake build LongProofs`, run
`lake env lean --run axioms.lean Proofs LongProofs`.
-/

open Lean

unsafe def main (folders : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let folders := if folders.isEmpty then ["Proofs"] else folders
  let files := (← folders.toArray.flatMapM fun (f : String) => System.FilePath.walkDir f).filter (·.extension == some "lean")
  let modules : Array Name := files.map fun f => (f.withExtension "").components.foldl .str .anonymous
  let env ← importModules (modules.map fun m => { module := m }) {} (loadExts := true)
  let mine := env.constants.fold (init := #[]) fun (l : Array Name) n _ =>
    if (env.getModuleIdxFor? n).any fun i => modules.contains env.header.moduleNames[i]! then l.push n else l
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let (bad, _) ← (mine.filterM fun n => return !(← collectAxioms n).all standard.contains : CoreM _).toIO
    { fileName := "", fileMap := default } { env }
  for n in bad do IO.println s!"::error::{n} rests on more than Lean's standard axioms"
  IO.println s!"{mine.size - bad.size} of {mine.size} declarations in {modules.size} files rest on Lean's standard axioms alone"
  return if bad.isEmpty then 0 else 1
