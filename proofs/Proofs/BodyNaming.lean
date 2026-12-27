import LeanKernel.Several
import Mathlib.Data.List.Forall2

/-!
# Assigning generated names

A false flag marks a retained body. A true flag marks a generated body.
The name is the only field that may change.
-/

namespace LeanKernel.Bodies

/-- Distinct requests are unchanged. A body that keeps its name has priority over
a generated name. All bodies, in order, keep their recipes and flags. -/
def Resolves (resolve : List (Body × Bool) → List (Body × Bool)) : Prop :=
  ∀ l : List (Body × Bool),
    (((l.filter (fun p => !p.2)).map (·.1.name)).Nodup →
      ((resolve l).map (·.1.name)).Nodup) ∧
    ((l.map (·.1.name)).Nodup → resolve l = l) ∧
    List.Forall₂ (fun x y => y.2 = x.2 ∧ y.1 = { x.1 with name := y.1.name } ∧
      (x.2 = false → y.1.name = x.1.name)) l (resolve l)

end LeanKernel.Bodies
