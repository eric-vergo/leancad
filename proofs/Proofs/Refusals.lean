import LeanKernel

/-!
# Naming the operation that refused

In this file we show that naming the operation in a refusal (`Res.during`, `Res.asked`, `Res.calledAs`) changes no
result that is not a refusal.

## Tags

refusal, operation, name
-/

namespace LeanKernel.Res

variable {α : Type} {op inner what : String} {r : Res α} {a : α}

@[simp] theorem during_eq_ok : Res.during op r = .ok a ↔ r = .ok a := by
  cases r <;> simp [Res.during, Except.mapError]

@[simp] theorem asked_eq_ok : Res.asked op what r = .ok a ↔ r = .ok a := by
  cases r <;> simp [Res.asked, Except.mapError]

@[simp] theorem calledAs_eq_ok : Res.calledAs op inner r = .ok a ↔ r = .ok a := by
  cases r <;> simp [Res.calledAs, Except.mapError]

end LeanKernel.Res
