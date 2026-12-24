import LeanKernel.Surf

/-!
# Refusals

In this file we define the reason the kernel gives where it refuses: what it was asked for is not a solid, or it has no
exact method for it. A refusal is its sentence, together with its kind, which a program can match on without reading
the sentence, and, where the kernel has them at hand, the surfaces, numbers, points and measures it is about.

## Main definitions

* `LeanKernel.Refusal.Kind`: the kinds of refusal.
* `LeanKernel.Refusal`: a refusal, with its kind, its sentence and its operands.
* `LeanKernel.Res`: a result, or the refusal that stands in its place.
* `LeanKernel.refuse`: refuses with a refusal of a given kind.
* `LeanKernel.Res.during`: names the operation that a refusal comes from.
* `LeanKernel.Res.asked`: names it, and says what was asked for, with its numbers, before the reason.

A sentence alone is a refusal of the kind `unclassified`, so `throw "…"` still refuses with that sentence. A refusal
is written as its sentence, so a refusal printed reads as the sentence alone.

## Tags

refusal, error, reason, kind
-/

namespace LeanKernel

/-- The kinds of refusal. Each says what a program can do about it: give other input, or wait for a method the kernel
does not have yet, or, for `contradicted`, look at the boxes given by hand, and if there are none report a defect of the
kernel. -/
inductive Refusal.Kind where
  /-- What was asked for is not a solid, or the operation does not apply to it: a size, a radius, an angle or a frame
  out of range, a surface whose numbers are not those of a surface of its kind, an outline that encloses nothing, or a
  chamfer or round wider than the faces it works on. -/
  | invalid
  /-- A case for which the kernel has no method: what it does not measure, does not do, or does not write. -/
  | unsupported
  /-- Surfaces that touch, or faces that meet along an edge, too closely for the kernel to tell them apart. -/
  | tooClose
  /-- A sign, a winding or a placement that the kernel's exact numbers and enclosures do not decide, or roots that
  they do not tell apart. -/
  | undecided
  /-- A number needed exactly that square roots do not give: the root of a number below zero or of numbers too long,
  or a point where a curve meets a surface that is no square root. -/
  | noRoot
  /-- Digits of a number that its enclosure does not determine, where a file needs them. -/
  | digits
  /-- A boundary that does not close: a loop that is open, faces that do not close, or a solid that goes on without
  end. -/
  | unclosed
  /-- A result of the kernel that another result of it contradicts: a volume outside the bounds computed from the
  recipe, a volume or an area below zero (`Report.checked`), or a STEP file that, read back, is not one of its solid
  (`Reread.check`). The kernel is at fault, except in one case: a box given by hand that does not hold its part can put a
  right volume outside the bounds, or give a volume below zero. -/
  | contradicted
  /-- A refusal not sorted into one of the kinds above. -/
  | unclassified
deriving BEq, DecidableEq, Repr, Inhabited

/-- What a refusal is about. -/
inductive Refusal.Operand where
  /-- A surface of the solid that was refused: as its recipe gives it, or, where its boundary was being built, the same
  surface (`Surf.same`) as the kernel holds it. -/
  | surf (s : Surf)
  /-- A number that was given, such as a radius out of range. -/
  | number (x : Surd)
  /-- A point of space. -/
  | point (p : P3)
  /-- A measure whose sign or size was not decided. -/
  | measure (v : Val)
deriving BEq, Repr, Inhabited

/-- A refusal: the reason the kernel gives where it refuses. `why` is the sentence, `kind` the kind of refusal,
`operands` the surfaces, numbers, points and measures it is about, where the kernel has them at hand, `operation` the
operation that refused, where it is named (`Res.during`, `Res.asked`), and `feature` the feature it stands in. -/
structure Refusal where
  /-- The kind of refusal. -/
  kind : Refusal.Kind := .unclassified
  /-- The sentence that says why. -/
  why : String
  /-- What the refusal is about, where the kernel has it at hand. -/
  operands : List Refusal.Operand := []
  /-- The operation that refused, by the name a user writes, such as `filleted`; `none` where nothing names it. It is no
  part of the sentence. -/
  operation : Option String := none
  /-- The feature that refused, by its name (`feature`); `none` outside of one. It is no part of the sentence. -/
  feature : Option String := none
deriving Repr, Inhabited

namespace Refusal

/-- `ofWhy why` is the refusal with the sentence `why`, of the kind `unclassified`, about nothing. -/
@[coe] def ofWhy (why : String) : Refusal := { why }

instance : Coe String Refusal := ⟨ofWhy⟩

instance : ToString Refusal := ⟨why⟩

/-- `r.reworded f` is `r` with its sentence `why` replaced by `f why`, of the same kind and about the same
operands. -/
def reworded (r : Refusal) (f : String → String) : Refusal := { r with why := f r.why }

/-- `r.about l` is `r` about the operands `l` too, after its own. -/
def about (r : Refusal) (l : List Operand) : Refusal := { r with operands := r.operands ++ l }

/-- `r.during op` is `r` with `op` as the operation that refused, or `r` itself where it names one already. So where one
operation calls another, the innermost is named. -/
def during (r : Refusal) (op : String) : Refusal := { r with operation := r.operation <|> some op }

/-- `r.asked op what` is `r` with `op` as the operation that refused, and with `what`, which says what was asked for in
words and numbers, before its sentence: "a round of radius 12 cannot be made: …". Where `r` names an operation already,
it is `r` itself. -/
def asked (r : Refusal) (op what : String) : Refusal :=
  if r.operation.isSome then r else { r with why := s!"{what} cannot be made: {r.why}", operation := some op }

/-- `r.calledAs op inner` is `r` with `op` as the operation that refused where it names `inner`: `op` does its work by
`inner`, and a user wrote `op`. -/
def calledAs (r : Refusal) (op inner : String) : Refusal :=
  if r.operation == some inner then { r with operation := some op } else r

/-- `r.within f` is `r` with `f` as the feature that refused, or `r` itself where it names one already. So a refusal
passes through the features built on the one that refused, and keeps that one's name. -/
def within (r : Refusal) (f : String) : Refusal := { r with feature := r.feature <|> some f }

/-- The surfaces a refusal is about. -/
def surfs (r : Refusal) : List Surf := r.operands.filterMap fun | .surf s => some s | _ => none

/-- The numbers a refusal is about. -/
def numbers (r : Refusal) : List Surd := r.operands.filterMap fun | .number x => some x | _ => none

end Refusal

/-- A result, or the refusal that stands in its place. -/
abbrev Res := Except Refusal

/-- `Res.during op r` is the result `r`, and where it is a refusal that names no operation, that refusal with `op` as the
operation that refused (`Refusal.during`). -/
def Res.during {α : Type} (op : String) (r : Res α) : Res α := r.mapError (·.during op)

/-- `Res.asked op what r` is the result `r`, and where it is a refusal that names no operation, that refusal with `op`
as the operation that refused and `what` before its sentence (`Refusal.asked`). -/
def Res.asked {α : Type} (op what : String) (r : Res α) : Res α := r.mapError (·.asked op what)

/-- `Res.calledAs op inner r` is the result `r`, and where it is a refusal of `inner`, one of `op` (`Refusal.calledAs`). -/
def Res.calledAs {α : Type} (op inner : String) (r : Res α) : Res α := r.mapError (·.calledAs op inner)

/-- A sentence thrown is a refusal of the kind `unclassified` (`Refusal.ofWhy`), so that `throw "…"` refuses with that
sentence. This is the instance that `throw` takes in `Res`; a refusal of a kind is thrown with `refuse`. A handler
given by `tryCatch` is given the sentence alone. -/
instance (priority := high) : MonadExceptOf String Res where
  throw why := .error (Refusal.ofWhy why)
  tryCatch x handle := match x with
    | .error r => handle r.why
    | .ok a => .ok a

/-- `refuse kind why operands` refuses with the sentence `why`, of the kind `kind`, about `operands`. It is
`throwThe Refusal`, and reducible, so that it unfolds wherever `throw` does. -/
abbrev refuse {m : Type → Type} {α : Type} [MonadExceptOf Refusal m] (kind : Refusal.Kind) (why : String)
    (operands : List Refusal.Operand := []) : m α :=
  MonadExceptOf.throw ({ kind, why, operands } : Refusal)

/-- `refuseIn op kind why operands` is `refuse kind why operands`, with `op` as the operation that refuses. -/
abbrev refuseIn {m : Type → Type} {α : Type} [MonadExceptOf Refusal m] (op : String) (kind : Refusal.Kind) (why : String)
    (operands : List Refusal.Operand := []) : m α :=
  MonadExceptOf.throw ({ kind, why, operands, operation := some op } : Refusal)

end LeanKernel
