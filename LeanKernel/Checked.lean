import LeanKernel.Bounds
import LeanKernel.Measure

/-!
# Reports checked against bounds from the recipe alone

A report's volume is computed from the boundary, and `Solid.volumeBetween` computes two numbers that the volume lies
between from the recipe alone. In this file we compare the two. A volume outside its bounds, or a volume or an area
below zero, is a contradiction in what the kernel itself computes, and the report is refused. So a wrong volume is found
without knowing what went wrong, if it is wrong by more than the gap between the bounds.

A report that passes is not proved right by it:

* Of the area only the sign is checked, and of the faces and the shape nothing.
* A volume that is wrong by less than the gap between the bounds passes. The gap is smaller where boxes are halved
  more often.
* The bounds are proved for a recipe whose boxes contain its parts (`Solid.Boxed` in `proofs/`), which nothing here
  tests. `prim` takes a box given by hand, and the box that `Solid.boxed` computes from an approximate boundary can
  miss some of the part. The boundary is built within the same boxes, so where a box misses its part, the report and
  the bounds can be wrong alike.

The mark of the report, `exact` or less, stays as it is.

## Main definitions

* `LeanKernel.Checked`: a report, with what the comparison showed.
* `LeanKernel.Report.checked`: a report compared with two bounds.
* `LeanKernel.Solid.checkedReport`: the report of a solid, compared with the bounds from its recipe.

`proofs/Proofs/Checked.lean` proves what a report that passes, and one that is refused, say of the volume.

## Tags

volume, bounds, report, check, contradiction
-/

namespace LeanKernel

/-- `places q up` is the rational `q` written to 6 decimal places. It is rounded down, so that it is never more than
`q`, or, when `up` holds, rounded up, so that it is never less. -/
def places (q : Rat) (up : Bool) : String :=
  let n : Nat := 10 ^ 6
  let k := if up then (q * (n : Rat)).ceil else (q * (n : Rat)).floor
  (if k < 0 then "-" else "") ++ toString (k.natAbs / n) ++ "." ++ ("000000" ++ toString (k.natAbs % n)).takeEnd 6

/-- A report, with what comparing its volume with bounds from the recipe showed. Each outcome is a constructor of its
own, so a program that wants the report has to say what it does with one that was not checked. A report that contradicts
the bounds is not among them: it is refused. -/
inductive Checked where
  /-- The volume is shown to lie between the bounds `lo` and `hi`, or on one of them. This does not show that the volume
  is right: it can be wrong by as much as `hi - lo`, or by more where a box misses its part. A small wrong part of a
  large solid passes: for a cube of side 40 with a ball of radius 1 taken out of its middle, the volume 63999 instead of
  63995.81 lies between the bounds of `s.checkedReport 12`. -/
  | between (r : Report) (lo hi : Rat)
  /-- The bounds are `lo` and `hi`, and it is not decided whether the volume lies between them: it is so near one of
  them that its enclosure does not tell. -/
  | undecided (r : Report) (lo hi : Rat)
  /-- There are no bounds, as the recipe gives no box, or one that is inside out, so the volume was compared with
  nothing. -/
  | unbounded (r : Report)

/-- `v.against e q` is the sign of `v - q`, where it is decided. Here `e` is an enclosure of `v`. We ask for the sign of
the difference itself (`Val.sign?`) only where the enclosure does not decide it. It is `none` where `v` is not well
formed (`Val.fits`), as its enclosure need not hold it then. -/
def Val.against (v : Val) (e : Iv) (q : Rat) : Option Int :=
  if !v.fits then none else
  if q < e.lo then some 1 else if e.hi < q then some (-1) else (v - Val.ofSurd (Surd.ofRat q)).sign?

/-- `r.checked bounds` is the report `r` with what comparing its volume with `bounds` shows. A volume or an area shown
to be below zero is refused, with bounds or without, and so is a volume shown to lie outside the bounds. Both refusals
are of the kind `contradicted`. They are about the volume or the area, and the volume's bounds. Either can come from a
box given by hand that does not hold its part: the outside of a ball, given the box of the ball, has a volume below
zero. -/
def Report.checked (r : Report) (bounds : Option (Rat × Rat)) : Res Checked := do
  let e := r.volume.enclose
  let ends : List Refusal.Operand := match bounds with
    | some (lo, hi) => [.number (Surd.ofRat lo), .number (Surd.ofRat hi)]
    | none => []
  if r.volume.against e 0 = some (-1) then
    refuse .contradicted ("the volume found is below zero, which is wrong for every solid: this is a defect of the " ++
      "kernel, unless a box given by hand does not hold its part") (.measure r.volume :: ends)
  if let some a := r.area then
    if a.against a.enclose 0 = some (-1) then
      refuse .contradicted ("the area found is below zero, which is wrong for every solid: this is a defect of the " ++
        "kernel, unless a box given by hand does not hold its part") [.measure a]
  match bounds with
  | none => return .unbounded r
  | some (lo, hi) =>
    let (low, high) := (r.volume.against e lo, r.volume.against e hi)
    if low = some (-1) || high = some 1 then
      refuse .contradicted ("the volume found lies outside the bounds that the kernel computes from this recipe: " ++
        "this is a defect of the kernel, unless a box given by hand does not hold its part") (.measure r.volume :: ends)
    if low.any (· ≥ 0) && high.any (· ≤ 0) then return .between r lo hi
    return .undecided r lo hi

/-- `s.checkedReport n` is the report of the recipe `s` (`Solid.report`), compared with the bounds on its volume that
`s.volumeBetween n` gives (`Report.checked`). With a larger `n` the bounds are closer, and take longer to compute. -/
def Solid.checkedReport (s : Solid) (n : Nat) : Res Checked := do (← s.report).checked (s.volumeBetween n)

end LeanKernel
