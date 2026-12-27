import Proofs.Threading.Statements

/-!
# Material at a square thread stop

The target concerns a shorter outside thread. The blank has length `stockLength` and
the cut ends at depth `length`. Equality of the lengths is the full-length case in
`Threaded`. The frame at the rim has its unit normal pointing down the rod.

The intended interpretation `m` is an input, including for a single boundary joining
the thread, shoulder and shank. A thread of length `length` supplies
a reference profile only. No union of capped bodies is prescribed here.

## Tags

thread, shank, shoulder, point membership
-/

namespace LeanKernel.Threading

/-- The 45° entry envelope at a point of the threaded portion. -/
def insideEntry (f : FaceFrame) (diameter chamfer clearance : Surd) (p : P3) : Bool :=
  let v := p - f.o
  let radius := diameter / 2 - clearance - chamfer + v.dot f.k
  let normal := v.cross f.k
  decide ((normal.dot normal - radius * radius).sign ≤ 0)

/-- A shorter thread follows the specified helical profile up to the shoulder.
The shank includes the whole cross section at the stop. Material is removed, none
is added and the two end centres remain separated by the full length of the blank. -/
def SquareRunout (m : Material) (s : Solid) (f : FaceFrame)
    (diameter pitch length stockLength chamfer clearance : Surd)
    (hand : Approx.Hand) (b : Loft.Built) : Prop :=
  let depth := fun p : P3 => (p - f.o).dot f.k
  (f.k.dot f.k - 1).isZero = true ∧
  0 < pitch.sign ∧ 0 < length.sign ∧ 0 < (stockLength - length).sign ∧
  0 ≤ chamfer.sign ∧ 0 < (length - chamfer).sign ∧
  0 ≤ clearance.sign ∧ 0 < (diameter / 2 - clearance - chamfer).sign ∧
  (∃ reverse, ∀ p, s.holds p = (rodCylinder f diameter stockLength reverse).holds p) ∧
  (∀ p, 0 ≤ (depth p).sign → (depth p - length).sign < 0 →
    m.holds p b = (m.thread f diameter pitch length hand .outside clearance p &&
      (chamfer.isZero || insideEntry f diameter chamfer clearance p))) ∧
  (∀ p, 0 ≤ (depth p - length).sign → m.holds p b = s.holds p) ∧
  UnchangedOutside m s (rodCylinder f diameter length false) b ∧
  (∃ p, s.holds p = true ∧ m.holds p b = false) ∧
  (∀ p, m.holds p b = true → s.holds p = true ∧ inStock f stockLength p = true) ∧
  m.holds f.o b = true ∧ m.holds (f.offset stockLength).o b = true

end LeanKernel.Threading
