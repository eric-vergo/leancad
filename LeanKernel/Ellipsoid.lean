/-
The ellipsoid, among the bodies of sheets.
-/
import LeanKernel.Net
namespace LeanKernel.Net

/-- All that is within an ellipsoid, by its middle and its axes' ways as a frame, and its half axes: a ball of radius 1,
each of its ways drawn out. How far it says a place is out of it is never more than it is. -/
def ellipsoid (f : Frame) (a b c : Float) : Shape :=
  let one := ball ⟨0, 0, 0⟩ 1
  let put : Pt → Pt := fun p => f.at_ (a * p.x) (b * p.y) (c * p.z)
  ⟨one.skins.map fun (s : Skin) => (⟨fun u v => put (s.at_ u v), .spline⟩ : Skin), fun (p : Pt) =>
    let q := f.back p; min a (min b c) * one.side ⟨q.x / a, q.y / b, q.z / c⟩, false⟩

end LeanKernel.Net
