/-
The ellipsoid, as one of the bodies bounded by freeform surfaces.
-/
import LeanKernel.Net
namespace LeanKernel.Net

/-- The solid ellipsoid, given by its center and axis directions as a frame, and its semi-axes: a ball of radius 1
stretched along each axis. The distance it reports from a point to the ellipsoid is never more than the true distance. -/
def ellipsoid (f : Frame) (a b c : Float) : Shape :=
  let one := ball ⟨0, 0, 0⟩ 1
  let put : Pt → Pt := fun p => f.at_ (a * p.x) (b * p.y) (c * p.z)
  ⟨one.skins.map fun (s : Skin) => (⟨fun u v => put (s.at_ u v), .spline⟩ : Skin), fun (p : Pt) =>
    let q := f.back p; min a (min b c) * one.side ⟨q.x / a, q.y / b, q.z / c⟩, false⟩

end LeanKernel.Net
