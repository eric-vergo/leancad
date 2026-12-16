import LeanKernel.Net

/-!
# Ellipsoids

In this file we define the solid ellipsoid, as one of the bodies bounded by freeform surfaces.

## Main definitions

* `LeanKernel.Net.ellipsoid`: the solid ellipsoid with a given center, axes and semi-axes.

## Tags

ellipsoid, freeform surface
-/

namespace LeanKernel.Net

/-- `ellipsoid f a b c` is the solid ellipsoid whose center and axis directions are given by the frame `f` and whose
semi-axes are `a`, `b` and `c`. It is the ball of radius 1 stretched along each axis. The distance it reports from a
point to the ellipsoid is never more than the true distance. -/
def ellipsoid (f : Frame) (a b c : Float) : Shape :=
  let one := ball ⟨0, 0, 0⟩ 1
  let put : Pt → Pt := fun p => f.at_ (a * p.x) (b * p.y) (c * p.z)
  ⟨one.skins.map fun (s : Skin) => (⟨fun u v => put (s.at_ u v), .spline⟩ : Skin), fun (p : Pt) =>
    let q := f.back p; min a (min b c) * one.side ⟨q.x / a, q.y / b, q.z / c⟩, false⟩

end LeanKernel.Net
