import LeanKernel.ApproxFeature
import LeanKernel.Planes

/-!
# Material outside a modelled thread

The statements concern points of a recipe, as in `Solid.holds`. At a floating-point leaf
`Loft.Built.place` returns `.near` everywhere. Instead quantify over every choice of leaf material
that fits the specified cylinder. This separates what follows from the Boolean operations on a
recipe from the geometric assumptions about a cutter. There is no claim about a triangle mesh
or the fit of printed threads.

`Threaded` and `Tapped` take the stock, the frame resolved at the named edge and the successful
result. The local z axis points into the stock.

## Tags

thread, cylinder, material, point membership
-/

namespace LeanKernel.Threading

/-- Point membership for the two kinds of leaves whose membership the exact kernel cannot
decide everywhere. Feature labels do not affect membership. -/
structure Material where
  /-- The material of a shape made in floating point, on its stored frame. -/
  approx : Approx → Loft.Seat → P3 → Bool
  /-- The material of a loft, on its stored frame. -/
  loft : Loft → Loft.Seat → P3 → Bool

/-- Interpret Boolean operations on a returned recipe using the kernel's exact membership
test on solids and the specified material on other leaves. -/
def Material.holds (m : Material) (p : P3) : Loft.Built → Bool
  | .solid s => s.holds p
  | .approx t f _ => m.approx t f p
  | .loft t f => m.loft t f p
  | .inter a b => m.holds p a && m.holds p b
  | .union a b => m.holds p a || m.holds p b
  | .diff a b => m.holds p a && !m.holds p b
  | .refused _ => false

/-- The actual thread leaf in the frame in which the cutter or stock is placed. -/
def Material.thread (m : Material) (f : FaceFrame) (diameter pitch length : Surd)
    (hand : Approx.Hand) (side : Approx.Side) (clearance : Surd) : P3 → Bool :=
  m.approx (.threadOf diameter pitch length hand side clearance 0) ⟨f.o, f.i, f.j, f.k⟩

/-- The two orientations in which the original cylinder can have been written. -/
def rodCylinder (f : FaceFrame) (diameter length : Surd) (reverse : Bool) : Solid :=
  if reverse then Solid.cylinder (f.offset length).o f.o (diameter / 2)
  else Solid.cylinder f.o (f.offset length).o (diameter / 2)

/-- The closed slab between the selected end and the opposite end. -/
def inStock (f : FaceFrame) (length : Surd) (p : P3) : Bool :=
  let z := (p - f.o).dot f.k
  0 ≤ z.sign && (z - length).sign ≤ 0

/-- The closed cylinder that includes the widening at the entry to a tapped hole. -/
def tapCylinder (f : FaceFrame) (diameter length chamfer clearance : Surd) : Solid :=
  Solid.cylinder f.o (f.offset length).o (diameter / 2 + clearance + chamfer)

/-- At every point outside the closed cylinder `zone`, membership in the result agrees with
membership in the original solid. -/
def UnchangedOutside (m : Material) (s zone : Solid) (b : Loft.Built) : Prop :=
  ∀ p, zone.holds p = false → m.holds p b = s.holds p

/-- The stock really is a cylinder of the specified diameter and length. For any outside
thread confined to it, membership outside the cylinder is unchanged, even with a chamfer. -/
def Threaded (s : Solid) (f : FaceFrame) (diameter pitch length clearance : Surd)
    (hand : Approx.Hand) (b : Loft.Built) : Prop :=
  ∃ reverse,
    let zone := rodCylinder f diameter length reverse
    (∀ p, s.holds p = zone.holds p) ∧
    ∀ m : Material, (∀ p, m.thread f diameter pitch length hand .outside clearance p = true →
      zone.holds p = true) → UnchangedOutside m s zone b

/-- The tap extends by a pitch past each end. Only in the slab containing the stock must the
tap and its entry cone, if present, stay inside the cylinder. Its radius includes clearance
and the radial allowance for the entry. -/
def Tapped (s : Solid) (f : FaceFrame) (diameter pitch length chamfer clearance : Surd)
    (hand : Approx.Hand) (entry : Solid) (b : Loft.Built) : Prop :=
  let zone := tapCylinder f diameter length chamfer clearance
  (∀ p, s.holds p = true → inStock f length p = true) →
  (chamfer.isZero = false → ∀ p, inStock f length p = true → entry.holds p = true →
    zone.holds p = true) →
  ∀ m : Material, (∀ p, inStock f length p = true →
    m.thread (f.offset (-pitch)) diameter pitch (length + 2 * pitch) hand .inside clearance p = true →
    zone.holds p = true) → UnchangedOutside m s zone b

/-- Where an undersize rod limits the outside thread, the thread must lie between
the end planes and the limiter must lie in the checked cylinder within that slab.
Without a limiter the thread itself must lie in the cylinder. -/
def RodBound (f : FaceFrame) (length : Surd) (profile : P3 → Bool)
    (zone limiter : Solid) (clip : Bool) : Prop :=
  if clip then
    (∀ p, profile p = true → inStock f length p = true) ∧
    (∀ p, inStock f length p = true → limiter.holds p = true → zone.holds p = true)
  else ∀ p, profile p = true → zone.holds p = true

/-- Membership outside the actual blank is unchanged, also when the blank is
smaller than the nominal thread. Only the actual blank sets the protected region. -/
def ThreadedBlank (s : Solid) (f : FaceFrame)
    (radius diameter pitch length clearance : Surd) (hand : Approx.Hand)
    (limiter : Solid) (b : Loft.Built) : Prop :=
  ∃ reverse,
    let zone := rodCylinder f (2 * radius) length reverse
    (∀ p, s.holds p = zone.holds p) ∧
    ∀ m : Material, RodBound f length (m.thread f diameter pitch length hand .outside clearance)
      zone limiter (radius.lt (diameter / 2 - clearance)) → UnchangedOutside m s zone b

/-- The tap never adds material. The selected pilot is an actual empty region of
the input and remains empty, independently of any bounds on the thread or entry. -/
def EmptyPilot (s : Solid) (selected : Solid → Prop) (b : Loft.Built) : Prop :=
  (∀ m : Material, ∀ p, m.holds p b = true → s.holds p = true) ∧
  ∃ tool, selected tool ∧ ∀ p, tool.holds p = true →
    s.holds p = false ∧ ∀ m : Material, m.holds p b = false

end LeanKernel.Threading
